import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s25665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 15570641032) (lf 9150593966940080570422) (lf 15570641032) (lf 15570641032)) (node (lf 14832836757) (lf 747672307484622856) (lf 14832836757) (lf 14832836757)) (node (lf 16712130775) (lf 5369167920) (lf 16712130775) (lf 16712130775))) (node (node (lf 7453250302387237781643) (lf 1135026963804553306) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824083) (lf 134153237332063) (lf 12550824083) (lf 12550824083)) (node (lf 16980386013) (lf 882782497342259212) (lf 16980386013) (lf 16980386013)) (node (lf 139104664527069) (lf 1098999263142838328) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 48929945329673) (lf 1135030259721961496) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094124061) (lf 12818448420) (lf 4094124061) (lf 4094124061)) (node (lf 1908967) (lf 81367618945044) (lf 1908967) (lf 1908967)) (lf 3178765)) (node (node (lf 4362346521) (lf 8043645199630836695080) (lf 4362346521) (lf 4362346521)) (node (lf 12175328519691862294538) (lf 134148203995192) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8855513644349823500462) (lf 127550328799268) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3260747))) (node (node (node (lf 1335443) (lf 864780749122306076) (lf 1335443) (lf 1335443)) (node (lf 7315267627) (lf 8265069192104676802624) (lf 7315267627) (lf 7315267627)) (node (lf 14564384979) (lf 8560036922513145774088) (lf 14564384979) (lf 14564384979)) (node (lf 113643749955258445950943288) (lf 990899676335603760) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11745222791) (lf 783718697226534936) (lf 11745222791) (lf 11745222791)) (node (lf 16376103060) (lf 1044909887320743944) (lf 16376103060) (lf 16376103060)) (node (lf 53332555800657) (lf 7748398199865981878284) (lf 53332555800657) (lf 53332555800657)) (node (lf 974959) (lf 1062968266563715152) (lf 974959) (lf 974959))) (node (node (lf 14698111123) (lf 7084369465202851627036) (lf 14698111123) (lf 14698111123)) (node (lf 1135012671898730652) (lf 105014500917286) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 132506789388457) (lf 801734195516096548) (lf 132506789388457) (lf 132506789388457)) (lf 3490079)) (node (node (lf 1466531) (lf 9298167911833444024360) (lf 1466531) (lf 1466531)) (node (lf 14832672909) (lf 1062957271447494724) (lf 14832672909) (lf 14832672909)) (node (lf 132507124990184) (lf 990883183661088806) (lf 132507124990184) (lf 132507124990184)) (lf 3490139))) (node (node (node (lf 13221601413) (lf 927837191689322542) (lf 13221601413) (lf 13221601413)) (node (lf 7315365901) (lf 9298239982621621616704) (lf 7315365901) (lf 7315365901)) (node (lf 15101272279) (lf 990866690986606600) (lf 15101272279) (lf 15101272279)) (node (lf 1153058410180968664) (lf 1044956066809086000) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 5570453523) (lf 1080959575597105176) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023607) (lf 972854491702034444) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892581) (lf 972854491232010252) (lf 1892581) (lf 1892581)) (lf 1958111)) (node (node (lf 6936696433977169445004) (lf 9150449837458353291292) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115624304800) (lf 105015306240048) (lf 106115624304800) (lf 106115624304800)) (node (lf 16040943787) (lf 115454224236580) (lf 16040943787) (lf 16040943787)) (lf 3244337)) (node (node (lf 6715398561535624495238) (lf 9150512897748741242926) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7583965263) (lf 1044957723190165586) (lf 7583965263) (lf 7583965263)) (node (lf 16846315699) (lf 6936777505910978658346) (lf 16846315699) (lf 16846315699)) (lf 3178857))) (node (node (node (lf 9740061028098481635332) (lf 1008908582051905594) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4362477615) (lf 8855446079352376918102) (lf 4362477615) (lf 4362477615)) (node (lf 68725987057755) (lf 7748542312855034740744) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084845) (lf 972888576092618808) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537312403) (lf 1008911876090232856) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550600218) (lf 1044957719029415956) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693637) (lf 8117513225325939146764) (lf 7315693637) (lf 7315693637)) (lf 17249050849)) (node (node (lf 1564833) (lf 8264925063722461151272) (lf 1564833) (lf 1564833)) (node (lf 15436791942) (lf 134148203995184) (lf 15436791942) (lf 15436791942)) (node (lf 16980484325) (lf 103359462211620) (lf 16980484325) (lf 16980484325)) (lf 3350935)) (node (node (lf 26940786647049) (lf 8264979114614571089974) (lf 26940786647049) (lf 26940786647049)) (node (lf 16309182611) (lf 1062977070374420584) (lf 16309182611) (lf 16309182611)) (node (lf 2007283) (lf 8560172049193664806954) (lf 2007283) (lf 2007283)) (lf 3375481)))) (node (node (node (node (lf 155655) (lf 89620666875928) (lf 155655) (lf 155655)) (node (lf 90068884532267569981440010) (lf 8855301948771138011194) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16443482309) (lf 846751500763168776) (lf 16443482309) (lf 16443482309)) (node (lf 16577781975) (lf 129749620293680) (lf 16577781975) (lf 16577781975))) (node (node (lf 1155211) (lf 1135043456478969976) (lf 1155211) (lf 1155211)) (node (lf 133603213631667) (lf 122604673597448) (lf 133603213631667) (lf 133603213631667)) (node (lf 16980353181) (lf 972854491231846412) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345131196) (lf 882808886426894396) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 84628054252200188107210772) (lf 6420223628153316507676) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389140541) (lf 118753631862820) (lf 8389140541) (lf 8389140541)) (node (lf 2023655) (lf 1062930883168108564) (lf 2023655) (lf 2023655)) (lf 3178773)) (node (node (lf 12953329821) (lf 9298023796645367906344) (lf 12953329821) (lf 12953329821)) (node (lf 13893197963) (lf 1098981670956818492) (lf 13893197963) (lf 13893197963)) (node (lf 62129722499121) (lf 1098993765584617508) (lf 62129722499121) (lf 62129722499121)) (lf 3457359))) (node (node (node (lf 2483101701) (lf 1080953531236483100) (lf 2483101701) (lf 2483101701)) (node (lf 4093992973) (lf 8043744292016778559552) (lf 4093992973) (lf 4093992973)) (node (lf 9076798002144061571222) (lf 6936741458422261956616) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955257345633878072) (lf 111056043720752) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10805682313) (lf 927833887449874456) (lf 10805682313) (lf 10805682313)) (node (lf 93696104730989123407855638) (lf 1099000913752653832) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 106390194929471083827036192) (lf 9002776796880513089548) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105595) (lf 9003056058540317540434) (lf 2105595) (lf 2105595))) (node (node (lf 8043618171440365453450) (lf 9150404801462079504412) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516143) (lf 1004421475300212774) (lf 516143) (lf 516143)) (node (lf 9150666052579048063144) (lf 93463857414180) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309861)) (node (node (lf 1368103) (lf 7084369475098456277038) (lf 1368103) (lf 1368103)) (node (lf 120959836651660) (lf 972888576562495562) (lf 120959836651660) (lf 120959836651660)) (node (lf 1990771) (lf 8707709970787567370278) (lf 1990771) (lf 1990771)) (lf 3277149))) (node (node (node (lf 9597689991) (lf 1080959579020197934) (lf 9597689991) (lf 9597689991)) (node (lf 26941189316623) (lf 8855401038958056620110) (lf 26941189316623) (lf 26941189316623)) (node (lf 136354476007638) (lf 882780298319167496) (lf 136354476007638) (lf 136354476007638)) (node (lf 8389615675) (lf 1099005860212703280) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 981884780365135896) (lf 14161191059) (lf 14161191059)) (node (lf 35737953443865) (lf 1062926485121916940) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925351) (lf 1098955282677432332) (lf 1925351) (lf 1925351)) (lf 8658067577)) (node (node (lf 270363) (lf 8043744272225569259548) (lf 270363) (lf 270363)) (node (lf 614467) (lf 107758515421232) (lf 614467) (lf 614467)) (node (lf 9224444023324234301610) (lf 129749620228132) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3326259)) (node (node (lf 1384489) (lf 8855401021365870575662) (lf 1384489) (lf 1384489)) (node (lf 1728595) (lf 1044953867785855064) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 990885382684344362) (lf 68727597867123) (lf 68727597867123)) (lf 3285391))) (node (node (node (lf 1138699) (lf 927847087293972544) (lf 1138699) (lf 1138699)) (node (lf 62126769446959) (lf 9150593986731289870426) (lf 62126769446959) (lf 62126769446959)) (node (lf 1567320846489067610) (lf 8707836055084459556872) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68726792364093) (lf 129749620490296) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1220741) (lf 963883575726948376) (lf 1220741) (lf 1220741)) (node (lf 103916399583387) (lf 122606686879780) (lf 103916399583387) (lf 103916399583387)) (node (lf 6778560549) (lf 8560280119092047478796) (lf 6778560549) (lf 6778560549)) (lf 17249018049)) (node (node (lf 1564827) (lf 7084369471799921393704) (lf 1564827) (lf 1564827)) (node (lf 5436383241) (lf 1044957721042681906) (lf 5436383241) (lf 5436383241)) (node (lf 7584210991) (lf 1044938474622779428) (lf 7584210991) (lf 7584210991)) (lf 3473729)) (node (node (lf 57727112224777) (lf 8043645207327418089526) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832836819) (lf 5460866824533992112136) (lf 14832836819) (lf 14832836819)) (node (lf 16712114405) (lf 1062942977796210730) (lf 16712114405) (lf 16712114405)) (lf 3506553)))) (node (node (node (node (lf 1138821) (lf 105564055535640) (lf 1138821) (lf 1138821)) (node (lf 837765199679471754) (lf 8265123232001670463546) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 990910679371776148) (lf 945830694041714696) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 66528440393833) (lf 972880879511109680) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537246853) (lf 837755296490422296) (lf 10537246853) (lf 10537246853)) (node (lf 12685041813) (lf 105012487716872) (lf 12685041813) (lf 12685041813)) (node (lf 778331) (lf 1098955282677268492) (lf 778331) (lf 778331)) (node (lf 9445872510601273245884) (lf 1062952873400860732) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 3959660571) (lf 8855193845887406506012) (lf 3959660571) (lf 3959660571)) (node (lf 106115557187741) (lf 127556167467044) (lf 106115557187741) (lf 106115557187741)) (node (lf 8121032805) (lf 8560280123490093989908) (lf 8121032805) (lf 8121032805)) (lf 3424537)) (node (node (lf 15101075617) (lf 8265105207707556298792) (lf 15101075617) (lf 15101075617)) (node (lf 1053962173398212746) (lf 945863680263340100) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 111225344864161882050265136) (lf 1062977062656868388) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3195219))) (node (node (node (lf 4630618117) (lf 864783498371137576) (lf 4630618117) (lf 4630618117)) (node (lf 3288637453) (lf 8265123235300205346880) (lf 3288637453) (lf 3288637453)) (node (lf 53332287348761) (lf 8560054936911655288840) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303956283609) (lf 120952453726256) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10738581644) (lf 1080956277062172696) (lf 10738581644) (lf 10738581644)) (node (lf 135801968418983) (lf 860278797688422412) (lf 135801968418983) (lf 135801968418983)) (node (lf 9445746397716005191840) (lf 76971183046668) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 2105535)) (node (node (lf 85835946946058649289785356) (lf 8855274910680699322396) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564847) (lf 1099000915765919782) (lf 1564847) (lf 1564847)) (node (lf 1117024664621449384) (lf 1044928579017981988) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3227943)) (node (node (lf 88859811084653856798556166) (lf 7600923345159537033262) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129757137633420) (lf 1062960569982378058) (lf 129757137633420) (lf 129757137633420)) (node (lf 7852679219) (lf 846770192460939306) (lf 7852679219) (lf 7852679219)) (lf 3408225))) (node (node (node (lf 11208351879) (lf 927841589735833654) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122137102) (lf 9150593980134220103758) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 104576584825608357357895706) (lf 1044909887320424456) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 8117414167024857743410) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161240211) (lf 1135007169977434136) (lf 14161240211) (lf 14161240211)) (node (lf 11511056563710617518104) (lf 105013292957716) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1925283) (lf 8707709956493916209164) (lf 1925283) (lf 1925283)) (lf 8658034801)) (node (node (lf 221199) (lf 8855446047466539712540) (lf 221199) (lf 221199)) (node (lf 1876165) (lf 115461539381296) (lf 1876165) (lf 1876165)) (node (lf 8389501029) (lf 5369167908) (lf 8389501029) (lf 8389501029)) (lf 3211577)) (node (node (lf 57727112241189) (lf 8855446057362144362542) (lf 57727112241189) (lf 57727112241189)) (node (lf 12470404365078690807826) (lf 1098997064119607384) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1675405039932162148) (lf 7231970447087142141994) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3482023))) (node (node (node (lf 9597722763) (lf 1080969474624847936) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446953) (lf 9298276025712291807322) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101305051) (lf 7748299120674179547148) (lf 15101305051) (lf 15101305051)) (node (lf 114852565098911132447113276) (lf 1062964968028782648) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5838921751) (lf 1008923970718318616) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029098) (lf 12818251812) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443613413) (lf 9003074034455920082956) (lf 16443613413) (lf 16443613413)) (lf 9482761497348356702400)) (node (node (lf 1826967) (lf 9150404808059149271080) (lf 1826967) (lf 1826967)) (node (lf 7047159889) (lf 122608700391480) (lf 7047159889) (lf 7047159889)) (node (lf 16175194343) (lf 972885277557686308) (lf 16175194343) (lf 16175194343)) (lf 3178821)) (node (node (lf 57728185999369) (lf 9298023804341949300790) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832787653) (lf 7748263089678137262088) (lf 14832787653) (lf 14832787653)) (node (lf 16980549861) (lf 9003001993354556440618) (lf 16980549861) (lf 16980549861)) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 136350381572120) (lf 1204359) (lf 1204359)) (node (lf 8633913991695749628042) (lf 9150593969139103825978) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1098999269854576788) (lf 1062924286098178056) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 66528306077753) (lf 1098981670956531760) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1433743) (lf 1008892084880637976) (lf 1433743) (lf 1433743)) (node (lf 12617924756) (lf 1004418174752014344) (lf 12617924756) (lf 12617924756)) (node (lf 1827035) (lf 765688906225369100) (lf 1827035) (lf 1827035)) (node (lf 1056863) (lf 8707908145663846449220) (lf 1056863) (lf 1056863))) (node (node (lf 10537361547) (lf 7600842270470639566876) (lf 10537361547) (lf 10537361547)) (node (lf 139100906021021) (lf 134153237332004) (lf 139100906021021) (lf 139100906021021)) (node (lf 136905372803303) (lf 91264834125860) (lf 136905372803303) (lf 136905372803303)) (lf 3440925)) (node (node (lf 352291) (lf 8855419032465845207080) (lf 352291) (lf 352291)) (node (lf 15906611403) (lf 990899676537126980) (lf 15906611403) (lf 15906611403)) (node (lf 132507192107241) (lf 91264834207782) (lf 132507192107241) (lf 132507192107241)) (lf 3359063))) (node (node (node (lf 9463472261) (lf 1116985077504344104) (lf 9463472261) (lf 9463472261)) (node (lf 7315267597) (lf 8855446067257749012544) (lf 7315267597) (lf 7315267597)) (node (lf 8120967257) (lf 882780298319101960) (lf 8120967257) (lf 8120967257)) (node (lf 1153058410315284712) (lf 1098993765584617520) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1543675923) (lf 837765192095219736) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220062870) (lf 882782499154460684) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 942181) (lf 846753699786588172) (lf 942181) (lf 942181)) (lf 2056383)) (node (node (lf 85837127663781805736230924) (lf 7896071240443822080028) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 96718788228421268288241712) (lf 972882534281707562) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16846266603) (lf 3758489636) (lf 16846266603) (lf 16846266603)) (lf 3457325)) (node (node (lf 100616656707719) (lf 9150449847353957941294) (lf 100616656707719) (lf 100616656707719)) (node (lf 16040714443) (lf 972892974609006674) (lf 16040714443) (lf 16040714443)) (node (lf 16443662547) (lf 972870983906361386) (lf 16443662547) (lf 16443662547)) (lf 3514795))) (node (node (node (lf 1368199) (lf 1135007172595253302) (lf 1368199) (lf 1368199)) (node (lf 1071961176664260774) (lf 8265123247394833252438) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029675162) (lf 846751502105542664) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 1062952873400696888) (lf 16846250203) (lf 16846250203))) (node (node (lf 1243008891927830546) (lf 1116994970222805016) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 33539064487979) (lf 945837291984273428) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852597349) (lf 9002920912068589207564) (lf 7852597349) (lf 7852597349)) (lf 8657969217)) (node (node (lf 86441664369572614215221262) (lf 9298275991627431346204) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15503908999) (lf 127556167467056) (lf 15503908999) (lf 15503908999)) (node (lf 16980484331) (lf 127550328602660) (lf 16980484331) (lf 16980484331)) (lf 3391803)) (node (node (lf 31338833174537) (lf 9298239972726016966702) (lf 31338833174537) (lf 31338833174537)) (node (lf 16309215443) (lf 1062970465587028060) (lf 16309215443) (lf 16309215443)) (node (lf 16712114419) (lf 8560136020396645777450) (lf 16712114419) (lf 16712114419)) (lf 3277173))) (node (node (node (lf 11476787339) (lf 1080977171206242382) (lf 11476787339) (lf 11476787339)) (node (lf 11289920815357025861650) (lf 107764958093380) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14832853149) (lf 765688905285795852) (lf 14832853149) (lf 14832853149)) (node (lf 139105067180221) (lf 1062968266563715128) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14429642887) (lf 1117012562409111576) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 107758515421220) (lf 1548349) (lf 1548349)) (node (lf 1892455) (lf 945837291111481364) (lf 1892455) (lf 1892455)) (lf 3293443)) (node (node (lf 1318945) (lf 9150422822457658785832) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 120952655151160) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 945866977925742628) (lf 16040943791) (lf 16040943791)) (lf 3342661)) (node (node (lf 15570641062) (lf 8265123229802647207990) (lf 15570641062) (lf 15570641062)) (node (lf 14161584277) (lf 666607514862911496) (lf 14161584277) (lf 14161584277)) (node (lf 8121147447) (lf 882803388063301680) (lf 8121147447) (lf 8121147447)) (lf 3539325))))) (node (node (node (node (node (lf 90117) (lf 3473791) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 9298167919530025418806) (lf 1400875) (lf 1400875)) (node (lf 16443449541) (lf 765686706262540296) (lf 16443449541) (lf 16443449541)) (node (lf 16712130743) (lf 115454224302128) (lf 16712130743) (lf 16712130743))) (node (node (lf 1155085) (lf 1080987066810892384) (lf 1155085) (lf 1155085)) (node (lf 16308986035) (lf 666607518017028104) (lf 16308986035) (lf 16308986035)) (node (lf 15101304989) (lf 909804095509135372) (lf 15101304989) (lf 15101304989)) (node (lf 139104664527037) (lf 1062977062656868408) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 48932092846101) (lf 1117024657037197336) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389107771) (lf 115461539381284) (lf 8389107771) (lf 8389107771)) (node (lf 15638257831) (lf 81369229557780) (lf 15638257831) (lf 15638257831)) (lf 3260685)) (node (node (lf 6509830169) (lf 8265006128515753967656) (lf 6509830169) (lf 6509830169)) (node (lf 99740291233317385788735498) (lf 134155384815672) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 129749620490276) (lf 1974385) (lf 1974385)) (lf 3342667))) (node (node (node (lf 729663413244969092) (lf 927831143905607708) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 4093992997) (lf 8855365002464456196160) (lf 4093992997) (lf 4093992997)) (node (lf 16577667287) (lf 8707610875103090622472) (lf 16577667287) (lf 16577667287)) (node (lf 113643749955258445950812216) (lf 1044942872669356080) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13892706439) (lf 819747494782369816) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 1044957718224109576) (lf 1499191) (lf 1499191)) (node (lf 53332555735073) (lf 7969759128750899150860) (lf 53332555735073) (lf 53332555735073)) (node (lf 974943) (lf 1062977062656868432) (lf 974943) (lf 974943))) (node (node (lf 12550627467) (lf 8043600157037493141532) (lf 12550627467) (lf 12550627467)) (node (lf 532543) (lf 1004400584578973734) (lf 532543) (lf 532543)) (node (lf 136904835899561) (lf 93462246801444) (lf 136904835899561) (lf 136904835899561)) (lf 3178789)) (node (node (lf 2751766533) (lf 9150666016837537234984) (lf 2751766533) (lf 2751766533)) (node (lf 15906414733) (lf 1098986074036666436) (lf 15906414733) (lf 15906414733)) (node (lf 140753663541484) (lf 1044926379994841126) (lf 140753663541484) (lf 140753663541484)) (lf 3178845))) (node (node (node (lf 13221666949) (lf 963865988708352046) (lf 13221666949) (lf 13221666949)) (node (lf 11068532865974057385996) (lf 9298276011418640646208) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 16711885015) (lf 1044909887320358920) (lf 16711885015) (lf 16711885015)) (node (lf 2056315) (lf 1062970465587003440) (lf 2056315) (lf 2056315))) (node (node (lf 10134659219) (lf 1116988373152940056) (lf 10134659219) (lf 10134659219)) (node (lf 31339772715033) (lf 1004423672578670604) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925349) (lf 990868890009927692) (lf 1925349) (lf 1925349)) (lf 1958079)) (node (node (lf 8117288054694580748428) (lf 9298023790048298139676) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1153027620231151776) (lf 12818251824) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16846250187) (lf 118753161773092) (lf 16846250187) (lf 16846250187)) (lf 3162419)) (node (node (lf 8486285992611741450374) (lf 9298086850338686091310) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62128917192783) (lf 1062964968028889170) (lf 62128917192783) (lf 62128917192783)) (node (lf 16309182643) (lf 846770192461004842) (lf 16309182643) (lf 16309182643)) (lf 3211625))) (node (node (node (lf 11342520455) (lf 1080966176089964602) (lf 11342520455) (lf 11342520455)) (node (lf 7583703087) (lf 9150593984532266614870) (lf 7583703087) (lf 7583703087)) (node (lf 53332555816989) (lf 8117477194329896861704) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366109) (lf 118753162035256) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1220755) (lf 1080969471201902616) (lf 1220755) (lf 1220755)) (node (lf 103916399648939) (lf 1062930883168428052) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315693605) (lf 8560235083095773691916) (lf 7315693605) (lf 7315693605)) (lf 17249050817)) (node (node (lf 1826977) (lf 8855220874082240544808) (lf 1826977) (lf 1826977)) (node (lf 126458200178822) (lf 882810542271004722) (lf 126458200178822) (lf 126458200178822)) (node (lf 1135039063399416036) (lf 945859281344233508) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3375425)) (node (node (lf 57727649128485) (lf 8855274924974350483510) (lf 57727649128485) (lf 57727649128485)) (node (lf 133605361377491) (lf 1099005860212703327) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028069) (lf 8707746001783609655338) (lf 139104933028069) (lf 139104933028069)) (lf 3408249)))) (node (node (node (node (lf 155659) (lf 92369915805720) (lf 155659) (lf 155659)) (node (lf 102816082649227) (lf 9298023806540972556346) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832672917) (lf 882780298319003656) (lf 14832672917) (lf 14832672917)) (node (lf 16577781943) (lf 134148203675696) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537246853) (lf 756690501989793816) (lf 10537246853) (lf 10537246853)) (node (lf 133602945163411) (lf 1004393985495842824) (lf 133602945163411) (lf 133602945163411)) (node (lf 16980353181) (lf 990868890009763852) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345000124) (lf 8560172059089269456956) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 84628054252200188107210760) (lf 6862945485923151052828) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723839311901) (lf 122610042732580) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577781927) (lf 945837291111841812) (lf 16577781927) (lf 16577781927)) (lf 3277077)) (node (node (lf 15100813469) (lf 8265069178910537269288) (lf 15100813469) (lf 15100813469)) (node (lf 15772377291) (lf 909834883244310596) (lf 15772377291) (lf 15772377291)) (node (lf 62129454063665) (lf 1062968266563715108) (lf 62129454063665) (lf 62129454063665)) (lf 3211601))) (node (node (node (lf 4630585349) (lf 1134996726765027356) (lf 4630585349) (lf 4630585349)) (node (lf 7315365931) (lf 8265105220901695832128) (lf 7315365931) (lf 7315365931)) (node (lf 1777753) (lf 7231889363602151653384) (lf 1777753) (lf 1777753)) (node (lf 136905775554793) (lf 1098989367538040880) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 87970460827784) (lf 963862685005709336) (lf 87970460827784) (lf 87970460827784)) (node (lf 93696104730989123407757334) (lf 666609717040283660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 141302345474265) (lf 76969572433932) (lf 141302345474265) (lf 141302345474265)) (node (lf 2105591) (lf 9003074072938827055186) (lf 2105591) (lf 2105591))) (node (node (lf 1286173) (lf 9297978754052024352796) (lf 1286173) (lf 1286173)) (node (lf 1581247) (lf 1044957720237375526) (lf 1581247) (lf 1581247)) (node (lf 1080992019110461608) (lf 945849385739436068) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3326245)) (node (node (lf 56628540203047) (lf 9150404811357684154414) (lf 56628540203047) (lf 56628540203047)) (node (lf 129755929673868) (lf 1004421477716131914) (lf 129755929673868) (lf 129755929673868)) (node (lf 7986913395) (lf 1044926379995037734) (lf 7986913395) (lf 7986913395)) (lf 3293533))) (node (node (node (lf 10134560903) (lf 1116988376039227438) (lf 10134560903) (lf 10134560903)) (node (lf 25841409253391) (lf 9150548944137946316878) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133398278219) (lf 74772159856648) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 1099008059235991600) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013723795) (lf 1008906378532012056) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023593) (lf 1098955282677751820) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990887) (lf 7231970430594467725324) (lf 1990887) (lf 1990887)) (lf 8658067569)) (node (node (lf 270351) (lf 8265123215508996046876) (lf 270351) (lf 270351)) (node (lf 680003) (lf 5369225264) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 134148203610148) (lf 1941613) (lf 1941613)) (lf 3359031)) (node (node (lf 26940786663461) (lf 8265123225404600696878) (lf 26940786663461) (lf 26940786663461)) (node (lf 63228026216531) (lf 1044957723592818776) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867109) (lf 1044928579018096682) (lf 68727597867109) (lf 68727597867109)) (lf 3375473))) (node (node (node (lf 2885787659) (lf 963875879145463872) (lf 2885787659) (lf 2885787659)) (node (lf 4362477609) (lf 9298167939321234718810) (lf 4362477609) (lf 4362477609)) (node (lf 1567305453124927516) (lf 8707908112678497615880) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 114852675792889672658419772) (lf 972892974139195448) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237015) (lf 1008919572671741976) (lf 1237015) (lf 1237015)) (node (lf 138001394393259) (lf 105014769303588) (lf 138001394393259) (lf 138001394393259)) (node (lf 15906709733) (lf 9003001976861882023948) (lf 15906709733) (lf 15906709733)) (lf 17248952545)) (node (node (lf 1826971) (lf 7600878305864728363048) (lf 1826971) (lf 1826971)) (node (lf 7047159877) (lf 1098976173398679602) (lf 7047159877) (lf 7047159877)) (node (lf 7449927759) (lf 1062952873400696868) (lf 7449927759) (lf 7449927759)) (lf 3506497)) (node (node (lf 31339370061833) (lf 8265006136212335362102) (lf 31339370061833) (lf 31339370061833)) (node (lf 14564352197) (lf 630578717038575624) (lf 14564352197) (lf 14564352197)) (node (lf 16712114405) (lf 8560262121186212380714) (lf 16712114405) (lf 16712114405)) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 119857706909720) (lf 1204357) (lf 1204357)) (node (lf 1053944579064422562) (lf 8855419042361449857082) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1098999269854691476) (lf 972852292208590856) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 66528440393785) (lf 990895278289027120) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5301985295) (lf 864776894657298456) (lf 5301985295) (lf 5301985295)) (node (lf 16443220147) (lf 882780300131205128) (lf 16443220147) (lf 16443220147)) (node (lf 778327) (lf 8560036924712169029644) (lf 778327) (lf 778327)) (node (lf 1056891) (lf 8707908141265799938108) (lf 1056891) (lf 1056891))) (node (node (lf 6107144219) (lf 9150341751067296202780) (lf 6107144219) (lf 6107144219)) (node (lf 139101174472891) (lf 127550328922148) (lf 139101174472891) (lf 139101174472891)) (node (lf 8121098345) (lf 91262686642212) (lf 8121098345) (lf 8121098345)) (lf 3490073)) (node (node (lf 1335331) (lf 8855401018067335692328) (lf 1335331) (lf 1335331)) (node (lf 14832722117) (lf 1004418178778546244) (lf 14832722117) (lf 14832722117)) (node (lf 111225898279995991998988336) (lf 1099008059235991588) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3227987))) (node (node (node (lf 2483200005) (lf 963862690173468712) (lf 2483200005) (lf 2483200005)) (node (lf 7315267621) (lf 8855419045659984740416) (lf 7315267621) (lf 7315267621)) (node (lf 8120901719) (lf 8707628889501600137224) (lf 8120901719) (lf 8120901719)) (node (lf 136905641238745) (lf 127550328799280) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10738581640) (lf 1116985074618007576) (lf 10738581640) (lf 10738581640)) (node (lf 855784546461073558) (lf 765688908842614796) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1153045214564941984) (lf 972854491231944716) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 2056439)) (node (node (lf 85837127663781805736280084) (lf 9150422815860589019164) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581121) (lf 105014769352746) (lf 1581121) (lf 1581121)) (node (lf 7315742795) (lf 1062942977795899428) (lf 7315742795) (lf 7315742795)) (lf 3260711)) (node (node (lf 100617059377319) (lf 8043645202929371578414) (lf 100617059377319) (lf 100617059377319)) (node (lf 1695823) (lf 1098989367538212938) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 882798990016774186) (lf 7718199347) (lf 7718199347)) (lf 3440993))) (node (node (node (lf 1171591) (lf 1008906383028650038) (lf 1171591) (lf 1171591)) (node (lf 96218744414351) (lf 9298167932724164952142) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410684874907) (lf 1062924286098341896) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 1062947375842721842) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161436819) (lf 864793387331960856) (lf 14161436819) (lf 14161436819)) (node (lf 11511308765289750265880) (lf 882810540257738772) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1990819) (lf 8707745985290935238668) (lf 1990819) (lf 1990819)) (lf 8658034785)) (node (node (lf 778267) (lf 9150593952646429409308) (lf 778267) (lf 778267)) (node (lf 1613957) (lf 115455096930352) (lf 1613957) (lf 1613957)) (node (lf 13429788193594314408036) (lf 115454224302116) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277113)) (node (node (lf 31339370061863) (lf 9150593962542034059310) (lf 31339370061863) (lf 31339370061863)) (node (lf 12470512451469747699730) (lf 1099000919121363032) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1675407238955417700) (lf 846770193803214890) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3506545))) (node (node (node (lf 10403029131) (lf 1116998271643877440) (lf 10403029131) (lf 10403029131)) (node (lf 11216124835161333678120) (lf 9150666047623862812768) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1810651) (lf 8117234002149041668108) (lf 1810651) (lf 1810651)) (node (lf 114852675792886373586534460) (lf 1098993765584617528) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12282159251) (lf 1080981565829988376) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 14965735460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906676933) (lf 765693303332306964) (lf 15906676933) (lf 15906676933)) (lf 3187075)) (node (node (lf 1564815) (lf 9297978760649094119464) (lf 1564815) (lf 1564815)) (node (lf 5973352457) (lf 118760074313784) (lf 5973352457) (lf 5973352457)) (node (lf 16175194319) (lf 1044942872669356068) (lf 16175194319) (lf 16175194319)) (lf 3195205)) (node (node (lf 89464347826477860678565896) (lf 8265069186607118663734) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 16443482323) (lf 8117197971152999383048) (lf 16443482323) (lf 16443482323)) (node (lf 2072821) (lf 8707908131370195288106) (lf 2072821) (lf 2072821)) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 138549404860440) (lf 1335431) (lf 1335431)) (node (lf 3288686629) (lf 9150666026733141884986) (lf 3288686629) (lf 3288686629)) (node (lf 1761367) (lf 747672308155727880) (lf 1761367) (lf 1761367)) (node (lf 66528305946681) (lf 107757508788272) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1695887) (lf 1080949679992307736) (lf 1695887) (lf 1695887)) (node (lf 16376103090) (lf 972852292678778888) (lf 16376103090) (lf 16376103090)) (node (lf 1827031) (lf 6936741460621285212172) (lf 1827031) (lf 1827031)) (node (lf 1007735) (lf 9003074065242245660740) (lf 1007735) (lf 1007735))) (node (node (lf 12550643867) (lf 8264925057125391384604) (lf 12550643867) (lf 12550643867)) (node (lf 12953559197) (lf 134148203995172) (lf 12953559197) (lf 12953559197)) (node (lf 132506789404841) (lf 1044926379994693668) (lf 132506789404841) (lf 132506789404841)) (lf 3490077)) (node (node (lf 417827) (lf 9150566937645734903848) (lf 417827) (lf 417827)) (node (lf 14832722061) (lf 1044942872669577284) (lf 14832722061) (lf 14832722061)) (node (lf 141303419347177) (lf 1044926379994775590) (lf 141303419347177) (lf 141303419347177)) (lf 3424599))) (node (node (node (lf 10000343173) (lf 819750800632234030) (lf 10000343173) (lf 10000343173)) (node (lf 4093943821) (lf 9150593972437638709312) (lf 4093943821) (lf 4093943821)) (node (lf 6510288921) (lf 74772159791112) (lf 6510288921) (lf 6510288921)) (node (lf 1153058410315284696) (lf 1044953867785797680) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1812111379) (lf 864786790262095896) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 909804096918732812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942183) (lf 882782497342423052) (lf 942183) (lf 942183)) (lf 2023663)) (node (node (lf 103914386186381) (lf 8043645193033766928412) (lf 103914386186381) (lf 103914386186381)) (node (lf 96718788228421268288241696) (lf 1004423674591936554) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726091) (lf 103358119936036) (lf 15906726091) (lf 15906726091)) (lf 3359023)) (node (node (lf 127005875314855) (lf 9298023799943902789678) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893197967) (lf 1004421478253002834) (lf 13893197967) (lf 13893197967)) (node (lf 16443662515) (lf 990885382684278826) (lf 16443662515) (lf 16443662515)) (lf 3539297))) (node (node (node (lf 1122313) (lf 864793393975787578) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260750) (lf 8855419057754612645974) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956933029609626) (lf 8560136001704948105224) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 107757508788280) (lf 16846250171) (lf 16846250171))) (node (node (lf 1243006692703223812) (lf 1135009369000722456) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 94902964506261946789871642) (lf 972858889748545556) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7047258181) (lf 945832893065330700) (lf 7047258181) (lf 7047258181)) (lf 8657838145)) (node (node (lf 1319067) (lf 6715398561528040243240) (lf 1319067) (lf 1319067)) (node (lf 15436792014) (lf 127550328922160) (lf 15436792014) (lf 15436792014)) (node (lf 139104396091621) (lf 129749620293668) (lf 139104396091621) (lf 139104396091621)) (lf 3440955)) (node (node (lf 57728185999399) (lf 9298276001523035996206) (lf 57728185999399) (lf 57728185999399)) (node (lf 14430134419) (lf 1062972122370768988) (lf 14430134419) (lf 14430134419)) (node (lf 16712114419) (lf 8707709972986590625834) (lf 16712114419) (lf 16712114419)) (lf 3309941))) (node (node (node (lf 11476885643) (lf 1008923975214694486) (lf 11476885643) (lf 11476885643)) (node (lf 12550856883) (lf 118760074371160) (lf 12550856883) (lf 12550856883)) (node (lf 1843421) (lf 76969035464716) (lf 1843421) (lf 1843421)) (node (lf 141304224719085) (lf 1098997064119550008) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429905047) (lf 1135026961187029016) (lf 14429905047) (lf 14429905047)) (node (lf 4362575931) (lf 122608700391460) (lf 4362575931) (lf 4362575931)) (node (lf 7047274535) (lf 990873288056274964) (lf 7047274535) (lf 7047274535)) (lf 3318163)) (node (node (lf 2214830105) (lf 9297996775047603634216) (lf 2214830105) (lf 2214830105)) (node (lf 12175328519692063694914) (lf 127550328922168) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911055) (lf 990902974870536228) (lf 16040911055) (lf 16040911055)) (lf 3162443)) (node (node (lf 127554691580040) (lf 9150566945342316298294) (lf 127554691580040) (lf 127554691580040)) (node (lf 16443400341) (lf 7453151213295266594824) (lf 16443400341) (lf 16443400341)) (node (lf 7986667575) (lf 97861903990832) (lf 7986667575) (lf 7986667575)) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 3959808043) (lf 9150666024534118629430) (lf 3959808043) (lf 3959808043)) (node (lf 14564237461) (lf 74770012209160) (lf 14564237461) (lf 14564237461)) (node (lf 16577880279) (lf 118753161838640) (lf 16577880279) (lf 16577880279))) (node (node (lf 1206980094170578948) (lf 1117015863829921888) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16308920467) (lf 1004384089891045384) (lf 16308920467) (lf 16308920467)) (node (lf 2072797) (lf 76971182948364) (lf 2072797) (lf 2072797)) (node (lf 139104127525053) (lf 1099005860212703288) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 48932092846089) (lf 1135039055815114776) (lf 48932092846089) (lf 48932092846089)) (node (lf 68723570860061) (lf 115455096930340) (lf 68723570860061) (lf 68723570860061)) (node (lf 1958119) (lf 1098959680723877908) (lf 1958119) (lf 1958119)) (lf 3293453)) (node (node (lf 6510092321) (lf 8855301938875533361192) (lf 6510092321) (lf 6510092321)) (node (lf 14698537163) (lf 882810542942093372) (lf 14698537163) (lf 14698537163)) (node (lf 62129722695761) (lf 990907372917112868) (lf 62129722695761) (lf 62129722695761)) (lf 3359055))) (node (node (node (lf 1089541) (lf 981874339434151964) (lf 1089541) (lf 1089541)) (node (lf 2885984269) (lf 9150512907644345892928) (lf 2885984269) (lf 2885984269)) (node (lf 14564384919) (lf 765686706665242632) (lf 14564384919) (lf 14564384919)) (node (lf 113643491687329514818043960) (lf 1062957271447273520) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 13892968591) (lf 837761893560287256) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796967) (lf 1062924286098661384) (lf 31339772796967) (lf 31339772796967)) (node (lf 106390194929471084095537184) (lf 8560054939110678544396) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 909407) (lf 8560280157574954451026) (lf 909407) (lf 909407))) (node (node (lf 14698111115) (lf 8264961085922410414108) (lf 14698111115) (lf 14698111115)) (node (lf 516155) (lf 122606687027238) (lf 516155) (lf 516155)) (node (lf 136905372803241) (lf 846770192460890148) (lf 136905372803241) (lf 136905372803241)) (lf 3195173)) (node (node (lf 6778331173) (lf 9298239969427482083368) (lf 6778331173) (lf 6778331173)) (node (lf 15906611341) (lf 1098986069003329604) (lf 15906611341) (lf 15906611341)) (node (lf 140753663541480) (lf 1062940778772758566) (lf 140753663541480) (lf 140753663541480)) (lf 3195229))) (node (node (node (lf 1105927) (lf 981880387217866798) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 8043744299713359953998) (lf 1433647) (lf 1433647)) (node (lf 136904298930391) (lf 1062924286098276360) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389615723) (lf 1098999263142838320) (lf 8389615723) (lf 8389615723))) (node (node (lf 10403094675) (lf 1135002771930857496) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 1044912086343999500) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990885) (lf 1044912086343680012) (lf 1990885) (lf 1990885)) (lf 9445859000902036996286)) (node (node (lf 8117414157133615939732) (lf 8265069172313467502620) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 140750441922720) (lf 105015977410608) (lf 140750441922720) (lf 140750441922720)) (node (lf 16846250155) (lf 120952453464100) (lf 16846250155) (lf 16846250155)) (lf 3195187)) (node (node (lf 8486322021408760414342) (lf 8043744282121173909550) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7584096337) (lf 1098993765584724050) (lf 7584096337) (lf 7584096337)) (node (lf 9224480056519836713138) (lf 93463857528874) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3178861))) (node (node (node (lf 11342520453) (lf 1116994973108994106) (lf 11342520453) (lf 11342520453)) (node (lf 35737416622121) (lf 9298167937122211463254) (lf 35737416622121) (lf 35737416622121)) (node (lf 68725718605853) (lf 1044909887320621064) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366077) (lf 120952453726264) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537312389) (lf 1116998268757737496) (lf 10537312389) (lf 10537312389)) (node (lf 103916399648923) (lf 1098959680724262932) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852564549) (lf 9002956940865608237068) (lf 7852564549) (lf 7852564549)) (lf 17249018097)) (node (node (lf 1269911) (lf 9150368779262130241576) (lf 1269911) (lf 1269911)) (node (lf 5973352517) (lf 1004418177570586674) (lf 5973352517) (lf 5973352517)) (node (lf 1957999) (lf 972880879511109668) (lf 1957999) (lf 1957999)) (lf 3408193)) (node (node (lf 31338833158153) (lf 9150422830154240180278) (lf 31338833158153) (lf 31338833158153)) (node (lf 133605092909203) (lf 1099005867393450088) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980582645) (lf 972870983906623530) (lf 16980582645) (lf 16980582645)) (lf 3424633)))) (node (node (node (node (lf 77978150488493595035746308) (lf 95668450738200) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129205167055019) (lf 7896134307331279798330) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443285653) (lf 909801896485879816) (lf 16443285653) (lf 16443285653)) (node (lf 16577650871) (lf 882808885621522480) (lf 16577650871) (lf 16577650871))) (node (node (lf 1155205) (lf 783712100156669976) (lf 1155205) (lf 1155205)) (node (lf 133603213598867) (lf 105012487651336) (lf 133603213598867) (lf 133603213598867)) (node (lf 1826911) (lf 1044912086343516172) (lf 1826911) (lf 1826911)) (node (lf 9445872513899808129212) (lf 8707746011679214305340) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269787) (lf 7084306414808068325404) (lf 1269787) (lf 1269787)) (node (lf 8389107741) (lf 120959097602084) (lf 8389107741) (lf 8389107741)) (node (lf 1892519) (lf 1062930883168305172) (lf 1892519) (lf 1892519)) (lf 3293461)) (node (node (lf 1581217) (lf 8855364989270316662824) (lf 1581217) (lf 1581217)) (node (lf 14698504331) (lf 1004413780731969604) (lf 14698504331) (lf 14698504331)) (node (lf 111225898279995991999184976) (lf 1044956066809085988) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3260753))) (node (node (node (lf 1409392645) (lf 783718705078321192) (lf 1409392645) (lf 1409392645)) (node (lf 7315218445) (lf 8855401031261475225664) (lf 7315218445) (lf 7315218445)) (node (lf 6510288983) (lf 765686708812726280) (lf 6510288983) (lf 6510288983)) (node (lf 136905775456473) (lf 115454224498736) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 87970460827784) (lf 981877083783626776) (lf 87970460827784) (lf 87970460827784)) (node (lf 93696104730988573316399126) (lf 105012755988492) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1153045214564942040) (lf 846753699786522636) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105583) (lf 9003074076237361938520) (lf 2105583) (lf 2105583))) (node (node (lf 51129237020685) (lf 7084387479601361141788) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564859) (lf 1062954526560845862) (lf 1564859) (lf 1564859)) (node (lf 1117020816129425576) (lf 972870983906312228) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3162407)) (node (node (lf 88858040197222780681601030) (lf 7084387489496965791790) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129757137682572) (lf 990902975072010314) (lf 129757137682572) (lf 129757137682572)) (node (lf 8255348851) (lf 1062940778772955174) (lf 8255348851) (lf 8255348851)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 1135002774548742190) (lf 11208302727) (lf 11208302727)) (node (lf 61026049810471) (lf 9298122896727891165262) (lf 61026049810471) (lf 61026049810471)) (node (lf 104575551798932480008470554) (lf 972852292208754696) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599027) (lf 846774590507515954) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161207443) (lf 1080963973643681816) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023577) (lf 105013292859412) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892515) (lf 846753701128798220) (lf 1892515) (lf 1892515)) (lf 8658067553)) (node (node (lf 778273) (lf 8855419025868775440412) (lf 778273) (lf 778273)) (node (lf 1613893) (lf 12818448432) (lf 1613893) (lf 1613893)) (node (lf 8389501035) (lf 103358120001572) (lf 8389501035) (lf 8389501035)) (lf 3424567)) (node (node (lf 31338833174565) (lf 8855419035764380090414) (lf 31338833174565) (lf 31338833174565)) (node (lf 50033618214931) (lf 1062968272133914712) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250681444) (lf 1062942977796014122) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3441009))) (node (node (node (lf 5033271307) (lf 981890282822516800) (lf 5033271307) (lf 5033271307)) (node (lf 7583703081) (lf 9150666044325327929434) (lf 7583703081) (lf 7583703081)) (node (lf 1567320846489067548) (lf 666609713080860684) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 114852675792889672658288700) (lf 990907372917112888) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3691192343) (lf 1080977167783411736) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393243) (lf 12818186276) (lf 138001394393243) (lf 138001394393243)) (node (lf 16443580645) (lf 8707908114877520871436) (lf 16443580645) (lf 16443580645)) (lf 17248952513)) (node (node (lf 1237135) (lf 8264961092519480180776) (lf 1237135) (lf 1237135)) (node (lf 5973254153) (lf 107764957872184) (lf 5973254153) (lf 5973254153)) (node (lf 7449731119) (lf 1098981670956531748) (lf 7449731119) (lf 7449731119)) (lf 3522881)) (node (node (lf 57728186064937) (lf 8855301946572114755638) (lf 57728186064937) (lf 57728186064937)) (node (lf 16443449555) (lf 630578717843881992) (lf 16443449555) (lf 16443449555)) (node (lf 2040053) (lf 8707836073776157229098) (lf 2040053) (lf 2040053)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 123156241842200) (lf 1335429) (lf 1335429)) (node (lf 1053937981793255562) (lf 9150566947541339553850) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1098997070428668052) (lf 990866690986508296) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 66528440295481) (lf 1044938474622779440) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1171595) (lf 927827290380009496) (lf 1171595) (lf 1171595)) (node (lf 16443138197) (lf 1004410478170505224) (lf 16443138197) (lf 16443138197)) (node (lf 778319) (lf 8707610877302113878028) (lf 778319) (lf 778319)) (node (lf 1056887) (lf 1062957271447371844) (lf 1056887) (lf 1056887))) (node (node (lf 6107389979) (lf 9297915703657241051164) (lf 6107389979) (lf 6107389979)) (node (lf 12685107357) (lf 129755190755364) (lf 12685107357) (lf 12685107357)) (node (lf 7584161833) (lf 91263223513124) (lf 7584161833) (lf 7584161833)) (lf 3375389)) (node (node (lf 303139) (lf 9150548923247225389096) (lf 303139) (lf 303139)) (node (lf 15906463941) (lf 972885278027612228) (lf 15906463941) (lf 15906463941)) (node (lf 111225898279995991730552880) (lf 6936741474914936373286) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3277139))) (node (node (node (lf 4630683653) (lf 1008898686447255592) (lf 4630683653) (lf 4630683653)) (node (lf 4094042125) (lf 9150566950839874437184) (lf 4094042125) (lf 4094042125)) (node (lf 5973401625) (lf 74770549178376) (lf 5973401625) (lf 5973401625)) (node (lf 141303956185305) (lf 129749620490288) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10738565256) (lf 1134999473395925016) (lf 10738565256) (lf 10738565256)) (node (lf 1107989974220161190) (lf 105012756086796) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1153045214564909216) (lf 1044912086343614476) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 2056431)) (node (node (lf 85837127663781805736280076) (lf 9297996768450533867548) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222010417) (lf 860290894329774122) (lf 35738222010417) (lf 35738222010417)) (node (lf 7181262891) (lf 1098971775351734308) (lf 7181262891) (lf 7181262891)) (lf 3424553)) (node (node (lf 96218610196615) (lf 8265006131814288850990) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644900102929465358) (lf 122610042732624) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 909820588183650346) (lf 16577896691) (lf 16577896691)) (lf 3473761))) (node (node (node (lf 11208417415) (lf 1080963977066709046) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971431) (lf 9150666037728258162766) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956933029675210) (lf 1098953083654176776) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 882808885621522488) (lf 16846315739) (lf 16846315739))) (node (node (lf 7748434236364146507923) (lf 981886979388424216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511308769138242289688) (lf 909808494965243924) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1089999768121016482) (lf 7748542315054057996300) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 8658034753)) (node (node (lf 778263) (lf 9150666010240467468316) (lf 778263) (lf 778263)) (node (lf 15503909071) (lf 118760074313776) (lf 15503909071) (lf 15503909071)) (node (lf 139104396091627) (lf 118753161838628) (lf 139104396091627) (lf 139104396091627)) (lf 3309881)) (node (node (lf 26940786663433) (lf 9298167915131978907694) (lf 26940786663433) (lf 26940786663433)) (node (lf 12470512453668770955282) (lf 1044956066809110620) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1675407239156768868) (lf 7969840210036866383914) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 3539313))) (node (node (node (lf 11476770955) (lf 1135012670153392192) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 9298240000213807661152) (lf 1466419) (lf 1466419)) (node (lf 16980353243) (lf 8559955859918876213260) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245805) (lf 990910671452045368) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429642899) (lf 1117010363385823256) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 105015977410596) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443547845) (lf 909808493555646484) (lf 16443547845) (lf 16443547845)) (lf 3219847)) (node (node (lf 1826959) (lf 7084387486198430908456) (lf 1826959) (lf 1826959)) (node (lf 7047094281) (lf 118753631862840) (lf 7047094281) (lf 7047094281)) (node (lf 16175194287) (lf 1062957271447273508) (lf 16175194287) (lf 16175194287)) (lf 3260741)) (node (node (lf 128104447402121) (lf 8855364996966898057270) (lf 128104447402121) (lf 128104447402121)) (node (lf 14832787605) (lf 9002641686692668473352) (lf 14832787605) (lf 14832787605)) (node (lf 2007269) (lf 9003056036550084984874) (lf 2007269) (lf 2007269)) (lf 3416479)))) (node (node (node (node (lf 1204363) (lf 783715955829489692) (lf 1204363) (lf 1204363)) (node (lf 4094042155) (lf 9298276008120105762874) (lf 4094042155) (lf 4094042155)) (node (lf 103367511432038939215151126) (lf 747672308692598792) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66527500640313) (lf 945863679390810160) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11745222795) (lf 1116978477548142616) (lf 11745222795) (lf 11745222795)) (node (lf 16376021140) (lf 1004421473286946824) (lf 16376021140) (lf 16376021140)) (node (lf 1827023) (lf 7231889365801174908940) (lf 1827023) (lf 1827023)) (node (lf 1007727) (lf 990907372917112912) (lf 1007727) (lf 1007727))) (node (node (lf 14698127515) (lf 8855220867485170778140) (lf 14698127515) (lf 14698127515)) (node (lf 16980123837) (lf 134155384815652) (lf 16980123837) (lf 16980123837)) (node (lf 136904835915945) (lf 1062940778772611108) (lf 136904835915945) (lf 136904835915945)) (lf 3522845)) (node (node (lf 1368227) (lf 8855446054063609479208) (lf 1368227) (lf 1368227)) (node (lf 15906463885) (lf 1044957722250641476) (lf 15906463885) (lf 15906463885)) (node (lf 1153054011731837160) (lf 846767993437749286) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3359067))) (node (node (node (lf 13221568645) (lf 837765199141748782) (lf 13221568645) (lf 13221568645)) (node (lf 7315365925) (lf 9298167925027583557696) (lf 7315365925) (lf 7315365925)) (node (lf 66526963769369) (lf 945830694041813000) (lf 66526963769369) (lf 66526963769369)) (node (lf 1121531563521933528) (lf 1062968266563715120) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3422724115) (lf 927837185984806936) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558569) (lf 945832893937762316) (lf 35737953558569) (lf 35737953558569)) (node (lf 942187) (lf 76971183112204) (lf 942187) (lf 942187)) (lf 2023647)) (node (node (lf 103914654638221) (lf 8265006121918684200988) (lf 103914654638221) (lf 103914654638221)) (node (lf 96718788228421268288176160) (lf 1044928579018416170) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15906726059) (lf 107756703318052) (lf 15906726059) (lf 15906726059)) (lf 3408175)) (node (node (lf 100617059360903) (lf 8265069182209072152622) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071978770998050958) (lf 990907373118521426) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880243) (lf 1044928579018031146) (lf 16577880243) (lf 16577880243)) (lf 3309923))) (node (node (node (lf 1677795335) (lf 927843788759089210) (lf 1677795335) (lf 1677795335)) (node (lf 1071961176664227982) (lf 9150566962934502342742) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956382669815962) (lf 8707709954294892953608) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 972885277557686328) (lf 16846119099) (lf 16846119099))) (node (node (lf 1243008891726479364) (lf 927847081589604376) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 94905178124558541550665770) (lf 1004421474092253204) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7047258149) (lf 972854491232206860) (lf 7047258149) (lf 7047258149)) (lf 17249050873)) (node (node (lf 1319063) (lf 7084333443002902364200) (lf 1319063) (lf 1319063)) (node (lf 14362984582) (lf 129755190755376) (lf 14362984582) (lf 14362984582)) (node (lf 16175177957) (lf 134148203675684) (lf 16175177957) (lf 16175177957)) (lf 3473723)) (node (node (lf 57727112241161) (lf 7084387493895012302902) (lf 57727112241161) (lf 57727112241161)) (node (lf 16309248211) (lf 1098999263142862940) (lf 16309248211) (lf 16309248211)) (node (lf 16980549875) (lf 882798990822244394) (lf 16980549875) (lf 16980549875)) (lf 3342709))) (node (node (node (lf 13624369291) (lf 1008926174237950042) (lf 13624369291) (lf 13624369291)) (node (lf 12282388627) (lf 127558314950719) (lf 12282388627) (lf 12282388627)) (node (lf 16980386013) (lf 76969572335628) (lf 16980386013) (lf 16980386013)) (node (lf 141304224653533) (lf 1044956066809086008) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 963870385950048390) (lf 1080987063388209176) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738222026781) (lf 111063492804644) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040927463) (lf 1062930883167944724) (lf 16040927463) (lf 16040927463)) (lf 3211529)) (node (node (lf 4362346525) (lf 7600923341861002149928) (lf 4362346525) (lf 4362346525)) (node (lf 12175256455500754599946) (lf 127558314950712) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911023) (lf 115454224498724) (lf 16040911023) (lf 16040911023)) (lf 3195211)) (node (node (lf 127554691580040) (lf 9298140897932261146678) (lf 127554691580040) (lf 127554691580040)) (node (lf 14832836805) (lf 666607517010395144) (lf 14832836805) (lf 14832836805)) (node (lf 16712130803) (lf 103358120001584) (lf 16712130803) (lf 16712130803)) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 3539327) (lf 286725) (lf 286725)) (node (lf 7181033515) (lf 8265006138411358617658) (lf 7181033515) (lf 7181033515)) (node (lf 16443449493) (lf 74770549080072) (lf 16443449493) (lf 16443449493)) (node (lf 16577880247) (lf 127550328602672) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537246859) (lf 1135030262339436640) (lf 10537246859) (lf 10537246859)) (node (lf 102816619585683) (lf 74773166325768) (lf 102816619585683) (lf 102816619585683)) (node (lf 1810589) (lf 945832893064970252) (lf 1810589) (lf 1810589)) (node (lf 9445872513900345131228) (lf 1099008059235991608) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 84628054144109948558278664) (lf 1135043453861691416) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 4362575901) (lf 118760074313764) (lf 4362575901) (lf 4362575901)) (node (lf 16040911015) (lf 972858889278521364) (lf 16040911015) (lf 16040911015)) (lf 3326221)) (node (node (lf 1319069) (lf 9150449844055423057960) (lf 1319069) (lf 1319069)) (node (lf 15772278987) (lf 1004418178241675324) (lf 15772278987) (lf 15772278987)) (node (lf 62129722695729) (lf 1044950569250865188) (lf 62129722695729) (lf 62129722695729)) (lf 3440975))) (node (node (node (lf 1409359877) (lf 1008895937198424092) (lf 1409359877) (lf 1409359877)) (node (lf 7315218469) (lf 9298086860234290741312) (lf 7315218469) (lf 7315218469)) (node (lf 14430134423) (lf 765686707202113544) (lf 14430134423) (lf 14430134423)) (node (lf 113643749955258445145505848) (lf 1098986069003108400) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9597722761) (lf 864783491727163416) (lf 9597722761) (lf 9597722761)) (node (lf 65424633258023) (lf 1098953083654496264) (lf 65424633258023) (lf 65424633258023)) (node (lf 106390194929471084095471648) (lf 8707628891700623392780) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 115457138689183988937637950) (lf 9003002015344788996178) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698373275) (lf 8855256896282189807644) (lf 14698373275) (lf 14698373275)) (node (lf 516151) (lf 1004418176765280294) (lf 516151) (lf 516151)) (node (lf 1117024664621465828) (lf 882798990016725028) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3260709)) (node (node (lf 10773348921001831055364) (lf 9298275998224501112872) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129757137682628) (lf 945866978798223434) (lf 129757137682628) (lf 129757137682628)) (node (lf 140753663525096) (lf 8117414160427787976742) (lf 140753663525096) (lf 140753663525096)) (lf 3244381))) (node (node (node (lf 2617319431) (lf 1008901984982138926) (lf 2617319431) (lf 2617319431)) (node (lf 26941189349415) (lf 8265105228598277226574) (lf 26941189349415) (lf 26941189349415)) (node (lf 16711950553) (lf 1098953083654111240) (lf 16711950553) (lf 16711950553)) (node (lf 8389615707) (lf 1062977062656868400) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013707411) (lf 864791188308672536) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 1044957718492545036) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876131) (lf 1062926485121597452) (lf 1876131) (lf 1876131)) (lf 2105473)) (node (node (lf 8117414157133615939724) (lf 8855364982673246896156) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 565315) (lf 107764957872176) (lf 565315) (lf 565315)) (node (lf 15772246187) (lf 127550328537124) (lf 15772246187) (lf 15772246187)) (lf 3309875)) (node (node (lf 8486322024707295297670) (lf 8265105211006091182126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1513271053890756686) (lf 990910671653404760) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2007157) (lf 972870983906426922) (lf 2007157) (lf 2007157)) (lf 3260781))) (node (node (node (lf 92368171745412) (lf 1135009371618508858) (lf 92368171745412) (lf 92368171745412)) (node (lf 62125695688745) (lf 8855446081551400173658) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725987057693) (lf 1062924286098538504) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329235005) (lf 127550328799288) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1286293) (lf 1135012667535654936) (lf 1286293) (lf 1286293)) (node (lf 138001394393267) (lf 105014500835364) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852564517) (lf 8707836057283482812428) (lf 7852564517) (lf 7852564517)) (lf 17249018081)) (node (node (lf 1269903) (lf 9297942731852075089960) (lf 1269903) (lf 1269903)) (node (lf 7047094341) (lf 1004421476105519154) (lf 7047094341) (lf 7047094341)) (node (lf 7584211023) (lf 990895278289027108) (lf 7584211023) (lf 7584211023)) (lf 3440961)) (node (node (lf 57728185999397) (lf 9297996782744185028662) (lf 57728185999397) (lf 57728185999397)) (node (lf 1089990970954113170) (lf 1099008059235991647) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16980582645) (lf 1044928579018293290) (lf 16980582645) (lf 16980582645)) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 100066497314840) (lf 1106053) (lf 1106053)) (node (lf 129204361715851) (lf 8265105217603160948794) (lf 129204361715851) (lf 129204361715851)) (node (lf 1098999269854691524) (lf 74772159692808) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2039929) (lf 103359462211632) (lf 2039929) (lf 2039929))) (node (node (lf 1286285) (lf 819740897712504856) (lf 1286285) (lf 1286285)) (node (lf 8929061901273685835922) (lf 122604673695752) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 794719) (lf 1062926485121433612) (lf 794719) (lf 794719)) (node (lf 9335178535360133824700) (lf 1044938474622943292) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1946378259) (lf 8264898035527627112476) (lf 1946378259) (lf 1946378259)) (node (lf 12953559227) (lf 122610311200804) (lf 12953559227) (lf 12953559227)) (node (lf 1908841) (lf 8560235087493820203028) (lf 1908841) (lf 1908841)) (lf 3326229)) (node (node (lf 1843361) (lf 9150512894450206359592) (lf 1843361) (lf 1843361)) (node (lf 129207314800843) (lf 122608700489796) (lf 129207314800843) (lf 129207314800843)) (node (lf 111225898279995991999184944) (lf 1098999263142838308) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3162451))) (node (node (node (lf 2483134469) (lf 819747502097350696) (lf 2483134469) (lf 2483134469)) (node (lf 4094042149) (lf 9298122889031309770816) (lf 4094042149) (lf 4094042149)) (node (lf 66526963769431) (lf 7969759126551875895304) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956283625) (lf 118753162035248) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 9530605704) (lf 1008898681950502936) (lf 9530605704) (lf 9530605704)) (node (lf 100617327796375) (lf 76972189581324) (lf 100617327796375) (lf 100617327796375)) (node (lf 1013431976714764448) (lf 882782497342357516) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2105567) (lf 9003056064037875679324) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569877) (lf 8264979100320919928860) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564855) (lf 1098969576328912934) (lf 1564855) (lf 1564855)) (node (lf 1117024664621465768) (lf 990885382684229668) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3211559)) (node (node (lf 88859811120685952419553314) (lf 8264979110216524578862) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1062970471896088716) (lf 1044957722653294666) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7852679251) (lf 93462246850602) (lf 7852679251) (lf 7852679251)) (lf 3375457))) (node (node (node (lf 1122439) (lf 864791194952532022) (lf 1122439) (lf 1122439)) (node (lf 91277957943850287122169870) (lf 8265123242996786741326) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 104576584825608357357961242) (lf 990866690986672136) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 972875381952938034) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013756563) (lf 1116992771199516696) (lf 12013756563) (lf 12013756563)) (node (lf 66524279021593) (lf 81370236092436) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990891) (lf 8560136003903971360780) (lf 1990891) (lf 1990891)) (lf 8658067521)) (node (node (lf 221207) (lf 9150566931048665137180) (lf 221207) (lf 221207)) (node (lf 1459221259480481796) (lf 6375997488) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8389533805) (lf 107756703383588) (lf 8389533805) (lf 8389533805)) (lf 3506487)) (node (node (lf 22542605918217) (lf 9150566940944269787182) (lf 22542605918217) (lf 22542605918217)) (node (lf 12470512453668972421186) (lf 1062968266563772504) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1675407239156768882) (lf 1098971775351849002) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 3457393))) (node (node (node (lf 5033517067) (lf 1008911880586788928) (lf 5033517067) (lf 5033517067)) (node (lf 7583834161) (lf 9298239996915272777818) (lf 7583834161) (lf 7583834161)) (node (lf 15101305051) (lf 7453151215494289850380) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672121417788) (lf 1044950569250865208) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838675991) (lf 981902372551442456) (lf 5838675991) (lf 5838675991)) (node (lf 7010609527555859234970) (lf 105015306240036) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15638241477) (lf 9003056020057410568204) (lf 15638241477) (lf 15638241477)) (lf 17248821441)) (node (node (lf 1564823) (lf 8855256902879259574312) (lf 1564823) (lf 1564823)) (node (lf 7046995977) (lf 107758515421240) (lf 7046995977) (lf 7046995977)) (node (lf 16175194347) (lf 107757508788260) (lf 16175194347) (lf 16175194347)) (lf 3547567)) (node (node (lf 57727649128457) (lf 9150449851752004452406) (lf 57727649128457) (lf 57727649128457)) (node (lf 14564352149) (lf 6936606350433440595976) (lf 14564352149) (lf 14564352149)) (node (lf 16980549861) (lf 8560280135584721895466) (lf 16980549861) (lf 16980549861)) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 131952334995480) (lf 1138823) (lf 1138823)) (node (lf 1053944578863022218) (lf 8855446063959214129210) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1098999269451923604) (lf 1044909887320260616) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 66528306077785) (lf 1062952873400696880) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1171591) (lf 981870486713761816) (lf 1171591) (lf 1171591)) (node (lf 16443220117) (lf 945830694914506760) (lf 16443220117) (lf 16443220117)) (node (lf 1843423) (lf 765688905688498188) (lf 1843423) (lf 1843423)) (node (lf 1056879) (lf 8707836088069808390212) (lf 1056879) (lf 1056879))) (node (node (lf 10537361555) (lf 7084333436405832597532) (lf 10537361555) (lf 10537361555)) (node (lf 16980091067) (lf 129749620613156) (lf 16980091067) (lf 16980091067)) (node (lf 108807751488355205487820840) (lf 846767993437601828) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3391773)) (node (node (lf 319523) (lf 8265123222106065813544) (lf 319523) (lf 319523)) (node (lf 13624713357) (lf 1004421477313478724) (lf 13624713357) (lf 13624713357)) (node (lf 111225898279994892218925104) (lf 91263223595046) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3293523))) (node (node (node (lf 4630814725) (lf 1080956280485314600) (lf 4630814725) (lf 4630814725)) (node (lf 7315365937) (lf 9298140903429819285568) (lf 7315365937) (lf 7315365937)) (node (lf 66526426882073) (lf 846751500763267080) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445854497302812360920) (lf 134148203872304) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1204243) (lf 819750793317302296) (lf 1204243) (lf 1204243)) (node (lf 1107989974220161174) (lf 882810539720867852) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 843877) (lf 1062926485121531916) (lf 843877) (lf 843877)) (lf 2056415)) (node (node (lf 85837127663780156267462668) (lf 7600923335263932383260) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 96716463925156082222497824) (lf 882810541734133802) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040960235) (lf 97859890708516) (lf 16040960235) (lf 16040960235)) (lf 3162411)) (node (node (lf 127005338443943) (lf 8855301942174068244526) (lf 127005338443943) (lf 127005338443943)) (node (lf 12322920488879407095822) (lf 127558314950736) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 16846332147) (lf 93463857463338) (lf 16846332147) (lf 16846332147)) (lf 3490145))) (node (node (node (lf 1237127) (lf 1116992774085738550) (lf 1237127) (lf 1237127)) (node (lf 855780147877691534) (lf 9298239990318203011150) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191345281055680184474) (lf 7231970428395444469768) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 945859281344233528) (lf 16846315707) (lf 16846315707))) (node (node (lf 1220629) (lf 1008908577555300376) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 122605479264276) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 8117477196528920117260) (lf 1876069) (lf 1876069)) (lf 8657969249)) (node (node (lf 778255) (lf 9298239962830412316700) (lf 778255) (lf 778255)) (node (lf 15503843463) (lf 122610311200816) (lf 15503843463) (lf 15503843463)) (node (lf 16175177963) (lf 120952453529636) (lf 16175177963) (lf 16175177963)) (lf 3359035)) (node (node (lf 57727649128487) (lf 9150666020136072118318) (lf 57727649128487) (lf 57727649128487)) (node (lf 14698602707) (lf 1044957723861254236) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028083) (lf 8117414162626811232298) (lf 139104933028083) (lf 139104933028083)) (lf 3178869))) (node (node (node (lf 13624254603) (lf 1008919577168183374) (lf 13624254603) (lf 13624254603)) (node (lf 11289920813158002606098) (lf 9298276029010826690656) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16980353243) (lf 747674506507878412) (lf 16980353243) (lf 16980353243)) (node (lf 139105067180253) (lf 1044953867785797688) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12282159239) (lf 1008926169741606936) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 107764957872164) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1099008067021611204) (lf 81369229459476) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3285391)) (node (node (lf 8191210140627507527822) (lf 8855274917277769089064) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047159817) (lf 122610042732600) (lf 7047159817) (lf 7047159817)) (node (lf 16040943823) (lf 1098986069003108388) (lf 16040943823) (lf 16040943823)) (lf 3293509)) (node (node (lf 11342758024) (lf 8265105215404137693238) (lf 11342758024) (lf 11342758024)) (node (lf 16443400389) (lf 666607514057605128) (lf 16443400389) (lf 16443400389)) (node (lf 8121147479) (lf 97860293378096) (lf 8121147479) (lf 8121147479)) (lf 3506557)))) (node (node (node (node (lf 1335435) (lf 837759151358033948) (lf 1335435) (lf 1335435)) (node (lf 3288686605) (lf 7896134310629814681664) (lf 3288686605) (lf 3288686605)) (node (lf 12618104422856315822102) (lf 747672310303211528) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 113643749955258445950943320) (lf 972885277557686320) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 13892706443) (lf 1134992876326060056) (lf 13892706443) (lf 13892706443)) (node (lf 134153036513428) (lf 990866691188293640) (lf 134153036513428) (lf 134153036513428)) (node (lf 1843297) (lf 765688907835981836) (lf 1843297) (lf 1843297)) (node (lf 1007711) (lf 1062964968028782672) (lf 1007711) (lf 1007711))) (node (node (lf 12550627475) (lf 9297942725255005323292) (lf 12550627475) (lf 12550627475)) (node (lf 16980091037) (lf 860280998456541222) (lf 16980091037) (lf 16980091037)) (node (lf 136905372803301) (lf 93461709930532) (lf 136905372803301) (lf 136905372803301)) (lf 3359007)) (node (node (lf 1400995) (lf 9150593959243499175976) (lf 1400995) (lf 1400995)) (node (lf 15906611397) (lf 1062957277017636932) (lf 15906611397) (lf 15906611397)) (node (lf 1153054011731837160) (lf 91264834273318) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3391835))) (node (node (node (lf 10000375941) (lf 864786796906020910) (lf 10000375941) (lf 10000375941)) (node (lf 7315169293) (lf 9150666030031676768320) (lf 7315169293) (lf 7315169293)) (node (lf 8120901657) (lf 972852292208689160) (lf 8120901657) (lf 8120901657)) (node (lf 1153058410315186392) (lf 1098997064119550000) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 5570207763) (lf 1008901980485435416) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558553) (lf 972882532268441612) (lf 35737953558553) (lf 35737953558553)) (node (lf 106994141370981130044981282) (lf 945832893065134092) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2023615)) (node (node (lf 121508719730829) (lf 8855301932278463594524) (lf 121508719730829) (lf 121508719730829)) (node (lf 96718788228421268019740704) (lf 1098971775352168490) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040943819) (lf 5369102372) (lf 16040943819) (lf 16040943819)) (lf 3457327)) (node (node (lf 127005875364007) (lf 8855364992568851546158) (lf 127005875364007) (lf 127005875364007)) (node (lf 6510223439) (lf 1044950569250971730) (lf 6510223439) (lf 6510223439)) (node (lf 16846315731) (lf 1062942977795948586) (lf 16846315731) (lf 16846315731)) (lf 3342691))) (node (node (node (lf 2751668233) (lf 981886984287633466) (lf 2751668233) (lf 2751668233)) (node (lf 3288719401) (lf 9298140915524447191126) (lf 3288719401) (lf 3288719401)) (node (lf 1810525) (lf 8707745983091911983112) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 1044942872669356088) (lf 2072701) (lf 2072701))) (node (node (lf 1243008891927830532) (lf 981890277923356696) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 94905178124558541550665754) (lf 1044916484390510612) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852630117) (lf 1062926485121794060) (lf 7852630117) (lf 7852630117)) (lf 17249050865)) (node (node (lf 1319055) (lf 7600842277067709333544) (lf 1319055) (lf 1319055)) (node (lf 15436726406) (lf 134153237332016) (lf 15436726406) (lf 15436726406)) (node (lf 16980517101) (lf 882808885621522468) (lf 16980517101) (lf 16980517101)) (lf 3506491)) (node (node (lf 31339370061861) (lf 8043618185729653817398) (lf 31339370061861) (lf 31339370061861)) (node (lf 14698569875) (lf 1062977062656868447) (lf 14698569875) (lf 14698569875)) (node (lf 16980549875) (lf 7969876238833885413418) (lf 16980549875) (lf 16980549875)) (lf 3252619))) (node (node (node (lf 13624500363) (lf 1080983768276009050) (lf 13624500363) (lf 13624500363)) (node (lf 16308953267) (lf 127556167467103) (lf 16308953267) (lf 16308953267)) (node (lf 15101304989) (lf 846753699786424332) (lf 15101304989) (lf 15101304989)) (node (lf 141304224653501) (lf 1062970465587003448) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 31337759285257) (lf 1117015860944044056) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311931) (lf 111057050353700) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577798375) (lf 8707628896098669903892) (lf 16577798375) (lf 16577798375)) (lf 3293449)) (node (node (lf 6509830173) (lf 7896071247040891846696) (lf 6509830173) (lf 6509830173)) (node (lf 12175328513094792527882) (lf 129749620613176) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040714415) (lf 118753162035236) (lf 16040714415) (lf 16040714415)) (lf 3244363)) (node (node (lf 127554691580040) (lf 8855446061760190873654) (lf 127554691580040) (lf 127554691580040)) (node (lf 16443482329) (lf 8707529810309797806088) (lf 16443482329) (lf 16443482329)) (node (lf 16712130791) (lf 107756703383600) (lf 16712130791) (lf 16712130791)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p25665 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3216dc32505b50b7e19282de85c30c94170444f8922113a20ec4930839107e249841e876f12541db437d86920df21c0c34907010dee1a4837a87ab0d2c1ea44a5891e12927b5c4991ed53d960c28f649eb30cb47ac45a78932169a1a2c19106893d2e0ce8f4a9ea3067c7a84f45865a3d1279ec08f1e793c762778f1c9cbb1b6c72e4f7d831a3c9a78bc5c31e2d3c0e1a38f029ceb126473a4eeb86623baa12cc33104b108460cf8210842b067c10a4213833e084a22ac49908a90ad619782b485730cbc15c42bb865e0aea17bc32d05ed0bc619682f085df0cb417741c5833a07120e3c19d038d085e0cf82169d8701e476141c1833a0702214c49b08510ace19782b2856f0cbc15b428f83420a3a10cc19f04310d0619583408963125c2584ecf8ae63b3a22ec49908b9116624c845888af126422b445b8932116a257c497095d12b624b84ac8967125c2594f3b833e3cea77ec49b1df9371e1978dc69ef709dc78d80dc9ef31ecc388c7e70e211cd63f387348e9b1f9c3a64f779ee617427bac5750b3d3dce3bb87da9ee31c343ed4f6f8a16140c31c4f6d8aaa156c26a4f6b824a169a7b4c0590a1a0d8a7b3c0a1013a008a7b2c48f0db612927b1c33101323baa7b0c17d05fa3d7e08881329ebb049404a81769eb713ac296471d8ede1c727a9c1851ea53d6632982f08953123c2544f578a0614b27aac5710ade1352451c7b30fcb1f9c3f242c5858a3d5445382c111453d5616682c712d10b1616782c50596231a7a7c6ab0d661a1a4f7c9ef1e9d3d4e24786db094a39ac7654f518a8e1352179c32d05e527be4f782c9057e25c24f7c987058627ba7a7c8cf11660af44724f4d9e923d2e02681c49e93142c28386c484ef066c13b4f47846e090463d4f458ca60bca37fc7ad0dfd3d0e01d80669e830ae407b80669e7f14041af4f3d830e0c642458f3c85eb0cb417a4f3d8236051a79dc54700fe085a12ec33104b93ce612c8f378afa15e426a43458dde0d1279acd01186a04047024f33865a16dc2dd82f69e6300c41a7c4e1069d1dde3d687768e1b1eb4386470f8ec21c3a768c50d1da13cbe27585031e0d0ef624b809b07793cb637784b29e571b8c3464f298dde06441a14f27813202c2792c6e306850cf63668323030a0c2419e4f238ad2153c2c94f218d9e0cea78fc18d06853c762758d749e3702d43844f199e0e1b743624743831e3b8a05ac7ed0e8502be05a815f015d3a6e04d80ac9aef35dc27384e31d3535de6ba84df1aed3c5e06983e685530c9c1544e5d86463972145c0231daa0a2c15b4f1589363b5c011811702ed1cee3fe873a9e1705840b980ac9e131ec438bc7f50e2d3c1e327864d09a93c160c68ee3813202ca0e1c19d03853b460ce8ed09cf70cac37483449cf30cac1a24e77893a02947714e758caa0f7422c4e6b8ed61ede3dc87b69cc706340594e5d830a0cfa727c03f0186008a6aac32d0cb615bc3624d078bca1a2a660c099031a02aa626c4dd034d1bf639287ef0df91bde2ba85a28de71bcc73b8d5509d63c2a379cd550de613cc78546f38de61bdc62646418ca61b1231ec6410d5618f237dc553097a174a37bc36f1cb91bce37d8e790dee13cc37946fb9aaa3c1437bce631cf6013c2638d550df6397401e802319823c1c37b4cc18b5e16c473580d31c9d1bde6aa8cc11a0e00cc7318e7b032a135c0d387270dee1f6437d8e5d09e639e473a86630ba533066aa804f0df639742798e79098e00f40118b7316ee08fc7888cc09ceb39d41d0823f19811bee6aa8037032a135c78987770df61ca47844f13868e0d3a788c0a9014e030a787c04b009202a417481769e1b19942e94f0b9cf208cc7024e6389ea39741b38e629e133c1c0d346f38de63972783c1e31c09398637b87d90ba5371e30680fb056d1bce3798e6100fe01dc3bdcdc7198208946aa46f39e123c1c3b886f30ef60d1c2608069002e0d7c1d9837f0a6a371c03a8cc11aaa08c47024f09806e3552783c34709ae0d3a782c227047e371c03a8cc09e07139401a834e9e03166c2cc86c49dff02fc06e4efd8c1a03ec2144efb82fe0564252871f0ffa1eba77cc34b0b5e02fc1ea4ef781ba3bd6393870b8f921c2a779c62b0c5e1b12778c10b0c4e1fa638987b90fd13bbe2b985a29ddb057c0ae825d0d760ae2775c57504b93ba619380ed0bf20aac3138ee18e961ff43f045a78ca2116225ac4970969168631686350d8903162d086ad0b4d001e00380051dc1030e06280c302ed3b9e27784f31b213b963a187ed0fad3b8e2bf83bc8d230cc42bf825c84b70cc412d468f8d1e1aa43484ee18b6209da76fc49d07793b763f6877a8f870e8c6c147378fda1cda3cac6f70f291bd637a87c29db71dfc3ef87928e5f1cbc3f787448f8b1dec3f687c49db31fbc39742578662095a396c7ed0e593b5e07a80f900453b5607b80f300450d0e19583429da7168c27585a49da301640e24ecf89320e141de4ecd8eae1ff43f84ecb86460cf2764c06300ca008a763cca7192e08fc6df4ca7846608c410d8ca69d8b31ec6a4822d1a3d3b0e0ce825304213b066c58d430472322275fcd931a9608e46484e838b1616247414ebd833a132c14481c69d771ac4354811b05e53ae635886af1d6f014402a81769d6b090411b822b192d3ace1158237047a347a758c1850675) (q (ReplayFast.packedGroup 6 0x1d5c4a782e1021a116a083c18308ce3f243d987af0f621c443a687570fb23f1c50d89e50876153c82080ed020e3ac42e380d70d360a7413a82ac85570b1c07685f9055532d665a823f0472351a65accb504663232826d04d195608cc63e504d847e08e469c4cc7998e08c46ad504b9b22391c1188cec94c7298c47f843311e1298e21a843f14c5412628987e6889f191c22750479e76067c22e807b208b048401150438a9e3ac247ac43b11e93b067609043047e08cc65950439c7a08c467350418a9e19ca072c18301c940fe230889e91eb10e421688f4a07b17dc31140d181da40da066c0d1019a05da803c03d00cd1f7e79d8217003a01ec3ef900708b940ee0738140a073004400b8066a06f1b4c0c1843d01c9221632486471425090e04c818d205a020c8188a77061e2864324831b12a6044417c8099110a080c03a8f3b042e0b8481a8579048615143ab8a7304da1fc42a786cb133e19bc0da845f08ca0234534802307be115281ac18d20671bb473c5031863a3c9239ccf4b1e09090e18682031432085c08886490a7a0b843ae87390486153c539902f8dda1bda816c25b0d5a39e2815c32d023605da814c64b0c9229c2813c6ed1ddd409635486570cb63b4c26a5023920e118447c4091890e02440708022a0431b5c2a7864708c219ba7f4c2150aee3fa280fc3c114a129561df8a54a03b0894576501b9a7632b41128db0a00703c48014fa385f608147d1501985c23b2c80bc7590ec9405603a8ff58a7a08527c3c1851f0d14c6088864b08c60b847fa81348a5f14bc2608530837b02840de825ca0270f5c21450058afe4012808c545042d403e323866ea01b095c1058ed4a0170a1c7b347898f121ed2070c11701c2050a804c1b50af13ac63668eb0871b0e341eb86b308b1401e1eb80fca00b029412e50038bf60aa21c6c3d708ae10a41c68ed6a00339dc79d8f209fff0e34092845a9ff70e147fd47879ef21e1a7fec12102ed3fee35486ad08b63fe60b38ede9fe739e435586ad1fe53fde7d381349feb1c6c3af444f8226113a7f9c1b304ba05b415c4ff187ae3bf27f7c50d00b20d82790c0a51e413fb60478e9a9fa70cb47e94feb82ce02ca7f4c5471dbd3e563288f949eff06147bf4fe7874a12ca7f2cecb026a3f8e38d876a9fc31e643d784a89fbf1bb478f4fdd810e3c560458f149f8b04447e24fdb822e04640114fd9823e05da7e2c3051f893c960c68f249faf08146d84fd58c0a1b121dac56d07693f4e32b82f30b7b16f4362418983121bb41a14fd18ada08227e7c76b1f9b1edc2544fcb86161b3c7654fc988ce1b342534fc782223f1632482e09f8714f41094fc18dd6201a7dfc6cf1f753ef637685a49f773b2c33787d90ec93e0636f8f809f730f7c0114f798f36107a796cf2d0b2503962548f790215024604880e502853eae36c8faa89031b842408f408af3095c12e8579042d3ede02d80b29f6b0cec389810a9f673b5415c4fb181260eda7d6c6571f593ebe04b80b29f5b047c14682f69f573e3c7a385929f53049c22d4fa78e3a1fe27d2c23f193d3e8e08a864b05c13e86651823f1bd93e7e08a84509f3b01340e14eb19d62129a7cdc50303853e6624084b2900f062c4034f9782ce02b27cac38508b53e4e04781871f153ce632487ed0ad208143e5873b0eae3ce41044f91811e02c234bc3850b2f049c32e845a8b23165c34b85909f1f05f47c6c6d91d953e2e04d80b09f13026412d4f878db63b2a7c2c5610bde1a1a7c1cf0902693e062af8eee9e4702647914f7f8db63b2c73584a69ebb026c7674f4d822204d27a3c76d0fa93d060c784b29e5b3cb425447138e261daa79cc15105c13cbe2538f2d8f6e1f4a791c57504b53c862bf825a9df713bc280852c9ddb1e543ba4ee98c8e113a758c66f1a0f1f643d84c4d86560d124f7c08f0285201e24184b28e3f1c843d7400d801a1c7a402c4eb0a51200e23384a490031d5c16f428b865e0a2a3fec48f1df51fd61978f408fe70cc479c47ef833a3d323f6c6cb1e451f9e1638ee88fbf12647ae47d1847a3d1a162c2c513dd1ee624b8f2c8f5b067479747a186463c821a7c347069d0e0e0b08eec832b0654626433f8dba341a127c323067d0826194824e83330664104434986920e0a253c48f094d0aae19382aa835f065c0d741b1832e06c20d6c19703590946194825086ff0d241bf42ad864e0ab216ec32505b9069e0ca81a684f3066c13c476f86463ac219dc32306750ce61918338866f0c8c19b43d386960f4a1e7c34b079d0f461a583d0889b12442264451892211421dac49507691db63b7876c82b31ee40ac471b8f721c6a3b0c7b90f411c4e3dc87128e571d8439547078ec21c1a3a4c7610e9100363d6800c8f571eb43d547058f5a1c123cbc7ad0f2d1f3e3e887ce8f131f443c4473f8fa21cfa39cc7d10e711e6e3f3879a8fb31fd43f9479f8fea1e7a3acc7f50eb11c863fe87208df31ff437c479d8ffa1e723ccc7fd0f311e163fe87848eaf1ff43ab474b8ffa1d2a3e4c7c90fb11ea63e487a88ea71f243a947a78fbe1e9a3bfc7df0efd1d063ef87408f171fbc3c547518fde1d423c7c7ed0f1d1a9e40186a68fff201c35347fb8ffe1a9a3dfc8050d4d1ef640086a68e431fec35344bf8f7e12fa38fc7bd097d056639081588df31c7c0ac400d8df2) (ReplayFast.packedGroup 6 0x1d1c3cb843507a5001e5668a77054a001c0608b0316020fec0d6cb190d62058419786bf07ea0fbc58684b3160e18ec30d84a11401001e5668b01000e06b45c28b18835b29dc15285b10b59001e53b82a500022e1458c80070e8a3b643a88aed03a606b413082d0970b101c1b28b068b772ab45778035017a29dc1528aed03a616ec09580dd1f8e1c24575872d016a091c588c1af097609da2ddc0d7065a0cac14c829d0be60c822d6c27720521d1a115cb85155a08ac58c829315ea3f1c575821d15d908ae5c28aad04563f1c575422b970a2bdc2dd8aad0456419c5668035065a0cbc14780b716422c0c2d78b110ba22bf47818b150ef23c3438780dd01b605ec2d68af084572c8458185af099e4184575822b162a2e8c57ec3a5073a2c3457e806f0a6a112c1ea8edb07012e8e267906115d62c8458185af000a41ac566829115e22bd478987750f92174483e8aec8457133c8308aeb17462b34148822b15e92e8e5908b030b5e42243ed85d30cbe0cb419586650cc62bd48168b0c962342243ed45bb970a16ec2728af68b772e14590832d065e2bdc58c85bb051e0a5405b8b03159a00d426d84b9065a0cbc2dd828f00320a4c57a8b1115e22e8c384878f07a6106c7514ba381b60374081812f160e0ffc5864b85a0f613a427384e3156e2e8c5cf829320e62e12840cf130ef21cac01b81a7210229da83dd087210629dc01b907a8b5b171c5908275065a0cbc19582c7059a2774088841708be04d438a875705be25642d685d2a11705cc0b080b0a10f420c8439076a1131ddc7815077806e41da843ca7703962d0a841d083156d42160e58b46a107420c5a34f0d8b5e3c32841cfc704362cda840c1cb039a2d0a83fc2c1059a22da83eca77066a091c5735061865a0cc4830507b839a41de83b81a6a0f318642e85077a0521ca283ac247168d41ce19683310a7a4182838c06d08960e0282ac3ed0c7d29de82a8a76a0df05cc0b080b2a0db18cc293506b817a02fc5778b21160541a6196832f0662413e109904f04212e1659b82231709419e196832f018e0a3a832c7e90211418e203863ea0c301d410c505f8a8e01fc10c505d805206527e6c53506fd1d3e7e6874e963f136458f505b89ce069a82cc4950126056277ac0bd1de92c7e2d88b1ea0af1e5c3945055865e0cc4829c50d00b2071a828c03301fe3bd2827c4c9002e071a824c421208f013c1b0504380de14d41c0502d827e0c82814c7771e252c7e30b85d095cf0cbc198832b13520b1c45d4a7795ce2c7c5738fc71f3229da0a0c14107420512590c32d065e034e06985c3051d2c7e58f821b164140864f882c711cd3fce51f82c713d916563e585949f8f0cb41988f829f330cb41988fc29ee3036c7b885d09f0701d41084ef581b63bd40ca4f058066036c77a81a69d4714041b04e4f8b6603041e94b2d8ba22ac63e4872694ef2cb411f8ab094ab16c42e84a1d865e0cc402681c0925710dc4954325864a19243904a1b833e067412c45bd8b8216f250cc6490cdd285e14280d50b720a72509c6eb1e8117be2ee85ef1e6d27f60c786eb09690ed604983b4828f023c0c381468dfb1bf40d349e7824e197422c49e18dba179431d4953812a025c011447f88fe1b9c4a949df8dc23e624acc1110c920b7a3dcc1910f71255630582ba92a7062c258494f831a39ea4a3c30d040a3f1a083c18d0132041c816493388ce04d2495c0ef0bee1072492c7590ff5241e2e3829e8d4f16343e786a6913f07946a347df8fbe07b40ef8d908fbf35240f38e468eb71d6c3ef8d5903c2381a3efc1ef03d234e23adcc3518a2078c6034739811e3df2121c0cd0045041e0c680991efa01d41218255033e041c0de8e790d5602341a2ced5004609f415b424384ba1ab41a1830f0af1041e0838f7d00ea067c04c818d04860d0c35486ad04ba3c1401c804d1e96008c2648217023e0a041794243820e3df403a8099061e15e410b84c90e71041e0838f04841f01d40cf8e4e820f063473c86a901321ab412e81b51efa00e41a0830f06561abc03a8217033e3b240669047200207d47f9853d03520c6c17c86ed0dd21b1c1a280832062083c083824307bf0f1452a420f80b6080c44f87df07be192448381111f8e1d6c3af87570e221c6c3f8820f0cde04d42a7817b11f9241e492889912a22514163854f078239a244fc89f0872241c491c3c5077e251a483c17f11aa236c23384a50f5e1d5c7e383c51425236e1e28a6e91ab05fc08984631f06129244fc89f030610f406884a90f5e1ec43ab87170fb2235446d89fd0a62279a46dc4671f8e04d408989de91ab24ac4919021124d227e44f88d51136144c46cc54f1d4523560bf84671f921ebc3d887570e2e3f1c09a811311a9227e47d889f11b614c60bf853087bf29d448083df1405034616380d08fbf285c46b89e107bf10fc824420f80b6117c232820f11ee27e40bd82c701da10fc085420f9e760194031819f208e116c066807b1d91041e03280630406067c0838a1914e629dc4a986491f8e153c3ab87f10cde117c2328a69208e3ffc7dc4107820e236444e8903120e19240bf84672085041e79d806500c6080c0cf805b0306041c4ac8a1d0876044425487af0eae0b8481490470fbe0f7c1078ec8820f060c083893312aa10ec324854f09523ac43d7845f08c2))) (q (q (ReplayFast.packedGroup 6 0x3c6e0bf8fc89e2f11dc7ca4347868e3cc23b7c6db0edd11fe223847e9e1f08bc10d8dd89e1b056c0b380b09def08bc10d8dd29deb098412f88309db31d6c0ef81ed182d2f9603a8049009a3c3c5f0c57904212f5e27e84ff0d892f2e2fc82a8978301d4038825a976f03141d180ae8317062c2574baf8d761ad42e28f5486bb015c1ae4ba38a6e13ac26a4b9d8a0a0d7a0dcc1b90571227e0f581f1113d2e3e0c38b85812e05da0d8c4fb03612e0e24e809b02ed2df623184a496db1e9c3c94b698aee13525b2cffb0966056c0af845b0d6a3b7a5b1c26f1f1d06460c886ef09612cc603a821696571ab435a8686965312647fe4b27831e02c2592c1871fd92c8e2f6863c963f044c0bf813495af0b0415f88fe959b1db472e42778b6209da563c6d303063f8449545ad817e16b2551c0bf017a2d92545c49b093216e62dc83e691e300cc77b81a691470b8c15b48958da623521e5c44b159a41c20cbc19709361274478419787962b1c55188950b5e0114545802903d2137424b849b06ee228c0d387270f92065a551c0451516143c55188db080e0ddc4514aa3808a2a2c0f48b2320a22a8a1e5c045151600a40f4849b0932143c78b8ad7079622541fd83ed11b63bd408088a28797126c24c8f1715ae011454581e920ba1c9c3e48b1f114616c426e83ca964702fc05e8b23158e170c56b4b238936126405b80bf07ce2b1a58cc99d077e2632588c25b038d2b5e24d849d15ad2ba655881a695c300cc06d4ad79ed22c8a563c49b093a3da45934a8b893612747b48a8a9547126c24e8f69164929be0f4905c92af01d410a47ff809a401a2d9ca6f12ad030606085b303591c7638e87fe8b9b198c2e64a858b5e1742537ca6f08c629d253ecb9706e22e3a13cc0c104f1011e27d804703ba06c2532c53d042d23c67b48ae891b7003456b804506ea2a12468c8d117a618745c148d18c32185c5bb48a3893612747b48b28912b126c24e8f6916611c3e0278f428d4f14f42b145bb8dae10ac79644f9889616ea006c4f9001a2f2c2cec497093617b4224400d91a213e40068403081a2f2c5708101008a2a8a27ccbe50d821adc3578497093213e45ce86a70e1e2f2c1d08bd707d62f045db839707462ebc5f086870b3a112c33188db14d51c3e35384f9173a2f9435b86af092e126c44a83a307421c3a44ac43500191a9e02286a68e1f2f5c5db8be10d0e12843318a648d4f05d40b180ac89f322545e586af092e126c35e8778879b228c31343cb892e126c0cbc5d10c1e1122001c5330f261e543bf87750702000c1a741458986085a022c49b093a2c0a006c145001a2f2c20083fd07d20ffc5708b9d17822f9405f80350e1e3c0a006c42b028a23c424d849d11a2102c20483f107420e7c1c98ae117ca1a9c5e08ac717c22ebc1e5834b079a00b4036853309be3da41ad835d165613e4022819700190f2e24d8499079616c45e08f1716d123465ce8895893612741b6835d009e2a8a353c497093223dc47886af0d7a2f2c31b86a69123126c24c8f169027126c24c849d06b60d74264801707211a9e21788f8828b2f5c35b86af0d7a12645be81450c722344343868b063e0c7458c86a711f2118c44e46a797ae2df435786bd028a18e446886b70d0e1a2c18f831d16320c5c5f28a7d02e2126436986130d4e204c46f82c10596232458888ac8d4f152c246849d08c62254448864b0abe1a9c44d4b198d6e05c435784970d7a205447f88e105820b2c46588af16233e142ac89ef856e0ae413f88fb83761352353c56707861a9a468cbd7092e126444b816302d6039c4f7414597ae125c24c81450be6225e44b88d111ee119c47d48d188c61194480414596fa2f5c0b1816b11a2039c0a248d182e21af424c831f05260c6c15b88d11192237c16085ed11f1234624b849911a2238446582c10bda23fa468c46111ce234416085ed20451de631c84488e1f1c3c3bc48f381263f42478c6c10d5e169424e849b11d2125c47888f307862eda586c04d00cd2c0e027835c960317dc07786d5059a093c7bc876695fb1b3c3238fba95eb06740fc4aef862e3d1244bc897207e2262320c6df0c812b9e0ad8f9695a71b9c7a04acd897a0f52381c0dd0e161c0a556c6b508a91d1e3cb874693cb194422a47bf842a13240e1470f8e1e036a3a0c6b30d5617c4344407d80fa01fc17a47318e821cc23a4c7290eee00dc2748f12835f06bc397c007096f13a401b9080835f001c1158a7716c62adc5698fc7006602f459b8749096e41d40d744b7a10a29da0d7c7bf0e46069c25c84b704ee1cbc0d747bf8e5a02d4588474984562d8c53b82a516d91d160be8fe48b7703042d983d4897f41643df43f59f8e2cda16cc76d0fd506b613c8749097d001e1158af715e22bbc53b82a5155a001c25c84e109ca2c5458c907315d606b416c83f5159a0fec58180c115f916b622583d487eb02f401a80db1e3609da16cd07315d629dc152832d065e0cac1668ae7040a27720d6d07315d60cb419581ad05b22bd43418321052e04ac56680bd006a3dea0d6c32d065e17b44f2400795de16ec566800714ee0a941fa8b190b5a2c0c0d68b008b5b16c453b82a5065e0cac06082770e8e02d43cb87d707aa174c2e8861b059a2c1c07384011242119458643f594ee0a941fd840716062c1c2d980c104ee) (ReplayFast.packedGroup 6 0x26344c28fe10132086c119822f0d7602246d6905d0af20b8c15d90a1211936b67cb8b191bd123562bf821b046608bc137826d0272260c48686d71ca605fc04c80830d861ad43608089011a36b40d490850af2402c0bb896901d63b5c453897f086217ec46a84a913021ecc3cd841d079211741cd89e69b5b37a47cb8dac9ca7130c35d815d1bd23e5c59882e31b5a0aec7298969054a39a27f0d0970afe086c119822f1bb63e5c6d481cb1fc22c647484fe19d2204e613790c0826f04dc0a481388e3b123c38e89329e23162c7484c95839608cc65382311f2e3252741c233046233425d1c4671e36341c5d14d7186be028412b4be5a16201647f048a38986130435d804d04aa0d2c45181c6818f2f9474180c71ae2018c788509f890e0eba788d09f09de1cc426184c121863c4284fc7310986130435d81f904aa0d2c2c081c705c6026c15b815d01613c4610a807f075535c65f28e83018e130c26086c30d82018c05380a9213e13b427781f52152255c84e8d7106ca42ac806817700e63b2478880cf053942a626186c30d824174598820f207d427e74180a9014e2f9403180390986130436186c10d7607e484f90c312ae071c8548371215640340bb80730689430e2bf835ea17308846914d35823e3b225f2c6ad17ca41d484b857f0e623e5c69a503f85c60a7269ad03f2172074c84b8099216a02c469a838321412f9674186ad20ea2f9484b857f20cd34d6137826d078225f25f2c0c71d0600e42619097015240b45f28d3520ba4214598900b21423b9e0f681d31a3534d62618f97213e42a469a84f506ce35c269ad0a90d5a1aec31c84f7191e3b9c30c8d3497cb00e436186c11ab608846918be500cd429635a86c10d5a1aec3f7804d068941863569074a07f41346ad4e838d5a41d481f81f7040213bc261909f20c2095485283691ae1161e7418e690b0e399a860c97d0786260a85fca39127e22545195093a12609ac857c2cf11c5424e45882cd130940fe849903ea14322c44c282bf12dd424e35686bb09da14bc31d90970afe1304221835aa0f307ac0e98c00a07f41e4849903ea0f3301c6ac83751aa140fe1629097013215fc81680b3215e0e0a647d03f04d609b451f4731a142323a139c1b10e6209ca7bec4c309823df483c80b09f6b06047da50bd86a213da6b8cd711ae942ee6ba8239190142e668e823918ed42de1b38c80a16b360c11c8c84a0c313bc26180af12ae429484e906106d235c61108d269827304c6b8837306ca302a6b8cd6f06da303a609cc131afe0da46b85061a0c23c7284bd09704de098c136895ca167049c17b50a9a152364284bd097130a09844b150b180b2070a857c4c320f6427c58c826b215b288c1df8a38a157362c1108d2c991f34cc10f8c8ea153088469850a79b06427411c8b31190934d61108d34a107027484150a59832428e1108c02a14308e41108c78a13f360c84e823904aa255c642509d9b060884694509b86760b64313508582ce421412b500d80ae10941b0500ba01605b4806500b8d861b0435d817720160aea84cca3904c2274284bc26b04be26da7e7c99d1f9e261284ac43d112941ce0c3808f20e5424e35686bb212317ac31c508fa0720852846c18108760efc7e7404b809a012c15d40e588760392844c1851f9d41868308c189dcf3b9c30c8d92a10f1ab435d85eb0a4618e283dc18f098613043a1907a8f9b1b443e6506b831e12d2816d02d20d63642842c2e900f615e2816c587205942060c09080a10701d412b5081887a3f3a839d07320fb05b4055507b816641e604d85808edf3d94735876e9f9f1b6c7e7876ea0eb063473c471f8c961c7a346c4850d0d031e34680c7046e35a411b82211a4a130c7e88075042a15fc2778d5f1ac23cfc1b4804f18110f3621c83cd095141ce26184c10d862b9c0558b8301321602838c5f90c4d41ae2c48d80a0cf013c79f4fa998120da46b04f1f82360bca063c68d098635ac8338f1f043a3f446998075042a09540fb82a10536031c7644f1f8d1a35ac8338d5b066a1ab478f86b50d1208746998f971a3a074c7d48984a0cf13b46c847cd8bf2163431387e50f9941861b48d82a0bb026412b4fa99fa21ab4136808f1f5141663da904b8f9e1632346c4c30a1e412c11b82211fa2349403a821504aa07e43468d60a0a326144d182cd1161412e3568f1f0a1e130c6b58fd11ab608740f683351a6601d410a825503f240b44c25041947e09844eb503f934609bc4c3502d8b16360a814c2550b01409604c9023830e02ca7fec04f06bd1a362618ffd1fa20e841cb868c9ffb0d9c6af4fed86ce332a7f2c9a5061226127f0c57f17393f467e88237046a323a7e8cc7f047235aa7cbc4c309823e5a7d4c26f1e3e3f2a346c6b50d5a1a346b38d6b0b0e088469280751662085412a8d1703ae023c4d2891108ca3ea44cc4fcb93120c344864fc9830e02aa7ddc0bd04ed3e5e12a81c3002e08527cac07b04290d2e12a821281830d2c0604f8f8d6a409279cc4d920f1173626f85cc960310cc5804cb5996a412a5d1c6cb208124ce0bf8932943b0c0c79c47ef943a1fba5bec4fd17452c7e0bf8b7c958f118c58f442f885e2b1a7c2c033034d190619686409ef700c47894f79890a3e123f6c2630fd906e607b81b896c70c1c5b14959860a2562798c17d1f95)) (q (ReplayFast.packedGroup 6 0x278e4f18c7d043632624f1c231043e348a3e6c5130f9924961e28f7c818f1ab483a80c68c970f1482c4139830e3e42063c0c7212e15fc32581388f0f056c22c42dd8f0e0eda063c139018e130486c90dc818f031c16e84eb09e20d2e35d86ad0c710b7616e826120e6031c356834b124a437c493c43b087e29ca492c43f13ad1fee16682bf14090d2e09c90db06951bce11782351911192e2608ffc8c2b0b3484080e501a20bec075892713c6061c815434b82720b741309073018e130c260858113ae3f9c1a582cd0de50d2e84c826113ae0b3426184c10b02026c03186c30d6a11241dc84211f2e2474183876f08be118c22a89cc85bb41cc06384eb09e21ab435d82dd085610fc31b8a3e85bb439406384eb09e21ab435d863920e628e409c805b018e28fc16e857f14460efc0688c6513d90b768398a390272018c06384c105ba0d2c1b084c30982160404d8a3f0da6018c0c1805b0d8618521a5d073136e130451f813900c6031c27984eb058e07e44f683610986371c13d834b141208146f28ddf06ce37aa16ec4c30982160404d9073147228fc369813900c6060c02d80c70d86112416e86158c2a27b4076810b0e223e5c3d9893f0ac212942338a408c2b130c26085810136018c3618f97127e28fc36981831b8e09d42b08a4108ce12943d7875712b209ec50442dda0e626dc19484c30982160404d8a3f0da604e403280630306123c06384eb09e2131c36185650d760b1c0fc89ed1b8e0d1413a827b06962824102861505ba3e5c49f830102220b6c3af87590f6e1fec2528b1f0c92117c5198f6b14810b761eb83ef14660a8432582f9124a0b7230ac6150c2637d2875c46706161dba7cbc1871f2e02c2874c3c320b3060c82c50e784623372839d07321cb031c26184c10d5a3f9c2c090df8132432a86ac0d7082d432e59383a51e813f9e0c786ad01363f9c058507b93d60b1c86a50738272031c27584f10d5a1aec31c854b098243644514c6589d623560d981f89147235486f4139a0f604e20fdc43f01de432a09ccc650272228c0fd826b133a15fc4c68099098241cc48883070d7602cc458815d17ca423415c90a095df09ec5774c65a0f604e40fd8985114615fc51180c714720efc27581ef98ca07bc0f18c0ea1c7059415d50d181da2f2a09cc26f20f6031c27584f10d5a1aec31c81389e9b05fc1808f4c98cb36040f08c64827307ec451857f018e152c2b2907304da323c09c8983121a144c21c817f20b1433649389eca19717dc20f4927940a23344ff8927060e42023a7c1830e9d3f7636b84a8821303b40844f7d8a263df27cbc4c71fb91d3e155843d0e9d07ee06384eb114643440fd48a39146425a6b7cc0f1ade0dbc6c048d584c609bc86590cd1369228e06384eb0401031e26388d51146031c10d82331f2d228e45190e1a0c2437686e90df84c609bc45d50dd91c6098446046fd8dfa0182863c3bf21113df621c90589bc700dc78948a39efa131c063821b0466235426088a31bc61ab42639075018e086c119822f11aa130c26086c30d82160484c809b21ba063c25980b1096a255c86390c11bb607e4764813f09da030c2409091853a0a0419048a3898e031c10d823311aa13046f188a29f2f13046f1c57f1ffa07dc12a8f969147127c35684c7018e08c410d8233045e235426086bb087643740318de303f2071c86f8cd1194e339c45180fb2122112286fc4c30152431c4ab8dec9bc708c410d8233045e072426184ed09de378c6688ca719ce084c10a82e300fe0a7420083ae9bc7130c26b895720ee378a86ec4c31f2e255c05740fd818603f286aca3b0f9a27aa869c3c11441433e0468ed4a19b060c2b283c5087641627bec4c711aa421c356907504de3df421d842b0d5a10fc8358a3a9efb09bc13184c7018e086c11988d5219a433c0fc8f7d03f20804356907504de098c4da90cb031e12d48638cb4a19f433c0fa90d321aa436e26090d98afe3ff286bc5f9058e189a86ac6ad20ea130c2608581136a26e44d4809b031e0b1c05889571b99434e03184c10d7642141b050cf8d5a41d40fb90cf21a315fc0da8b9ca19f41ec4da50cd8d5a41d410d82330aca060c1e290590a1e07e486582551bd1432e13782630a2626e282cc6d720b212a2864c5f509ed039636d80e4a17b17d485e50c7814e019403184c70986130436186c10d7616040e390c11d923b5415b90c5819e05da861c6d7078a0392860c073201a2e0a854c43b0db63ed2852c3d708911fa608587e90c45421607d82b898d70da4635500b806e069a7f0c32118b93e5e6198de906ea0da47cb4f7d84aa37a42c58df2992b09d419d82f905e5235646a8c95031a3df27dbc17d06161e8264ac8d5018e32547db479f8f3e1d927dbc0c7212e08cc46a80c70afe02641188fb7164e2c6466f4fb7846209bc2bf897d0782337a46ad06111a93e5e6f984ef1bc5394e0898ff7201d235646a8dad8d5a2ca623d8f4091ab031c10d823311aa077c0e581e11652022401c90a51b492ca66198f97184523560639097011e3f8446a821b045e24446d68985133a1b6c04c86c30d8202240468b29210a15e4805817701d63b5c4c988b1214210c47db8fb49653023404480830d861ad436086ad01661fbc0268ed5004605dc594811f133214c44bb4dad916205744ce90970afe) (ReplayFast.packedGroup 6 0x176083804b018e15d42bf805d102e23b44718439077e09ac4588119119a0b04844888b060e241408b889a823315d440b909c80bb041c02580c70d861ad436086ad0aca09b413783c5114e204479b8099224a231c2fc805d04e606c444981872046018c03281192012008c0618298823309bc0d88893030e04640f742738a2609bc369848f0d6a159417c827311262e8c18f88d311ce153c19287cb0b1909ce21c826f0aca05fc3da892511ce152c11c85df112a2cac23b88de83df09bc0d88893010e40ea0d8c17f0f6a2494473854b1f9d01762fc85130da615943e683cd0a96153c0bf88e721fa224a025c5750afe012c06390e50afa01747fe820080bb15d40838c8e809715d42bf80c70d6a18a48268107009607240d881ef00ba0efc51189f501da10bc02d90a906120c1c1398a56885f03b404c843d0da602cc057902302b6022449187e7060e0dd47da4273822e248a02ec57503de18a404c82450d8201742d48f3683df0b1c16689ec80bb127c02e41b1a252012e083904d013210f40c180c70aea439424f857f0d82424c0d881ef0096449a0d8c49f16320efc1358a228097031c3148575020e3cdc8269093013210f40c190e5093e1aec0f7827f085e012c0c380d180ce00e4058405d80ba27b486690ab0c2901760c18df50f661f9421e86d30bf203443a790710c4601740d8851104e61ccc8398e60a253031c892512780b6185406889ec885f1b4c217912704d63c7c82c5127a05628b2826c183018e15d4872904ca24b18a484e504d8aca24942a5823320594026269828505064024011504b8bbe3c6a81ec2211a493f3e2ef868883df02cc0c381ef130a3f3c78fc30712210e0e12a8382998f41346634f1b8d6a1ab434483a50d1533fe119821b19fd2e8e18a8f1e8f6b153c36b830d1e362e8c3da86192095045e18f81169e3f0a0c78f49dd8d6a1aec4f489dd206f0f7414185c4885f060c6fa87b30fca10f435a86bb085e40dc81e5123888e27f2890c18f088e12d288ec3bf223a12a288fc4fd0a5544763c48fb0a237006c1af42dd81260efc16e5111833a07da883c4cb099e16020d6c56f0d6a0a0c888410f8bf203b419486c902f61d2c37c872105562f2c08781ac822f023c24581470232045c7648ae6891312240c3808f0abe441c1d88f0d081a050a88cc5f3220d445e0c380e081ef0adc15a80f7038544567b5815d02da03cc889c0b3016202247644f9585e23e541795111a2020bc4887c123042944362ee91078d6a1ab4883510b82da02ca070c08f090e02bc0588f0d01c2050c01d8952a21305b405851078abe1a3281bc3c9206d441613a902aa2070f6421451018d6a0bcc0d082831ea943fe2af8686a1fb1ad435684890bba1a1a87dc3dd070a115287cc5370ac543de08d831504f60bca87ac19d03420ad2879c2f721e315044ab50ef8d6a1ab4242868aa1db144c31350e589fa149a86fd075212d2da62bd8b68a1b70efc6fa50d98a4e400a855c05b2045429e14182f2a13b427479b40f18fca03c42e3903c9f4f110c7d3509d8d763b62815c6b50d760f642f085c4a0073ff48154ed98366400a64ac3dd0b891f9e2fc80ed059a06043f38ed903521f843f585790e961db464a82a8a06f171c2e2502b836607fa801c27f05693e9e1ec80f9885203e41af4f97874a02ba2e1c1a10b8613527c8c3d909a93dae13f82b69db30b0483845fb8072019a20ec6ad0d76176c31c40f18bf603c435a86bb0f361d3420e469585120bca314c19f033a417220ec41d20060f2413a85c48c4b18a434a86248bdf17bc2428b2a9bd73b640f5875a8c8b191484e4967877e25f245fc47708b5053e03c8214818f031c35a86ad1ef1031e830814f018e15d445c85211bd6031245cc8b904c2097c4c448b9937609ac4b3464584661912452cf9121550b7607882dc829f031c0a7847b142504ce7d38132897f03bc2fb84be8c8b37a410d8d82829f031c2ba814f0c8a3dac81b488b86124222322c0c71ed6053c06385750c8a22bc12f88be8c8b031c7ef82f9029e15cc2ba84c30c8a166445c825f11520efc0c4830f11163e5c45248b985f222f41df8189061e223445c8f97a14e119c0bf864904663ac2322c69b018d053e063864520c2031c2ba814f1ed60ed61da825f20550ed64da826b12c1053e83080c71ed6031c2b985751fce053c12f826112fa098412f81830d9a197c261855d018a13bc1df8df50f5e1ec43c287d9076a0de41d583a712ae023c22f8473213a3f2c4c08233201d053e2b98575029d1e8618482cd0f41053e2ae80c50a1e13bc7cb82cf04d6017c4d883bf029e245c047848707613e5e4ae82cd1f2d420645f826111c141ce1849059859a420281bd03704d6097c45d503791420984453502b84c2260a16ec5fb05b93f9e7f3826b04be26e27f3c96504c2261a7cbc95d12be2584184908c9f23086c1198dec8c8b147c34d41ad8c8a06ac0d648f1817e23c26d5cf911b02072c6d54f9183c6075c68c4c33843630ca653c2130e63329c3984f7d85f21d9c19d4f6b8a421a6a784c2e3042537d621e86d309511a6e2ae80c4829f1b24186817b1e36119c81b83cd0f62053c34d87171d6208e44994de784f6371a6eecde706de37726f5c55d018d062618d81888f9b0f1421c87cc9933420c2bc4c659e121292502c6d31345)))) (q (q (ReplayFast.packedGroup 6 0x4384830805d009636b4840857301d60efc08780e10257023c08bc48701ce04aa087c04b018e043c2af864481c3012c02e85730ae241846d6835b2102038421c86d3018e045c40688c5111a22ec7aa90eb20560b0413f88b6822f031c130881111ce224c7aa85dd20560a0c46940eb917a098446e40e191860984472405d80961ab402e90df01d601740fd81170d5a41d413080e0835b056c7f540eb80ba07ec13086ad20ea045c51f893f009636b40d68a41147217cc35a84850d0e156406390ef062e2824088820503620be421e86d302f621c4194856521ca03ac124815b1e2e28cc231844f1be218446f7424981361b0c36080b101660e8c0448ec901c6033420b40eb891e0ca4511858101260efc2838df50f5e1d5c37c82db01d603b413a895513d906b61308a39087a1b4c0bd830d08ce17742528a090f661ec43cd87d9055228cc19383c907ae24ac516419b82ca0ada070c871222d01760cd805d03f60984063818910e63d540c384d301c1066e02e81fb04c2031c356907510e63d5488681fb04c21ab483a805d148615cc512894103362ca451d419b82f61594366843b2239017688c805c821f15bc1098215062e01ec88040f19dee358410e8d2880bb07ec130805d20c203c443a9117128503c608780c703f60ca4130805d20c203c4073808f0257061c7868142821f031c0fd832904c20174830848701e31b242b986ad126e20847aa8b29127a060c078810f0f5e436a087c8211eaa17842b98937092a15941928721125a191c141842f127503c62fb85f91272248413f902a80bb1ab459480c7009607ec1309061035a15cc35d80f1144221bc1da8f55091228f4095805d0362066c503405d892a1b240bd83290aca01741418a312056044c32384bf145503c6063804b03f609840d685730c2a03c443a8a271eaa024c21e86d302560ca408781b11416066e19082051b85043e02e8283146e40ac1e680ef145d03c621e86d3091e05ec13080c70d6a177423384a50f661ebc3d887d90552043c0788f54821f067c0d0886d2166216a078c5110b521f943a685650bf241c486882ab01e2188c26c819b04ea0924087902b10d5185621e86d302f615cc0fd82610652031c35d82c70c2a189c51389f11eaa024c13f8f6b0bc203ac5d783cd07ba28da313c2610da6031c02581ad0bba119c25287b10fb20aa4288462588e61152288c6bb0c2a15c47aa85e113ba144413f815d02da03cc88980f68c2b43d442745118d7617847b589dc835b15bc2b882f906020c3443a8a0b035a1352244c86f058e44544f541fb83f6012c08b8489123a061c42480e0891307ec08b804b091227640bd884913ae1ad4240848520c227444db90970da610f4166830706761dbc3b384630f3627347ff85110b4e056c0b381211d9202ca288c3c907ae24ac4e444899b5a045c02581fb13ae41844e889b7087a0b3487541fba0c2012c06381fb0912212c288448983f6012c06386150912443440e8f548c2b07ec2af80c50a1e120402580c70c2a211c288461582f6157c35a86ad0da610f430a82cd060e0cec3b7876708be1f9434385c70c491856063883f0a2107ee02580c703f63f9c4ed89b90612212c7aa857313821ab435d86151652274a30ad08d10960afc88a89aa8bdf057488441fb8d5a2ca40fd804b0c2a17bc4269117123d1856025891b108e445a2f7c1fb0ae6012c063843d0bde0b3418486270c2a3d52313d0c7108118562b984d3222e431c48c45ef907e445c48b41fb80961ab42f78b2902f626d44ea86d50f421d9c3b587630f361d840638757108e3d542b989bd092a15940fd89af064a25642fb82752056271a0fdc8471eaa1784141805d03f611944e545ef8ae6012c21e85ef138626ec1668307218d17be21e86d302f604ac063830d08ce12943d887bb0e2e1f643b682a90f4226cc41f8f5500ba11cc19081b1135a375c7a6822d1431177623389470bba1d7c11c871b1e99177618689470b1b3b3450c4511a21a3d52227c48f0e3e2c7a217c3dd175d0176093805c879b118c08987fc864f11cc4f342a988ce1b4c44a8239201d09ce679822119f907ee7aa8baf20560f241ee892b089e27120f7c46718ca24ca08bc1170902012c83081170be61214595854b1145045e3568b29022d06c62a08212822f012c131826f20c226ec2a788a2809715d40258117036236b447e41b1822e041c02585750afe031c13788e511c2439424088dd0782144c87c88d911cd045e0f784810c5207bc08b8107009615d40638a7314723cdc13581810daa0b344ce85dd21de06c47be40a1802e02842bc41ef9b5a045c083804b0aea031c5398a7514721b24184826b059a06044ce833b0ece06c63a6879b0aea220c79b857f14e615f40fd8a6121b227fc2fc80ed220a0aa208bc117090218a408b85ef018e09bc083804b147615fc510826d130615d42be85650a96439421f85130782400c83d4119a0ca189a08bc26f020e012c06386ad022e201c2ba90f91476023c87285131969045e137826d020e012c06386ad0c522ca42bf86b50d7628ec49e8983144228f4368830d1e6e12542a785e11db227ac16380ed022e19243238a07206e28c208bc5f9064e1ad42b286bb0e421ef43f8874d0cde2f2c2328275192a28c202ec4731ce9012e2ba804b020e0174481826f11c9) (q (ReplayFast.packedGroup 6 0x281e1318a1c93db1cc44f645418a82281a270c54b09c130ae3029102984f181c7b54c25858e4342611c56d1f6130863069084983714348584be5998e382469c823f195522de6cd81cd1a8d1a363468433890210cc60d8325206226f445b804b0d762f941628507183f1fd415c80390bdd2f967028d391c0e24f40e88d970a0f141c5f24c1b89020c944de8c1b086640c44de88b70a6e1aec53182c5089242146e3827f0a0e158426a49bd8b3226f260dc433064a290445b804b175d30060e88d96975f38045d1ce0706ce37fa58fc50509a92c0646e861b0c3a3922009c0130032019a4f6cec513da3b1c1128cb695af13f4558c4ef0a5527de50089f719be08946c14a739d6a29ca49ccd91127233b2539c24118fe089c64d4241847e090249bcdab126d298e00a801b00cd29060279006946f013c5ce4a2f9ad2333c1128dd8945b3cec1d440e5a18603944c2471395621752085c10b0e260cda515c50507723ff2513c16508b128961128dd293b32764111823b1939274e79389d2944704b406e800b010924de69f8e3303a2366245dc9371175288616588fe93ef28046f449b7831e3a6a2c7c58f11f509c64f582c311c103be07680ef13ed099e133826504e227422c9c6d71e5e164a4b7c9b71305228645888a704d222824adc96912b609a44b74a078a0e40a2500ca01044e3e92500cc85045a34a24f7ca011ab627bc60c4a01940227bc0e68c229403314c0e78da493df07940ec8d1c93db3b141138ec6848308b41208d24926f24dc696822d191122ee6f68ce7044a362a3f3c8bb0fcd163e7a3858e93cf2c641e083c5131527760c08b0093b701bc7e649d99a4e08a46404433886602ba4e4c1e5183507c62738e4a83d307a40f88c171802076c60341f183e2079c0e68c2083e3272462841e983d207c40ec81e51a3527560ec8d1283d307a468a81dd1ab107a60f481cf1b45274e28381c29393074460e49c59b72089c71e49c39886079c60245d38b5e174a4b3c3bf12ce257e130895e9383311460282271849246e48d8e24937726ec1b98365187126ee61d836d1c3510ce346855f0a6e0c9481889bd13760c5c59883a3135a425c2bf8432937b13f4275852a93770e8c78d85e7009626b2133ca3904ce26d24dbc99d04d225824d6c9ad135f30ec719836f1c3526b64d6836706ea30e24d6cc4306d2388a219c50517ca10ca2c0c42f035a02cc5c182a8886741742c0411185fa0442087c10f086610e44c84995935a26bc4ca8c0e935f07640f28d18935b367c6a881cf189526560e68c1e92ab396c625836f1ccd24f649e8439087622ca49ec8af087e267a469c8d3185630c41b38c2c91a737741ba88d2927724ec62d8c5706ce316249dc93b06ea0dbc744493b9d160da47474905920a38ea49cc2251be524de1138fa0926709540fd49319c5e30fc1b48e1e8cc306843304325864a1a32497c4e3034d13862708d768fcf1f9c49e492b984e089c603468d8d6a1ab42f9868c925342d41198cdf046242d23fecd3f047e32c23fdc7fd0ff517c62f884f6924b310c1b68e22923f351c6de82271c8d246e6d982271a7921ae71a8db7044e34fa3feceb31b7e088c6a443cd90d60f323fdcdb11c2e089c69d47e78602281a088c1110e891d3e3a787fc8c2b1d7439f88f2879b18541e647bd860e0bec498474f859a1ef2390c18503022052313cad70ff60b3446545798afe15f47fe4489a15a0f148694325864a15fc2be8ffd064a02643148561015e02242bf8f3720960c5c2448578864b14dc2af86270ac21aec2f7888f064a441c3a787e6864b189c2af80af0e420c9435685e70d7618ec221857b00c60d82390c6270bde14dc2b086bb111e1c8243fc82908c621fa313c55f0d5a1aec3138063123613f419285e70c76110c1b0491b8c4e018c04680890d762bd41a28720923338ec717890586ce387a313c08d011207dc0ce862691f71b6412748f593fe0afc47e48dd9c0a38ec30c8e3e91b306740fe48d386d23782466cc2906d2374a463c6d71e59203e16682c1101d23160c288bd8db612a47358f8691770c1c17d892e8b1f1b642c748b78d5a1aec451c5e70c71227636c858f1e8e3e3244dc089219d223e87a89ee911b43d407d90851ed623ea445cf59221e3d12435c615030205f444c480387b611223d7c6b5023e1ebc17b4133826619ba3fec929057e22723fdcad714010f7e1ef901f14e51f9e5be8720887b1b2421e88028b1b16347e247cd88c224ea3e5c18509511c8610081f9009a0382330c7af0045187e39086610c3d066e13d819b05e517e618585f905821cca207c0c9081d09e62d882788f7b224c160888e8f6b0f141e088ea8f67177c13f829a8f5f1b0c36080cb2189048e0918d348f43063c7c5479b8342033c764474f899a13442c046d58daa0cea399c6d521351c7e46682c111c51be63fd8ff28da70f6c21446278d7607dc308805901c118560c2817f0306224a308c1b9068916a62a082188acb13b487245118a0a0d6a25fc15d20f9122602c8b9c889f23d4531428b83720a2a217c15d22150f36470817b12790c9627590e485b71ad435d85c507c2008a070c6c30d6a1b0435680e0855701cc03881768553014c1af4249986630620fdc5410429043e4cf842d132903ae03d817681c33d240e3405d8466376a025c04b00ba) (ReplayFast.packedGroup 6 0xe6c55e8bc3047e2c12037c4950922123c03743c786d22a821bdc4ff0c0a1352037c441149d001e1bd800700de0d9c1e38ab908d2161424a848f0efa1c3a1e3c37b00de0d9c1ddc23f15f10dee00383fd06f5001e1bd83bb006a001c1f58bbd0b5e090c3c787d71e722de2003c03509b201bc2c28663000e1ea43d587c70fb61bea1ddc37b006a01bc1b3858509b229e45cc83470cc62e4427c8b8b06ea0eec549437b806a01bc1b3837b0a660fc41e3834706e22ee2299c37117290fc61bd806f006a0dc45dc83931752090c76d870e878f0dc45e3437b86e200d40378367172a161424a848f07e22f1c0038a810f4901be037837b06ce2e821bdc06f006a0dec1e3839d06ce0dd45498553172210848248b0309af1414235c09b1dbd0f1e1b3806f078e2ae21f3c37515250f1e26b8af8877712442468493091e10848248b0309960e141dd8a5907ce063c066437b80de0dc41b38b9480df00d4248848f06e20dec1d1839f072a01bc5608bc717520f1c3c087950f5211ac121812d17720fe456d406f806a1244247840507d601bc3c98243157a2ef45d38ad9078e04b43c087a908d501be24a84910926123c3bf853315760df4037806915663fd45328e770b2e293c2208a448a671e9c3bf8491091e0f1c5d687a315a90dee1b880350922123c5e7837b159214cc1e38bb107262f6420283eb15c62f0c0968b6b048514ce1b88bcf0a6600d21bdc371179e00d41bd85338f021e5412183eb17850dee1d08bd9072e2ec41b88bcf006a1254248837b097a10141f58ae3178614cc2d643498f2e1f6a037c495092201bc29a83488ee31b8483545538b5e090c3c787d71e722dba001c351000514ce3c787d71e722dfa27cc5330e1e1f142a944d784622d22234c39b1715000e0018034878f125424884f884ef02f415282768487124424985af079d000e26384d709821244246849300060f1c1b4836706ca2a8453f8bc91ffa4034027904708422efc2d783cf0f2a1dd404d8f131e0600940188adf158a090c55343c780062e6c1ba8a9306e22e54260904708422e442d78495091e2d242c583c715021e421e3c49109260f3a1a3c491092616bc0038b6d079d001e248848f000d090e05482aa8007000c57c84eb174208cc5a4400389ae0da41b28aa500062a6c5849067006e0d1c5dc8f13009e1dc476e870f17520eec53d84c7091a08fc560803900ee02a412140038922123c0018a87006e0d1c54b83ef15063c0c3ba87a907d2001c54f43478922124c2d7878d069d001e33184688007130483390470842000c58280370982411c210834f0ee61e2c24a848f078e16245a94003809e131c26b8491091a124c2d783cf0f2a000c3ba8f131e060d1c0128037159e2abc0038aff00ee0eec553c0230152030a552c4eb09ae13042488493162e2a945e79047006e10845e185af1e261e3677683ce80e301c403b8ede8e1f1254248853306f51a460f38f8489f301b41be403589f22b943488ba5006a0da41b38365154e2f8c5e88501208e10845e2870f0f2a1dd478984e916351a463c68acb09f22b943488be7092a12442478b3f072e2ecc299837b0efb1df4540c78b078d1e3627c8ae515021e345b04b6b96da11aa5b0c4f915ca1a445f38495091e2e02540c491091e1e543d4870f178a0fc45ee87a3825a11aa387c491092602fc1e84691892a124424783a315960e7c1ca8bdd176604b4036846b06fa3b743d144f98d222e9427c8be707462b2c3878b6089f31a445d28a8117661254248853306f61e043ca8dad0f46123c20583f917ba2f1423484f90cd22dac1488b889b5b12542488edd06f60df4299806d17ce0e8c56540c98192008a597c6eb09592a063488ba515022f9c1cb8b2f15952e061e38b3f8b122d82597c23f16352a06348839517491a463488dad154d1a465b0869115961c3e1188b1a8d232d84540848d06ce2f8c1b28bd10e1e013c8338501201a411c0fa809b18422cbc3488b810152430410780c302ee2cfc764879b048e20ec1528b6a9b5b0da41b98ba5080a2f42253c6d7094d06c60d8905f1dbd36ae19786030d89109e2138b829b3f01646cf4da58a3e146426a4da39d6e071a6cfc50d06bd09661759010813b15d4775809d04b116de26484c30a59027604e821685533cfc28082a900b23baa2dac5b70b6a1b126cdc65521f52dde37286f696e72ddc5b981768bef1b6c0c2824f0ece1f942fb90ec9b3313ac2934d358bfe17f426a4d1b8dca3db42fe85d70c7118de30084430c6d346636e868699db0b3472e4925884e015c1b048b7916e30fc71d836f1c3d22de492837706d630e239ec73d116e079c0ed8d1299cf14243624cdf97ae149a64ece090cc6382a64acfef04ba15fc2884a1b9436008c7b3804d04b9323e0e581df1b4531962698a170045316e0fb85030a4d3166266911a98af132c15445b9883216e42084c01898213242b1473d9c0e300469c42e186c2014c76f42098a72158a0a8c6a90d66228a0a5c6b50d52168a0a4c26105f6081436c8569029208240a581512031052639e873b0eb21d8c17081491f19310e28d85211e0d065e0cb800c98671b9c25a4c318a4a1b942d240df817e3c1206cc0df000a0362616c5010a55242e17f890a943b0b2415e88ca92df24344c4830512e9243e4cb89a108ca243a133c26712dd))) (q (q (ReplayFast.packedGroup 6 0x48600185e1071611cc090438b82420e2c594800309221234247887d07e610241ff8355006a010c5b484d5071e1acc35f86010726337a1c7c42902da05bc76f85430d890486001838b06aa0e3c594848f0922048443e85e1070e17d426a438f800617845948121071e123c248887d07772da4235438f800613d41c743938aae3bba090c38b070a0f5c090438f89e20e9a1c5c38b1652123c249887b0922296400183931b360e1409083f7074e13c45b48ff9071d0e4e248848f092629641c28491091e124c52c800302420fb41fb850100690e3e29984d5071e116a1c5cb290926123c248847314b10df6248849314520b3447742d98a02411a029c053078e2e6a127c24f05b218821abc8f51471014e1b383e68087000c27a84ed006b00d45ca8371173500d61b38365179100c60ae84ae800700c4001803508de1172003c533000e13541c58454800f0f8c1ab4003891e125402188770926291c018800700a6000c1abc60501f1001e01a8031000e18242808bc908ae0dcc550803d08e6404c0b2838c8007123c24a804310ee124c5238035000614cc26a805307161892029c3d70069010e021803507ae014a034c6ad0ae618ec87240538062014c22b8501208e0462029c035070a00c4003800300d22f24280805280d30dcc01a83850926123c43d8043000e000c1ab805386c2014c03443578af614041ab8edf1542027c01e8fb8808700d41c28042823304645ca8369153504661b98365152501a61ee8ede808700d42398120806b000c01883bb0a6a1244247849314b23bf44fc8495149e001c01a8a690086104c20a839308d612442478a69092a293c2b990e511ee10fc5e440438922123c06b88f7058e046201ac0310776124424784930a6a2964300842910fa1254527803500d20df402183930825010e02183891dad0df6248848f092614d452c8495149e0eec0188601085205b476f82438d5a18ea034c48f0a6a12441b283bb0062124c52c88f71dfa27e44a78a31057e2dba01ac5350922123c1dd80310926296430084290c1e21f424a8a4f006a2ee42d782430f261e3c3bf87d700d22e5427285d080d3125424883531dae01a41c4837d1751154e7f1833a823310fc08c43bb877614d601884f988f611760c784ae88af00c40038bc906ca2e6a1ddc4950922123c527809b092a12442478a4f07763b7c2498a5906aa21f400183871f210eee248848f0926296443e8495149e000c1ec8b6886b30e1c26a412188aa115c35a8ff8806313e401884950926123c09083590776291c52983d708ea27921ddc5350886000c01884f906b2048424790a507763b7c0b3845708ba11d444343bb86b213e485280310d6a18921acc4f90062001c001849509221234249848f14b2293c22185531dbe1ab435a86c30ae6012c66f8b5a824313e4018842b000e000c248848f0a6a048422188f714d20eec4cb855308420d622a9c48f0922125404d8a4e86b3123c248887d092a293c21586991dbe108c35a857716d222342e289f904ea435c7708c248243000c01884f90a6a10ac0038035092a123c2a9887708860f5c4758a510776172c239845708aa0494090853306b214040118bbf162600941219057034d154e01885350aa63b7c0b3842108e6115a2a9c0310a6a1ad41eb86248a6b124c24784f9006212545238e77138e124452c800700060f7476f809f01460d84264850108e6165c5078219040a2cf21eec493091e21ec24a8a470922296435a8b6907ba189227cc44708f6110427c803116ca00c42cb87b9088210ac00386a3092a05342498a4b141a287c47482cd0e660bfc2408a4c88bb3b7c210835502ce1174299c6550cb213521f8c5731dbd0d1e82381ac80631254249848f0a660e142a98a470062111c52540318062001c29a8bd50a660e142498553092a123c52387b9143e10ac1a38bbf11d20fac1668b9b06d20fc229ac4950926154c2998385000e00c437d870f1496123c52387b9143e10ac00180350d4612340a68535149a23a416683f10e660da43328b99072a2f62387c493091e12545698a468df7124c24784950a660e142a98a470062001c0018035088e124c24a848f148e1ee450f842b0d4612340a68a4b0a6a23a452682cd0cce1cca2a9c4410aa614cc1c28495091e110c52845538a6600c4003855317aa001c1eb8347177d154e0018533088200c400385528bf31b7c87f4553891e0e1424a838b10ee0dec21583d711d60eec4c5888d13e60b1c1f8811900b6035c20b8397015d14d64ef86e10ca2058487f8cde82331a8c0a681550d320462299c03109f2110401880070a662f5427c834708422efa1a3c007006a0d1c1218bdf0f2a0e541ce877517362b142728f7a8a6712442478533006213e42158007000623dc234848f092229a41dd8997092a293c1c3887d06f6053429a8a6b111a27e416383f100b6154c8138b25146217e44a54553873a02ba1ddc05f077514d62478491092a3e0452745338062110c27cc4930922123c52c87b914521254522842b000e1a8c0a684f914ba23bc16684810e660fc452f805b06162c944a444f98922123c2498ad314b10eee16783f080630e4c018839917420e6c1dd8ab888d3140429343f18d4605340aa86991de100c61f48401006a13941cd83f104861e543ba8f031e2600c455543f18732) (ReplayFast.packedGroup 6 0x306c07283dd009e17ec5818c210c470b144f143dd81ca012c02785fb0bea0cac0c6870f07ba1424311470f831a0cac003849f01ca1c3c49e804f207217ec4f6858f1d8208541088449084a13247fe8b8305d23a0c7e8474b8d361352399c5090c1a411a1eec18d008a1ccc1ee84c10c451cce0c684c90c473e2c7fe43dd87ba3ef42b143dd8dc60f7479240078bea306c13280e50096013c2fd85f5000e1e84311400781ca012c2fa80070c47188c7de83b4800f40e4027835f0992085426584c101ca298c2fd85f51836001c37690310ac627b2003c6eb000d1c3e2fa8c1b04c9188e4ce826312c117d6072804f0a02419c7ad85fb013640e47f487308b7f119c0bf8eb0888b1b7445143638a12180482342678a8a0bac10c42658bea3b9c31141d784ca072c0eb42659926078c63b40e5808a013c2df8f4301ca1b9438785a50b4618cc833809b07e214ec2fd8a631b4a02c40b085bd0539039602780e50136425c0c680d081cb013c2df8c1b20ce0d8c58184450856016c4a7826704ca24dc4508183183e256c07680e5057e42844ae897d1fba1e2461145bf8b7e253c84b45bf809e1b9438785a50b461404833904701360fc429d85be8e1f15cc51b45bf8dca17ec53185ef0162369432c81610b7e11c2132c267077e12241e289bf04ca2c6237dc18f18651bbe29b85390d891bb684b804b0ba51b561298fd914c91b4e79b84d50a7a096a360cfdb030e05dc05880871da91a961cc84188d4714dc29e8f888d3f09ac137899c8d3303d432c466d8c021b4a2f1c5d70bc613521b1c5090c020d8a32cc6010851195637280068c6309747758625818e43e22ecc53d0bb1075e0eb8c8c8c4717d468a81d71ab1188636f85a48beb078c64745e98d561aec2d245d994ca084c03c825c8ba7026412e43f181360fc22e5c53d1661164e2af86df1ee9163e17c858f045e3f422c7c7d11a9208ec65b447d88fa1b8425845358a3e34d225bc4cb098a149a24ac04d03ea019a249c1b304b9123e2328e528363084404f81b0891b124c11c848f157e3f1c59c848d07462f32247c49516723e642478bcc892b087c5aa4493896e2c1a247c23f160d12361108b5488e3126c7ea4457813204e2193c3d7064d108604c8b2707eb1bac50983a50b450ef62a7859285cb16bc05f8f70851f0b941474077831e01dc1de86ad0d8615ec860906a87e71be448140c98076032215dc6cf022611943a2427f8c0e09fc15d43ed8cae429a1f3c6531e550f8e600880487bb19e436243c78dc60634189834281d7084403c80ea871b07340e78c34871727246cb437d8a3a148c26a40fd81fa05da1acc4cd098e149a1a9c54f15f90b2e16590ae8683240c1648a3e85ff1324261852885bf132426185268317120c0c540f3865e03cc86282518c060ada11cc251173e2d1c11c822107ea2ada128cb471f322cdc10d8af6849f1b942d14125824a2c3a0aac49b093a0462092c1251676086c5ab41258d8205d424d849d024a2d5c1188ac3202a3da412e41539ef63dcc2e9414d89ce2ba42e9412597b608cc5ab40a5983602946cf406f82ba39e201ac5e90bb21352018c3310afa1b12003cf550b49000e2498491092a00c401a800300de2912001c00708e21ee400140538526371a001c0350856001c01880030b8e1a8c24a814d02aa1a6424984410806111c5258a1f11d20b343f4805b00a60466280835a806b000c01a840908ba001a021c1252089001e0218493091e12540188a470006171c351814d02aa1a646cf8007006a10ac21083ff088623ac528811900a6016c3f482c7184227ca08cc4950922123c527887720ce140429981ad08b1001e2478031092a010c43b8493148e12445278003080610241eb8353000e0e343048165202500d6018811920ce00d2090cff70cd9010e00184ed09ea13040188ffd00a500c6090803108e63fea018c1210d56000c24880430c1e054c12786eb0dde09441be8031071e00d408c8c2103ea14ba128c44106f9093e24784910086054c2498a59000623dc16682c7146227e46e3829302af06341a0415382ae010c0908491091e093c1288a6b0dc61b7c518815314cd0946127804305fe1fac3b687e10e96055c09086a9092205340aa848f05be28c412886d485bf0484248848f0dda153c533424f80860bfc3f187d902ae048400185c70d3e12440aa8699091e0b7c533824f0dc629ac7c9866b061a252a16fc6df0dda29ac16f8a3085ff000c2e386a30d32188c1b8862085bf1aa43f087e30e961f64335825185f20c2c17f894b14223aec87b8275179627e2127c491091e124c52c80430c1e048400185830a261bc433d8bdf06aa13b42934157808604843528491029a124c37586ef072628a452d81530a2609bc2c7403188820fdc20480310851054e00185c70d46053434c85850b12093a021c12100861bbc0a983c6808704841ee838b0d5a000c248848f10fa29a4318804301360d541ac8ede82a70f74352869f0922054c0ab86e70dd61b845388a3514da23e415f82c913f6266c6e38c211bce09d40d481b3142a273c17f82df04d21d7439f8250878f04841e383dd8922124c2478a590dce29721e3c39302421ac435686a900061244246848f14d218c47798b7b06e22dd21c9c44109f10e3e1c782cd058223221c7c8df058e27a21c5c5e10005)) (q (ReplayFast.packedGroup 6 0x37046e182a510b20d0c44482cd1035107e15f82c110310d4e0d0813706a6107a219c72110de060c408435381ae241a1a1c1a1033a1e4219dc1a1033a067c17882ef0d66438a182cd951a2e089c6d4419180ba06740cf82050606365209ac08f087904ce26384cd0a55048643f8882823b21d4181885a80bb18a402e406f898e13442b1405d868601bc41f811d026604d4215805d02421dc44238f8708721284242876b10961d842f283048243047402e855f0242067c4fb405d9092064402e43258a9627b20c8c135085604741e28771108d0176037883f032220744248b630ed21f3c09a8133023a048402e819f0902211c4fb8a01087210b433f86830b22212c421850f0c6d04d608e81350902211a09ac191103a04cc09a834300de20fc7a988bd08c60f141df884510923d744204305823a157c36f8121075a04947a7868716560de432086430ca220f47cf88448323047418f805c82670474090806f107e067c13787310abe212208ec121068601bc41f81a1033a04cc08e826f10923e4c2f78fc110822034423908d057e064208ec305108a04cc23c811d0242039c18ac18702850c16099884d0242131c26884cd033e0c1423088471f8211fc42485631096149c2a7851312710c16426806f107e1b3c1a181351d961dac3b0813300ba2bf42a58305062a20f2182c84d0c8e04cc0908f9f06f2121c1d64133909a04d402e834300de20fc40e8321024e21142328133108e2ca4375884904de0d4a099c06f107e20741a1884d0d9e01741908127108a044c2328647026a0c142a5856d026621ec3fc876d0676040c40643058242067c4f64121826a0174037808f060a0484191c12706410c16047881d08660d0c037883f0902211c18287170eca3e1c5b1826b109220b436f83250b450c160478481108e20742198083068601bc41f8ac7108a194423b85f30d421a1a09ac06f107e06044064121909a2114323849100de20fc3678433010601741a183230342064c0cf83050a9a15442a78849011e2074190811308ca0aec16b8135024209ac11082330e321c5438b80c5105a348469787e50f3a1d94287852507363ba419d884b07e2030430d8613108215ac30f430580de20fc36780830686123c1824433810601741a1806f107e152c219884d0d9e023c40e832102fa049c247884488670174219831f103910ce037883f0abe2124137805d0d0619fc33c839d07460e942a58083068605f45b1876b1e821c6c4238ac7108a22fc0868167086604c476f80d7108210642b383c30b750a7e5128ccc80bb0d0c0cf843d053e1fec337821b00b919be0cf903d1ad510f60cf843d0c9219ae63f821f1a49192610d8231193510f60cf901a853f0d0c26384d1053e158c32f8692868701bc41f82fb061220f4338884c853f0a7c182c08f10390a7e0cf83a50abe284c426884708ce384c6b3821b1bad0646159883a80df20344a7884b060a0c7418d884d103a05ec21e894f10960c1418e884d0d920d0c41e864906362074037883b101a0b1c14f81910eb21f647e2866b044e088469c430580de20ec406894f10960b1c14f81a1098e13440cf829b1fbe35346e185f3044e158c72c406f8342067415a82b30d5601ba14fc2f9068620f40d0829b053217cc426830501ce20720c8c1a10b8e064417c829a8323064440e85c703420c6c073829e8323171c0d08191109a0c7414d4191868620f4337880d02f61e2c06b81910f8e1c6c3fb86cb206a21220c8c45f08ce211c22381908f17171c3c2c1a105391b2e365878a8cdf171c406878508ce19ba3c2c17b10960d0c41e81a1053a035c3e38717087b1ec421e866f989a211a1a1c1a1033e0c3c1a14127824e19ba350c481108e1b7436f884b1092203482c83c31ff62102349c84d0ce717cc0d0829a8ce306840cf83171eb101ce04d832f01f6183415b8b830f3601cc05843398d9e09ac19c441f8ce61a4c33843b78f0a1e641db86a1083d252628181f51e9524de17982ef125715144ab48f789d2136c6a348ef8cae196c6d2466f8342067c32e82f68adb119c33742dd8ada0b72475c92b18a523a629286e518621aec464438b871a0e2a3a8c7510e49237e35a868a919317b431c48c78c060ae2451c1ad15dd2286359868a911b1a342d1487b8d9a0c247b28d07201d21de34685d28fd70c7434547e993c61f823f1cdaf1a72089c70447e19b5e34e41128caa8927026424947d18dd6168a3e3c3051ebd1f1624f844886870bbc1a182f08f5708544f647a7a02e25623d2c8a5138a350a3d1c1f501891e5e3cb8ca3046236e23cbc21b044a32ca3c9c4e920151e4630182b48f1b046c17741ef8d9a07ba39ec6b30d5218ea132c2650e7910862ba84208f17153c50c434382b61aa41a147898ace231a0a9c4e502a511f6220847c8eff1dfc64646f38de635921eed03f0541001e003877307ba367c7688de72001096e052825a8eff42dc642477d809e17ea3b9cfef200a2c0a3a5cde7042d1c3e8028b9d04b9188e1cc8ede8beb13c436945b984f609421eec007009e40145ce85d284ff168c2d285011eb5039639982b8800f17d40728c1b07ba1bb4062870f20723fd460d80e507ba1bb4003804f00ce00f401d8a63002617ec2fa809b07e214ec2f785b90c4609fc3a545b9893e0d542248ecf073216e2387d0391fea) (ReplayFast.packedGroup 6 0x3424b849b0c85011602286e711220a72022c59d02aa236c05b80bd0206011433740bd82aa003405e8b7109b6065c3398af2817b0554357849709361af4323815502ea05c435784970936058c0b586bd0c7e1b2205bc155016e236c05e8497093217cc0738896816f055405e8197001a07740e884dd1f0a3c1439480b70e1a2a2c365812e817b011405e4643889e1a4a05ec1550d7a1abc31c80bd092e126c22486428c8f100c3bc464382aa1abc24b849b0d7a18fc203c44f1539077605e8045151102f60aa80bd11b6125c0ff849b0892055405e800d11b6077432181ff092e126c24c88d1089e23e447f8b0b17a611843898a6e83bb07fc0aa800d092e126c0cb840703ba113c35b41ff82aa1abc35e90630c7102f60aa86af0d7a035c0ff8647017a415431c40bd81ae07fc323889102c605c40138155001a05d424b849b02d611242278b6716e602f406d836f0e1a2e5c3ed83f717a616c479c464782aa1abc24b849b0d7a1b9c3368b93080618fc2278bba83ff016c06b8155001a0f24373819703ba07fc225881302aa1abc24b849b0d7a19b45c684030c7e113c32341ff82aa065c0d4849903fe22b2373c15508be1abc24b849b0d7a18e422484128dc71ca4382808487973b743c783ca8db700a40f2814c8d972b841498aa2825f2b8406c80bf025d1ade35b8b0a8d93113c5b946b7881a19c45cb466f82ea05c40b1816b0cdd1a86281852a8d272ed41ba804515391a4629e86830ac519ce0e890768ce31d243c9466f953a2b7407f8b728cdb0dbc006464b89ca3ddc6f146479756112c5dd412f825e2e1a321c4d909ba2c7231bc4850bca3d3a311c6bb0d5a15ec2bb80350c75187e2ab855d09a9185624c868d0bce1b7432886870d8a15642b08d348c2730c4292841d1ea9177681a82c48b7703fc172411388ca044a102c2050c2a251a2c6c4eb0ac5015e02b8b848adb1b8c2f987ea82873f6c0a1456b80fe151c10a40a38146008a089c1131dd21e7c7db45519cee367a000c0010012036a2a6c0bf07a9134e6348e9706d23a82263c0c1065a048c76480a9014e0a0414c82f30d6e030a0aec46f088212c40ae90128907140c0ce848289231414673447988f23afa241cef30a8a00d223fc2310466334a23cc231046633c2228c4430c7503de02e824503420674266819f01ed091e123882b1102118c443410b8302042a21ec85310a20f0c42a40f7856603dc0b286b305ed109e2138f3e883f0b143f443fb8d6a16920f7c17f03dd0ce61848338871b026c31142bb86160aea1a9c1cb0719081e269820685bb10b416e41ab8bfa06aa19dc6e722410ca6221866c860b1b6c3e5428f819e0a3a177c651117d0b6e26e869085833bd402e42a780ea0962001c003169d0a2e0168a22849b134c16d424186661d3a103c607051506ae2658fa683271b342ee41918876192a0a4c56721d104d61c58d131a7207646024127833e21aa08ecc97044631ea088c80f083e215a060c673026a044422f8127023a03040ab805d0292284c5698191040a216c40f886310ca09840be85690a9e144c44e4191898e13442b18135024e04740608157033e34946ed82330a9e218c41488711f8a405c7984149826a044409380c102ae01740c88193040a05220c9c81f08ce21820c8c82108ce21ba0a4c11d00ba067c1308db0826b047409a4111824e055c02e819f0292216c13082c100ba055c093814910b60984088811d0182384c241847910c2217c0c28afc8293047402e819f040a375c0a481911bb505260cf811d00ba0814692823305810446093811d02ae01740cf81111042207c1308fd682230444093811d0182055c02e819f0292216c10289471a4a375c3ae87570e7e1fc436588711eba21a447982330c920e946ed414982220474060805d04c23cc43b1873b0eae251c0a48193044e11cc6b3419380ba09840608f310ec61cec3b28757128e05243ec876b0e36064c08e80c11ace08941a9419380ba09840cf87fb023a06461d2843c82930444093811d00ba131c268819f1bae23cc42e81491bb63d742b14149824e03040cf854f14e6218c1cd83f08223049c08e80c102ae01740cf81490222055c060811d024e052402e819f0356216c10281911bae064c1d28206829301744108825103e098432382051f4604540a4875f0eba20a43b0873f08a223cc1bc83f110450446436885f0d9e0984102858d022208fc69241ab82260474060805d033e1b3c130817d0e8a090457e41278342067c17886a905de046c09380c10356117c7a08247849a119c12341ab8342067c177811b0326020c02e81ab04c20304367810d05e2190c08e8745054e0b062a587fa854f3efc0c08808849b20942308826848f119443e41ab833e04740ce819303560c14103c11d033e081c6928ddb04661fea103c05d033e091c3fd41ab8342067c177811b0106055c41080c1024e21b4232833b109e056c08682f10d52190c08e805d065206741d284b31ca2375c6d3886f054e0934366871c832710f408ec0c102ae06840cf8309061a04743c688208183055c0d0819f10ea030417d830710ce1e3441540c18342017423f8205040e0a6c2f681a105360a6443383fb067621640ab887500ba064c0ce8889058210347268d4d1b3a395c72a81ab09d2030223fc15710ea06840ce819f1b2a))))) (q (q (q (ReplayFast.packedGroup 6 0x414c26a8ebd1b8d075e6048d6106d2075c6af455b9d220da474681d7808201640eb4287807201340eb422192be25f20ebc95700ea1324143821081c300040708d250442087c6b58c7f0746357c7d480e10002349410f8c7f044235ac0eb83350002038469281d7043e31fc6b082211ad60e8c6af83651aca140416c84431b31075e07080011a4a087c63f80a903ae07e47f7850b9b3e01cc82940e18002086c11986491bb60e8c6e888cd0002086c32482331bb603840788335074637442758b3506ca3754833850105b2366430086350c6616f41ce85631e3611aa0ebc00103ae3494110821f1ad631fc6b083a31abe0da40038c0889333e3c17a41d78002086c11986491bb603c41d18dd106d2001c61440e18466000410d8ddb0c9237641d18dd106ce374a000c22f043a08dc11a80011a6631e407081d70746349c694836906ca300c696825f88860b62070c0e1043a08bc0008aeb046e34cc060804b04be0b742cd8745092e154c14d43358b2a419a16ec4eb08d1097e10e822f000208d463c82371a66075e6988d2907460d9c69340e1846a0874117800118f208dc6998d290746349c1b48007180500fe01a834a80031de419a80c100023fd47cc853d002e01e403d821302ae00fc0eb82dd04be14940fc80e118610b7637286530ab634d40bb81d10ae2346a0ebc56b007e0fc40ab80010a7a084c7fa807b00f240543bc804b03ae0184168cd9f03f1075e0258b27046a0cd406083b504be1b7c24c84071eda13fc305850b0c12075c4b4897f12ba0b744be425f91720c3409c891704be1e3201fc157000214f41098ff5002e3e6480a80c1212e00fc16886530dba167c69a868d02ed167e2608523018e07e426581c685a3425c11a822f0ac6148c279877e807f055c00090151fea425c86e853d042601ec00b8f990ad608d43bc8335045e0864163803f0ac63cf4329888b05de1204168843f0de636642ce84490a0619f46108c8b071e27ac231892085a300fc0fc8c8d1d7a18640978c90843326e41318a3e81c3030435a80c71eaa1a5407040618182146c275859b080e135201fc4eb09e200966468619192100062b582370ef20cd4117858f162a1e4c878895700ea130c2a280010b3e055c10c909712ba0fc437289fd12fa05dc26583b50c0225a416e897e8003163c03a821112ae13243bc822f046e1e4c19a879903ee30643ce800f004a00fc0e38cfd054603fc16887550e1a1bfc00080608f3b163c02c82878182008c0e3811f050e24da3ccc0750422030401c8063024624dc14080228b3f1de411782370f26055c84b82190dca16842cf479383a607ac3ef8d1d016e306210cc779066a055c3c990971f961b7c10c859e8ef31de4117821d046e08d46918d5b202a31f23c9c0c1222d1e36486826112111e2e2ae85571b4a19523bccd4d043608cc1188dc31cb2405465c46698cc619a470c4765a06a0c823afc32d05020aac011475d9d4235fc1198e2e8eb30cb418b82eb0de2126a3abc9290ffa38d23a7c67909351d2634681fe822304444398811058e213a3a2c51b0c3d1cfe4a790350a5d1c7e1e2873e8a6714cc22a46f980f61e6a1f9c6f90e3e0fca134c26911391cfe1df89f48e7735146dd82271c851c862738f848e3b032c0ba47198112008a38bc6bf0d6218ea07cc60101f11c5660089ec8e27085436a85b68e13113c3d246ef84d6097c4d846e78d1a0c8236acff5042a07ec264824f0a551b2e322886a8d930c2c362c6c514ae0f1452946c587820efc53a46c18782251235ec63703fd086629685b709360cb410c46b7865a23bc0bb40dd817e04b401683cb0e120372357c11f00451a4e2b9911e8b9312ec2e485168ce728dc4d6466f9dde16561ce83f0860b0f1418243b787820edc2ca405589d630b2028c05500a205d212dc50704b6306a068c09b00e60342336c5731dbe39dc0a746478bc217d2321c5031292166c7c784d50c0e05da2d4c2550b51190627587ad0411120e35d850908d60d7a006c00d0905124600684908bef003436a45bd801a1bba2dac00d0d8103f600680fc8b4300342d040eb801a03aa018c00d006103ce00680f28b3b003466f42ab801a0aaa2a9c00d0b69136e0068da2899700346d5449d801a2e3a24dc00d17ad12660068640892f00342de420f801a083a066c00d0199101e0068fd287d300347a4436f801a1fba0ffc00d1e3107760068ef283a300347804197801a3552061c00d018505de00686c482eb00340bb4171913e37ac4e1416b82fa0bf42a98f6082ab39dc7f44057801a015c1af412f801a067433a867b0ab23d2426a412585c609ec58840bd859a17da006c49d09362c0c00640b7809a07d47cd404589961314295400d816e0034357849709361af40b58045024a0ff40068a95025e2aa427380bd008a049424b849b08920fa43078a990b5e17443ee872b0f26077c547400d8d5e125c24d86bd02aa05c40ba800c82ab05d4022812507fe0032097c12f151205d4585412f9512011409283fd025e0dbc57d400d82aa1a4c006417586ee04ba0b8c44902aa18e20b5c63b080d058e2d882a51f763b9479c40b7816e04be0aa800c816f0114092816307fe102409780b682c7011409283ff06de0dac54e412f86d629f205bc045024a0ffc2048b96808b01140ff84970936112402281ff02aa) (q (ReplayFast.packedGroup 6 0xffc14e45378a6e17ea0a9c10702a517ee65e82311aa114de2fd82310a6e33122fdcd4f06ce35620a9c1f90bf607e40db8201036a054c3aa46ef9f1202640548bc1042e1dca0a9c24500ba054c00083310d0a3e2404c86a309f61bcc377475580021d5422b83208eab0004100824500ba054c0fc81b701321a8c27d81248e5b14f426a46ff8ba61ad435d806300ca0264122805d0662420c0548ec90cc203342e241259f1202640da81b7048a017410581251d92038c14e46f38152172c10781250539087e3cb8c89043e34b2174cd510436371210bc24500ba0cc410b8ed705d205d2377c3a9062e3cea34ac6790cfe05da340c2c711c119b634690f88cd716f42b1868d044105ce05981730b01192661084488c87059409180ea8c7b0ff41d64587927e0c04504457d84c241fc4d582bf118514de65e8367197508be11790dc898f0e742358d9e892b34d431c419392ee258c488899d032626920a8c1510929054e2be8152844308842b142b1835229dc24b82b10b7a1352155c60d01f60aac1a2422f87e609bc10c8263045d12660d48a7702ea3b5426d44958bce1b74344407b818e01ea11bc0c521ba0fcc13782630b0e26e4117c2c7135101ee025841d1e6d01e60448610808f07147ed8ed502e900060008047200a01ec04c8a3704b9011e03c807b0072125424c800100f208bc02384c7046e35a41b3863c898f36441b384c71ae908be24c80471ac208dc6c1407b800201ec03c80c1013206b464c825d0d6a031c8538f3680f701ec24c80c500f2011c0008537046e30246b08369045e357a29bc0c51832360c1b48d75045f0e5c117407b8932000403c804700f614dc11b8c091ac20da431ec4c71abd14de2818c191b060da41b98f1d1b16149c2218fee80f712640238537046e01ec6b445379832360c1ba8d90893301e40008537093117de35986a90c7115c66b7857118160dd46b9457186ce0da460b453780f200041ce8550880f030404c86d30aea3c8c0d684070b95126604c8498846b15d45e0803914360cc406085cb0bee047c76a80cb12920bcc35485a482a71aec35680c7009614dc87c85e30c7101e602381531fa2000419880c1015e01e411a85750bae3d8a11ac0471fa201e427580010132054c29e80c10ae101e60008099015e011c7e88079046a32141b3863d190108d60238079046a35840008099015e3f441b38d5f0c7b0e542face770b3f013c6cf870e8ab73f2c1838309122913ee19884f10bea08742b1422f9cee0aa2078c4eb0a7a167a023c001045e086c119823101e233446ed8075008e026427d8f6304ba2f84063911f03ee1ad406080390152018c091866105e513ee0238233045e03c41188cd1000213ec2638e8c89f713ec0fa800689f731741b48e90808f08cc11780f10002091474981e309ba156c8028da909f6026412e804b0c1e011c39687c11e22145a023c047146e31722adc22f01e208cc749821b1bb608c4668800104a609542ad8e8d1b3e0e5c76f455b86ce3a42263c3970aa103c600080f1098e156c31e8f630b3613ac2e585750a7a0cc406085030c8613540d684068c7b00042638f63098e00042ba85a50d5203c42ad822f074624ec03a85cb0662030401c804d0046047c17980cb015217da2adc001098e3d8c00084c701e2156c1178231199a15d419880c10bae2fbc1b48ccb0bf70e542a845d789d614f40fa86432072085a2adc4c7045e08c466780f10a7a33341b38ccb072a19b46cf44c781e214f400080c10132156c24c84c709d6167e1a685628933030424c44c7845e03c42ad859f074624ec2e58075098d167e1d1893b0b2b01342fd455b80020264078853d0182156c27585718ac60d34346825c869b0cc412a85030699156e0008099046208bc0608ccf0ab618c412e86ad0d6a031c0258f370bae1a2c1cf8fed1999156e117823100020264078853d0ab606cc0db8ccf09ba078c0608011199a162c65c83f3006a18f4150840520ee332a2adc007015d1266318825d0ac2012c79b85d71e350d3629382219a6a07fa10ec67b0aa503c6117821b0c920e8c6e880011e4203c41b38f0f06d2419c61441d7818212620a9c66b043a08d463c40e18dde088203dcd6106ea302203ccd69046a3232030c5991fea14f42ec807b00c100460c680b0800300440a981f701c201e42ad800103ad054e0a980e10ef201e20a9c0e100f2405400886fe80f302bc008c0e10ad61654070855b1fa23fd429e8011002e01ec109857100ce167c070855b1fa23fd403c857109d614f4109856b00021a9c32981531abe0e7c833833f00963b7a0a9c65f1ac231fc7e8834d06ca0ea437986810a0241246b681531ac515c62ad8fd1000235a42b881f901c214f410980010ab6358406083671abe13cc2868fef20a613541448dc68ae303842ad8fd120723fd22adc0e1000208cc2b88695202a31743aa877903ee40542ad477992ae130c03a87128eab038434a8571202a1bfe0ab8201018a425a34ac0af0ae303842b585710b2b43c44ab846b09923ff22b8c231046603840008cd11fea14f4008801700f6084c2b880670b2a167e2cc80608b2b08cc000823119a203847fa80790ae213ac2b586a720ce1a3476f4571846600041188cd1000203847fa8011002e333c03381f90a7a084c66680c106ce332c279850d1fde) (ReplayFast.packedGroup 6 0x9ba128cc01038e09442dc8291062a0c8223cc19300021a146008625071a3ff21d7c5bd0ac50e0e21a8a6084c70174131853084df3dbc31c8603038d03ce57a80170086064c05380a903f2022476480f320a508661df848904c226fa101c43b01f7426413782631369010e021820300020864195818d061e31341c180fb089e3b021c1c219189a0004187818d0656010c101844901f7005c39881f9209e03ec0754219802e010c1018001198e32d40fc822f0432410430c847900a63fba109c545042508661378513043108de00b87310ad632d4494837107560eb41fe8ec0808708dc0c9806304061204021426b924e240c21c88fc8087005c000831d062e3e0c1d785310326005c00083171f060ebc18e90dd063e00e40418383124e194423b804308b242943d24237832602a4101801715ea07e41358237189a142c17742378406005c0c98af503f209ac26581a914ee029c05480630072000411b81bb0b6a0c84155827b02460bdc17786a90cb6195c7a084d507424322135c1a914ee029c05480390c86255c03a826a8ae3048c76b81748a63017413088708707005c86e89270379080e00082030cfe19e4298819300c6422c02581770326005c0fc83e90e66071a101c0171802064c03181f9038e2bd42988065040641d43558345012a0042101c19300c607e457a80171802071c00091170642379c7f741bd80020be4101838304c206f2298c04b073a11ac16844fb814e02a403280631802023c044832100460cb409180c305021af2265c4cb1b9a086c6ad44cb846642e224cc4f10d4d047e08f817501960bda245c089011e008c190811f0d010fee24883610c0a3db218ccdc71fdd084e175821284930e2476f4193815e023c0c980c5015e064c124818d1cf6012c7de424984020b0400b90150326000434d855f074a0e740d682110642284c1f882f7076a0a0c13d8deb0caa17744b382e884231aa41fd41c18dd2132a0c9c193015d05262a781488327064c12490750d5643d40c68089011a3ebc1a2419384920804000831b061e0c7418c83a3031a0cac00b8089074208440d687b9075e07040f48192875f1b2c81685890b16086c6f9438393a224744e689d7212a23020e0c05103810c66124818d0656005c2b88581043613244ab88d285df112438441bd843206f421c8a3884d7132424c4249802e080484b420380020be41378263040608644da88951365080e1378263122d06f600082f9217e08620a9c2490466428a03dd06902be053c26484da802f005c03d40a18d520bda018c6e91cf60e0c2654017820e00c400b80c4806300c40a98099002e00040de8319011e122c79d8fc9075e401c02680a0837b054c0188099002e091402e85fb1e761a3412e869f037a080c135426d8c061112135c0af0ffe0eaa101c0010d1a3cec240820301060a9c04685a904d6010c177426b80020be4135826f04da25d448689810a6213ea135c00105f218c41358a33127e28fc4719095147118c600082f90c611a7e0a9809900621a3434f46318c6213ea2fdc031062e00022d4c6dd099500c60a98099002e00040188f3b0642023c7e4903900262f842d48a1b007a427a018c09900621ab412e86ab0002082c171824500ba1bbc0de81bf056e0d1444d84bf00762c9c2fd86f08ddf00c4356815301321a7e768825c80630004175820d05c6005c122805d066242f4018827302ee095415a4031802e000410682eb217a091402e869f1a6a00c4376c0350c711a7e0a98ed10dd918c64588999122242544d145378aea091402e83310dca34d40bb44fb8d3e260a0e2c2bf12e5005e083853d02a6091402e8331000213ec18b867f0abe19e42b08a650cda005c2ec817707d209cc0e244fb89f6026431844fb89f6095437c804d04a6054c377800102720c8417190070bde169437286ab02a60adc2ee853689f71be4026825504a6054c377853d048a01740008c0109f602c40c3832105c63d0c14e46f98dde02ba379c2b71da11bbe04c863104aa131a35ec2f7053a13c431b468185020bda31bc5390c17195c26a415382a6164c0a990350c151826238860909a9182e00081530402049604c8f63036e15d4122805d027203141908647024917c68108a428bc327ac3408a3a8a87113c2248ec089eb196c26a435f89220d7a23fc3170823172c05742738c16181c26a421799fe09ca107c54302ed054e083820f02a6085c0fc81b7036632d42088f270e6232d4000818712520dc476084050bf60c8431b8444841f085c10080630132091402e8331000202a403d820f00ea3b242f881f9036e091402e829d09ea023c2f985e10642083426a4217820e054c10b847f196a0d9c49445f18df21c7223fc47f2175085e10b807b848a017403d8f88842f080410b815308ae018c19880990152083c00081f9036e0954122805d066217ec19085f10d7917ee122805d05c608342a8c0350539151e2a38f3b006a40fa10bc1530096174c0d98217196a104666383f30b1624a210bc04b04023e240318099048a017419880a900ea085c78a8772842f012c7c4820100ca000410b848106420834377421780963e2403a820102a6174c19880990152091402e8ec9019a018c1078001042e10441cd8550842f018c19880990152083c03a8065048a01742248ed7042e05d42a386f9074e))) (q (q (ReplayFast.packedGroup 6 0xb7c10b8203000101a604480170086253c0c6903306b20004195821705be31340348107043607dc000829112ae0bbc6e390528437029c0618ec883df33040fa85d280d3010c00b894f03de01a4000832b042e0b7c0838203861e329a0f7d035008503ee27284e909c2364a068c2f70cae13d2034c043020e005c021894f031a40cc034835905be255c000832b042e31341778089014e019476b81750a021e6c29384ed053901a60fb9111008641d4355818d0656005c0d6808d0112184402bc50309b5010e00b80d100ae13ac10d81f5008619b42e94043802e034402b81ef04aa147402186350c5a13ac131908b0cd5010e00b825509d6098c000908b0df6080c10f80430a7a1a4407d8d3500d2088212ac0170002422c10b421b83de02ba10bc4eb1b32300433f86790b3907be00b805709d603441318001042e0cc404c86a30ac619fc341867909361b4c0f781f50dfd07be02b8001002e13ac06882170d46158c33f83310cf2126c13181ef1a6a19aa10bc01700ae13ac06882630002405410b84fb04360954316851d202a13ec33c8683014e02a41d18063010613ac04780890ab23b241be80a10192088411585c484ab0004341867f002e13ac131863b0ab234d210dc469002d085e00b805701a2098c0f7821703ee06a43208a770b422df40468089040e414a10bc1ef00ae03441d19015074a2b4c6098203043630bc6ef83691bc907be0688057002e00042758527180219fc33c906f0b39054e15b809784f60c8202bc05702a6025a0dec7a120cd054e16c801681ab02540484097815e005c04b805705b1028637390f10f5d025e044808f011a015c0688263002e000406a80970662028429181bd03ee1b9c79b8255036a3eb401140a18e86112204bc0d5011e034413180170002437404b81f7035229dc0de90f102a6132c07f8217052207ba04bc0d101aa015c1318017000210bc047808d089202840c7848101660c8404b875e848716cc2338461129907be83781ad037a1ad487986e68143022404782df089208542408b29035a028419040d580ae035406881ef045f026464a421984aa07da0f7c08904661bec1cb8203114a1d740fd846b01f5065e35d824281f703ec1e2821881ab022406880d5002e034402585d3036e065a06ac01705be08540a987a506e6191202bc0d51f26005c83380d5011e3e4c0c3801715ce3c2c280805681ab07bc22181ef002e0354068822f03ea3b0400b86fb20ce4014101c20321b908be06a80ae83df0354057804b01a2005c0fa8c210ba608bc66340d581a2098c00b808d01123b5c06a81f51d92308419481ee819303240d780cc83df034400b804b05be174c4ab822f099503ce306861081ab03cc22180d4837b148c316851d03fe168419080e38cae196c1be40d581e61104079804b08560344131808d01123b5c0418017000206b40f781bd0ba63e240da81b70046149c40184c316620b8c07180d483df429419384730b4e0c82079c08901a2098c04680170a0207bc3008523000241bc0d680f30dce1ab40fb863b1b3e24cc7998b6881e73b5c30081ff064216e40fb838f01e63e220f7c01701a214040cbc52709de08ca0c9c32d02ee065c30540fd9bce1d92068c193002e149402583f50326023c04180170a4a012c290851b00020f34068844901fa152c2cd855f074a0e743b28597065a11e430f863708e103f600b852501a2112421581930112023c04680830096000417c85a302961ac436f876501fa02a40538571033e068402e82f704c20434437887503de208207ec0170a4a034422480010326023c02585a30dbe1d94044808d035a10bc00b85210a3644440fb838f00b23c8c106802309aa038c50b40d18326023c1e68083002e149402585210a360004068854b0b36157c1d2839d0eca165c19684790c3e18dc2a9849703a211c430382a900c602a4053812301fa0a7223cc00105f20174130886f10ea21b441086cd091d0aa6047855f0eca0cb42cd866f0a3606b462c82a90c3e125c168443981c6008a1fdc02301c63192079d0531fde0164106842900460f9426a40d1802e1494025819301120fec0fa80630152029c2e9801720ce0b640688fe9099603cc45243fb8002064c04780170a4a012c2d186df0eca08cc1cb83f1002e146c154838f06b508ce609823306db134c1b68c5f06ca319a1b6c36d06e63a521c7c1f71bce414a13cc2790e8e393a168c08f202a1d142af87650cae0bda0c9c0af002e064c292804b03ea174c39882378ad60fc48334193802e018c0c987a11e7d064e00b85ef2116152c292804b03ea174c000906705b203941f88f8b0ad6061c3f480f30afa178410f842303a219e43b285f10cba1b3411b4017802e001c0c94117809e1b7c1fd817681e715f42f0843908762392021d0e71afd005e079804b032601940318043002e000408b80c5202a08442d28fbd0dbe0e741f88c590915045e079804b008618840218017022e09be2b583f105a1045e079804b0086005c00081170eca16943548f0d05ee09ec128d05303f108de1e6857d046e17c42f084670f9908de00082f90afa17c42f084a50f621f64807838f146903ce0218af5002e064c03186e503f209bc2f586128087010c07982368087010c4a7819300c603cc0fc85ef1e1a000400b850b08f20942285c67f0d06) (ReplayFast.packedGroup 6 0x1a400985570dca157408540d593120b0c4f840ad811e061c78584bf15ce02b424e80d4862b023c5738314860701a400986e502a615742ab805114c6042a17dc6e502a615742ab819f021712542ed878a81db03b408542ef915e260c15f896c82e305c43ad42e9800226b207bc19d034203dc1598321011e12fa171c89b097d0b067cb8a128027004c0348001176e26b2158cdcb198a08946ac409196521122009c01300a21df2009c091007a17bc03485e902a6014481c801314c62c344a98f6300223fd4158409181220144531806900a217bc2f482b90422054c2ab869b0a1a306c7f78d9f09aa3c8c80082e300a60f642e2409180a217740348001175d01a60a984eb0b3616641608069015e023c2af85570cde024462c82d080d30b040a985990b3613ac02880690552023c2ab809114c60b4669a86b6812341d4190406982a6166c83a81530aae422c2f78f0d058216642cd84eb00a240e45318d3500d2061c24e80908583054c2cc859b00a209fa158c2b9083d0aae6578d3d044a36ca154c55f02a7054c062428980521bf2143c95504df09bc1ba83691cbd09e61b888ba84df31241b38c5084c70c84130c27b05ed08ce113823f194906ae31c84030c7d010e171804301d5054e0a9851f046615bc2b9851118b206aa127c0270b7508ce1278152835706ac58f415380a2054c11986cb03260da477d8254846701443be823284ab000448d415380a216dc1198957205e3d8c7ab84ef0b2a409476881530002095413083691c1a34f411e8e2484c300046028c45047a30da12ac001046f34fc707823d1c6901f620583ac80c3018403e892d0606250a11aca2111c108ce02880af13da08cc28f8b7720721c4a119c233015e27b402885b7045a10842a190390e9508ce05789ed12923d8c11b422d815e16dc84742219bfa34e411e8e0883bb32341168d3083a30cb417181dd0539064e00089c08297112470840f180022ccc5ae822715d901f617d830912690186183830d0602282a02bc3691c1d014603e806100a2030410081f70a42146c078859b0b32101c21790530562155c02b40f180c2080428d852103ee014400087fb029606cc078414b80021fec0d68d9f20a60fc480083ed1ea1038671e823d1a8501f6057806180c201f406281f9073a038209fc235050d04967078e1506ce383203ec07d066a018208ec0011666088c576407d83ea3d8c030805100021e643fd406180a2022c063806100fa14f42f780c100ae07e40d981bb1f860a2430f406183ea3d8c03040c78002031c08e823b0452347a08ec0010239045e1b386711a8d01f684580510116030403e86a90d6a14e41088ed30a3613542a985c1053501f60288f0d0182045c7b181b71ffa0fc4800807d05e60a04764411784a20144845808b018214840e8906707e20b6429d837a82233e6411040c78002406a050c0011bfa32ac11d8d38811700042c78d3b195a08fc70b405191d2028410080a100a20494791911103ee06a453b81ad0116166c2cc82d1092e1d12045c0a103ee016405081f70a36049479181c7085e06a453b91110a4201440a5808b05de1f4435d856f111d022e6e380c7011609ec3b2408b830e022c15540c78dbe3bbc1af40a180a204940508211018a01940318af5206a157c24540a18142166c028866f20cd028681a81251e4602dc02880a70152019403180fd018e284c3e8813f0d7602840448ec921ea0442063c0fd029640d41778c210222031c24540fd80021f8a028c0af00a207e40928f23032608841088af51b3e0194031857301363fbc82981170b6a03f2110c0011666407455a4051832604947918001016e1f8483390350a3617bc84585990b3614841f88f8b05b2039429d81870222014426a419393da04960928193202a3d8c2ba84c6843f09e470e420d86e2388a092c0af041a40d410f85930249087e106826e80af0adc02b86ab0d763b4a106c1930b3202bc0fa85d3046d064e06281931ec6148410f87a300ea06d40db819f0dee06b4812842f0dbe1d9410684d5011a0fea10fc0af03261e8c7b141f189c607c210dcd371a8209e46a542039a7e41dc70d4193832603120f7c0a90435064e2b583f120ce15ac1f88d9f03ed03c62b580e187e2367a063c6df1119021e18b8a6480af09cc15b405188e2148428d86b31886064c190404b80ae07da021c1870641000600080af0086001a00bc01707c5011e27583ae802f1d3c4024001802e0004021873e8003012c04c833100860b0400b800101e203840c380870276022c023825d1ec6031a023c50300a2011a078c09909d61a8c4de825d1f123d5c153853701e1038602580430002038400b80430132031c12e80011f120a9c0468b0d03dd031e063911e83df005c297833104ba16842818ab10465054e37b842f0d561b7c0a940e19ec63c8c0468b0d0dee10bc35586df06420b8c37940698a321adc0ff83208097010c84b8089011e023416080170002012c2cd8599202a0e942af85570cde284c19080e1076a01a429a86b68097010c84b8089002e012c28f86e50daa19bc32280e1077e448c1da4069802e13ac021909705823d6c7ab83bf09fe3ecc2ee82e88097012c0219097011e00043e885a30dbe0c8400b85b712ae132c1778de70589010e021818d2066005c4a7804b00d207bc19580170002)) (q (ReplayFast.packedGroup 6 0x17b445a863b04ca1ba43ea8267114d0bd621d82d0822b22c42f684310e7a065c38b89930c0227840bb89a50dd242844c28fe51bce3fc46e382f512ee22144cc82750ec6045440042d1964606044578103020a26740838435132217b430089e10c7626842c686e90a9e2ffc177898301ce379c1848fe083032c8c000850f030210b421d88b111560f1430089e10bda22d431d82650dd21f5456688a68303041c2878001115e267421a89910bda180431d89e10dd226842c689830a9e314c0c088fb06e61da43e7826481d303a421c42ab85562012165cc3f03ca350a0e7cc4f039e3682155c5030395099e3b682f484cb00042a78590832315a40c8425d8002381212dc4ef1859088608384eb0ac614ac27f8694829f02640a74185800222d445888af1152229c2a781850ace2272107c0010441029626780a4827b0f0c3c440078efa001a09dc13d027605d2067c22b0197032c067420d8f7a161a101c32f058a2d0a0f6c6bf0d6218e20f1c6dd0c71035606a8904838b14fc1074011813600420e1c7b511da0efc47e41bf83da077c6c040eb9606135c82340d581aa083470d40d586ca02de1b58e3280cf078c6a840578ee20f8a01dcd3513c1005e36e868a800f03ac003400f838a0352003c0011482015c00381bf0c5a004c08386350c6640e400b908b001e25244f6808b042a15e412e400f8bde40e400980b700ce231c346800f0076274c0c38096837f005c10140e58c060ba202bc001148217bc009852f000e005c5d782c5184e0ec41d5805701ca06fc12d8f5107fe13da003ca41000d051682882cb0681041e26484c30a5503ae195801702ae17bc083818d061e03ac4f64007800e070a05bc52f118e16e405b81bf1f12051429541c3802e070a04bc2a1012e0a7212ec1770ba6099a101c757196a0d9c16841c38eae3b041b282d082731aec08bc6b50b8a2da2088c56b13d9031e454896b057e25f205ec9230d822542034c1110d2a031a00bc017006b004c02a4017800240e4531801700d2179c13686dd088a17dc2ff836f006a02f42798559092901a600b85ef211640e45318013180201a401a8a41017900d629e8ff5006a0d2c2e940bd8bde005c5319039211601a413282ab11ee045c1014069809a3d2c0e180690b721ab45328f88814b13142b140a18b62192a00bc013002e40c4600818d06563c342f78b831ff9024658088dd1c0e185c70540499e6e097200bc01700922c9c04a809900a73fd40634049802e012416280a08093014c0488649002e1ecc197804d025e0122048c0530c92004c6008017009a3e74351856309e201267a182a0802f004c00b8b27090217bc0248095013230040e18ff5083e120415982b9012e1aac40340178002004c00b82c5195634e4048868d062e19e433f836f0bb208946d740919a7200bc1f18c011c0e3d2c26e8265044a06546d787290d4e1ddc2798f131bfd005e009832f012219fc2b085590652005c09c82730c1a09944058831106a20e441980bd106d024602980130de202941908de701210296009806f222d014e009852f1482014a033cb0d0fe9014e02982c5068a3b4413284f91279014e02980071231014e0298265184213e40874053833a0134033803b09f2014c052850d1836191c1504053889e367c28380530d4a11aa1a2c0071c090cf66f2822519b90cd60008d43196608ec70843298d1a1a52121c49f04850c0e26c85c885fb000439d412f8ac204ba17dc6290da5094e000891e82731aac09c407b84a601ea0eac0130cd9049e000812683a718a43f941cd83a60752085c1cd021503d607a832885eb000419e40518352014205ec43701790bce4dd893085d343d41a240e180020384708428d851a0bca168cd3d1c4a08fc65742cf853a034c20a42c187560e4423983b0851f0a7414782a0846b08d416041e1989607846a84235846a0b241678a3a8583260c4cf82cd115d078e0f18e66856343d47d942a98c4e17820ecc901057e280a067c0cf02e9074e53b81d903a62a320eaca771686075454841cd94ee07340e98aec8217042c53b426f855209ba06ac0d511cd07160e288b4855325bc18582fd12f509be48a890b121908b60d682f484233b5c2144207840e13520f4cf3f20ce3eba0ebc60902ed072e09f8d39180e075468a415393aa301209fc38b06a607840ef8c1c82730674359827306dd042e5a181cb15e103de15c889b0bdd015e60d80e480a329dc1f4401382a6157c0a98051002603dc0858139202a015c83781ad1fbe14042c081d7030e018209cc59b09d63d8c281840680af004c000810b186e01440a983a300ae3832085c0f702a60cd402840f780a2054c1d182e900a2004c7ef80c10072084407b810b011e022403082f5009e1aba07bc0510152004c0a99015027e3d8a028c0af0552054c00980c70a7a0444060805101ee13ac09c40f783d2054c00980c70a7a3f7c0288f0d042203dc03082f3211e3d8c13d8ed083d3054c00980c70a7a044406080510aba042c09cc59b0b32175c7b185d905a208b2085c00100263854707805106ce290470640f788ae053c09c408182ca020476a40698c0616f4376401380261b9483a815306060b04034801305f60c0c0a9855f05f20144000810b033a03dc0f4880b106220d4417843b118a0afc076826f06ea0e8c158410b82a6) (ReplayFast.packedGroup 6 0x13b43d580a901e205d40f7828e837b004c09fc4ef08d10446088813f1d8212340098217066904fe088848d00260d64003806500c6008c16f81f5014e02a40f780cb037a08543d28217053104460098359000e01940318023023e07d422781fb0a0207842939067090613b42779005027e0e6c08841fb80260b720dec0130ba6159414e411f837a02240038013023e3b2419d8358823f11ec240818f014e07ec62684b30d521ac408f80c301960a64047832083f7001c0fa81bd014e018c38781bd000e067c168801d0026255c0fd8fc712560b7c2d086fa85a301944a98ec900ea2c9a0aec46f07ae057425886b30f0d0b3e2128448859727744c942c7878a1f9a10fc09b200a0b0a10dc21b0ce237e410f8e26858701d47f442bd8c7a0eaa15cc6670cd2392a159ce430cca3912109c49106c107ae0f589128127024c109404b8096080207dc0fb1aed0abe1ce8f1b1dbd01660ce805900450aae20e908716d10a9e74c837518bd08ce1e089f283bb24e40ee823312710a7e096846c83c300741ed8210823b04745a241bf9c5639142258e3880af27646af403b8076015c0f04067853e06fc033429f9c6634fc0f38e0084e31ad422d4167943a09c2024c629009101ee0b3807a84ff067c39642738026220a133c01310e1098600988788493004c42a42438026205a120c013106d08f6009866a819300840644221833e151a109c567076d083e0ce834c8413109c7514203865e16d20f9c4770c2903b615f80ec83d7266c231899e812337441128cca80bf017c0484119823243e20efc53b0b19076629e888b1f85074e0e9829f0476088c64f41d3990a34a41148d6081c31aac07041cf84e6223a0e5cedf0af60d820e0ce771835044e1e48112834b0f1412140d58046027c12440b781aa02da0c2c505208d02de71780b71c3505b63708f408147414c79080a31b3e13046b841498cea19ec2ce413f881e106209ac9a7133e119c48940a39e42367c0e98c5704ad027e04f80a282331ab446f41078d562282070c6b30d761afc0eb40c59e0e1a22055c1d91479028670c8e170cc6384a04ec0011bfe30d41b48e00812309044908893058e2502040c16d0101017e18683070be1015e0ef81eb181d010e1708118801b003437d804280a70b543a881a68087017c00080530086015c0068c4d116e04fc20f80e1031613cc1cf8771095e0c84104815b04c1017e021800d0a5e26f4375827e80af003409a80ab00ad010e000804300be32d476083770141017e0218001001a313410180530a5e16dc375815309de27b47ab852d09360bac04e821280870004029810700be041c062817100ea003462682030122063c217906b0ee206b43a182c500860acc75c87be818b041c45b405f82e21e94129819300be03f2048c0c51c0e38247008585134622c4048840d1e6904fe09f86e10d0a12b209fc4f30d4e03861cf8b2e81570e945974053801a063c07080ab0132025402980e1011504d61d188b681c3023c00681071e5205c424080e0820f004c29741059b3e0702070c0010ab638547088c371bfa017e30e8105116500ee69f8c3b03ca3802018c0af011a1c62007c135039604fc83c400d834a2c8c000800d034a004c246800f00be065c0188db9000212346a1822304423842018c4eb033e00c2007c50f0002003470281a5002638f40a484ef0596350c07087a51d8208f40cf80750082041c1cb86d50a562cc469a803b1cee140c18782b1001e06120a4c00d000224c2007d0a105de003c0a480c6839b126c26a41a5801a00040098c3f000214bc0d241c198420d6c1ae85090571069671d83751c5d068e19e8d7e82a7000417941159a8a0794620407d80fa0eaa006c01303820454006800102a6140c29584ef05e5054e09f8152830313bc35040a1988a301411f8bec801b070400685ed0a5d017e276862b0c5e179c1d7400d801a017c15040318a5e041c01d858c801b070402f81f3022a073400080a103020a9c03a81a30c1e072c61a8d011a7224cc01381a5001a074414e8e0b1f063b0c1728e0301a616a401882af0276025a0d1c2ff16620c3c1ee875909da14a20c0c1a301f902860d18be480bf07042978181041e183c00082970522017c6ff8e0b1a7202846fb405f84ce017c08a84ef07421a840e7426797ca06061338181018213ac2ac803a84cf04540e68297032e08820f9c43b00bd068e0d181f30301073e4ca84a1039e355a0f9c4eb13c217fc295405f80be07060b8811480bf017c29741a38556045202fc05f164505ae62281e51a91017e0b5805f120223f42a7811503460db427786a113dd068e0b58181820e16320b5c11513c2179c35985ff0c06017c47e88cb0a5613ac27787411a320c7c18b831d08be226446b88e1059e0af436c80d702d5017e08a85ed0e7a065c133805f05920b0c0e085ed0e7a065c02f82c90586060408281070b1a153c0008c4480bf17b4083858d0a1e00040d1838314ea017c3008c5518a618ec33186e9189e28e4243847306722544533876705761cd411f81f28347183c2f681070b1a000412d82d10a9e017c69c8c551892068c1328f73069d0b4602f8c5284cf17b439e89e10dba17fc7bc852a838328e40e089fe84cb175425c85ce830328f40e08a02822b24f4591818105a20454287842d05ea22ac1e2860113c2)))) (q (q (ReplayFast.packedGroup 6 0xc4c1f340c38882057200bc013002d021e17581d080d301a44f640438a02010a028c38508d501163018610802f030c00b86a7008a021c346807f08d60a3a022c0c3000e005c35380c300c6011433b867d00a21a341c640519f320d7a022c01700a2030c353806500c60464083828f0a7a053c0cf82af08d60354786856b03aa3cea00bc0170186007427980448187030c097853d002e00340a780b302b603343538877036e09fc1f68410819b030c23f86a68187005c279815280930f7c24482cd0385011600080b6802f0124022818f002e02641988051033e1a9c27990cb0e86048416884ab019a030c20b40498902011600081490ac2005c0a4805101c2067c198809900ea0e8c09481d7073a39dc6cf80490ba6011433941d78a7a08040fb84eb041d04a600380a91d9207bc1d280cd082d038600b80af01c2082c800828e81c3005c0a485610252067c0578ec914ca3c3404c853d01c2167c0eac653066215fc1368695051a0bea0a4c0170a7a163435384f3029202640ea83a5073217d405741d59c6239041b38e2082931a9c279845f0292172c51641498d4e13cc600853d0b1a005c028819f04160b5c4d680071d9208bc82481c908360a0410d4017a02a005c353856b09e60ea47e1805108020f7200bcfc3062e04bc00b85610a7a3f0c0cf81d909020a0c26a844906aa0a3a00bcfc3090a01443298317002d04be80a80ae81c3038469a844880a313c435384f10a7a067c02885df09a9014633d867500a208ac24c867b0cea04bc29e819f1f32126c2f18148825f13c435385e70902075433d86751f3213c429e819f043a075c0978449048d012604c8048812313cc1ca83ba80af024402b83670451088e1f983c50551024604889d9044608ec1b38ca4812328bc1b38090845332346988229145d0a5e12a836704a50a3e00e8d9f03c10a162f384850bee0cfa014c02900662ff2113cd5d044e373a139c5010a1a0782136c50d2009034e14e83dd01a509a60e4800684cf1684006425f8002341212cc0011bfd07d670d86711a7d071671086711a8905be6f38fef0569028605082b905650476041811d0e5e08e208ec11d02de101438b416f82de058420286b1096a123435f83f903e904767e38297000204720a4c4f1038a0522124c4eb1802092429340478d861ab435d8599008d093604c8120849318d43168046848f07f400642439ab216146a8415180fe11aa062c0c502a108ce276906c845700740f04217800236d210ac4e7005207940d342098e660ad20f1c60303c507fe22180ea83eb10a422740c581821b7428e85230189073634381cd0c9e19341be41e183f2001a0e6c5f70d0d05c60e4800702e1071636f84ed0cea15542cc821d0399068e34782591a31065e21d8304832316a4326864f06fa09b209dc007001904a600380ae8243001c059411f823e1b5c502411f933a1b444cf411186560cbc16240f18f4e3cc200ec00700c607d4078801d20ce047c2f788c70221047e04d8397039611ac22181178bda065a088c117000e03c44a7811f00ca148c8338f93079a018c28785ef04be04440d18325042d045e003806501e2148c83381f500c6067c10f85ef04be044616c80f518562da406a40ed80260d5a067c0130386122415f871f0026070c15f823311e9032619180c0803b419c07885ed01e2007412f8716803b045c00380f10222026c031801d0736110c0e5401d82223e4c07881170856047c003894f003a0194031851d01520324011843303ea033c3c8850f00b604ec076846b074e1ad42a58455024103b67c9842b0182032404d8385073a03b42d0900d02ea0bb409440ed81820be40cf800116560644365889703c203b40fd413b87de0a7208bc00701e2253c28e8111003a033c03280630152032401180c10136047c0cb873d08d60b641b1863b0dba045c4928209073604ec229839d048e06460cf82fc822f067c214816505ee023c19080c0819f02a404181a104563b24064c0712182065a00ec1110152020c04d80cf000e026c03181110152007404180c901e201942918021022e0d8c23580f1000e018c04d80a9003a008404180c903221ae42e281c48323001c00e802103de0a7208bc6bb0cc2045a088c00701e2148c03180652116044400e8021032207fc5b48285049907fe00380f12116026c0588187022206440108523129e147416c836303fe08541f286990c6a168424b865706420a6a10ac46b038b0e1c1be4191804218cc315862f032211ac2a981c506f90646010862282f330ac0e54111800e018c03281110046067c4f6800700ca018c0888023013602c40c3817901e207d42f788c7129e047c287854b042a0e1410b81218322004c134812104860afc124419180ba21bc408819104cd048606082f904d209cc090876e842f085c13482730876090a134c0c105f201742b48268842f21bc21d8810842b001c03280630222008c06084d100260ea4342858c8347067c0d181e103f6085440a83c50485085615f877a83f721bc1e2826683c3214c1e282488223001c078806300ca007c06a82d90886188a078c00700c6019400984b706b206f4078801d0112419c06a838916fa0eaa078c1bd00260b7c0fd80f10136029c16040f1a0ce047c0098359000e019408884491dae07ec0fa8c21096e0b7c80284691fd2) (q (ReplayFast.packedGroup 6 0x2d2c39080531e0a1c8c3948727001602ec05c87370e1a1f243a980d904ca174416980f102fa3cc425e85ab05461d9c3b580d30e9a000c6db82ad04960662004c0e11a06010c7178e01020634fc2738c3b00760022070c0431c5e0424719814301c2185c09f40e1828603841d18143024e37ec14a8e37021234fc71984dd07f238b40858d3f196200bc0848067032a38ca093c14301c204240338d3f1c6604fc26e8a550fba1cac82d802f074632c2070c1091a7e38cc26e80431c5e38d40ac8e370c2e05ec6fd8a550fba1cac11f8a6f196230ec09386cb000e01d4070417b852208da0acc40d028703fc084c0f9021238b469f80431c5e103471b801d0b5e30ec70084e70c362cb410a413f881a38da084c3f901f3010c00e82f28087010c1f58108808703e40218e37080626bc021820b1c6d010e07c8c3b008604fc69f40439c5a16bc39187270f1e050c20283fd1a0638c405f85ad07a638a420d8397072a32c40218e3482871ca43bb80f91876386c01581ec827f0854700410981f200ec0fa40f9803a03e42018e371a7e139c0848d031c0238cc16d86190e4e1f2454283eb1c59042620280f881ff019c0fa40f984d207d2077c007015900a6275802881bf0b1c10640cb9d92029c06540c38a0600a2050c46f0185024e0ac8cb0811f001c61d40878992130c014405d998632fc664814d18f901167388d0904263a1a021c6630f921ea42e6829f0c1e1f12020c187028500a60098526804f01040138029002604fc00e808900b207da014c39709de1a4c2354027804e419c27780ff0026316a013c05d20ce07c40138087005205ec35986a9012500a6043805d20ce07c401383a309de0e5c1d0851d0086183c020829d00520fac2e1873d0a9201d402280d28087147402e8397080a010a043c33b01420be483383a3008203fc0098089011e253c0e18045017a0f342448001019e0cdc3b38711010e067c3c2843d11d6035c1b98108810f0284277805d01fe253c047851d07460e5c1d081cd0642038c0db808700870fe407c8042810f06dc14e808703e6104a02ec05d00262b5a049c60f07460e8431d81f907d600a202ec4fd07460e8459586ad0d76028483381f1004e13bc1cb80410106143c00990e50c1e0cec31d81f908560fac221829d0f0a14cc01486c503860224047894f0002011419080bd0912033c14182bb0d9e43ac02e8a59149e272c53380ef012500a601480df09be08643ee872b125e303c6a88cf7049e35f210cc4df04ca174433185af1d39037e63387c31cd2343474f84e701bd028600082a107f20e841d1868f20ce009c05082191876380471686db1a7d086627780130d8a0cec23441f18392007400780130301009e27780ff002611a410e829d05420e841d184ef0f0a009c00e8219072e010419d81cd062a02244a78321008a0f7414183bb019e089a07fc01304b5036e1738320804f0e8c74383a31b26087412f8229004e086407f81f101b602fc75583eb043507c60f280270e161c9c0d3800103e108a600e8152843b00740a98405043200041b98e3e84370dcc7564219800238da109ce7f029a356a105c5010415083e0008d008417004c1194205800e10ac006414b889e052a0fcc405081a18ea0b3c16705dd07ce2a485c2829b00cc0a641ef869216b20a6c7210e521c34391878f029a3be42328efe83db13947894159825a340a02ec24500ba3cda001c00302b107a62f980e7063e0a820e6c6dd039902c605780b101360a3a0d5ce651cfe161473e40df81fe037a051c3190145030e06186ab0d5206aa001c001000501ae035806d042d04762b383c11f5502ce08e80b283b700745d74169802e2f9204cc0990ba605a412b41d980020ef20d9c099036623542e98257003a08620ebc1f7001902d605a824883ab02d4109404b816a012a065c0b50195074e05a874883a302d411e41bd816a07ca0dbc0b50b4106be05a8b8282ef02d40bb4175816a05d20d5d01307ae289a0d4c18f031a1bc20bdc0b504cd04260bd81088243026c0904169802615fc2a08219003a07e20b1c18f08f9058636e85e502bf1804228414f9ea209b42b5402386c2133401140f5816a13ac317862b0a3a16f42f183ae80b33fbc07a8058828301441c28aac823b04740a784c9014e057c0b9411d814e1b2c0c9811d06ea094a08ec09b02be07a2088c36904a9042e39387c9150902d60008b4302222d640a0816116be047435f86b10c761014568860f14ee2bb408584e70e421c8c39380b50f922a145a88b2104ee2d020b0c5ed02222d640a0c1bd0239044608e8a7703520cb40b081690656143c0ed8163168206ac0d7829303f22d140a0826f0bce04420d7c50f02c62d040d58ad116422d445af84d90c322a143ee872b05b62bb20d5ca7703520a540fc81d082c704740b1840d14ee0a940ed850f03520cbc5af81ed0c3207e44b8416394ee0a9456881ab02c62d7a0d5c50f023a1ac419786bf080606ac246861d0206233a08ec001047204741b38b4c823b04740d780832115047608e81b7003a3c2a0e8c1ed022106de0008b5882bb004c45841538002311a0a4c001186d04be04d818f024100a60148cf7004e303a02bc05703a503564c689631222269406a89768253079478240099e0a002414440e1823a07ba022c343008903560008204819b) (ReplayFast.packedGroup 6 0x1fa2019c3750065016e17c80610336017a027c1770846013a002c05b000e0724201800481670a3c154846b07121ccc17440ab8afe124a049cc2103c61122042c343032101b62a789a080d703b42a780aa80bb144c28a8092809713bc0614043835a3b8c025402f828a0f1411a402d878a000a012c09b0085002638a81c6800b0e7c1ca80b3080a0fac035801d000a01b4004802f005a139c02e820f034e1c8c3c780851a1e34442d7844b0049021627381a70e4a1bd439387c90e463b7479c8619097a12ec2d7851706fe0f04685405d81660024016840507d601ac00e800500da0e7c39087230e521c9c3928edd0e1a1c143e486f500ba0a2c2738ea51d3a39b479c8619097a12ec28b83c106fd017639087270f9216bc0a68017044a372479c8dee805b10141f5806b072a00740028009073e00b411881be805b101412f802f00da00741f5839f005a3a9c7398ea9025a1b8c16d402d880a097c036801d073e00b47578e8105b61c8c76e878f070212f42a6402d880a037412f400980d610141f5801d000a0e7c0048d8f04be03746c44009872a0fac202839f001233ec67c85af089600b43c08795004b00941e7402d880a0e7c67d83eb19f2112c821801719e500261ca801d07d60e7c0048d8d1aae361430c84d90b5e02fc54287d70f1e0f4c012c41b01d50026016806d07d604b40048d53017e0f2c3808084801304b4016806d003a0fac06e8d870c3200243c18707010900261f583951afa07fc009801701d634ac22089db07660f7a002c39f074600146468c7d18da00946458c91190e136454285af03dd00161cf83a3000a33ac12f8cc919ca33bc22582db0e463b748218017195100161cf83a309ce002463a820f18e631c430c85af08962a143eb87dd0f1e1cac1ea800503290026273839f0746017405d8ce90c32002205dc7210e4a1bd439387c90e463b741d184f3029a336c67186191e72099432f83030b060f0435389db194101ae1f58405073e0e541d1806b19b2335c6418cd5029a31ba035c3eb080a0e7c1ca801700d6089410b406b99ea35ec6bc802d025a02fc03540b3880a02ec0598153073e0e541f580bd000231045fc80dd187902f66318bfb029a318205dc40501660e7c1ca8c0d17ee305406e83eb182102ce20283a3073e2fcc1f58be917e22fd40a68bea809f013c0ea40a1878a243a04fc4890d9202f2008c011073a11aa01bc037130a055c01b8985061e00dc4c280b3013e02840c6812101a9028601b8985063600dc0ab8984813f00dc8188984806f000407089110666057404f80d90126051401b80bb02c6028422089a51332044c77e409f933a08140708f1f1ea62314070891108c6027c4cc40e18482445a06cc447027500de049852f087e02ec2208b23006d034e211816d089103362428106818b004c13540bb802605741658984806f0b1412e4009991633ac6398ce103ce0022015c02b006e301201dc03b000d02e600981a88167063412640a188820282056c27b02dd027e04f845f015a0e1402881410d6a15ec1eb834708b502b6009845f093e0a3c3628467017a039c18a409f8946117c24f86510be602ec2fc868d00a2122414781c3078a0efc0008261015a06f405e83df060e27746768a490ed60f5c38d845913ca04345738083072e435409840938126267c6268093133e1204009809f107203ba049c0b9018a269c0598913078a024a062c0c5093e004c08f89a30166244c0bf800101a6117c0f583270d2e263c1e1810f027a12a42a587bb019a1db45b1898681a7031424f8013023e268c059891302fe034c3dd893d0949034e3b68b63078e261a062c0b3122625e418080010026268c81889871f0e1dac3db8197116502ee32884750ad902e600989a2816702cc4c38001093e02e40f489a7061224f446240b3817202cc0c489a2816702cc05d873912c902ee50387ed12f21f4c08d83110f6e051c459845f0306129a05cc013078a268a059c1e9134d027e4d189a7130e244c185809f133e04d41e280011efd027e4c389a713460c2c097898f0002153c08e4093861a05fc233854f03b21a742df408f816602ba035c70300d5022e30182b080d701ac042406782463b5c0ba40538bce031201dc1a10115002e14780c10016014c033808f06a200f41cb83a116d2013c01d841307c20f6404f81ca80771aec01e83f900760612047c06700a6002c06083eb06a204e4003808b81520224065406780160e5c2354053801600f4060840307ee0e5c0278273208e120c01dc0890421002e045828f0016100c1cf84f3007615cc08c403b872a11aa005c01d001600ec014404382f20eea01dc00106e23852019c0011c2900a6000800280170004708400982161c82001c029001638cc00480031c6e03846818d3f09ba0fdc71680bf00ce3c12014c02901c2340c0218e2f0202023a014cd3f0392002c71984dd01c2340c01980031c6e00241fb8e2d017e102471880431c5e3c140ca88f10e46024c3c783971c52112c21a83d08017002c00e8c3a8017002c71680031c6e0fdc004400b80b6002c0fb85031c02038469f91111a06004c0218e2f0206000c71b80bf0252138c71a80f50051002e00e80430019002607c80fe80070024001801d00cd000e0708d031a7e00cc0218e2f1c02040c273861b05ca38b42e3829d04ea))) (q (q (ReplayFast.packedGroup 6 0x209200ac0170042006c00f80150045005e002894f0052003c01e800b019e000c00b86bb0c0217f42358fef0039005e002894f0052003c01e800b019e006400b8f21013239dc03f81b501d1005e0068005129e00a4007803d0016033c00c829100062c9404d80170a4614740e9802f064200940d680d0805700f4014800300260694035836c804b15ac161807c8033000c592800f000a253c0068025003200ac00b85230a3a071c0e9804d212100ae790826d044239da012c005005600940da8098804b000c592800f000a253c00680170a4614740e98321004a133c1418550804b414c012402b800600c2012c00500060eec00ec3870039005e1288004801f04ac001834305c60034002894f0b720c843738084801b04ac007800d02ae00f401480030026005c45180de802f00ac007c00d02ae002c01e8029001e0a14004400f801600140ab80c1007a00a400485e700a61b74291851d019a0742006c00f000600340a480290066000c0a48001015e00940228e0c801f003c0ab800b007a00b2007c00f000600340a48029006a00cc00280ab013603040148003002e13bc05782c30021005e002800305c6309c00b81ce806b03040018013014a00bc048893a805f004c0ef804708d5003e006800f0057001400180af005e180c0dc808d005500be00180af000a030401e808d01120004079814a80570224072400f82ae002c01e80cf005100360ab803d0052004c04f800502ae0184005800d001e016c35d846b00be02ac13d856b05e1003e00281570182000c35986b5015e01c4046861100bd0036002815700c2030400686b30d52038c464400d800a000c0068523040100360ab8061001e00342358003029e08b200ec37d03f9003e00184cf07da0a0c0ad8ee31f29003606080050d6a0ee42bb857f210e3e5414183ba8017007400180af000a08040228003000a08040fb804b00390016002801304b600d400280130a5e00f4014800b03860144164894f0911002e006800b038200d40078001000602bc1cd8114801b002c0e0800f00060004057839b0389002e01a8003001a0014009852f0c5a04cc015803f01ee00bc0148003043e002a017c0031d3606340174035800a000c02784ef013900ae01a8004801f00140098055000a001c22f8003001a082c01e80290026003c01b81ad011e061c015852f004e022401c80a10346002a015c03d00a1003e00280130a5e183c001800d04160004007818101f601040158f130eea1f2402b803b1c15015e02b8264808301046ff4057993a198c0b540419a7a079461c403b9a9607946234005800602bc02b8005007a05c4028883501120234009803700060034224803b08d63fbc1cb839d01160a1c0208167206201b2002c003001a110c0b88013006e017402c803d000200147034059807a05c4028809b0006398a02bc02902e2004c1e2803680a300a400989e6809f004c61640458bda009a020c029000601041b38c6a808300a400182a6807b00f42868003031e05ca01ec041007a000c0fe8c4d015e0234044833b16520b1435582b0807b00fc01480030026001c01e81fd006e091c02783a308060fac20283a1041e01140d5858504863a140a68e6e809f000c143803d8006004c27c81f700790106020818f0006023a026c20b03ad01060c7801309d612042b180b51866021a01fc003001d00f6223852e807715dc2bd803e80730e141388050805f004c01b802900060f041e280c7136e059a012c3690051007612c8029000600041b48c34800b00140144017870e0eea008c003001704440c94007800602ba002c013005d000e14780070006007457a82ab051e11ac1c48003000e019400e805903c1000e001800507262c0a002c09b0006063c00e8005000e00e403b8af50196004416180a30412002a008c09b2002019c117400b803a414c0f0400581362c9c001c003000a00040ed4003801640c400880050002007400180b70c920022008c00b000a000400e819d000e01948188003016e0a3c0048fef084601cc054868d0c220544034400b800e0194014828f0136007457a80630016080c39980ab000a000405b8ba3089201cc6e3815b0152063405c801108d61ad42bb805b024a3c241314011945615ac02780db00ad002e00e8af500520a3c0028001016e2e8c1678009031a41d40d786ad024600442358f3b052d00260098222800b005c003807b000a002401d81b30d1a00a4147846b072a15ac01280c51175001600480a7007601d40008013001600f41fe80d3000e0014201801d0126041487a81bb057a0d441c38389040d005e00480a7007600f403d801708061124610840507fa06740268041012d005e03d8017051e02ac003401780f6002401d8007002e00a476080c5004b01d40538009051e018c01d803d078a02cc35d89ed015a06c200bc06300f600ec01e8013002e0e54279806f01020094147407b8012029c03a802d8002004c005c3f3005a0aa2004c03b164e002c0c7803b000e3c9c0318481003a07840048095031e00f41fe82e90d5612ca004c01300f60022005c03b0902029c03a801d08ba41ac0c5839f0d561aa402d800b0642102420583dd03ba09e44fb40a7831a02c401dc01d03c2029c01d8089072e367c0aa80a280eb007405d83a3014e078407e8075072e05546cf40bb82d2) (ReplayFast.packedGroup 2 0xadc13e8030801b0014001818d20ea02bc88880430d56023403c4001801e00144a7800d05f2002c01e8029000600040678b25079a005c0cf819d034223640fd804d053a035c00a844302be058408b873d0d8e00bc19080c908d60bdc7658379021a0594573876b0cb2020c013871b0ec20f240158137089a)) (q (ReplayFast.packedGroup 1 0x2c014800d000200f40048005005206cc00786bb000e004c04d82c308d60e5c1ce801080270034000800b007a00a40098048801f001400181b905c6) (ReplayFast.packedGroup 0 0x280032222))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25665 : (runProg 6 (evenMask 217) (s25665,get4 s25665 0) p25665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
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
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h36 h72 h76 h82 h86 h88 h90 h92 h99 h100 h102 h104 h106
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s25665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z5648,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2175 106),(R Z6748 u82 82),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u127 Z3050 127),(R (R (R Z7505 u88 88) u92 92) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z244,Z4706,Z244,Z244⟩,⟨(R u90 Z1267 90),Z5951,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u102 Z2388 102),(R Z6907 u82 82),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3220,(R Z7684 u92 92),Z3220,Z3220⟩⟩,⟨⟨Z580,(R Z5053 u76 76),Z580,Z580⟩,⟨(R u22 Z1508 22),(R (R Z6206 u82 82) u104 104),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 (R u99 Z2623 99) 113),(R (R Z7083 u88 88) u92 92),(R u113 (R u99 Z2623 99) 113),(R u113 (R u99 Z2623 99) 113)⟩,Z3372⟩,⟨⟨(R u15 Z764 15),Z5263,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1896 u38 38),(R Z6491 u92 92),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2855,(R (R Z7275 u82 82) u104 104),Z2855,Z2855⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4146,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1080 22),Z5728,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u99 Z2217 99),Z6776,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3093,(R Z7527 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z343 79),(R Z4922 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z6019,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2465,Z6940,Z2465,Z2465⟩,⟨(R u63 Z3241 63),(R Z7825 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z657 79),Z5116,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1550 u86 86),(R Z6238 u88 88),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2686,(R Z7189 u82 82),Z2686,Z2686⟩,Z3465⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5309,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1968 102),Z6563,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7339 u92 92),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4338,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1096 22),Z5751,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u106 Z2269 106),(R Z6802 u88 88),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3123 u92 92),(R Z7561 u88 88),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4963 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1401,Z6083,Z1401,Z1401⟩,⟨(R u113 Z2525 113),(R Z6977 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3260 127)⟩,⟨⟨Z718,Z5146,Z718,Z718⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z6350 u88 88),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2739 113),(R (R Z7209 u82 82) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3547⟩,⟨⟨Z964,Z5486,Z964,Z964⟩,⟨(R u36 Z2036 36),Z6664,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2956 113),Z7412,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3793⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4498,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u22 Z1184 22),Z5857,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2351,Z6857,Z2351,Z2351⟩,⟨Z3182,(R Z7662 u92 92),Z3182,Z3182⟩⟩,⟨⟨(R u106 Z492 106),(R Z5008 u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1471,Z6160,Z1471,Z1471⟩,⟨(R u49 Z2547 49),Z7023,(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z745 79),Z5218,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u100 100),(R Z6399 u88 88),(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R u99 (R Z1815 u97 97) 99) u100 100)⟩,⟨(R u102 Z2796 102),(R (R Z7241 u82 82) u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3613⟩,⟨⟨Z982,Z5594,Z982,Z982⟩,⟨(R u106 Z2119 106),Z6704,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u106 (R u90 Z3001 90) 106),Z7450,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4050 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1049,Z5660,Z1049,Z1049⟩,⟨(R u106 Z2179 106),(R Z6753 u82 82),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3061 127),(R (R Z7510 u88 88) u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z4730,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1274,(R Z5964 u82 82),Z1274,Z1274⟩,⟨(R u106 Z2393 106),(R Z6912 u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3225,(R Z7690 u104 104),Z3225,Z3225⟩⟩,⟨⟨Z588,Z5058,Z588,Z588⟩,⟨(R u22 Z1515 22),(R Z6215 u82 82),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 (R u99 Z2634 99) 113),(R Z7116 u92 92),(R u113 (R u99 Z2634 99) 113),(R u113 (R u99 Z2634 99) 113)⟩,Z3412⟩,⟨⟨(R u79 Z787 79),Z5267,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1901 102),Z6531,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2875,(R Z7282 u82 82),Z2875,Z2875⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4178,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1084 22),Z5738,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2238,Z6782,Z2238,Z2238⟩,⟨Z3097,(R (R Z7539 u88 88) u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u72 Z390 72),(R Z4929 u76 76),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1364,Z6028,Z1364,Z1364⟩,⟨Z2479,Z6945,Z2479,Z2479⟩,⟨(R u127 Z3248 127),Z7841,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z669,Z5125,Z669,Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6276,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2695,(R (R Z7195 u82 82) u104 104),Z2695,Z2695⟩,Z3495⟩,⟨⟨Z917,Z5432,Z917,Z917⟩,⟨(R (R u102 Z1972 102) u104 104),Z6611,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2912,Z7351,Z2912,Z2912⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4358,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1135,Z5825,Z1135,Z1135⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6819 u92 92),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u63 Z3128 63),(R Z7565 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4986 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1411,Z6095,Z1411,Z1411⟩,⟨(R u113 Z2530 113),(R Z6981 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z726 15),Z5178,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6363 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2750,(R (R Z7213 u82 82) u88 88),Z2750,Z2750⟩,Z3561⟩,⟨⟨Z970,Z5496,Z970,Z970⟩,⟨Z2083,Z6679,Z2083,Z2083⟩,⟨Z2966,(R Z7430 u92 92),Z2966,Z2966⟩,Z3823⟩⟩,⟨⟨⟨Z194,Z4522,Z194,Z194⟩,⟨Z1191,Z5864,Z1191,Z1191⟩,⟨(R (R Z2369 u38 38) u42 42),Z6876,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3197,(R (R Z7671 u92 92) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R Z5030 u76 76),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1481,(R Z6172 u82 82),Z1481,Z1481⟩,⟨(R u49 Z2551 49),Z7031,(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z749 79),Z5236,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1831 36),Z6440,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u63 Z2815 63),(R Z7245 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3617⟩,⟨⟨Z986,Z5603,Z986,Z986⟩,⟨(R u106 Z2163 106),Z6713,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u106 Z3005 106),(R Z7472 u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4078 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1070 u86 86),Z5698,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2184 106),(R Z6758 u82 82),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3073,(R Z7517 u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u102 Z291 102),(R Z4909 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u90 Z1320 90),(R Z5982 u92 92),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6916 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3229,(R Z7716 u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z621 15),Z5070,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1529,(R Z6222 u82 82),Z1529,Z1529⟩,⟨(R u36 Z2661 36),Z7167,(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3434⟩,⟨⟨(R u79 Z794 79),Z5299,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1923 u97 97),Z6547,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2882,(R Z7290 u82 82),Z2882,Z2882⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4210,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1088 22),Z5743,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2249,Z6790,Z2249,Z2249⟩,⟨Z3109,(R (R Z7548 u88 88) u104 104),Z3109,Z3109⟩⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),(R Z4934 u76 76),(R (R (R u72 Z403 72) u88 88) u104 104),(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨Z1382,Z6038,Z1382,Z1382⟩,⟨Z2503,(R (R Z6952 u88 88) u104 104),Z2503,Z2503⟩,(R u127 Z3252 127)⟩,⟨⟨Z692,Z5135,Z692,Z692⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6292,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2699 u100 100),(R Z7199 u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3501⟩,⟨⟨Z940,Z5456,Z940,Z940⟩,⟨(R (R u102 Z1976 102) u104 104),Z6623,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u49 Z2921 49),(R Z7400 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4438,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1154,Z5833,Z1154,Z1154⟩,⟨Z2319,(R Z6826 u92 92),Z2319,Z2319⟩,⟨(R u127 Z3153 127),Z7584,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4990 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1415 u26 26),(R Z6114 u88 88),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u113 Z2536 113),Z6990,(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z732 15),Z5187,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z6378 u88 88),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u22 Z2771 22),(R (R (R Z7231 u82 82) u92 92) u104 104),(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3582⟩,⟨⟨Z974,Z5503,Z974,Z974⟩,⟨(R Z2105 u42 42),Z6687,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z2989 u26 26) u42 42),Z7434,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4542,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1200,Z5868,Z1200,Z1200⟩,⟨(R u102 Z2376 102),Z6895,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3202,(R Z7676 u92 92),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z531 15),(R Z5043 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1495,(R (R Z6186 u82 82) u92 92),Z1495,Z1495⟩,⟨(R u113 Z2572 113),Z7036,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3316⟩,⟨⟨(R u79 Z753 79),Z5245,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1835 36),(R Z6456 u92 92),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u127 Z2837 127),(R Z7252 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3632⟩,⟨⟨Z990,Z5607,Z990,Z990⟩,⟨(R u106 Z2167 106),Z6725,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u90 Z3009 90),Z7485,(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4114 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1075,Z5703,Z1075,Z1075⟩,⟨(R u106 Z2188 106),(R Z6762 u82 82),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3086,(R Z7521 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R Z4917 u76 76),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z6008,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6934 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3235 63),Z7766,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z646 79),Z5094,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1536,(R Z6230 u82 82),Z1536,Z1536⟩,⟨Z2678,(R (R Z7181 u82 82) u104 104),Z2678,Z2678⟩,Z3454⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5304,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1958 102),Z6555,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2886,(R (R Z7313 u88 88) u104 104),Z2886,Z2886⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4246,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1092 22),Z5747,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u36 Z2259 36),(R Z6796 u88 88),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R Z3119 u92 92),(R Z7556 u88 88),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4954 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1392 u92 92),Z6063,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2511 49),(R Z6971 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3256 127)⟩,⟨⟨Z697,Z5142,Z697,Z697⟩,⟨Z1628,Z6330,Z1628,Z1628⟩,⟨(R u113 Z2731 113),(R (R (R Z7203 u82 82) u88 88) u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3531⟩,⟨⟨Z951,Z5462,Z951,Z951⟩,⟨(R u99 Z2015 99),Z6655,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨(R u113 Z2946 113),(R Z7406 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4466,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z1177 u88 88),Z5853,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2344,(R Z6832 u104 104),Z2344,Z2344⟩,⟨(R u127 Z3164 127),(R Z7641 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z5000 u76 76),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1452,Z6147,Z1452,Z1452⟩,⟨(R u49 Z2543 49),Z7015,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z741 15),Z5192,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u99 Z1811 99),(R Z6390 u88 88),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u102 Z2787 102),(R (R Z7235 u82 82) u92 92),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3591⟩,⟨⟨Z978,Z5507,Z978,Z978⟩,⟨(R u106 Z2112 106),Z6695,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z2994 106),Z7441,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4638,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1260 u26 26),Z5915,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u102 Z2383 102),(R Z6902 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3212,(R Z7680 u92 92),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z556 79),(R Z5049 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,(R Z6195 u82 82),Z1500,Z1500⟩,⟨Z2594,(R Z7047 u82 82),Z2594,Z2594⟩,Z3325⟩,⟨⟨Z758,Z5256,Z758,Z758⟩,⟨Z1871,(R Z6479 u92 92),Z1871,Z1871⟩,⟨(R u127 Z2847 127),(R Z7266 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3641⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z5643,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2171 106),(R Z6734 u88 88),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3025 63),(R Z7491 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,Z5649,Z1023,Z1023⟩,⟨(R u106 Z2176 106),(R Z6749 u82 82),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u127 Z3051 127),(R (R Z7506 u88 88) u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z247,Z4710,Z247,Z247⟩,⟨(R u90 Z1268 90),Z5959,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u102 Z2389 102),(R Z6909 u82 82),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3221,(R Z7685 u92 92),Z3221,Z3221⟩⟩,⟨⟨Z581,(R Z5054 u76 76),Z581,Z581⟩,⟨(R u22 Z1509 22),(R Z6210 u82 82),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2624 113),(R (R Z7088 u88 88) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3376⟩,⟨⟨(R u15 Z765 15),Z5264,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1897,(R Z6492 u92 92),Z1897,Z1897⟩,⟨Z2859,(R (R Z7276 u82 82) u104 104),Z2859,Z2859⟩,Z3670⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4158,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u22 Z1081 22),Z5729,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u99 Z2223 99),Z6777,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3094,(R Z7528 u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z344 79),(R Z4924 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,Z6020,Z1341,Z1341⟩,⟨Z2469,Z6941,Z2469,Z2469⟩,⟨(R u63 Z3242 63),(R Z7830 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z658 79),Z5122,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6244,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2688,(R (R Z7190 u82 82) u92 92),Z2688,Z2688⟩,Z3488⟩,⟨⟨(R u22 Z876 22),Z5310,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R u102 Z1969 102),Z6566,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7340 u92 92),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4346,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1100 22),Z5752,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u106 Z2271 106),(R Z6803 u88 88),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3124,(R Z7562 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z434 65),(R Z4964 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,Z6088,Z1402,Z1402⟩,⟨(R u113 Z2526 113),(R Z6978 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3261 127)⟩,⟨⟨Z719,Z5147,Z719,Z719⟩,⟨(R Z1656 u88 88),(R (R Z6354 u88 88) u92 92),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2743 113),(R (R Z7210 u82 82) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3553⟩,⟨⟨Z966,Z5487,Z966,Z966⟩,⟨Z2038,Z6667,Z2038,Z2038⟩,⟨(R u113 Z2958 113),(R Z7423 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4502,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u22 Z1186 22),Z5858,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2352,Z6859,Z2352,Z2352⟩,⟨Z3194,(R (R Z7668 u92 92) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R Z5009 u76 76),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1478,Z6163,Z1478,Z1478⟩,⟨(R u49 Z2548 49),Z7024,(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z746 79),Z5219,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6410,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨(R Z2801 u86 86),(R Z7242 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3614⟩,⟨⟨Z983,Z5595,Z983,Z983⟩,⟨Z2121,Z6707,Z2121,Z2121⟩,⟨Z3002,Z7451,Z3002,Z3002⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4054 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1063,Z5662,Z1063,Z1063⟩,⟨(R u106 Z2180 106),(R Z6754 u82 82),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3062 127),(R (R Z7511 u88 88) u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4904 u76 76),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1277,Z5968,Z1277,Z1277⟩,⟨(R u102 Z2394 102),(R Z6913 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3226,Z7694,Z3226,Z3226⟩⟩,⟨⟨Z590,Z5061,Z590,Z590⟩,⟨Z1516,(R Z6216 u82 82),Z1516,Z1516⟩,⟨(R u113 Z2635 113),(R Z7152 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3417⟩,⟨⟨(R u79 Z788 79),Z5288,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1905 102),Z6539,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2878,(R Z7285 u82 82),Z2878,Z2878⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4186,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1085 22),Z5739,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2242,Z6783,Z2242,Z2242⟩,⟨Z3099,(R Z7545 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R Z4931 u76 76),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1366,Z6031,Z1366,Z1366⟩,⟨Z2492,(R (R Z6947 u88 88) u92 92),Z2492,Z2492⟩,⟨(R u127 Z3249 127),Z7842,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z671,Z5126,Z671,Z671⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6284,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2696 u100 100),(R Z7196 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3496⟩,⟨⟨Z935,Z5441,Z935,Z935⟩,⟨(R (R u102 Z1973 102) u104 104),Z6612,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u49 Z2914 49),(R Z7380 u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4362,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1141,Z5826,Z1141,Z1141⟩,⟨Z2300,(R (R Z6822 u92 92) u104 104),Z2300,Z2300⟩,⟨(R u63 Z3140 63),(R Z7566 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4987 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,Z6099,Z1412,Z1412⟩,⟨(R u113 Z2531 113),Z6982,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z728 15),Z5183,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6373 u88 88) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2753,(R (R Z7214 u82 82) u88 88),Z2753,Z2753⟩,Z3572⟩,⟨⟨Z971,Z5499,Z971,Z971⟩,⟨Z2095,Z6680,Z2095,Z2095⟩,⟨Z2976,(R Z7431 u92 92),Z2976,Z2976⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4531,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 Z1193 22),Z5865,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6881,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3199,(R Z7673 u92 92),Z3199,Z3199⟩⟩,⟨⟨Z512,(R Z5032 u76 76),Z512,Z512⟩,⟨Z1482,(R Z6174 u82 82),Z1482,Z1482⟩,⟨(R u113 Z2568 113),Z7033,(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z750 79),Z5239,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1832 36),Z6447,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u63 Z2823 63),(R Z7246 u82 82),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3618⟩,⟨⟨Z987,Z5604,Z987,Z987⟩,⟨(R u106 Z2164 106),(R Z6714 u82 82),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u90 Z3006 90),Z7480,(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4102 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1071 u86 86),Z5699,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2185 106),(R Z6759 u82 82),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3075,(R Z7518 u88 88),Z3075,Z3075⟩⟩,⟨⟨(R u15 Z320 15),(R Z4910 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1321 90),Z5991,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6929,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3232 63),Z7730,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z622 15),Z5071,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1530,(R Z6223 u82 82),Z1530,Z1530⟩,⟨(R u36 Z2664 36),(R (R Z7174 u82 82) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3437⟩,⟨⟨Z811,Z5300,Z811,Z811⟩,⟨(R u102 Z1955 102),Z6548,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2883,(R Z7292 u82 82),Z2883,Z2883⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4230,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1089 22),Z5744,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R u36 Z2250 36),Z6791,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3111,(R (R Z7549 u88 88) u104 104),Z3111,Z3111⟩⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),(R Z4935 u76 76),(R (R (R u72 Z404 72) u88 88) u104 104),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨(R Z1388 u92 92),Z6043,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2504 u104 104),(R Z6954 u88 88),(R Z2504 u104 104),(R Z2504 u104 104)⟩,(R u127 Z3253 127)⟩,⟨⟨Z694,Z5136,Z694,Z694⟩,⟨Z1606,(R Z6294 u88 88),Z1606,Z1606⟩,⟨(R u49 Z2706 49),(R Z7200 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3503⟩,⟨⟨Z948,Z5459,Z948,Z948⟩,⟨Z1977,Z6627,Z1977,Z1977⟩,⟨(R u49 Z2932 49),(R Z7401 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4454,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1167,Z5834,Z1167,Z1167⟩,⟨Z2339,(R Z6827 u92 92),Z2339,Z2339⟩,⟨(R u127 Z3154 127),(R Z7616 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4991 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1418 u26 26),Z6130,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2538 113),Z6999,(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z734 15),Z5188,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z6379 u88 88),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R Z2774 u38 38),(R (R Z7232 u82 82) u92 92),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3585⟩,⟨⟨Z975,Z5504,Z975,Z975⟩,⟨(R Z2107 u42 42),Z6688,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7437 u104 104),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4546,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1207 u8 8),Z5869,(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6897,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3203,(R Z7677 u92 92),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z550 79),(R Z5044 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1496,(R (R Z6188 u82 82) u92 92),Z1496,Z1496⟩,⟨(R u113 Z2573 113),(R Z7038 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3318⟩,⟨⟨(R u79 Z754 79),Z5246,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1836 36),(R Z6474 u92 92),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u127 Z2840 127),(R Z7254 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3633⟩,⟨⟨Z996,Z5628,Z996,Z996⟩,⟨(R u106 Z2168 106),Z6727,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 (R u90 Z3010 90) 106),Z7486,(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4118 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1077 22),Z5705,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2189,(R Z6765 u88 88),Z2189,Z2189⟩,⟨Z3087,(R (R Z7524 u88 88) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R Z4918 u76 76),(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z6011,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6935,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3237 63),Z7768,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z647 79),Z5098,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1538 90),(R Z6231 u82 82),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2680,(R Z7185 u82 82),Z2680,Z2680⟩,Z3456⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5305,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1959 102),Z6559,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2896,(R Z7317 u88 88),Z2896,Z2896⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4318,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1093 22),Z5748,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u36 Z2260 36),(R (R Z6799 u88 88) u104 104),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R Z3120 u92 92),(R Z7558 u88 88),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4955 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1393,Z6071,Z1393,Z1393⟩,⟨(R u49 Z2515 49),(R Z6972 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3257 127)⟩,⟨⟨Z705,Z5143,Z705,Z705⟩,⟨Z1629,Z6336,Z1629,Z1629⟩,⟨(R u113 Z2732 113),(R (R Z7204 u82 82) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3536⟩,⟨⟨Z952,Z5463,Z952,Z952⟩,⟨(R u99 Z2016 99),Z6656,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R u113 Z2947 113),(R Z7407 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3764⟩⟩,⟨⟨⟨Z141,Z4470,Z141,Z141⟩,⟨(R Z1179 u88 88),Z5854,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2345,Z6836,Z2345,Z2345⟩,⟨(R u127 Z3165 127),(R (R Z7645 u92 92) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z5001 u76 76),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1468,Z6151,Z1468,Z1468⟩,⟨(R u49 Z2544 49),(R Z7016 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z742 79),Z5209,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u100 100),(R Z6391 u88 88),(R (R u99 (R Z1812 u97 97) 99) u100 100),(R (R u99 (R Z1812 u97 97) 99) u100 100)⟩,⟨Z2790,(R (R Z7236 u82 82) u92 92),Z2790,Z2790⟩,Z3593⟩,⟨⟨Z979,Z5508,Z979,Z979⟩,⟨(R u106 Z2113 106),Z6696,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u90 Z2995 90),Z7442,(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4678,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1262 90),Z5935,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u106 (R u102 Z2385 102) 106),(R (R Z6903 u82 82) u88 88),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3214,(R Z7681 u92 92),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z557 79),(R Z5050 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u22 Z1502 22),(R Z6196 u82 82),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2598 49),(R Z7049 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3326⟩,⟨⟨(R u15 Z759 15),Z5257,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1892 u38 38),(R Z6483 u92 92),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2849 127),(R Z7268 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3661⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z5645,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u106 Z2172 106),Z6740,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3037 63),(R (R Z7494 u88 88) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u22 Z1025 22),Z5650,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u106 Z2177 106),(R (R Z6750 u82 82) u88 88),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u127 Z3056 127),(R (R Z7507 u88 88) u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4714,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u90 Z1271 90),Z5960,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R Z6910 u82 82) u104 104),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3223,(R Z7686 u92 92),Z3223,Z3223⟩⟩,⟨⟨Z585,(R Z5055 u76 76),Z585,Z585⟩,⟨Z1510,(R Z6211 u82 82),Z1510,Z1510⟩,⟨(R u113 (R u99 Z2632 99) 113),(R Z7094 u88 88),(R u113 (R u99 Z2632 99) 113),(R u113 (R u99 Z2632 99) 113)⟩,Z3378⟩,⟨⟨(R u15 Z768 15),Z5265,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1899 102),Z6494,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2871,(R Z7279 u82 82),Z2871,Z2871⟩,Z3680⟩⟩,⟨⟨⟨Z35,Z4170,Z35,Z35⟩,⟨(R u22 Z1082 22),Z5730,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u99 Z2224 99),(R Z6779 u88 88),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3095,(R Z7529 u88 88),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z346 79),(R Z4925 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1343,Z6023,Z1343,Z1343⟩,⟨Z2477,Z6943,Z2477,Z2477⟩,⟨(R u63 Z3244 63),Z7837,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z659 79),Z5123,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6248 u92 92),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2691,(R Z7191 u82 82),Z2691,Z2691⟩,Z3489⟩,⟨⟨(R u22 Z877 22),Z5311,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u102 Z1970 102),Z6567,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7341 u92 92),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3743⟩⟩,⟨⟨⟨Z88,Z4350,Z88,Z88⟩,⟨Z1129,Z5823,Z1129,Z1129⟩,⟨Z2274,(R Z6804 u88 88),Z2274,Z2274⟩,⟨(R u63 Z3126 63),(R Z7563 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4965 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,Z6091,Z1403,Z1403⟩,⟨(R u113 Z2527 113),(R Z6979 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3263 127)⟩,⟨⟨Z720,Z5168,Z720,Z720⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z6358 u88 88),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2744 113),(R (R Z7211 u82 82) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3555⟩,⟨⟨Z967,Z5494,Z967,Z967⟩,⟨(R u36 Z2047 36),Z6671,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2961,(R (R Z7427 u92 92) u104 104),Z2961,Z2961⟩,Z3810⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4506,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1187,Z5859,Z1187,Z1187⟩,⟨Z2358,(R Z6866 u104 104),Z2358,Z2358⟩,⟨Z3195,(R (R Z7669 u92 92) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u106 Z503 106),(R Z5010 u76 76),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1479,Z6167,Z1479,Z1479⟩,⟨(R u49 Z2549 49),Z7026,(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z747 79),Z5220,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1829 36),Z6428,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2806,(R Z7243 u82 82),Z2806,Z2806⟩,Z3615⟩,⟨⟨Z984,Z5596,Z984,Z984⟩,⟨Z2125,Z6708,Z2125,Z2125⟩,⟨(R u106 Z3003 106),(R Z7469 u104 104),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4062 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1064,Z5681,Z1064,Z1064⟩,⟨(R u106 Z2182 106),(R Z6756 u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3063 127),(R Z7512 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),(R Z4906 u76 76),(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨Z1280,(R Z5974 u88 88),Z1280,Z1280⟩,⟨Z2401,(R Z6914 u82 82),Z2401,Z2401⟩,⟨Z3227,Z7695,Z3227,Z3227⟩⟩,⟨⟨Z618,Z5062,Z618,Z618⟩,⟨(R u22 Z1520 22),(R Z6218 u82 82),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 (R u99 Z2636 99) 113),(R Z7156 u104 104),(R u113 (R u99 Z2636 99) 113),(R u113 (R u99 Z2636 99) 113)⟩,Z3418⟩,⟨⟨(R u79 (R u72 Z792 72) 79),Z5289,(R u79 (R u72 Z792 72) 79),(R u79 (R u72 Z792 72) 79)⟩,⟨(R u102 Z1906 102),Z6540,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2880,(R Z7287 u82 82),Z2880,Z2880⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4194,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1086 22),Z5740,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u36 Z2247 36),(R Z6786 u104 104),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3105,(R (R Z7546 u88 88) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),(R Z4932 u76 76),(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨Z1367,(R Z6034 u82 82),Z1367,Z1367⟩,⟨(R Z2501 u104 104),(R Z6948 u88 88),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3250 127),Z7848,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z689,Z5127,Z689,Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6286,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2697 u100 100),(R Z7197 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3498⟩,⟨⟨Z938,Z5443,Z938,Z938⟩,⟨(R (R u102 Z1974 102) u104 104),Z6615,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u49 Z2917 49),(R Z7381 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4366,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1142,Z5827,Z1142,Z1142⟩,⟨Z2317,(R Z6824 u92 92),Z2317,Z2317⟩,⟨(R u127 Z3151 127),(R Z7567 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4988 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,(R Z6102 u82 82),Z1413,Z1413⟩,⟨(R u113 Z2533 113),(R Z6985 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z730 15),Z5184,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1712,(R (R Z6374 u88 88) u104 104),Z1712,Z1712⟩,⟨(R u22 Z2762 22),(R (R Z7227 u82 82) u92 92),(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3575⟩,⟨⟨Z972,Z5500,Z972,Z972⟩,⟨Z2096,Z6682,Z2096,Z2096⟩,⟨(R Z2986 u42 42),(R Z7432 u92 92),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4534,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1195 22),Z5866,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6884 u82 82),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3200,(R Z7674 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z518 15),(R Z5033 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1483,(R (R Z6178 u82 82) u88 88),Z1483,Z1483⟩,⟨(R u113 Z2569 113),Z7034,(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z751 79),Z5243,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1833 36),(R Z6454 u92 92),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u63 Z2826 63),(R Z7247 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3619⟩,⟨⟨Z988,Z5605,Z988,Z988⟩,⟨(R u106 Z2165 106),(R Z6717 u88 88),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u106 (R u90 Z3007 90) 106),Z7481,(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4106 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1072 u86 86),Z5700,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2186 106),(R Z6760 u82 82),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3080,(R Z7519 u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z4913 u76 76),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u90 Z1324 90),Z5992,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6930,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3233 63),(R Z7752 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z634 15),Z5072,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1532 90),(R Z6226 u82 82),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u36 Z2666 36),(R (R Z7176 u82 82) u92 92),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3451⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5301,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1956 102),Z6551,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2884,Z7296,Z2884,Z2884⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4238,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1090 22),Z5745,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u36 Z2251 36),(R (R Z6794 u88 88) u92 92),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3114,(R (R Z7550 u88 88) u104 104),Z3114,Z3114⟩⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),(R Z4936 u76 76),(R (R (R u72 Z405 72) u88 88) u104 104),(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨(R Z1389 u92 92),(R Z6046 u88 88),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2505 u104 104),(R Z6956 u88 88),(R Z2505 u104 104),(R Z2505 u104 104)⟩,(R u127 Z3254 127)⟩,⟨⟨Z695,Z5137,Z695,Z695⟩,⟨Z1617,Z6306,Z1617,Z1617⟩,⟨(R u49 Z2719 49),(R Z7201 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3510⟩,⟨⟨Z949,Z5460,Z949,Z949⟩,⟨Z2001,(R Z6636 u104 104),Z2001,Z2001⟩,⟨(R u113 Z2940 113),(R Z7403 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4458,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1168,Z5835,Z1168,Z1168⟩,⟨Z2342,(R Z6828 u92 92),Z2342,Z2342⟩,⟨(R u127 Z3162 127),(R Z7633 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z455,(R Z4997 u76 76),Z455,Z455⟩,⟨(R Z1420 u26 26),Z6139,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u113 (R Z2540 u97 97) 113),Z7010,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z737 15),Z5190,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u99 Z1808 99),(R Z6382 u88 88),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2781,(R (R Z7233 u82 82) u92 92),Z2781,Z2781⟩,Z3586⟩,⟨⟨Z976,Z5505,Z976,Z976⟩,⟨(R Z2108 u42 42),Z6691,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z2991 u26 26) u42 42),Z7439,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4550,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1235,Z5870,Z1235,Z1235⟩,⟨(R u106 Z2380 106),Z6898,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3208,(R Z7678 u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z551 79),(R Z5045 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1497,(R Z6190 u82 82),Z1497,Z1497⟩,⟨(R u113 Z2575 113),(R Z7045 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3320⟩,⟨⟨(R u79 Z755 79),Z5247,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1837 36),(R Z6475 u92 92),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u127 Z2841 127),(R Z7255 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3637⟩,⟨⟨Z1006,Z5629,Z1006,Z1006⟩,⟨(R u106 Z2169 106),Z6730,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 (R u90 Z3011 90) 106),Z7487,(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4130,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1078 22),Z5707,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2212,(R Z6767 u92 92),Z2212,Z2212⟩,⟨Z3091,(R Z7525 u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z340 79),(R Z4919 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z6012,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6936,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3238 63),(R Z7819 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z648 79),Z5099,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1539 90),(R Z6232 u82 82),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2682,(R Z7186 u82 82),Z2682,Z2682⟩,Z3458⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5307,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1960 102),Z6560,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2906 u104 104),(R Z7332 u92 92),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4322,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1094 22),Z5749,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2261,(R Z6800 u88 88),Z2261,Z2261⟩,⟨(R Z3121 u92 92),(R Z7559 u88 88),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4958 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1399,Z6079,Z1399,Z1399⟩,⟨(R u49 Z2518 49),(R (R Z6975 u92 92) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3258 127)⟩,⟨⟨Z711,Z5144,Z711,Z711⟩,⟨Z1630,Z6339,Z1630,Z1630⟩,⟨(R u113 Z2733 113),(R (R Z7205 u82 82) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3538⟩,⟨⟨Z960,Z5484,Z960,Z960⟩,⟨(R Z2027 u104 104),Z6659,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2953 113),(R Z7408 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4482,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R Z1180 u88 88),Z5855,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2347,Z6837,Z2347,Z2347⟩,⟨(R u127 Z3166 127),(R Z7647 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z5004 u76 76),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1469,Z6152,Z1469,Z1469⟩,⟨(R u49 Z2545 49),(R Z7017 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z743 79),Z5211,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u100 100),(R Z6394 u88 88),(R (R u99 (R Z1813 u97 97) 99) u100 100),(R (R u99 (R Z1813 u97 97) 99) u100 100)⟩,⟨(R u102 Z2791 102),(R (R Z7237 u82 82) u92 92),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3594⟩,⟨⟨Z980,Z5587,Z980,Z980⟩,⟨(R u106 Z2115 106),Z6699,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z2997 106),(R Z7446 u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4694,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1264 90),Z5942,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u106 Z2386 106),(R (R Z6905 u82 82) u92 92),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3217,(R Z7682 u92 92),Z3217,Z3217⟩⟩,⟨⟨(R Z562 u76 76),(R Z5051 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1503,(R Z6202 u82 82),Z1503,Z1503⟩,⟨(R u113 Z2621 113),(R Z7051 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3352⟩,⟨⟨(R u15 Z761 15),Z5260,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1893 u38 38),(R Z6484 u92 92),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2850 127),(R (R Z7272 u82 82) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3663⟩,⟨⟨(R (R Z1020 u82 82) u92 92),Z5646,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R u106 Z2173 106),(R Z6741 u104 104),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u127 Z3045 127),(R (R Z7501 u88 88) u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u22 Z1027 22),Z5659,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u106 Z2178 106),(R (R Z6752 u82 82) u92 92),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u127 Z3057 127),(R (R Z7509 u88 88) u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u72 Z275 72),Z4718,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1273,(R Z5963 u82 82),Z1273,Z1273⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6911 u82 82),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3224,(R Z7687 u92 92),Z3224,Z3224⟩⟩,⟨⟨Z587,(R Z5056 u76 76),Z587,Z587⟩,⟨(R u22 Z1514 22),(R Z6214 u82 82),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2633 113),(R Z7113 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3380⟩,⟨⟨(R u79 (R u72 Z786 72) 79),Z5266,(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨(R u102 Z1900 102),Z6512,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2872,(R Z7280 u82 82),Z2872,Z2872⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4174,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1083 22),Z5731,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u99 Z2230 99),(R Z6781 u92 92),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3096,(R Z7530 u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u72 Z380 72),(R Z4926 u76 76),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1356,Z6027,Z1356,Z1356⟩,⟨Z2478,Z6944,Z2478,Z2478⟩,⟨(R u63 Z3247 63),Z7839,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z660 79),Z5124,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6272,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2694 u100 100),(R Z7192 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3493⟩,⟨⟨(R Z888 u26 26),Z5312,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6607,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R (R Z2911 u88 88) u104 104),Z7349,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4354,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1130,Z5824,Z1130,Z1130⟩,⟨(R u106 Z2280 106),(R Z6805 u88 88),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u63 Z3127 63),(R Z7564 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4980 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,Z6092,Z1404,Z1404⟩,⟨(R u113 Z2529 113),(R Z6980 u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3264⟩,⟨⟨Z721,Z5169,Z721,Z721⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6362 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2745 113),(R (R Z7212 u82 82) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3560⟩,⟨⟨Z969,Z5495,Z969,Z969⟩,⟨(R (R Z2054 u8 8) u38 38),Z6675,(R (R Z2054 u8 8) u38 38),(R (R Z2054 u8 8) u38 38)⟩,⟨Z2965,(R Z7429 u92 92),Z2965,Z2965⟩,Z3814⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4510,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1189,Z5863,Z1189,Z1189⟩,⟨Z2364,(R Z6867 u104 104),Z2364,Z2364⟩,⟨Z3196,(R (R Z7670 u92 92) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R Z5011 u76 76),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1480,(R Z6170 u82 82),Z1480,Z1480⟩,⟨(R u49 Z2550 49),Z7029,(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z748 79),Z5221,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1830 36),Z6432,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u63 Z2814 63),(R Z7244 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3616⟩,⟨⟨Z985,Z5597,Z985,Z985⟩,⟨(R Z2135 u97 97),Z6711,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u90 Z3004 90),(R Z7471 u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4070 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1065,Z5694,Z1065,Z1065⟩,⟨(R u106 Z2183 106),(R (R Z6757 u82 82) u104 104),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3071,(R (R Z7515 u88 88) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),(R Z4908 u76 76),(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨Z1287,(R Z5976 u88 88),Z1287,Z1287⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6915 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3228,(R Z7715 u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z619 15),Z5069,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u90 Z1527 90),(R Z6220 u82 82),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2647,Z7160,Z2647,Z2647⟩,Z3420⟩,⟨⟨(R u79 (R u72 Z793 72) 79),Z5290,(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,⟨Z1911,(R Z6544 u104 104),Z1911,Z1911⟩,⟨Z2881,(R Z7289 u82 82),Z2881,Z2881⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4202,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1087 22),Z5742,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2248,Z6788,Z2248,Z2248⟩,⟨Z3108,(R (R Z7547 u88 88) u104 104),Z3108,Z3108⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4933 u76 76),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1381,(R Z6035 u82 82),Z1381,Z1381⟩,⟨(R Z2502 u104 104),(R Z6949 u88 88),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3251 127),Z7850,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z690,Z5134,Z690,Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6291,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2698 u100 100),(R Z7198 u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3500⟩,⟨⟨Z939,Z5450,Z939,Z939⟩,⟨(R u102 Z1975 102),Z6620,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2920 49),(R (R Z7399 u88 88) u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4426,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1153,Z5828,Z1153,Z1153⟩,⟨Z2318,(R Z6825 u92 92),Z2318,Z2318⟩,⟨(R u127 Z3152 127),(R Z7573 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4989 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1414,(R Z6103 u82 82),Z1414,Z1414⟩,⟨(R u113 Z2534 113),Z6989,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z731 15),Z5185,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z6375 u88 88) u104 104),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u22 Z2768 22),(R (R Z7228 u82 82) u92 92),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3578⟩,⟨⟨Z973,Z5501,Z973,Z973⟩,⟨(R Z2104 u42 42),Z6683,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z7433 u92 92),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4538,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u22 Z1197 22),Z5867,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u106 Z2375 106),Z6893,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3201,(R Z7675 u92 92),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z519 15),(R Z5042 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1494,(R Z6182 u82 82),Z1494,Z1494⟩,⟨(R u113 Z2570 113),Z7035,(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z752 79),Z5244,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1834 36),(R Z6455 u92 92),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2834 127),(R (R Z7250 u82 82) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3620⟩,⟨⟨Z989,Z5606,Z989,Z989⟩,⟨(R u106 Z2166 106),Z6720,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u106 Z3008 106),Z7483,(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4110 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1074 u86 86),Z5702,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2187 106),(R Z6761 u82 82),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3085,(R Z7520 u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z4916 u76 76),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u90 Z1333 90),Z6007,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6932 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3234 63),Z7761,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z645 79),Z5091,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1533 90),(R Z6227 u82 82),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2669,(R Z7177 u82 82),Z2669,Z2669⟩,Z3452⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5303,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1957 102),Z6552,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2885,(R (R Z7308 u88 88) u92 92),Z2885,Z2885⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4242,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1091 22),Z5746,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2252,(R Z6795 u88 88),Z2252,Z2252⟩,⟨Z3118,(R (R Z7551 u88 88) u104 104),Z3118,Z3118⟩⟩,⟨⟨Z406,(R Z4953 u76 76),Z406,Z406⟩,⟨(R Z1390 u92 92),Z6062,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2509 49),(R Z6957 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3255 127)⟩,⟨⟨Z696,Z5140,Z696,Z696⟩,⟨Z1627,Z6310,Z1627,Z1627⟩,⟨(R u113 Z2727 113),(R (R Z7202 u82 82) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3517⟩,⟨⟨Z950,Z5461,Z950,Z950⟩,⟨(R Z2002 u35 35),(R Z6644 u104 104),(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u113 Z2943 113),(R (R Z7404 u88 88) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4462,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R Z1176 u88 88),Z5836,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2343,Z6829,Z2343,Z2343⟩,⟨(R u127 Z3163 127),(R Z7637 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z459,(R Z4998 u76 76),Z459,Z459⟩,⟨Z1447,(R Z6144 u104 104),Z1447,Z1447⟩,⟨Z2541,Z7012,Z2541,Z2541⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z739 15),Z5191,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u99 Z1810 99),(R Z6388 u88 88),(R u99 Z1810 99),(R u99 Z1810 99)⟩,⟨(R u102 Z2782 102),(R (R Z7234 u82 82) u92 92),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3589⟩,⟨⟨Z977,Z5506,Z977,Z977⟩,⟨(R u106 Z2110 106),Z6692,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2992,Z7440,Z2992,Z2992⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4634,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1259 u26 26),Z5871,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u102 Z2382 102),(R Z6901 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3211,(R Z7679 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z555 79),(R Z5047 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,(R Z6194 u82 82),Z1499,Z1499⟩,⟨(R Z2593 u82 82),(R (R Z7046 u82 82) u104 104),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3324⟩,⟨⟨(R u79 Z757 79),Z5255,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1838 36),(R Z6476 u92 92),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u127 Z2846 127),(R Z7256 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3639⟩,⟨⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z5639,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2170 106),(R Z6731 u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3024 63),(R (R Z7489 u88 88) u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4142,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1079 22),Z5726,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R Z2214 u35 35),(R Z6772 u104 104),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3092,(R Z7526 u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z341 79),(R Z4920 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z6015,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2454,(R Z6939 u104 104),Z2454,Z2454⟩,⟨(R u63 Z3239 63),(R Z7821 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z656 79),Z5101,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1545 90),Z6234,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2684,(R (R Z7188 u82 82) u88 88),Z2684,Z2684⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5308,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1967 102),Z6562,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2907 u88 88),(R (R Z7336 u92 92) u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4326,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1095 22),Z5750,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u36 Z2262 36),(R Z6801 u88 88),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R Z3122 u92 92),(R Z7560 u88 88),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4962 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1400,Z6082,Z1400,Z1400⟩,⟨(R u49 Z2524 49),(R Z6976 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3259 127)⟩,⟨⟨Z717,Z5145,Z717,Z717⟩,⟨Z1631,Z6347,Z1631,Z1631⟩,⟨(R u113 Z2738 113),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3540⟩,⟨⟨Z961,Z5485,Z961,Z961⟩,⟨(R u36 Z2035 36),Z6663,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2955 113),(R Z7409 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4494,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u22 Z1183 22),Z5856,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2348,Z6846,Z2348,Z2348⟩,⟨Z3177,(R Z7649 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z5007 u76 76),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1470,Z6159,Z1470,Z1470⟩,⟨(R u49 Z2546 49),(R Z7020 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z744 79),Z5214,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u100 100),(R Z6398 u88 88),(R (R u99 (R Z1814 u97 97) 99) u100 100),(R (R u99 (R Z1814 u97 97) 99) u100 100)⟩,⟨(R u102 Z2793 102),(R Z7238 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3595⟩,⟨⟨Z981,Z5593,Z981,Z981⟩,⟨(R u106 Z2116 106),Z6703,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u90 Z2998 90),Z7448,(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4698,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1265 90),Z5943,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u106 Z2387 106),(R Z6906 u82 82),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3218,(R Z7683 u92 92),Z3218,Z3218⟩⟩,⟨⟨Z579,(R Z5052 u76 76),Z579,Z579⟩,⟨Z1504,(R Z6203 u82 82),Z1504,Z1504⟩,⟨(R u113 Z2622 113),Z7080,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3357⟩,⟨⟨(R u15 Z762 15),Z5262,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1894 u38 38),(R Z6487 u92 92),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2852 127),(R (R Z7273 u82 82) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3665⟩,⟨⟨(R (R Z1021 u88 88) u92 92),Z5647,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u106 Z2174 106),Z6746,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u127 Z3049 127),(R (R Z7502 u88 88) u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25665 ok25665)
