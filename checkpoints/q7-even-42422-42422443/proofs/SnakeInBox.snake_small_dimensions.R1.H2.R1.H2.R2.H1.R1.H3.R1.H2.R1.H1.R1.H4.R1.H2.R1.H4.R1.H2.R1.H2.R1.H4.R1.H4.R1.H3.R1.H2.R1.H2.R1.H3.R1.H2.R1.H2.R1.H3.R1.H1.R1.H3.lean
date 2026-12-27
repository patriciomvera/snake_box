import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s35773 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 7969876220142187741192) (lf 57349)) (node (lf 10847144912192639614982) (lf 117658683621460) (lf 7969840214434912895026) (lf 10847144912192639614982)) (node (lf 14698504331) (lf 8043708252224643252268) (lf 14698504331) (lf 14698504331)) (node (lf 16175177963) (lf 891817740720455718) (lf 16175177963) (lf 16175177963))) (node (node (lf 1187977) (lf 3342697) (lf 7969840197942238478356) (lf 1187977)) (node (lf 855780147877691534) (lf 8043555114444149587984) (lf 8117540271112959230008) (lf 855780147877691534)) (node (lf 64327135158293) (lf 981886979388637242) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028083) (lf 860290895269298232) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161207443) (lf 1135014318145765392) (lf 882803388063301668) (lf 14161207443)) (node (lf 135801968418983) (lf 6420241642551826022428) (lf 9002983993249698086980) (lf 135801968418983)) (node (lf 1810525) (lf 9298140915524447191126) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 1004418178912763974) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663781805736280084) (lf 1008913530592428078) (lf 6936741474914936373286) (lf 85837127663781805736280084)) (node (lf 138551150198940) (lf 1116992774421282870) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925315) (lf 1004413777510744084) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 1062972122370768988) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3457359) (lf 1062924286098735112) (lf 1335435)) (node (lf 12349415590) (lf 1117010368419266646) (lf 945853783786258482) (lf 12349415590)) (node (lf 61028331806795) (lf 9298140892434703007788) (lf 61028331806795) (lf 61028331806795)) (node (lf 7584210991) (lf 1099000915765919782) (lf 7584210991) (lf 7584210991))) (node (node (lf 11611021451) (lf 3187075) (lf 8117459186528457113620) (lf 11611021451)) (node (lf 1369155862459154448) (lf 8264961079325340647440) (lf 891816087292264508) (lf 1369155862459154448)) (node (lf 65426781003847) (lf 981902372551442496) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880279) (lf 882810542942093372) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237127) (lf 981891931620196380) (lf 1062950674377408548) (lf 1237127)) (node (lf 1531963) (lf 8264979100320919928860) (lf 9003074066341757288518) (lf 1531963)) (node (lf 16980353243) (lf 105012487553032) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345131228) (lf 972888576562495562) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270363) (lf 1080963977066709046) (lf 8707709970787567370278) (lf 270363)) (node (lf 680003) (lf 1080977171541786702) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 105014500835364) (lf 16443613413) (lf 16443613413)) (node (lf 3277077) (lf 666607517010395144) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1613957) (lf 3490135) (lf 7231871355800711905300) (lf 1613957)) (node (lf 129204361715851) (lf 1117024659922944112) (lf 846777890384609336) (lf 129204361715851)) (node (lf 62128917192721) (lf 1080959575597252654) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695761) (lf 105014769811498) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3154255887) (lf 13086752803) (lf 972858890352525332) (lf 3154255887)) (node (lf 3825623077) (lf 7896134284241535614992) (lf 8707809062073997606972) (lf 3825623077)) (node (lf 53332287348821) (lf 1080977167783460942) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775554777) (lf 1062952873400983612) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12416360585) (lf 123158389915744) (lf 990899676335603748) (lf 12416360585)) (node (lf 7010609527555859234970) (lf 8043744272225569259548) (lf 1062970465587003472) (lf 7010609527555859234970)) (node (lf 1827023) (lf 74773166686216) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 122610042732624) (lf 2105583) (lf 2105583))) (node (node (lf 1564827) (lf 1116999922454822970) (lf 6936804527508742930474) (lf 1564827)) (node (lf 12027664488512300269574) (lf 1117024660258488432) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282196226605860044900) (lf 122608834625572) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162407) (lf 6936723444023752441864) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 9002812830075578630164) (lf 13356032135)) (node (lf 7315365933) (lf 837761899331797008) (lf 891813888269008952) (lf 7315365933)) (node (lf 120410953375891) (lf 963870381587300406) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846332147) (lf 105015306485810) (lf 16846332147) (lf 16846332147))) (node (node (lf 44532435656713) (lf 89619861864464) (lf 1062940778772611108) (lf 44532435656713)) (node (lf 7852236837) (lf 9150566924451595370512) (lf 7969903274725300846660) (lf 7852236837)) (node (lf 51133398278219) (lf 9298239990318203011150) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 1004423676336767044) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 1080971124496269356) (lf 134148203872292) (lf 6107144219)) (node (lf 4362575917) (lf 981879288041783340) (lf 1098999263142936668) (lf 4362575917)) (node (lf 876647) (lf 860278798225293332) (lf 876647) (lf 876647)) (node (lf 8658067569) (lf 115455701016658) (lf 8658067569) (lf 8658067569))) (node (node (lf 10805813393) (lf 138549404860480) (lf 972870983906623530) (lf 10805813393)) (node (lf 13289160840) (lf 9150404810258172526636) (lf 13289160840) (lf 13289160840)) (node (lf 16846250187) (lf 14966128676) (lf 16846250187) (lf 16846250187)) (node (lf 3522871) (lf 7969822176946659196936) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 90119) (lf 3211591) (lf 945830694042075144) (lf 90119)) (node (lf 100616656707719) (lf 123156241842260) (lf 9002857882564526833714) (lf 100616656707719)) (node (lf 15906463941) (lf 981879282807242796) (lf 15906463941) (lf 15906463941)) (node (lf 139104396091621) (lf 122606687223846) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5033385995) (lf 3309933) (lf 9002857866071852417044) (lf 5033385995)) (node (lf 8781505959233624260750) (lf 9297933711458680799248) (lf 1062950674377801784) (lf 8781505959233624260750)) (node (lf 64327403610181) (lf 8855419042361449857082) (lf 64327403610181) (lf 64327403610181)) (node (lf 138555110105330) (lf 1004411580903374904) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 7748434236364146507923) (lf 783715955829489692) (lf 990889780730806308) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 7600833263271384809500) (lf 1062957271447568452) (lf 9076653869361651826838)) (node (lf 68725718605909) (lf 8855446081551400173658) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792886373586534460) (lf 108858631249990) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10537361557) (lf 1116999921649516590) (lf 7305712385186817523750) (lf 10537361557)) (node (lf 516155) (lf 1080966176425508922) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 1004418175557320724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 129757338239080) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 801722100888141844) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1008926176385433690) (lf 1062947375842721842) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 9150666019036560490540) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194319) (lf 1004406082405629994) (lf 16175194319) (lf 16175194319))) (node (node (lf 1417355) (lf 3416479) (lf 9002920916466635718676) (lf 1417355)) (node (lf 3959873587) (lf 7896044212248988041232) (lf 8117477222917199183932) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 1008926169741606976) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 909830485197799484) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642899) (lf 1134996726765027356) (lf 909830483788398628) (lf 14429642899)) (node (lf 67623924883483) (lf 1008892084880932892) (lf 9002956974950468698186) (lf 67623924883483)) (node (lf 15101304989) (lf 860280996443275272) (lf 15101304989) (lf 15101304989)) (node (lf 9335178535360133824700) (lf 111063493050442) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 221207) (lf 107214866481210) (lf 882796793409601574) (lf 221207)) (node (lf 1728707) (lf 131952670539860) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 122606955348004) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 8707529810309797806088) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543577607) (lf 3277145) (lf 7231889370199221420052) (lf 1543577607)) (node (lf 8633859947400709554314) (lf 1135043458626453624) (lf 846777891995222072) (lf 8633859947400709554314)) (node (lf 1513271053890756624) (lf 8855364992568851546158) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7584161873) (lf 1099000916034355242) (lf 7584161873) (lf 7584161873))) (node (node (lf 9731956871) (lf 123158389325859) (lf 9003001981259928535060) (lf 9731956871)) (node (lf 4094058517) (lf 9298086833846011674640) (lf 8707836083671761879100) (lf 4094058517)) (node (lf 12691900407449987498068) (lf 8265105228598277226574) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 141303956283577) (lf 891820484734795844) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14564139169) (lf 138549740724348) (lf 108857020432420) (lf 14564139169)) (node (lf 9224227823600260169882) (lf 8855419025868775440412) (lf 1099008059235991632) (lf 9224227823600260169882)) (node (lf 106389051217826615441096736) (lf 1004423672310235144) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2056431) (lf 12818645072) (lf 2056431) (lf 2056431))) (node (node (lf 1826967) (lf 113262784528448) (lf 7305757423382114566186) (lf 1826967)) (node (lf 15503843527) (lf 783720897457799212) (lf 15503843527) (lf 15503843527)) (node (lf 1621361844068098148) (lf 12818448420) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3162411) (lf 6936777487219280986120) (lf 3162411) (lf 3162411)))) (node (node (node (lf 145136138895364) (lf 3514795) (lf 7453313349478921994260) (lf 145136138895364)) (node (lf 15906218155) (lf 963862688898400272) (lf 8707773031077955321912) (lf 15906218155)) (node (lf 1089988771729391762) (lf 1116992771199762486) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880243) (lf 1004418177570586674) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956873) (lf 89619862028304) (lf 846770192460890148) (lf 9731956873)) (node (lf 11363716799950966112276) (lf 9298167898639304491024) (lf 945863679390908484) (lf 11363716799950966112276)) (node (lf 67626072629275) (lf 1008926169741606996) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980598971) (lf 1062957277017636932) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361547) (lf 1135014320024813612) (lf 1062964968028782628) (lf 10537361547)) (node (lf 68723839311917) (lf 1135001675372658732) (lf 68723839311917) (lf 68723839311917)) (node (lf 942187) (lf 860285395295158292) (lf 942187) (lf 942187)) (node (lf 8658034785) (lf 1098993770618060882) (lf 8658034785) (lf 8658034785))) (node (node (lf 15100813457) (lf 113262784577614) (lf 9003001993354556440618) (lf 15100813457)) (node (lf 1663051) (lf 8855274919476792344620) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 134153237332004) (lf 1941613) (lf 1941613)) (node (lf 3506491) (lf 7231970428395444469768) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 1098953083654373384) (lf 1138821)) (node (lf 127005338427527) (lf 136352529055828) (lf 882803390479368242) (lf 127005338427527)) (node (lf 1941707) (lf 1135001672419541036) (lf 1941707) (lf 1941707)) (node (lf 16175177901) (lf 990896932522786854) (lf 16175177901) (lf 16175177901))) (node (node (lf 1400971) (lf 3277173) (lf 7748515297854340235284) (lf 1400971)) (node (lf 4362461201) (lf 7895990169053459496976) (lf 7748515319844572790844) (lf 4362461201)) (node (lf 51132995510293) (lf 1008919572671742016) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 1004418177973239864) (lf 2023543) (lf 2023543))) (node (node (lf 10182981046450943836164) (lf 89620667170844) (lf 846777889042399268) (lf 10182981046450943836164)) (node (lf 8120639543) (lf 8264916049926136627228) (lf 945864778902536262) (lf 8120639543)) (node (lf 53332555767837) (lf 9298240000213807661152) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719085) (lf 1062972120894373958) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10805813397) (lf 100066497396790) (lf 8707691956389057855526) (lf 10805813397)) (node (lf 1564855) (lf 117659019165760) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 1004423673115541524) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 1099008059235991647) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3162451) (lf 909808493555646484) (lf 4630585349)) (node (lf 58827026554891) (lf 1135026963804553306) (lf 990889781536456754) (lf 58827026554891)) (node (lf 1071978770998051014) (lf 8855256906177794457646) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911055) (lf 891817740988891178) (lf 16040911055) (lf 16040911055))) (node (node (lf 1286289) (lf 3359103) (lf 81370840432660) (lf 1286289)) (node (lf 133602945163411) (lf 79170474868752) (lf 972880879511273532) (lf 133602945163411)) (node (lf 135804116164807) (lf 1080987063388209216) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077753) (lf 945860937725395004) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10134659209) (lf 107213927809068) (lf 990895278289027108) (lf 10134659209)) (node (lf 94905178124558541550600218) (lf 8265069172313467502620) (lf 990907372917112912) (lf 94905178124558541550600218)) (node (lf 1826911) (lf 860290892048072712) (lf 1826911) (lf 1826911)) (node (lf 1007735) (lf 1062972121162809418) (lf 1007735) (lf 1007735))) (node (node (lf 86441664369572614215221262) (lf 107214866645050) (lf 91266445082662) (lf 86441664369572614215221262)) (node (lf 1459221259480481796) (lf 1080981569588297814) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7986798663) (lf 122607894986788) (lf 7986798663) (lf 7986798663)) (node (lf 3490079) (lf 828737101985251336) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3490139) (lf 7231925398996240449556) (lf 9597689991)) (node (lf 3020251173) (lf 702640711002193936) (lf 7748515317645549535288) (lf 3020251173)) (node (lf 63228026216531) (lf 8855419035764380090414) (lf 63228026216531) (lf 63228026216531)) (node (lf 140753663541484) (lf 1004406082942500914) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892706443) (lf 774708755769425936) (lf 765703198936973348) (lf 13892706443)) (node (lf 7852154901) (lf 1080943082922999824) (lf 9003002003250161090620) (lf 7852154901)) (node (lf 15101272279) (lf 8265123242996786741326) (lf 15101272279) (lf 15101272279)) (node (lf 1153058410315284664) (lf 107764957970500) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 972878685320429716) (lf 94568939257900) (lf 972888576092618788) (lf 972878685320429716)) (node (lf 35738222026781) (lf 9298167905236374257692) (lf 9003002015344788996178) (lf 35738222026781)) (node (lf 1153045214564942040) (lf 1062954524547579912) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2023647) (lf 129749620613200) (lf 2023647) (lf 2023647))) (node (node (lf 1318945) (lf 119857706909760) (lf 846770195413827626) (lf 1318945)) (node (lf 127008023109831) (lf 8855220876281263800364) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 122609640030244) (lf 7315742763) (lf 7315742763)) (node (lf 3326257) (lf 801715507442368520) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11342520455) (lf 3228003) (lf 8117396136133673811988) (lf 11342520455)) (node (lf 3154468903) (lf 1116985076229275664) (lf 990893079265935416) (lf 3154468903)) (node (lf 48933972369477) (lf 9150593966940080570422) (lf 48933972369477) (lf 48933972369477)) (node (lf 9224480056519836713138) (lf 105015306682418) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422724115) (lf 981874338628845584) (lf 93463857414180) (lf 3422724115)) (node (lf 65424633258023) (lf 783718704608559132) (lf 1098986069003206724) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 1080987063388209236) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 1098986069003329604) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 107214061174830) (lf 1062968266563715108) (lf 14698111123)) (node (lf 8389107741) (lf 1008901985317683246) (lf 8389107741) (lf 8389107741)) (node (lf 1990885) (lf 860290892853379092) (lf 1990885) (lf 1990885)) (node (lf 8657838145) (lf 118754235899992) (lf 8657838145) (lf 8657838145))) (node (node (lf 417827) (lf 981897981551394894) (lf 828760193340211250) (lf 417827)) (node (lf 12175256455500754599946) (lf 94563637657644) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930605) (lf 860285396503117862) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408193) (lf 7748479262460251439112) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3342667) (lf 9002983960264349253640) (lf 1138823)) (node (lf 8486322021408760414342) (lf 1008923975214694486) (lf 8707755013380910923826) (lf 8486322021408760414342)) (node (lf 1941725) (lf 9150548925446248644652) (lf 1941725) (lf 1941725)) (node (lf 16980484269) (lf 122606687420454) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476885643) (lf 3424633) (lf 8707745989688981749780) (lf 11476885643)) (node (lf 7583834157) (lf 9150368766067990708240) (lf 8707746011679214305340) (lf 7583834157)) (node (lf 102762089264516544363790356) (lf 123151745450048) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712130803) (lf 122607895380024) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237015) (lf 107212853379100) (lf 945857082320945188) (lf 1237015)) (node (lf 136901614297257) (lf 783712101364776988) (lf 9002956972751445442630) (lf 136901614297257)) (node (lf 12839366271999406669852) (lf 14966128703) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139104664527069) (lf 111057050402890) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14832345237) (lf 100066497560630) (lf 7748479278952925855782) (lf 14832345237)) (node (lf 1597507) (lf 136350717116480) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 1062930883168428052) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 6567707497755597504520) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122437) (lf 3391829) (lf 990873288056274964) (lf 1122437)) (node (lf 96218878664843) (lf 1117015863829921888) (lf 9003074055346641010738) (lf 96218878664843)) (node (lf 8781650092016033906830) (lf 95663149285422) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 1004418177033715754) (lf 1974385) (lf 1974385))) (node (node (lf 1417349) (lf 3506559) (lf 8117513229723985657876) (lf 1417349)) (node (lf 1089971177395601554) (lf 1080943082922835984) (lf 1098981670956695612) (lf 1089971177395601554)) (node (lf 9076798002144061571222) (lf 1135039055815114816) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950943288) (lf 990896933999181884) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14564139159) (lf 13087604800) (lf 909834881834975268) (lf 14564139159)) (node (lf 138001394393259) (lf 1008892084881096732) (lf 118754235842640) (lf 138001394393259)) (node (lf 778319) (lf 1004411577682149384) (lf 778319) (lf 778319)) (node (lf 974943) (lf 115455096930384) (lf 974943) (lf 974943))) (node (node (lf 1564833) (lf 981891933633462330) (lf 8707836071577133973542) (lf 1564833)) (node (lf 1613957) (lf 1117012565630582874) (lf 1613957) (lf 1613957)) (node (lf 16577781959) (lf 107764957872164) (lf 16577781959) (lf 16577781959)) (node (lf 3227941) (lf 990866690986508296) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3244381) (lf 7969795161945964691476) (lf 11208351879)) (node (lf 59926403964965) (lf 8855139796094808195088) (lf 8707746009480191049784) (lf 59926403964965)) (node (lf 102158438002440724053245970) (lf 9150666020136072118318) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 891817741525762098) (lf 7852679251) (lf 7852679251))) (node (node (lf 7600842263877932630150) (lf 819744752043212816) (lf 91264834125860) (lf 7600842263877932630150)) (node (lf 3825508373) (lf 8265105194513416765456) (lf 891820483728162884) (lf 3825508373)) (node (lf 16711950553) (lf 8855446074954330406990) (lf 16711950553) (lf 16711950553)) (node (lf 2056315) (lf 1004418178778546244) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 981891932693938220) (lf 118753162035236) (lf 1269787)) (node (lf 8389107771) (lf 94569274802220) (lf 1062968266563846232) (lf 8389107771)) (node (lf 1153045214564909216) (lf 1099000913752653832) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1827007) (lf 134155384815696) (lf 1827007) (lf 1827007))) (node (node (lf 4362346513) (lf 131952334995520) (lf 882798990822244394) (lf 4362346513)) (node (lf 14564253833) (lf 819749695819005996) (lf 14564253833) (lf 14564253833)) (node (lf 15906726091) (lf 120952655151140) (lf 15906726091) (lf 15906726091)) (node (lf 3359031) (lf 7231952413996934955016) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11342520453) (lf 3211625) (lf 7231970434992514236436) (lf 11342520453)) (node (lf 96218744414351) (lf 774698305040252944) (lf 7969939296925250109496) (lf 96218744414351)) (node (lf 64327672045651) (lf 1080966172667019322) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389599349) (lf 1062947375842844722) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403094675) (lf 1080953530431176720) (lf 1062942977795899428) (lf 10403094675)) (node (lf 101717107957927) (lf 981877088213221404) (lf 8707809066472044118084) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 1135039055815114836) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 1004413780866187334) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286173) (lf 963877534318641198) (lf 1098999263142838308) (lf 1286173)) (node (lf 139100906021021) (lf 100066832941110) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990887) (lf 882786897200971796) (lf 1990887) (lf 1990887)) (node (lf 17249018097) (lf 1099000919121363032) (lf 17249018097) (lf 17249018097))) (node (node (lf 10773348923200854310916) (lf 1080977171206242382) (lf 9002839868166017318962) (lf 10773348923200854310916)) (node (lf 14698537163) (lf 1080958476085624876) (lf 14698537163) (lf 14698537163)) (node (lf 13429788193594314407980) (lf 860290894061338662) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3547567) (lf 8707709954294892953608) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 9002893888271801679880) (lf 90117)) (node (lf 100617059377319) (lf 117660831105108) (lf 8117414167024857743410) (lf 100617059377319)) (node (lf 129207314800843) (lf 8265069181109560524844) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980484331) (lf 1004411579695415334) (lf 16980484331) (lf 16980484331))) (node (node (lf 11342585993) (lf 3178861) (lf 8117414150532183326740) (lf 11342585993)) (node (lf 1071961176664260774) (lf 8264916043329066860560) (lf 972878681561825336) (lf 1071961176664260774)) (node (lf 51133264076869) (lf 1080966172667183162) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104933028069) (lf 1004406083345154104) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013756563) (lf 92369916755996) (lf 97861903990820) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 6715389547731715719196) (lf 990899677141106756) (lf 7010591510958326464662)) (node (lf 53332555817045) (lf 8855446079352376918102) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419772) (lf 1004421477447696454) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10478164998020239958042) (lf 1080959579020197934) (lf 8707628905994274553894) (lf 10478164998020239958042)) (node (lf 1135011022429847708) (lf 102265856196666) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1925283) (lf 81370236452884) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 1099000919389798492) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3490127) (lf 1098953083654569992) (lf 1597579)) (node (lf 11342758024) (lf 1135024764781297750) (lf 972875381953134642) (lf 11342758024)) (node (lf 61028197556295) (lf 8855446056262632734764) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449731119) (lf 860285396771553322) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187979) (lf 3219847) (lf 9002902902068126203924) (lf 1187979)) (node (lf 1369155863667130384) (lf 8855256889685120040976) (lf 8707755018878469062716) (lf 1369155863667130384)) (node (lf 47834326425623) (lf 1008923970718318656) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880247) (lf 1004410481660166204) (lf 16577880247) (lf 16577880247))) (node (node (lf 1499287) (lf 1008913529384468508) (lf 1098979471933243428) (lf 1499287)) (node (lf 33539064487979) (lf 8855274910680699322396) (lf 1098989367538090058) (lf 33539064487979)) (node (lf 14832853149) (lf 122604673597448) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345131196) (lf 1004421477716131914) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 270359) (lf 1135007172595253302) (lf 9002857875967457067046) (lf 270359)) (node (lf 1614019) (lf 117659019165780) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 122606686879780) (lf 15906676933) (lf 15906676933)) (node (lf 3326229) (lf 7748299118475156291592) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221666949) (lf 3178841) (lf 747678907372978196) (lf 13221666949)) (node (lf 129205167022219) (lf 1117024662070427760) (lf 7748479288848530505784) (lf 129205167022219)) (node (lf 1513271053890756686) (lf 1116988373153087534) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7584194665) (lf 122606955855914) (lf 7584194665) (lf 7584194665))) (node (node (lf 5301739535) (lf 13086916643) (lf 8707836061681529323540) (lf 5301739535)) (node (lf 3825623061) (lf 8043708236831480463376) (lf 9002956967253887303740) (lf 3825623061)) (node (lf 66526426882133) (lf 1117005965339295822) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775554745) (lf 1062972120223285308) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14563844233) (lf 131952670957680) (lf 107759119400996) (lf 14563844233)) (node (lf 9224227824150620029098) (lf 8265105201110486532124) (lf 1098999263142838352) (lf 9224227824150620029098)) (node (lf 1843297) (lf 122604673957896) (lf 1843297) (lf 1843297)) (node (lf 2105567) (lf 120959097602128) (lf 2105567) (lf 2105567))) (node (node (lf 1826971) (lf 1135009371618508858) (lf 7453313361573549899818) (lf 1826971)) (node (lf 12027736546106338197510) (lf 1135039058768003184) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621357445551800420) (lf 111063492804644) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3227943) (lf 6789167505832317108232) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3440993) (lf 6936804515414115024916) (lf 1122313)) (node (lf 59927477723173) (lf 92368640933904) (lf 8707755016679445807160) (lf 59927477723173)) (node (lf 133605092909203) (lf 1008906378532094006) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662547) (lf 97862910869554) (lf 16443662547) (lf 16443662547))) (node (node (lf 5435957257) (lf 107212047908880) (lf 1098969576328445988) (lf 5435957257)) (node (lf 7852236821) (lf 9298140877041540218896) (lf 8117477227315245695044) (lf 7852236821)) (node (lf 67626206978123) (lf 981902372551442516) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599027) (lf 107764958167108) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644179) (lf 1116987276527599660) (lf 972892974139195428) (lf 3959644179)) (node (lf 4362575901) (lf 1008900885806055468) (lf 1099008059235991656) (lf 4362575901)) (node (lf 942183) (lf 1004393986301149204) (lf 942183) (lf 942183)) (node (lf 8658067553) (lf 122609640210514) (lf 8658067553) (lf 8658067553))) (node (node (lf 15100813469) (lf 138551552344128) (lf 1062942977796210730) (lf 15100813469)) (node (lf 118760544960648) (lf 837764092986343468) (lf 118760544960648) (lf 118760544960648)) (node (lf 16846250155) (lf 129755190755364) (lf 16846250155) (lf 16846250155)) (node (lf 3359035) (lf 8117396129536604045320) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155655) (lf 3227975) (lf 972852292208951304) (lf 155655)) (node (lf 127005875314855) (lf 123158389325908) (lf 882803388868755506) (lf 127005875314855)) (node (lf 1663173) (lf 1008900880974118956) (lf 1663173) (lf 1663173)) (node (lf 16175177957) (lf 1004418176765280294) (lf 16175177957) (lf 16175177957))) (node (node (lf 5033517067) (lf 3342701) (lf 7305793440084505690132) (lf 5033517067)) (node (lf 4362461229) (lf 6715398548333900709904) (lf 9003074058645175894072) (lf 4362461229)) (node (lf 48933972254741) (lf 113255335444544) (lf 48933972254741) (lf 48933972254741)) (node (lf 136355885498596) (lf 1004413779926663224) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1220629) (lf 819744752848519196) (lf 97863514603556) (lf 1220629)) (node (lf 9076653868811560468630) (lf 774704903452196892) (lf 1098986069003403332) (lf 9076653868811560468630)) (node (lf 51133398294557) (lf 9150593986731289870426) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245805) (lf 122608834904134) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 103914386186389) (lf 1135002774548742190) (lf 801731998506172454) (lf 103914386186389)) (node (lf 516151) (lf 1135009371954053178) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 972882532805312532) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 134153237332072) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3260753) (lf 828743699055018004) (lf 1089541)) (node (lf 32438747504683) (lf 1080983768276009050) (lf 1098976173398556722) (lf 32438747504683)) (node (lf 100949364644899552838074382) (lf 9298239971626505338924) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194287) (lf 882810541734133802) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537279621) (lf 3441021) (lf 945837291111841812) (lf 10537279621)) (node (lf 92487031319406406267060242) (lf 8264979093723850162192) (lf 909830485801779260) (lf 92487031319406406267060242)) (node (lf 103367511432038939215052822) (lf 1080983764853276736) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9150697582724241866934) (lf 1004413780195098684) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159239) (lf 1135014318951071772) (lf 103359462211620) (lf 12282159239)) (node (lf 94902964506261946789871642) (lf 1080949679992602652) (lf 9002983996548232970314) (lf 94902964506261946789871642)) (node (lf 139103322218653) (lf 1004396184519131144) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872510601273245884) (lf 111057654505546) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 221199) (lf 927843788759089210) (lf 8707745999584586399782) (lf 221199)) (node (lf 1613893) (lf 136350717116500) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 105015306240036) (lf 7986815079) (lf 7986815079)) (node (lf 3522845) (lf 9002677715489687502856) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 8707628896098669903892) (lf 2617319431)) (node (lf 8633913990596238000266) (lf 756690508969115664) (lf 8707709980683172020280) (lf 8633913990596238000266)) (node (lf 1728595) (lf 981880382318870574) (lf 1728595) (lf 1728595)) (node (lf 140753663541484) (lf 1004403883919212594) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11745239183) (lf 734172510832263184) (lf 1062930883168501780) (lf 11745239183)) (node (lf 7852236851) (lf 963849490866536464) (lf 9002983988851651575868) (lf 7852236851)) (node (lf 1549291054346977364) (lf 8855401038958056620110) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 136905641107641) (lf 1004411581708681284) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14564139145) (lf 783720904101576748) (lf 990900775847247908) (lf 14564139145)) (node (lf 1548349) (lf 9298140883638609985564) (lf 8117540285406610391122) (lf 1548349)) (node (lf 106390194929471084095537184) (lf 105012488110088) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056415) (lf 6980100176) (lf 2056415) (lf 2056415))) (node (node (lf 1564815) (lf 10939433024) (lf 7453331375972059414570) (lf 1564815)) (node (lf 13893165191) (lf 783720898799976492) (lf 13893165191) (lf 13893165191)) (node (lf 1925227) (lf 6375997476) (lf 1925227) (lf 1925227)) (node (lf 3326251) (lf 7231925392399170682888) (lf 3326251) (lf 3326251)))) (node (node (node (lf 145136608681990) (lf 3539297) (lf 828743700665794580) (lf 145136608681990)) (node (lf 15906349229) (lf 981877087407915024) (lf 9002920936257845018680) (lf 15906349229)) (node (lf 1089990970752647314) (lf 8043744286519220420662) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315731) (lf 1004421476105519154) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805715081) (lf 107212048072720) (lf 882798990016725028) (lf 10805715081)) (node (lf 1499191) (lf 9150666003643397701648) (lf 972885277557784644) (lf 1499191)) (node (lf 104576584825608357357961290) (lf 1080983764853276756) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846315739) (lf 1062957271447494724) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550643867) (lf 819750800632234030) (lf 1098993765584617508) (lf 12550643867)) (node (lf 68723839311901) (lf 819750800967778350) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 1004400583371014164) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034753) (lf 1099000918718709842) (lf 8658034753) (lf 8658034753))) (node (node (lf 303139) (lf 963883580894396494) (lf 1062942977796407338) (lf 303139)) (node (lf 50033081278475) (lf 9150422824656682041388) (lf 50033081278475) (lf 50033081278475)) (node (lf 68726792478765) (lf 134148203995172) (lf 68726792478765) (lf 68726792478765)) (node (lf 3522875) (lf 7305757404690416893960) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 7969939270536971042824) (lf 1204357)) (node (lf 6715398561535624495238) (lf 138549404860500) (lf 8707746006181656166450) (lf 6715398561535624495238)) (node (lf 15906611397) (lf 8043744281021662281772) (lf 15906611397) (lf 15906611397)) (node (lf 16980484325) (lf 1004423674323501094) (lf 16980484325) (lf 16980484325))) (node (node (lf 1663115) (lf 3252619) (lf 7969876226739257507860) (lf 1663115)) (node (lf 7583834159) (lf 8043564121643404345360) (lf 7969876248729490063420) (lf 7583834159)) (node (lf 64327672045589) (lf 1080977167783411776) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147479) (lf 1004423675531460664) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312403) (lf 107212853215260) (lf 891813885987192868) (lf 10537312403)) (node (lf 66524816023607) (lf 8855211860285916020764) (lf 1098987168514834502) (lf 66524816023607)) (node (lf 68725987057693) (lf 105013293342740) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719069) (lf 1098987173548294214) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 103914654638229) (lf 107214598045750) (lf 7231970444888118886438) (lf 103914654638229)) (node (lf 1564847) (lf 119858042454080) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 81370840555540) (lf 7047258149) (lf 7047258149)) (node (lf 3227913) (lf 1099008066416705644) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483200005) (lf 3195219) (lf 81369229459476) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 1135026965952036954) (lf 9003001997752602951730) (lf 90068884478223274941366282)) (node (lf 999912930287337614) (lf 837765193840148526) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911023) (lf 1004411579963850794) (lf 16040911023) (lf 16040911023))) (node (node (lf 1417361) (lf 3383707) (lf 1062930883168305172) (lf 1417361)) (node (lf 133603213598867) (lf 963849490866372624) (lf 990895278289190972) (lf 133603213598867)) (node (lf 118211661586583) (lf 1117015860944044096) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528305946681) (lf 1004418178241675324) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12416376981) (lf 95668787241006) (lf 103361072824356) (lf 12416376981)) (node (lf 103916399648939) (lf 8855364982673246896156) (lf 115455700910160) (lf 103916399648939)) (node (lf 794719) (lf 1004406080123928584) (lf 794719) (lf 794719)) (node (lf 1007727) (lf 1098989367538212938) (lf 1007727) (lf 1007727))) (node (node (lf 1319067) (lf 963872585778118714) (lf 1062940778772955174) (lf 1319067)) (node (lf 11953940565910645915652) (lf 1117010366607327318) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6912794663) (lf 105015977410596) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 846751500763168776) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3539291) (lf 7453286327881157722132) (lf 10134560903)) (node (lf 4094009387) (lf 7600761199080276983824) (lf 7969876246530466807864) (lf 4094009387)) (node (lf 50033618214931) (lf 8855446057362144362542) (lf 50033618214931) (lf 50033618214931)) (node (lf 17181843694) (lf 882810542271004722) (lf 17181843694) (lf 17181843694))) (node (node (lf 11745222791) (lf 878296495001272336) (lf 828753594659684388) (lf 11745222791)) (node (lf 4094107685) (lf 1116971880478834704) (lf 1062952873401057340) (lf 4094107685)) (node (lf 16711885015) (lf 8855419053356566134862) (lf 16711885015) (lf 16711885015)) (node (lf 1121531563521802424) (lf 107758515519556) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 972878684649324680) (lf 107213926957100) (lf 111057654333476) (lf 972878684649324680)) (node (lf 68723839311931) (lf 783720904437121068) (lf 1098993765584797778) (lf 68723839311931)) (node (lf 1013431976714764448) (lf 1062924286098661384) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2023615) (lf 129757338239056) (lf 2023615) (lf 2023615))) (node (node (lf 2214830097) (lf 119859854393408) (lf 8707709972986590625834) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 9150368781461153497132) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255266891) (lf 118760074313764) (lf 8255266891) (lf 8255266891)) (node (lf 3162419) (lf 8707664918298619166728) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1122439) (lf 3309923) (lf 828743702276407316) (lf 1122439)) (node (lf 7449468971) (lf 1134999474738790416) (lf 101162049732664) (lf 7449468971)) (node (lf 64327403610195) (lf 102260219052090) (lf 64327403610195) (lf 64327403610195)) (node (lf 2007157) (lf 97863514972210) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 981891930814890000) (lf 972870983906312228) (lf 5570207763)) (node (lf 93696104730989123407855654) (lf 837761900137103388) (lf 7969939303522319876164) (lf 93696104730989123407855654)) (node (lf 104576584825607806998102042) (lf 1117015860944044116) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846119099) (lf 1099000917779185732) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627467) (lf 927848737299611694) (lf 1098997064119549988) (lf 12550627467)) (node (lf 68723570745373) (lf 1080959579355742254) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876163) (lf 846758100181942292) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 122610042863704) (lf 17249050873) (lf 17249050873))) (node (node (lf 1368227) (lf 1008919577168183374) (lf 7748461271151486107698) (lf 1368227)) (node (lf 12175328513094792527882) (lf 963864884029161516) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314408036) (lf 1004400584578973734) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440961) (lf 7969840191345168711688) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 990866691792273416) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1008923977362178134) (lf 9002902918560800620594) (lf 8486322024707295297670)) (node (lf 129757137682628) (lf 8265123224305089069100) (lf 129757137682628) (lf 129757137682628)) (node (lf 9298240007368016167084) (lf 1062954526560845862) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13624369291) (lf 3449251) (lf 9002893894868871446548) (lf 13624369291)) (node (lf 7583670289) (lf 9297942718657935556624) (lf 9002893916859104002108) (lf 7583670289)) (node (lf 102762974726248130400632852) (lf 131948912214080) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130791) (lf 1062972119954849848) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691175955) (lf 963859940924637212) (lf 972878680487821348) (lf 3691175955)) (node (lf 16711622839) (lf 8855220867485170778140) (lf 9002983994349209714758) (lf 16711622839)) (node (lf 12839492372788973043740) (lf 12818645087) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139104664527037) (lf 122609103142986) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121508719730837) (lf 107214598209590) (lf 7969840207837843128358) (lf 121508719730837)) (node (lf 565315) (lf 138549740404800) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1062972117538930708) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 6789068426640514777096) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 81370840072212) (lf 10000343173)) (node (lf 129204361732267) (lf 1117015865977405536) (lf 7231970454783723536440) (lf 129204361732267)) (node (lf 62128917192783) (lf 963865983540789294) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946281) (lf 1004421475568648234) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1417373) (lf 3539327) (lf 945837292588253204) (lf 1417373)) (node (lf 1089973376418857106) (lf 1116971880478670864) (lf 7969939299124273365052) (lf 1089973376418857106)) (node (lf 9076798002144061472918) (lf 963883575726997582) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950812216) (lf 1004423675799896124) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10805747849) (lf 13087604820) (lf 107757508788260) (lf 10805747849)) (node (lf 102816351084699) (lf 1080949679992766492) (lf 1062968266563715152) (lf 102816351084699)) (node (lf 1843423) (lf 909832137216704520) (lf 1843423) (lf 1843423)) (node (lf 115457138689183988937637950) (lf 122609640030288) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826977) (lf 1008913531397734458) (lf 6936777505910978658346) (lf 1826977)) (node (lf 1630279) (lf 1080987067146436704) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 107758515421220) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 74773770305544) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355835527) (lf 3277149) (lf 8117369114535909539860) (lf 13355835527)) (node (lf 59927477723179) (lf 774711504548495376) (lf 9002893914660080746552) (lf 59927477723179)) (node (lf 102158438020455122562727954) (lf 9298239972726016966702) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679219) (lf 1004411580500721714) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187857) (lf 878301992559493136) (lf 945847186716147748) (lf 1187857)) (node (lf 7852204069) (lf 8855401004873196158992) (lf 7969885260326791331908) (lf 7852204069)) (node (lf 1843417) (lf 9150593980134220103758) (lf 1843417) (lf 1843417)) (node (lf 8389615707) (lf 972885278027612228) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946378259) (lf 1008900885470511148) (lf 120952453726244) (lf 1946378259)) (node (lf 33539064438813) (lf 927836092513239084) (lf 1098997064119681112) (lf 33539064438813)) (node (lf 843877) (lf 105013292859412) (lf 843877) (lf 843877)) (node (lf 9445859000902036996286) (lf 972892974609006674) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6509830161) (lf 131954482479168) (lf 882798992432857130) (lf 6509830161)) (node (lf 14564237449) (lf 8043600165833586163756) (lf 14564237449) (lf 14564237449)) (node (lf 15906726059) (lf 122610311200804) (lf 15906726059) (lf 15906726059)) (node (lf 3408183) (lf 7453313342881852227592) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122437) (lf 3228009) (lf 7305757411287486660628) (lf 1122437)) (node (lf 131403384971431) (lf 7600833256674315042832) (lf 8117513249515194957880) (lf 131403384971431)) (node (lf 51132995624981) (lf 1135009369000771642) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121131093) (lf 1062972119552196658) (lf 8121131093) (lf 8121131093))) (node (node (lf 12013707411) (lf 1080971122617221136) (lf 1098971775351734308) (lf 12013707411)) (node (lf 101717107957911) (lf 1008898685977493532) (lf 9002956971651933814852) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 8265123247394833252438) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366077) (lf 108864469598278) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569877) (lf 981880387217866798) (lf 129749620686884) (lf 51131384569877)) (node (lf 139100905906333) (lf 963870387090407478) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892547) (lf 1004410478975811604) (lf 1892547) (lf 1892547)) (node (lf 17249018081) (lf 120953259155548) (lf 17249018081) (lf 17249018081))) (node (node (lf 1368103) (lf 1117005970372755534) (lf 7231970451485188653106) (lf 1368103)) (node (lf 15772278987) (lf 1116987273641459756) (lf 15772278987) (lf 15772278987)) (node (lf 13429788191944845590572) (lf 1004406082137194534) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3178821) (lf 9002857859474782650376) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 8117459179931387346952) (lf 286725)) (node (lf 96218610196615) (lf 119857706909780) (lf 846774593460338738) (lf 96218610196615)) (node (lf 8634058124478159274122) (lf 8855364991469339918380) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104127639725) (lf 1004413778718703654) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1384585) (lf 3195245) (lf 846758100785922068) (lf 1384585)) (node (lf 1071961176664260750) (lf 8855211853688846254096) (lf 8707836081472738623544) (lf 1071961176664260750)) (node (lf 64327672078421) (lf 8043744288718243676218) (lf 64327672078421) (lf 64327672078421)) (node (lf 1135043461982863588) (lf 882810542673657912) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161240211) (lf 774708756574732316) (lf 945853783786012708) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 6862963500321660567580) (lf 8707854102468317904964) (lf 9076653869361651925158)) (node (lf 68725987057755) (lf 9150593984532266614870) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 1004423676470984774) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10478164998020038606868) (lf 1080971124630487086) (lf 6936777503711955402790) (lf 10478164998020038606868)) (node (lf 138551150084252) (lf 102265856360506) (lf 138551150084252) (lf 138551150084252)) (node (lf 1990851) (lf 122605479264276) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 129755190755432) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3178833) (lf 747678904554389524) (lf 1335443)) (node (lf 101166412513416) (lf 1135024766928781398) (lf 990889780731052082) (lf 101166412513416)) (node (lf 100948774286038799349235726) (lf 9150593961442522431532) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175194347) (lf 860288695306485802) (lf 16175194347) (lf 16175194347))) (node (node (lf 11611119755) (lf 3375485) (lf 7748542319452104507412) (lf 11611119755)) (node (lf 1369155863667114000) (lf 9150404794865009737744) (lf 7748542341442337062972) (lf 1369155863667114000)) (node (lf 65426780905495) (lf 1080981565829988416) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781975) (lf 891817742196850748) (lf 16577781975) (lf 16577781975))) (node (node (lf 1761431) (lf 1116982328255512604) (lf 882808885621522468) (lf 1761431)) (node (lf 32439015923739) (lf 9297996768450533867548) (lf 7969939306820854759498) (lf 32439015923739)) (node (lf 139103053766813) (lf 860278797419986952) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345000124) (lf 990902975072010314) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270351) (lf 1135014320695902262) (lf 882796791798988838) (lf 270351)) (node (lf 1630403) (lf 119858042454100) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 105014769303588) (lf 16443547845) (lf 16443547845)) (node (lf 3375389) (lf 8117233999950018412552) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3211609) (lf 7748380189865518874644) (lf 1105927)) (node (lf 6862972516324592599178) (lf 1135039058432458864) (lf 7969840217733447778360) (lf 6862972516324592599178)) (node (lf 1513262256791076880) (lf 1135002771931004974) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8657969261) (lf 1062954526829281322) (lf 8657969261) (lf 8657969261))) (node (node (lf 5301985295) (lf 117658683621443) (lf 9002983966861419020308) (lf 5301985295)) (node (lf 7852204083) (lf 8855364976076177129488) (lf 8117540273311982485564) (lf 7852204083)) (node (lf 66526963769431) (lf 1135020364117213262) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775325369) (lf 1099000917242314812) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14564139157) (lf 131954482937968) (lf 1062957271447273508) (lf 14564139157)) (node (lf 9224227824150620029082) (lf 9150548916650155622428) (lf 129749620686928) (lf 9224227824150620029082)) (node (lf 53332555800657) (lf 1004418174752014344) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105535) (lf 120952655151184) (lf 2105535) (lf 2105535))) (node (node (lf 1237135) (lf 1135014320964337722) (lf 7969822195638356869162) (lf 1237135)) (node (lf 12027736550504384708614) (lf 1135043456814514296) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621361843598311524) (lf 111057050353700) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3309863) (lf 6936741458422261956616) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188959098322862084) (lf 3473761) (lf 7231952420594004721684) (lf 1188959098322862084)) (node (lf 12684992683) (lf 927833891879370768) (lf 7969903268128231079992) (lf 12684992683)) (node (lf 1089990970954113218) (lf 1080963973643763766) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443662515) (lf 122607492530226) (lf 16443662515) (lf 16443662515))) (node (node (lf 5436088337) (lf 927831143100301328) (lf 801734195516096548) (lf 5436088337)) (node (lf 7852040213) (lf 8855446040869469945872) (lf 909834883848290372) (lf 7852040213)) (node (lf 51133398212635) (lf 1008923970718318676) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599019) (lf 107759119622212) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107389979) (lf 1116999921515298860) (lf 990907372917112868) (lf 6107389979)) (node (lf 8389140541) (lf 1080958479844114476) (lf 8389140541) (lf 8389140541)) (node (lf 843843) (lf 860280997248581652) (lf 843843) (lf 843843)) (node (lf 8658067521) (lf 1062964968028889170) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319057) (lf 113255335444515) (lf 8117513241818613563434) (lf 1319057)) (node (lf 14497136776) (lf 837764094328520748) (lf 14497136776) (lf 14497136776)) (node (lf 15772246187) (lf 129749620613156) (lf 15772246187) (lf 15772246187)) (node (lf 3391803) (lf 828737105206640648) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 74773770665992) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 131952334995540) (lf 7969876243231931924530) (lf 100617059360903)) (node (lf 15906611403) (lf 1080958476085788716) (lf 15906611403) (lf 15906611403)) (node (lf 16980517101) (lf 972882534013272102) (lf 16980517101) (lf 16980517101))) (node (node (lf 1171595) (lf 3285391) (lf 7453367392674450538516) (lf 1171595)) (node (lf 3154485265) (lf 783705504295010320) (lf 7305793462074738245692) (lf 3154485265)) (node (lf 64327403610133) (lf 963883575726948416) (lf 64327403610133) (lf 64327403610133)) (node (lf 138554908754148) (lf 101161445752888) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 46731190509587) (lf 878301993364799516) (lf 1062947375842476068) (lf 46731190509587)) (node (lf 1515577) (lf 7895981168451274506268) (lf 9003074065242245660740) (lf 1515577)) (node (lf 68725718605853) (lf 9298167939321234718810) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245757) (lf 1062958376529264710) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12684861595) (lf 1135014320159031342) (lf 9002812839971183280166) (lf 12684861595)) (node (lf 516143) (lf 113260972589120) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 1004421474092253204) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 134148204068959) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3293521) (lf 846758097832935444) (lf 1409359877)) (node (lf 25841543503883) (lf 1080983770423492698) (lf 972875383026942002) (lf 25841543503883)) (node (lf 113813078204559) (lf 819750793988456494) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943823) (lf 882798991828877354) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187973) (lf 3506557) (lf 972858889278717972) (lf 1187973)) (node (lf 102816619585683) (lf 8855274904083629555728) (lf 8707773033276978577468) (lf 102816619585683)) (node (lf 119311441748167) (lf 1117012562409111616) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 103360469008444) (lf 2039929) (lf 2039929))) (node (node (lf 14429642887) (lf 94569275613228) (lf 945859281344233508) (lf 14429642887)) (node (lf 94905178124558541550665770) (lf 1134992876326354972) (lf 990902975675990090) (lf 94905178124558541550665770)) (node (lf 16980353181) (lf 1004400582565707784) (lf 16980353181) (lf 16980353181)) (node (lf 1056891) (lf 122609103339594) (lf 1056891) (lf 1056891))) (node (node (lf 778267) (lf 927848738104918074) (lf 9002893904764476096550) (lf 778267)) (node (lf 1459221260487139394) (lf 138549740404820) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7047274567) (lf 122607492284452) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 765686706262540296) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 6789203541226405904404) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 6346382602065745772560) (lf 9002857885863061717048) (lf 8633913991695749628042)) (node (lf 50033618231379) (lf 1080959575597416494) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541484) (lf 860290894866645042) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892722831) (lf 878287698908119056) (lf 1098959680724336660) (lf 13892722831)) (node (lf 3422855189) (lf 981863889644453904) (lf 990895279094595644) (lf 3422855189)) (node (lf 1549304248956297300) (lf 9150548944137946316878) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 141303956054201) (lf 909834883244310596) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 828750302433935496) (lf 819749701120606252) (lf 1062958370958917668) (lf 828750302433935496)) (node (lf 4362575931) (lf 8855446047466539712540) (lf 9002984000946279481426) (lf 4362575931)) (node (lf 106390194929471084095471648) (lf 74773770788872) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056383) (lf 14966128720) (lf 2056383) (lf 2056383))) (node (node (lf 1826959) (lf 13086916672) (lf 846770193803214890) (lf 1826959)) (node (lf 15503909063) (lf 8043564137036567134252) (lf 15503909063) (lf 15503909063)) (node (lf 7449976939) (lf 14965932068) (lf 7449976939) (lf 7449976939)) (node (lf 3211569) (lf 801715505831755784) (lf 3211569) (lf 3211569)))) (node (node (node (lf 145136608681988) (lf 3162467) (lf 7748461254658811691028) (lf 145136608681988)) (node (lf 129754989961386) (lf 1008898685172187152) (lf 945857082321141816) (lf 129754989961386)) (node (lf 8929206034056095482002) (lf 8265105215404137693238) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 990896933328093234) (lf 16846315699) (lf 16846315699))) (node (node (lf 87970662170760) (lf 963859940119330832) (lf 891806189405683748) (lf 87970662170760)) (node (lf 31339772796967) (lf 9298239956233342550032) (lf 107759119499332) (lf 31339772796967)) (node (lf 104575551798932480008470554) (lf 1117012562409111636) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846315707) (lf 1062972120760156228) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 878301994572759086) (lf 990910671452045348) (lf 14698127515)) (node (lf 4094009373) (lf 95668786429998) (lf 4094009373) (lf 4094009373)) (node (lf 1892581) (lf 860288693830090772) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 990910671653404760) (lf 8657969249) (lf 8657969249))) (node (node (lf 319523) (lf 963883583041880142) (lf 9003074050948594499626) (lf 319523)) (node (lf 58829979607051) (lf 9297996777246626889772) (lf 58829979607051) (lf 58829979607051)) (node (lf 68727060930661) (lf 134155384815652) (lf 68727060930661) (lf 68727060930661)) (node (lf 3350935) (lf 7453331357280361742344) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 9002956938666584981512) (lf 1335429)) (node (lf 8486322024707362447522) (lf 138551552344148) (lf 9002893911361545863218) (lf 8486322024707362447522)) (node (lf 1810629) (lf 8265105209906579554348) (lf 1810629) (lf 1810629)) (node (lf 139104127590573) (lf 105014501376038) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476787339) (lf 3375481) (lf 8117450179329202356244) (lf 11476787339)) (node (lf 7583686673) (lf 8264925050528321617936) (lf 8117450201319434911804) (lf 7583686673)) (node (lf 64327135043605) (lf 117653516222528) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 105015709335608) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312389) (lf 927848736091652124) (lf 909828284765110308) (lf 10537312389)) (node (lf 8120705081) (lf 9150359765465805717532) (lf 7969939304621831503942) (lf 8120705081)) (node (lf 68725718556701) (lf 122606687084582) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719037) (lf 1099000917913403462) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12684894365) (lf 927841589735833654) (lf 7453331373773036159014) (lf 12684894365)) (node (lf 4362575929) (lf 123156577386560) (lf 4362575929) (lf 4362575929)) (node (lf 7852630117) (lf 122605479460884) (lf 7852630117) (lf 7852630117)) (node (lf 3260681) (lf 666607514057605128) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630683653) (lf 3227987) (lf 945837291111481364) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 1080987066810892384) (lf 1062947375842918450) (lf 90068884532266470469812234)) (node (lf 1071978770998050958) (lf 8855274920576303972398) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040714415) (lf 1004413778987139114) (lf 16040714415) (lf 16040714415))) (node (node (lf 11611119749) (lf 3408255) (lf 1098959680724140052) (lf 11611119749)) (node (lf 837769598262853778) (lf 981863889644290064) (lf 103361072988220) (lf 837769598262853778)) (node (lf 9076798002144061571270) (lf 1135030259721961536) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66527500640313) (lf 972882535489667132) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563860629) (lf 102265857007674) (lf 1062952873400696868) (lf 14563860629)) (node (lf 138001394393267) (lf 963856087936303132) (lf 1062964968028782672) (lf 138001394393267)) (node (lf 778331) (lf 1004410478170505224) (lf 778331) (lf 778331)) (node (lf 1007711) (lf 1099000918181838922) (lf 1007711) (lf 1007711))) (node (node (lf 1319063) (lf 963877535123947578) (lf 1098969576328790054) (lf 1319063)) (node (lf 11953940565910645915652) (lf 1008926174573494362) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911047) (lf 103360468844580) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 882780298319003656) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3178845) (lf 801722102901522452) (lf 11208302727)) (node (lf 7315234859) (lf 702640712344371216) (lf 8117450199120411656248) (lf 7315234859)) (node (lf 102158438020456222141603906) (lf 9150593962542034059310) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17181843692) (lf 882803389875388466) (lf 17181843692) (lf 17181843692))) (node (node (lf 13892706439) (lf 783715955024183312) (lf 846767993437601828) (lf 13892706439)) (node (lf 4094107669) (lf 1134986279256752144) (lf 1098981670956892220) (lf 4094107669)) (node (lf 1777879) (lf 9150566958536455831630) (lf 1777879) (lf 1777879)) (node (lf 1153058410315055288) (lf 122608700489796) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 972878685320429704) (lf 107213927120940) (lf 1062960569982205988) (lf 972878685320429704)) (node (lf 4094124077) (lf 819749701456150572) (lf 9003074072938827055186) (lf 4094124077)) (node (lf 9445746397716005191840) (lf 1062972116733624328) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1958111) (lf 134153237332048) (lf 1958111) (lf 1958111))) (node (node (lf 4362346525) (lf 123156241842240) (lf 9002857878166480322602) (lf 4362346525)) (node (lf 14564253893) (lf 9297942734051098345516) (lf 14564253893) (lf 14564253893)) (node (lf 7181262891) (lf 122610042732580) (lf 7181262891) (lf 7181262891)) (node (lf 3375413) (lf 9002812823478508863496) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11342520455) (lf 3342691) (lf 8707691946493453205524) (lf 11342520455)) (node (lf 3154436111) (lf 6420241635954756255760) (lf 1062950674377605176) (lf 3154436111)) (node (lf 48933972369429) (lf 963872580610555962) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727329415253) (lf 122607492726834) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5570453523) (lf 1008895936393117712) (lf 990885382684229668) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 92369446240284) (lf 8117513256112264724548) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 1135030259721961556) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 909835989198389318) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 107214061338670) (lf 120953259130916) (lf 14698111115)) (node (lf 103916399599773) (lf 1116988376374771758) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876131) (lf 1004406080929234964) (lf 1876131) (lf 1876131)) (node (lf 17249050865) (lf 1062968266563772504) (lf 17249050865) (lf 17249050865))) (node (node (lf 1400995) (lf 1008919579315667022) (lf 828760194950823986) (lf 1400995)) (node (lf 12175328519691862294538) (lf 981879282807078956) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 110016824881924623630630956) (lf 860288695038050342) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3506497) (lf 8117414143935113560072) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3408207) (lf 8707854069482969071624) (lf 1597575)) (node (lf 101716168335497) (lf 1080981569252753494) (lf 909824988243640370) (lf 101716168335497)) (node (lf 1695823) (lf 8855419034664868462636) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 1062972118746890278) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 3506553) (lf 891794095449096212) (lf 13624500363)) (node (lf 7583834129) (lf 819734301314039824) (lf 891816085681651772) (lf 7583834129)) (node (lf 1761367) (lf 136347495596096) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 1098983324787834936) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838921751) (lf 963877533110681628) (lf 990893079265738788) (lf 5838921751)) (node (lf 16711622825) (lf 837755296893321244) (lf 990900776652734534) (lf 16711622825)) (node (lf 15101305051) (lf 860268901815189512) (lf 15101305051) (lf 15101305051)) (node (lf 139104664395965) (lf 945866978798223434) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14832607389) (lf 963877534855512118) (lf 8117414160427787976742) (lf 14832607389)) (node (lf 581699) (lf 963883581229940814) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1098983322371915796) (lf 7852564517) (lf 7852564517)) (node (lf 3490065) (lf 6936642379230459625480) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221568645) (lf 3408215) (lf 1062930883167944724) (lf 13221568645)) (node (lf 129205167038635) (lf 1135030262339436640) (lf 7305757431078695960632) (lf 129205167038635)) (node (lf 53331750412305) (lf 981880382318706734) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211053) (lf 990896932791222314) (lf 7584211053) (lf 7584211053))) (node (node (lf 774704907479498884) (lf 107212852977692) (lf 9002956945263654748180) (lf 774704907479498884)) (node (lf 8929061901273685835922) (lf 1134986279256588304) (lf 8117513251714218213436) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 981897974504915022) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643491687329514818043960) (lf 122608163815484) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12416458901) (lf 119858043052122) (lf 945863679390810148) (lf 12416458901)) (node (lf 138001260109995) (lf 1116978477548601372) (lf 1098997064119550032) (lf 138001260109995)) (node (lf 1827035) (lf 1004413776705437704) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 118753162035263) (lf 2105595) (lf 2105595))) (node (node (lf 1269911) (lf 1080966176089964602) (lf 7231925411090868355114) (lf 1269911)) (node (lf 47834057990151) (lf 1117015864165466208) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 122608700391460) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 1062924286098178056) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 801722104512135188) (lf 11208417415)) (node (lf 4094009381) (lf 783718703803252752) (lf 891813886658396216) (lf 4094009381)) (node (lf 102158438020456222074355730) (lf 8043618185729653817398) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7718199347) (lf 909832140035276850) (lf 7718199347) (lf 7718199347))) (node (node (lf 44531361898505) (lf 837759150552727568) (lf 972868784883023908) (lf 44531361898505)) (node (lf 7852204053) (lf 9150548910053085855760) (lf 8117459212916736180292) (lf 7852204053)) (node (lf 16711950553) (lf 9298167932724164952142) (lf 16711950553) (lf 16711950553)) (node (lf 8389615675) (lf 1004421477313478724) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946378251) (lf 1008913530458210348) (lf 6979977252) (lf 1946378251)) (node (lf 68723570860077) (lf 94569274966060) (lf 9003074076237361938520) (lf 68723570860077)) (node (lf 876645) (lf 81370236092436) (lf 876645) (lf 876645)) (node (lf 2105473) (lf 1004421478253002834) (lf 2105473) (lf 2105473))) (node (node (lf 6510092321) (lf 136350381572160) (lf 8707746001783609655338) (lf 6510092321)) (node (lf 14497136836) (lf 8264961094718503436332) (lf 14497136836) (lf 14497136836)) (node (lf 16040943819) (lf 12818645028) (lf 16040943819) (lf 16040943819)) (node (lf 3424567) (lf 828737103596027912) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11342520453) (lf 3260777) (lf 7453331363877431509012) (lf 11342520453)) (node (lf 131403384971407) (lf 774698306382430224) (lf 8707809059874974351416) (lf 131403384971407)) (node (lf 64327135158341) (lf 8265069188806141919290) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389566549) (lf 1098983324385181746) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161191059) (lf 1116999919636250640) (lf 828760191729549348) (lf 14161191059)) (node (lf 135802102669491) (lf 1080956280015552540) (lf 8117540277710028996676) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 8855419057754612645974) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329235005) (lf 108858027147334) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10478020867438799962132) (lf 981891932828155950) (lf 134148204068900) (lf 10478020867438799962132)) (node (lf 103916332482716) (lf 981884785599922230) (lf 103916332482716) (lf 103916332482716)) (node (lf 1892515) (lf 1004411578487455764) (lf 1892515) (lf 1892515)) (node (lf 17248952545) (lf 122610311299164) (lf 17248952545) (lf 17248952545))) (node (node (lf 10847144912193109418018) (lf 1135020366734786638) (lf 846774591849726002) (lf 10847144912193109418018)) (node (lf 13893197963) (lf 1135001672419377196) (lf 13893197963) (lf 13893197963)) (node (lf 13429788193594314358828) (lf 882810541465698342) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3195205) (lf 882780299124572168) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 8117477194329896861704) (lf 548869)) (node (lf 127005338443943) (lf 119859854393428) (lf 8707709977384637136946) (lf 127005338443943)) (node (lf 14832722117) (lf 963864884029325356) (lf 14832722117) (lf 14832722117)) (node (lf 15906726061) (lf 105014501179430) (lf 15906726061) (lf 15906726061))) (node (node (lf 1138699) (lf 3244397) (lf 8707709960891962720276) (lf 1138699)) (node (lf 1071961176664227982) (lf 9150359758868735950864) (lf 9003002001051137835064) (lf 1071961176664227982)) (node (lf 51133264076821) (lf 8265105217603160948794) (lf 51133264076821) (lf 51133264076821)) (node (lf 1135043461982863588) (lf 1004410481391730744) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161436819) (lf 878296495806578716) (lf 972875381952888868) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 774704902110019612) (lf 9003002007648207601732) (lf 9076653869361651925142)) (node (lf 53332555816989) (lf 9298167937122211463254) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 108864469794886) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10478164998020239958036) (lf 1116988376039227438) (lf 7231925408891845099558) (lf 10478164998020239958036)) (node (lf 532543) (lf 1008908582387449914) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 945860935041040404) (lf 1990819) (lf 1990819)) (node (lf 3252619) (lf 129749620686943) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 3211601) (lf 765693303332306964) (lf 1597587)) (node (lf 12349415560) (lf 1008926174237950042) (lf 97863514849330) (lf 12349415560)) (node (lf 100949364644900102929465358) (lf 9298167914032467279916) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 1004403883382341674) (lf 16175194343) (lf 16175194343))) (node (node (lf 1286283) (lf 3391869) (lf 909808495569223700) (lf 1286283)) (node (lf 1466419) (lf 837748701165731856) (lf 7969903270327254335548) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 1117010363385823296) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781943) (lf 1004411581171810364) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 1116999920441557020) (lf 891816085010481188) (lf 12282159251)) (node (lf 67623924949035) (lf 85767544635420) (lf 8117513259410799607882) (lf 67623924949035)) (node (lf 16980386013) (lf 1004393985495842824) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513899808129212) (lf 1004423676739420234) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 778273) (lf 102265520652346) (lf 7748515307749944885286) (lf 778273)) (node (lf 1663171) (lf 123156577386580) (lf 1663171) (lf 1663171)) (node (lf 134156258156740) (lf 93464864047140) (lf 134156258156740) (lf 134156258156740)) (node (lf 3391773) (lf 666607518621007880) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006706695) (lf 3227993) (lf 9002758786880050085908) (lf 1006706695)) (node (lf 8633913991695816810658) (lf 1135039060579942512) (lf 8117414170323392626744) (lf 8633913991695816810658)) (node (lf 1513271052884099088) (lf 8265069182209072152622) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7584194641) (lf 1098983323848310826) (lf 7584194641) (lf 7584194641))) (node (node (lf 9731956875) (lf 119857706909763) (lf 990873288862040084) (lf 9731956875)) (node (lf 4094058533) (lf 9150512881256066826256) (lf 972880880585080892) (lf 4094058533)) (node (lf 66526963769429) (lf 8043744299713359953998) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956283609) (lf 891820491177246788) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12416458889) (lf 136350717116483) (lf 1098986069003108388) (lf 12416458889)) (node (lf 9224227824150619963546) (lf 8265123215508996046876) (lf 134148204068944) (lf 9224227824150619963546)) (node (lf 106390194929471084095537232) (lf 1004421473286946824) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2056439) (lf 122610311200848) (lf 2056439) (lf 2056439))) (node (node (lf 1564823) (lf 113260637044800) (lf 7231970447087142141994) (lf 1564823)) (node (lf 14430101703) (lf 6715398563727063498796) (lf 14430101703) (lf 14430101703)) (node (lf 1621361844068098150) (lf 122609103093796) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3326247) (lf 8707628889501600137224) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1188959098322862084) (lf 3490145) (lf 7305739396888977145876) (lf 1188959098322862084)) (node (lf 130304812884139) (lf 92368641097744) (lf 909828286778523704) (lf 130304812884139)) (node (lf 981902380672499858) (lf 1080963973643927606) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880275) (lf 945860937054306354) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035389081661512728584) (lf 927848735286345744) (lf 828755793682972708) (lf 10035389081661512728584)) (node (lf 11363716799950966112292) (lf 9150593946049359642640) (lf 9002920942854914785348) (lf 11363716799950966112292)) (node (lf 67626072694859) (lf 1080981565829988436) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599003) (lf 122608700686404) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361555) (lf 1135001675037114412) (lf 115455700910116) (lf 10537361555)) (node (lf 35738221912093) (lf 1116987276863143980) (lf 35738221912093) (lf 35738221912093)) (node (lf 843811) (lf 1004396185324437524) (lf 843811) (lf 843811)) (node (lf 8658034801) (lf 1062972121699680338) (lf 8658034801) (lf 8658034801))) (node (node (lf 1843361) (lf 113260637093966) (lf 8707836073776157229098) (lf 1843361)) (node (lf 14497120392) (lf 8264979109117012951084) (lf 14497120392) (lf 14497120392)) (node (lf 9224444023324234301610) (lf 129757338239012) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440955) (lf 8707691939896383438856) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 1062924286098538504) (lf 1106053)) (node (lf 127005875364007) (lf 131954482479188) (lf 8117450195821876772914) (lf 127005875364007)) (node (lf 1810635) (lf 1116987273641623596) (lf 1810635) (lf 1810635)) (node (lf 139104396091565) (lf 1004421475300212774) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1269899) (lf 3482023) (lf 882786896194338836) (lf 1269899)) (node (lf 7583686701) (lf 783705505637187600) (lf 882808886426894396) (lf 7583686701)) (node (lf 64327672045637) (lf 981897974504865856) (lf 64327672045637) (lf 64327672045637)) (node (lf 138555110105316) (lf 122607895183416) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5704491029) (lf 837759151358033948) (lf 1098976173398310948) (lf 5704491029)) (node (lf 4362543159) (lf 8043555121041219354652) (lf 8117477228414757322822) (lf 4362543159)) (node (lf 68725987057749) (lf 9150666047623862812768) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067180221) (lf 1062958370959122502) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14832345243) (lf 837769597188259894) (lf 828753596270444582) (lf 14832345243)) (node (lf 1564859) (lf 11274977344) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 990896931314827284) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 134155384815720) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3342673) (lf 882786895388770324) (lf 2483101701)) (node (lf 58827026571307) (lf 1117012567442522202) (lf 9002983983354093436978) (lf 58827026571307)) (node (lf 131405532684431) (lf 819750795330633774) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943791) (lf 1004410480452206634) (lf 16040943791) (lf 16040943791))) (node (node (lf 11611119761) (lf 3539325) (lf 990873288056635412) (lf 11611119761)) (node (lf 133603213631667) (lf 927820693310537744) (lf 9002920938456868274236) (lf 133603213631667)) (node (lf 135804250415315) (lf 1135026961187029056) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528306077785) (lf 122608163618876) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429905047) (lf 94569274826796) (lf 972880879511109668) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 8043708243428550230044) (lf 9003002010946742485066) (lf 94905178124558541550665754)) (node (lf 1135030266232520860) (lf 860288693024784392) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056863) (lf 1062960569982378058) (lf 1056863) (lf 1056863))) (node (node (lf 778263) (lf 102265520816186) (lf 972868784883367974) (lf 778263)) (node (lf 1459212463387459588) (lf 1008923975550238806) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7047274535) (lf 105015708942372) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 801715503818375176) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3440987) (lf 6936777493816350752788) (lf 4765048839)) (node (lf 1417261) (lf 6420169578360718196752) (lf 882806687403638840) (lf 1417261)) (node (lf 63227757764691) (lf 8855401021365870575662) (lf 63227757764691) (lf 63227757764691)) (node (lf 16175186156) (lf 846774592856358962) (lf 16175186156) (lf 16175186156))) (node (node (lf 11745222795) (lf 92369916657680) (lf 9003074038853966594068) (lf 11745222795)) (node (lf 7852154917) (lf 1008885487811330064) (lf 8707854098070271393852) (lf 7852154917)) (node (lf 15101272279) (lf 9298122896727891165262) (lf 15101272279) (lf 15101272279)) (node (lf 1153058410315284696) (lf 1004413780731969604) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 972865490509791368) (lf 837764099630121004) (lf 111056043720740) (lf 972865490509791368)) (node (lf 35738222026797) (lf 9150593952646429409308) (lf 990907373722501202) (lf 35738222026797)) (node (lf 106390194929471083827036192) (lf 122604674154504) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2023663) (lf 129755190755408) (lf 2023663) (lf 2023663))) (node (node (lf 8191210140627507527822) (lf 117660831105088) (lf 8117414162626811232298) (lf 8191210140627507527822)) (node (lf 14430036103) (lf 8264925065921484406828) (lf 14430036103) (lf 14430036103)) (node (lf 7315742795) (lf 115461539381284) (lf 7315742795) (lf 7315742795)) (node (lf 3244337) (lf 8117369107938839773192) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9731907719) (lf 3195235) (lf 7969822183543728963604) (lf 9731907719)) (node (lf 1433647) (lf 1080956279210246160) (lf 972878680488017976) (lf 1433647)) (node (lf 51133264076883) (lf 9150548930943806783542) (lf 51133264076883) (lf 51133264076883)) (node (lf 16309182643) (lf 1004423675128807474) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 963877532305375248) (lf 909820588183601188) (lf 1204243)) (node (lf 30239992635415) (lf 774711505353801756) (lf 1062957271447371844) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 1135026961187029076) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 1098986074036666436) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 95668450885678) (lf 118754235842596) (lf 12550627475)) (node (lf 8389107757) (lf 927837192024866862) (lf 8389107757) (lf 8389107757)) (node (lf 1925349) (lf 1004403881905946644) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 1004423677678944344) (lf 8657969217) (lf 8657969217))) (node (node (lf 352291) (lf 981897979403911246) (lf 6936804531906789441586) (lf 352291)) (node (lf 12175328519692063694914) (lf 927836086473326636) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129722662957) (lf 1004396186532397094) (lf 62129722662957) (lf 62129722662957)) (node (lf 3375425) (lf 846751502105542664) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 8117540244724680163336) (lf 1597573)) (node (lf 8486285992611741450374) (lf 981902379597906006) (lf 891810588123512882) (lf 8486285992611741450374)) (node (lf 1941701) (lf 8855401020266358947884) (lf 1941701) (lf 1941701)) (node (lf 15906676909) (lf 91266445205542) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624270987) (lf 3408249) (lf 882786897804951572) (lf 13624270987)) (node (lf 4362444817) (lf 8855220860888101011472) (lf 882808888037507132) (lf 4362444817)) (node (lf 102762974726248130400632900) (lf 119852807913536) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986667575) (lf 101162049855544) (lf 7986667575) (lf 7986667575))) (node (node (lf 85771907383428) (lf 89620667334684) (lf 101160438923300) (lf 85771907383428)) (node (lf 12416639145) (lf 9297933718055750565916) (lf 8117513257211776352326) (lf 12416639145)) (node (lf 12839492374438441861204) (lf 122608834625599) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224653501) (lf 111063492853834) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12684861589) (lf 927848737836482614) (lf 846767994779959334) (lf 12684861589)) (node (lf 96718788228421268288241696) (lf 131952670539840) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693637) (lf 1062954525352886292) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 6272559592575707807752) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3277139) (lf 972858889278357524) (lf 4630814725)) (node (lf 102816082665643) (lf 1080987068958376032) (lf 1098976173398753330) (lf 102816082665643)) (node (lf 1071978770998018190) (lf 927837185984954414) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8855513644349823500462) (lf 93464864358442) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1286277) (lf 3441023) (lf 7969939277134040809492) (lf 1286277)) (node (lf 1089973376620322978) (lf 1008885487811166224) (lf 1062952873400860732) (lf 1089973376620322978)) (node (lf 8191327264458147414166) (lf 1117024657037197376) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445950943320) (lf 1004421476776607804) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12416376969) (lf 11275624512) (lf 1098981670956531748) (lf 12416376969)) (node (lf 103916399583387) (lf 981870486714220572) (lf 1098993765584617552) (lf 103916399583387)) (node (lf 778327) (lf 891817738707189768) (lf 778327) (lf 778327)) (node (lf 1007679) (lf 115461539381328) (lf 1007679) (lf 1007679))) (node (node (lf 1319055) (lf 981886984287633466) (lf 9002956955159259398182) (lf 1319055)) (node (lf 1876165) (lf 1080983768611553370) (lf 1876165) (lf 1876165)) (node (lf 16040911015) (lf 122608163455012) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 74772159692808) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3195229) (lf 7748434233061047418900) (lf 13355786375)) (node (lf 33538124898341) (lf 8264843985735028801552) (lf 882806689014251576) (lf 33538124898341)) (node (lf 102157552558725185994768402) (lf 9298167915131978907694) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1990771) (lf 1004410480989077554) (lf 1990771) (lf 1990771))) (node (node (lf 13892968591) (lf 878297594512916496) (lf 882796790993436708) (lf 13892968591)) (node (lf 7852236857) (lf 8043744265628499492880) (lf 9003074060844199149628) (lf 7852236857)) (node (lf 16711885015) (lf 9298140911126400680014) (lf 16711885015) (lf 16711885015)) (node (lf 1153058410180837560) (lf 945863680263340100) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 972878685320413320) (lf 963877534184423468) (lf 115454224498724) (lf 972878685320413320)) (node (lf 4094124061) (lf 837764099965665324) (lf 9003002018643323879512) (lf 4094124061)) (node (lf 1153045214564941984) (lf 1098983321566609416) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958079) (lf 134148203995216) (lf 1958079) (lf 1958079))) (node (node (lf 6509830173) (lf 123158389325888) (lf 7453367404769078444074) (lf 6509830173)) (node (lf 13356277897) (lf 819749694476828716) (lf 13356277897) (lf 13356277897)) (node (lf 16040960235) (lf 120959097602084) (lf 16040960235) (lf 16040960235)) (node (lf 3424565) (lf 6936804508817045258248) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9731907717) (lf 3178857) (lf 9002839851673342902292) (lf 9731907717)) (node (lf 61026049810471) (lf 6715389541134645952528) (lf 1098979471933440056) (lf 61026049810471)) (node (lf 51132995625029) (lf 1008908577555349562) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867093) (lf 1062954527366152242) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10134659219) (lf 1008913528579162128) (lf 93465468026916) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 92369446404124) (lf 945863680867319876) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 1117024657037197396) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084845) (lf 909835982755938374) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698373275) (lf 963865988708352046) (lf 1062970465587003428) (lf 14698373275)) (node (lf 139100906021037) (lf 1135002774884286510) (lf 139100906021037) (lf 139100906021037)) (node (lf 1925351) (lf 882810540257738772) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 1062972122102333528) (lf 17249050849) (lf 17249050849))) (node (node (lf 1466531) (lf 1080977167783411747) (lf 8707691962986127622194) (lf 1466531)) (node (lf 99740291233317385788735498) (lf 1008900880973955116) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429734148749317144620) (lf 1004403883113906214) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3522881) (lf 846751503716155400) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204363) (lf 3440975) (lf 9003001974662858768392) (lf 1204363)) (node (lf 101166412513416) (lf 1080981571400237142) (lf 9002920932959310135346) (lf 101166412513416)) (node (lf 44535523139655) (lf 9150566939844758159404) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211023) (lf 1098983323579875366) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537279627) (lf 3539321) (lf 7748524305053594992660) (lf 10537279627)) (node (lf 1369155863667130412) (lf 7896026197850478526480) (lf 7969885255928744820796) (lf 1369155863667130412)) (node (lf 48934106587207) (lf 138546787287104) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130743) (lf 1099000916973879352) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237139) (lf 981874339434151964) (lf 101162049536036) (lf 1237139)) (node (lf 136351858475176) (lf 837755298235498524) (lf 9003002008747719229510) (lf 136351858475176)) (node (lf 139103322218715) (lf 1004384089891045384) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104127525053) (lf 1004418179181199434) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8117414157133615939732) (lf 1008913531129298998) (lf 846767996390572070) (lf 8117414157133615939732)) (node (lf 614467) (lf 1008919577503727694) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 1099000914557960212) (lf 6778560549) (lf 6778560549)) (node (lf 3227925) (lf 7231790284410349322248) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1220741) (lf 3424599) (lf 1098959680723779604) (lf 1220741)) (node (lf 102816082649227) (lf 1135030264486920288) (lf 7453331383668640809016) (lf 102816082649227)) (node (lf 62127843434513) (lf 1008901980485582894) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211049) (lf 1004423674591936554) (lf 7584211049) (lf 7584211049))) (node (node (lf 1171471) (lf 107214866432035) (lf 8117540251321749930004) (lf 1171471)) (node (lf 4094107699) (lf 927820693713305616) (lf 945859282820808764) (lf 4094107699)) (node (lf 1777753) (lf 1008919572671791182) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445145505848) (lf 1062954528037240892) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14563942549) (lf 123156577935456) (lf 972885277557686308) (lf 14563942549)) (node (lf 138001260109979) (lf 1134992876326518812) (lf 120953259130960) (lf 138001260109979)) (node (lf 1827031) (lf 105012487913480) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 118753631862864) (lf 2105591) (lf 2105591))) (node (node (lf 1269903) (lf 1080971125435793466) (lf 801734197529428010) (lf 1269903)) (node (lf 12027736550504854511682) (lf 1135030262674980960) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860044900) (lf 108864469516324) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326245) (lf 1098953083654012936) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 8707664924895688933396) (lf 13355901063)) (node (lf 7315234853) (lf 819747500822282256) (lf 7969885253729721565240) (lf 7315234853)) (node (lf 133605361377491) (lf 100061195796534) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 1004413779524010034) (lf 16577896691) (lf 16577896691))) (node (node (lf 5435957263) (lf 878304191582781456) (lf 990883183660941348) (lf 5435957263)) (node (lf 4093943829) (lf 8265123208911926280208) (lf 9002902928456405270596) (lf 4093943829)) (node (lf 2040025) (lf 9150666037728258162766) (lf 2040025) (lf 2040025)) (node (lf 8255332443) (lf 990899676537126980) (lf 8255332443) (lf 8255332443))) (node (node (lf 3959660571) (lf 1080958479508570156) (lf 129749620490276) (lf 3959660571)) (node (lf 68723570860061) (lf 963864889532268588) (lf 1062970465587101788) (lf 68723570860061)) (node (lf 942181) (lf 122605478903828) (lf 942181) (lf 942181)) (node (lf 8658067577) (lf 1004423677276291154) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319069) (lf 136352529055808) (lf 8117477213021594533930) (lf 1319069)) (node (lf 118760544960648) (lf 8855256905078282829868) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040943787) (lf 6980100132) (lf 16040943787) (lf 16040943787)) (node (lf 3506487) (lf 7748461248061741924360) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11342585993) (lf 3309929) (lf 846758099175309332) (lf 11342585993)) (node (lf 131403384938639) (lf 7895981161854204739600) (lf 9002956965054864048184) (lf 131403384938639)) (node (lf 46734814781461) (lf 8855364999165921312826) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187077582389332) (lf 1099000916571226162) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013723795) (lf 1134996725959720976) (lf 846774590507466788) (lf 12013723795)) (node (lf 135802102669479) (lf 1134999475544096796) (lf 972885278631592004) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 9150566962934502342742) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 122608834707526) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10478164982626875818004) (lf 1008901984982138926) (lf 1099008059235991588) (lf 10478164982626875818004)) (node (lf 138551150198956) (lf 1080963977402253366) (lf 138551150198956) (lf 138551150198956)) (node (lf 1990891) (lf 909808494965243924) (lf 1990891) (lf 1990891)) (node (lf 1157563659344281824) (lf 1062970465587028060) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 10847144907794593103878) (lf 1135020368882270286) (lf 7748479285549995622450) (lf 10847144907794593103878)) (node (lf 15772377291) (lf 927836086876094508) (lf 15772377291) (lf 15772377291)) (node (lf 139104396091627) (lf 1004410480183771174) (lf 139104396091627) (lf 139104396091627)) (node (lf 3227973) (lf 7748515291257270468616) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p35773 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21a442047dd91361f72a56c0812957032c823c1e501d941168229046a9531d6c13f81cea94f01842de83d2a94b034c067802887670e6c1d954a38af6007410b54a187221a7c0918306a93f14cc3b8854aa34f469c239848d091242428d3d1a7090211f484951a7a16e12549794469875211a2822d49f208a12548d3549f890211f4820549d8726032c9e1549b824a46daa4cc1d506a2057c0c0549789024bd2a4ac49509024bdaa49c7690a6e5234226884b109a22cc454885f107a50ac0d184a8a9231da426385112906075c43581810f571fe43d5548fa91e296c14c8a6ea91f0a5c14e8b64a91b0594370844d09dd522e37483428a9f14cc2a74baf898e130c5d754898c4e18942c454878722048c181548590c6226644d8898a90714cc0eb85110a9552065c78b91089a2e4aa3fd09b260211d497d547da1924c1c23f935088d319bc23451b78a7e1a941e684baa08f411c8db847f235951ee6cf8f6b08fe3bcaa3cd089258611fc94d547783ce136c0a84469820e11a2a3ac50b0a22342a9fbc77527ee51742c4547382c2113427654718a76136c0f387770aa90d161c78344a8df136c0f385548f971fb43e5546d837607240a6546ba8b251a60ef81bd033d519e07e846aa8cb5174a305463a8c611dc237913ea8c7458c241913ca8c3015410c545f8a7a14fc232545d8b7616dc3ad545b846e0d0aa2cc1df0299515e14a8c42983330642268c1ea57b0ea407e8468a52b4a54248847f25794a56a2b9294a58b1ba41a25295a52a4af41ed84752589515e243847b02f64a441ed92baa7ef1dd49fb5455875211a2a29c5ad009a1714034945190fe1e5e42e8796a89f07940aa52dfa5be4b9c20f92f0868f0e3c1a3544d871e1ba41a3544b8bca027412554498ebe19e4382428787260a1aa23c5910b89511614194438c6618bc2c443af87360eba2acc77d0ab151062c883b2a87f1d1c39e86d4a87b1d84382543b824a12e2a1cc38f0cc219941a45437836606f40a7423583de022c11a43b58b2e0ed2401c85d100550d60d981bd02a950ce0fb812101fe08642bc82b8a863168438d8686a85f1c7434447a38fda1e8a9c6c5bd271950b6087818084231d343a48211051150ae263854aa8531d941cb54278a661db4220854ca84b0e6c2cb83b0a8471f243da54218dca1dcc3ad541f874a150429f83d2a83b07a4a01541b811608ca3e9c8a10fa5055e0ab859d0b324c320abd1450b2a451a0a9c153036a055a236c10708d90bd61c582f4a83300c41d88065282f1e443fe541580620ec2a09c3a500b6035c1e953ff874a15049ff8e08a8230be49c6540f80524e4c1588306a81b00a40b381cea81714cc2a6940982fe501e43087a791521e9aa02c12502a91b9637286e30b11500e06580ec842f07cc10b538d83e64e32a00c16109e14ed62a080d7276910d61d28287086a4ffe03083d2a7fb1fd4433c86910cd4fee01f93b900514fe63708165065d4fde312875aa7eb14f41c786f30eb54fce337810705714fc632f85890d361a2a9f7c5b3009e0f129f6c06727d71edc3c8c8a30f214fa63158650910f03ec36bc03f032e045a369c6d70e7e1b4a3c3c787110e17da9f3c7830ff54f9612881f8a7c7190c2fb53e18c824f7e2e785f6a7bb077c0a853dba7a2065c9dc80e901794f6605e81890322073a9ebc3b10bf64f563ff93d39126221a9e8c19501d602f29e7c6430b854f36354812f060d4f2e09d8131039d4f262cd8035092a0ed29e3c6a9025e12e23d0c88d0f414f163148650a78718ac14353c18dce13ea2fec091017917e629d85588abb17f42ae85f8a77f04f432ac133039d193e32787410ca94ef62e785faa77715842e153b981f203dc0e753b784aa4e929d5c5c50f834eac3e053af8312064405393aea76b18d421a53b3872618d414353b187260a12395d391039d1ca6394873d0e554e1e0fb9386a73f001c001939ea75f073c07b80288f8f150421a478d8f1a1f1a409c7c5101f217440748079142204a3c1c783100d4eb600280010b5e07fa9d5c8a110ed4ea620b915e8f9322843e453a7901220529d2c0050006174411953a3824a073a41bc5d10b9e475a3c4c789106d4e86003800110f316b41e147858f0a21e2404c78510114e7e2e783f2a73b205c4498834a737204c450888285030e4c140539991421f029cbc5af0b894e5607e81168f372194447879a825b04a40968028a72704ac0938028a723048408f8028a71f1b9c0b684faa71b018410c538b8a7a0fe421a468f81f60ae2344c68f0ae21a225c0d38b062a0c3c5c0538b97320c445bc5279a4f211bc2419250a4f3494c23b9278a71319243239288a70f03ec33282b8a707077c0918154a70305ac0b49380a23b4a1c170911c83f307ac0fc537f83e615e4157821aa6fb4dfc9c1937ca6eb4dd49c382bf05a6440a9c3d1fd058244aa9c1d383226e0b04904537fa6fe0b5c15f82d3221d4e163a2873d02d60d129c1c2c505b643fa9bed37f26f94e0607d80290b0a0aea9bfd37f05960b8487e537fa2460b1c8fc537da22247bc167924ca6f7191c32492d2a6f3191c3249234a6ef4924320924aa6eb47c488b82c724814dce3a2874326e3016402e81cea6df0a4c14e8a98a6db1d0c39e817709f54dae01f8116a6d311c424190b8a6cf161c2c2807500fa00a29b2c1dd072d) (ReplayFast.packedGroup 6 0xf1c21b55698076516c0145567878e10c2ab2d4b30a95558e0df80eca9c31b9ca705561879610caaafc12302a155762b7857f0d15556e1e383dcaab321344305557889a13aaaaac7a90fe9554ea8783b2aaa31dd430793e8aa9f08341568028aa57057ca95554d82ce05a4014554b82de073aa95c35f2a552076426881caa9305aca2655478b4a1a2aaa2c73f0e8e1c9aaa1c60d0e4d5506350875a8cd319a43ad553f8b8a54f63c287b6aa771fd4433854eaa73197c345553782be0d440c155358a2654ce3b1854caa6308dc39e8741068e06fca80552f8e920d1aa96c15f2a571b741985529a7e60d12a93c5db048d4e8e29f93a2aa4b1df4a46552391221fc2a90c115022600a2a8fc22b066153ae3bb94eaa9b302fc0d594d8aa3b1b9ca8dc16d29c154663c28884aa2f07ec11155158eee149ca63551385020a1c317824aaa231834327550f8f7e2012a86c1c50299542e9c98308aa131bcc27f55078c22193aa82c123060d540e376816f05660d22a80c237276153fe42587a4a9fb05dc27e54fb8e0e53e63d588aea9ef02fc0e754f5836e07140a754f382460c22a78c081208d53be02a8216a9db187432854b9a9721532a75c1e30a56155aa74c5270aad539e0b684fca9cb187c21344f18db613c2a71c3d901d953861fc84fca9bf0fe49da548d83c65232a6ec3f929b705dc37984fca9b30cc411493b0a9af1e743fa54d581964ec2a69d407030553460b08182a99f032ca6154cda7fa1532a65c15f0305532628094c783d2155aa62c1610db6113427754c38c564ec2a60c635276152fe3c48800a97b1b6c27754bb838a0552a5cc7072967224443054a989b6524e0f385f8a91b14a42ab547f8762200c3d854738f961ecaa32c87110bd516e0288053039d51160d88874a88318a421b5433878e12eaa15c7630a26152aa14c62b0505506e3f1832ea833041c33782baa82b003c00d8116a81f0e4ca5953f783e64fda21ac39308694ebe05b93aea8170e4ca5453d9807e4f62a00c391281d4f5e1cd93d6a7b700fc9ed428583e60a129ffc69329254f961c99444a7a307cca32538183ae502a9b2c39b283122ee8d3947e917314d4a3948b78ed250aa45ac1f7270122ce29a948c915300c4a2048a78726516a451c123286522861c39428876b0e6c1da489b8a7e4ffa449c39b2829223e2ea941a90f314d4a004869873a21e242ec03927a121462c993e4846707bc11943f7873e0fda2a6c5330a990efe1ce83be878b0e741e242f787160bda100c1ed040107f60f681fc83ff07b40ff43f3873e0fca179c38b05e50cb61c4832c855707c415547f9870e4d921cbc387072d0ec61cd83b0875b0e6c1d64459874211621e0c39d07810f0e1ce83c288ab0e8422a445d8742117222bc3a108ad13b629a84ec89e314d427844278a72109a275c53509d51ebe3fc87ae8fef1fe43fb47eb8ff21faa3f0c7f90fc106c643481b08f5321a43d4482390d2208a3f6c86910a11e76434879c801b1fb400647d18fda1f423dfc7ed0f7d1e663f68798905b21744164821911e208241dc89b10751f5e44d87d6907f226c41f48919152229a426c8a9109920e645488388fcb22a43f24871916621c23c5c8b30f15212e459884a903722cc40d47e391661f8a3ecc8b30fb12236446889090b7223442d4849911a212242cc89310b120a64498828902f224c40b47cf91261f3a422c8a31089209e45188268f9b228c3e6486d914221b23c0c8a10f0120c645088308e7722ec39d48b1916a1cea43ac8b90e7521ce45b873a90e322c439d456b90e215aa437c86f0ad521b6436856a8f6721d42b547b190e615aa0d8c7b103611ebe3d981b08f5b1ebc0d8478b8f5a06c2006c78b00191e063c0800c86570e24195432f87120cba198c389066113ce29a84f289df14d427744a78a6e129a254c537095112ae29b84aa884b14e4212442b8a7210aa214c53908510fc61cf83f087eb0e7c1fa43ef873e0fba22dc3a108b5152e299854a8a8f14cc2a345498a6615229b4c48b26d1527e0ee949ea9170e3ca4553c18a7a4f022acc53b0ab151be29d946ea8c307cca30543b8a7e50ea962c38f2589519e1d49466a82316f4a08542783b6509a11ac5d504690846069821088db19bc23653c987364f229fcc38927f14fbe1ce93eea7870e4c9e1538f8a4a4e3a141c39305050a261c982888873150421c424583ea0912124c1f50491091e0fa824689ef14f427b4405874e1012347c1f70d1d10ce2a084328863150421844378a8210da182c39106090c261c8830886170e441854465875211921a4c38f06910d0e1c7834286830e3c1a0421983e6086210ac1f30429086e0f9821a849707d412542b583ee0ad215cc1f70571119e1d48466842707cc10944bd8a7e12f225dc53f097512e629f84b886070e44181430787220c1a15ec1f705790ade0fb82b6857707dc15d424d83ea09321e9c3a507a511ae1d4846a896b14fc25a44b78a7e12da2aac53b0aa913fe29e84fe89f714f427d44f98a7a13e227ec53d09f9154e29d85528aa314ec2a845578a76155aa53c3a5294d528618d94a0a9371354a4d545f8752517aa25c1f528954f1e29f93c6a7e707dc9f953cd87224f32a5bc62b0ca552d60768059042d0a1610982190b6e0a12a59c0fd277250eca0954b1806a0ecaa57c7df1083)) (q (ReplayFast.packedGroup 6 0x593601b96432c3a0b3c72c8e712c9a1ef43db88030f0a0ecc33d9446ac9b07e4428824f1ac2388a703c3911c0d592e12f81f8ac9336e4b23c2cf1ca559160268068ac870e3c1c883932c830adc15a85792c7f006c10d563d871e0e447778b791ca558ee1c783911cb22de47895639822e0dec346563781220932b1ac02f2c670134b174e01871e07e416682c7049e365c7008ebeac630e3c1c985e5013a0932b17c8052c5b1e64034562baaea1712b14d53d0b85589e017802d1ab520363c4880ca7d74fac0fc561d87220e4ca93c5bd00c2086a9f1c5770032086a70fc1970e49386e2d683be9bfb022c2ea83f49bf310540cf4df5871e0e44083866f057917d69e985f49be32aec1468c429b430e3c1c9961c9ac30e3c1c9952696d72dac6d04d258b1a4f8a5bcc665056d2dae5b58b791be20b046fa831d2c4e2de46f882cf1c3e0b1c6fc82c11bea0b346b081411a4a00bc6fe87bd03f21664b128e1aac4f2de46f882c71bf20b346b0838f049e38060cb837c9bfb2de46f882cd1ac20b046fa81411a4a00bc3cb88031c0237f42cf83b09c032de46f882cd1ac20b046fa81411a4a00bc1678e1f028a071c3ab81cb0ea6169434585790cc601a425c8045009a102c70087c707a5589638d8688ac471ef440183b0ac4306649b5561f8e321a22b0ec091048917063db87850f724f4c2c9825f0c8617dc2b085c0ac33021411254478b5a511a70ac4ad257938460428154970b197407a845896f30e3c1c882b72b6219946b082e51c3d2dae5b596191be12dae6d08e15170a0e441c982cd058235846fa81411a4a00bc5bc8b6b1c220a2c0fc4e079c0e0c7a70ace150b263682b0dc71b06fd38463de8797052201b2706c66328cd381e3a287530da22e1e0a286ce970b586cb0c8df1071e0e446d082c1059a0b3c1638df51ac2387c6fc831f0d962e14706838f0e8a06e4b0e871d0aaa38445c385451c0d58761c7874517160e040cd95ef1c22143c5c35619871e0e44b0c561b871e0e441548df12c330adcad886651ac2387c1728da0ac2f0e441c98055042558561b288a0ac270e2436e8870ac230d4c08e869705520c3c17a88a10fb21fbab07c0372a1f0eb4a8781f8ac1b00dc0199048ac1707d40f98282ac13118c25e466d8ef21932334c66d0cd1581e34a82a906220bca383c6dd0e0d581618a867924ed55f601494a52af9580e0e98182ac031df4a6355ffa7620a1c11d82070b1157f6092814e90cb076c06188650a9d0ebe025803100d2505c1d755fb82ee1bcc27d55a98ec656a2063c0c7019200a2afcc1e729d31ddca7455f782be1b7419755f586ee5132af9c6a7061557c63b185050a9957be0f18554a6e71d049b98286abdb1a5c08e82f6aa5b0dcc115952cabd7144c0c155e98a262eb2af3c51329f557962cf83b2abc752cc38454fb86be53ea9fdc09103ea4feaaf0c50d0a1633d2aefc1d702c2141ca69d4d30a95570e0eb95c2abbb1a5417b55d3aba64a243599362aba71abc35a928aab9f1a4cacf889d10ce21042a781a30951571609784bcab3f1a4c35d5581820a04040e74c898dba1b6c644551d8db61424a1e53af871e05ac0e74cdf82d60d1a661c16d18ab0ffc27e4ae78e7a194a569ccc3087a2b4a520ca4115ce110405894eb2a2202ecae7829915752b9e62a8a4129d654440588ac72a3a14b405d95cf19be28ec6858ae70dd20de40b592c50e4e1d046598437078e34142368cf306c211349608641257d2b9ea7580bb01622904573959f29d602c452095c515cd315652094eb2a2202c456380bb2b9e035c62a4a41a9d654440588ac70176573c5758a4101ae5602520d51129d602c45638aeb0176573c5218a410a8214b405380b72b020e4caed83cb00524ebc0b3959b06f2343e0ef819e99bf574ca75951101622b1e5638d0f15d610f466f4ac7958e110421f8cda958f2b9c21d8ac6aba702c4ae955db8c6a035c21b4c55851e3152ae9d511017653acae995cfab9e30a2ae9d5d329d65444aeb95db052e32daaedc4412b8957661eb8222abaf2aec9b78aeaab3b0474ace55d587ae089aae9c4112769574604895cc98ab31542208a98ab9f30942208a86aadf55bc1d855cd8bb60922aa4c3792a915476290951cab9705ac9624aa5861e2a92ae4c6650d15571e0b0850b2859571614a8c54ab87057c37085070662561c0c147df823a1a5c0d887df05e95706069820d050d4db639e936cab7f00e405e55bd84d20d1aaddc04b0401568631a95a0ab730a04adbc1c5061556d636d8706ab67561c0c055ad8a1e56b2432c4271043208443255b181f60ad2ad7c12f097556b6a1e94b3284d56ae09284baab3f1104acf55a98a9652cc38255a78fc21ceaa5cc76329715696a528286ab470ea41d384f8ab43035c143559f887e566c66d559d8d2e0bd2acdd3b528965302accc40102ea13f2ac8c3f92b21565e33e810f2191565608e86972889564e0b881ceab231cf43a0958f89fa56360df87c6ab1719f408790b4ab1353e40c155878f521fa2a7dc15f0dba53ec0c155858b220ec2ac1c03f0bf956061468c58aaff00fc05e557d84724ec2abdc125286555e60b084eeaaef06fc27e55758f0a21baa94c20305060a043a79528aae7080c1439529838a0c229b6c1772a524db2ab8c2372983035ca60556f8b8a55b63c287fcaad7) (q (ReplayFast.packedGroup 6 0x167c2ce963c842b2dac69482151a3a0b946a58f8a9c4b17442fb4dc987664f542fb4d1d871e0e4415b8df51b0e352c6ce847d0afe34746b2803704a2543a6a8c8032791352e1c7839116f134a61c783912b6134761c783932c6d2dae1c783912b6208546fa838f072234746c38b6b08fa2de46ce4b6b806e0e3c1c88393056a0adc00f857f049a2dac6b24d1d842a00dc6fa838f07220e4c17282b5056e007c2bf8665049a391c7b4847f16d7554c4284215854e0e3c1c895b12c7a071e1728d76800f2dac10a824f27c6071c712821504a2001a10ac1c716d634740038d4b0b26372410a802f03f21ed43de87b70f061e5c3c28dbe842b34a40038d4b0b262dac71880331aa2105c10a4d51838e2dac1c883931cee35446cb80551d6a15e410d4e319a963724003859303f21edc3c28d3e9b93071c5b5961d1b9136fe2d6804d0b86019c21f83c29a53071c0038b6b1b7e58c412f8d291c6217447124e319a96071c5b5961d2a323722712d6431c4536fe0e38b6b2c3a36fc6e4d6431cb136fe0e38d4b16d634a46df95190b9e590c72e4dbf84be001a697c04d1b7d34a65b581c71a3b590c73041c7800e352c2c981eb16d658740e3874d03821d4c68e8d291a5e102c20a84fd1c4a0e742d681f90f6a1ee43db93d30f0a37247008f171e86173c9de886d0dea1be432b865d1eaa3cdc2d284650d0a134c25d4dc99a5e001c68e8d4b0b2607e43db87851c4a34a420b8dc89c4b34a420584171a5e34740038d4b0b262dacb0e8f0d1df63bd432085cf1c0f17dca23888a9c0316b46eec6410b8537267a78d3f8b5a34ea697cd2f1a5134de03394510b8534be1d58d2f000d34a668e80071a96164c5b5961d1a5234dc76385ad03f21edc3c28ed11a7719242e14d379a5234740038d4b0b2607e40038d4b0b26588a694c00716d634a470382c11c4934a668e8dc916d6093c9f180071a96164cb0e83b10ff6201c6ee8d371a5209646a884111a7634fc04585d5083e0fca6eec8050f7e2dac12793e31a3a001c6a585932c3a58d4718821504b238026e4cb6b2c9a001a697c25f1c893476003802f006e2dacb0e82c1059e372468e8d2f028a0f926e4cb6b0e8a0e443a9839300aa381c10d8e851d3a15b42bc83db0daa1a2a6dfc41f0785352e5b58d4b1c0e3a5400382c11ce1352e5b5961d1a963e146b0c41707c1352e0038b6b1a96093c12c8ddc9a97352c9d38d611dc6372440287bf1b7e001a6b0cd61274e2dacb0e8f071a96001c01783ab08163d24794841f2cb2390404582592c4e0fcab2ccb6b27c602ccb2c5627800e2064a23c7bf03f14e9e00394470b32105c7c24ddda7c639026e4c007005e0ec26dfc02f03f135862e885cf1c8258c47944c7f883e4e7c9d393a0800f001cb2e85e91ac200045b5961d071e1d5c0e587451bba36fcb288db92c4e102c6d284371b92192c6e193e304ca190420f80bb1b6631fc64983511665001eb2e8d6100062dacb0e83910726015410d8ddd1b7e16a40038db9081637246e185cf083e595c1f9881710f5001e5b5965d1bba190c2c683910726015410d85a90af258746df8d61000e000400280351ab6170c43b887f0f0a1e0c40183c5075a127495e8dcf089e11dc4378dd70b9e103c6e1565d9ac22dacb0e8ddd1b7e378c2d6965f082216446e18dc9083e4e84324878310ee170a6b0cd612cba597e6dc84171bc559763ab87450bd219346b08b6b2c3a072c1c98ddd1b7e36e4321840b086e37246e1841f0b9e3124649828b2a315966771965908163ca2b2dc28d052e3102b2cc75716d658740e583e908721d142f4864d1e0e352c7a48647083e038c56256578b1a4f3ab2ac5ad0b8554662c685ad0c82170ca8c85f6ac4f102c20b8dc91b86378c2e7841f011621a49d383f29ac30eac5b594471bba0ec43fe87851ac139165b5824f27c60944b2684171c89347601996271a39594e37c93d68373071c0dc8154aca300dc0188d20ac9f15fc126564d849e09449f18e2aac93588c0fc4e25849e09449f18e24ac77203c3d8562f806258ba738d6431ce14f8e1c783910726091c9f18244a88f511c2c985911b71511e771859f1bb93c4e5a9829116b13ad61c7839101f60af2758c29d052a30e26b0d61d1b7e16b42e186491b9134c62bf8686842b590c6988db91ca6592416382c11dde3a8474285a10e360852698d6432c3a34c46df8dab1ac236bc7038d21006201347588de905a20b2c6ad8db31d6a1c7c6eb848f1d7358bc1d94eb5871e355a758cd312c8636ac6b08daf071e3ac46ad82c91b663a0638d8e809d631684b0e8dbf1c0e348402680311bba16b40e38753028a12ec6e982150e32375c24183b30ff61e0c1e2849f1b9e3a9633192bc9ac30e3c16282c3057e37a46ad8db30e36355e0cb83809a630e3cb268d61058e0b341608d570b423ae46988e8184d60dfa10ac39107261a343448579063a0852698c0372c3a3a947408d71028a3ad47038d312c6a0ecc238868d0cc63ac275cc0372c3a1c6c38c8ea51d0235c475c81451d6a120c1d996351a62381e10e96169aaf00dcb0e8f131b3a3a74703821d1aae0134b1783b09ccf1c6c3464d61ac86587473e963b1ce2358401b8e6703f135861c7824f1ac2388c12b961b1c99399e2d087bd0f6e200c3c283b3288e1ab434586890cc61c6473384771cd9) (ReplayFast.packedGroup 6 0x3d546f04f698b2e4f5a7aacebd05c23e3a7a7c53d0a8202742f284049e9303ec7a1c66505753cde38e852e9e530b4473a4f17911a19fa786c8990d7d3c1e29f853d1d093b4630c8720959719943464a69893e3c2a2f7ca690eaa1d0c29d853f0a7a2b2c7688f7d1e0e33ec7868e951ec6138423b8f2d1dce102432585ee9e1b07240dd8d9502a251b424883db1dcd3c1e7be853f0a7a15042818511198e2d040588ad7087a3d3277dc4df0d113b463aa87431dea17be7a6853b0a7e150476885ef1992340c60a843f1df52b2e7838f7d0a7e14f4671853b19ca141c59a8f4d01622b2a783c53f0a7633942a08cbb1e0e339c21d8f4c9e0f1d543a18ef58832192a646c60d0c9931d62658c61908a1ff2534cc6114d12b2e29f8541197610f45654c618eaa1d0c3294add8eaa1d0c3264ac1892a11fc7c78aa99d3a3d8a534c53b0a7e3bd45348ed11a0529a668c853f15522b040598a6895830a745c84aa99e0e1db43aa81cd0a7e14c429e8541063a0c5c0598aa9052a0a7461d8c8d1942329c63082872a02187c34a81fb1e1a31d2554c53f15520a4c5594aa98eaa073429f85310a7a15045608ad715222a7c56e861f050e540434a81fb15523c36b0386e12b4d3c1e29d853f19460a7477dc0b315b13bd629d853f1da230546818299194517be7a68ec70a7614fc2a08ed11992340c21f8ad9010202c46a78ce51686142c7be8419082a3e2477383e10bde3bd2768cf4d0a7e15047688f7d083210542078f891dce3cb42cb8f070876110456080811df60f8277ad4a71de93c1e29f8541199610f420f8adb1e16020477dd4a71a9e3bd670c804b26c93b46763853f0a06339c29f8541087632ea763c53b0a7e14f42a08cfb19fa10ec6634eb983ba1dc436d850506ca5854a9187049d6b4fac0364e958a7e14f474a4e9d8cc6517a74ac0fd08cd3a161d4846c9a43170c69080669d031644b0747098ec61c22295c7770a5657ba73ecb3f166f141459b4e778de605dc1a34dc98b9e165c6e44e7183e60882736c5330a1e19dc45b8e61a90a1aea72ec7790da9396618b83089c8f55b42e14e458d6a1712720c2f926fe0ae271ec04f03fd38c63f2832e9c47388c16782d11f29388e7cc82e51f5d37d635784c89bd31b9c27b4dd78b1a3804a9e81f89ba705246e7c139039d370e2d6804d078534be2d68d2e9b570be410c4d9d8b5e56ea6cbc5ad0b89363e17c82b89b171aa4ae24d8787a6015c1f347c38f9e1f0a6bbc4f528cd35c601b95e49adb1dc42a64d698ed631ce1cb8b1f0d7530be1c7961a9113222410a8c2f1ca60b346bb4c2f98e6222410a8c2e9acb1b2ca174c2f9b5630bc6b48491092a39b46b88e7c985f36ac6b282cd185e363c1678d711b3930be2478477090636746c38d8b0cc630bc1608d6c985f167c01b86cb0d1250c437a8d9704b230ba6b2cdb31aca124424a8e3d1ae2391a6d5cdb31b5635946d982cd1c4536ce1328da09b5736ac6d98d6905ca39f26d9cdab059e0b346ce4dab8b3e00dc1c78dab076620143df8daf049e09641bf871b1b2d36ae6d582cd071e3a0473b4d5b81ea356a6d7c59f006e07e26d5c2591b4b167cb074d71871e067438e83809ab7197422d4c73911208546398e4d059a35c26a8c7191a9716843464c73911208546394d31842a0b1c7294d21852a07fa640c59f006e0ec2639c2c705be35a2619c5d10bf52dae3658688963f1fdc44f4889842a36ac4448b1f16d6356a617c5d127ad2dae1648db2963f08546dc8b6b111236cc6d78dab072205146e98c2f163e0aa41a68c5e963f36e40a28dd3185e36cc1c78393186631cc1b18361163e2f940578291154d30be01f8471090630ba2afc55f0765222610a8dab1b722dac6d78d4b1b9e03d432e8d31071e34846d0837f06fa36940cb819d1ab622246408de2911300d4698874d0e8a17a42cb87210766200c4444d219b562dac6d78d31071e34846ad8d5101760e026a8c0351bd2375c4018dc29a4309ac6f185971a62001c0a08d212ca2012c75c4d4b9a9634c46a888891bd30b446f4488991120e3c6eb8da106fe369437a871b1bc6165c2e882550bf5375e444838f049e09ac1328de31b4a165c2e880bb07021bd42fd4d51806a0e3c40182d11bd2370c1bf826b1aa1370e38d8d51876a378a698cd311b9e0e3c6a88dd7033a0e0438e8de9092a356c07e936a9a6311fc2388d5b028a374a5b5c38f16d634c46e18df51b9e11fc6ab8d5a9beb370c698838f1aa20e040ce8dd69b87370c6d54d319b5634c46e1c2bf1b6534c66d58d311b9e35446eb871d058a37a26a8c4911a97356c625c03f189534c623e84771bd21c746eb4c2f9b9e375c07e8c2e9a5315bc6984c4b832e4e52617c199022d2dae6d58b6b1ab6001c176838f07220e4c15f8db3032e0df41328da504e230ba5b5c2c31b55085610a8b6b1895320620c84111bae370c04585d509c2116c9ce83f4989737d46dc838f07220e4c15a95b1056e007c6ad857f0cca09346f48da51a52312c1c0837f033a09ac6a58dd70df2378a625cde91b9e36e46ad847f0e9a0e3c3ac874507261bd46a5837d033a4e3c6eb87210822370c2708c81189608ac6044d4b849e09ac6f185d11aa222242fd4d299bd2356c1718db29a3b4e640ff4b6b842a2dac2cd8db896d708541c7839116f237a210ac2a7042a)))) (q (q (ReplayFast.packedGroup 6 0x3ec3a581c32b6238a636b83469b2309a40e687550512022413582230f660b847148eb704e21abc5ba47b385c237ea3c6c56b1e0e35ac0448755039a37b46e8858f0cb21e343e587b32ba20a1c5c3c091007e03ec0fb87430ea20be43478585005208145c3831e8f9714fc2a08e988f6710446e38da90baa07bc2c78f071ba219641d080fb0f661f2c36b8da90822371c3a581c31b6e0d1cad882f91b4607bc1298271111d1e362088dc71e0e37441d0874b038609ac13483471b5256c40f785d505d60be46d185af04e21ecc3c681fc9ad715ac044874b03863a546b58dd10822105c20c8dc71b7a376c2c88477075a1fec41885fb1b5a3d246c88e6729c609acade54e38e96070cae883470e36065c1c2545f81220922733d38705f21d546cdc1cd050d36462b593870cca3d240fb803f0eaa1d2c0e481c30ea236c41848d911b6e0d1c2ed826901220924aa79573072a24e26c8c5a11ccd361e74a81451d220b041698e69110e3aca6b5c4170ad635ac29f854107ba0f9ca538d871b22366c0a08d669b3715dc2d087550e861c6c13594e29b2307243a8938702820c226b5c41709be35aa6b3cd6705820b4c7284d6b8ad616840e4853f0ea21504ae48689028a0c1c38d814307c2529c1128b811acf3a0c1638e4a9a7732f42878cd68ad702246ad8d5f0b2615ac6cd84171af600dc1d887fd0f0a36143d8c5931a7515ae0448d5f0b265794a2f8d9f0ad636047a7840b1ace103c6bd82591b2200dcb29456b9abe07aca2f80890b263614af28d5b1b3e35ac1cf856b27a621bc3c286410b7e17cc3d886f91af610546c8561b8a7a15040498404abcb173c2e88d811e9e359aa2fd5e528bd57be2a28448abcb17a46af80890eaa1d0c29d853d0a8257146bd84151b22102c6c084e10c9636143208cd31a12107c2a28d7d07aa3632ae2c5932b4f00dc1d888050f7e592a3d8c56b0f624f4c40185f30cee0eb26b5c53f0a7a196432d8d891d0a35aaab6c8932ada3772aa9cf931f061bfc762553f85720d22a87cf3109c23d9aa71c6530c35517e74e8d88a88f14349ebc51319d14ef63d5873a8cff1be433f53a78a7e15042d785ad1e153e3e2268cbe9f1718341c24f85ac5207e27bed53f03f13dce20f84529ec7104c6de4f558cfe17c42e44f4d87ae370279bc5af009607fa796c6b5158d3ca62c981f89e173c44a538e1c9e07066c29d853d1e6d3b9e2ed824a9d7b17544364e998b5e16b473acda3294e37026f0c6af2c55365638e868c9ac7012c0344d4f9a9e35aa6adc53f0a8216bc2d68d63294e35f26a7c2cf1abd33b66768cf30a0e2cf268cc41f19792b060a28db0955314fc2a085af0b5a37fca538eca94d313942719444903314fc2a08e0f294e3c0a3d6c53f0a823884a538f148d7b14fc2a085af0b5a384ca538f048bf713846ad45efa70e39ea251c2f9270d1286228886c88a7013c2d983c287eb14fc29e846728be006c2bc941e81c320fc3d640dd80ae507a044cf290bd21d543a1853f0a7a3d3432580e101ba0fd47c28f2901123b9c2cb85ef08a611442508d4f0946159e3fd83ac89473ca40448ee70b2e17ec79685cf073e14fc2a0880707e6107c78594a700ae3864a0f81ed0b5221b2250cf2901123b9c2cb85fb1e5a173c1cf853f0a8200c444987fb100e0fcc20f8f0b294e38640f6804b0f010fd60708f290bf63cb42a083eb0c8e3302070cf2901123b9c2cb85fb1e5a173c2f78ac11b2a3a547b1844d08e23dcc0a18d4f0062224c3fd8805100e1e641fa800900d1022620a808881bb150429e8cbd0a7633a43aa87431e9a192c7aa408981ba3d8c0448f8f1e5217a42fd8f2d0e961d0c29e8f7d0e4211e427086f919dd037629e853f01123e3c74a8d95074629a2044caa90ce63ca42f485fb1e5a0e7c2f78d190eaa1d0c29d85310a823af47b983db1a9e37846ca946d01e600b418686cb07aa3d343258f0b0946128420f804d1cea206440a8799101201941e180db01c203742b38ac7001a1af404488990f5939d675e8f731e9a17ec79683d51e16107c79485cf07de138420a8f7c9bc316940a28e9909be572473a82c11bc13af62d285ef039214fc0dd8541097e127c78594a71c320f5c6a7814f02aa012c0218f8b283e006c08b8ebd005e378275ecf2900d21e443db8de10b3207e413181971d793e2e02581ed0bf63cb479485cf073e15e42d4868b06364e1c6f08e750b3200bc32e8f89ac5a1eca794c53f0a7a3ca47c2cf63075211b474a8e9d1cea36541688f8e9eab10ec6754f299f1217ec796853b0a7a10647be84e11e523dcc2378ce90a8a3d32794cf890bf63cb42708f2908ee105c7734f298bf63cb40e6853b037614f42a08ce9197a3d3420f843d1e16538c5664e43828a05041f34a6988da3ca22fdc53f0a7a17ec7b1854114d2101400f846694d317ec7b1857f28bd17ee7a78e430bde14f42a0841101263e24207840b080a17447be8ee70aee15bc2bf859708ee29a47aa8d95006a0ecc3ff93d31bc20b6412c82e51d3217ec7c786cb0dea1a1a7aac5ef0a8214f42058093080a15dc534840f1efa3b9c23b84111f12165c2bf856f1e9e390c2e881431a9e00c4a1287ff27a63d5437a85fb04b23782534c53f0a823dcc6c38a689eab3e247aa8b3f0df21a347c74b3f8a7614f459f8cef0a0e33d27aac1970d1a) (ReplayFast.packedGroup 6 0x128c74e87ad1f0612347b747ad8926121c7bc44a389461e36243847b1eb9128e7af84751edd113e6a4802d2c8908d620b8f808417082c117c53f0a8239d2105c20b0f66011c3a18751046a1eb435e84a305ca113c117878d0da2089c3588baa8d7b00bc2c993cf04be16ae44087bf1e51128e29f85411e1508d611a820b0ad6113c2518d6b0a7e15042d587550e8619341118e1d0c862ea2251c14510321e3211ac235059a012211ac2d90f1a199456986cb0a7e150416f84a30d7a529c11a46bd8cca50c42c980471c3a4f3ca9e86bc95a7082c0858459839206ec0a742358946082c3d9802f1c06116417c8577056e586c19083331df238cc4288251284608d2554c3790e49206601f82d30582128c02487cb832e1e4607d8116889f15ac2c9820b0f66011c29f85411d2a2e1c3c894a71032113c7658d6b1e2255b477f444f8ad63a545c385410a7e164c3c894a7074207ac02383ab082e102c3e58f111df22b742708eff0b9e3b1c6ee844f2ae920663d6847908fa1f2a3c8c56b1d2a2e1c7018aa90f5a11cc23e879110312aa62b58e95170e082c3d98047155237fc6b58e1d2ada3822554ce03082a384c1ea846f10311f2e76584151e091e461ea8dfe8d7b380c10587b3005e3ca412782591bde0244199824b057615dc00d941e894714fc2a08d3884171f2c77f87cb04163a9c70187911b82128c16f856a89470b1c169804909461e32105c7cb0c921d0c3aa86531c061e4435e85770a7a3704554856b1d2a3c0cb0d8b871e0a3be42708bb7041608749c3878d05820122554c7cb1c06370402a86bd0af21d640e682cd05b201243c682f9043a251e15b833305091f2e2a0853f294e368c2a0853f294e0f5c6ff83d910321f2c2b5848b0b2200d41d987fd0f0a382402387b08f97150429f94a71c120f5c6ff83d910321e4435e857702163a546b58b871b463874238961b006e1904702825f1b911eee0cb957e8f231d0c29f87510a821eb43c894a707b20f5c40c86cf1bfe1abc2448e090a761504679808115a51e466e087ad05ca380c35e85790ad60b3c16d80490f1a0be434746bd81ba37043c880490f761e3406e8e030d7a0b4c733856a8f2303743c8878d058237023c8c0dd1b820b3422dc1410ad5011e2d485af0b5a011c3d980dd0f2215ac3e5804908b605043c647cb8b5216bc2d680470f6603743c887bb1d321e323ddc0dd1b211e462d785ad008e1ecc2d48e030f961af616682d90092351c3c6439f86920dfa023c5ad0b5e0e7c0248dfb0b5216bc2d680471c06507c00d839f009215ac3e582c70f21011e02384bf00c614fc2a085aba94e0f922b2c25f2c1d116e16087ca873f011c25f8063039206ec0aa8047097e018c0e481bb073e042c0a744598eaa07347018ea705f20ae415b801b06664ec410d439f8b5a16bc2ad856b073e1f2c07d93a7005e11643d6938705f2380c22d87bd03f2098c3c8445b8b521e5c4a344598f9600bc9d380471a56156c2b185650d5e11644548aa904be07e43dd888d0cfe1af222cc55b0ac6201440087fd0f7e22343c28f5503f1011e2d685af103238ec68b85ad0b5e011c6f087ac809314fc2a08bb8808f16b42d788191c7605146ad8e29155200c468a85ab0ab6158c2988e9d170e11fc07983b30ff6201441887a30f32116422d811102c201b403481d30092011c07084aa9c7716b42d781c90a7e1d442a0878d1c761eb475e856b0f960b0474c94a706123e269c38df29d7b018c085946c9c5316b42d783d51c521e3474c82d90f953a662d6856b0f960b041698e5b1ccf221c7534e3b85b61f2a714cd1707aa16b42d78de10f5a1b2c2d2868b0cca396c6fdc2cd0f95378617287ca9a2f05142b54d158a7e150468b94a71a2936467018d47843a01546d54d399d4e529c6fd4d2b8b5a16bc69587ad1d3a34e45c38471155134ae2d685af08e612346958b869a7316b42d78e9d170e11bc35ec4150d7934ae74a856a9773396ca538df2970f14fc2a08e0b294e3c024a3d41f008a01a23d9c53f0a8234e4a538d268f2314fc2a094a70dae37ea3c6c53f0a823a24a538df6845f07f46b587ad045e1e343d6422f8a7e1504a53822f1b811e363c68da2873f07f46b580890b5e16b43e587ad073e1e361678df2873f02242d6853f0a82529c117c2cf1cb507f604481fd0b5e35ac2d687ad0f1a15ac07d822f0dae1d2c0e183472b620be43d9422f811216bc2d687ad0bb608bc134809104960ccc3d941fd81121e342b58d6b03fa0e7c71084111e6a3c1c7b583a10b2607ac0a08d59005e012c034878f0f224e643db81ff1b3a07e413782eb049e1a3cae886571d7a39221cfc4111e6a3c1c7b583a10112164c0f581fb05f208bc3d6868f1c9215e432b85d5094221b46ac878f005e59120fecd6b073e07f2250c21d28c10e7e2b582f92b6203ec3a581c31c5215ac117c269170e57420fec78d0ad635ac3a18751028a05043678d9103fa176cae8809104de092c19987b3045e00bc025806903fe4e643c7422f85c234ca0fec411028a02242c981eb1e0e07f47058e051bde383c1d086590baa37820fec41102820514044859303d63c1c0fe86af1c763c8c7ae8d47073e175432c802f00963e220fec1411e0e022429f853d0b8a21dc9cc8e6705d60c5c6ce81fd16ce2ecc5dc89471a56351411784a09ccf)) (q (ReplayFast.packedGroup 6 0x142ca6248b98a1622e245bc533116d04ae0958dfa9df300bc7944e5982463962776c6a12c113b561af95f69987148c6614ecf83ae54d2765c52129c13b1e291951a91530e6c454488f83de223a3fcc7710ff13af613495d09d4f0334a204e198a7a4e3a006c00d1c313a6674c8ea713860d444944ea786a60dac4874e99934e27841af89109d27097412891cc9cfb076445094d701cd24b649b828b125939d60fb81f506fe39be1c2816b069139b62c888929ccf166c1d94e498b0e16140968029079e12ea71dd3b9022d0ff61fe80d1086538ce35495ae9c5f131c7364e298d2a0bd2710c375046e39da70ec091011a4ec2709c54d104210a2707c7730da9382e20b864e9c1305b427d4e0583c6154a701c6eb02da117c29184fa8bbb17742024dff80b6073a6fdc209061137de6fb9059058e40da6fbc2df0592441a6f9c5af03fd37be6f782cd05ca48aa6f7d0b5059e41526f0cde1246e0b9482e4de1859e0b348664dc3823a1a5c18782a9095252bcace4d918a0e152a5dcc4c5177120d642c88349b0f14cc29b8d049ab70aa41744d558ca6088c313821a8c5b18b42c44d478a3a0fe4ac88557036606dc27e87490f8d350e061843f0c3e10a269ec091049534e63a087490e4134d63b986ce9a5714f4ac94d2782c2345268cc4c1116655642a44d1783ae060268ac1d70305334e0ea953699970a6414e8a8297731da4acf4ba39e6a3d3c724486f85ca0b446d6417b90de3a74105841502f6102c3aa87430a7e150420b864b17463d1c7af8f271f02190420f849f19952e8e3aa87430c9614ec2a08ba32a1e2ee478f8d151e752ee629f849f08de138467386411e352e8e5d187550e86192c29d853d1ece3cec32085451a112e8e29f853d093e11bc671417b90de10542058e9d02f6082c29e85411e463dbc7ae84e1082e2b747bb8f410c82107c6694ad3893e2e12443c19701220994abf486f84160eec0bd83dc902339ac1668dd4889f2e8c2628ba687db226435d417b82f6113c1f68eed1ad6113c0bd83ed1dda16846de82df1d461c6c16c82cd1d0e395c36586bd8cca1a1a1f6c17b089e3b540bd844f1b7a082c35e856b028a3a1c1f68c7f1d9e3d3cb0d8e2f0b960964a8c43ed9bae096413182c11c5e3a8c1f68e568d7b05ec2278dbd041600cc12f8dd6889f082c3aa87430a761504437804d1022113c01688870bd2163432586bd1c02190443f8cc119e21e5c21e80668d7b011c35e488790223a744438dcd1ea60b6474786cb05be58947574887889e082c29e8541082a102c20b8f811e62543c68c4811841621bc0268e9d0a7614f42a08d6b15ba221c6f38f53005e10542058f811e62543c20f8dc319a2334c40884410f32019a443c86f008e221c35ec6bd1b99279626f868a910f16341058e0110ee1e0c6e1841f008e102c35e8dc690df0f6c74e820b0a7a15046a28417082a102c56e8d551a9234f46a18641083e138466945659cfa2ce228dc2d51b6d0fb61998f4882f705ec1f680350b22113c1d987fd0f0a3a740238dd10f623cea1f6c56b1d2a361c6e8417b87da05ec2b58d6b028a379c74d82c105a639ec4438ec282f70fb401a820b0b22113c1d987fd0f0a200442d800d008e17142e186ad0c72146c20885a10aca11b433286870dea1c640bd82d905be58cc7418ad31a65146e10580470b2200d422783b30ffa1e142e286ad001a379c16c82cd2c663a6c73d8ad31aa905ee6e38ddb02f6138428d45658b4250c438d826b0afe186a1f6c56507d91f2e3b495de8acb05142b580350b22113c1d987fd0f0a164402393ce82f7376c0bd8db688db11b46d682df1ca111b616682c91b6d11466608cf1087a2b421f6c20b07da164422883ad0ffa1e147008dcc88a316442b243ed889e11dc2b5803f07da114474982c105a639bc3e58eba88a300fc78181990f22359a1f6c03f1b62376c78181991b6e045c15f80fb1b5900365dc8e0f001a15ac6d183ed1c420b6c0a28df687db07243a881451bee0c241608f88801b2ee4707820b089e00346ff85911a2e0ecc40287991b460b646fb814b2c8a349a006c46d1c1634ac2278bb91c1e082c29e854107b6349c704802d0816381420f800d197a16342708e1d0826384a006c04d073a011c29f853d0a82107c4f28cbb197a370c2288811101200341f6886e88db14fc29e846c9a5714fc29e80f301e2382c7428df29a2f00dc6d1446d875211b474e8df305a238825dccbb904160eec25f83dc97732ee420a8e1297732ee4702820b0a76150420b8e1d15ba382468ac5450c82107c66c4bb984160eec25f840b07b92b4e10e82f9063d251e02a821d05f236ac2bc8946894708dcafa444f8416113c2518ad31d3a0b7c16c8d151db23a1c5dc847502963b7268ace9d0916124423f8f5d1ebe3acc6b28e9097733a7401985931db234d4751847b28a63b84356942e95a7128c2278ad305ca3bca569c4a3089e042c29f853d092a51ec1d4846d15a5128e22784a31b7a12546f644a38946206674e8dd08947113c23f8dbc889f113c1ed84150945113e10584151032113c23d8dd11a8a3cec2c9802f009a01a43c787990f0622046e18e01083e3d9c2048f1e889f376c7a38593089e1e644408e01046920661d1853f0a7a11b474e881909262e1e6f68ad3859a39fa40ccddb1f061ece1678e6e8947) (q (ReplayFast.packedGroup 6 0x2c457794c50a263b3cb57885f10c200cc40d87a703f2349c9b987b516c206ac0ac815b02ba384c213878107d201141de84ff16be11840519662830b06140d08186ad7b00cc0fc53bd8a664ef49b956bb88761534b5cc51116b95346a63851d0a0253445b056b78eae1d549c993af039e544c0b3820d00515ad61668fd0ad67057cb58c10f29215abe2898ecf280e061ab28d6692ca22d92b56c3e107ce1354b55d4a728260a02b54c31115395a9e14c829b15615a9614c829b15755a8e5cb831316fd5a8687e82d120555a7e33d8ab094cb29bc532969d887629b2b2dd65b05320a6c1478a8cad374e2493a864324e55a665c6843b17295a5e6588b2b0f9632aab4ac05d04311f0e6f987c3054559eeb4a914483a359ec04281d0acd359a414d828f14b956bead782990536298a0e8c1d1010259ea0e8c1d12a9e56bab4ac25521d55a36b468299051e2db2b3dd67b2d2715bc2b694ab2d2358a431b568f82ee0d22b46cb9705162dcab45c061042d505ea0b806cacf70744b3d83b707cd5a268b8825521e55a1e81d864320795a168b7864322e15a0e5e0867917855a0633d8ad0ac4b033cb124f378b5e3cdc3e0c7c10b8559fe12a8facacfb388c7df567baa9e56bcb2d863504460edcb3cc3e12cef1354a535675992610f46585673a2be09548785671872e2c7c35f566f898e2b42410c2970c3a208465b8cb12cdb131c64d566b8d2a38ba410c2971962324c65b81db018610f43b484291042153ab18c1bf2c620a02b34ca6f051a2dcab33ccb10516314ab2dd65b15720a2c54b55afab5e29bab32d3470c864d22b30c64325dd581e08781612921373ea298dceab9f4ce4321933aa8a7192432390ca9b9f42cc32190b083a3553c0e88dcf010a2d926e7c22716c907460e880852cc114ae3af86790d750746a29954f17f259842b68223063a30a418b81d117a2086c1488059208e2a120e8c31717be088c0fd8bf9061a1d5c3a4875504fe09ecb0381d103aa07745898c232b9e14ac0c68dceac0f1a545fc876b06960e5c3f987f50fba1ea41799607054e2fa41a4816b02ee2c4c60e95c71819598e0568028acc3553c5b2565fa2c20b148814be1ac5a2f841878bfaacbb0b448815659866634f2b29c2d12219203e34485a68f8b1f1440793eeaca3296c14a8b52ab9f15c4af0554faa9e573c8bd554f8c86553aa9dc1dd2a75593626895aaac9701fc5e4563d97f60a4c5e95635a242190c88f43c58f060f127dac02d1f6958ce44a889f0fb21fdc17b81a3072d58c619b80992a2558b6188831517ad58a60669046ac4f07149c8962581220a02b11cb5905262d4ab0bc6950d75582653e829d17e14ff6a4f93fd0ff154ee3b8953b0ff15146a288066abff1ac49ae55f797f657d614e8a86abc309ec3a487550e821d3c1bf838502d60654af0940aabd71b84a3255e5803e02f2af0d4b106912f265e48295052629e25e4cbc9053a29d2ab7cbfd29c30a745445453a8a65384ab755d184063962a70d13304c2573c5fc94e122653c3634a8f0cab9f191c8ae55bd81c644aaad7c297172d565e21e8c04a90b52142a7557d81960a02ab7d45322f553f61b28b68a8a715bca29956f2afa098412a90e90122092413d822129fa44aaabec64317f255f488894e186ca5384615559386ca30aaabecb65044e08841878bdf00fe080c542957585222f42ab7d4530ade55bc89a912104a60e5487c8091049209ec110954f172d55ce1b78c44aadf514c89a9121072a2fe4aa7c64922bd2fb6aa78365069a2fb2aa7cbe306b22ff2a9bcb0105262c1aa58c0ff0571514e2b8856f0b161d243a094530c9254dcaa794b104c209548748091049209bc31a827b21aa55b489285a5082a102c3919137226244a437c8cf919c212142498479083e44bc816912d1c2a449aa58c3b72a9e1924a5886490ade162c892956f1f66087486a956d04de09c4a2f90e8aadf39b43fe87ff0f0a4f4c6ee85611a49553e324856f0b1644d4aa7825321f20244124826f04f64384ab683b7228955b62d7956caa9f1924a589134aa6f514ca9b94fd04c21924a58d4b129c31d243a087270a5a5382a7ec6490ade162caa7825521d252bc04890d5049216bc13794fd224a55b62e1887710fe4e6440193ad076153f620a840b29f9553e3248b64aa6f192489a8b6528460db457e55359c8e0ec2a8dc6ad0d11543e2d785c2a95f15bc2b694aea9fb1d243a08727226244d4321825521d234f4a118bc315fa1434a7e8bb6a9c72e6c1b98af4a9c32c4c1b18bf8a98b2da4577836b16b1514e895945304c2457aa29d45322be190c89594b198560d945fc4d2180961fec40287fd27321e643c28d20a95f09ec10b8019049151b604c8248a8a71d243a087230e4e1a0c280852d0a4e14848af912b0c8609845898c1d181a30a461181610ed24e060879380a84702c4a00d48f172e298c14d8b58886b504c21a53ff8b2255ba9f0d60b2af94f6ea2195fe8fbf14dc3ef53d1898a573a573c74915cd4f3e0fb954ea74f1614a00538f803e4f6a724c6a11c9134662818d188cff165433f4ddd8b1a3772717c75f1c5d219621e8864a6e7075caf54f898a2a565a7b7c4c527fd3d7eb0b93d09eab12247334d9183ae3642693c5071a4d3c6e2c894b09c0316347004f118b1a4f82785c5072bc13bfe06993729bf7) (ReplayFast.packedGroup 6 0x13a43c5c0cb03ca169e03f80ec89d35bac31786330c6a056c3a795f70b4e234cae88a7709d213145f9829d14fd13a634a843b0eda13a414e81dd062629fcb13886311325b8433986ba89d30e2c21d876d0a661d2430e8a7917e6076c0618865023a589c1f4886310be20fc438878b09520564274844b09fe2fd2ab7d6eb0c5e18cc0ad874f2ade5ba4afb84c72c1155beab796eb02b61d3c319862f2dd35b8cb7b80cb01060794b7456f78b1204941d483a5097955be3b696eb0c5e18cc31a815b0c3a1d3cafb85a711a610ec04284d52ba256aca1d8a772c120eec22f86630d2a5bdc18981dd0c6a169c21d87490e8254ec717834b2ade1c8c392841307cd5bde53c8bf503b6030c2818e1291a7234c14e895112a61622b7ac3a9074a12d2b79c083043d5bc60fb83a90cde1622b77c96312ca16224aec95b12ba1622b76c7410e9e049426b86cf0cc612e2b75c62b295a5002b70c697023a1d243a7883f0fba5b82b74c7570e9e1354a1d93a32bfa118c047803f1c915b9e1719172adcb0b4488356e383ea07ccabe56e18952567422582a70ce15b7e331868a91a7234c46885888ab3079c2ac4bd3950e0a445e95673862e086a5e7cbcf1505478e8f19672adbb5aec1468c3eadb70c7426f86d4adb3021411356d7862e089ab6ac1d714a15b4e29084fcada303241e9541b914a0684a0d56cf8cfa5b36087849a975b19ec33c8bac8ab3136c2ac56cb90c6218444c88910d761cc4a24569189765a4425a56c9812a0922b63d3fd16c55b165b48b7705162e6ab44c4ff037a12f28f1c25f23c5479e8f3968887db1a541f656c38db60584b60c70529f206028f1d1e304a2457a5b8d6c116e15596ab287069aab03b40648d54ad830a2c5ca4b7596ea0a2c5cc51e784a2097c8f356bf86ca4ff2a5ad4ef29693f1e1288fc6ad772adc1458a94ad731494a734bd597aa0a445fe4bcf97ee0a445e756b78c16193a789cf1314b629741458a629e273c4c14b828d16d904be097830a82b7056c327860b02b51c26ab28708abc71da433c95e2ad6b0204b1456ad823a12a2af1c5131d9e0dc4af15699ac4a544a53dc44114f559f61288fa8acbb080c11055c3ab2e2a1253dc43b14f537866f786491bc2570cb4c917c9bdf37bc8b0965d2065061e0c3967cad330b44172910a9fa31f1471e4fbb9f760b3c7e856938ec6143c2a554c98a260dac9fe415ba9925004040815a9793596c5e45691825211aaa64c08502b7056ca6494ab280159e60de830aa997075c1ad94caacc713f427b817128a958ce551829718c953363b894cd0ff158c65518adb0d2a58ccacf4897898e143c35d87091122225ab13c76d0a9d588e3b68546ab87378481d415ba992056c11185a30ada570aaf0c51f09f9570e13d86352d5955d61b1953aa9935324a8ed65b17922a14a68d57517f153262b7856d2d210746a28965482b715d40ad81d101065a4a75ac02f1d69531e08181cea98b0d8c9fe54af97ee0a4c5e7548182ee05bc23553ed805e3be402693ec9fa70edc1f04d1d8b8615842fb4bd1825e0c22410cd1d0f69169e5f7829d14f507460e8808502b50746a408bd12cb6074412f825102b6088c13d8fc7005e09748e991eb040618d42b8858b0e820edc7e985a7100a1ff43cc87852bc2595438e868328de2084036548197a207440ad80852cb6094412f822304f647ac32491e297a3056c0428bd09f5300dcb244bd182b607447d48bf9150a0a445e88635076e52022fac5f50f71520611193a5acf20f9a865c5d10bee4306441888b0f921efc9d281f89fa70edc64091dc9f532f24111827b1fa643047d491e2a183162c3249021005e07e43de880311260edc9844fd38b16191c321900d005e07e43de8803076e224c9764fa98b16403c9a2802f10a21ef440183b711264bba3cdc79b01cd38f62d98e3c9f4f067469c4a7797ae0a7453b4e23a1820b3491647cd8f9a1edc0fc492f83aa0dac45043bdad1a588c5b241e99f520b347e9418fa46a0b34865415ba802063c0ad81d104be09743a083bd172e07a405894c729d22bf4280851d178607545db87650e570584ac495b4877b50040ad81d104ba097c0c78741053207a405894c729d22bd42fc85010a3a2e6c5c987610db60584ada88ad0fda13bc2689480831f0744a00815b2d1a508c1de818f04a2097457e81e51776032c2b987570eaa028c056872b015a028c2b987570e921d543a080ed1ebe01549c98029039e34ac0b78bb72b862e220c7c63504a2097c0c781e5019615cc3ab8755014602b449781fb0e5758c4395492fa3c652bc8d943bdad1a18d4137825104be09748e994af23420ef45dd8afd125e1d243a08727259e144c5e1492f8b16105494c956d25a50ef695b818f85325a620c3ce231f560b347ea415dad6a3e9a0add40103a22d940ad9515280207445b2815b16d202c457794c5070a2d949bd874116b20754a6494c729a21054947851d0f4a1ea45ae8b61109622b4a8e86db02c211f4277415bac4618d45ad8b590ede2d8c0ee815b02ba2bbcb5c96bb10c21e9c5ac836316ba043c0c2415dac46032c2b9856d0eae1d540f0809f01565adc0ae818d06f2073cb4a951282bb588c2b9856d0eae1d243aa87410e4e063c0e796952c4d056eb11863516b62d8c21d8b5903ba1dbc49781eb0ae6162c3a4861d16d2))))) (q (q (q (ReplayFast.packedGroup 6 0x10ec3b4861d05ee1aec33d96a68f1704ac44b80c72cb61d3cae88cb7196258cc55c966d06221a543b486351926396443188990d7619ec64d40c78e8252a40634637a8ba086a063c07f295604ac31b828b053201fc0f288970e9e599c4c18985018e04ac14c828b112e31643c58c30979f14449fe478b8f16131c626478b86260d843fc87f311321a543b886bb0cf6313231bc78b179e01fc61f9629112e30dc5f586370bae04acb7b8897188210ec8f1504b89aa30ea063c31702460c1c0a680fb01da00fc0634bcf80fe58a444b812b051e09bc5f586370bae177c2bf8897196e04ac0ad8c9b0d1619ec5e7825504be43ea5f5c07f0b6e088a44bc559112d2f4e4f189c9139e273448989a90ebe19dc29c86932dd5225ea88862b02562fac82596d9062e0c34315812b112e2f4c9fb4897862e0c34315812b051a0a2cb5d8abd153a0dbc33c86950ed2193c55885e9112d2faeb0487410c56079418b8beaa837097c8e94bd397a60a5c0ee941a97a72a346228c2d17a630e2a0dca9b151659ac54753f7952a0a5cb6e537f8366558a749ce932256094c87851ed837e0d22825d04b15320a5c621504b851a0a2c55d4bcf979e04aa6aac5332bd636422d3c0cd0b4d2fae0418d5497c31b6c286816129f12f761d495fb14652f56813825520792f4e0ed966a979f47b4128917e979300640699512978f32c414b8ae49483095487449458e921d0439184190e49227612f825120950bde44e88670a9e06940d182f692732c7c3fc4931926223e414b89d892630a6414d88e091f724c44ed829711f524c614c829b11c5227e4a28299127113a60fa81f303ee56e2095c12b11a613a2312c41707cd13a649886270c4a04ac274815b1e26227c0f286270c52137c04083e501da5bb4b684931825613a446983bc920f208c3fa48b581f658821f6c1d506c60e5a095cccb09d22f1c1f68c25181e2f4c5b3807f025612fc45a412b89d2056c31286272dde2f4c5b38907162a517c5fd896512c604ac5f096bf17922904aa4953b069a2faa483c74f17f61dc40ee851129060d8c43093fd0f4e0c345f096fd2a0a0abc5f543ed978e13a4a6883ed097e131c5e78b6300fe22d670583e6913f24c42c4892d12950fb65e394d109d20fb45e78bf716c601fc44f80b11621227e18a876b0cf607541b183970fe6226435d86952dae2f72095c07f03be1d5c3aa874f02460c5c183945902560ac408a88b52db50fb61f68bc729a2189c312815b0e9e227c18683152c5a0c14a828953054e1624157866528da2f8c33d8bfd17da143c36e9449283656a244fc89f178e53441f6815b120e5afca888bc989d202c45ea49078cf6241c5eb86952a222f2272cc1db087a153a5e4cbfd1c5e076c0588a78920f2544313862512a616243a78123062e0c1c33282af28da58f244fc3ed09d202c478943ed978e5344274815b2c2e189c31287490e9e0fb418683152c5a5414182812b12a62c1c72c85892c964dfcb58815f17c50fb633d87690e921d045e4890707da2c0c5838b170d2a1aec44e889f10ce1fdca4f87f90a020d2caa143ed8cf61da428883ed2905241e5e4867b0c4e18943a4874f02460c5c72c8307060a04ac15396c72e0a241c583858927ee19949bf837d24995c1633d87690a22043ca4194c510c6254c3eb85892c960ba2b63c3850d122ff458b83632499585eb0b96c687db531443183ed17ad5b1e5778b590a220d8cb635617862a2d625e4d6bf17922c1aa68c4e918162d74b6581e500fe534425f84c5180e5014afe8e0b1c8553460588bf1062a585ca888c10978f2f1c2748c2918463034a688a852e0a02c458956bf8a1e5afab82cbf92e07131cb7fc511298b0c54a6256fb8af215fc31b56cb97e22f2c1488a7c97ab2f5454454f9830253e4a245537836a12e2a36c52d0c1a34e29fbd6c1069618943a4946d27ee0d8c48353f78eae1d243aa874f29124fdc0fa81f72a6d5b061b1834d1609592e1a5835728da2f8ab1ec37f17da4932a36c2af068651b41a2561797e2532458555f7838a03b2a9bd6fb06152f4e5e98bfaa95f1454b604bc98ebe5b2a5e3c741295213a431c83bd11a613a4a578bc9016213a4afb963d0cf6131c3b68639077a592c5e4874f2a6e520c43188992dfe5c0c5e3962d2c2d5c0e0f281232a0a0534b80c0fb26d55bfe31c83bd061a0c5c35d8695178d5b2e0eb96caadfb057c1ab942cadf706f41a44bc7978e0a4c5eb56f98bae186a182c1f303ee0c12b7bc5df28bd5b2e1b885130cf25b2c2a556ebac261b741af96e9914a1c12b70c5371bf61b6c42688b0adb7031c0e755b39daa0d7c0af95b2ac13020c11355f797960a4c5f8462d8c6218b25e4c4e90c722f22274d6eb0f16332c27455c38a3a3072abacb1306d630aa4b0c75f0cee1aea17bc89d112a208c3ec84291fa20bda274c4e902b65bac469862b150a308c0ed86352b86303460280c312be2584a21861d0e9e30a43b484c70a9e218c42f881b08520eecaba95d12b562fe45ef8c17062629faabac6350c56308cae18a85181a30a426381db0ed2153c431895f12c2510c3a795d117f22f7c1898a7f09aa305aab7c371160d50369c8940c89d313a4665c741295129fe44c96e10ce6567a53bc30f2ae913a627496eb17ee1e2c66544e9add613a4469c7410e9e5b6a274d56f2dd6) (ReplayFast.packedGroup 6 0x5cde3bc8652ae6b02ec05893d883a30134321858d03a15cce57a8b9b06be2e0ab93c27b2e4d2d26288850316915cc65da8bbf0a1a2bea57cc51115f13dbe2818f6eae2b167cb8a56dd8bd25b72a55c7672955578637395e09eab00c47aa56b98dce5ae25e8c6a917a15a2e2de968a9ddb04a47764cc38dde330aae5c3792b9529a629a8a68ae5f1da42a5572da7aa0eb2612cc2527fa2feab95ca1f145a113450757299176469c245847121792c9e64c8b270a0e325ab93c0552e21216642c87fea6a74d4c23f90ccae175c9cb85903eae4f11f424a9034a8e714442858bb4911f1754a39888eae4b164c75a51c38b9e17448e156db96b22d9c1898b5496432c84b6d572383ba075c57a572188ea121c9a850b9891a121423990b8ae3f2c8c5fc4af98a062be25ffcc0d181610ec5ff571d83ea09b2836d06520ee11f4836571b8e921d04b8cc4150e415c5e2c99362ae2b165c2c8917aae27164c2cc859f261152d606594b4ae2316dc10b570f896613fab86d70d092a11fc93f570da4b612049284fa3ae1a3e7c7d1847d1f555c36b86849508fe4052b86d00309023ffab85c47f22d55c2624883b2ae0f44f48178481228d2dbe1458b6ead475a8c5e05705a7220552b7fc47109124052a0bc8930062505ab5fc1f72d7d59b6337966cadd700cc7cf56dd8b2e055ab6dd6db16513f0e7e182591f615b6e63b835b17ed5b46ac0846696475b44589834f16455b5e85c847d2129345e0b085071a2d317634a82f297cf05840af8c5c96432f9c590834f16215b461b3835117d12f9e1b3835117cd5b1e34984a6ad7708dc0b58375068d5ad611b837704d95aa636d81610a1a13bab4fc0fd0ce1561e1ab93f92b0e571ab44c0852a2d52163b484c5290a2ee23edc7db1c511f861c4869506220aa439d87e10fd658b67148ed183520cba65cced1053a32e2b14c677098e143cad454b3a9665122b13c4bd139d588e02782009c630d94b6347db9c621f6a8dbd1b70b114fde1ab835916591e8e3d1888097c30dc45f048fb818e541c47d4fc78c92191c9b14b1f8cf21d7c0ec83152c2a2c7cacf48fb9f8e1d0447d94a915293ac616f90b49cc33ac47308c9a9da332e41488c5a9cc30a446264adba4e61abc93b4abba4de4cf43589338952f02141114a8ba0c647bc166911094ef07742a748fbad6a5b64b5d80c70e9e0c3418b8a8b157629dc26280852c4e06941e788fa94ef02ec34a876914ee110454b8b2b193619ec7304a9785222c6cb7f8c4c94ef1a540ed87690a9e218c44c86bb0cf63ac464d829114ee2c6a545d6bb1f8e031c9fb962d01761d0418b8a8b0d2a0c343b4874915b62ae4b148a59152e1fcca6288990a021aec3398ed095b70c5c545830d0ed21924b448adb05265aa29fbc0c70176588a55ed3f71579588eb5d8fc72c5a588c18b8a8b061a1da42a7886b2d121fdcb1456898d2a218c43588990fee1aecb44969e9cc33984a4156c786b231e230ac6150b1158ce448870095772aec14e9632a8af0d2c30c8726952f2ae4a2b8a96ad7f57ac01456bb818e3f1ca83936ead6b541c063479b8f361532abdc4d52af55abe0548028ad532944a418ab0ad130fb4b40c293149d59b6083846a957759b46324aa5954a5aa455d4aa5862a2a9237bc8710dee1adab38c295163132e665c8295188959be2cf8fa895172a745458aa2acdb0a5461656678ec6384ab29c2df211d592e0d98556ac7b23e414988e0ac670a446184a8b85262a2aa2bd3f70526532452c53f795360a4c5764adb951a293c54581d50d2a4fda548d62715b62a4254ad4571529589eb19829505223292a2bd457053a589ab19cc3b053a313a54aca9515c958b626395d7951e2ac41498ad095b72acc1498adaa8af32c41488c52a6df575c9b78cb7052231629b7d36f28ad4fae9f58068ac532ae41f68a58ac4f0a5461f562383ba5b5254fc693153d4fde1b193f6952b2a541498ab6ac2f560425c55f78e921d3cb4455b3855256caab2c5132ac957ae3ab875501fe531aae7d0c722ea0b34918535f8c8e4d7aadcc76b072d558e91582c722c1555689591fd059e4ae2aa1c5b507a5544e95b864325694086b29903ca01f40843248643201d40868068647204153e633282b8a9a303342194931926231e41ab8b2aa9571da43b58cb0a8db0b3c82f53f78ed659c287dc5ad2cad3f1e05980c69c47573c324864726b1324e711916e97d74c04167920c964b0d341b1836516492f1e0da95f694ff075cb5749858b2e4d920bec1d506c60fb4aaa817c92630d8c1a68b2291f71d5c3a487550e8223ea31bc7570e921d543a0863691f7089c11183170c6d21ce3ab875509c7023c04681ce818f138c063812b10e618acad74897808202f2439c4e3018e3c4a40fc00f002203623c5cfc71f79138e063808109c652ac1de44e381025ad40f2862701da0324327841705ef0f841f384d507a5031e3a094a9018d069626a95aa818f04ac44b80c72cb61d3cae881a5052e0a645758aa3178e59bc1898299178e0d843fc87f311320a5c34a87692d021aea0d2c15b0256225c06389312cb623eca21874f2ba218d4137878b05365a945578a9d156e069426396a6834b0c4434a838b087614e43b4829b0e92187417b8a7f103e218c43996272c4606940eb8501084e29441f484e329ce2ad217bc3110d2a)) (q (ReplayFast.packedGroup 6 0xc42cd94be908f37ac29a8533099e33a42ecc4d30cf6342a233c7750ca10fde66a867719ad000e6f580030b1e3b22001cdeb0b1e211c0018eeb18c23dd41fb848f092a11f47bf8d991eca119c2568f0f1c36354c797446781fa14dc29984670a3a148468384df0cee34121fbc58f1dd631847ba85370a660eb43fd87831062386c7c88f0f1eca12b41e08ddf1ed90f0629a853719c5000e42383c10006104468d40038822106425f8deb0b1e025c29c85350a6635fc1d687fb10021ff43c1883110b6209c70d8f91088618e40018f250bb2145c37a861b07ee0b946e24003800637aa6bfc48f00063c926a9c5390a6a3bc21e0c8471bd6163c20c84111aa6318476f84850781354e76d80031e41211e20b88471eea14e429983db1aa60f5478797971c35211e6f58417108e121420a8f7e908f37ac1e0c5390a66211c1e043f18ef61542001c58f0a7214cc0018f5b0761000e29c85350a66000c1f88f2b102917661358dc505c23aa21fbc57f0bb23c7477b8f211c2a35fa045c5390a6a022c2ea83f6aee714e429a85370a6633ec1e38cd0a7931ddc2a8539b8b9e5e649cd85f290ab5e6442a809a9d93190429c85330886209c416888510fe17242e186791beb15842f94d798a7214dc2998cc91b0e18a433648358ef21a743674789909221f21e0c5370a6637d204bc3b70f12025c1e08835081a3b3241acdbb106a3b921e0c789012e14e42998eeb1af220941e04d79900e5e642078ecc8f13025c77280970f1237aa423c84710525e523c4cedf1a3615c43c484111dd5346e6dd8ecd106b14e429a85330c92110c412882d100e21fc1f7882b8ac21ec23c4c5390a66190441a84431dae2094415878310b6386c04d8ec9092612146bc8e151db5025e6f580970f12346a7b6c5390a6e106c1fc8cba9a37162c29c85331a363d6e3fe8f2b904e5e5268dcc81075a123c6ec47899bd6162c68d847d1f221e2440083ac9a37106468d4ef190161e0c40b87fb07e2000c1d84d1b9bd6025c28085710b1614e429b85331de2386c6308d1b092a4f243fe8827088619047b28f751e1e12b42328ddf8a3a3392630c5370a66122435783ad18c2132268dc5710b1614e42998d1b075a1ff44138dde9de3162c29c85350a66202c3c18829102e1fec22183b10c82000c1f88f2e9a3715c429c85331a36377e22186411eca36647ba8e151e1d346e2b8858b0a7214d44128827100e1ff41d8800307e2377c68d840f1e3a385477b44458c925dca04bcdeb012e11126efc40f1afd35de0cc957e888b162c6a68d771ef6123c07184449aef162c01894bf1ec215c427a94671b2612546bb44f589ea3cac44987fb100e5e6420c8f86812f025c6f54d778a7214d429b8533197a338c67483c7099e0f7268dc489091e3db47ad8d771e410f063238442813714d42998ef0812f377c64087fb0f0614e429b82e51b26025c022805707823c2204bc58b006e52fc7b080fd0076346c64087fb100e15d42b985390a6a14c4014808707e23cac04d8097279552fe23e83b3297e3e42797cf7f081e3cba7c8c5350a6e196422a44458a7214cc2229771075920d629a85370cb211e47c8883508a93e4629a85330df211e428b4f8d812600a2799c09100513bc637c85169bd737ac7788f8d104a201c20b8f912f32102c79957998a7214d42e783ee905f019c3cc882eaf2f202c41480e30889386e29c85371c353e36bcb8f8c88af52fc29a853701e6115a42ac80710a95e5e29c85332f2b1924221579381fa00a28dbc3a3076e46dabc8c4db2efd5e3e3be85509bd737ac2cf85390a663204bb987fd104e111414d8fa8aee714e42999772af1b197422e578b8d6a1722768c52d1da158be025962eaf13135c03657878ef651ba447c76d0a9907be0f7888ea99b0774a6657858d021a0c316578387221a7c3ad57818c565cdabbfc1e70aa55df60ad8652a6e34dc410d5101a2020b941679050aef71a9425d5101a05e0b4488057798cd20adabbbd777142a19ec52457778cfa19e450857758032033c10c93c2aee73204bb884428f9b1f3414f55878552561abb8c8290ffd5dbe330865f0eb55db60e9837303055dae3748348aed31b6c2848700aecf1de49f44d1786d6345a30ac69b0d321622302c6050c295d9618d94f2aec71a74bb0c3c728665d7e0e28436aebb1a7cae846e38dce1b8c3a384d31a6a1a0cb4883cd0dc922263b68888aeb71dcc3905759878e576a444c1db0882153a3a6c74d111206640cb872696e71a0469a406d8d3a12ea035c06d000201aa52eca5d16e629bc1488b96abaf3984aeb57578b721d6a5e2cbad17892976bab829d05262972babcb6d052a298a0b4c11502260e4ca5281cf02d25482baad60b0052529402a8286978b2eac33e8bc4aea72e64538829d17810a260f98288aea314242269350ae9f048c0a6574da60611ec97b574b874e0e8c2c085730c36106aba3c66308c95a9eba396a7053a0a5c6065747ae8e2ac2ba4caeb052e30a2ba3cad1053229f2b53cbf12d4e326a9a9d35326155d162948e04ae872fecb528cb6a9af076407394d7072d078e29481e309b6154aba0c56d0aee186a768c37b0c321ca23edc1d306e61caa0d0c1a303421f6a17ac7f30fde1f743f18ed105e95cfeb1b826cae7b1d2439e865082f705ec044573b83ce1374b9cc77b0bf1) (q (ReplayFast.packedGroup 6 0x162420187c7039613243ad4c87a952040429a853319d131b629a81010a6652a467483c107f20f1c6ef4a2787f2563a50cc6eb0b12100c27e43c1a95214dc2998ce5020304041e0852728de0f023a6c6491f0d0406001951b0201176633086631c11149628083f90a462d0c27a834b06be321c0bb8d7f08d2149227ad58928790f0608086ad00061a2429a85330a6e0f0467d80030a4214d4299853719f61b9c1fc96630cc63712080c3c1000619cc39a85350a6206b40d3872f0a6e14cca548cfb143628646c381011686043c27a834b295e341c37397850d021a0c38e874d2cc63a942018d130bb11d3637397850d021a0c38e93c12cc6070420185d9a7e21d6a2bec1ad0e5e0c340be44f5a95214dc1e0853302022d0c0878d87000613d46b9857d2e0252822bec5350a6614dc67d8c6d270e393c1548c8702ee1496379834489eb0d8c6514101a9520f0429b85330a62000c29a8cfb143628646c381df0a4a341c0b681010afa176434684f506ca328a2ecc5370a66199433094a1068a31b464383590552393a2bec3c1295214cc29b8531000614d467d8a1b1432361c0ef852502020d2c27a868d0cc214cc29b94a9078214d47638cfa89eb000c29b85330b4a16842be8d791a06191c7b2847f1dd504060ef85350a6614dc67d816d1b0e000c298866308d2515434694a1020215bc2d08d791a0613d4379834506924ebc1ba80d72d9114960b686e72f0a1a0cb5c8e190a4a100c75293f1033e1d6c38d840b0e9915f600185370a6616942d08d791a06191c7758d991d823a940cd8f6508ee3dfa27ac5370a66321c63682b7055239cc3208e7887ef1a742699432878314cc29a800307820fdc27a83c7036e13545138e0d2bfa02145da44f5878206dc26785f889931d1c258846a87ef0fdc1fc956687ef0f040e2874f085e12ec269874f0782071421784bd08c2000c33183a901aa03440df8ecb07ee1a1401485a500720f821fbc5750b0e1a121e0c4d500060f04ab583f70cc60f1c51343f78e9e0f1cb4843d1874e13d21e0d38b0e920f040de83f92e1e10ca1e0c74f2865000e00183c12efe0fdc28e800287971d0439f9760812f15e42be83d11479000e1e080031bd60f2c2ec8ccd0a6e14cc6a68097199a0f0429b85331b25025e66683f70782025c29b85330752354c66685370a6635321e5cccd07ee0f0404b85370a660f2c2648d4d074614dc2998d5399ca117c5048a3c89930f046668003079637ac2648d529b27289c6724d538a6e14cc1f28d4d878e3392264c5390a6e14cc1eb95db1ee23c247b08f911066202442283bf27de13242d48e170d6653bc10e8e96879735346f5809707820fdc6668d5300060f2c7b8848d1b250f2e1fc83a30a6e14cc02180fd1db6377c1e383cb143200a437595989db703f40218523022d3b261e3957b0e9e10c26a6cdeb000635341e080031ee1354e66683f7079218c41fc8430999b14e429980030782333465f8deb1ee2121420a8f7a9a9b11cc7b04ce382e200a2666c3c107ce37ac00183c107ee333429c8533197e17662ec8f7099b70ffc29086030835333629c85330a6e33241eb8f71197e12147bd852119ba0494bc4867719b528f63168431086e100c0e2977b0b1111ae0df842d09fd0fde1e085390a6a14dc299846b07ee33ec6689773144f12dc25a81c50e9e10da1fbc5350a6e33341fb8ce31a010fde666846b078237ac5138a3d1a9a0f1c1fb4d4dae721a74a9b4a279a9a0f0423584b9036a5ce425a8ccd1bd60f1c5134d4d878214e429a873f0e9e17e40db8d4d0f8e32f26a6c3c108d61cfc2fc81b5096e0e94352869d0d42333404b8deb0a6a289c50284f4999b0f04630446b878214d429b846b199a35346308d009a9b11ac29b8535199a338e6f594a90ef633fc33b8ce2999b0f042358deb0a7214d451e83c7197a333433e8cd6999b0f042358c618eee149c2a84a3d83ce5ce42fc873f0e821ddc25d975f144f14e429a83f7197917662448ee488d70f0404b85330a6a14e466897730a6e33ec51383a907fa1764080812d08d60ee41ef936717691766bbd94330e9e1a8421884f587f616221e0cdeb0a6a14dc29983c1199a13d42ec8cfa947310c4219874f108f071425e44f5908e000c6f58d5309ea318421884330e9206fc27f44f59aa6211c27a8431108e354c27a8ddf0a4228e227acccd000637ac1ea83d91dca35342cd848f09ea3dea51ccd53199a0f0404b8deb0a6e14cc51c867d1a0d28e61d4845f09a618b451c867714793aa637384fe9bbf10c421987492aed371627b84f90e9256326bfc1772a11354e1e08ccd1bd614dc29985391992134c33d8cda9a37148427b4ccd8782211c04b8ccd0a7214d42998cbf141233a450583c71a0a57dc22f862c999b0f0429b853319c90f0626c84cf1bd614d429b83c1099e211c6f58d1b1a8e14e429b8ccc9a371ddc68d43f78a7214d41fb4d1b8a3e592caf04d0588621f1c25683d1037e1bac27f46efabee10c2375c6eb0dde1622667c6290f8d211e42383f90a6e333c29c853309b63322667cccf108e0fe429c8533099e134c66d4ccf908e0fe46f585390a66133c33d8cbe908f211c29b85351bd6333c1e0ccff078214d4299853719f619dcafc8d00999f14d4299853709b233ea666ccbb199a19dc6674c6187aa0f646a68ee51ec2) (ReplayFast.packedGroup 6 0xd9433c82e8824f0e4409394c7065f1a7c183432d89b608560428152838f0854729832f065a071c774838f0eae1d141c883931dc619343218c35055230c2197cdb91b6634c475041c7838e34c46dc41c79d4209ac7508db9185e3bbc0e3838f072256c4b23432d800e09c471542359bb63d1c044832d065e3b8427a8f0507ae352477c87b927a6102c7938f11046913d6044832f1dc2102c793832d082e3e047a38c7f1bad0cbe2cf80372c920cb627a832f065a352428c8ee10b3e1d540e6853f0a823af414394a71e0a01349b280e31e8d0cb619685251e0a02247a380dd0b5215e428c8ee10b3e00dcac293ff0ffa1ab43c285c30c823e046b5943105be3aea292c32d02f6022402385191dc2167c64087fb0ffa4e643c28e3d051e170a28cc41709e90cb6196832f84a238fa196c32d1f06093c27a85db065e34f227ac25f1f010cbe19987b2865b097475d42e78ec61c220d7d31b08fa4c520b8c171021106b62c98ef92a7a365a0b1c82103f1046e18882a90d2a1b743af867909ea1f5444a88a51ab60b9c29586b90e0a1c0c01984870b1a046c3f38ed5065e0cb40d681630ba209643f0863b02221e1c3cf41a180663e1208dc6790dba1d7c154831109ea229438187050a021a5444a86b90b1a1f546ad852b090e12fc173803305ea068445087dd05e638a42d781af02361f8431d85192efe326228cc4870a2604443d185c283430c4415481a089eb1f643f1962c8993144c0eb95a8888b142445944038a1655e21e0c50b2b8e53fc4594211909a20f20d3c3930c661d6a0d2d4890ca5025e0eb94d28007000c26d81a48007069404b80030ce61cd429c8535035a069c39785370422331c64783c10a02100c66b81e72e72335465e8529165e0daca57846b086f042c186812528ed100e29381a487835dfc0d24211834a0844001973b0d1108463bb851f0aa1069629b85330a72025c66483c109a61a7400181a50cc650ea0d2c5390a66025c29b8cc90782134c34e853519a20844a1d8461034a072c1f38043022d072e01d8116834b14cc29c80970782069465f840307ae14cc29c809713e614dc66481a5079a072c4fa85890a6a33440018cdb0d19100e29b85330a72025c66484d304222cc40a9810f0afa32421e0c5370a6614e404b8cc90396000c1e081bd0d16198c32f84d509710f0629c8533012e072c29a8cd113ea27cc29b8cc9034a0f343758003078213ec2908688878314e42998097039614d466889f513e614dc66481a5079a1bac00186630b12315400181cb0cc61a142998539012e14d42908cd082eb05d467143b580723e320d2c533012e14e429b8cc900060ed432f81a4876b14cc04b8539039614dc6648003076a0494036868a876b14dc2998539076a3322108c0970a7214d42998cd10a46084212dc1df029d084600180970a7214d42998cd10a6e33240e5821113e627d412d43b589a61a2a12dccc30bb2102c02080a72d7204b434284d3236d084604b85390a6602ec60182110bd2106c12f85370a6614e466489f30a6a33444fa8cc3014e02dc09680bb0a62096c37995fb08c232fc1da8dd91b7612446ae43b5871e02dc05d80a72e6a065ca5296c919bd096e29c8533180605e429a944b1bb236ec6d3825b1b6a065c6ae8491006a146442c83b4842314cc29c809713e6000c29a8cd10bb2072c4fa8cc30b120f0429c85330176300c05b80a70a6a3344661816d13ea27cc29b8cc91bca1044a7384f929b6118463e824b0052369c108822b188d0f0600180970a7214d42998cd10bb2072c4fa89f3198616241e084112d721a321e0c0971dd616a429b85330a72332464083cd0ff63c3c3c183be8397000c2d285a103963e1c77584451bc9072e32380970006168429c85330c9e3362080d5890e09025e21b8097079610dc1e08101012e1d0439e8003080656441fc87130f8e072c34281b7038a3a943648150880710dc20183c1012e000c39a81ad034e14dc29985a507ce1d0439e86732b220fe476387130f8e341c06680d12b7e1494a838d02886f0f0404b80030d8e564438986888807351c1e0c0970e7e14d429b8533078255ec67d43c18a6e025c3be8535078233f43238003080616843a64403812e1ddc20186ad02021a140014403812e100c29a85370a6633ec3bd8cfe88070f0404b8741000614d42998d0b0d8e5d8a1e0c097099e0f2a080c0970e821cfc00186730cca198c1e084030ef61ddc21b84bf02021cfc39c8535034e1cbc29b8d01194233fc2648c730a6e14d427a8ca0886f025c20187770ef60f0400186650e7e19cc39a8535034e1cbc29b84371a02328467f977f0a02132423584f5861a0c4ca828c6a899314d429b834b06d60d4c5a09385190911ae38295232b7110de04b80030cc61d0439f810088070f040018663012e1d0439f85350a6e14cc67d8101878e04021e0c0030cc6025c3a0873d07f2072e218846b0f8d04064238436812f000c1e080970cc604041e38a38820352a408085350a660fe46744097878252a40808533190e072c04b8a09080618b41fc8d04880714cca548101000631b464385a1278a33c400185010ce61cd40d681a70a66148c2908b3919ea0dc427a40978782000c04b85a52ab5025e1e08c87039652a408085310a66282404b41cb87520e9c1d286ee812f18b404b8a3d0dd6)))) (q (q (ReplayFast.packedGroup 6 0x5a94afa4d7392622f0457e8bb71752581c5dd4d5d850e4ecc3a7943b2a85354e4988bb1172e29bc57e8b89176e2ea40ec83c099ab0a745c74bb386e231ea298c5310f3e0dacb99485da6f6544a428cbc317122f042be8b7e8737131c2608bb284034944239925a838f071c8618489219d071e245849526b900161da83d707b2354c0e3800522b211c4245915701fa40ca002c1c710a20ec401a885d000a45c481e847101fa45a2002c0350002001400f839b08e2122410080fd204a40fc2d7956d0cc6170c137827110f6409c9e98cd5049e0984124902d0ade365266acf11081e40c2100d0db206a16bc07d85c3220a21dc9cc820105da050488c439b8736437481b85af01fa03ec2e19163220e21dc32e886d0b9e103c8a8485d90ba40dc8b680fd28c52176238848322ca03f481c41c7a28a44ec89f90d70b5e170c43d93d3038e4504243946301fa40ba0e3cdbd038e007c66a824f04c2449442e938f033a40bcadf847501d2560489e4d5387ae354c89d90d9075a16bc7234d53876a007c32783d707b221441d69145227e435c2d785c310ee21fc43d87c9273220b49e9823321d6354c8a08545089235742ae86ff224a09946064d5d81b6093c14b95bf1c0a32c26a9c5c310f64f4c1eb801f1752020c20791391e22093c13095bf033a449266acf11081e44e2428c7fd0ffe1e149e985c30b9215842d786ad21ba438435785f321c61e8e37a8688876b1e8c1da85911ae6192442895a719aa0eb43d183b51ae621442c895a70c9235742418d7921be354cab6827121e935e61da8d5d091635cc42887a30b22569c3248d531af2174412a8d25110622143e493990f0a08cc2e490250d6a05048694d79ac42409a66ac7fd19aa1e1412a85c30b5e354c86848518f4635cc32483b50b2221448708d5321f209c4ab648518f4635cc32483b50b2200dc64088050ffa1efc3c288510b8616bc6a991829ae735743d183b50b2235cc8af91b3006e16bc6c385c31c8a5a6c6c98d791009364e2c883b3091605048594d87a2be00dc2c888811af31efc0fc8d5323c535ce2c886432b8a43642d785c310ee1f249cc82331aa643c26aec3d91c461e8c1da85911aba45c48dc80370b5e170c44087bf1aa6479c0fc4d5d8b220f64ad390dd2ada09c46a990f29ab716e434e83d28467095411943b587ae0ed46ad8d5323b9356e3d183d7076a46ac2d792ef04e24514b8987b104a2352643b888127321efc9d681f8876b0f5c1da8d492cf6354e0fa8057074a00e47994d49876a1e8c321858d07ae35242d785c310f64f4c6ad81f52276354c78891389ab71e8c32183b51a9216342d785c310ee1f249cc823307ae43aa119c2710ba237cc00482329aa70f5c02b83a51c4a43ac04e8d4d80f600a26a4c3d721ad0ed63d186430b1a097c1da8ccf03f10ed61d2805707ae1e8c01c86430b1a193c1da91a50b5e35242e1802910ee02443e491d904e24eda1dac033074a015c1eb87a30072190c0e3864f076a00348208d490052023404793ca876b097c321864f07ae16bc3d8887710f64e649e993ad1e2209c41da8d49810a250a1dac03900ae0e941da80290122475a667c7b9199e1eda3d1c3d71a92015c1d280391aa600a40fa87a303ea35326a9c0911a9a1e8e97691a926121e8c8ed4d4dae26569cb3e91ea9a9335346a98d490c9e021404080a92ca1354e6a68d53019e352632783d707b2015c1d2914322de553c6a48471091612248b3903b22fa198c01d871303ea15d44af963904d9354e6a683d707b2015c1d28287050207d48a1916f1a9211c4245812b22ce40ec11c87129a9b0f5c8a1954f22f65c541d687ff27a635346a4d17b00ae0e9412a90f7007235226a6c057074a17dc71285cf21ee454c0fa83b49a9302440fa80289a630f4c2bb84049a3b1bd4a8d4d138d3a12e2682c3a5050653041408b1d0e9e550c66f94a49a070a1c9e1815b2df1091e2ed824684cf099cae64cffa0760b248854b1d8afe2c7267ec0350761337e1d283cd0252337a672c5912ad9338e31583a527860a0c0e294130bb6337e25c84630b11336e3ba865299b34ce4a8791ae99af02441364cd58ffa1ffc667c78527a63472666c73f0e9e194a123cee7048e02541434cc78832067a643ce1d2ea93216b45938d29824f34a534c7da4de19249414c738c52550a636c0cb050d31ae0668cce98ab049434e84d70971311e0eb85070a9930be2ed82691a792e2e306877527d12dde09196948d5304ac326412f8d5204ba1cfc73d0e2e0e7a5a0c23d0de20d2258ec23b27c928f62d78e4489eb13d4a534a09859e0b84172904e90b3216416682df2411216684482c720c121361018286842b137c10a484783ce048c18b8e10907b1a7cbb2483989861afa410c15f06be060a395c50d0e551f562b7857f0d191ece539829d17351e8e12c859904e2191c865479f964a4fdc58e474d8cc61a3239cc2a923dd1cd629f95408e5f1df477a96008657057c195471380765e4a384c01f00320aec15a94190af24f1c9da83d28ddf20e443046b99abe21bc6f6463b819655f49d881cf0c665a522ecc56d0af21a322bec359023514c65e18b9b15fe0a4c1a88b77046e2e2a295d70d20d914968809215059a426a28cc64727bd12ce02b954d0966073a0d7c1af25b50a260fa828889eb4f1c9c642e9862a) (ReplayFast.packedGroup 6 0x194c30b940081430e9402b83d903e616f4b458b77002201ec014938d000a03ec1588107055a054427a81b72b36185c14f40118b7a015c5bb968b019e007ca0f938d2c3a0f6400893b1047e027404c83b5057610d40e78147279900461d2800503e65a2c2de83d90e9e175c05080110c2e510a008d68b0c6a529c1ec84f5074a07cc2de874f0c561d0402b938d00222ddc067941f2c3a198c33796ed08be54140a081470bf212cc0e781731bc235ca1dac6a3019e08fc04e80990e12073c0a39504853f510c2c485db2761068659d8c9b19e2532467c40e5aa9a07840e7809f2725037e2eb85db29a902863a0862b018e056cb7c86810d9d001604083d7000a0f6469880a10282364a002c0a102820012012ca852b2e308a002c8730c9e0284002821d14de03946988b6500ae16f42509411076a0c3401283d707b20e9406f93b50836529c27a8ba1007202a405d8501087a00a45dd831b2bf252a4230880f172e5d4c498968317861d74644846a81bf193c10e8a6f07b20fa406f8ba1087a2eec207977e81bf0f1c31a80d72982537c5d8950104522edc5c481650dc2037c42984f3089a2ea206fcb890fd60cc405d8930800b21cc69883b504de028418683d71b8a0f641dd81a1000a37148b7917b2076450c2458035284a372440287fd0ffe454c3e8882727a60a8414f85f70aba039406f85cd0eca103c2159174834309bc7d481a1212e4c2497f80330f9a07e43de87b9105a1f3c9e982a10bee157407280df0b9e17343b292e5081e4c0c215c5450dfe110c1cb8907085506867d481a1199e07e40008033208216bc3e08df2834346ac0d0909890e734c405083d710e608746dd8b4099b334ac66c92ed267235748584cd999b2469484781a18b5e068266cc0372c1e07e43db878519b2170c24585af208534ae8ac903321b244ec8ae848b006a16bc72383b2968334c41da826f07ae37145a08fa9234a4bb42d78d490b852d061eb8dc5000a457244dd15d244e0b348584873876a02840128057074a00e40a38137113600a44398e1c9137028409b8147028234c41da830d0c9e0f5c1ec80631aa636540fd85bd2822128444d94a11a565d4a407c3a502de08dcb5a8b412a06203c2c44d2b8726193c6c98a6f172e1dac6958b8902de53dc6cc4d2b83b20e4c1a694d7072e02fc06187ef1a562e843f18bb70c6a1b84a6c4d958142050469883b5061a193c1eb83d900c656846c98a6f1742030c6cc8b891b2a0c6c5cb9753069a1daca6b4d99846e5ad45cb826d17860d2c73e4d958c9e2e84061830d00c62e2418f973b172e2eec1a6877129ad364e6e2954f1c4636d46e78d5d8916583a6a9cd3107ae37143278db916c934c604080850c9e56ba5e8cba1087a2eea428c085010259a21dac64f010a14c2097ca5905222c6a093c12f020e4f1a050c08507b221441e383b509ea4e349e681072d16049c012864f00ae0e94a0c8bd100ee00a4050823f018e53525e8c057074a500401c96ae876b2144093864f07ae0f6402b8bd101025d4c52e83b51aba50ec0db873f0bf234c4b518ba91776131c6d34d3197025a6a1dac3a500ae0f64012864f024e21441da808114ba14fc0948d872802007c389846102a251dc0db8281046e36546b94851824e193c02b88512a8618d447d853090a302046a98d99076a007c0098221024e009432783d900ae0e94a00975314ba5684143828327220f4c69881bf036e08dc2b685790b720544a8587130d16364c42885212781354e6cc83b5003e004c1108127004a193c1ec8057074a376c1e9856d0af216e4a85808127225004ba98a5d050e0a0c0df81b7039a08dc0a88d870e261a2c6c988511d52354a6edd5a10f8e033452e4d99a94e36649da80852d153666093864f07ae0f640428d991c46369c5e08315172d3666a5380852d16530404e842d00ae16f4a0f961d024e009432783a51bb6553cb4d8d9900520b646e7813b2771376e5e08bb109862ea2689c23b04d9049e04283d90da6344c0fd817b1bb24e34b4585bd004a193c02b83a5010201ec5bb94a12802361c9f080fb02a206dc0934d13804a0f641d283b50026007c689939103be044c0a84d139a2606dc0e681c5076a007c11083d9287e1b4c012864f00ae0e94040815114ba1c4cad08c5507a615b42bc85b91c22069a689c127004b07cc01283b4824f0f646ec80851bb6382468985bd024d344e1ec8dd9010a193c143853181022972197c1291a25049e02b941f07b23764a1f864f074a5a2c9c693b12f0617943b98de5065e540409383c729be0e04327853110ba354a093c057074a01dc01480eb024d0cbea00824b00ee4f3c9c9832e9c130f646ec80851bb638247064e178daa38463b9868c9c13193c2de8e089c1b0f646ec87c70c9e015ca0f83d30d3a1b543a28e0d27625a2c1da8a5d025203acb0b4e0d87b237643e3864f1bca38261438deb94ba02cc1de4de580ae0f4c1ec86d3074a5a2c9c684f5279a041c01480771e8608dca004ddb803e0ed470e968a9bb31d3c3a086d49b8b5c4cb8a91450b1a450a340c6810d0616226dccdb92a9d36eeaa797131b733ea46dacdb50c9259826dad2ed0c8e4c226d9d5ff26b1369e929928522365c54ad34d9980763656aa7969b05b2373a6c9ce232d361ad4ae986b30c8e4d1a6c3c1df02d205426bcd7432e92)) (q (ReplayFast.packedGroup 6 0x1e6e4868d8b123916c62838a3287d70fac286851314510fae49185051241049e09385150a26282a093c9190a1e248a086c8e3024e1d043a4862b021a0fac48985b113ae074c1d483a709ee274c4ed829b12a61e6c4f187610a1a1f6c2f487cd04d609a4a7d81b3068e26a23edc3a7021a0e8c20d479b87460e9c30c841a8b630ea41d384f713a605840e989db0536254c21c89c9087e1db4283854d10c21e9c2d88d1528ae278a2d8c9db0eda141c0e98439139210fc0b0854d10c21e9c1b8937287d7049c31589db19c6238a086c1270c56276c471829b12a61d243a784391392030c29c83a5075214042d889d703b6509c42f886b1096043448985232d76274c4e689a9071205944598d1b0f5d043621c89c9024e18ac4ed88e3087e030c28085b113ae509c42f881b29ca21843d381db0c3a1db470988c107321f6c4f1852113a627341f581610f3605fc026802d021a1e043c780688fb7238c28081270c56276c2d889d7284e21843d381db1a0916c64ed8439139210fc2d8475d824a12da33ac4d30d3a5bd22f6c3a507521a5434989931b16273a093c5ed11c610e44e483a3074e19d44eb843d0eba106c0ed85e90c2218344a989e30ec62ddc4308891024e244c48389d30a0a1f6a093c513024d2dde76795f116ed1d7621c89c911c617b433a89d7087a076c280875d0bd21844306895313c61d8c2a688611122049c489852313a61f6e1b795b4824f076c3b1854d10c21e9c1d383a906e65db43ed812702b2274c36c84fe8ebb1d742f6866d0a5a278c33a89d711c6076c21c89c9087a148c4e995f110c2224436d8763139a277c33b96292ed202ec13089528ebb140421c89c911c617b433a89d7087a076c489882127d255443ae89e31a6a1532410c023002e02f233ac8e30efa19d49f4852713c614744e99525122614042f4861112a61f6c3af973b13bd19d6a9280230746005c1d3841b0c2202f22f6c8e30cea340a0f7c10f0cfa52ba080c35f02be1b741c487610c3e10fc06185390a2a2084a7d81010f4a17b40f7467593b610e44e4843f07460e9c644841b0b6314a42938d2b122507be3f1881b10e219d4a9594e51a8616c40f74d2b939a278c2c280270ae65884346958a991332244ed829b12a617a430c89e30ec21064407826904d6244c9d881bf036e568c2ab89d32a621434a7d89a89a07276c4718439139210fc4eb81db1a06244c69589e31d9e34d643087a71a0b144c1d383a91a0934ae4ed876d0536254c21c89c9087e0e8c1d386190836140429089d3139a05849c04d1b8232589a682c821135235fc4e983711a4d340e4ed8ce3853602ec4a94cd9874a0ea409284d5096d1c1e1af8706999f0e8c1d283e09913074c0f18912990b0e9c1d486e71a3531f62918906887318d421c4c6d93521b6c6bf89d296ef274c483891288730e941d380d708712dce1d183a915f12d069a7847f218d2be69a592fd08fa4d5a499c6290861241e0b695a2919f238c4a9828d12e121ce48c8835939a1f0405d829712a9203ea9287eb81765d2a3e6c7410aad1f0605888ea8f6717a420d474d9336362c501470985c2441a313cf432832040c9e046078db637ec3af867710965ba2302c4d31069175e18d955e8b9b4e34ad043b5876a29b22c5c1df275d14c61a9962889eb49dc8b082d3257113ce8a3925b05b2426a259c29d1729118e843913505ca4b5a215c42b05c22162215c42b207e0b2c814442b85920b8c887439f95f25cc20d3d771088d049e28981d7297100464a18933052624da002c005024e0f6400887790ca61d3c36785a10bae0e94306805718e6189c0d396ed0b11069e2c3868c80230014215839f000a10ac1ec812700ae0044ad08d5b1a6a1c2c2d08b730ee60e94040940108c61814a218d9b034d12863d98bc28857004409385310856118ca00800507b2015c03d82692b42356c14184a11a09118e2318942885700141ec80cb01be340c143842b0e9e12863a085a10d9d0ed614b8b94824f00140938611076910d649b88cf052224ca1dac12700ae00e40408011000a0f641d280c70ca61cfc3a187751e26340cb1282832c1656940df81b7038a56fc61781691b0e5adc6638ce3066657cc18f412781025004008812707b20014040805700720ed45dd8a6f07ae09a452e824f12860e94ad0962505020a0c6828ba1005206dc0e6874f0b6a162c21e940f19b10ed60f38a5d280217e413487410505049e31c8011000a12841da84b308c610d413480572b420f641d282810506033caa181271a9910d618f86390966004425083b5049e0f5c21a86491702495cb37911e8967004431c84a1076a001406f86170855128631c853088c724dc14e88ce886b18e4ba9800507ae0f645c08c7d222e493c93985932c1e120c35792712c3e49da215d5a107b2015c1d280772dc655f40658239050e00a43a78cdf2a850ed6a0080c718d90e7e30c83bc856316843a640a1a18a40dc167905880230014050826901420e9402b801103e601ec01485bd2d1600141ec94c109ea529c23186170c0e1622050d38d01420c6c0a3814128220e9402b801103e601ec01485bd16ee507cb4580812c3a0014a0080c70ca60a7ca6181bf073e331c00880812b7d0a7e13c954b1dcd02862de8b77271a02040f98005074a028464283070bb65c9c39f86a30b12) (q (ReplayFast.packedGroup 6 0x140c47788db0d2a1524438885f118210ec51c88e68a93187c31088e70872235a060c1650dc214d41c481ef13b6076c220888910be03043498d190a91030606081ee8a9321c430f862113be27a2060c53513c6276c444886b10be076c1d283a90a92181c4388691097a04643d780c1018617c2303c61f0c4217c64cb843912d915264ed888910be1a54438861f0c42233c1d283a7075228e44b941ef83de290c2f889890a920a5447e45498be226240f78a430b0a15cc2c0857b051e15222f8c1ef148616142b985810af6043414e88fd0532152605996ee83df17c451d8a11074e0ea42a48d7f190a270452486dd0ec6181c291892703ae0d7c0af81ee8c0f17c451d8549190a29243b183a9074e35fc4e089db0746241c49381d706be1eccab245498bda27ec2f88a3b1422276c1d183a7145e140c2a4873b14921d8c36d841b0bd2181c45688672906396449380b111f9181e2f88a3b0ec6181c508473b8e76152651785850ae62884296868b124e05842f88a3b03ae284428185ed13f6276c4c9810f02fe1e943d3884b10c2520c2a4872d080621e420f8964944317c42c285730d0a292429780b1075217c451d85ed13f623f421e8a21266e19f45084a218bda27ec2f88a3b087a06642f689fb14220e8c1d283a71442120423f92de944328441d18a09a16a11f4847496587460e94851847d2115254e1d283a707524294855841f213d17c62ac8d030a4e28245248d9912ca0dcc6cd810d13120e3468185271492147451786db0a6a356c50485011486254c50883a512ca17c4ada88ad114a1fb44388dfb0d2259345104d9b9486366414c89649b3302cc47e8a43053a0072681ca4307460e9c00e841b1b2a340c14e88fc9b2b008c00b94eb2a2a186405e4d9391f610c26c8c1dd062a52126c3c7691b211f2e3b48d9110c21e9c0eb850702c21f2c16a817e9ae70d9418a87f89a2b0e9c1d488712c261b6c68a49399272567a6aec73f29e524361d283a90d261a544864d5b8ec21d7c5214d538a6e14d450b4d0381665d2a5dcc0c30182340a4cbc3a50752265c6c589ec91b70e941d488da92f335fc4e248218ed2276c1d283a90d762ee434a882092db0e941d4896d1b1625e23cdc3a507521a4c34a879a9a9b58cc4304d4988ea4bd26a3c46f212134d614396369a57248c66989ba84030804244847124fd085618e82149a370e1c1c6810d130134565148d7f1375341630f86211a0727d421c898093c70a7414a89e298db14b44914bd386ca0072504c529124d278e086897893bf10e44ba49db897e26924ebc9b51afe285a4e9c6db0eca1c124e7c1c30eb527360868974939305ac1a0445d8a6e14d422e49a985c20b7c86249a587460e941ee4993804e005c08b4971872a00724b4c02f0b32381a4a9c6210c3e27ec21c898892270e8c1d383a925c211f499248e3a7ce0eca467c29d021916ce2d996229163431423f934c904326946c58a24818b0e8c1d3950710420314306888f8a5a106a062c29712d1007600e80c50fca0e8c2bd808105ed1f961d283a729a103163f280c513c6005c011888f0a5a541c05e488f818a278c39dc60d07460e9c20d4675897e5ca2062c0c51226043433a873a8fcb238c0868971052a276a39dc0bb119d19d606280b11225181e33e87008bdb0e941d38932818b31b40868971071a19d44ef85ed0ebe282444789d71352272445887e52a5a254c06281d30166238a062c9a90cea277c3af8c6d141204344b8838d0bda223c4eb89c911621f9476a82a70e76057c06283a707521ebc08c8d03139e04744c9860713a6147427b87472a0a0c2c18b94a28c0f04344b8838d0cea277c2f6875f18da282444789d713921cec4d4815f018a1ebc3038d03064205e437a850d17a5181e44789d71a06273c4d4835f0cea277c6a389d30a1a181c4e649c98a6a14e44e98d47139126a644789d71352273c5bbc12516ed26a633a89df0ebe28240868971071a17b41d483a7135235fc4e996e11399340e08c8b7698db0e9c1d486dd18d9223e504867513be1d7c2f6810d12e20e341d383a90a66075c289888f0a96217c43388752c2631b2504c10d12e20e941d3861d0c4610c44e4488f898a33644e740c5821a25c41d283a70182031447194d1139119d6b9d89d703ae1d8c1d383a9139a19d46bf89a902be0d7c36e81ee8ceb2734b9d89d713a61cbc33a89ce8e5f144c0eb8763098237ecaac854a821b2824447891307520e9c6818d7f13a605844f186db021a275c3b1837103ae07bc4e6410d821a1cbc0598d048e5f18ac3974d059412223c1c28953074e244c4f18371087227242b98581074a3412681ca09021a223c48989e306e210e44e48573004616041d283a70702340c4a9824b299e34164ed861b0be2227e95192ad0b63107c95b43eb87d616c4495488f911e04341d183a50c3218344a9889f01060f82447c10d2a2a27344eb8a091226144468181d7087227241d183a7083614844e98d051a4e1e9c43088b713be5e044ed843b111d34164a98a0906da244a681c0b302192826058810c90b3282442c4ce385fe0862644ccd914492dde1d283a909a212da486c99f1b16286a46dc8db1b1623ba460c7690a8e131466c88ee9037144428188cd120e23ca3edc7db14761db452147db8ece1da451b47cd8afa267a2d8c5b1147d) (ReplayFast.packedGroup 6 0xe941d4850f263e4d4420f85310a8f1ebc22689f08a5302c405d880f12025d2c51f843d0bda27fa273d777095616142b9868509ce14a408583a913b64d341d18547202a052c29582d922d5151e1d283a92632013420c93550b2e038c9b245298b0a15cc34283a909ce066485e44e78a4614a425583310b0a15cc342847f09ce1e94226879a89cf0e9420f81992145108621084e7089a322400189db0ebe5da445688a510ce21c4486949f003912ae25585470a465ddc2c285730d0a0e8c1d492fb0956151c1d383a525be1e9422685290f371e6c2f687ae8f371e6c3d7ccd913d91e6e1d283a707521f9451c88ef0f36286a3d2c3a5074e0ea44f885290fca17b451c8a2911e61e6e220972a8a8f12ac19885850ae61a141d183a5074e0ea44839777260e4b7c97d84e113e214c62f687ea89570cc42c285730d0a07bc1d183a5074e0ea425585310a8e1e6c33b892b17ba142c97a92dd089a107c5128a3913fd1e6e1d183a9260e4bec27089210a2a2f722a3c5850ae61a1404b81ef074627144dc86770a124c1a298c5850ae61a1404b81ef07460e941d383a91afe377c4e289ad0cee4b7a255c5850ae61a1404b81ef13b60e8c1d383a909564bec9798677138a35fc29844ab8b0a15cc342809707460e941d383a909564b7c2a3852f1afe26b44dd874d8fca17b42f8c8df088226fa2a3c5850ae61a1425589db0746136c98044ab812e07bc1d383a90cee27146bf8a330a5e11343cd43318b0a15cc34283a3074e0cc4bbb92e6866316142b98685074e5ddc25583a9265211dc198847f2152066c95789db265605144b8926a895716142b9868513b612ac2f8848f0a8e244a2f8c4ab0b0a15cc34289db074e0ea4994932b08ee151e198853189b614ba255c5850ae61a1404b81ef13b60e8c1d283a7075235fc4e2867726524cac23f90a906bf050c1f0433187460e9c1d492e3264e11f499743238ed2151a062c585004e0ae4ae54097812e0c8c3d2874d03de031448c86770b0a15cc04b86850642009c1d180170752045c1ac85f086471d3406281ef0646248c48c84f100390c8e3a6835f120e0c8c5058a290a1212aa191c35f120e1d340f78323140e1414198857d13350c8e48381ef0e9a16142b980970d0a0c8401380230b020e8c1d486770a1e13c4a3e8331021a0af4126923323d20c8c0cb92d086bf14042918cd906bd13c636e81dd0a6112ae3a681ef06621f321afc3310e9a07bc4ed835f0956286c4868a29133e11162a48211088912ae3a681ef06620d7c3d7857d13390d7e6a981ef0e9a1d7c36e838913b603045058a071406266c310816513d212ac3fa88750c4625d4086835306bd0cc60f7874d0ebe1b741c489db074a0ea46c58d530fb603045058a071406059431089e909561fa43fa88750c4625d408683530ff20cc4186893b045254a2255c86710821fb42a5854709e2068c20f84aa8c43276c21c87e50bda25d44758a0f11121884a3247db874a0ea46c58d5303de1d343af86dd0b0a15cc04b868507120e9c33b87db143624345148445089a1fb4994931910ea108c68289f50bda28da3edc74d03de19dc1d283a91b160bac3af86dd0f5e285c0b287db06ba58a438281dd114a04343f1951f12d91f6e05d89568f5f354c3a681ef06b23dbc34986770ebe1b74b14870503b6077445288f3021a584c3f2897d0c4627c23d2c529101d1d3604b80c5125631f404b80c512561d340f18a3e8e9b025c51981ef142a3dbc644435f86261fe2062c09703de276c0628a1506be1cec51f876903ae1d323cdcb7714491cee26d89a486bf0e9c1d485010a161444519835f147d03160bc83a70752031428081270a1a1454503835fab4613dc0d9873d0aad03161af81ef0ebe1b7404b89db018a0304bbb87051156226435d863f862a0072062c5850ae6025c34281ef06be19dc0bc832107460ea406285f1870251e2062c1791325025e6428096818307bc1d283a90e75025e04b83a3074e149c6ca841a812f07bc06085f11452025c4ac80b30dea007406288f2812f1da44ed83a3074e183431f88f30162106c490850102be0d6c04b463f852e0434146897c8be303040f785f1121a183437085350eea0c841c483a3074e106c280852d003a1dac69587a529da21c22f8c60d064207bc4ed80230b021da42f8863f1232361c28388610f4e577ca658cd306962554086824d04d918fe30683a3074e223a2f8c60d07460e9c44781ef1ede17c466c891c8be3140c0f789db03ae18fc6c340c183de03045078a37145a3dbc66c8a1e818303042f8474da90618fe43087a72df917c600e829d053223cc059895881831f6c1c481ef074a0ea429a86e1018224345058d0510ea1fb431f899f1b16286c22684030be118fe29a87db1a0a07bc48688751082282c4ed85490c0f336450d45f198da248c2c285730b020e8c2bd83a70162106c47b8619053625722a4c44d2d5903063ed81ef13b603042a487e50be2187c31089e912e63dbc281810d132e0c4ca4f88630c7e3c322f8c7db03de0e941d485f10c0e1cee34986950e99181e1c489db1aaa21ca2f8c7db018215242f8843b0dc214d41c481ef13b6140c2a3885f10c221c43d380b10f36075cb7e45f18fca0e240f789db13d23dbc4cb86951aaa02c448a45498dc214d41c481ef074a0e9c1d488eb1ede)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ea43f987dd089e0dac0f981610a1a1b6c21c9449030213bc4c382d1089620f462a896b2b3a25da227c96f03e60c541878987107a25aa201c96f130602cc20144398a1a274a211c96f06ca07dc0f988a1061a0c3ca43896a884307dc0fa83751391100e14e88d4875b07d41d4c61904d9049e0bb8126874f0ab41a443a5868a0d042f1945e87471b04363875a87332ebc227435f8b5e164c2e243318e9e1d043674323a34e22ec33a88b083df122423992f4835f1214241846f25f5068e28585150a2234320bfc1d703aa074c55b412783ee07d43798348821b2ea466a8a6681c31de436740c59f863f9a060c6970a91005e00b84df1349025e3bc86d0804f1a7c011c77b09b21b5200ec7630a95005e00b83a3074a02041f040178182321439d809703de276c0118581074a0e9c1d480170a5a02ec41a801d117e26ec4dc88df0346092c3b4850303b63364993931723ca22dc4da85d510c6217c349883f109612a40d484ef0dbe05fa00ec017018202ec39d85850ae6008c2c0857b2a920924086801d11ee0a5c4ae401d8182005c29680bb003a08d4011858101825524124816b06f21ba41c7883513b616142b981df018a067c091868b27b22dcc3928279028a357200ec0c1002e14b405d80230b025524124810d106a321440d8503052e256200bc0c1190a1cec00b801d140e24642838a0a803b0074281851112410076491850b1451005e0608c850e7607bc4ed8127035e0c8c68d890d11ee248c5148bb90c0e05840e98535002e267c2a4811d01c1005e39d8017062e250200bc01d03de161401385730746005c1d4868b022e0c54295432393b61da445b948303b623320d7c73b03de276c50389191b0e282a093c73b03de276c09389190646282a093c1af024e0304642844d124207bc39d80c1190a28a44ed8323a98a00720d7c09719b210e45018cd911de24740b0810f0e76181c0ed9408834703046428097136226e42268cd9136905fe33d8899107607bc4ed8399035d049e0f7812710c63364501891d0cf605fc501412790be212c4318899107620fc0608c850e7607bc4ed83990d26129c0938a0b1192248c51488b90806174c39686df034606be35b849b092e16b42c8803528fd068e39d8a0b0cf607ba093c1ef018232140938a07124219ec0608c85140e218c0bfc83b13b65b32093c127035e218c4ed883f03de1a4c25481a9066212543b481a3023221843d3889907460e944d2817f10720d7c191417f83de1ac41d4817f028642ea0bfc30d004e005c08b83a5074e254c0a681b7086605fc48a433183de276c41d83a307524bcc24c810b25ee0c8e33983a3074a0ea435883e1029614aa0d7c85f1096276c431883f03de1a4c25481a909de1b7c27685d3094e22641d183a911d624640d792e9088210f450785ed13d106be46181ef0ed21a4c4ed83990b360eb43fd886d0b5a1f2c35f412790be212c4ed8863107e07bc34984a9035213bc36f84ed0ba61da4253889907321adc2d68127118606bc2c88330835f16142b983a307521a2c97d412793b607bc349886311321da441f84a70d6e16b442f884b095206a427786df09da174c41d83990936125c01a859107621fec436810f1179030606083230e7628fa060c73b084203040f786770ebe0c8c0d78539024e16142b98685012e0e941d383a91376346c4868d7f14525da498988a51a2a108c9914421874e0e8c21085010f6510865e9873b084110e61d383a913ad108606081ef0cee1d7c19181af0a72025c4ed83a7075226ec68d890d1afe28a436d87051156229444c8d1512c2188c4c0831502190c8e4ed81ef024e0304210850f064621ac3fb8d7300391086bbb80c1024e025c0f789db074e0ea44e28d7f1466140c1918863113218fc41043eb889a12a40d494bc835f030409385850ae61a144ed83a3075206bc9789337267a11fc2948a08835f03040f7867713fe10e43f285ed131a240414a8a468183025c0f783a7075203044d88a151afe1d7c50385350db606bc1f589e90c421cec50543eb8e7606bc50a83a9074e025c4d88d7f140e1b6c29a81ef0ebe030409389db14161414191885f10d61fdc438862312ea35cc086433190da159a0d7c387071a2732093c09703de276c1d383a90006049c06089b1142a35fc3af8a070db61cec505833113d210f40d788eb123202ccaef837312a90cc621c8621071a25d20d7c43d0f81049e39d84ab09ce11fc1f5812708420cc42c285730d0a025c4ed83a3074a0e9c1d4852f1afe26ec3a689ad083e06bc1af90a289cf0fac0938421066216142b98685012e0e941d383a92632107c273852f1afe26ec4d685ed29a217c2273c3eb0b0a15cc342853087d710840f7867707520e9c04b89c51afe049c29783310b0a15cc34289db07460e941f5841f09b606ba1f5c3a5074e27fc6658430824f5ddc21084ab0b0a15cc34284e7024e0ea42a39350824f025c1d383a907d6049c4bc4547895616142b9868508ee0e8c1d4947d13b62dcc294c143199d139e2c285730d0a276c294853108ee139a298c9db0752136c9a645298b0a15cc34289db091e139e26d8b728843139c40784e70a525ddc48383310b0a15cc34281ef07460e941d383a90a62346c514841b0a125d442f493511436108451c85468a63139c2949777120e0cc42c285730d0a) (ReplayFast.packedGroup 6 0x4405f835d2c0209dc1158325121d09de2ba85830022093c30d835303ea09da1aec2f102ca0c841ae89110a2627521aec01106b30a2c05f42f1816200440c0c0bf05160a344704165824e004405f81650516269a0b2c353002202fc0fa822b239e059420c91d282cb07d40088353017e08ac12f90e8824f004405f828b03ea0d4c00881f3024e05941a9801103ea060413bd41b21d1060613880be824f07dc0fa834102d62444190812713a214340c08991036605641a1873d0db20d4c05f838d03e610642ab9203239e46744ea82f104ee1d8c9de43538642004412781f703ea0da41b9835d13922442190c011017e0a2c4f04289869a0c3c39c401183ee07d4144835912ce0044190836b068205ac482401180220ea418e85870aea1a1c1c18352875339c40084359851200441ac8e70871302fc0f981f507110d662c3857506b202ec494836307060d4c18e868686a702fc0f981f506a50d6605d835887070d4405f81f303ea0ea21acc30d06ca0d641a881f504da02fc0f9838307530b3c1c4d0e904e243521c1c92f0fe222443b285e907061c0a1acc365063a02fc2c3857503e607d4343835912490e0e0fb81f50db21b741a180b30c22237414e89bc851300441448e71063a278405f85870aea07cc0fa89dd0d0e0d6633c8353a34609c48ea4351817e07dc0f981f5237609c48c2432980063ab2144c951051225444f0842106e22442190c3c112a1004605f801112590a2605d8e988023004405f826f086a02bc48140118642252400882890652057c1a889a686530c840bc8e991292004414481f306521fa44568351134e275436e8ed50ec6075c289870505a256cc33c8991107a27721a8c1f50eca07541368935127e17a4af34329864205e474c894900221ea49b9893e8023156405f826f00210c9628a89ae864325240fb81f5068205ac190832506ca2442192c37106430a240fb81f5068205ac0938937127a240c3b281d5092d0a2649680be830307dc0f981f506860d043a3967882cb460486a82592341046e0929788820340f4161910c817f060408080bf2dc6100c252843d093623e205fc1010302046c0fb81f303ea5b8cb05942905021d3c30e874911f202fc0df84e906921db44708165053223420b2c8e103ba237446c853302ca0a2419088ff061e533428788e886430dec465830f299a14444744289871607dc0f981f523fa4734192919682cb02ec1a8411b830207cc0fa832102360d2c144960b285227644d3816504da0d6430c89e082370c8449b81810642582c3a784e913220604b0581f303ea50a4190810113b207dc3a48281037e0d244d3876d06a639c4154816523fa462c8df830d071602fc30e81db0a660c744ee87e102360ca44f087df06f63f444888e130a22272a1a9c383138d0c860808181094e0a7419081f5094a126c4a1842706960d4c1c483a91489109e06181db03e607d4b0582810e9e18743a481bf038a13a44d08427061a5862213c771070e1fe4a66953b0fea140425f88230852109c1dd83e9097613f450e8a2b0d2e047453444a783020a740fb81f303ea582ca1482810e9247b44de44a5870607cc0fa942913f104060808181093628d4b7188f5053a2752192c325064e0bbc1789444893707cc0fa94288933131cb49444faed60df2201c10103020e0c227840311e9113e08081810706110421f89f2888b440c88b82c320650d4647088dd06a2232a201c43b11c90f061a9894e869f0d3c4828351129d0d3e1a78367121d0d764a889e106ba269a1c4c95f13b20d3c4de428983ee07d41a08343037e1d24144438381ae18d414441018302582c3a0948d0302582c0f981f5050206dc3a081010aad059614d812a82030604b71960b03e656840fa9429050206dc3a784e903ee06fc3a483490e82008400a85010bf212fca74851d099e111422780bd0832093c136834b02ca280451189b3118a246c0808a1c82cb0604b0581f303ea50a4140874f09d207dc0df8749069218740b289b70806243a0b2c24f0a720604b0581f303ea50a414080bf0e9e13a430e838902ca24a452289a31462074c0af83c10d2e04743708645288905961c485390302582c3a784e903ea07cc14080bf0c3a50a436e8383140a283448b899902ca1d840e9959487070604b05874f09d207cc0fa94290706231c48f8a2b0203074c080438391660e0c0b2885312161eacb01444f91fe236446e88f111d20e0c476444593fa26544f389eb13560e0c4f74403931e26bc4de89c307161a5c3b096e08783074c2018a13078228c2201c15f0712074c29c86dd0ec21c1c45688a5104606c443884a51a850e0e34b844483031264201849b089e06040938382889f100c00a8021093602f425584a712de54544bf877109521e9c3f8844f072d12a620180150042126c05e951512fe242424c84a7095112ae4b781dd03aa25fc0f189088303262c4bd849b03022422254cd2712f6049c1be4499894e100c4a581f5093212a4128941a895307d452091348933129c201894b12de126414c8982894f100c4a5836112dd126624c89090937100c4a5896f01620a5c46a44998806252c01081f5002a05e405e84190c1a58044c5897f0a2644c412891ce892f07d413685e90e55100ea83840288474b4489882cf240506064b781d508461fc444887f50fda)) (q (ReplayFast.packedGroup 6 0x173c20f858d008e18b2213c07300510bd617a86e10a12109c3aa853b016202ec5418c2717ee0a7466d8c228ef7065c1cb46e1884e14ec29e80bb1835109e17a83970a7a143c28186e1084e32bc1bd8bf48dc314fc29e8d0106f6304a213c2f509821dc42818397069614f4213837b0dc2307c33d831512711b8629e854118021d54370953b08763074306866c8dc314f40e48751061a0c3c5ed8b612ba22f34148808509be513c540442785ea140c287853d0176308217ac53d05ea02ec60442f58ef60bd405d8c1085eb14ec1cb877b0f4a0d2c0e6853f06f20dec5f28c0717e21b840ee877105ea2f640588a7d053a0a446068bcb084e2d723d2cc0b06f633d23bdc53b0a0a02ec60547399cd2127c72d43978a7a02ec1cb87390ef61e6c608850518111e6e287850318411dee1cb877b0e723abc3cd850f0a0614f41b08cae8f370e5c3bd87391d5e1e6c2828361193d1e6e29e836f19dd1ce63bd80bb0f361e9439c8eae8f57138467447a58a7614fc29e8c15183611346054739872e1e6c1b787388f371dec28081bb0386067c74a8f3a8ef70e5c28081bb0386067c74a810b017602c429d86970ef63acc3d2879b18160dbc67a47a58a7614f460d836f1a191e6e29d85410a123374574843f1a222b7420b8ed9091e35ac7b5477b81620e5c34b853b0a7e14f42a0877b19a23e3c664477b872e070c28080b10d2e1ce40dd80a7033e14ec29e879b19d22b3c27086eb0f4a10443bd86f90dfa3b0a3d2c53b0176302c1b78eaa8f371a5c39c810b0a7614f4284847908ee2b7c21f8d0915ba105c6b58ef28ef714043aa853d0a821044202866d1a52554a39cc53b0a7e14f46838d0d089a33d234bc5410d2e140c2828cc5087a2b5234bc53d0a821a5c21e8d3a8d2f2b342878ae2872f070c28081bb033e1d2c3a187390e4d0bd634b830f05520bd41cb476d9d56397c0cb82cd1b011d866e384e11ba11d366ea8ac11abd1cee79184e11eb91ae629f853d1d2a3c1cba386b88e731d2c3a1810b1ad6387a396c2cf1b611cae7b582e51ba11c963928d4f1b3d1c964378b868417012c026820a8e27163c2c98dec87d722b43f688ab107e0faa383d02105ca51b2381c6010c1612aa375c43d087e33c225bc265032a17f225ad5c9107a4e1a094c4b5025212da372d3f31afd1b8e31486528dbf0b9482641819df200bc0c087bc8da31104a424277a17e4da484a41818f2e01a2093c1272a0e09da093c12703022342093c0bf051a049a363c4e7029d1b0602f8dfe8493137c72e409d813a179412442d1a26e0b4487f46bf81aa00a2342c1db2c511a0621f969c8ceb164c0178645809a038ca288d3e8c7f097cb3744b5896a38cc35082b88c5b58ec1e14623abf6103c6bf45f18e9e1d0436845c98cc612b42de8061294e5d1c0ba85f08b671f142d945c78b92156c2e34621805a01a22dac5b52ead13ae4098e3c81cb5b1c10884ea802f005c0724615802e1a02307c0172b49181e00b8b1c8bf3005c38945f1802e28622f6c0170dd505d600b8174834b005c0d245e3802e5d522e9c0172a99162600b86e28b0b005c30a4169802e05a22c1c0172a15160600b97848af7005cb824575802e5afa2b9c0170c59159e00b93da8aaf005ca90454b802e4fea2a4c0172885151e00b95688a63005ca44452b802e4f92294c0172841143600b93f089df005c37244e9802e4e4a273c017272104b600b812c8053005c01444ab802e16221e5c3cb295112a600b83931c3a5034adf44a7802e01dc64344a58df2157224dc67d0a1e1c1224bc69d09a639720e0c1c1139d10e61b5843883df12140f7442b869610aa177c25905dd10d673a80108457161c11543a782de0e9a214c77114ed109e315884c8843136c42344038dce5b4a1e0c0031b050eb60018ed28753000c6a0438d80063d2a1c5c0031e890e260018e628707000c746435d800638da1acc0031b950d4e0018f5086a3000c78c434f80063ce2193c0031ead0c960018efc8643000c79f4303802e09bc05f94a485e31434b6142ef8b32430213ac38b0fbd09ce3b493d084571a8c9d34165891a5c82010c34d27ed0056a6096aa802307d401080bf002200541158164802b005405d827304ea234213bc0bf04ee0a4414a89d884ef58f405f401183ee07d4008948b017e09cc46e8277051a253a139c0b10029008600a80b10041046606687c6804300841a6802103ee07d4008948b017e0a4446e4021802a07dc0fa80112916269c1aa80bb12a1005613b8021002a02f408c95150021046608c80110c325c7408cc11904e6094c128838884e702fc08c827303ee07d4008948b03e6253c4ad853304ea23444a8892d069e1dc41a8832700fe087c18b831d129a1f844b14275817e049e14889508233046405f8277125904660938011017e07d408c895b13aa09b430782931469046609383210166049c17883210a6607dc0fa8011291602fc1c681f312a224141a781dd0ee2057c8c091bb04ea04640d887f5072e0c34b79411983ee07cc08c82ef129a0c5c1814321817e09dc4a8829111a10bc609381f703ea0044a45894f04ef0eb4008412783ee07d4008948b024e0d644d3412783ea049c1ad8165a1d2004405f828b051e097c4ec860d23a5049e05f828b1221004601080150022093c17880bd05e2059428081270642) (q (ReplayFast.packedGroup 6 0x8d474e8dd108ea1c740238f4d01ba36f42b68579006a16441d986870ffa1ab43c285c483e30a9c316856b038608d478182c503e21cb474f41f1854e07c416781c3046a1e34781877a8f1b070c20c82348ef702240238f9304be050435c8ef92a7a595a0f8ce9503e2374432e874d038608d47818ded01121c4c3bd81411a451d36162874c8ef7070c11a8e951ba20e8402386af0b8a21dc43f886d100609cc7aa8f631bcd18b63b6862d1b6d1db61628e830e9735d40a28eb7038608d474a8eb302f61054751847102820ebc69943978a7614fc1cb839907370e6c5de473b838608d4a17868b0cca3942162c73b058a1d2a3b0c0fb0386588411a473b82f61cec186851b038608d43a587558e3a14ec29e819d0a5d1d2e3a58ded05ba357a3a5c2d905b6367a39dc30d0ea207240fd83090e760b1616281c3046a1d2c16d88b51cfd1d2e0e18235116a36b239dc30d038608d49c38f031ace36b415f8db68a37146c39d8d6f05a635d239dc2d905be3a0a28dcdb10a36357a162c2c5058237b2395c49f0d2e20345c246eb816202eca8e46e184be25a2316c62d1d8a0b1c73f46b99ab20b3c6964697893e4fba32dc2592cdd18b616782e11ca10bd629e853f0e4a3a143958d8884af196432d82571ba109ce2e785d11b8e3d3c6d442579e0e36b20e1c25705ea05eca8b81c284af02140e1c1c304e614ec29e825689cb1bac65f43978a7614fc1cc8baa84eb2ce459a84c51679095e57b8ba70a0e2e920e1c2f504ea095c237847b038609cc3168e9d0a7614f4044856b0086045c56e801f072e3ddc2058f410e7619045a48d08872f05ec0fd87510392169425a830b0a7a15041ed814507aa137c112868b0afe10141cb83f505da3a2c747841f1d110fd672f8e65083e396a1cbc53f0a7a2dec2268b7c84eb095c23b846f08f60bd40e487511af63b740a28e8702f607ec6de8309270e0b0472b425785ea3a7412b8ed90922120c6c48f5d02863514044817b2c5e39b212bc2f51d3a09d413982570e863624021811701f639a41cb8f5d0eaa14ec3a885411e760fd404081410112336c36a8f2d1d210fd617a8e9d04e6095c0e18d890b4a010c08b80fb1cd20e5c7ae8f3b0a8a006c7b381c90a7614fc0dd854102aa0fd47808add07a602242bc86410d160c745dd43f587760f921cbcd89028a3a441608dd084af0bd4139862d1d3a1e3479d840b1e3e107c1ea8f0083870bd474e83970386105c76c41c385ea3a741cb8273092236249b5827505ea1c6c74e83970922362430c8dd11d66180c139874b0a76070c29e801f01f60d141258b211c72140c2888257161d0e5e23d8d6b05eb1d0c3a5850104ea1c8420882f484eb09cc1cb8275167d0e5e29d853d03460e5c281850916a10e5e29e853b03462d2c2878b4685eb09cc17a839709ca0fd4316c62d0a161a5a272cf3508f2139234bc53b0a7a1504597851119a10fd620f83f508f211bc23b8f151ef20f5477944e59e3e3a5427243f587ea121424784e51d2a3d7478083d51db10fd67b583f51e2918b629d853d0a822cc42818b2e872f0e5c79d8e951eb21396249856a872f11e47ac42f584e614ec29e8275167e1864306839716760bd4585439784e609d459f860d0c3214ec29e83970a0e302417a8cea872f09cc13a8b3f0a7618346788619181614f417ac299164d09d6139853b0a7a09d459b8b3884eb14ec29e944684e709cc13a82f51e6a1ebc1728dc685eb09d413987af05ea10441cb850104ea1d0c3a584110e4213940588dcd0d2e18b21cbc2e5174609647c9427584e61ebc74e827508f6124478f840b1db109d61cb8273069609d4208871b1a96371c332876c84eb0e5c3d780b105ea150413a862d0f4a1ae43e0825f1ea62ac421e8c8a8d7309cc3d78dc71bce586c205856f0afe36f434580350b2e1ab41d987fd01121e1402385c48c5b02c417a853b0f6509d61cb827305ea093c1a586f50faa586c6e38f3104b238d4b2c876c84e709cc35c827504e618b41f480b10a7a15043b08cbd159a10f46e6427584e618b43d7853b0a7a33a427082750d721caa316c7af08f62064272c7af0c5a1eb213ac27307d23a743b042738f5e1dec058853b0a7e14f413a848704e6143c2848cfb15be2ed46548b1f042a342a139c7af04ea121c23d80b105ea0e5c29d82730dc232d41a581c90a7614fc3a8853d06f231dc6548ca305b20b349fc8b950fce20fc06084e518c51b86243847b039214ec29f87510a7a0a5c5748ad906f20b645558a6d1b862a84272c317060e3a1474842738f5e09d4243847b0ef602c41cb834b0a7e14f42a0850304e62b5c56182d9156a1fe4535953b0fe6107c41f82152d8e2b82139c50305ea14f42a08273052e323a139c2f5087a0a5c28187af08f6124c29f853d05b232845c98273195a0c743e2427581620bd43d286e10f5e02c417a83970a76138427287b30f8214fc2a08c9519162ac417282d9059a076c061843d04ea2e3ca428c5f193a0c643e2ce9f1d3a3a423e0c34b05b20b343fc87ef0fc64fe414b8ad506f22a9a370c0b105ea14ec37087b3959e0a5c64c46e181620bd429e85050dc11ebe3bd856a8f4b14f4370cacd052e325a316c77b0a7e14f42b5849308f612447b58ef31e0e11941fa840b082e0f6c73f86571e2a3cd47ac8f931ab207c41ce804d0112) (ReplayFast.packedGroup 6 0x1d0e27393dc84870ab412180288e770c44631473982ea13ea396c23d0bcd13de2f684f68dfb1bfc37e93488e4b456499e82cf24451c4e172907e8d830b9496545e18bc2101235cd27124821bfc93a4687a2be456c37f912a8cdf05cc014466981420b94166922e8cb7196c16c82c120a9196e83582cd23e119563c285c68c7706dca86462d8722048c06e46219cde0d0a2f7c31b0d3e171626f8e0e804f0c7401345b583ca032c06e42d190b20b44816458b847e05cca9793b08ad71ddc29385548ad3017402c80dc8ac7041c3378d8e8a97163c9cb4541a26a4a8c9698415259e150443f882d256e102c9bd8545255a151e20f84428a8316b43d892b68a7b0f6496483d725324b4c29e8e43210d14fe04880391d7e004416c908700a600a407d82c1240d014e029806f00a2073229ec53d0a76468229ec48b226a167c01a83b30ffa1e142d785c326f64ada29dd135043a0b3490382f9271a4a8c02a82190b7615e410991351d7e0b3416c92072496228c15b93f31b1e052c0a384bb258205bc964849f01ba09e413691d304a22d7a294c2670a37062406e406d897601b4a9c44e3861e1fe2254c4a909c642f4247909089c711dc23c909a89535b5c864400d801a1b02236c00d0b690e8e00683a288b70034bbc4459801a12a214fc00d053d0fd6006858a802f003400b43c3801a374a1d7c00d0c750e6e00696d082d300340b44397801a138a17ac00d2edd0b16006937084e70034bc14267801a38ea12bc00d279508d60068668846300349d7422f801a152a116c00d2b01082e006854683fb0034a2d41f1801a503a0e7c00d2815073600693d883930034a2e41c3801a3d7a0ddc00d0a5105ee00693be8223003432a40f3801a4ee2078c00d0eb5037600681ce815f0e6c5d540ab801a02ac04f84e7015e077c1c980cb039e162c2e982052d31022620f804d105e111a043c6470dc101a62b4856307e600241e1406586d65332027c441173d01263db87852ca9011e2bc868a801b07c4024814501ba0bd40068d5f01e637b4240825700d20e8439280490a7a150403283db022202246de8dcd1b46011c38980351e3607b402787fb0f0221b43c180870b963dcc2028dc680cb00346af80dd05ea37b42408069038608d4691804d005a01943c787990f0620147338dbd080e02246e68d2f1b8d019603280e31b99003600682e50ad500360e18235082a03740bd808900d2367c162947b1e361fec40287990ffa1e140dd8d5927321e0c01982f501e607ac1d087251b4a0444078800d1ee6013c71e8ba3045a1e020ddc78300d2167c06e8d9f006636fc078406980920b1406e853f0a8201a40e494a707b20034044856b0376011c38982e500660f540bd947b1a4222a2034c0dd05ea0e8402480691bda095c6e0822f1abe0f6424080f30112348c389820b005a07343fd88a907aa36f20e6c1ed0f02021c02381ed273221b43c08df304e608c41378de704ce36a20e4c0dd1afa0b9478a41bb81ba35641728d1e82f7037477982e51af503c60bd8d848093070c11a81c9037607f40a7839708da22d40e681fd058a03740788e7f1b5a39a435c8e57009211cc1d7439780d2070c11a81c9037607f40a7819b039a0b1406e80f10a7e15041dd8397080e010c08b80fb1cfe39a439c83f508e632ea1cbc3bb07c5073607881c3046a39ac0e688b51b1907f60f8814103fa15aa0bdc0dd02f507f604280dd0e861d443678397039b03747bc82e51ba905ee7ac82e51b99044603481f10eb207344a340dd80d2070c3aa823480d307c403480dd02220b7c22d41118f1a07f406e81f100d2052c1628eb30eda3adc761847508da3a8c12f8da481bb07c40fe806901e236b43328111058a05ec04481c3046a35442368de70b1a37440a58dd508ea011c6de8459006a0ecc06e87fd0ada1e14ae48dcd0d5a19042df44599ba237046f38dbd0d2e165c01a88e280d303c40e1823500d234cc6918d2d05be22d468f406988b207f40bd808903e203c40e1823500d2146c2b58145116a39aa28dc1fd058a07c407882df1d663adc365873b0b4a146c29d8ea280d302240fe820b058a07c40788dad1ba204446ea802d0d9657242d280691b7a14ee3cc847f100a22a222cc1fd03e214ec088810b08b114ee04481fd02f6011c0f880f10b261164085874b1ad614ec2e2887711024e643df8d9d1df20bac13185ee8a77082c0f880f10a7614fc1cc8317270e06041318e7a88b312fc22c41fd81e2070c11a81fd1bda39fc76282df116a367a184c4711b4907f60fe83088a3700bc6b1430981e239446db82e50ec235d20fec3090cb207c407882e105c636b46af846d1b7a166c23e80890e9a05043578d2303fa3d546f388010df63c5a236c1c3082a08d2184c2c51ba23dac1708eb2858b112c74e8e9505e907c616281f11d3e03c472581c3046a36c417288b51add07c616280f11c96070c11a81c90ea219940bd81fb06124e1c15b851b1b621c741998e27159616942d08e870cb63a6a078c2c501e20b2c16482c71bda36c4088c1c3046a3a742b5817b1ba205146ea84151b7a11c40a083af1a4503c615381f108da07c416682c51b6207c416680f102160a9c0e182350a7614f404487251aca3a7438e817b1022374423a872b0c5a348c016804b0c421e543d0811102f214ba316cdc10386)))) (q (q (ReplayFast.packedGroup 6 0x320440287991a620b9c7fc4067801616dc31586530e7a07f46178271278606fc1a28411036e093c048949d082e18e42ed825d04de182c20c94db0c1e088c0339193252e3fa42c98f3680cf00dc64088050f3216a47fb919f256a038c02580668b531e042d485af2de23f048cb919d232a466407184e114d5183e00880392b7e0e961d2860e8e27077c9d14373a49a0b9483142718b6e002c31586530e7a07f431c825d049e104420b93b5053e09c47fb92b5255600bc071808906e64a82138c59304e24a3c7f4802f0c8a0dcc94642718b2600dc3c085a90b5a1c4c94e82711fd51c4e03082f6853f09e40488c2f0726004401c8055005205bc1a280ff053e03ac1fa80bc8b6f002ca5685b685670acc25544e98e264ae2253c091185e09ec1c98011007203ac253816f053e13a407f9695258a5d022dbc1d10ab6088cad7455b882e074400583e10b7a01842088497a76a0bda1d2c0fb033d0b9e071806a855b151457242ab802256fc2ab8cc684e3038ca0b41fd84ba09440fe8417238e094412e800b298650a402c863923a253041d580370f0216a42d691c903fe0bda0fec00b0022093c0fe80df04875354abe815b018e5be42db8615128907fe042800483fb093ca00825d04a2002ca6081d105ce088c0308207092e0eac17b41d1849e0696042940081d3012c01880670f1e1e649cc880503fe156c449400b81d207f400581a5049e193caa7824326fe0744129826121f23ef48af809d28be024412291550afe0e9413880db05f21d44347914d207a00b404441d181d2090c9bf81fd0016193c0d2824f226a074412a90e9012209141d2875104e3088cb4642438016193cb2d41d1801607f412791331f6644d4895912701c609540e890e918fe0aaa074c00b0c9e2142005c0e90016090c3ca824304e2002c127860d0559090e75e8e9303fa09c412990f70c92002c074824f2d1a088c37580ad082e028c1f080610b7a090c49847958446382c20883e118d60dce03085bd05ed09c607481fd22663ecc75e800b01b6105c1388591282d03a675e800b010603a40028e931d7a07f4b46944108220dcc3c6825321da107c877478da252107c89347818b2254d2155c09d2251051e0a38137072d0a360a3813701b909c6892825321d5002e138825303fa0694008828d1d7a1e041298ebd21e23eb407190f7049e3c4c11183ab0b220f842de952705d60be4872824f2a3a224c9b287030ff6002c32b87d306aa0aaa3c0c41721d51dee0428f128ec3549c6b0427183fa09c43aac417224909c60fe912b049e06948998ebd21d23c4ca8e863904e2088c1d583e10dc70c5ca934271843a104486a912904e2339489283d7224e0e562758f7285cf094412e8e9323a23f1433a91c883fb097c128825d034a093c0fe82e704461b8c9bf839523a63fe495b92d3012219d412292a3074a1d4617c9526872b088c0fd800704a209740d2824f1d7a3a4c8e88fc50cea4724a93831905fe0be406391bb059e0e548ea870b0e2203c2371c1fd05ce088c128825d034a093ca8e864f1d7a3a4c8e88fc50cea4724a93831905f2031c8dd86530eea0e5224bc417238d0e56167868923a90b9e128825d049e3c4cb4680db0c72193c75e8e9323a23f142c9802f0cea4724b459181009616bc69b41fd84a209740d2824f03fa020c10e951d0c72193c75e84111d2647448c091cb0b2616bc2e1887710fe1e0c4018f7323920f5c64091c683fb094412e824f1e265a34002864f1d4e3af42088e9323921b8c8e541a5892e089c12781a5013a07f41ca912905ce020cb46800518d6449c89586e3883e0dca1cac2e7034a07f41ca8227092f0694b468ebd0c9d0e5612f824f013a020cb46800518d60dcc75e889e86e72dbc5c642dd85ba44da173c76d044e0a36042876c834b5b640d281fd21d207f489982552d1a0a343bc86530e9e09220d2c25103fa474412f968d0ea20044127828d0ef25df432981a50be2199416091ba851b1db4b4681fd0ea2093c0638b750162194c35a86b10eaa1dd43be96c516e2144cb9182e683fb07f4b04828c83fb0a3404081fd051a1d441ca937f01621d54a71835b289a2e0a146c25304ba07f413090f90eda596c146841121de18e487b86ad0b8e21fc40188770f06125c11087790dc6529c876822721e25cdc1b98dd907b643aa146c751072a1db46f8824f018e094c12e81fd04c243e487b82270d6a43cc20890ef07b243c421890ed083e2abc1468c3686e7164420f93a107610ab6b62837301621d52147cc43051e32da10fce5d0da616842c241fd9d7a093cb7b81fd0ec21db20fec24f01220914a2f85770ea2097413081fd00fe087c156803f0f010ab612782430192411a121c0110052086c0b782ad074907f612796f70122517c122877b04c209746f187510f1a56fc01c816b074a077c127824502d60e5400881fd048600a407d8aa5033e0a3429695728f1b093c048824528be15dc130825d1bc61d44008821f0f1a1e5405e84e702d651642b485568f2b003c01f974f04351e36127809104c209746f181b5036e07343c0c2d520791dee33696092cb51db61278f128ec31d441ca80b12d1a119ca7147518ea20974129826121ce3af4890475b8ba603723acc0fb00511d5657a828b15e11d46888825104be470475e924a8e9b4cfc3a5c6432681) (ReplayFast.packedGroup 6 0x93ca0094d50e92056c06385490bde0ebe1bf82af0c410ce60568089067256bca14938d04a10ce61c981e506710e961c98283276201640e4436980b2086219cd37f075d09466b0864e80d3006403441cdad42448a056c0ad04a2193a04fd121013e41d2056c24f0112500413780bf012202b40e6808126fd0c2e3b98272855718cc1b44251861618341278089280202c4044830b0c1a093ca00800b04a209bc05f837d047e0aaa185c5db0016093c1bf8339011209441c294230c1614f4058862b072a0ccc13780bf072614ec1da830b01e209ec14b430b83be1cfc14b862d024609e4185429780160d2c5c083a5052e07745338a712cd6297a1d2ca63074a2e6229ec62b04de02fc1c987790b0a03c20e4c1c9043114ee5cd829714e5134e17f80f0874b0e945c741fda22e444c20f911482534fcc0944089811207f432744b7892212a2253c4a9092a51f222cc24f15ce1882034c00f00d1111e39a86a50955107639d8cb2880b484c16690988143028433496e522e50e960ed86850e6238ba1cac77d0ca50da613780bf018e18bc30a85f086cf540c1a486f308c90d6e55f843b159d0a7eae98db285370a6c248849324b50a6e92a8495250d0a66247907084f71a9c35184aa84bb17b4117c17509f9078644e8bd48113021404440ab85ea1a2a044c227063a078411182050406081c0fd82270112093c0638e1d0156002c0cb824f018e38746bc830d04de02fc1a5822f00821b1c0f184bf09aa52ac12e827b052e0a64b18427b853e1a5435d88950fb257b4652829b156502ae12780ab01790786113831d049e022400581b7044608141038227018e4ec425b80ab808208ba044c0830111027e16691f68113088c1028207019607f413780bf0016093c0558749018e09ec317808900820b9c1bf83850c42078404f42e78c2a5c6a044c2230156093c063827b040e022204fc09f0ae90ab636186c901e102ae00594d51c3a09bc05f824f01560df419b82ab815a0732151cb4927f9091e123828283fb02140fe429f953a0a6c63242618e3e0e1212ec24f1af219ecb53425582120c0a117c00b049e08ba129c33706f9094619b80991dcd08be1c983e705ee08bc0a4813901ae566c19b80dc83fb105c1118205040e089c0fe822e84871c3c38b80f083fb09ec0fe422fa9820bda0fece1d0726002c1278ee704f20cdc1e183e683a31b1436680f0839b0e4c27385b4812b025406c41a596560d6c63c40eb81d6069496a86b3258d069635886b5259503ae92692490d5e4912074c5bb19c502261f083e709a60052034c01b0bc5019e0df81b7033d002e0448e0b01d603a4075806900160224a148223185e4f0c0db81bf0c56019c5c586530e7a0d140d2822f0022106405b83a4834b069489940eb8112382c075864f0111069e26f86aa81d7002c20893b500d24e92044c00b011203ac20b840b00d2019c13781a71f6644d486a912b0c8e44cc2c68f36834f105420b826f04c23ef48709155275245dc02580e3072a45341ea917b0446553c8b887c314de15141b380b1283a2d32075c0890b6e03a60348067001609bc07482611f66449486a804b2b7a2612074d1451f7a438407480e322bd022600594ad0ab601a4033800b0726093c07581d104a6098487c8fbd04f217f40e6903d034e102c20a915522ee00b48af80e32a9e2b440448487229a0f548b841a780d2156c03381d104c245148af8fbd01c645ecaa783e1034e16f4030841d05ed0746075855b00d2019c00583930022093c7d9912b226a038c12a864721d209e42fe81cd205a07441db840b082a2b449da91310926121c562847b226e44bc3c685c92259074603380691f66156c89a912b01c644942cb941681d7156c0348067001609bc02080b701d609847de914504c2457c071917b2a9e39b452c880506ce0942075d125226a165c8958fb301c6505c892406980ce002c127806904a6098407581d10c9e527401c9429278606dc0df85fd0c56387461784190c1e4e1432941d1810218ac70e801103a243e413c81fc83a318ac12140eb8102074206fd02b05c6448a034c0df0c9e019c03490d501be44d4895800b04de44cc323858d0b5e170c6728877224a4e641eb8e3d224d01a603391330072004403380df226a0954874809100aa00a400582792256191c1c9824f0b1a074406d80eb010608b4002912d2bb6449c1d085ad04ba44a43c685cf13ee111c4128783100e01a4436425d81221794a2586230809037e033800b049e037c89942439c3a015400881fd037e090a06fc1a501be18ac329873d04ba0a7ca67425d8c56387401c8055002256fc2e9829f2762090e0db82aa834b44ac324826f21aa33943aa40df8022069406f8083094e090a128c7d1054508bea71836706d22bfa0d3c1a71cd907f601c8055055a56fa033c06704be09740fe91a1001609bc12e825f25a616bc2c9825123a6093c95b86490f623cdc43b8ff9273238f4951853f07ae14f4672923a83fb07f412f825d04a2019c8e9800b045e09e4823422f84f20e4c02a80eb045e421c29d82d9249507f6033864f03f90ab60ef8458839b02440e6819100ba08ba0fec06704ba097c96992b70c92164c12891d3049e07f494c8041082a17f496782711ff200bc071864525460f549648e05055909c61eb83db0a824b220fec25f04ba)) (q (ReplayFast.packedGroup 6 0x8aa21ad43f0da61c6c21a87958da6087e6a587d5043e186a389c601043d036e0058b6316b22d9c38980db289e048c0928b5516be0c4c2628fe125065c9488d471380162d9c5ac8b6314b61c4c3ca8aee8e27002c5b38b5916c606e43d2943527061c4c5c080af16be2d747f0867b01c636423cad70316b91b5e3ca91f08513010c133422b96b22d541448b568147054c3dd944f023e1b5c3dd81e50022028c11547bb8c9e50023d9c0430af51ebe0928e332ef608623d6d4c31e251e960db94ba876b0ed4a3347a185c249023ccc6990d36020c33647938d361e4a3cad277059e445a3c9c69901050dce1b991108f1f03fc15d478b8e9e56da3c0c57308610aae0d1850f05551dee16691fa84ef4da413b84871a8d09de9b48d4904ed1db684990b708ee42fa30dc57f0c3516ce24f85b28ec347f4166907e8eab0b84758473bae165c1a25bc4b70e762ba421f8cdc8e7710ec2208ac88e6b2fac89f4727a61a0b3c909464ba60e0b3c907442b98e6192a168c42b05a11c7e30491328e2f40b424591248e174a6c17290788e0718d4aa143d187920f42375c43d17dd17269da94a68a4b17b427d4195832a063406e415b8e9e056a25bcaed1a2210f467044a9acde149207fc0ff0b91069659181a52e3d129e25384a9092612da36ad073223e0b348fa46cf8b263df2366c00b1d010cdea7c86650207040c07f8337056d1b16005966e8d630b6484745cd8b9a4562354c2cf244d185630a852e8d4f5bec17a46a5974e2ea42208a668bc317842ee82728d474bc4b3791608d030b2c170910286bf16ac1af466f8e1a18ba0e4c273039119a69ad82cf24591736b3792ea86771734aed42bd8676593c15e462f8e8e1cf4367462388ee4d320e1c7730385186e2b8861a8c432ccc52c843d1699013e5328bd114ca1a04027460fad1616f400a46098c120b7c163905c8c13481416690848c0f454c90e82cd214d014e00c80528bff1454b6743eb8a120faa24dc763093505a60ef81688a7b0d84b6042a3854614f2037c27900dd17f600586a88be315bc30345ef801634922b3c07d0acd14ae03e852a854b002c15242a180160a822f2c1d72855162e067858a8107020c38143cb899e0f2a041c07f024d01f6b71812680eb01f403a8083024e00a2095c00b025508f616f82e120ed05be0b7823c8bc7410416691868b071df4a49453185c20b2c88444b788f612dc97d446b8a6209ca1a3c75f08d50c161828582847b004411e83468b93040c06e45b78582488a0b9c01f02e654fa2dac00507b90ace6fb9081225e0b34900423d847a0acc1a2402180422eca2d4c12d0971129ea3e84a7292e12a22cdcb252e6501fe059807e8b0b0c545b34251861e2d5203fc07f2c1209422bbc69d1c1d156e113938c888f111c078407f80fe094410e8317208e032c2bb425180fe02042ad85bd04a115dea93825080ff54442bb807f044515de005864f0bd22b9ca4e80810ab23af4058937f16c60e14b9183470aed14f629e956f17f915de5b48b5916c62bbc5ab87652bcd15d6af582b48ab70794a5a94f0838716140e1870b01e113a6274912a85e71a543ee889905e60b2c35d453f8e921c9a29ec36506c62c5a29dc49509024a42227c44f070911962cb972d0bed116660c8c0e879b142460d43b5879a0f3c12e417582ea13e21d7d5e915ed0e9e3bc8ccd0da90ce6288850f15fd0cde1c780dc8557140c5a5405f80be04941e9422b845615ea079c4e7005203cc0a842a386c20db41b78b2c852f17fc30484ef0a7d0a3e18e822685175dec10d4285872e1eea13dc27b2a09097e0c380e31bdd09167248cdf1dd908ae01f8152841f166c2cf96dd22fd0786376834882b71d1c0ad41c38b0a1b3a0adc5e704f501ae379968e802f1d1c2f3400b849e01ac00580170ef501ae040800b80d6193c005801702b61db2005c06b0c1a005c035800b049e0dfc11182271d7a2b9c31087511ac1056e058806b0c9e002c035824f1f15032600f80d8818f0bd4345856d0d5502be1cc80ae815b088ca9383e0811358fc15c406b802e1bac00b968d2cb6088c11380c90112002c127806b05f20df4374937f069101ae127800b06fa005cb4682232a4e0224b2d82270192031c056830d01b60d2ca8a937f23c60f941f0976b097e102c20a83b7028a536c0f0821500d657243c9882902b6070c224828b054631320e1c00b06965a5c147415baa9e0b947e340c7802e002c127870f0e2e1d840fd800705fe0c6406380f08193005c005824f0dd60e12056c78b04be59fa037d3e3036e01ba044c24f002e596cb46800b01223684a2f82450aee0cdc1118227062e549c10d80c907860f9203bd66308c901beb6485770589005e0448339015a002c00b942900ee01bc3ba855b0e1e070a03bc64f002d01be05680172986033c19c862b00d250a4044800504de02fc01c841707ba052c037820f04561c0a037c0ad002e18aca6780890ca61de41ca83b5052e14ea00bc339015a022413780bf0726002c127940101965354abe806f00ee1d240ad8633050a15241d782ab1b56005c1be976b074e19ba19cc53d0c9e02b429e94c3038a06dc19c94290c56570413780bf0016093c2ad837f070a05a4a2c82f908b1156e315826f017e0e4c2a0c5ff0eea1824387853f84f603c229ec339015a022413780bf0016) (q (ReplayFast.packedGroup 6 0x2d41f384bf09aa002c5af8a5b16b22da458f8b6685631bac5fb425597e254ec6054239a67a456416d926e835f530452e418186721f345df40b584d602d20b8c0730d8d02d630c81af2db2105c05d81810c2206bc2e480b51a96198433288a70faa1684093827b05621a24b9d84df0bb20e4ca0a8021043256840b885f1037e103427d937505ae13940d1835a82e3049ca1a840d09f60e7c16b40b5835e172430881810b42093c09382fb00e601ec3ea82b10d12352c2ec84df2e76199405a827b28c20954086823909fe139c01481710c2917263088a5c82df007c0b7824c85f73bec0a941af8c2220da0c0c611082e060434082fb07ce01cc0938419015217e40d742fb84d2060426a86810286185c05c841114ba172417d4681906e5b6231bd22525660b1c8ad45d3a5964aec240908089ff09dc2e9440d881a13fc29745f180f604ec13342d7a262480c1609246847b21b411e82d705a645e22efc4c709862d0a2e9c6812cde20d21c8d4152a0a18da15ec5d302110a5e1c8829683c31bb40f04277897e09da04cc09905790d9e234836686ab0d545f640d581aa5582037c1bf00dd01f603e85f084fb177c13e46f783ee1d622b2c12700fe2832294c12700fe257a284c12700fe250a173c57905cd11463af86f6818f1cfc06342458ae20912179c31105e50a5e3ba829686df00fc294429f861a0a7a1b3c10506cd0aae2b282ab0a110d6e228836f06b51e3e5fe94e1185518861f085bd044500960128a7b150610fc60144e58c421f8422086210f1e1f821b7c44109c90d561b0835506de31ea1b6c87906da0d8c5fb487996220d84594483b8cf620ea0c0c18101bd21d65838b13053a2932439c21d07cd214609582832a391f0e541837398460a745fb427d84fa5b22182c54927610b76ae0820d0e9e0c1205ac0a5016a1d0a11ed13105b64b4206fc0df10a208f416e902c847b0b5c16a903e81bf0dcc11e80de884f01ec21347558e7e1d523d0c4c10f8513d63d084f505ae0b6c89546b395761acc56d48718cee5d4a3d0c4f50f42445a359c6b30d6a4d1a1a0c237068121be0ed96d490db4474923485387b6089a428c2d905a60b6c84442b581fe0ad2360c6c113525b9c81b4631879218c421846c1a1021b04897484d9076124c23c90aa908f0a74b384841a5624ad435792b8891b087418b93b50dc612323f5d3b52d161faa246c4310866016431b447588ea1234961483f90764cc424090ae8ceb407c98f91790cea4d8241dd0b5266e11ec9a14839a17e4d5c240934a906f105c0c041ada012455c98881ad266507fe350943a830306040a583dd03fe060221dc43b157120d689f920d058e4a4a417d097059a48421cfc39f075d20969b78679104332e455e481b8a56540c4064819a0060b3c7e546e58dca0ada21dc43b156d204e1418a5c835f06bc086447da03211f48094811952a4dbc26395d68ec31d8416f82c720a9203eb37903e8aeb590422d827f0ae90ce619c83ae901b0c0c14046bb8ed21aea064d41504ce032408b44d989b21a222e4c5c907c100c601880351f29060613481808633029405a83188fd30be4b2040158b7a018400a431983be155c3634181849e1864059831904460f9c0a284df0d12060218cc3e70c3209ac3f483e12d161d44a938319028a1a2416840158c1e0054b3946a78d4e1a2a371c6e3044520161a68af28fd710cc21880d52e2106060868a5d29820f843f4818105020a0c25680d32a851fa61f094c12ced1d4e10182228687086c18c821684ab0a040df81c504a90bee141852b05021d3c3a4830301f65a7a0f7d43b0ea60d0a0e0c2fb05fa07bc0e080dc8f3f0b2481940218f3e2c94010443b8876110455747e7a56a3fbc89581ad25391f6e21f8c908d7f034435f433f8fce59bc19f478f8876294a340d46322d9188e340955489d30b7c170909a830341143ed8fa30e76012c0c041638b5e058a19fd12523f60b3c94d41ef81ba0cfc3c741af83de06bc311848f09d1188e0d7862326010ebe1d78ba68cd731549e3831e8687049425c873f0fd10d0673b966d068107be57c81ef260e11c49a8434186860d0433594808a132d442848b468fd31d1c3a784468a631a3c15c811f029d108e29884228fcf0b1c17087e5acde4852165cfbf05963eba340c6812ac514c62989179058e48ca384c7e50fce0b2c38447e7a45e0b1c8b947e5a5964804167912e8fc3188452b843f16611d563a3874f0ea6111a081c103057113a623c92f285c713a43aa916105c640ca3efc55728b10ec61d885f68fb74d4ca4a90bb08fa425a3ecc225014513fe2f684fe8fa70e4c78947d18fa20c541878c688fa3317c1888c9c8f9b145457d47cb8ba2173c8e547c59986380c25545858b0a2d623e1cc6f061e329a20ec41d061e0c5463847c189ce5162009c0132bc91eee05b80a709cd1e5609a8651872e55fa21ac4350ca108ae11594fd16b100763b18d4d003917d65888a4d087a2c22275c1db0039114e531953b14d9021e41b8086886b4f142ee429b89d6114a14cc29b20ca0a6483b43b1a7aa0ec2185c43d16b508ae1b78361173507860f082650689070e2e78968837317d40fc40dba47659bc88840a381461e942ac94f12801028ea1a81530372028c06d84350022002c3ca80110da61684a1f8dd903860c2c2ed9387289a) (ReplayFast.packedGroup 6 0x309a213d3ab1b390fd607095c8833306642d4438f825211a218cc77d296d095e05d821500de50020b3c1df00de049c0cf9437011e059c2134173842a137c0a9806f024e077c0a8807b09ce0294a0040e183be137c0b980e104ae0542070c0e106ea096e18e806f020704acb9b940081c3077c0b9816b063a038426f8df90b69038626f8173024253d418e81df071e01bc12d833101c2040c3bc940081c3096c00580e084b7137c0b9812104b6047c18e830d03be175c1c7806f0ce653e4ae5822b0632002c5ac8a5b16d207643b288a10fe222441fa82ad0c560a445a943f596d21b6437987050a025e1c2e4431980de137c0b98121057b0c74a00412184b6048403781270631038618e84df02d601bc3178331068a0dd45ac948f0f32038212bc06f024e1eea0b9c06f022604540b9831d02660fd418180bb1e2505ce08a811309be05ac1c781df041605cc046825682e70af40ef838f02d6137c089811504164e0c369943f287205ca15ec1df071e05ac26f8113022a0244105c06f024e082c2bd427d886209f421940b7816e0af211ad2f9261a120484c4103846a040a0e4d43f1bb207222d5c1b7038a05422d3c5990371153e35785c080ff443c2d58037242a169c2d5910f246e164c03f918d0b5e48ac32085c310f64f4c8878037242a48dc915800b1e22153a2d5c07f231a48dc2d7910f24560a8600585ab0f6101fe88792370b26002c150807f0b4f105c91c407fa21e48dc00585a700fe486c9158dd718fe153a03fc5a7245601fc07183d71fa9169e88792370b26002c150cfa9242901fe887800b0fca443c91b800b00fe5c947ea407f854201fc91b808107b60874915922f23f21b4c32486b515d50a8603f923705423f5404085a714dd0a86887923700163be49f687b924361f3cb45922b04de1924150407f801601fc31c8a5b016a193a31cc07f246e002c31c8fd507b60874327922f0da647e405a86b5150d18e6887923700165c92314c14126f916a609f85a88093164c0248ef88c0b164c02496bc8beb164c026c04d01b116a603787948b4f1924915455980de02d22a7c40b243d140e2e885ee89d30dc41b28af488b31dd4a0043a381e20e8caae850c87635574345850d0cc616a21beccd700e9070e32081c28197032c23341c189d2169a0dcc04b01b106ae2cc81b8830706ac0c141038382040a0a6c2270145034632083b0812f2c2c04b8b11029a034208cc1e709a215aa068c5591625025e0378a4d0a86025c06884411625025e0378a4d03b6150c04b84c709822c54586811b024a0fdc1dd8b090186046458b84590ec6599c2a687330c3e218458988910c0a19cc15187048233315434e812b120a1dcc2c4827301e24fcc581838f160e2c1429e837d0552393204bc06f149a025c5808291160d025e583806f149a076c2818b170a9e21ac3fb8861112205345898393162e025c6b98b14812f1a0458b87630a8604ac33685e90f260c743bc8b17025603c404b86d90ce604643804503829a2c4c3ba812b19190536037863910e9046622c8b0a81a301fc09580d10be9031e344870d018d034658880d108160534589844100de2932068cb1102321f1c52680d108822c4c44b814d962201fc2fa86290e0e2c2c0a685010a061164587860d2e7a289a0a6c4df162a1354586869316222c2c25f862900fe29340ed972f10be212c66d8b171c5e0c3438587c7126606dc0e280d107b255fc0a6470b87d20fe458786db2aad1c1e1f3808515dd1b9688d86c524a514fe93c925524f611c494043af8e8214fa0c0c181075d116e0a981e70f650bf607882fd08b5036601793ea80a3014406c468180162bba33ac1bf0d0118d6bba8ee689a7568431a84d28ccf14b43944529868a58da149c951052614a22dcc417082a1ca22d3c70b224912c620b9718811315b42b88088889f20b4224441d909a20fa12ad57517f10796324935e83170d5c1b18be282ab12c42dc86670d5504460c5811081ff10743e884c70f41032e3a087490e4501be0588081019607940378154819702cc06581e501fd032e03783e529e2032c3714155978e05520d6c0fd2c41068670b86d281db11cc7ff406f816601ba056d3030c864c12037c08109be079407f822709b60794a01822303ca169c18b8145061a02b426a94a703f6001c25f81e500fe105c20580ed26fe01bc16284150af2011c00581ad0e520a8c42e81a118563e2458941ad8696113c23486e5035a2ffc12a871f1f8e124ca2942558cea19ec61241ad84aa06b222cc7550a22143c58b41ad88b206b2107c707247245fc16690ce82af083c0ab477b83e601840144755984e145458840c7818e03c2023c56d008d12f63aa84bc8e3f2d24611425590760952165c2cb058e0b847ea465b8ef64492222c65b088918263048cff0e3d163e2c9858f0b1a45fa3b0d363059e48d23afcfbb20450ef68ba9361059e48c207fc07f28060ef204cc0dd01fe02623acc76122061e7c89546eb8d2a2a7a340c1c502121afa2a7c7630a9d17265b08b630a0a2da2094ce3302510ce619c80850b91185e10195a08be304aca8e839301e110ee21d967508821f6a2e4c33904460ce49d2841109190af60938029057a02f227fc00b2d950ce619c84df09f716d41f3440da9860da41414339816a5004306840d0b6a0ce2206c14b0673))))) (q (q (q (ReplayFast.packedGroup 6 0x2f41278475008a00a407e83ad08161222022c045075a105c1d4835301b20d62045c05b08aa12fc03781270116023c0c4800d0aad023e02d8475075a03bc1c5408b81360234049808f0c5a08ec9c38ea5091e10540458ed701ea3952247c5350a6e14cc27c855319f5122627c977288ab0824192405b88aa0f0407e805b091206449b5405b80de049c07e803f04120234014805b0649122624481bd0431122604d866304764af222ac359006e11541a7445d8a6e14cc22e44558a6e14cc23884cb0a6a14dc4218849106220042af845488bb31d46b8420984120eb41c68e1b0f061fec640835884130e3470d84170816202c1a9820906a10dbe1c488b5071503d69ce80f486bb211442b40ef8a6e14cc30980ef069e20cc237836e81df010c29a85370c261e4408b834f071203bcbc640f58cba03d422e43278b220eca104c8172f31022e04980910115026e193820901360eb4244849506b9026e20a809a8413026c1048475882a0eb2104c09b064e08241a9859506b200dc1d987fb100e5e64207835081370c9c10483530716123c29c83ad0136216c40084748a730e2c247820906a60c9c205885506a1123e1048353064e1be42ca848f075a0e3420583510c864e6a045ce2d01163b321aec35907820c840a282db0705082619382090822106420b835d06a20eb41c5808b091e201c3fd84759ae20d62104c00b1d7a09a429c853508224ed46008c2f0832536a04cc00b03f1017602e8209013109f67ec966f1f6105c612684750ba501e6007801902e101c6037812700f201c413e410d80de043227fc06f09fe541c2a04547810a0f922a0cc39189a01bc14e8a8e8a5300a4230873886c30d8c1b08096888f04ac16242b1856229e2167c12b276254720b2c44702ca42e42d441cd839a0b3c2d484dd859a01fa167c2cf0dbd11e604b81d503a629e2223c165107216a423c90b6800f001c223428d800e0a321d1c0070745082e003820a828f001c0a340c7800e031a0e4c00703910bf600382fc89a7001c269446d800e1a9a088c00702210a260038288856b001c15a4099800e02621e1c0070a81032600380c88157001c0554195800e0652121c007048503ce00380f2855b001c15641d1800e07421cdc0070ad10036003800c872f001c23642fb800e0f0a17ac00707350b5e0038396858b001c17a42ab800e0b12133c00704cd08ee00393a2845b001c11641bb800e06ea0bdc00702f503c600380f081bb001c06e41f58d125b64155823b007e1e4417d823b0a8e0aac13281f50b6a14a42ec87d509d21d1c39e8749287e58dc16b93f509ba18522dac23b05565052294c03f012207d401480f90faa14a22a3c2ab04760bec1328269046e5d9c7a4810b00de166c16b840f276a5cec42e804f15fa2eec53f8bc285af5e1c0c082d684771a242a382fb04ca08ec3ea85d90d1252840fa80910072139c26f821502a250fc6ec9461036606dc1a28d34847707d434484df042a199403782fb04d237643368a5d0476176425585a50b690aae05d82fa83470aac78581a327ae33ba24bc40f092d0bee03780910d121f5469e80e12b0656fc17d469f85820b6482e45c585820b64828431b85b616a215ec5c500de0af2124c31b0d3e092403794012eba54722a3c4df02a5058e2c9816285ab08dc136427d800e077c3ad40658a260192118c23117910276aed809d04f90936842907f205a09347ce82d500163be216ac24d0f36421c7ce902d0c821edc3c28ddd0ac21b82126c2d520f2105483f908305aa41e41ed90810a8a0f5c83d879b210e1904700887f081620b42a3907c84671f249cc823282df0044255824d0dda05ba3cfc2591c491e6e20b907905ab1b1481642bf85a60afc16a90288f3308dc40d47958a3a5e42213c5af084d1e4e102880c86bf00bc1af40d98b32036235dc6950d751de6038807900511db63318e148e5711bc39547578d7e10ca3aac64f14dd1d16262972e8db34a6420a92ce8d03038c542453b9bea3772249c53b28f105963408165092611ec9a6451b8b1a1b621e2cad3093e20cc1b7c845099500062d68d970d9e21dc00083c4860b043443884a0848b15fc1224219800e0dba0ccc0070331014e0038052842708642bc81f30ada0c1410940bd807e02f40c880070a351d060ee806f10dd02ae2d280aa848b161c122447dadfe11f22bad6430ae919460038650850b001c142472384ee1db2309c043272913a62748b9b06c62bfa223c61309de111a38fc00b16b91c2e3208968805700ac05e459f8b3e45742c8913a8b3f164c2cf92ec88571de4215470785ca4c2a382d5a10b7a576a340c165107116a634085a921351c0643b878327411b66320841f1e220efc44246818db21a047d546d9a19a105c867800b216a40fc77c87b927a63c4436c43bf8b5a20243c28827077e16fc26284428d031a0443b8783219a16a484d83d7214616b485a903f05424e8420f86d9881642a2340d0cd0b52426c1eb90a30b5a42d43d8903e8b53002c4074369858201fa183c1c5060e0da225ec0070b5104b609684bc8517549c14546398176045a315c0a90ded1726595884714a10e8e39f87470e9e0e8a00bc01709710e4e0378a95152213149b7400780de001c3e987570e8a0e4c52e80b50c9915ee05980a2800f5a240034481882e0ce21e6c79b079a) (ReplayFast.packedGroup 6 0x2047f0418d8456063488d824f2cdd08ae88d92850456494cae2928284574a1412781a71fc249bc941840b24ca173ca8c83d724bd065e0408196834f069c94141af880e4a020d3c23d250a49bc03183e7035e093c88d8ef90f724f4c78881a6835f08ac937823d250a193c0d7423d80c61892115d609010215ea10dc3f91d910866b54881d1a8500c601b8030841700d40198fb484130b7c17085a883ef0b6c1b441cd88325dfa0e2c00b004906d605a8085003906c637c92b2835f002c3238680834f102c932419f8f1213320cdc24f0299065e05a801c832b173c414881727a6110c1f785050be5040e0ca810320c90656005966f2055064e26a81a68207040c7cd906b20e60f5c1ed906720de064c20b90748327002c28d840b20d1040e20b907320d6038c03186490206089c3aa41038166582400e40ef8baa0964385408f8016038c75a40838cfa16a200ec06f2802193c00e8083280204ac1ca40839e261c140c9800b16c603bc52d401d8bd2040c0c994011e26023c095800b032e570414b808308122b9c18c93b505620ee42098b630e3e08bc0ee83cd01de2a245438a810cee131c36d801c81df002c1854083811e04aca008197052e002c19c81950e7e020c0779505055e0d541bf80da832f105ca0081931e260c64005833b0c1604ac20685db0562040cb6d8b8b0672065c38f85010672002c5b1961f033e5bc40e6937d033609820cfc20104564ff20cbd4011e2604ac206819508b207d4789841128021804bba812b081a092ca6d800b01de06543be84590e3e0a641e6888704790656a00812b0ca5064ea00864f090250047898b8b02565cdc0058b5916d22d9c344960483234d0437d9342831b105c9294189a94e0184294416b8af219840e7821a82d307646b4408d811a011205bc161016d056e01796ea82230b6418d405d840a05a202cc05900b90366423968081970d2c05f940105aa297205fc0bf15ea0d5c5c140bf86c62012028c57300a1024e037871b012502f61fd87808163043c39140938cca019c049837700260ae438a870d03ee02c405e868308d502f605886652d6e1a2a058c06701260ddc009866505721c5438680b1060217c2058c37706662142049c0670cca0aec0098265056e006c0fb80930b4a102c0ad809b01620c5cb6c40b18b4a01c4b88883d0d15024e03386650576004c132871d08361c54313801f086a199415d801f0e3a189c04980b1035e1772058c665056e026c1808812812707dc33282b70e3a189c15d801f01621c54386809311f6026c17e8301044102c638a870d04e616042f04093aa52134c2ee82fc81172fcc5fb8bfb14f21b445fc407184de02fc2a4406780ce01c405e40678162120404585a100ce0fd4ae5406781161c6c38c8071017602c4617809300ce0362049c1df011601c405d80b10226024c09881350145024e01f85a10e22049c10c86030c1a0c0c35f850d057a11b2038d6d9012601c2063c13302d1000e0018450816f000c0d8409b8e2a1c3407840718196077c038818d011602ec04d8715058a1c34078811101ba0b5c1bc831716f2065c05880c7010a53d411184af073602da063c08b0e2a0c5c18e80c682230c7418b8137024a1aac2dd8222813701c40cb809b010a18ea04dc19100e314b4aa28071075e119c0c481150226022c05d81df057a011c0888317008a026c18182aa822303d4105822702620b5a07ac1450286089a038c52d075e022c05d81df0162067c033946902d601c4a35831d2aba34f423382ce819702ec095409b844604dc0a0806700e2088a045ced1011602c4065951c811702ec06581110a5a03d404d80b1024e065469c808b03260a0a045c09b01ea14b408881950e52512cb5c8197036a021404541b58162026c07a852d0222065439481971a7a09040da84a72d4d06d60938041010a1f02088c1df0a5a02c4093816b2a920de411f8111033e3bfc2ab4195985e04ac07a809b0162049c1238193a76208140e280cf010a1f7a088c6e9155103d607a80b129d6032c088837b06f206740c981952832002ca8e80d7004a1074b534195832604441bd80cb01ea02c4a75800b2a3a035c0128dee832704440c8c0b1024e1eec0ca41118126199a065c60d0eea032c7d3864c81eb024c33381930a5a34e476880b102260454088830308ce5472077c585049209445ac40d98f5a500205ec0bb016202f204dc09b06f202ec058812728023c4c09584590bfa1c3c1e18243048e0e942dd8634817b500422c85fc813702ec33380b10c1a5002049c0b10901023e05f800b0525022e0ef94590c76049417a405b80de2a0a022c133027a0862001c209064a023c022805b06420d641c6838307aa0eb40018093069e022c23b83c11b4a0b4c0378135027e093c142832881270114190809b0eda0b641e04003871a023c022832107aa0eb41ac805b0706000c04d8093069e12b43b684690889024e04583c105820dba02dc09300b60f541d64093811e01141908359071a024c1e0808b069e12b423482cd0711024e1d58e42811f0ea4022832104120f64192408b88fe115c454405b864201161ac804500b6122c22e405b875a011429b8533082a0e2c24384cb1086105c205880706a65e641a840458782016c0458191008a007c9b54045836e06d40d98455007e01bc09d81e7024e)) (q (ReplayFast.packedGroup 6 0x141c6b642598d3219c212bd499280e527a097c4d12c9a1cfca4940d98b9203640974255807e05a2129d5db1b2509462ef8b4f09822d120e3c6430297002c0454143a2fe050c94581410b5200cc9b1814b261a0f5c99082512691052e9b18143251605040a581c70d99050e088830d010a050c12042518b5a0a82120c24104971b4c09842498b325c5a114c2810f160a0a0e8c3b9036a46da0d2cacf14aa141c5664139827227920b4c0fb00ba045a045c1690116308c210801c82d30074124831d02d20694374808b18462fe4614876b29d6025c0ea8249061a0d841f681d10fea303428f87a92b8e30720d2cc290116308c0b494eb012e2fe40ea8249061a2f7c0d28be92b721fcc3f782a900de1f743f18c5d065607ec114885083a304ac0458c2302d21ddc078869129d6025c0ea8249061a07446148551181a12fc33d8d6883a304ac0e883f082d3092c124808b18465e1c6158bf906ca0c345ef8c290d2a19e42be806f03c6079c5f48a8508f2025c1c281692c2a12fc3f8855511224db421c8c1c849709242808c2b061a022c611801d00de078c18e847904aa30a45fc8679068e1b6cae1424997be2fe4187808b18460924606824b04a2149c0458c2304923034125947104a3042c04b8bf91856095428a892f0fea1ea40c2424b8116308c196801c8493022c0f18c22811730341248247061a022c5fc42498a22143c1248096848f5b6400e408b848e022c60b84c11819022e037808a848f4ff412395928117150ca8e808b299a0d841b2824980ce30aa123d3fd00ce0d82058c6d70162597a122c05d1a1d08ce2e885ef0466220a118c23d09550486037813d0266194208ac1e30176002c5fb40a7814e0f4a06ec47d01b901e6037812700f1044e090805d8176017400e40c783160f9202ed6d9034e193c05d806f2a3a5b640998113022a077c03781270606031c02e82308487069cb6c405d80de049c02e4241aba60a7c04e41398ae204e211ec6f10e5908be00782dc840716643cf41dd801e1e4a0ddc48d0fd506d63508244813300bc04c41a981261af20adc03702b506863a783908327161c17340078c06001a068c59101a1062e37182268307074c0c1415582aa431c84b847721750556ba68491168104e62bf866504f504c600e950702532f045cc829d00de29c2076c2a11a7e107c38040df813a122c08140dda00203b480140d794c22e0c14e8b888027004ca8e40cd903e0322058c1f70dad029e066842f024e0b140dd868c81035344093875680b715b42bc869b034100ae151838500a5004e037801d00260c746bc401380de00ac0098080805701bc015830d00b60d943fc81dd0fea219c24c96a681175d64012405b80de00ac0058a7903b60c3400e831717ae59acb53401380262a5c00e402b80161f0a009c01d00de004c101860d03f6002c0338479012e5a9c12d8d7900b6029c015405b821e0c340058d7901160dcc02d408b8a22131cb97949127fa218c0d48bd70fba5772015c09706c60db45eb8511098e5cbc179886280270074101806700de004c06b94f90ce604ac70e957f043a00ac44b8467040e081400580970dea0c3418e84970162037404594f52762092c2e5818b049a196c7b4966f2269022e0058479012e1354b53808b021e14f412640dd801601bc6bc80a70ce6019c23c80970dd20d140ac94372d4e1354087817d011502c60058067012e04ac38a809b058a064c1f1815501625a9a06bc06700de04ac70e8897003a08741038205092e1ca410e8207040a21cc17b81390292530406b825301b9029e3b5876717f10206005878e80a7014c036c0810369014e138823d026208bc06f806d07ae0204008840b00a604a40539582825321742c6800b0f9604a42fb86b5047f1954442423d826208bc03683d7049e1054205885d04da04a435a85c710ee220443d87830f7e4f4c11e913525464ab42c981f90b624e8211ec58d27be157411e86f503ea4aba098d2b507ae4a8411780df007a0044039813b0262105416b92cd0dee17e42a29205257e11bc1e2422f87ae0f6c00592c725924ac494f858d1a7e21ec9e98f1108164a9a094d2412496492491e851b247d037e036812901be1694ae4806d045505c63c084330cc6199433a4129849a01b41eb83db0022376420a83f1025208bc20484310e2605c2117c3d700da093409483db082a0fc401e86d3287e3764336840b086205cc008823f00e6046c117974682e30204042804e825344ac16c924080db0504036824d010206d442e864f010a2ea40878afc80db01b420b864f0282095a036c3d707b60504042806d18c2160c34482d1071e05c4086406d8282021409b83d707b604a42d2806d2b9202bc1594129810a05041eb83db05a21b0409480ae847f0204272929506b508f69ef84a5255108ae1268a8b05b20b0c87f40a7814e155a0e6c153002200e43a141c58cca024c34641af8b4a5b7a091c1232961069e0378480832b1d040bf8b2881071a240414051824e1524028409d813a1b920c6c19510150276705822b24de06340d781c5001606340d38fe107ae02748e2925f039a105c94241cda50649bc2e89518835f069c7f083d70456063400581af2bb654720d7d26f250607349428641034e3f841eb925f031a30146309745083e3034615809724ca14540d7422b834e) (q (ReplayFast.packedGroup 6 0xb047e6418382c216bc05983d5005e060c0d2800b0d9d06962c9831124ba002c02641838b5e164cadd93990f6a02620b0c0b3013a456499e85a5096a16da059c1a7028a4ce48d7933b0c9e071c11980b3110e4782085c039021605140a786730e49053e0218168821700e402181690ce602c2080d18f013a49b493891f10e564972073c03f0ded015e00581b88073039ca83803904de4bb4073800b0ab24bbc6da805701e244ec080821d234a16bcb2b887711024e643df93ad1e510406073810104ca4a3c89d8039046e4bb42ac8db525de16340058ffd005e02643db87850b86158471881aa8203039c01c85591b6a4bbc13791d922760bbc1014057a49e44ec358913b249e00e407382db05a60b04978928f24161994135868f1b6a59740784039a27600e4947805705a6493a02bc039251e44ecb2980e7020200e466b928f029e44ec085806f024e0b1c905875101f61de41114039a2760404977814f021600e402b821d0ea2482c1f382cd028a423a02bc0e704ca47649768233234900e6073913b029e042c927822700ae00e416c82c1211e18ac905414f8216002c002968b1ffa469489d859f0371042e073810b0202541c6da80f0823b15641be410b810a0404977913b0b32002c7fe802f03f21ef43cb964525b104062ac80e7803a039c12192ee81cf17a4976864f038d00861c080208187040489040b785b20b0482f406b846e01aa05ac24f037102560038b27053a069203dc25104e901ce54a936f290a2a42011c20b205d001e078814b1936001c18696d8800f001c673802319ee04743fa886700e601bc56882731676074c67884c50e8a140405a4073804633dc08e87f30fba001c67380850842319c013d5172bd9008e18e806f15a2008c3b9808511a6137c36987a5058a1a0c2b38e608047001c6738273167633e403d892f19e21fcc01387dd18ce57b40fd831d2c31001e003831d0d3a01cc03d802319e101ee67c8273167602dc0324073863a135c2bb400780de2b441398b3b03a633dc3b5811d0fea219c3ce8823012a06cc0f38cf109aa030c675807b00ca153467c85010dce13f40038072818733c4433806f15a209cc59d81d303aa141c0b080c306b5025667b811d0fea1ea41398b3b029e042c04a8cf101ce33e40328d1700f633aa073ccf70ed6219c67884d510461e740378ad104e62cec0e980e719d601ec2a685010c32001c039841a81cf219c0378ad104e62cec0e9850702c2030c073409589a202542b58cf8812b09cc59d84d1029e042c67b811d0fe61f5c0378ad103a60ba45f09415054e33ac04283cb08425014633857d190605dc379834902f608dc04a414f824a1354042814e823b1dac13983ed167502de67c851302f201bc568854306b6095c67380b70a5e537c14884fe816f01bc2a1835b016e319c0378ad1052213fc30b810c816f0dac1c3806f15a2150c1ad81db09c6584408e87f519061ea4a6e8183016e33aa061c8670fda527c3a284bf19ce0f1c764875d07d2112c276407b80de086c1ad407380de2b4410d8cc101860fa421283bb00e601ec1ef4073824a12ec3a384010aca14a403983de800f01bc568821b1982030ca4d81250aca0ee41db87c50bda2cecacc85290a2607441e78cf907fe001a05accf100de1594214835b016a06f467583f901aa18c420d8041076e09720dec06f15a209846c3827119f1039e3b4806f0a860d6c6238270800f14846f4845f2936100c0de86e709761cfc3a780070e42551c1f1806301cd09ce05d814a84e3019c59d416381360e02025d12b1fde465c95a802f0096058a12dc05d0c250086010805284af1a74abd40838dea020a122c1e709a257f20e6d033213a42c42fa8fa0823f047c08440a580ba02940e6400d801a10bc1e941cb8c92171a0b6c05d03950466205843081e32ea40788afd03c62eec08c8bb700de29bc5cb816d17861b6c122813106ca1a12122c16d17862e5c08c8bb701e22bf40f18bbb175205cc186867d1d7105b6078825a823303c457e816d0232148c1224119975203c457e81e3177601bc02e81df00ce2f0c2878a6f03b60d2c5cb801d14ba38845c486dd09e219f424d81312b5222bc25f87f70bae138c5bf40f181e22ec408c81310d262ea4261806f14de074c33d8b9706c60c546b4411982322ea40788bb12e762eec260806f14de095c5e1876306e21cbc33e8273176e13242258d7f0e660fa41fc88651741095e08c8ba901e22ec4b9d8bbb098214440378a6f03a62e5ca4f800b06c621845b287a714ba50b40ac84a282332ea40788bb12e762eec26085111712043c12b8b9681e303c4b9d813100de29bc0e980f1172e04645e18ba90a2a19dc1388795176d09c61b587650db60bc421b834682330464078c06f14de074c5d48bbb0a2209c45e180f104f604c4a628b9684f701bc53781d317522eec2888271178603c462a8ba9021e14440378b970016095c5b28b8914ba0ddc1a040f1977604945d4806f14de1424263813107ee16243b9869d02362e840278b9701e20eec06187710c3a384a138cbbb0ec62ea4288812500de29bc0e9837104e204c408d83bb07ee2e8402780c31c263b3c39988611122126a139c5e50dde17fa138cba9021e0dc4288806f14de074c45b88610f4e0612130c50509d505ce02e817284b7019c57e41d583aa) (ReplayFast.packedGroup 6 0x4a5a074c6c522650386075824a819301f432740a78b4a071203ec2430c22007203cc1a7044d01de11582bf02060b7c16490fc80b7137c1ee404b805604ec09f813d03be06dc12d8c55282a37641f2805b07a6102c3e3402b80a201dc12d8c55028a050402e8043063a00aca5084152f0e01bc1f2938d00f2169436186c904ce50540df80a707920e5c2ec80c9057a128c337826f049e013c025407980a20c740158077028205141f2825b00ba069c20a9787075601bc093862f06625d6c12c819100f2355c1c2804f076e0f44318823080f30604211404b817e012a03bc051063a069c20a806f09be03cc03b81670196014a03bc06f00a203cc1eb811b026e00f407084df00f20c740d3802b29421054093814704ca00a41db840b0176297403e946101d2084c2bc8633037e04241b3807702c618ba03ec03d05061e6403e852b03260082079c4df01c201bc09383b901521b1a070c05100de1054bc3801280a3014410a801d09be01440a9803d00f201bc09385ab015203ca028c40b00a2010c0b9826680a3137c3d283d71bb210c4042802b082a5e1c1d5806f009e060a015c14f09be01bc2eb81a50b4a199409181a729f20cdc5bc8531003e038402882ad0dd20cd419e826d0055048e0d28665024605420d2c6d30bae105418e93f302ca04320d0c59d0491064602b86228307015c9ba417b965631e46329587195505ae249824c8273105c09c416180ba048209cd2b5256e014c7f78117225504ce2c693bb0355045e017858d0016217404c80b5816a06aa080c85d01e102ae03784a080f7015c01c86f50202045c1ed83d500f602c495b81390d121ab495a858d253a16b41ce86f522561f9c0f585eb015502c60d380b080f7045c26f81010dea04cc0d3868900f504ce01c811700ae04040588160822f040401c80570266045c0a686ff0272169437a868d0cca18da0b0c6b905a61a1a0a6c133022e014c7f781610d5a053412786870b3200bc0fc85c1256905360b08133022e04e42d286f5029a1b24223868c829b014c0a641618266045c3d1813980f606c495c4133834e1bd409984f4826b03f41da9454826715642d181a70d1a197c30d8e5d0d11045e95b915f00f6169437a868d0cca0b1c9144101882a00e2055c5a50d121a3435686572c5501ee37e819080af00e402b807b0156069c0a0814522b2402c99d93390b1a002c711809912d202d63db85610f0a595a058c559015f214c00e40ab8072015c055804302d202c426f85a503e60e8c02186890272551c38a805d027e04d408b941501f205aa055c03900ae01ec05585a5038a488c03d809d05824562055c03900ae01ec11c406180aa01841f2407b80f61ab425f80ab015e551c12d81fe815f0494021805d0f2212fc12d8117282a50ec9e380f905161cfc3a386b302f609e41a484b1070102ae021805d0f2201ec35684bf022e03e405794a7016a02ac359817b085a06ea055c6890e2a02aa05ad4a700ba5054381842f02f60682057c4bf00f61ab405a942f2efe151c05740b5897e0f940a086b280f712fc02180b5020201ec12d805d027a045ca0a8289026603fc1f2413380ba010c08b801f027a0a24099806f03e604c4327936f07ca081c13f8279282607c43a3840b0bce074207fc5bd065e504c1a1407b816a0584021805d0f2207cc05884bf0b4a0714a1786890d16011c12d93c90cbe07fca82805d286a01ec29280ff24e251d46764161897e05842d283e5038a52842ad4161897e1b4a080c0b5097e07cc0d381010da6089c0984101834e1c6c2ac821f0d1102d602a8141097e021409886d30392017409d85a5038a1cfc144805b060d02ce3db87851b2e0f5c92e40578072015c25f80b3020202d48d881a7236605043278223021502d60b080b30306163c2d781ed04b602d435781a522ae457c1d084730cb2152cb15887d0b9e22348a7867f080e456a0d2c00b02c202d435780b3030612fc1af81010282193c111900f01e102d60c1816101664d243278643016a03c20c1c0b3097e069c080416181664d1c8ae82550d51040636986b3044204c205ac2210282088a059c4bf016a02cc1f240b58b4a12d412d80b50202050488b40b38086169425a825b016a040425f9117034e01bc02e813d024e045ca0a8289003e03e4059831d18aa10acaa780f0820312fc186915d21b2440c8ab86b505da16cc8a483d70fb23edc2ac84270b1a457a05ac25b0b4a12d40b080b502020f5c0c18593147a21dc160878324421a5c90b4101861a12fc3ec824f0306164c0dc81a4816b058412d85a5097e010c037805d024e045ca0a801f01f202d40d38141027a05ec1f280b30d5a0c7462a842b01e200741278101201a169c9a24101834e0d7c80740b582c212fc939859302020f5c3ec80b51fb9040612d85a5096a12fc20a810082c312fc0b0918f034e46cc8d8825b0b4a010c037814100ba04f409383e5022e5054144801f01f202cc18e8c550856042e32180f081671a24023868b07621c5400682c480af00e408580b300ae463c8da90d902c3169425a82c12315015e0b080b307b6089402b911722c245747db85a5096a16bc88182ed2b764e6443b9657003a15648af40578166015c9a392730b4a12d40c1c2c1244d015e0b083db0b26060c02b9010830705841ed80b30b4a12d40c18fdd034b)))) (q (q (ReplayFast.packedGroup 6 0x15604880c500da49d41eb9263083e0fa4066805523220a6c137815a80ab01b412083d724c6027402a87af0fd63a945ce849f24f90336036927507ae498c94485ad2242040c01982a0818b0f6c048cfdd01223f6420b8fe71fca190404bc227022d0246048806d1fcd02467d880c5000e098c6d280cd1f6203140038263007e025c7f183ab08ee02447ef80fd0c71031606685e907560894062827c812f0eac04b40cd8756002c7d88fd90206025c7f184911b49025e7ec840f019a025c7ee40cd881e3f6c2e78fe51fb2033c7ef80cd049e3ec40688fdc819f06b42078fdb0b9e3f947ec8597020633f43ff93d30bdd033623f8471019a040a04bcfe50c823f6c2e7800b08c902467ec809701223f8a04bc4910906040c0b7809c81233f947ec809102060b7c0878007033a025a048c1c5081e02447ee91c301a103360cc809c80d70f2c0bb808503ce078c122823b019a033c06980e700d506560c0828f00090606042800482ff085400240cd836e0332006c1bf0019022e2b7808a80330064117401b803607720b7c05d097904a60028128803f007c0b740bd800a087a045c57f01790166102805880f30c740024013848e069c3278247034e002c045801303c6079c03c856b05460e1442e4079848e136c009403182fe1d04018819480db156403680790039054e66b80e6819759bc84b40c382b60074061823704d2099406580f10b362172065c01d018609a432740c38192056ca608005009e030c06540ad801602b4b3781d881970014344815b298200140988bad009e002c35140c3882a1a245e281812685016e061933e800b03240028dea804308f41c0400589be00841f38021000a016a025c0cb02010086064804b019203c401081a71b9e00ac0ef8243021e0432034c24301e101460a9804b07c5008626f80c9004200140a9804b07cd00866ec80c9003a016c025805102a616ac0ef8069050e54040e487730041054625981508487066c14e8af48473019c0ba41018ab204020ecd1770c8645d20adc0c91bd504e69998643266902d605a8ef88063076409c40238062056c011404d9f4a01348504233858e4142118ce410fd1046e7e39664818703243a580f0802f030c00b40958186046a037c06f012901ce0378072802701bc00941d181860742115c06f1049033603780cc81af01bc06b4171818605c205ec0c3017906560378194844b01bc44340cb80de032a0c4c0c30311087e037830481b301bc06c412d818604b210dc0c30761084e061845a841701bc37541ff80de10ea0fdc06f104107d6037881083e701bc22941f180de12da0f7c06f0d4907b603784e483d701bc1ad41d581860972027c06f009d072e06184f682ff01bc0bf402580de00920e2c06f1aed06f60378a94837701bc9b741b1818615ca0d5c06f158d069606184ee833f030c2734029818600a20cdc06f1495064e0378a62832301bc556418d818612aa0c1c06f152505d60378a4e82e701bc53a416d80de2a6a0b3c06f1519058e0378ae482a301bc536414d80de2a6209dc06f14b104e60378a56826f01bc575412780de2a8a091c06f15d9030e0378126816f499c3209268813f027c05b80c2802f005c0f7412181fa05b201ac0e9000e014c12681230242444438b91250d6a164401a83b30ffa1e140e5912a82430934091805302420b6491d4121849a0484074412381d2014c0d39299226a048624586cc800f001c7d940ef801619242ac808a80230b6412640079fde03bc20b8ff90242093c06480e902463fcc320841508163fd47f680070b9e12140088ffa82470f547f5840b1bae31fc7f64121819203a40778417038e3fe208bc0c901e103be3628fe881d70b34126401181d2164c32085f711161efca8c96bd1fd609341ea801081a300dc0684011808616940748011082a105c20583e5023603ac09180ef00ba1e44a0a9791024205d41278139022e04dc7f692a91df2068c37a813a826f3c44441888b10621efc77c8ff31fea3fc47e4846f0bf5045e96792c9255a4b042a2846f0f5503be07484170022169420a840b00860f9408d8139022e1bd4077924b259e4b2495692c10a8a1ad423784e1099a210c40381f51bfa474a077c1170dea105409c80e9082e048c07580110b4a102c02183e5023619040778137254e4aa495286b52f161514237819e826f03a400885a5082a102c02183e50236105c0758139022e1bd407781370c82173c0cd896881df3f5c91f80ef03ea470208bc415027200442d2840b00860f9408d8417022e4ddc04e92472486051e237813f8192001a08bc415027200442d2840b00860f9408d841701d2045c96792c9255a4b042a286b508de1384266835d0a2d045e07480110b4a1054205804307ca046c20b8137022e03aa09dc6410f721edc9e987850a7504e60a68138826f0c347f98ff51ff23fbc7f886b50a8a190423780072f1e0e9c6794135862a04c2091c5930b1a44d2079d4b32a6503ae0758417226903ae20a80eb225e03a48958641226203cc2a28449104e221420591290b9e17ba08dc663026903ce02995bd1f6503ae0298fb32256105c20a840b226a44c41ea80e90c82163489491270f1a063469740e9801644cc07480532cde4a5a074c0eb25a6105c074929681d703ac2f48ff72266217437085cf08164aaa075d1330c7e) (ReplayFast.packedGroup 6 0x18c01280d10076000404e8471075605a4090853f223202148f982c724860014a174025810a0f6c08b8197001636ea00fc707212d006e11f85ee8013006c0048417003e007408b80252cca02f403485b8804b007c20b801b003a02ec5b580690095007e00d830d0016002420584150082105c25f83b707b60f54012801f0ce61b2c0238013015200b409f8b6b2aba06bcafc8de9025a00c403983172d6a073409b817b2a76043c07e402d8d961d346e7802d08f606bc09c40478176004a016c6cb16d6011c0d795f9039601ba012c1450035007e00484170756007c1ed82230036002420a81451bde158c20e401f827e553cb3282e505c2373c02b885c8037002420a841707b6214c057809700b602ec00d95f90156013428a810c80370134086851102a1002626d80250176010400d83b70816105c13683d5003e058c018818d005a16e40ca8673022a0d8c1ed8009061a12fc0038d6901c6013c26a8317041500b626d80250176010400d83b70816105c13683d5003e058c0ac84150756068c0b7836b005a1b62012c00b004a04ac1ea81188037102c26d8049276a013c26d841700821054205801304ca03241ed8049276a002405d816302b20edc111801b028a081c0ea817101aa144428580f881ab105c20580c90092105426d83db276a00240a28171031a0c341a584bf27fa00b407780e3203901261ea840b0026136c1ed80bb069612fc0ad822704460c34024815902c604ec5e7818c8093056c31880d50686094a016c40b082a012401641719f8e553c093c2e51b9d032606495f909b103261ea83db002602ec2058415082e049c4298097001203240cf81e51bbe51ca093c04107aa0f6c2d28673002602ec1a5840b082a12fc18681450d962dac0b881150e2a0ddc03481af02b2058c0c68127032200c46f4819b02fa35a43a9869517cd068e0d18ddf02c614540b7419b8d12019cafc810f02c5032608b8afb0882066a004c0c9001104060648100833f03240f74051819201420bdc0c902f501be064806e80e70324039419d8192071a0a5c0c902950666064822a81af032406b40bd819202f206cc0c901b102ae06480aa83230324236418d819207fa0c4c0c903f505de06481f482df03240f84163819207b20acc0c903d50436064810c809f0324027402581920092094c0c9025105560648392827703240de4137819224c2093c0c92955048e06481ba822b03240d5410b81921dfa084c0c9032104160648c4081ff032462440fd81922d3207cc0c91a1103c60648c4e81df03240b140ed819204ea05cc0c918b102c60648136815b0324093409b8192048a04ac0c9186902360648c528117032458d4081819230c201fc0c918b500ae0648c50801b05140a083e5019201140db81bf007e05a40468161034e051472185a50056551c10d8689008e55740f0865f001a504c04d973e803f020404595db0c62007a00bc27f002e0052034c26500d20654049831f012a08a40ad4095819202a405c8069032a067c18f804701261c3438a871d06f609941a581a7049e0bfc04d8095021a056c094804d298208340878029016202b481e80cdacde4262058c0c9021e06540d3830d035e57e408494ab1b9e05640be96b1196102b6064815b04fe069c0588105045a0bec14681e707c606240789473015902c6064810b02a902569b5941501f204f40e7821680d30dec132800502b6015418f936b0282095407e8145045219ac30783e4809703240254061834a179c0c64055819204a4086867b0b52043c026c0c900d101262cc86470bd2002c20d8049009a4cb49ef88831116201c3df81f9273e107c1eb931c809b17a420d804920361664323809901c61ee43e793d3054a102c06486470296002c06480bb27be38942ae813b23be0dac13292a88093191c005804d00aa102c024900503864c3a024c0491bae31fc803405587b6032432380f10a8e01361eb83d50b3202c4026800b202e407c35780b30816401a026c04d07aa032402683d70c8e03c4aea95d90b7a01842d2814b0b320104054840b00fa015401480991f4a025402280ff019a062a058c07d01310136064804d0c8e151c078404d8192191c078859900160f6c429814500aa0132016c3db1f7245d405883d522b6553c8bb914b012e16343228145005a40e206fc0e3000d01fe163807e81a70b2c00340d181be0002067c1151631033610d94128013089c02740018002024492b800924b2190c05bc0c9019d01f63dc87b727a61e1441585ee80ab190c00580332d7a0a843dc85610f0d002603e925701de00e2000c09100aa0f6c0008009010a027420a80c92efe0e6420583d72b561d3c218804e8013015404880cd0816002403680b7022d033604280908013027403685cf019a58d488f858d07ae0fa40fe91130b5a0efc2df881510ee0fcc3c1800910d1033600580cc819f021407840cd8166166428c85991106222c40387bf03f24e7c1eb841f24c102ce320823f1e2100061ed809d24e6445c2c680b300ae49041eb826324ba0334000849d093e13d4752926c819b1ab435985a52b924dd2059c0cd222e040c939858d0166002cb5e40cda22e040c35686b30b4a0332059c0b324e5033622282df0352014a062c2e5020501560368055081649a202ac06d251249d402a91210b26575493185ad01d9)) (q (ReplayFast.packedGroup 6 0x88c6e2875103f21edc6d2878500660b7c845909921f6425a019c0e9253243ec946402582b6000411340118022040c16f80da8037095400d801f80020f9a00dc01b01263bea00dc01b001659bc0d38157003e00942b1966f0002008c0ab81f91b7600e409f807d04690096012800b037246b41729040804b00047cf82e52005006e3628111018a13ca000c063003600cc0128035001a00dc027800105a6014a01bc025006a048400680ab0066006c005806300920b4c1608050804b00cc00d806f00ee069c01282b3006e014c040841505be0b1c6e7905b028e415a01bc01b0066002cb37803e806b00cc00d862905a100ce01d801b006601b402982df011500ce00d800b006603a416f80ca8067006c008806300920094036800b006600d4321803d006e36bc6d287b70f0a171c09986ad010500f6012806d003600440318049006600d40ce8643022e0474083821d1b8a002c84990412a1e21ec9e980391e2242342078277027d00d6036800b019900ce6e2801b0016018c01982df2d7a1ef43db88030f0a00d432181172a1e08748cd919309160c9a01ac0352591006e031801b075601b4032803d00ae011c006800105824de405b40478036019401e806303ee011a01ec03d02d1019600d806d00de0f6c053841501020194649889b2b9e01ec6e78147217501ee03682cd090e4de409f4065803601bc03280a707ae01b403d808b9b9e02da040c195035d01ee16680330016164c79487b70f0a01ec32181170c0a543c10e918880f748a469f921880eb0b9426e406f80da02dc035c1270235019600d806d0756002c031800105820b641ed80650096027c82c86b5088a02cc205905280cb006c03183ab0002029c088401b80ca0504005966f004a01ac0318049058201940369213241a08948de85d124221ad4321801a80cb01ac036800b00ca59bc202882f00de0674321888110f609943df93d31e52080cb06406f9b8a10144178643022e543c10e85e280cb01ac362806480d700ec005966f00d6024c0bf868880d701b403580250296045c054806f00e900ee01d816880df041c191813e80d7007c321909905ca050a032c0630b8a0002028d201061247fa027c06300020b4c16091fa80230b4c008404b8d3e1b52023c141009100fe01f82df0cb500fe119824c805706cc0df8289286d009e05880ad013615f4084400389fe000c0b38027007e12fcba28b1903a600acafc8c452f225cec28e8c4317c230f201fc027000600acafc8c45020a059c005803f0796133c61b843f215a01ec1d585cc807f000c0138543019e000c61d8003004e57e4622815b2f22108428e8c2d187a37ec10880c0805713fc013800300565d140878b188057136c013c02700561bd4064402b804e01b4001815b02ce04146228195008e13fc263867b1112218c43088990f4e012c6168317013a019c58c8511021e0614169968501565a1a013cc3f0007000c0ca80270ede00acafc803f062a0a740cc818901b20fb43f8889108721e540c1403f832a048a015c13b004e065414e804e800706540f1800300ce019462b400383c60654001813a804f13fc013803f2bf20234015808b2e06065405c402b804e019c01f402782b6009c04086f500560194210808c80571bd4b9d80d0804f056c175808500a202e418986f500ca02340f1808b125e1fc444887f30fba056c04282eb029619e40378439005601ac01380f081a303240464051863a137c0289527044103260ca8064808f013c02380b8813b11040ed829d013a52148254065809e000c622829d007d013e001814d02da13fc0b397030471000e001804f001605ca027c003029a059c0328d730fea219c027406583ae02ec0ba4047853a310a001c0470005013e24c84fe8007000c423808a80070dc428981db0a86048c02781050882509caf180f310c6217c31e86430e621cdc44c81770005013e37a81990246144c2a1815b053a0c54a628eb900ca0554015804f088210f407f40c385a24fcc02d40af834207e2055c1450156009411340ab828a00140188135097e0174026836309b6045c018809700da4e240f94097853a045a04ac135006302ac5ca81e315ea02ac5ca95f91736064c08b80c317262e3c04a8b8d00622e44267812f295204941dd873f012e12e2018c11701862e4c0558b95171e00c404a8b8d0c3e57e45cd81290ece1a4c26196e109b63cf204ac0ab172a056cafc8b9b0db602bc094809507964ed41dd8b9107d2113426180e4806304a40558b952bf22e6c5c7867701862e4c08b8767032610fc5c683cb17221a4c6fd84c30061030e0558795172902be28080ab2f222e52055c0ab15ea02ec06140ab815605e405f80ab069601b406180c904d902ae06180af00da064c094826d01922e0c055806717361b743428b8e8157030c057806d04da02ac064c0c30326045c11b829516d9030e0058b58815f150c057837506ee030a057cb83022e064c09480ab00ce2e6c36e86792b5a2e3a055cb8302522bd40af96b1171d025e2258218812b576c0ad407381625acc084406f817200fc04a857d0101016e39d820902d5013e1fc83c707fa28e4218845f08c206c403a8fd280970c4435d4049805a0242018c3eb109e5da444c86410d6d00b6036802d2d3604fa016c06300020eac012809d01a200b40908200805b) (q (ReplayFast.packedGroup 5 0x1c05d800900d2105400b8069022e003405e811a802f001cbbf8117001e373c166807507024de491280812bf60e7a003c001044e001c00b8019801e1824074800d0021005e0d3800b002e0064055800d005e008c00d402f801e000440c8da518960372011c1a7002e00640068157001600bc0fc87bd1006224c00c8225001a005c0d38023081e021c02b4023801e02ac39a800b02ae00bc0fc87bd105a192c00f80570c8e57ba00fc0e300ad006eb37800f0e4d006600b80070016003cb37882e802f001c0d3800b001e00041d58017015600343af802f015e1ef441680190036105402b83bd0c8e038caf7401b801e1d8200cc00f0cd1005e00381a70016003c00c80170b3202643dc840b27a6226c28c8606802f003c0c74007834e002c0078017003e001c006833e800f002c007800110b200fc0038023005636bc01487b70c861e1400d401f802e069c005800f0002002400f800d0022034c38484151df2188c42e84230f7a038c2a2844e803f005c0d3802b003e00a2015c2c701d500a6007920705be417a00fc00b000e3be43db8785001e00bc42c86430037171c68e80b4802f006c00f801b0002088c0d380290086096c0b08225081602a41f283b70ef6011407b8017031500a6009801b006602040008223001e010405d80a9006a0814014802b023d00d600080c68067164c0d3800f000201d410780a1030e16a42a780988037004c004800b015600cc6b286cb0002008c79487b927a61ef44018593034e099401a82cd006e39b41d9801b1f2e020c6194037801e10142819048806b00040118593001e00dc7368034806f003c2028503237900d67cc97091f9d00ce00784a88037003c00081e88033003c000815c800f003c000800705be0b1c7cc4011801e0b8403f400f801e004400c801d0176095402a40198032003c00082270446069c01980110342006a019c1a702c209b40a9813d00b1006e0008209000e023c1714019801e000411381a70446158c00d80a70012105400c401b829e003a00cc16500d604fa008c5a5006d003e00c801d003200440d3800f00360b5406b8031069a040200cc01b001e00440d3801900021d4c5bc82d50025006600d8011034e006412a820901d2118c012c643022d0066005800f003600043a98223040a00ccad8858b01cd0046005800f003600041138011015601b40518153004a00649c34033818600d2012c00101c20294a1a80bf094613a2007c15b004a006c019800f0002088a007c56305f2022401b805b01f605a40078230806f0654ae44033804a00cc055800104461d441f140359b4a0702019c0010046002c01281a70036) (ReplayFast.packedGroup 4 0x130002000c0c082270009000e03c800180020c34b6c809480031564003800303c6077c02e80670216002c0428223062e003477d8001027e003c1ba80090185003e2ba825f004d00360428112801715640008116800f00b4003800b044e0092001c5590036021411183170006135426d80f50292000409f80090c420f8400894a7001e005400c82b504ca04dc00e80df0eb1000e04282230ab221cc1f280110b7a102c006805f294e005c66b800303a1005e020840b0ab2099405483b7036a074400b806100410076076807301dd006e00d80310ab204a40268097000203bcb81810c8037136cbbf841509f5000e6898002803355c4001401780e2000a008c26f03150006000954e801f504c001400da76a000a005c001223d001e890800180da001c00680050016003c6e28031012e001c00081351d6a0242007c00f0156001c0068117000a04c400e80010152084c7118151098e0432007c00d000e003c08b804b0c86027a006c007003a005c0038117003200340558011000a04c49bd8840803300ac01486430031005e003806904ca02ec00b800b003600340558157005e59bc00f8eb48037006c003800f00020e0477d943729ea0d243a493b102b5006e003800f00ea00145e285a8802f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35773 : (runProg 6 (evenMask 217) (s35773,get4 s35773 0) p35773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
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
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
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
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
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
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h26 h70 h76 h82 h88 h90 h96 h100 h102 h104 h106 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35773 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,Z6843,(R u1 Z3 1)⟩,⟨(R Z941 u20 20),(R Z4650 u106 106),Z7583,(R Z941 u20 20)⟩,⟨(R u102 Z1906 102),Z5392,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2782 102),Z6258,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3800,Z7123,(R u100 (R u76 Z185 76) 100)⟩,⟨(R Z1176 u88 88),Z4794,Z7678,(R Z1176 u88 88)⟩,⟨Z2146,(R Z5688 u106 106),Z2146,Z2146⟩,⟨Z2992,Z6450,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z447 65),Z4048,(R Z7217 u82 82),(R u65 Z447 65)⟩,⟨Z1382,Z5073,Z7762,Z1382⟩,⟨Z2348,Z5856,Z2348,Z2348⟩,⟨Z3198,Z6580,Z3198,Z3198⟩⟩,⟨⟨Z694,Z4356,Z7296,Z694⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5245 u20 20),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2535 113),Z6140,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,Z6696,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,(R Z6881 u116 116),(R u65 Z29 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z4688,(R Z7612 u104 104),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z1980,Z5411,Z1980,Z1980⟩,⟨(R u63 Z2815 63),Z6292,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u70 Z276 70),Z3866,Z7141,(R u70 Z276 70)⟩,⟨(R u24 (R Z1205 u20 20) 24),Z4834,(R Z7702 u116 116),(R u24 (R Z1205 u20 20) 24)⟩,⟨Z2203,(R Z5738 u96 96),Z2203,Z2203⟩,⟨(R u127 Z3056 127),Z6494,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4172,(R Z7236 u82 82),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1447,Z5134,Z7796,Z1447⟩,⟨(R u102 Z2382 102),(R Z5962 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3224,Z6611,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z726 15),Z4458,Z7351,(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5289 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2572 113),(R Z6170 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3417,(R Z6741 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3722,Z7058,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1065,Z4722,(R Z7636 u104 104),Z1065⟩,⟨Z2050,(R Z5461 u96 96),Z2050,Z2050⟩,⟨Z2871,(R Z6338 u116 116),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z308 15),(R Z3930 u96 96),(R Z7164 u116 116),(R u15 Z308 15)⟩,⟨(R u26 Z1290 26),Z4877,Z7721,(R u26 Z1290 26)⟩,⟨Z2243,(R Z5820 u106 106),Z2243,Z2243⟩,⟨Z3100,Z6527,Z3100,Z3100⟩⟩,⟨⟨(R u76 Z605 76),(R Z4240 u20 20),(R Z7253 u82 82),(R u76 Z605 76)⟩,⟨Z1494,Z5178,(R Z7828 u104 104),Z1494⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6003 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),(R Z6636 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4508,Z7423,(R u79 Z749 79)⟩,⟨(R Z1787 u36 36),(R Z5310 u20 20),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2669 u20 20),(R Z6200 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3498,Z6768,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,Z7106,(R u65 Z130 65)⟩,⟨(R u24 Z1091 24),(R Z4772 u20 20),(R Z7657 u116 116),(R u24 Z1091 24)⟩,⟨Z2122,(R Z5602 u96 96),Z2122,Z2122⟩,⟨(R u113 Z2943 113),(R Z6422 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z371,(R Z4006 u96 96),(R Z7186 u82 82),Z371⟩,⟨(R u26 Z1306 26),Z4896,Z7743,(R u26 Z1306 26)⟩,⟨Z2300,Z5836,Z2300,Z2300⟩,⟨(R u63 Z3140 63),Z6556,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4304,(R (R Z7277 u82 82) u104 104),(R u15 Z622 15)⟩,⟨(R u26 Z1511 26),(R Z5203 u20 20),(R Z7850 u116 116),(R u26 Z1511 26)⟩,⟨(R u49 Z2514 49),Z6106,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3266 63),(R Z6663 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4550 u96 96),(R Z7469 u104 104),(R u79 Z786 79)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5350,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u113 Z2743 113),(R (R Z6224 u82 82) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3579,Z6824,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3644,(R Z6863 u104 104),(R u1 Z8 1)⟩,⟨Z951,(R Z4658 u106 106),Z7587,Z951⟩,⟨(R u102 Z1956 102),(R Z5398 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2790,(R Z6268 u104 104),Z2790,Z2790⟩⟩,⟨⟨(R u1 Z212 1),Z3816,Z7127,(R u1 Z212 1)⟩,⟨Z1181,Z4798,(R Z7685 u116 116),Z1181⟩,⟨Z2150,Z5699,Z2150,Z2150⟩,⟨(R (R Z3014 u90 90) u106 106),Z6460,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z455,Z4130,(R Z7223 u82 82),Z455⟩,⟨Z1392,Z5080,(R Z7766 u116 116),Z1392⟩,⟨Z2354,Z5863,Z2354,Z2354⟩,⟨Z3203,(R Z6591 u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u70 Z702 70),Z4364,Z7323,(R u70 Z702 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5255 u20 20),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),Z6148,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,(R Z6704 u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,(R Z7040 u82 82),(R u65 Z34 65)⟩,⟨Z1023,Z4696,(R Z7616 u104 104),Z1023⟩,⟨Z2002,Z5415,Z2002,Z2002⟩,⟨(R u127 Z2840 127),Z6308,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z3875,Z7151,(R u102 (R u70 Z283 70) 102)⟩,⟨(R u26 Z1236 26),Z4843,Z7708,(R u26 Z1236 26)⟩,⟨Z2212,(R Z5743 u96 96),Z2212,Z2212⟩,⟨(R u127 Z3063 127),Z6503,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4186,(R Z7240 u82 82),(R u79 Z551 79)⟩,⟨Z1467,(R Z5144 u96 96),Z7807,Z1467⟩,⟨(R u102 Z2389 102),Z5970,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3228,(R Z6618 u116 116),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z731 15),(R Z4472 u96 96),(R Z7359 u116 116),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5295 u20 20) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,(R Z6176 u82 82),Z2594,Z2594⟩,⟨Z3456,Z6746,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3729,Z7072,(R u1 Z90 1)⟩,⟨Z1072,Z4732,(R Z7640 u116 116),Z1072⟩,⟨(R (R Z2056 u36 36) u38 38),Z5485,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u24 Z2878 24),Z6348,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z331 79),Z3958,Z7169,(R u79 Z331 79)⟩,⟨(R u26 Z1294 26),Z4882,Z7725,(R u26 Z1294 26)⟩,⟨(R Z2263 u36 36),Z5824,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3110,Z6535,Z3110,Z3110⟩⟩,⟨⟨(R u76 Z610 76),(R Z4250 u20 20),(R (R Z7258 u82 82) u104 104),(R u76 Z610 76)⟩,⟨Z1499,Z5184,(R Z7832 u104 104),Z1499⟩,⟨Z2476,Z6016,Z2476,Z2476⟩,⟨(R u127 Z3254 127),(R (R Z6642 u104 104) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4524 u96 96),Z7435,(R u79 Z753 79)⟩,⟨(R u100 Z1797 100),(R Z5316 u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z6206 u82 82) u104 104),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3517,Z6807,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3763,Z7110,(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u70 Z1112 70),(R Z4778 u20 20),Z7665,(R u70 Z1112 70)⟩,⟨(R Z2133 u106 106),(R Z5636 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2953 113),Z6428,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u70 Z380 70),(R Z4022 u106 106),(R Z7191 u82 82),(R u70 Z380 70)⟩,⟨(R u26 Z1311 26),Z4900,(R Z7748 u104 104),(R u26 Z1311 26)⟩,⟨Z2315,(R Z5843 u106 106),Z2315,Z2315⟩,⟨(R u127 Z3154 127),Z6562,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4312,(R Z7281 u82 82),(R u79 Z646 79)⟩,⟨Z1515,(R Z5207 u20 20),Z1515,Z1515⟩,⟨(R u49 Z2518 49),Z6118,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3270 63),Z6670,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4624 u106 106),Z7485,(R u79 Z793 79)⟩,⟨Z1871,Z5360,Z1871,Z1871⟩,⟨Z2753,(R Z6230 u82 82),Z2753,Z2753⟩,⟨Z3595,Z6829,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R Z6868 u104 104),(R u65 Z20 65)⟩,⟨Z962,(R Z4668 u106 106),(R Z7594 u116 116),Z962⟩,⟨(R u102 (R u70 Z1960 70) 102),(R Z5402 u106 106),(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R u102 Z2795 102),Z6278,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3847,Z7131,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u24 Z1190 24),Z4807,Z7691,(R u24 Z1190 24)⟩,⟨Z2154,(R Z5728 u96 96),Z2154,Z2154⟩,⟨Z3018,Z6472,Z3018,Z3018⟩⟩,⟨⟨(R Z481 u12 12),(R Z4146 u96 96),(R Z7227 u82 82),(R Z481 u12 12)⟩,⟨(R u26 Z1398 26),Z5084,(R Z7776 u104 104),(R u26 Z1398 26)⟩,⟨Z2361,Z5870,Z2361,Z2361⟩,⟨Z3214,Z6596,Z3214,Z3214⟩⟩,⟨⟨(R u70 Z708 70),(R Z4426 u96 96),Z7341,(R u70 Z708 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5262 u20 20) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),Z6156,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,Z6711,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3697,(R Z7045 u82 82),(R u1 Z39 1)⟩,⟨Z1039,Z4706,(R Z7627 u116 116),Z1039⟩,⟨(R Z2024 u104 104),Z5440,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2849 127),Z6314,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z3880,(R (R Z7155 u104 104) u116 116),(R u102 (R u70 Z288 70) 102)⟩,⟨Z1277,(R (R Z4852 u96 96) u106 106),(R Z7713 u104 104),Z1277⟩,⟨Z2229,(R Z5747 u96 96),Z2229,Z2229⟩,⟨Z3086,Z6510,Z3086,Z3086⟩⟩,⟨⟨(R u76 Z593 76),(R Z4192 u20 20),(R Z7244 u82 82),(R u76 Z593 76)⟩,⟨Z1471,Z5168,(R Z7819 u104 104),Z1471⟩,⟨Z2401,Z5986,Z2401,Z2401⟩,⟨(R u63 Z3237 63),Z6624,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4488 u106 106),(R (R Z7380 u104 104) u116 116),(R u15 Z741 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5300 u20 20),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2608 49),(R Z6188 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3465,(R Z6752 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,Z7097,(R u65 Z115 65)⟩,⟨(R u24 Z1077 24),(R Z4757 u96 96),Z7646,(R u24 Z1077 24)⟩,⟨Z2095,Z5500,Z2095,Z2095⟩,⟨(R (R Z2909 u88 88) u104 104),Z6408,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z341 79),Z3986,(R Z7173 u82 82),(R u79 Z341 79)⟩,⟨(R u26 Z1298 26),(R Z4886 u106 106),Z7729,(R u26 Z1298 26)⟩,⟨(R u76 Z2275 76),Z5828,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3119 u116 116),(R Z6542 u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u76 Z614 76),(R Z4270 u96 96),(R Z7267 u82 82),(R u76 Z614 76)⟩,⟨Z1503,Z5189,Z7839,Z1503⟩,⟨(R Z2501 u104 104),Z6022,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3258 127),(R Z6647 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z758,(R Z4534 u96 96),(R Z7441 u116 116),Z758⟩,⟨Z1808,Z5324,Z1808,Z1808⟩,⟨(R u49 Z2707 49),(R Z6212 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3551,(R Z6815 u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3769,Z7114,(R u76 Z175 76)⟩,⟨(R u24 Z1130 24),(R Z4782 u20 20),(R Z7669 u104 104),(R u24 Z1130 24)⟩,⟨Z2138,Z5648,Z2138,Z2138⟩,⟨Z2961,(R Z6438 u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z414 1),Z4030,(R (R Z7195 u82 82) u104 104),(R u1 Z414 1)⟩,⟨Z1356,(R Z5058 u20 20),(R Z7753 u104 104),Z1356⟩,⟨Z2319,(R Z5847 u106 106),Z2319,Z2319⟩,⟨(R u127 Z3165 127),Z6567,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4328 u96 96),(R Z7285 u82 82),(R u79 Z657 79)⟩,⟨(R u26 Z1519 26),(R Z5218 u20 20),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2527 113),Z6126,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3274 63),(R Z6679 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4632,(R Z7571 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1893 u38 38),(R (R Z5366 u96 96) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2768,Z6242,Z2768,Z2768⟩,⟨Z3615,Z6833,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3670,Z6877,(R u65 Z24 65)⟩,⟨Z967,Z4678,Z7603,Z967⟩,⟨(R u102 (R u70 Z1970 70) 102),Z5406,(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,⟨(R u102 Z2799 102),(R Z6284 u116 116),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3860,Z7135,(R u65 Z237 65)⟩,⟨(R u24 Z1197 24),Z4811,Z7695,(R u24 Z1197 24)⟩,⟨Z2158,(R (R Z5734 u96 96) u106 106),Z2158,Z2158⟩,⟨(R u127 Z3045 127),(R Z6484 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z512,(R Z4164 u106 106),(R Z7232 u82 82),Z512⟩,⟨Z1429,(R Z5091 u96 96),Z7786,Z1429⟩,⟨(R Z2370 u38 38),(R Z5942 u116 116),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3220,(R Z6603 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u70 Z715 70),(R Z4442 u106 106),Z7347,(R u70 Z715 70)⟩,⟨Z1659,(R (R Z5266 u20 20) u96 96),Z1659,Z1659⟩,⟨(R u49 Z2548 49),Z6163,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3359,Z6735,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3708,(R Z7049 u82 82),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1052,Z4714,Z7632,Z1052⟩,⟨Z2029,(R (R Z5457 u96 96) u106 106),Z2029,Z2029⟩,⟨Z2859,Z6328,Z2859,Z2859⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z3885,Z7159,(R u102 (R u70 Z292 70) 102)⟩,⟨(R Z1285 u90 90),(R Z4856 u96 96),(R Z7717 u104 104),(R Z1285 u90 90)⟩,⟨Z2238,(R Z5751 u96 96),Z2238,Z2238⟩,⟨Z3093,Z6518,Z3093,Z3093⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z4212 u20 20) u96 96),(R Z7249 u82 82),(R u76 Z601 76)⟩,⟨Z1482,(R Z5174 u106 106),(R (R Z7824 u104 104) u116 116),Z1482⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5996,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3242 63),(R Z6631 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4496,Z7390,(R u79 Z745 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5305 u20 20),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2634 113),(R Z6194 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3491,(R Z6760 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3745,Z7102,(R u65 Z126 65)⟩,⟨Z1083,Z4765,Z7650,Z1083⟩,⟨Z2107,Z5506,Z2107,Z2107⟩,⟨(R u49 Z2920 49),Z6414,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z349,Z3998,(R (R Z7181 u82 82) u104 104),Z349⟩,⟨(R u26 Z1302 26),Z4890,(R Z7734 u104 104),(R u26 Z1302 26)⟩,⟨(R u100 Z2285 100),Z5832,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3124,Z6548,Z3124,Z3124⟩⟩,⟨⟨Z618,Z4296,(R (R Z7273 u82 82) u104 104),Z618⟩,⟨(R u26 Z1507 26),(R (R Z5197 u20 20) u96 96),(R Z7846 u116 116),(R u26 Z1507 26)⟩,⟨(R Z2505 u104 104),Z6028,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3262 127),(R Z6652 u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4542 u96 96),(R Z7446 u104 104),(R u15 Z766 15)⟩,⟨(R u100 Z1853 100),(R Z5345 u106 106),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2732 113),(R Z6219 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3572,Z6819,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3794,Z7118,(R u76 Z181 76)⟩,⟨Z1167,(R Z4788 u96 96),Z7673,Z1167⟩,⟨Z2142,(R Z5660 u96 96),Z2142,Z2142⟩,⟨(R u26 Z2978 26),Z6443,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z437 65),Z4038,(R Z7200 u82 82),(R u65 Z437 65)⟩,⟨Z1369,(R Z5068 u20 20),Z7757,Z1369⟩,⟨Z2343,(R Z5851 u106 106),Z2343,Z2343⟩,⟨Z3194,Z6572,Z3194,Z3194⟩⟩,⟨⟨Z671,Z4348,(R Z7289 u82 82),Z671⟩,⟨Z1536,(R (R Z5236 u20 20) u96 96),Z1536,Z1536⟩,⟨(R u113 Z2531 113),Z6131,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3295 127),Z6688,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z887 u20 20),Z4638,Z7577,(R Z887 u20 20)⟩,⟨(R u102 Z1899 102),(R Z5370 u96 96),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2777 u38 38),Z6250,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3620,Z6837,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,Z6847,(R u1 Z4 1)⟩,⟨Z948,(R Z4652 u106 106),Z7584,Z948⟩,⟨Z1911,Z5393,Z1911,Z1911⟩,⟨(R u102 Z2787 102),Z6260,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u100 Z186 100),Z3810,Z7124,(R u100 Z186 100)⟩,⟨(R Z1177 u88 88),Z4795,(R Z7679 u116 116),(R Z1177 u88 88)⟩,⟨Z2147,(R Z5690 u106 106),Z2147,Z2147⟩,⟨Z3002,Z6452,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z449 65),(R Z4122 u20 20),(R (R Z7220 u82 82) u104 104),(R u65 Z449 65)⟩,⟨Z1388,Z5075,(R Z7763 u116 116),Z1388⟩,⟨Z2349,Z5857,Z2349,Z2349⟩,⟨Z3199,Z6584,Z3199,Z3199⟩⟩,⟨⟨(R Z695 u6 6),Z4358,Z7305,(R Z695 u6 6)⟩,⟨(R Z1550 u96 96),(R (R Z5247 u20 20) u96 96),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2536 113),(R Z6143 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,Z6700,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3686,(R Z6882 u116 116),(R u65 Z30 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z4690,(R Z7613 u104 104),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z1989,Z5412,Z1989,Z1989⟩,⟨(R u63 Z2826 63),Z6298,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z3868,Z7144,(R u102 (R u70 Z277 70) 102)⟩,⟨(R u24 (R Z1207 u20 20) 24),Z4835,Z7703,(R u24 (R Z1207 u20 20) 24)⟩,⟨Z2204,(R Z5739 u96 96),Z2204,Z2204⟩,⟨(R u127 Z3057 127),Z6496,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4176,(R Z7237 u82 82),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1452,Z5135,(R Z7802 u104 104),Z1452⟩,⟨(R u102 Z2383 102),(R Z5964 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3225,Z6612,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z727 15),Z4466,Z7352,(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5292 u20 20) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2573 113),(R Z6172 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3420,Z6742,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3725,(R Z7061 u104 104),(R u65 Z70 65)⟩,⟨Z1069,Z4724,Z7637,Z1069⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5462 u96 96),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u24 Z2872 24),(R Z6340 u116 116),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3946 u106 106),Z7165,(R u15 Z309 15)⟩,⟨(R u26 Z1291 26),Z4878,Z7722,(R u26 Z1291 26)⟩,⟨Z2245,(R Z5821 u106 106),Z2245,Z2245⟩,⟨Z3101,Z6528,Z3101,Z3101⟩⟩,⟨⟨(R u76 Z606 76),(R Z4242 u20 20),(R (R Z7254 u82 82) u116 116),(R u76 Z606 76)⟩,⟨Z1495,Z5179,(R Z7829 u104 104),Z1495⟩,⟨Z2454,(R Z6004 u104 104),Z2454,Z2454⟩,⟨(R u127 Z3251 127),(R Z6638 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4510,Z7426,(R u79 Z750 79)⟩,⟨(R Z1788 u36 36),(R Z5311 u20 20),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6202 u82 82),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3501,Z6781,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z7107,Z141⟩,⟨Z1094,(R (R Z4773 u20 20) u96 96),Z7658,Z1094⟩,⟨Z2125,(R Z5604 u96 96),Z2125,Z2125⟩,⟨(R u113 Z2946 113),(R Z6423 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4008 u96 96),(R Z7187 u82 82),(R u24 Z372 24)⟩,⟨(R u26 Z1307 26),Z4897,Z7744,(R u26 Z1307 26)⟩,⟨Z2303,(R Z5838 u106 106),Z2303,Z2303⟩,⟨(R u127 Z3151 127),(R Z6558 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4306,(R Z7278 u82 82),(R u15 Z630 15)⟩,⟨(R u26 Z1512 26),(R Z5204 u20 20),(R Z7852 u116 116),(R u26 Z1512 26)⟩,⟨(R u49 Z2515 49),Z6108,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3267 63),(R Z6664 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4552 u96 96),(R Z7472 u104 104),(R u79 Z788 79)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5352 u96 96),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u113 Z2744 113),(R Z6226 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3589,Z6825,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3645,(R Z6864 u104 104),(R u1 Z9 1)⟩,⟨Z952,(R Z4660 u106 106),(R Z7590 u104 104),Z952⟩,⟨(R u102 (R u70 Z1957 70) 102),(R Z5399 u106 106),(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u102 Z2791 102),Z6272,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3817,Z7128,(R u1 Z213 1)⟩,⟨(R u24 Z1184 24),Z4800,Z7687,(R u24 Z1184 24)⟩,⟨Z2151,(R (R Z5725 u96 96) u106 106),Z2151,Z2151⟩,⟨(R (R Z3015 u90 90) u106 106),Z6464,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z459,Z4138,(R (R Z7224 u82 82) u116 116),Z459⟩,⟨Z1393,(R Z5081 u106 106),(R Z7767 u116 116),Z1393⟩,⟨Z2355,Z5864,Z2355,Z2355⟩,⟨Z3208,(R Z6592 u116 116),Z3208,Z3208⟩⟩,⟨⟨Z703,Z4366,(R Z7325 u104 104),Z703⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5257 u20 20),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,Z6150,Z2541,Z2541⟩,⟨Z3327,(R Z6706 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3692,(R Z7041 u82 82),Z35⟩,⟨Z1025,Z4698,(R Z7617 u104 104),Z1025⟩,⟨Z2003,Z5416,Z2003,Z2003⟩,⟨(R u127 Z2841 127),Z6310,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u70 Z284 70),Z3876,(R Z7152 u104 104),(R u70 Z284 70)⟩,⟨Z1261,Z4845,(R Z7709 u116 116),Z1261⟩,⟨Z2214,(R Z5744 u96 96),Z2214,Z2214⟩,⟨Z3068,Z6504,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z555 79),Z4188,(R (R Z7241 u82 82) u104 104),(R u79 Z555 79)⟩,⟨Z1468,(R Z5145 u96 96),Z7811,Z1468⟩,⟨Z2390,Z5972,Z2390,Z2390⟩,⟨Z3229,(R Z6619 u116 116),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z732 15),Z4482,Z7360,(R u15 Z732 15)⟩,⟨Z1712,(R (R Z5296 u20 20) u106 106),Z1712,Z1712⟩,⟨(R u49 Z2596 49),(R Z6182 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3458,Z6747,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,Z7080,(R u1 Z91 1)⟩,⟨Z1074,(R Z4751 u20 20),Z7641,Z1074⟩,⟨Z2083,(R Z5489 u106 106),Z2083,Z2083⟩,⟨(R (R Z2906 u104 104) u116 116),Z6404,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z334 79),Z3978,(R Z7170 u116 116),(R u79 Z334 79)⟩,⟨(R u26 Z1295 26),(R Z4883 u106 106),Z7726,(R u26 Z1295 26)⟩,⟨(R (R Z2264 u12 12) u36 36),Z5825,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3113,Z6536,Z3113,Z3113⟩⟩,⟨⟨(R u76 Z611 76),Z4254,(R Z7261 u82 82),(R u76 Z611 76)⟩,⟨Z1500,Z5186,Z7833,Z1500⟩,⟨Z2477,(R Z6018 u116 116),Z2477,Z2477⟩,⟨(R u127 Z3255 127),(R (R Z6643 u104 104) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4526 u96 96) u106 106),Z7436,(R u79 Z754 79)⟩,⟨(R u100 Z1798 100),(R Z5320 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2700,(R (R Z6207 u82 82) u104 104),Z2700,Z2700⟩,⟨Z3525,Z6808,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3764,(R Z7111 u104 104),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u70 Z1122 70),(R Z4779 u20 20),Z7666,(R u70 Z1122 70)⟩,⟨(R Z2134 u106 106),Z5638,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2955 113),Z6432,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u70 Z390 70),(R Z4024 u106 106),(R Z7192 u82 82),(R u70 Z390 70)⟩,⟨Z1341,Z4901,(R Z7749 u104 104),Z1341⟩,⟨Z2316,(R Z5844 u106 106),Z2316,Z2316⟩,⟨(R u127 Z3162 127),Z6563,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4318,(R Z7282 u82 82),(R u79 Z647 79)⟩,⟨Z1516,(R Z5209 u20 20),Z1516,Z1516⟩,⟨(R u49 Z2524 49),Z6120,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3271 63),Z6672,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4626,(R Z7486 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1886,Z5361,Z1886,Z1886⟩,⟨Z2762,(R Z6231 u82 82),Z2762,Z2762⟩,⟨Z3596,Z6830,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,Z6869,(R u65 Z21 65)⟩,⟨Z964,(R Z4670 u106 106),Z7595,Z964⟩,⟨(R u102 Z1967 102),Z5403,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2796 102),Z6280,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3854,Z7132,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u24 Z1191 24),Z4808,Z7692,(R u24 Z1191 24)⟩,⟨Z2155,(R Z5729 u96 96),Z2155,Z2155⟩,⟨(R u63 Z3024 63),Z6480,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4148 u96 96),(R Z7229 u82 82),(R u76 Z486 76)⟩,⟨Z1401,Z5085,(R Z7781 u104 104),Z1401⟩,⟨Z2364,Z5883,Z2364,Z2364⟩,⟨Z3215,Z6598,Z3215,Z3215⟩⟩,⟨⟨Z709,(R Z4428 u96 96),Z7343,Z709⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5263 u20 20) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2545 49),(R Z6159 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3353,Z6712,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3699,(R (R Z7046 u82 82) u104 104),(R u1 Z43 1)⟩,⟨Z1046,Z4708,Z7629,Z1046⟩,⟨(R Z2025 u104 104),(R Z5447 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2850 127),Z6316,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z3881,(R Z7156 u104 104),(R u102 (R u70 Z289 70) 102)⟩,⟨Z1280,(R Z4853 u96 96),(R Z7714 u104 104),Z1280⟩,⟨Z2230,(R Z5748 u96 96),Z2230,Z2230⟩,⟨Z3087,Z6512,Z3087,Z3087⟩⟩,⟨⟨(R u76 Z594 76),(R Z4194 u20 20),(R (R Z7245 u82 82) u116 116),(R u76 Z594 76)⟩,⟨Z1478,Z5169,(R (R Z7820 u104 104) u116 116),Z1478⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5988,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3238 63),Z6627,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4490,(R Z7381 u104 104),(R u79 Z742 79)⟩,⟨(R Z1736 u36 36),(R Z5301 u20 20),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2610 49),(R Z6190 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,(R Z6753 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3741,Z7099,(R u65 Z116 65)⟩,⟨(R u24 Z1078 24),Z4760,Z7647,(R u24 Z1078 24)⟩,⟨Z2096,Z5503,Z2096,Z2096⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6410,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z343 79),Z3988,(R Z7176 u82 82),(R u79 Z343 79)⟩,⟨(R u26 Z1299 26),(R Z4887 u106 106),(R Z7730 u116 116),(R u26 Z1299 26)⟩,⟨(R u100 Z2276 100),Z5829,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R Z3121 u116 116),(R Z6543 u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4272 u96 96),(R (R Z7269 u82 82) u116 116),(R u76 Z615 76)⟩,⟨Z1504,(R Z5193 u20 20),(R Z7841 u116 116),Z1504⟩,⟨(R Z2502 u104 104),Z6023,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3259 127),(R Z6648 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4536 u96 96),Z7442,(R u15 Z760 15)⟩,⟨Z1817,Z5325,Z1817,Z1817⟩,⟨(R u49 Z2717 49),(R Z6214 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3553,Z6816,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3773,(R Z7115 u116 116),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u24 Z1133 24),(R Z4783 u20 20),(R (R Z7670 u104 104) u116 116),(R u24 Z1133 24)⟩,⟨Z2139,(R (R Z5656 u96 96) u106 106),Z2139,Z2139⟩,⟨Z2965,(R Z6439 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z415 1),Z4032,(R Z7197 u82 82),(R u1 Z415 1)⟩,⟨Z1363,(R Z5061 u20 20),Z7754,Z1363⟩,⟨Z2321,(R Z5848 u106 106),Z2321,Z2321⟩,⟨(R u127 Z3166 127),Z6568,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4340,(R Z7286 u82 82),(R u79 Z658 79)⟩,⟨Z1520,(R Z5219 u20 20),Z1520,Z1520⟩,⟨(R u113 Z2528 113),Z6127,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3291 127),(R Z6680 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4634,Z7572,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1894 u38 38),(R Z5367 u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2774 u38 38),Z6244,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3616,Z6834,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R Z6878 u116 116),(R u65 Z25 65)⟩,⟨Z969,Z4680,Z7604,Z969⟩,⟨(R (R u102 Z1971 102) u104 104),Z5408,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2801,Z6286,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z238 65),Z3861,Z7136,(R u65 Z238 65)⟩,⟨(R u24 Z1198 24),Z4812,Z7696,(R u24 Z1198 24)⟩,⟨Z2159,(R (R Z5735 u96 96) u106 106),Z2159,Z2159⟩,⟨(R u127 Z3049 127),Z6488,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4166,(R Z7233 u82 82),(R u15 Z524 15)⟩,⟨(R u76 Z1430 76),Z5099,Z7790,(R u76 Z1430 76)⟩,⟨(R Z2373 u38 38),(R Z5943 u116 116),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3221,(R Z6604 u104 104),Z3221,Z3221⟩⟩,⟨⟨Z716,(R Z4444 u106 106),Z7348,Z716⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5267 u20 20) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),Z6164,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3395,Z6736,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,(R (R Z7050 u82 82) u116 116),(R u65 Z63 65)⟩,⟨Z1053,Z4716,Z7633,Z1053⟩,⟨Z2038,(R Z5458 u96 96),Z2038,Z2038⟩,⟨Z2860,Z6332,Z2860,Z2860⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z3886,(R Z7160 u116 116),(R u102 (R u70 Z293 70) 102)⟩,⟨(R Z1286 u90 90),(R Z4857 u96 96),Z7718,(R Z1286 u90 90)⟩,⟨Z2240,(R Z5817 u106 106),Z2240,Z2240⟩,⟨Z3094,Z6520,Z3094,Z3094⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4228 u20 20) u106 106),(R (R Z7250 u82 82) u104 104),(R u76 Z602 76)⟩,⟨Z1490,(R Z5175 u106 106),(R Z7825 u104 104),Z1490⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5998,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3247 63),(R Z6632 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4500,Z7412,(R u79 Z746 79)⟩,⟨Z1765,(R Z5307 u20 20),Z1765,Z1765⟩,⟨(R u113 Z2635 113),(R Z6195 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3493,(R (R Z6761 u82 82) u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3746,Z7103,(R u65 Z127 65)⟩,⟨Z1085,(R Z4768 u20 20),Z7651,Z1085⟩,⟨Z2108,Z5507,Z2108,Z2108⟩,⟨(R u49 Z2921 49),Z6416,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z353,Z4000,(R Z7182 u82 82),Z353⟩,⟨(R u26 Z1303 26),Z4891,Z7736,(R u26 Z1303 26)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z5833,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u63 Z3127 63),Z6551,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4298,(R (R Z7274 u82 82) u104 104),(R u15 Z619 15)⟩,⟨Z1508,(R Z5200 u20 20),(R Z7847 u116 116),Z1508⟩,⟨(R u49 Z2509 49),(R Z6102 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3263 127),Z6655,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4544 u96 96),(R Z7450 u116 116),(R u15 Z767 15)⟩,⟨(R u100 Z1859 100),Z5347,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2733 113),(R Z6220 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3574,Z6821,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3795,Z7119,(R u100 (R u76 Z182 76) 100)⟩,⟨Z1168,Z4791,Z7674,Z1168⟩,⟨Z2143,(R Z5662 u96 96),Z2143,Z2143⟩,⟨(R u26 Z2981 26),Z6444,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z440 65),Z4040,(R Z7201 u82 82),(R u65 Z440 65)⟩,⟨Z1370,(R Z5069 u20 20),Z7758,Z1370⟩,⟨Z2344,Z5853,Z2344,Z2344⟩,⟨Z3195,(R Z6574 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z690,Z4350,(R (R Z7290 u82 82) u116 116),Z690⟩,⟨Z1546,(R Z5241 u20 20),Z1546,Z1546⟩,⟨(R u113 Z2532 113),Z6132,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3296 127),(R Z6691 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z917,Z4644,Z7578,Z917⟩,⟨(R u102 Z1900 102),(R Z5371 u96 96),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2778 u38 38),Z6252,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3632,Z6838,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,Z6852,(R u1 Z6 1)⟩,⟨Z949,(R Z4654 u106 106),(R Z7585 u116 116),Z949⟩,⟨Z1923,Z5394,Z1923,Z1923⟩,⟨Z2788,Z6264,Z2788,Z2788⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z3811,(R Z7125 u116 116),(R u100 (R u76 Z187 76) 100)⟩,⟨(R Z1179 u88 88),Z4796,Z7680,(R Z1179 u88 88)⟩,⟨Z2148,Z5693,Z2148,Z2148⟩,⟨(R Z3012 u106 106),Z6454,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z450 65),Z4126,(R Z7221 u82 82),(R u65 Z450 65)⟩,⟨Z1389,Z5076,Z7764,Z1389⟩,⟨Z2351,Z5858,Z2351,Z2351⟩,⟨Z3200,Z6588,Z3200,Z3200⟩⟩,⟨⟨(R Z696 u6 6),Z4360,Z7321,(R Z696 u6 6)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5251 u20 20) u106 106),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2537 113),(R Z6144 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,(R Z6702 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,(R Z7037 u82 82),(R u65 Z31 65)⟩,⟨(R (R Z1020 u82 82) u116 116),Z4692,(R Z7614 u104 104),(R (R Z1020 u82 82) u116 116)⟩,⟨Z1999,Z5413,Z1999,Z1999⟩,⟨(R u127 Z2834 127),Z6302,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u70 Z281 70),Z3873,Z7146,(R u70 Z281 70)⟩,⟨(R u24 (R Z1208 u20 20) 24),Z4836,Z7706,(R u24 (R Z1208 u20 20) 24)⟩,⟨Z2209,(R Z5740 u96 96),Z2209,Z2209⟩,⟨(R u127 Z3061 127),Z6498,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4182,(R Z7238 u82 82),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1464,Z5137,Z7803,Z1464⟩,⟨Z2384,Z5966,Z2384,Z2384⟩,⟨Z3226,Z6615,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z728 15),Z4468,(R Z7355 u104 104),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5293 u20 20) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2575 113),(R Z6174 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3451,Z6744,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3726,Z7062,Z88⟩,⟨Z1070,Z4726,Z7638,Z1070⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5463 u96 96),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u24 Z2874 24),Z6342,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u15 Z320 15),Z3951,Z7166,(R u15 Z320 15)⟩,⟨(R u26 Z1292 26),Z4880,Z7723,(R u26 Z1292 26)⟩,⟨Z2248,(R Z5822 u106 106),Z2248,Z2248⟩,⟨Z3107,Z6532,Z3107,Z3107⟩⟩,⟨⟨(R u76 Z607 76),(R Z4244 u20 20),(R Z7255 u82 82),(R u76 Z607 76)⟩,⟨Z1496,Z5181,(R (R Z7830 u104 104) u116 116),Z1496⟩,⟨Z2465,Z6008,Z2465,Z2465⟩,⟨(R u127 Z3252 127),(R Z6639 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4512,Z7429,(R u79 Z751 79)⟩,⟨(R Z1789 u36 36),(R Z5312 u20 20),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6203 u82 82),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3505,Z6782,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3761,Z7108,(R (R Z163 u12 12) u36 36)⟩,⟨(R u70 Z1110 70),(R Z4776 u20 20),Z7662,(R u70 Z1110 70)⟩,⟨(R Z2130 u106 106),(R Z5605 u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2947 113),(R Z6424 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u24 Z373 24),Z4018,(R Z7189 u82 82),(R u24 Z373 24)⟩,⟨(R u26 Z1308 26),Z4898,(R Z7745 u116 116),(R u26 Z1308 26)⟩,⟨Z2304,(R Z5839 u106 106),Z2304,Z2304⟩,⟨(R u127 Z3152 127),(R Z6559 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4308,(R Z7279 u82 82),(R u15 Z634 15)⟩,⟨(R u26 Z1513 26),(R Z5205 u20 20),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2516 49),Z6110,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3268 63),Z6667,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4621 u106 106),Z7475,(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z5356 u106 106),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u113 Z2745 113),(R Z6227 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3591,(R Z6826 u116 116),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,(R (R Z6866 u104 104) u116 116),(R u1 Z18 1)⟩,⟨Z960,(R Z4662 u106 106),Z7592,Z960⟩,⟨(R u102 Z1958 102),(R Z5400 u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2793 102),Z6274,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3823,Z7129,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u24 Z1185 24),(R Z4802 u96 96),Z7688,(R u24 Z1185 24)⟩,⟨Z2152,(R Z5726 u96 96),Z2152,Z2152⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6467 u104 104),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z466,Z4140,(R Z7225 u82 82),Z466⟩,⟨Z1394,Z5082,Z7768,Z1394⟩,⟨Z2358,Z5865,Z2358,Z2358⟩,⟨Z3210,Z6594,Z3210,Z3210⟩⟩,⟨⟨(R u70 Z705 70),Z4368,Z7331,(R u70 Z705 70)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5260 u20 20) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),Z6152,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3328,(R Z6707 u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3694,(R Z7042 u82 82),(R u1 Z37 1)⟩,⟨Z1026,Z4700,(R Z7624 u116 116),Z1026⟩,⟨Z2016,(R Z5432 u96 96),Z2016,Z2016⟩,⟨(R u127 Z2846 127),Z6311,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z3878,(R Z7153 u104 104),(R u102 (R u70 Z286 70) 102)⟩,⟨Z1273,Z4846,Z7710,Z1273⟩,⟨Z2217,(R Z5745 u96 96),Z2217,Z2217⟩,⟨Z3071,(R Z6507 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z556 79),(R Z4190 u20 20),(R Z7242 u82 82),(R u79 Z556 79)⟩,⟨Z1469,(R Z5147 u96 96),(R Z7812 u116 116),Z1469⟩,⟨(R u102 Z2394 102),Z5980,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3232 63),(R Z6620 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4484,Z7361,(R u15 Z734 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5297 u20 20) u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2597 49),(R Z6184 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3460,(R Z6749 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,Z7095,(R u1 Z92 1)⟩,⟨Z1075,Z4752,Z7642,Z1075⟩,⟨Z2084,(R Z5491 u106 106),Z2084,Z2084⟩,⟨(R (R Z2907 u88 88) u116 116),Z6406,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z335 79),Z3980,(R Z7171 u116 116),(R u79 Z335 79)⟩,⟨(R u26 Z1296 26),(R Z4884 u106 106),(R Z7727 u116 116),(R u26 Z1296 26)⟩,⟨(R (R Z2268 u12 12) u36 36),Z5826,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3116,Z6539,Z3116,Z3116⟩⟩,⟨⟨(R u76 Z612 76),Z4262,(R Z7263 u82 82),(R u76 Z612 76)⟩,⟨(R u26 Z1501 26),Z5187,Z7836,(R u26 Z1501 26)⟩,⟨Z2478,(R Z6019 u116 116),Z2478,Z2478⟩,⟨(R u127 Z3256 127),(R (R Z6644 u104 104) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4528 u96 96) u106 106),(R Z7437 u104 104),(R u79 Z755 79)⟩,⟨(R u100 Z1799 100),Z5322,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2701 49),(R (R Z6208 u82 82) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3546,(R Z6811 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z3765,Z7112,(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4780 u20 20),(R Z7667 u104 104),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2135,Z5639,Z2135,Z2135⟩,⟨(R u113 Z2956 113),Z6434,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4026,(R Z7193 u82 82),(R (R Z404 u88 88) u104 104)⟩,⟨Z1343,Z4902,(R (R Z7751 u104 104) u116 116),Z1343⟩,⟨Z2317,(R Z5845 u106 106),Z2317,Z2317⟩,⟨(R u127 Z3163 127),Z6564,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4320,(R Z7283 u82 82),(R u79 Z648 79)⟩,⟨(R u26 Z1517 26),(R (R Z5211 u20 20) u96 96),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2525 113),Z6122,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),Z6675,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4628,Z7488,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1891,Z5362,Z1891,Z1891⟩,⟨Z2764,(R Z6232 u82 82),Z2764,Z2764⟩,⟨Z3613,Z6831,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,Z6873,(R u65 Z22 65)⟩,⟨Z965,(R Z4672 u106 106),Z7596,Z965⟩,⟨(R u102 (R u70 Z1968 70) 102),Z5404,(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨Z2797,(R Z6282 u116 116),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z232 65),Z3858,Z7133,(R u65 Z232 65)⟩,⟨(R u24 Z1192 24),Z4809,Z7693,(R u24 Z1192 24)⟩,⟨Z2156,(R (R Z5732 u96 96) u106 106),Z2156,Z2156⟩,⟨(R u63 Z3025 63),(R Z6482 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z496 76),Z4160,(R Z7230 u82 82),(R u76 Z496 76)⟩,⟨(R u26 Z1407 26),Z5086,Z7782,(R u26 Z1407 26)⟩,⟨Z2367,Z5890,Z2367,Z2367⟩,⟨Z3216,Z6600,Z3216,Z3216⟩⟩,⟨⟨(R u70 Z711 70),Z4438,Z7345,(R u70 Z711 70)⟩,⟨(R u24 Z1617 24),(R (R Z5264 u20 20) u96 96),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2546 49),(R Z6160 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3355,(R Z6731 u82 82),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3701,(R Z7047 u82 82),(R u1 Z44 1)⟩,⟨Z1048,Z4710,(R Z7630 u116 116),Z1048⟩,⟨(R Z2027 u104 104),Z5451,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2852 127),Z6320,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u70 Z290 70),Z3882,(R Z7157 u104 104),(R u70 Z290 70)⟩,⟨(R Z1282 u90 90),(R Z4854 u96 96),(R (R Z7715 u104 104) u116 116),(R Z1282 u90 90)⟩,⟨Z2236,(R Z5749 u96 96),Z2236,Z2236⟩,⟨Z3091,Z6514,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z595 76),(R Z4206 u20 20),(R Z7246 u82 82),(R u76 Z595 76)⟩,⟨Z1480,(R Z5172 u106 106),(R Z7821 u104 104),Z1480⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5992,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3239 63),Z6628,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4492,(R Z7382 u104 104),(R u79 Z743 79)⟩,⟨(R Z1737 u38 38),(R Z5303 u20 20),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2632 113),(R Z6191 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3488,(R Z6754 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3742,(R Z7100 u104 104),(R u65 Z117 65)⟩,⟨(R u24 Z1080 24),(R Z4761 u106 106),Z7648,(R u24 Z1080 24)⟩,⟨Z2104,Z5504,Z2104,Z2104⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6411,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z344 79),Z3990,(R Z7177 u82 82),(R u79 Z344 79)⟩,⟨(R u26 Z1300 26),(R Z4888 u106 106),(R Z7731 u116 116),(R u26 Z1300 26)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z5830,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R Z3122 u116 116),(R Z6544 u104 104),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u76 Z616 76),(R Z4288 u106 106),(R Z7270 u82 82),(R u76 Z616 76)⟩,⟨(R u26 Z1505 26),(R Z5195 u20 20),Z7842,(R u26 Z1505 26)⟩,⟨Z2503,Z6024,Z2503,Z2503⟩,⟨(R u127 Z3260 127),(R Z6650 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4538 u96 96),Z7443,(R u15 Z761 15)⟩,⟨(R u100 Z1846 100),Z5326,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2719 49),(R Z6216 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3563,Z6817,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3774,Z7116,(R u100 Z177 100)⟩,⟨(R u24 Z1135 24),Z4784,(R Z7671 u104 104),(R u24 Z1135 24)⟩,⟨Z2140,(R Z5657 u96 96),Z2140,Z2140⟩,⟨Z2971,(R Z6440 u116 116),Z2971,Z2971⟩⟩,⟨⟨(R u1 Z426 1),Z4034,(R Z7198 u82 82),(R u1 Z426 1)⟩,⟨Z1364,(R (R Z5062 u20 20) u96 96),Z7755,Z1364⟩,⟨Z2326,(R Z5849 u106 106),Z2326,Z2326⟩,⟨Z3177,Z6570,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z659 79),(R Z4344 u106 106),(R (R Z7287 u82 82) u116 116),(R u79 Z659 79)⟩,⟨Z1534,(R Z5220 u20 20),Z1534,Z1534⟩,⟨(R u113 Z2529 113),Z6128,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3292 127),Z6683,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4636,(R Z7575 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1896 u38 38),(R Z5368 u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2775,Z6246,Z2775,Z2775⟩,⟨Z3618,Z6835,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3682,Z6879,(R u65 Z27 65)⟩,⟨Z1004,Z4682,(R Z7609 u116 116),Z1004⟩,⟨Z1977,Z5409,Z1977,Z1977⟩,⟨Z2806,Z6288,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),Z3863,(R Z7138 u104 104),(R u65 Z239 65)⟩,⟨(R u24 Z1202 24),(R Z4827 u96 96),(R Z7698 u104 104),(R u24 Z1202 24)⟩,⟨Z2189,(R (R Z5736 u96 96) u106 106),Z2189,Z2189⟩,⟨(R u127 Z3050 127),Z6490,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4168,(R Z7234 u82 82),(R u15 Z531 15)⟩,⟨(R u76 Z1440 76),(R Z5127 u96 96),(R Z7791 u116 116),(R u76 Z1440 76)⟩,⟨(R u102 Z2376 102),Z5958,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3222,Z6607,Z3222,Z3222⟩⟩,⟨⟨(R u70 Z717 70),Z4448,Z7349,(R u70 Z717 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5286 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2550 49),Z6166,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3397,Z6737,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3718,(R Z7051 u82 82),(R u65 Z65 65)⟩,⟨Z1058,Z4718,Z7634,Z1058⟩,⟨Z2039,(R Z5459 u96 96),Z2039,Z2039⟩,⟨(R u24 Z2863 24),Z6334,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u70 Z294 70),Z3902,Z7162,(R u70 Z294 70)⟩,⟨Z1287,(R Z4858 u96 96),Z7719,Z1287⟩,⟨Z2241,(R Z5818 u106 106),Z2241,Z2241⟩,⟨Z3095,(R Z6524 u116 116),Z3095,Z3095⟩⟩,⟨⟨(R u76 Z603 76),(R Z4234 u20 20),(R Z7251 u82 82),(R u76 Z603 76)⟩,⟨Z1491,(R Z5176 u106 106),(R Z7826 u104 104),Z1491⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6000,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),(R Z6633 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4502,Z7413,(R u79 Z747 79)⟩,⟨Z1783,(R Z5308 u20 20),Z1783,Z1783⟩,⟨(R u113 Z2636 113),(R Z6196 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3495,(R Z6762 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R Z7104 u116 116),(R u65 Z128 65)⟩,⟨(R u24 Z1087 24),(R Z4769 u20 20),(R Z7653 u104 104),(R u24 Z1087 24)⟩,⟨Z2109,Z5593,Z2109,Z2109⟩,⟨(R u49 Z2932 49),Z6418,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z360,Z4002,(R Z7183 u82 82),Z360⟩,⟨(R u26 Z1304 26),Z4892,Z7737,(R u26 Z1304 26)⟩,⟨(R u76 Z2287 76),Z5834,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3128 63),Z6552,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4300,(R (R (R Z7275 u82 82) u104 104) u116 116),(R u15 Z620 15)⟩,⟨Z1509,(R (R Z5201 u20 20) u106 106),Z7848,Z1509⟩,⟨(R u49 Z2510 49),(R Z6103 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3264,Z6656,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z768 15),(R Z4546 u96 96),Z7451,(R u15 Z768 15)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z5348,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u113 Z2738 113),(R (R Z6222 u82 82) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3575,(R Z6822 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3797,Z7120,(R u100 Z183 100)⟩,⟨Z1171,(R Z4792 u106 106),Z7676,Z1171⟩,⟨Z2144,Z5683,Z2144,Z2144⟩,⟨(R u26 Z2984 26),Z6446,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z441 65),Z4044,(R Z7215 u82 82),(R u65 Z441 65)⟩,⟨Z1371,(R Z5070 u20 20),Z7759,Z1371⟩,⟨Z2345,Z5854,Z2345,Z2345⟩,⟨Z3196,(R Z6575 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R Z692 u6 6),Z4352,(R (R Z7291 u82 82) u116 116),(R Z692 u6 6)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5242 u20 20),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2533 113),Z6136,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3298 127),(R Z6692 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z939 u20 20),Z4646,(R Z7581 u104 104),(R Z939 u20 20)⟩,⟨(R u102 Z1901 102),(R Z5372 u96 96),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2779 u38 38),Z6254,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3633,(R Z6841 u104 104),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,Z6859,(R u1 Z7 1)⟩,⟨Z950,(R Z4656 u106 106),Z7586,Z950⟩,⟨(R u102 Z1955 102),(R Z5397 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u102 Z2789 102),(R Z6266 u104 104),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z194,Z3813,Z7126,Z194⟩,⟨(R Z1180 u88 88),Z4797,Z7684,(R Z1180 u88 88)⟩,⟨Z2149,Z5694,Z2149,Z2149⟩,⟨(R Z3013 u90 90),Z6456,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z452 65),Z4128,(R Z7222 u82 82),(R u65 Z452 65)⟩,⟨Z1390,(R Z5077 u96 96),Z7765,Z1390⟩,⟨Z2352,Z5859,Z2352,Z2352⟩,⟨Z3201,(R Z6590 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R Z697 u6 6),Z4362,Z7322,(R Z697 u6 6)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5254 u20 20),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),Z6146,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3322,(R Z6703 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R Z7038 u82 82),(R u65 Z32 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z4694,(R (R Z7615 u104 104) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2001,Z5414,Z2001,Z2001⟩,⟨(R u127 Z2837 127),Z6304,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3874,(R Z7149 u116 116),(R u102 (R u70 Z282 70) 102)⟩,⟨Z1235,(R Z4842 u106 106),Z7707,Z1235⟩,⟨Z2210,(R Z5741 u96 96),Z2210,Z2210⟩,⟨(R u127 Z3062 127),Z6500,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4184,(R Z7239 u82 82),(R u79 Z550 79)⟩,⟨Z1465,(R (R Z5141 u96 96) u106 106),Z7804,Z1465⟩,⟨(R u102 Z2388 102),Z5968,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3227,Z6616,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z730 15),(R Z4470 u96 96),Z7356,(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5294 u20 20) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6175 u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3452,(R Z6745 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3727,Z7067,(R u1 Z89 1)⟩,⟨Z1071,Z4728,Z7639,Z1071⟩,⟨(R (R Z2053 u36 36) u38 38),Z5484,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u24 Z2875 24),Z6346,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z328 79),Z3955,(R Z7167 u116 116),(R u79 Z328 79)⟩,⟨(R u26 Z1293 26),Z4881,(R Z7724 u116 116),(R u26 Z1293 26)⟩,⟨Z2254,Z5823,Z2254,Z2254⟩,⟨Z3109,Z6534,Z3109,Z3109⟩⟩,⟨⟨(R u76 Z608 76),(R Z4247 u20 20),(R Z7256 u82 82),(R u76 Z608 76)⟩,⟨Z1497,Z5183,(R (R Z7831 u104 104) u116 116),Z1497⟩,⟨Z2475,Z6012,Z2475,Z2475⟩,⟨(R u127 Z3253 127),(R Z6640 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4522 u96 96),Z7434,(R u79 Z752 79)⟩,⟨(R u100 Z1796 100),Z5314,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6204 u82 82),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3506,Z6791,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3762,Z7109,(R (R Z164 u20 20) u36 36)⟩,⟨Z1111,(R (R Z4777 u20 20) u106 106),(R Z7664 u116 116),Z1111⟩,⟨(R Z2131 u106 106),(R Z5635 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2952 113),Z6426,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z375 u6 6),Z4020,(R Z7190 u82 82),(R Z375 u6 6)⟩,⟨(R u26 Z1310 26),Z4899,Z7747,(R u26 Z1310 26)⟩,⟨Z2312,(R Z5840 u106 106),Z2312,Z2312⟩,⟨(R u127 Z3153 127),(R Z6560 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4310,(R (R Z7280 u82 82) u116 116),(R u79 Z645 79)⟩,⟨Z1514,(R Z5206 u20 20),Z1514,Z1514⟩,⟨(R u49 Z2517 49),Z6112,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3269 63),Z6668,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4622 u106 106),Z7481,(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z5359,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2750,(R Z6228 u82 82),Z2750,Z2750⟩,⟨Z3593,Z6827,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R Z6867 u104 104),(R u65 Z19 65)⟩,⟨Z961,(R Z4664 u106 106),Z7593,Z961⟩,⟨(R u102 (R u70 Z1959 70) 102),(R Z5401 u106 106),(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨Z2794,Z6276,Z2794,Z2794⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3830,(R Z7130 u104 104),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u24 Z1186 24),(R Z4806 u106 106),(R Z7690 u104 104),(R u24 Z1186 24)⟩,⟨Z2153,(R Z5727 u96 96),Z2153,Z2153⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6468 u104 104),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u26 Z478 26),Z4142,(R Z7226 u82 82),(R u26 Z478 26)⟩,⟨(R u26 Z1395 26),Z5083,Z7772,(R u26 Z1395 26)⟩,⟨Z2360,Z5869,Z2360,Z2360⟩,⟨Z3212,Z6595,Z3212,Z3212⟩⟩,⟨⟨(R u70 Z706 70),Z4422,(R Z7336 u104 104),(R u70 Z706 70)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5261 u20 20) u96 96) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),Z6154,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,(R Z6708 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,(R Z7043 u82 82),(R u1 Z38 1)⟩,⟨Z1027,Z4704,Z7626,Z1027⟩,⟨Z2022,(R Z5436 u106 106),Z2022,Z2022⟩,⟨(R u127 Z2847 127),Z6312,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u70 Z287 70),Z3879,(R Z7154 u104 104),(R u70 Z287 70)⟩,⟨Z1274,(R Z4851 u96 96),Z7711,Z1274⟩,⟨Z2218,(R Z5746 u96 96),Z2218,Z2218⟩,⟨Z3085,(R Z6508 u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z557 79),(R Z4191 u20 20),(R Z7243 u82 82),(R u79 Z557 79)⟩,⟨Z1470,Z5167,Z7814,Z1470⟩,⟨(R Z2397 u106 106),Z5982,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3235 63),Z6623,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4486 u106 106),(R Z7378 u104 104),(R u15 Z737 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5299 u20 20),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2598 49),(R Z6186 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3463,(R Z6751 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3737,Z7096,(R u1 Z104 1)⟩,⟨Z1076,Z4753,(R Z7645 u104 104),Z1076⟩,⟨Z2086,Z5496,Z2086,Z2086⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z6407,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z340 79),(R Z3982 u20 20),Z7172,(R u79 Z340 79)⟩,⟨(R u26 Z1297 26),(R Z4885 u106 106),Z7728,(R u26 Z1297 26)⟩,⟨(R u100 Z2273 100),Z5827,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R Z3118 u116 116),Z6540,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u76 Z613 76),Z4266,(R (R Z7265 u82 82) u104 104),(R u76 Z613 76)⟩,⟨Z1502,Z5188,(R Z7837 u116 116),Z1502⟩,⟨Z2479,(R Z6020 u116 116),Z2479,Z2479⟩,⟨(R u127 Z3257 127),(R Z6646 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4532 u96 96),Z7440,(R u79 Z757 79)⟩,⟨(R u100 Z1800 100),Z5323,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2706 49),(R Z6210 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3547,Z6814,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3767,Z7113,(R u100 Z174 100)⟩,⟨Z1129,(R Z4781 u20 20),(R Z7668 u104 104),Z1129⟩,⟨Z2137,Z5641,Z2137,Z2137⟩,⟨(R u113 Z2958 113),Z6436,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z406,Z4028,(R Z7194 u82 82),Z406⟩,⟨Z1355,(R Z5057 u20 20),(R Z7752 u104 104),Z1355⟩,⟨Z2318,(R Z5846 u106 106),Z2318,Z2318⟩,⟨(R u127 Z3164 127),Z6566,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4326 u96 96),(R (R Z7284 u82 82) u116 116),(R u79 Z656 79)⟩,⟨(R u26 Z1518 26),(R Z5214 u20 20),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2526 113),Z6124,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),Z6676,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4630,Z7567,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1892 u38 38),(R Z5365 u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2766,Z6236,Z2766,Z2766⟩,⟨Z3614,(R Z6832 u104 104),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,Z6874,(R u65 Z23 65)⟩,⟨Z966,Z4676,(R Z7598 u104 104),Z966⟩,⟨(R u102 (R u70 Z1969 70) 102),Z5405,(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R u102 Z2798 102),(R Z6283 u116 116),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3859,(R Z7134 u116 116),(R u65 Z233 65)⟩,⟨(R u24 Z1196 24),Z4810,(R Z7694 u116 116),(R u24 Z1196 24)⟩,⟨Z2157,(R (R Z5733 u96 96) u106 106),Z2157,Z2157⟩,⟨(R u63 Z3037 63),(R Z6483 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4162 u106 106),(R (R Z7231 u82 82) u104 104),(R (R Z510 u90 90) u106 106)⟩,⟨(R u76 Z1428 76),Z5087,Z7783,(R u76 Z1428 76)⟩,⟨(R Z2369 u38 38),Z5918,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3218,(R Z6602 u104 104),Z3218,Z3218⟩⟩,⟨⟨(R u70 Z714 70),Z4440,(R Z7346 u104 104),(R u70 Z714 70)⟩,⟨Z1629,(R (R Z5265 u20 20) u96 96),Z1629,Z1629⟩,⟨(R u49 Z2547 49),Z6162,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3357,Z6733,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,(R Z7048 u82 82),(R u1 Z45 1)⟩,⟨Z1051,Z4712,(R Z7631 u116 116),Z1051⟩,⟨(R Z2028 u104 104),(R Z5456 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2855,(R Z6323 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z3883,Z7158,(R u102 (R u70 Z291 70) 102)⟩,⟨(R Z1283 u90 90),(R Z4855 u96 96),(R Z7716 u104 104),(R Z1283 u90 90)⟩,⟨Z2237,(R Z5750 u96 96),Z2237,Z2237⟩,⟨Z3092,Z6516,Z3092,Z3092⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4210 u20 20) u96 96),(R Z7247 u82 82),(R u76 Z599 76)⟩,⟨Z1481,(R Z5173 u106 106),(R Z7822 u104 104),Z1481⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5994,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3240 63),(R Z6630 u104 104),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4494,Z7387,(R u79 Z744 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5304 u20 20),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2633 113),(R Z6192 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3489,(R (R Z6757 u82 82) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3743,Z7101,(R u65 Z118 65)⟩,⟨Z1081,Z4764,(R Z7649 u116 116),Z1081⟩,⟨Z2105,Z5505,Z2105,Z2105⟩,⟨Z2912,Z6412,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z346 79),Z3992,(R Z7178 u82 82),(R u79 Z346 79)⟩,⟨(R u26 Z1301 26),Z4889,Z7732,(R u26 Z1301 26)⟩,⟨(R u76 Z2278 76),Z5831,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3123 u116 116),Z6547,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u76 Z617 76),Z4292,(R (R Z7272 u82 82) u104 104),(R u76 Z617 76)⟩,⟨(R u26 Z1506 26),(R Z5196 u20 20),Z7845,(R u26 Z1506 26)⟩,⟨(R Z2504 u104 104),Z6026,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3261 127),(R Z6651 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4540 u96 96),Z7445,(R u15 Z762 15)⟩,⟨(R u100 Z1848 100),(R Z5341 u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2727 113),(R Z6218 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3566,Z6818,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3793,Z7117,(R u100 Z180 100)⟩,⟨Z1142,Z4786,(R Z7672 u104 104),Z1142⟩,⟨Z2141,(R Z5659 u96 96),Z2141,Z2141⟩,⟨Z2977,Z6442,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z434 65),Z4036,(R (R Z7199 u82 82) u116 116),(R u65 Z434 65)⟩,⟨Z1366,(R (R Z5066 u20 20) u106 106),(R Z7756 u116 116),Z1366⟩,⟨Z2342,(R Z5850 u106 106),Z2342,Z2342⟩,⟨Z3182,Z6571,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z660 79),Z4346,(R Z7288 u82 82),(R u79 Z660 79)⟩,⟨Z1535,(R Z5221 u20 20),Z1535,Z1535⟩,⟨(R u113 Z2530 113),Z6130,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),Z6684,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4637,Z7576,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1897,(R Z5369 u96 96),Z1897,Z1897⟩,⟨(R Z2776 u38 38),Z6248,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3619,(R Z6836 u116 116),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3683,Z6880,(R u65 Z28 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4684,Z7611,(R (R Z1017 u82 82) u88 88)⟩,⟨Z1978,Z5410,Z1978,Z1978⟩,⟨(R u63 Z2814 63),Z6290,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u70 Z275 70),Z3864,Z7139,(R u70 Z275 70)⟩,⟨(R u24 (R Z1204 u20 20) 24),Z4832,Z7700,(R u24 (R Z1204 u20 20) 24)⟩,⟨Z2191,(R (R Z5737 u96 96) u106 106),Z2191,Z2191⟩,⟨(R u127 Z3051 127),Z6492,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4170,(R (R Z7235 u82 82) u116 116),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5131 u106 106),Z7793,(R (R Z1442 u90 90) u96 96)⟩,⟨Z2377,Z5960,Z2377,Z2377⟩,⟨Z3223,Z6608,Z3223,Z3223⟩⟩,⟨⟨Z720,Z4456,(R Z7350 u116 116),Z720⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5288 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2551 49),Z6168,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3415,Z6738,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3719,(R Z7052 u82 82),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1063,Z4720,Z7635,Z1063⟩,⟨Z2040,(R Z5460 u96 96),Z2040,Z2040⟩,⟨(R u24 Z2866 24),Z6336,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z300,Z3926,Z7163,Z300⟩,⟨(R u26 Z1289 26),(R Z4876 u106 106),(R Z7720 u116 116),(R u26 Z1289 26)⟩,⟨Z2242,(R Z5819 u106 106),Z2242,Z2242⟩,⟨Z3096,Z6526,Z3096,Z3096⟩⟩,⟨⟨(R u76 Z604 76),(R Z4238 u20 20),(R Z7252 u82 82),(R u76 Z604 76)⟩,⟨Z1492,(R Z5177 u106 106),(R (R Z7827 u104 104) u116 116),Z1492⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6002 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),(R Z6635 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4504,(R Z7416 u104 104),(R u79 Z748 79)⟩,⟨(R Z1786 u36 36),(R Z5309 u20 20),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2668 u36 36),(R Z6198 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3496,(R Z6763 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,Z7105,(R u65 Z129 65)⟩,⟨(R u24 Z1089 24),(R Z4771 u20 20),Z7655,(R u24 Z1089 24)⟩,⟨Z2121,(R (R Z5601 u96 96) u106 106),Z2121,Z2121⟩,⟨(R u113 Z2940 113),Z6420,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u24 Z363 24),Z4004,(R Z7184 u82 82),(R u24 Z363 24)⟩,⟨(R u26 Z1305 26),Z4894,Z7740,(R u26 Z1305 26)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z5835,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u63 Z3136 63),Z6555,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4302,(R (R Z7276 u82 82) u104 104),(R u15 Z621 15)⟩,⟨Z1510,(R Z5202 u20 20),(R Z7849 u116 116),Z1510⟩,⟨(R u49 Z2511 49),(R Z6104 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3265 63),Z6660,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4548 u96 96),Z7464,(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5349,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u113 Z2739 113),(R (R Z6223 u82 82) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3578,Z6823,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3799,(R Z7121 u104 104),(R u76 Z184 76)⟩,⟨Z1174,Z4793,Z7677,Z1174⟩,⟨Z2145,Z5684,Z2145,Z2145⟩,⟨Z2986,Z6448,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z446 65),Z4046,(R Z7216 u82 82),(R u65 Z446 65)⟩,⟨Z1376,(R Z5072 u20 20),(R Z7760 u116 116),Z1376⟩,⟨Z2347,Z5855,Z2347,Z2347⟩,⟨Z3197,(R Z6576 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R Z693 u6 6),Z4354,(R Z7292 u82 82),(R Z693 u6 6)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5244 u20 20),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2534 113),Z6139,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3316 u96 96),Z6695,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R Z940 u20 20),Z4648,Z7582,(R Z940 u20 20)⟩,⟨(R u102 Z1905 102),(R Z5390 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2781,Z6256,Z2781,Z2781⟩,⟨Z3635,Z6842,Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35773 ok35773)
