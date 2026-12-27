import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s25130 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277173) (lf 57349) (lf 57349)) (node (lf 96218878664843) (lf 113263120072776) (lf 96218878664843) (lf 96218878664843)) (node (lf 15101190289) (lf 8707628889501600137224) (lf 15101190289) (lf 15101190289)) (lf 139104664576181)) (node (node (lf 1140957195) (lf 138550008840236) (lf 1140957195) (lf 1140957195)) (node (lf 102816619602099) (lf 1099000913752653832) (lf 102816619602099) (lf 102816619602099)) (node (lf 68725987057755) (lf 7748461250260765179916) (lf 68725987057755) (lf 68725987057755)) (lf 68727329235005)) (node (node (lf 7748434236364146507923) (lf 136355548954736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719541) (lf 1004418176765280294) (lf 106115288719541) (lf 106115288719541)) (node (lf 15638257863) (lf 8560280133385698639910) (lf 15638257863) (lf 15638257863)) (lf 17248821441)) (node (node (lf 778273) (lf 136350985551916) (lf 778273) (lf 778273)) (node (lf 12027736550504451858438) (lf 1044943978019749958) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7584211023) (lf 9003074085033454960744) (lf 7584211023) (lf 7584211023)) (lf 3440955))) (node (node (node (lf 73733) (lf 3539327) (lf 73733) (lf 73733)) (node (lf 1351139265865949226) (lf 138552290541646) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1522279352254488594) (lf 945830694041911304) (lf 1522279352254488594) (lf 1522279352254488594)) (lf 16712130775)) (node (node (lf 774704907479523466) (lf 138550545711156) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 64325255864371) (lf 1004411577950584844) (lf 64325255864371) (lf 64325255864371)) (node (lf 138553297944732) (lf 8707809035685718540300) (lf 138553297944732) (lf 138553297944732)) (lf 1139548161054703836)) (node (node (lf 1237015) (lf 7379535384781250838556) (lf 1237015) (lf 1237015)) (node (lf 1126004372998013082) (lf 1099000916034355242) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 136905372803303) (lf 891810587452342322) (lf 136905372803303) (lf 136905372803303)) (lf 3244301)) (node (node (lf 1237135) (lf 102266661453876) (lf 1237135) (lf 1237135)) (node (lf 7047028807) (lf 990907373118521426) (lf 7047028807) (lf 7047028807)) (lf 13577380161132323242088) (lf 3293509))) (node (node (node (lf 10134560903) (lf 7896017190651223769104) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594852390) (lf 9298276025712291807322) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1108007568553951430) (lf 8707908112678497615880) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 136905775554745)) (node (node (lf 7600842263877932630150) (lf 109964048269376) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443187381) (lf 860278798225293332) (lf 16443187381) (lf 16443187381)) (node (lf 843877) (lf 801722101559345172) (lf 843877) (lf 843877)) (lf 2105535)) (node (node (lf 12550627467) (lf 9298059818845317169180) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311901) (lf 1099000916571226162) (lf 68723839311901) (lf 68723839311901)) (node (lf 7181262891) (lf 9003074055346641010738) (lf 7181262891) (lf 7181262891)) (lf 3408159)) (node (node (lf 15101075617) (lf 7600923351756606799930) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519692063694858) (lf 1062977070374420584) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 1974509) (lf 3195219))) (node (node (node (lf 109960827576452) (lf 105563585773596) (lf 109960827576452) (lf 109960827576452)) (node (lf 12953428113) (lf 860288693024784392) (lf 12953428113) (lf 12953428113)) (node (lf 104575551798932480008470554) (lf 7453232280287582666764) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 16980599027)) (node (node (lf 1319057) (lf 123159127523406) (lf 1319057) (lf 1319057)) (node (lf 135801968320663) (lf 1044916484390510612) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852630117) (lf 8117477200926966628372) (lf 7852630117) (lf 7852630117)) (lf 8658067521)) (node (node (lf 86322065875085) (lf 8264979109117012951084) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 111057050353724) (lf 1581121) (lf 1581121)) (node (lf 68727060930605) (lf 1098989367538040892) (lf 68727060930605) (lf 68727060930605)) (lf 3408175)) (node (node (lf 126456052433063) (lf 109964048269376) (lf 126456052433063) (lf 126456052433063)) (node (lf 892941) (lf 6124985639985762959368) (lf 892941) (lf 892941)) (lf 16577880243) (lf 3539297)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 129205167055019) (lf 123158724870216) (lf 129205167055019) (lf 129205167055019)) (node (lf 16174882961) (lf 7748434226463977652232) (lf 16174882961) (lf 16174882961)) (lf 139104664461493)) (node (node (lf 3020136461) (lf 117659421818926) (lf 3020136461) (lf 3020136461)) (node (lf 133603213615283) (lf 747674510333100044) (lf 133603213615283) (lf 133603213615283)) (node (lf 8389402717) (lf 9002839847275296391180) (lf 8389402717) (lf 8389402717)) (lf 114852675792889672121417788)) (node (node (lf 1243022086335799314) (lf 6862963500321660567580) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 105565532897460) (lf 1062954526560845862) (lf 105565532897460) (lf 105565532897460)) (node (lf 16577781959) (lf 828755793951522858) (lf 16577781959) (lf 16577781959)) (lf 3219847)) (node (node (lf 778263) (lf 9298239971626505338924) (lf 778263) (lf 778263)) (node (lf 127008023060679) (lf 1098987173548294214) (lf 127008023060679) (lf 127008023060679)) (lf 7449731119) (lf 3326269))) (node (node (node (lf 9463472261) (lf 105562780467216) (lf 9463472261) (lf 9463472261)) (node (lf 1417387) (lf 123159664394326) (lf 1417387) (lf 1417387)) (node (lf 133055538446547) (lf 1098953083654209544) (lf 133055538446547) (lf 133055538446547)) (lf 16577781975)) (node (node (lf 5301739535) (lf 1490998) (lf 5301739535) (lf 5301739535)) (node (lf 33538930286613) (lf 1004418175020449804) (lf 33538930286613) (lf 33538930286613)) (node (lf 778331) (lf 9003056020057410568204) (lf 778331) (lf 778331)) (lf 1056863)) (node (node (lf 14429642899) (lf 8855274910680699322396) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311931) (lf 122607492366386) (lf 68723839311931) (lf 68723839311931)) (node (lf 132506789388489) (lf 1098976173398392882) (lf 132506789388489) (lf 132506789388489)) (lf 3490065)) (node (node (lf 8191210140627507527822) (lf 7896071253637961613364) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047028745) (lf 1062964968028889170) (lf 7047028745) (lf 7047028745)) (lf 1657395039200723048) (lf 3260743))) (node (node (node (lf 13355835527) (lf 9298023783451228373008) (lf 13355835527) (lf 13355835527)) (node (lf 11745452175) (lf 122606687084582) (lf 11745452175) (lf 11745452175)) (node (lf 9076798001593970114710) (lf 6272559594774731063308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905641238713)) (node (node (lf 1224988445433233416) (lf 123158187999296) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1499191) (lf 1004400583371014164) (lf 1499191) (lf 1499191)) (node (lf 942187) (lf 9002812830075578630164) (lf 942187) (lf 942187)) (lf 2056383)) (node (node (lf 1286173) (lf 119857237147676) (lf 1286173) (lf 1286173)) (node (lf 68723570745373) (lf 1004411580903374904) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906726059) (lf 1044936275599523896) (lf 15906726059) (lf 15906726059)) (lf 3424553)) (node (node (lf 12081004676) (lf 9150449853951027707962) (lf 12081004676) (lf 12081004676)) (node (lf 129207314768011) (lf 5460866824533992112136) (lf 129207314768011) (lf 129207314768011)) (lf 1990771) (lf 3211609))) (node (node (node (lf 9597722763) (lf 117658213859356) (lf 9597722763) (lf 9597722763)) (node (lf 105564794618000) (lf 891817738707189768) (lf 105564794618000) (lf 105564794618000)) (node (lf 138003542139091) (lf 6789167508031340363788) (lf 138003542139091) (lf 138003542139091)) (lf 16846315739)) (node (node (lf 5570207763) (lf 1835104) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 1062972117538930708) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443580645) (lf 8707809040083765051412) (lf 16443580645) (lf 16443580645)) (lf 8657969249)) (node (node (lf 121506840682645) (lf 7600923344060025405484) (lf 121506840682645) (lf 121506840682645)) (node (lf 96718788228421268288241696) (lf 122610311200828) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139104396091627) (lf 1062977062656868412) (lf 139104396091627) (lf 139104396091627)) (lf 3522863)) (node (node (lf 3825524745) (lf 9298086860234290741312) (lf 3825524745) (lf 3825524745)) (node (lf 12322920488879339945998) (lf 666607515668217864) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 9224480056519836713138) (lf 3342691)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 1053944578930204810) (lf 8043744296414825070664) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 131955221397648) (lf 9002812823478508863496) (lf 131955221397648) (lf 131955221397648)) (lf 1117027414004498612)) (node (node (lf 95118293049483) (lf 100067638165556) (lf 95118293049483) (lf 95118293049483)) (node (lf 837769598330101906) (lf 801717705861644300) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 139103322218715) (lf 1044912086343712780) (lf 139103322218715) (lf 139103322218715)) (lf 141304224719085)) (node (node (lf 99516339626131) (lf 8264916049926136627228) (lf 99516339626131) (lf 99516339626131)) (node (lf 136352328261812) (lf 860285396771553322) (lf 136352328261812) (lf 136352328261812)) (node (lf 1908841) (lf 1098971775351881770) (lf 1908841) (lf 1908841)) (lf 3326211)) (node (node (lf 1319063) (lf 7600923345159537033262) (lf 1319063) (lf 1319063)) (node (lf 963883583378350214) (lf 1004423676739420234) (lf 963883583378350214) (lf 963883583378350214)) (lf 16040943823) (lf 3473729))) (node (node (node (lf 1155205) (lf 119856431841296) (lf 1155205) (lf 1155205)) (node (lf 15906218155) (lf 138553095848026) (lf 15906218155) (lf 15906218155)) (node (lf 1089990970954113170) (lf 8560199052099731406856) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 2039929)) (node (node (lf 9731956875) (lf 136351656640566) (lf 9731956875) (lf 9731956875)) (node (lf 11363716799950966136882) (lf 1044940126306500620) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1827035) (lf 747678906030800916) (lf 1827035) (lf 1827035)) (lf 1007679)) (node (node (lf 3959660571) (lf 7600923335263932383260) (lf 3959660571) (lf 3959660571)) (node (lf 33539064438813) (lf 909824987639660594) (lf 33539064438813) (lf 33539064438813)) (node (lf 1117024664621465828) (lf 8707773027779420438578) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3277077)) (node (node (lf 4362346513) (lf 138550545711156) (lf 4362346513) (lf 4362346513)) (node (lf 128106595147913) (lf 1044956072647655516) (lf 128106595147913) (lf 128106595147913)) (lf 16175194349) (lf 3244363))) (node (node (node (lf 7305658333200028598407) (lf 123154966773776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040452239) (lf 630578720997998600) (lf 16040452239) (lf 16040452239)) (node (lf 8120967241) (lf 7453151215494289850380) (lf 8120967241) (lf 8120967241)) (lf 1153058410315284664)) (node (node (lf 9731956877) (lf 1638472) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407757334) (lf 891794096455729172) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990885) (lf 8707691946493453205524) (lf 1990885) (lf 1990885)) (lf 1958111)) (node (node (lf 18143888187405) (lf 138548935098396) (lf 18143888187405) (lf 18143888187405)) (node (lf 532543) (lf 945860937456959544) (lf 532543) (lf 532543)) (node (lf 16846250155) (lf 8117477220718175928376) (lf 16846250155) (lf 16846250155)) (lf 3244331)) (node (node (lf 125356406571140) (lf 9298059835337991585850) (lf 125356406571140) (lf 125356406571140)) (node (lf 128657491845258) (lf 6789032397843495747592) (lf 128657491845258) (lf 128657491845258)) (lf 7852679219) (lf 3391835))) (node (node (node (lf 11476787339) (lf 138548935098396) (lf 11476787339) (lf 11476787339)) (node (lf 131954281660560) (lf 945830694914506760) (lf 131954281660560) (lf 131954281660560)) (node (lf 138003542139035) (lf 801717703512834060) (lf 138003542139035) (lf 138003542139035)) (lf 16846119099)) (node (node (lf 10403094675) (lf 119861129461846) (lf 10403094675) (lf 10403094675)) (node (lf 3825655861) (lf 860285396503117862) (lf 3825655861) (lf 3825655861)) (node (lf 2007269) (lf 6789167522324991524902) (lf 2007269) (lf 2007269)) (lf 17249050865)) (node (node (lf 8117288054694580748428) (lf 9150449846254446313516) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17248559289) (lf 129757338239036) (lf 17248559289) (lf 17248559289)) (node (lf 139104127590573) (lf 9003056051943247773766) (lf 139104127590573) (lf 139104127590573)) (lf 3309875)) (node (node (lf 162734700691494) (lf 136352327729216) (lf 162734700691494) (lf 162734700691494)) (node (lf 13893197967) (lf 8559955857719852957704) (lf 13893197967) (lf 13893197967)) (lf 68727597867061) (lf 3375473)))) (node (node (node (node (lf 80273610948740) (lf 3539325) (lf 80273610948740) (lf 80273610948740)) (node (lf 59927477723179) (lf 117661569302606) (lf 59927477723179) (lf 59927477723179)) (node (lf 63227757748243) (lf 8560117987306438590472) (lf 63227757748243) (lf 63227757748243)) (lf 8121147447)) (node (node (lf 95118293049477) (lf 117659824472116) (lf 95118293049477) (lf 95118293049477)) (node (lf 1089973376620322962) (lf 1004403881369075724) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 138553499295962) (lf 8117477196528920117260) (lf 138553499295962) (lf 138553499295962)) (lf 9445872513900345131228)) (node (node (lf 98966516703378) (lf 98966515908636) (lf 98966516703378) (lf 98966516703378)) (node (lf 94905178124558541550600218) (lf 1004423674591936554) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8121098345) (lf 9003074050948594499626) (lf 8121098345) (lf 8121098345)) (lf 3227913)) (node (node (lf 1269911) (lf 123156980039726) (lf 1269911) (lf 1269911)) (node (lf 1646665) (lf 1062960569982378058) (lf 1646665) (lf 1646665)) (lf 16040714415) (lf 3178821))) (node (node (node (lf 4764803079) (lf 7084252365015470014480) (lf 4764803079) (lf 4764803079)) (node (lf 15906218125) (lf 138554572243056) (lf 15906218125) (lf 15906218125)) (node (lf 7986667591) (lf 9002956938666584981512) (lf 7986667591) (lf 7986667591)) (lf 8658034793)) (node (node (lf 13892706443) (lf 1523770) (lf 13892706443) (lf 13892706443)) (node (lf 12148170901) (lf 1062926485121916940) (lf 12148170901) (lf 12148170901)) (node (lf 12987084341976450695200) (lf 8117333085738890510356) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2105595)) (node (node (lf 10537361547) (lf 9150449837458353291292) (lf 10537361547) (lf 10537361547)) (node (lf 35738221977629) (lf 1004423675128807474) (lf 35738221977629) (lf 35738221977629)) (node (lf 1117024664621449416) (lf 8560280139982768406578) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3473693)) (node (node (lf 12953329821) (lf 123157516910646) (lf 12953329821) (lf 12953329821)) (node (lf 6107553867) (lf 1062972122370768988) (lf 6107553867) (lf 6107553867)) (lf 16175177961) (lf 3408207))) (node (node (node (lf 79174032212100) (lf 94568469331996) (lf 79174032212100) (lf 79174032212100)) (node (lf 16174669997) (lf 1004384089891045384) (lf 16174669997) (lf 16174669997)) (node (lf 189124053745736) (lf 6272640659568023879692) (lf 189124053745736) (lf 189124053745736)) (lf 2056315)) (node (node (lf 10805715085) (lf 136352864600136) (lf 10805715085) (lf 10805715085)) (node (lf 101717107859607) (lf 945837291984273428) (lf 101717107859607) (lf 101717107859607)) (node (lf 133056612319460) (lf 1062930883168141332) (lf 133056612319460) (lf 133056612319460)) (lf 2105473)) (node (node (lf 51129237020685) (lf 98967589650476) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581247) (lf 1062954527768805432) (lf 1581247) (lf 1581247)) (node (lf 7584194667) (lf 9003074058645175894072) (lf 7584194667) (lf 7584194667)) (lf 3391789)) (node (node (lf 100617059360903) (lf 8265123232001670463546) (lf 100617059360903) (lf 100617059360903)) (node (lf 614413) (lf 8117197971152999383048) (lf 614413) (lf 614413)) (lf 16846332147) (lf 3408225))) (node (node (node (lf 13624500363) (lf 117659287601196) (lf 13624500363) (lf 13624500363)) (node (lf 11289668611578937106450) (lf 1044909887320743944) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 9224371956933029609626) (lf 8707664920497642422284) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 70926889558125)) (node (node (lf 14161207443) (lf 136354072559706) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 105014501015590) (lf 4362543157) (lf 4362543157)) (node (lf 7986798663) (lf 8707691956389057855526) (lf 7986798663) (lf 7986798663)) (lf 17249018081)) (node (node (lf 990879889489035404) (lf 8855337969871575646252) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 56630687899719) (lf 945864779774967878) (lf 56630687899719) (lf 56630687899719)) (node (lf 1135039063399415980) (lf 8707908148962381332554) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3473719)) (node (node (lf 10994520702001000833034) (lf 8855446067257749012544) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 15101190345) (lf 6789167505832317108232) (lf 15101190345) (lf 15101190345)) (lf 13724936101522781798452) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3309941) (lf 155653) (lf 155653)) (node (lf 102815948431499) (lf 7896134315027861192776) (lf 102815948431499) (lf 102815948431499)) (node (lf 16174932113) (lf 9002776794681489833992) (lf 16174932113) (lf 16174932113)) (lf 139104933028069)) (node (node (lf 24740957921293) (lf 100067235512366) (lf 24740957921293) (lf 24740957921293)) (node (lf 100617462112403) (lf 666609717040283660) (lf 100617462112403) (lf 100617462112403)) (node (lf 53332555816989) (lf 8117396131735627300876) (lf 53332555816989) (lf 53332555816989)) (lf 68726792364093)) (node (node (lf 1220629) (lf 138554572243056) (lf 1220629) (lf 1220629)) (node (lf 136901614297269) (lf 990883183862710310) (lf 136901614297269) (lf 136901614297269)) (node (lf 15638257831) (lf 8707908129171172032550) (lf 15638257831) (lf 15638257831)) (lf 9482761497348356702400)) (node (node (lf 221207) (lf 9298140892434703007788) (lf 221207) (lf 221207)) (node (lf 12027736550504854511622) (lf 1044943972181205062) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 7584210991) (lf 3506491))) (node (node (node (lf 1409392645) (lf 85771570872336) (lf 1409392645) (lf 1409392645)) (node (lf 1351139264859291660) (lf 8043744299713359953998) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 12470512453668972421138) (lf 990866690986704904) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 16712130743)) (node (node (lf 774704907278172292) (lf 102266795671606) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 33538661834773) (lf 909804096918732812) (lf 33538661834773) (lf 33538661834773)) (node (lf 138553499295900) (lf 8560280119092047478796) (lf 138553499295900) (lf 138553499295900)) (lf 1153060609204256988)) (node (node (lf 5838659603) (lf 7600896313666168111132) (lf 5838659603) (lf 5838659603)) (node (lf 35738222026805) (lf 1004403883919212594) (lf 35738222026805) (lf 35738222026805)) (node (lf 132506789404873) (lf 990889780730888242) (lf 132506789404873) (lf 132506789404873)) (lf 3260685)) (node (node (lf 1564823) (lf 8264979113515059462196) (lf 1564823) (lf 1564823)) (node (lf 4899528713) (lf 1004423677276291154) (lf 4899528713) (lf 4899528713)) (lf 13577380161132323242088) (lf 3342661))) (node (node (node (lf 11208302727) (lf 9297969740255699828752) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 9150666047623862812768) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 999917328870719638) (lf 9003056017858387312648) (lf 999917328870719638) (lf 999917328870719638)) (lf 136905775456441)) (node (node (lf 1187857) (lf 113262583201856) (lf 1187857) (lf 1187857)) (node (lf 134702591025301) (lf 1004393986301149204) (lf 134702591025301) (lf 134702591025301)) (node (lf 876645) (lf 7453286327881157722132) (lf 876645) (lf 876645)) (lf 2056439)) (node (node (lf 14698111115) (lf 113260167282716) (lf 14698111115) (lf 14698111115)) (node (lf 33538661785629) (lf 105015708975160) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040960235) (lf 909828284765143096) (lf 16040960235) (lf 16040960235)) (lf 3473695)) (node (node (lf 1008911880453062800) (lf 105565599039546) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 129207314800843) (lf 1099005865245966440) (lf 129207314800843) (lf 129207314800843)) (lf 17248952553) (lf 3227987))) (node (node (node (lf 1138699) (lf 109961632350236) (lf 1138699) (lf 1138699)) (node (lf 16174817453) (lf 828737104602660872) (lf 16174817453) (lf 16174817453)) (node (lf 104576584825608357357961242) (lf 8560036924712169029644) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16980599019)) (node (node (lf 1204243) (lf 136353267253326) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 1062930883168165908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 893029) (lf 8560199058696801173524) (lf 893029) (lf 893029)) (lf 8658034801)) (node (node (lf 121506572230805) (lf 8855274919476792344620) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738222010401) (lf 122609103093820) (lf 35738222010401) (lf 35738222010401)) (node (lf 7584194605) (lf 1062964968028782652) (lf 7584194605) (lf 7584194605)) (lf 3440943)) (node (node (lf 126455515504774) (lf 9298059838636526469184) (lf 126455515504774) (lf 126455515504774)) (node (lf 1495254456089526284) (lf 6272559592575707807752) (lf 1495254456089526284) (lf 1495254456089526284)) (lf 16846315731) (lf 3162467)))) (node (node (node (node (lf 1161938600137375748) (lf 3473785) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 837765199746654346) (lf 131954818023496) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16175079569) (lf 8117369107938839773192) (lf 16175079569) (lf 16175079569)) (lf 1135043461982863588)) (node (node (lf 80999653353768227677749252) (lf 123156980039726) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102816619585683) (lf 1004393985764278284) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510321693) (lf 891789696731414540) (lf 6510321693) (lf 6510321693)) (lf 139105067245805)) (node (node (lf 1243022085866012676) (lf 7084324429206577840156) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1116998273120780468) (lf 1062972118746890278) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16577781927) (lf 8560118005998136262698) (lf 16577781927) (lf 16577781927)) (lf 3260675)) (node (node (lf 778255) (lf 9298276000423524368428) (lf 778255) (lf 778255)) (node (lf 118210990497927) (lf 1099000917913403462) (lf 118210990497927) (lf 118210990497927)) (lf 16175194347) (lf 3350935))) (node (node (node (lf 10000343173) (lf 109960827043856) (lf 10000343173) (lf 10000343173)) (node (lf 11611234445) (lf 136353804124246) (lf 11611234445) (lf 11611234445)) (node (lf 119861130453138) (lf 8560181037701221892104) (lf 119861130453138) (lf 119861130453138)) (lf 16577781943)) (node (node (lf 5301723147) (lf 119858981978166) (lf 5301723147) (lf 5301723147)) (node (lf 64325524332597) (lf 990896930777956364) (lf 64325524332597) (lf 64325524332597)) (node (lf 778327) (lf 9003074034455920082956) (lf 778327) (lf 778327)) (lf 1007735)) (node (node (lf 12282159239) (lf 9150422815860589019164) (lf 12282159239) (lf 12282159239)) (node (lf 33539064504365) (lf 891817741525762098) (lf 33539064504365) (lf 33539064504365)) (node (lf 136904835899593) (lf 7453376416366379712562) (lf 136904835899593) (lf 136904835899593)) (lf 3522833)) (node (node (lf 2214830097) (lf 8265006135112823734324) (lf 2214830097) (lf 2214830097)) (node (lf 7047028745) (lf 1062972121699680338) (lf 7047028745) (lf 7047028745)) (lf 1657395039200706664) (lf 3342663))) (node (node (node (lf 11208417415) (lf 109960827043856) (lf 11208417415) (lf 11208417415)) (node (lf 16040452267) (lf 122608834625599) (lf 16040452267) (lf 16040452267)) (node (lf 6510272585) (lf 6567707499954620760076) (lf 6510272585) (lf 6510272585)) (lf 141303956185273)) (node (node (lf 1224996691971784716) (lf 131954281152576) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339772796967) (lf 1004403881905946644) (lf 31339772796967) (lf 31339772796967)) (node (lf 1594336947366314084) (lf 828743699323617300) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 2023663)) (node (node (lf 15944730714125) (lf 123155772080156) (lf 15944730714125) (lf 15944730714125)) (node (lf 95507501207548606221221916) (lf 909832140437930040) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16040943819) (lf 1062950674377441336) (lf 16040943819) (lf 16040943819)) (lf 3457321)) (node (node (lf 15302295724) (lf 9298023806540972556346) (lf 15302295724) (lf 15302295724)) (node (lf 128657491869899) (lf 6124949611188743929864) (lf 128657491869899) (lf 128657491869899)) (lf 7986913395) (lf 3277145))) (node (node (node (lf 10403029131) (lf 123155772080156) (lf 10403029131) (lf 10403029131)) (node (lf 131954281660588) (lf 891787499385962504) (lf 131954281660588) (lf 131954281660588)) (node (lf 121510733439131) (lf 8560054939110678544396) (lf 121510733439131) (lf 121510733439131)) (lf 16846315707)) (node (node (lf 5570453523) (lf 1966192) (lf 5570453523) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 1098983322371915796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1908965) (lf 8707854076080038838292) (lf 1908965) (lf 1908965)) (lf 8657969217)) (node (node (lf 121506840682637) (lf 105564659515436) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806492703664705601568) (lf 127556167467068) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 139104127639725) (lf 1099005860212703292) (lf 139104127639725) (lf 139104127639725)) (lf 3162419)) (node (node (lf 7046897703) (lf 117660629778496) (lf 7046897703) (lf 7046897703)) (node (lf 12322920488879339913230) (lf 7305577260705321746440) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 2007157) (lf 3211625)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 1053944579064422538) (lf 8265105225299742343240) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 131956429406352) (lf 828737102253850632) (lf 131956429406352) (lf 131956429406352)) (lf 1135041812513980596)) (node (node (lf 86321394720901) (lf 102266661453876) (lf 86321394720901) (lf 86321394720901)) (node (lf 1089973376620331187) (lf 1004400582834143244) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 123709890977949) (lf 1062926485121630220) (lf 123709890977949) (lf 123709890977949)) (lf 141304224719069)) (node (node (lf 99516339626117) (lf 8855211860285916020764) (lf 99516339626117) (lf 99516339626117)) (node (lf 1531963) (lf 860288695306485802) (lf 1531963) (lf 1531963)) (node (lf 7584161895) (lf 8560181056392919564330) (lf 7584161895) (lf 7584161895)) (lf 3482023)) (node (node (lf 1319055) (lf 9150449847353957941294) (lf 1319055) (lf 1319055)) (node (lf 1035941177416278150) (lf 1044946177043005514) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16040943791) (lf 3506497))) (node (node (node (lf 1220741) (lf 123154966773776) (lf 1220741) (lf 1220741)) (node (lf 130303739125901) (lf 131956428636256) (lf 130303739125901) (lf 130303739125901)) (node (lf 1761367) (lf 8707773004689676255240) (lf 1761367) (lf 1761367)) (lf 8121131113)) (node (node (lf 9731956871) (lf 138550679928886) (lf 9731956871) (lf 9731956871)) (node (lf 12416622771) (lf 1044912086343999500) (lf 12416622771) (lf 12416622771)) (node (lf 1827031) (lf 8707610881700160389140) (lf 1827031) (lf 1827031)) (lf 974959)) (node (node (lf 6107144219) (lf 105563585773596) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860077) (lf 1004413779524010034) (lf 68723570860077) (lf 68723570860077)) (node (lf 1080992019110461640) (lf 9002920932959310135346) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3293461)) (node (node (lf 6509830161) (lf 8855401024664405458996) (lf 6509830161) (lf 6509830161)) (node (lf 15638012041) (lf 1044956066809110620) (lf 15638012041) (lf 15638012041)) (lf 16175194345) (lf 3260747))) (node (node (node (lf 1122313) (lf 136349106503696) (lf 1122313) (lf 1122313)) (node (lf 8781505959233624260750) (lf 1004379691844468744) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549304248956272712) (lf 8559955859918876213260) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 1121531563521933496)) (node (node (lf 1187983) (lf 117661166649416) (lf 1187983) (lf 1187983)) (node (lf 101717107957927) (lf 1004411578487455764) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925351) (lf 9002839851673342902292) (lf 1925351) (lf 1925351)) (lf 1958079)) (node (node (lf 33537319477269) (lf 9298167905236374257692) (lf 33537319477269) (lf 33537319477269)) (node (lf 516155) (lf 1004418177973239864) (lf 516155) (lf 516155)) (node (lf 15772246187) (lf 8707773031077955321912) (lf 15772246187) (lf 15772246187)) (lf 3309867)) (node (node (lf 1368103) (lf 8265069188806141919290) (lf 1368103) (lf 1368103)) (node (lf 1053962173398212746) (lf 630578718649188360) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 8255332403) (lf 3490139))) (node (node (node (lf 13624270987) (lf 98967589650476) (lf 13624270987) (lf 13624270987)) (node (lf 131954281644176) (lf 990866691188293640) (lf 131954281644176) (lf 131954281644176)) (node (lf 138003407855819) (lf 7305712370893166362636) (lf 138003407855819) (lf 138003407855819)) (lf 9298289549712696230074)) (node (node (lf 12013707411) (lf 123159664394326) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 1004400584578973734) (lf 4362543159) (lf 4362543159)) (node (lf 1892455) (lf 8707628905994274553894) (lf 1892455) (lf 1892455)) (lf 17249050849)) (node (node (lf 990879889489084564) (lf 109962706092076) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1153027620231119008) (lf 134153237332028) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1135039063399416036) (lf 9003074066341757288518) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3326259)) (node (node (lf 162734700691464) (lf 138551351017536) (lf 162734700691464) (lf 162734700691464)) (node (lf 16040714439) (lf 8707529810309797806088) (lf 16040714439) (lf 16040714439)) (lf 13724936103172250681444) (lf 3408241)))) (node (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 59926403964941) (lf 119860592590926) (lf 59926403964941) (lf 59926403964941)) (node (lf 1522279352254513235) (lf 8707691939896383438856) (lf 1522279352254513235) (lf 1522279352254513235)) (lf 7986667575)) (node (node (lf 6346382602072256233604) (lf 123157382692916) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1482805) (lf 76972189777932) (lf 1482805) (lf 1482805)) (node (lf 123160135155868) (lf 8560199054298754662412) (lf 123160135155868) (lf 123160135155868)) (lf 1153060609606975724)) (node (node (lf 98966046916740) (lf 6863008536317934354460) (lf 98966046916740) (lf 98966046916740)) (node (lf 855786745484361882) (lf 1044940128319766570) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7584161865) (lf 828760191998033970) (lf 7584161865) (lf 7584161865)) (lf 3260681)) (node (node (lf 1269903) (lf 6863008549512073887796) (lf 1269903) (lf 1269903)) (node (lf 598087) (lf 1062972121162809418) (lf 598087) (lf 598087)) (lf 8855513644349823500462) (lf 3195205))) (node (node (node (lf 4764852231) (lf 85771570872336) (lf 4764852231) (lf 4764852231)) (node (lf 15906218125) (lf 138555109113976) (lf 15906218125) (lf 15906218125)) (node (lf 5839052823) (lf 8560280116893024223240) (lf 5839052823) (lf 5839052823)) (lf 8121032761)) (node (node (lf 11745222791) (lf 123157785346106) (lf 11745222791) (lf 11745222791)) (node (lf 16443154611) (lf 1062972117002059788) (lf 16443154611) (lf 16443154611)) (node (lf 17248821469) (lf 8560054943508725055508) (lf 17248821469) (lf 17248821469)) (lf 2105591)) (node (node (lf 12550643867) (lf 9298023790048298139676) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311925) (lf 1044940128856637490) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925227) (lf 8707854092572713254962) (lf 1925227) (lf 1925227)) (lf 3490077)) (node (node (lf 15100813469) (lf 136351656640566) (lf 15100813469) (lf 15100813469)) (node (lf 7181295691) (lf 1099000919389798492) (lf 7181295691) (lf 7181295691)) (lf 16175177961) (lf 3490127))) (node (node (node (lf 900799099506311300) (lf 95667980976156) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12953444497) (lf 747672311309844488) (lf 12953444497) (lf 12953444497)) (node (lf 189124053827656) (lf 6567788564747913576460) (lf 189124053827656) (lf 189124053827656)) (lf 8389615707)) (node (node (lf 10805715085) (lf 138551887888456) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669479) (lf 1004418175557320724) (lf 135802102669479) (lf 135802102669479)) (node (lf 7315726437) (lf 1098959680723976212) (lf 7315726437) (lf 7315726437)) (lf 8658067577)) (node (node (lf 51131384569877) (lf 7379535393577343860780) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564859) (lf 1098983324787834936) (lf 1564859) (lf 1564859)) (node (lf 68726792478765) (lf 1044943972181000252) (lf 68726792478765) (lf 68726792478765)) (lf 3506477)) (node (node (lf 127005875364007) (lf 9298140900131284402234) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315480589) (lf 8559919828922833928200) (lf 7315480589) (lf 7315480589)) (lf 16443662547) (lf 3473761))) (node (node (node (lf 7453250302387237781643) (lf 123156845821996) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11289920815357227335731) (lf 1062954524547579912) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 9224371956382669815962) (lf 9002812825677532119052) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 70926889558077)) (node (node (lf 12013756563) (lf 131956428636256) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023605) (lf 122606687060006) (lf 66524816023605) (lf 66524816023605)) (node (lf 6912794663) (lf 891803990382575654) (lf 6912794663) (lf 6912794663)) (lf 17249018049)) (node (node (lf 270363) (lf 9298059827641410191404) (lf 270363) (lf 270363)) (node (lf 12027736550504854519879) (lf 1004418178912763974) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1135037413930598572) (lf 9003056054142271029322) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3522871)) (node (node (lf 10994736874783114616842) (lf 9298167925027583557696) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 16174932169) (lf 765686707470549000) (lf 16174932169) (lf 16174932169)) (lf 13724936103172250566708) (lf 3506545))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 90119) (lf 90119)) (node (lf 129205167038635) (lf 117661166649416) (lf 129205167038635) (lf 129205167038635)) (node (lf 16175079625) (lf 801715504489578504) (lf 16175079625) (lf 16175079625)) (lf 139104933028021)) (node (node (lf 1946296333) (lf 105564793733166) (lf 1946296333) (lf 1946296333)) (node (lf 133602945179827) (lf 1004384090159480844) (lf 133602945179827) (lf 133602945179827)) (node (lf 8389369947) (lf 8560117989505461846028) (lf 8389369947) (lf 8389369947)) (lf 114852675792889672658419804)) (node (node (lf 29139004465171) (lf 138555109113976) (lf 29139004465171) (lf 29139004465171)) (node (lf 136902151184567) (lf 1004423674323501094) (lf 136902151184567) (lf 136902151184567)) (node (lf 16040911047) (lf 8707664936990316838954) (lf 16040911047) (lf 16040911047)) (lf 3162371)) (node (node (lf 221199) (lf 8855446056262632734764) (lf 221199) (lf 221199)) (node (lf 118211393167559) (lf 1062958370959122502) (lf 118211393167559) (lf 118211393167559)) (lf 7449960527) (lf 3522875))) (node (node (node (lf 106501) (lf 98965710602256) (lf 106501) (lf 106501)) (node (lf 11068532865973856059404) (lf 9298167932724164952142) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 120410953375891) (lf 1044909887320457224) (lf 120410953375891) (lf 120410953375891)) (lf 16577880279)) (node (node (lf 774704907479523460) (lf 105565330604086) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 64325524299827) (lf 1004413776973873164) (lf 64325524299827) (lf 64325524299827)) (node (lf 1826911) (lf 8707854071681992327180) (lf 1826911) (lf 1826911)) (lf 1056891)) (node (node (lf 5838921751) (lf 102265050841116) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026797) (lf 97860763222066) (lf 35738222026797) (lf 35738222026797)) (node (lf 136904835915977) (lf 1044932977064640562) (lf 136904835915977) (lf 136904835915977)) (lf 3375377)) (node (node (lf 1826967) (lf 8855274923874838855732) (lf 1826967) (lf 1826967)) (node (lf 860233) (lf 1044950575089516626) (lf 860233) (lf 860233)) (lf 1657386792662171752) (lf 3162439))) (node (node (node (lf 13355786375) (lf 102264245534736) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594819598) (lf 9298240000213807661152) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1108007568553951382) (lf 9003074032256896827400) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141303956283625)) (node (node (lf 9346855575561) (lf 1572928) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443154581) (lf 860280997248581652) (lf 16443154581) (lf 16443154581)) (node (lf 942181) (lf 8560090972305744085012) (lf 942181) (lf 942181)) (lf 2056431)) (node (node (lf 14698373275) (lf 8265069172313467502620) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810925) (lf 122607895019576) (lf 68723570810925) (lf 68723570810925)) (node (lf 16846266603) (lf 945857082320977976) (lf 16846266603) (lf 16846266603)) (lf 3490079)) (node (node (lf 12148121733) (lf 8265006138411358617658) (lf 12148121733) (lf 12148121733)) (node (lf 120410416439435) (lf 1099008059235991647) (lf 120410416439435) (lf 120410416439435)) (lf 1974505) (lf 3277139))) (node (node (node (lf 2885787659) (lf 113260167282716) (lf 2885787659) (lf 2885787659)) (node (lf 16174653585) (lf 105012487749640) (lf 16174653585) (lf 16174653585)) (node (lf 104576584825608357357895706) (lf 8707610877302113878028) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16980599003)) (node (node (lf 1543675923) (lf 1753174) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 1062954525352886292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 958565) (lf 8707773011286746021908) (lf 958565) (lf 958565)) (lf 8658034785)) (node (node (lf 121506572230797) (lf 9150422824656682041388) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806208975238779568160) (lf 122609640030268) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8389500973) (lf 1044956066809086012) (lf 8389500973) (lf 8389500973)) (lf 3457327)) (node (node (lf 126456052375686) (lf 113262583201856) (lf 126456052375686) (lf 126456052375686)) (node (lf 1695823) (lf 6567707497755597504520) (lf 1695823) (lf 1695823)) (lf 16846315699) (lf 3195235)))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 1106053) (lf 1106053)) (node (lf 1053944579064430763) (lf 136352864600136) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 131956429406408) (lf 8560090965708674318344) (lf 131956429406408) (lf 131956429406408)) (lf 9298276040563618513076)) (node (node (lf 86321394720907) (lf 136351119769646) (lf 86321394720907) (lf 86321394720907)) (node (lf 133603213631667) (lf 765688908842614796) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725987057693) (lf 909804095509331980) (lf 68725987057693) (lf 68725987057693)) (lf 139105067245789)) (node (node (lf 10182836931262867980292) (lf 7379472334386467536924) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136351858475188) (lf 1098983323579875366) (lf 136351858475188) (lf 136351858475188)) (node (lf 15503777959) (lf 8707691958588081111082) (lf 15503777959) (lf 15503777959)) (lf 3285391)) (node (node (lf 86441664369572614215221262) (lf 7896017207143898185774) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023109831) (lf 945866978798223434) (lf 127008023109831) (lf 127008023109831)) (lf 16175194343) (lf 3375425))) (node (node (node (lf 1122437) (lf 1179664) (lf 1122437) (lf 1122437)) (node (lf 15906218155) (lf 123159932829786) (lf 15906218155) (lf 15906218155)) (node (lf 133055269986450) (lf 8707754990291166740488) (lf 133055269986450) (lf 133055269986450)) (lf 16577650871)) (node (node (lf 5301723143) (lf 123157516910646) (lf 5301723143) (lf 5301723143)) (node (lf 64325255864341) (lf 990868890211549196) (lf 64325255864341) (lf 64325255864341)) (node (lf 778319) (lf 6272640663966070390804) (lf 778319) (lf 778319)) (lf 1007727)) (node (node (lf 14429642887) (lf 9297996768450533867548) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504349) (lf 1004411580500721714) (lf 33539064504349) (lf 33539064504349)) (node (lf 136905372803273) (lf 7748524321546269409330) (lf 136905372803273) (lf 136905372803273)) (lf 3391763)) (node (node (lf 4362346525) (lf 119858847760436) (lf 4362346525) (lf 4362346525)) (node (lf 15638012103) (lf 1098993770618060882) (lf 15638012103) (lf 15638012103)) (lf 132507192107241) (lf 3162443))) (node (node (node (lf 13355901063) (lf 8265069165716397735952) (lf 13355901063) (lf 13355901063)) (node (lf 11745419407) (lf 122609640030271) (lf 11745419407) (lf 11745419407)) (node (lf 8120967255) (lf 6789068428839538032652) (lf 8120967255) (lf 8120967255)) (lf 1153058410315284712)) (node (node (lf 1224996691971784712) (lf 136352327729216) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 93696104730989123407855654) (lf 105013293056020) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1892581) (lf 7453313349478921994260) (lf 1892581) (lf 1892581)) (lf 2023647)) (node (node (lf 51129237069845) (lf 131951865233436) (lf 51129237069845) (lf 51129237069845)) (node (lf 95509714830349899919687724) (lf 909828286174543928) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 16040943787) (lf 1098979471933276216) (lf 16040943787) (lf 16040943787)) (lf 3522857)) (node (node (lf 15302230148) (lf 109963645616186) (lf 15302230148) (lf 15302230148)) (node (lf 119860593516682) (lf 6272523563778688778248) (lf 119860593516682) (lf 119860593516682)) (lf 8255348851) (lf 3342681))) (node (node (node (lf 11476770955) (lf 131951865233436) (lf 11476770955) (lf 11476770955)) (node (lf 131953073684624) (lf 1004411577682149384) (lf 131953073684624) (lf 131953073684624)) (node (lf 138003542139083) (lf 8707628891700623392780) (lf 138003542139083) (lf 138003542139083)) (lf 16846250203)) (node (node (lf 82814444134824463330082835) (lf 2031736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1515577) (lf 1099000914557960212) (lf 1515577) (lf 1515577)) (node (lf 16443613413) (lf 8707908119275567382548) (lf 16443613413) (lf 16443613413)) (lf 8657838145)) (node (node (lf 121506572181645) (lf 8265006130714777223212) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664705568800) (lf 129749620351036) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 139104396091621) (lf 1099008059235991612) (lf 139104396091621) (lf 139104396091621)) (lf 3227955)) (node (node (lf 7046750217) (lf 119859653066816) (lf 7046750217) (lf 7046750217)) (node (lf 13893198023) (lf 7453151213295266594824) (lf 13893198023) (lf 13893198023)) (lf 68727597867123) (lf 3244397)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 9298167929425630068808) (lf 1417261) (lf 1417261)) (node (lf 131956429357200) (lf 7305739390291907379208) (lf 131956429357200) (lf 131956429357200)) (lf 1135043461982748852)) (node (node (lf 95117487743109) (lf 105565196386356) (lf 95117487743109) (lf 95117487743109)) (node (lf 1089971177462849682) (lf 860288693293219852) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 139103053766813) (lf 1098955282677465100) (lf 139103053766813) (lf 139103053766813)) (lf 141304224653533)) (node (node (lf 810733704834072708) (lf 9150359765465805717532) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064487979) (lf 122606955495466) (lf 33539064487979) (lf 33539064487979)) (node (lf 8121032807) (lf 8707755008982864412714) (lf 8121032807) (lf 8121032807)) (lf 3383707)) (node (node (lf 1564833) (lf 9298023799943902789678) (lf 1564833) (lf 1564833)) (node (lf 1035945575462789254) (lf 1044946171204460618) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16040911055) (lf 3522881))) (node (node (node (lf 1105927) (lf 136349106503696) (lf 1105927) (lf 1105927)) (node (lf 1417357) (lf 136354475212896) (lf 1417357) (lf 1417357)) (node (lf 5839151175) (lf 9002920909869565952008) (lf 5839151175) (lf 5839151175)) (lf 66528306077753)) (node (node (lf 11745239183) (lf 105565599039546) (lf 11745239183) (lf 11745239183)) (node (lf 101716973740181) (lf 1044957718492545036) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827023) (lf 765693304540315668) (lf 1827023) (lf 1827023)) (lf 909407)) (node (node (lf 6107389979) (lf 8265006121918684200988) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 945860937054306354) (lf 68723570860061) (lf 68723570860061)) (node (lf 1117020816129425608) (lf 8560235103986494619698) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3326229)) (node (node (lf 6510092321) (lf 9298167918430513791028) (lf 6510092321) (lf 6510092321)) (node (lf 127556839325832) (lf 1062970471157170268) (lf 127556839325832) (lf 127556839325832)) (lf 16175194345) (lf 3490125))) (node (node (node (lf 4899086345) (lf 138548129792016) (lf 4899086345) (lf 4899086345)) (node (lf 12953444525) (lf 860268901815189512) (lf 12953444525) (lf 12953444525)) (node (lf 189122443133000) (lf 8707529812508821061644) (lf 189122443133000) (lf 189122443133000)) (lf 1153058410315186360)) (node (node (lf 9731940489) (lf 123158724870216) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957911) (lf 909808494965243924) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990887) (lf 909808493555843092) (lf 1990887) (lf 1990887)) (lf 1827007)) (node (node (lf 33537319477261) (lf 9298239962830412316700) (lf 33537319477261) (lf 33537319477261)) (node (lf 516151) (lf 1004423675531460664) (lf 516151) (lf 516151)) (node (lf 9224444023324234301610) (lf 8707854095871248138296) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3326251)) (node (node (lf 3691372583) (lf 136351925076026) (lf 3691372583) (lf 3691372583)) (node (lf 761931) (lf 7305541231908302716936) (lf 761931) (lf 761931)) (lf 7718199347) (lf 3318163))) (node (node (node (lf 11476885643) (lf 105564659515436) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 1004423672310235144) (lf 1466419) (lf 1466419)) (node (lf 138003407790235) (lf 7748434228663000907788) (lf 138003407790235) (lf 138003407790235)) (lf 2072701)) (node (node (lf 14161191059) (lf 136353804124246) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 860288695038050342) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047274567) (lf 8707664934791293583398) (lf 7047274567) (lf 7047274567)) (lf 17249050817)) (node (node (lf 990879889489084556) (lf 7896107278036934131756) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 178127595175940) (lf 134155384815676) (lf 178127595175940) (lf 178127595175940)) (node (lf 9298240007368016167084) (lf 8560280153176907939914) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3375413)) (node (node (lf 1400875) (lf 8855419045659984740416) (lf 1400875) (lf 1400875)) (node (lf 13893165199) (lf 8117315064743311228936) (lf 13893165199) (lf 13893165199)) (lf 13724936103172250681396) (lf 3441009)))) (node (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 59927477723149) (lf 123159127523406) (lf 59927477723149) (lf 59927477723149)) (node (lf 1522266157846519826) (lf 891787497708158984) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 16712130803)) (node (node (lf 702640716170477700) (lf 131953475846196) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538930286643) (lf 122604942229516) (lf 33538930286643) (lf 33538930286643)) (node (lf 1135030266232520860) (lf 8707773006888699510796) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 1153060609606975708)) (node (node (lf 810733704834072708) (lf 9297978754052024352796) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1126004372998078634) (lf 1062972119015325738) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8121032777) (lf 8707691962986127622194) (lf 8121032777) (lf 8121032777)) (lf 3326217)) (node (node (lf 1564827) (lf 100067638165556) (lf 1564827) (lf 1564827)) (node (lf 7047028807) (lf 1098989367538212938) (lf 7047028807) (lf 7047028807)) (lf 1974385) (lf 3227973))) (node (node (node (lf 4765048839) (lf 9297861653864642740240) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 8265123247394833252438) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 8707854069482969071624) (lf 135804116164807) (lf 135804116164807)) (lf 113643749955258445950943288)) (node (node (lf 13892706439) (lf 136351925076026) (lf 13892706439) (lf 13892706439)) (node (lf 134702322573461) (lf 1098955282677751820) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101304993) (lf 8707628896098669903892) (lf 15101304993) (lf 15101304993)) (lf 2105583)) (node (node (lf 14698127515) (lf 109961632350236) (lf 14698127515) (lf 14698127515)) (node (lf 35738221912093) (lf 1062947375842844722) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315742795) (lf 8707908135768241799218) (lf 7315742795) (lf 7315742795)) (lf 3522845)) (node (node (lf 12953329809) (lf 9298276005921082507318) (lf 12953329809) (lf 12953329809)) (node (lf 7181393995) (lf 1062977068226936936) (lf 7181393995) (lf 7181393995)) (lf 17248952557) (lf 3539279))) (node (node (node (lf 900799099506311300) (lf 100066027552796) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16174817455) (lf 1004393985495842824) (lf 16174817455) (lf 16174817455)) (node (lf 1794139) (lf 6789149493632830849036) (lf 1794139) (lf 1794139)) (lf 8389615675)) (node (node (lf 1187981) (lf 1687630) (lf 1187981) (lf 1187981)) (node (lf 100617327796375) (lf 990873288258060308) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852597349) (lf 8560181044298291658772) (lf 7852597349) (lf 7852597349)) (lf 8658067569)) (node (node (lf 51131384569869) (lf 7600896322462261133356) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564855) (lf 1099000916973879352) (lf 1564855) (lf 1564855)) (node (lf 7315742765) (lf 1044946171204288572) (lf 7315742765) (lf 7315742765)) (lf 3522861)) (node (node (lf 127005875298439) (lf 9298167921729048674362) (lf 127005875298439) (lf 127005875298439)) (node (lf 893021) (lf 8707493781512778776584) (lf 893021) (lf 893021)) (lf 16443662515) (lf 3490145))) (node (node (node (lf 1155085) (lf 131952938975276) (lf 1155085) (lf 1155085)) (node (lf 11289920813158069854226) (lf 1062924286098661384) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1810525) (lf 828739301277106188) (lf 1810525) (lf 1810525)) (lf 68727329366109)) (node (node (lf 14161240211) (lf 136354475212896) (lf 14161240211) (lf 14161240211)) (node (lf 8120639541) (lf 1004411579695415334) (lf 8120639541) (lf 8120639541)) (node (lf 16040927463) (lf 990883183661121574) (lf 16040927463) (lf 16040927463)) (lf 17248952545)) (node (node (lf 270359) (lf 8265069181109560524844) (lf 270359) (lf 270359)) (node (lf 12027664488512367419398) (lf 990900776048754758) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1135039063399366828) (lf 9003074068540780544074) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3359035)) (node (node (lf 10994736881380184383498) (lf 9298239982621621616704) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 13893181585) (lf 7305676339897124077576) (lf 13893181585) (lf 13893181585)) (lf 139104933028083) (lf 3539313))))) (node (node (node (node (node (lf 155655) (lf 3424633) (lf 155655) (lf 155655)) (node (lf 129204227498123) (lf 119860189937736) (lf 129204227498123) (lf 129204227498123)) (node (lf 15101141137) (lf 7453286321284087955464) (lf 15101141137) (lf 15101141137)) (lf 136905641205941)) (node (node (lf 3020038157) (lf 1425454) (lf 3020038157) (lf 3020038157)) (node (lf 102816485367955) (lf 860278797688422412) (lf 102816485367955) (lf 102816485367955)) (node (lf 6241869853) (lf 8707691942095406694412) (lf 6241869853) (lf 6241869853)) (lf 114852675792889672658419772)) (node (node (lf 1243008891726479364) (lf 6715389547731715719196) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 136902151184565) (lf 1044940128051331110) (lf 136902151184565) (lf 136902151184565)) (node (lf 16040911015) (lf 9002812842170206535722) (lf 16040911015) (lf 16040911015)) (lf 3187075)) (node (node (lf 188431) (lf 9298167914032467279916) (lf 188431) (lf 188431)) (node (lf 113812943986823) (lf 1062972120894373958) (lf 113812943986823) (lf 113812943986823)) (lf 7449927759) (lf 3178813))) (node (node (node (lf 172037) (lf 100065222246416) (lf 172037) (lf 172037)) (node (lf 1351139265865949196) (lf 119861129461846) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 133605092909203) (lf 1062924286098374664) (lf 133605092909203) (lf 133605092909203)) (lf 16577880247)) (node (node (lf 3154255887) (lf 109963377180726) (lf 3154255887) (lf 3154255887)) (node (lf 64324987412501) (lf 945832893937762316) (lf 64324987412501) (lf 64324987412501)) (node (lf 794719) (lf 8707908114877520871436) (lf 794719) (lf 794719)) (lf 1056879)) (node (node (lf 12282159251) (lf 8264979100320919928860) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026781) (lf 97862910705714) (lf 35738222026781) (lf 35738222026781)) (node (lf 136905372803301) (lf 1062947375842558002) (lf 136905372803301) (lf 136905372803301)) (lf 3457297)) (node (node (lf 1564815) (lf 105565196386356) (lf 1564815) (lf 1564815)) (node (lf 598025) (lf 1044950569250971730) (lf 598025) (lf 598025)) (lf 1657395039200723052) (lf 3211591))) (node (node (node (lf 11208351879) (lf 105562780467216) (lf 11208351879) (lf 11208351879)) (node (lf 11745452199) (lf 9298276029010826690656) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568553853078) (lf 6124985642184786214924) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141303956283577)) (node (node (lf 10035172900632860393480) (lf 119859653066816) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1098979476296319124) (lf 1004396185324437524) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 942183) (lf 8707664924895688933396) (lf 942183) (lf 942183)) (lf 2056415)) (node (node (lf 8043618171440365453450) (lf 9298086840443081441308) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810909) (lf 891817741928415288) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906726091) (lf 990893079265771576) (lf 15906726091) (lf 15906726091)) (lf 3522847)) (node (node (lf 15369412781) (lf 8855301948771138011194) (lf 15369412781) (lf 15369412781)) (node (lf 129206509461643) (lf 1099008066416705644) (lf 129206509461643) (lf 129206509461643)) (lf 2105585) (lf 3178841))) (node (node (node (lf 5033517067) (lf 1277980) (lf 5033517067) (lf 5033517067)) (node (lf 16174817425) (lf 122604673794056) (lf 16174817425) (lf 16174817425)) (node (lf 121510733439179) (lf 6567806579146423091212) (lf 121510733439179) (lf 121510733439179)) (lf 16980598971)) (node (node (lf 3422724115) (lf 1785946) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 1062930883168428052) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15906709733) (lf 9002920916466635718676) (lf 15906709733) (lf 15906709733)) (lf 8658034753)) (node (node (lf 88521223348365) (lf 7379562415175108132908) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806492703664705601592) (lf 120952655151164) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 110016824881924623630630956) (lf 1062970465587003452) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3506479)) (node (node (lf 1035927981531652230) (lf 9150512907644345892928) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 43435743043599) (lf 6789068426640514777096) (lf 43435743043599) (lf 43435743043599)) (lf 16309182643) (lf 3309923)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 1053937981860438154) (lf 138551887888456) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 123159128375440) (lf 8707664918298619166728) (lf 123159128375440) (lf 123159128375440)) (lf 1135043461982863540)) (node (node (lf 95117487743115) (lf 138550143057966) (lf 95117487743115) (lf 95117487743115)) (node (lf 133603213598867) (lf 1004396184787566604) (lf 133603213598867) (lf 133603213598867)) (node (lf 8389369885) (lf 990868890009960460) (lf 8389369885) (lf 8389369885)) (lf 139105067180253)) (node (node (lf 1243022086335799300) (lf 7600833263271384809500) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 136352328261814) (lf 1099000915765919782) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076870068535266164902) (lf 1044928579018129450) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293443)) (node (node (lf 1319067) (lf 7379562416274619760686) (lf 1319067) (lf 1319067)) (node (lf 1035945575865450695) (lf 990902975072010314) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 16175194287) (lf 3408193))) (node (node (node (lf 10000375941) (lf 117657408552976) (lf 10000375941) (lf 10000375941)) (node (lf 11611234445) (lf 136354072559706) (lf 11611234445) (lf 11611234445)) (node (lf 133055538421906) (lf 9002902895471056437256) (lf 133055538421906) (lf 133055538421906)) (lf 9150697582724241866934)) (node (node (lf 5301985295) (lf 131953610063926) (lf 5301985295) (lf 5301985295)) (node (lf 64325524299797) (lf 1004423672578670604) (lf 64325524299797) (lf 64325524299797)) (node (lf 1843423) (lf 6567788569145960087572) (lf 1843423) (lf 1843423)) (lf 1007711)) (node (node (lf 14429905047) (lf 7379562406379015110684) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860085) (lf 909832140035276850) (lf 68723570860085) (lf 68723570860085)) (node (lf 9150666052579048063176) (lf 8117459203021131530290) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3178773)) (node (node (lf 6509830173) (lf 123157382692916) (lf 6509830173) (lf 6509830173)) (node (lf 13490512009) (lf 1099000918718709842) (lf 13490512009) (lf 13490512009)) (lf 16175194349) (lf 3195211))) (node (node (node (lf 13356032135) (lf 119856431841296) (lf 13356032135) (lf 13356032135)) (node (lf 16040452263) (lf 860264503768612872) (lf 16040452263) (lf 16040452263)) (node (lf 8120885321) (lf 666609714691473420) (lf 8120885321) (lf 8120885321)) (lf 9445854497302812360888)) (node (node (lf 1224996691971768328) (lf 138551351017536) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 93696104730989123407855638) (lf 122605479100436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925349) (lf 8117396136133673811988) (lf 1925349) (lf 1925349)) (lf 2023615)) (node (node (lf 33537051025421) (lf 136349911810076) (lf 33537051025421) (lf 33537051025421)) (node (lf 95509714816837451367415836) (lf 1004413779926663224) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16846250187) (lf 8560181064089500958776) (lf 16846250187) (lf 16846250187)) (lf 3162411)) (node (node (lf 15302295684) (lf 7896107285733515526202) (lf 15302295684) (lf 15302295684)) (node (lf 128656686538890) (lf 6567671468958578475016) (lf 128656686538890) (lf 128656686538890)) (lf 7852679251) (lf 3359067))) (node (node (node (lf 13624254603) (lf 136349911810076) (lf 13624254603) (lf 13624254603)) (node (lf 1080969475363537040) (lf 909801897895477256) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 121510733373595) (lf 6789203536828359393292) (lf 121510733373595) (lf 121510733373595)) (lf 16846250171)) (node (node (lf 10134659219) (lf 2064508) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 860280998456541222) (lf 35737953558581) (lf 35737953558581)) (node (lf 1941733) (lf 9003074038853966594068) (lf 1941733) (lf 1941733)) (lf 17249050873)) (node (node (lf 720662262378037388) (lf 8855301941074556616748) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953526433) (lf 129749620613180) (lf 12953526433) (lf 12953526433)) (node (lf 139104396091565) (lf 8707908146763358076998) (lf 139104396091565) (lf 139104396091565)) (lf 3277107)) (node (node (lf 7046897673) (lf 123158187999296) (lf 7046897673) (lf 7046897673)) (node (lf 16040714443) (lf 7748299118475156291592) (lf 16040714443) (lf 16040714443)) (lf 68727597867109) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (node (lf 33538124898317) (lf 9298239987019668127816) (lf 33538124898317) (lf 33538124898317)) (node (lf 63228026216531) (lf 7453313342881852227592) (lf 63228026216531) (lf 63228026216531)) (lf 2023543)) (node (node (lf 95118293082253) (lf 1474612) (lf 95118293082253) (lf 95118293082253)) (node (lf 1089973376486105234) (lf 828739303625916428) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 139103322218653) (lf 8560181039900245147660) (lf 139103322218653) (lf 139103322218653)) (lf 139104664527069)) (node (node (lf 85771907383428) (lf 9297933718055750565916) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124558541550665754) (lf 909820589593149482) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66528037642313) (lf 8707908131370195288106) (lf 66528037642313) (lf 66528037642313)) (lf 3211529)) (node (node (lf 1826977) (lf 109962840309806) (lf 1826977) (lf 1826977)) (node (lf 1035945575865442438) (lf 1044957722653294666) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16040911023) (lf 3547567))) (node (node (node (lf 2617319431) (lf 6641530507245635469328) (lf 2617319431) (lf 2617319431)) (node (lf 1941677) (lf 138553498501216) (lf 1941677) (lf 1941677)) (node (lf 5839151127) (lf 8707809033486695284744) (lf 5839151127) (lf 5839151127)) (lf 8121131065)) (node (node (lf 11745222795) (lf 109963645616186) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025331) (lf 1062954524816015372) (lf 134702591025331) (lf 134702591025331)) (node (lf 1843297) (lf 7453250299084138692628) (lf 1843297) (lf 1843297)) (lf 115457138689183988937637950)) (node (node (lf 10537361555) (lf 8855301932278463594524) (lf 10537361555) (lf 10537361555)) (node (lf 35738221977645) (lf 990889780932476978) (lf 35738221977645) (lf 35738221977645)) (node (lf 1117024664621465800) (lf 8707809056576439468082) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3391773)) (node (node (lf 10805813393) (lf 9297996782744185028662) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 1062970465587028060) (lf 1663051) (lf 1663051)) (lf 1974511) (lf 3359055))) (node (node (node (lf 9740205138888510980100) (lf 8265123208911926280208) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745468561) (lf 666607518017028104) (lf 11745468561) (lf 11745468561)) (node (lf 189124053827670) (lf 9002677717688710758412) (lf 189124053827670) (lf 189124053827670)) (lf 1153058410180968632)) (node (node (lf 9731940489) (lf 131954818023496) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669491) (lf 1004413777510744084) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990891) (lf 1044916484390223892) (lf 1990891) (lf 1990891)) (lf 9445859000902036996286)) (node (node (lf 33537050976269) (lf 9298275991627431346204) (lf 33537050976269) (lf 33537050976269)) (node (lf 516143) (lf 1044940129259290680) (lf 516143) (lf 516143)) (node (lf 1941613) (lf 8707908139066776682552) (lf 1941613) (lf 1941613)) (lf 3375405)) (node (node (lf 6912663591) (lf 138550948364346) (lf 6912663591) (lf 6912663591)) (node (lf 893003) (lf 7453115184498247565320) (lf 893003) (lf 893003)) (lf 16577896691) (lf 3375457))) (node (node (node (lf 13624369291) (lf 1409068) (lf 13624369291) (lf 13624369291)) (node (lf 32439284441139) (lf 1044940126038065160) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956933029675162) (lf 8560090967907697573900) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68727732084845)) (node (node (lf 12013723795) (lf 138552827412566) (lf 12013723795) (lf 12013723795)) (node (lf 8120639543) (lf 1004403883113906214) (lf 8120639543) (lf 8120639543)) (node (lf 7047274535) (lf 828753594928267302) (lf 7047274535) (lf 7047274535)) (lf 17249018097)) (node (node (lf 990878240020267148) (lf 8265042159511796252716) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 909835982755938374) (lf 1630279) (lf 1630279)) (node (lf 1080994218402152620) (lf 8707854105766852788298) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3424567)) (node (node (lf 32438747504683) (lf 9150566950839874437184) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092016033906830) (lf 8707610875103090622472) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 13724918087124272316468) (lf 3457393)))) (node (node (node (node (lf 1409359877) (lf 3506559) (lf 1409359877) (lf 1409359877)) (node (lf 1351112876580225036) (lf 136353267253326) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1522279351986053138) (lf 909801896486076424) (lf 1522279351986053138) (lf 1522279351986053138)) (lf 16712130791)) (node (node (lf 774698310208405636) (lf 136351522422836) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339638579221) (lf 891789698409218060) (lf 31339638579221) (lf 31339638579221)) (node (lf 1135030266232520860) (lf 9002920912068589207564) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 1153060609606910172)) (node (node (lf 98966516703364) (lf 7084387479601361141788) (lf 98966516703364) (lf 98966516703364)) (node (lf 1126004372998078618) (lf 1098983323848310826) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 108807751488355205487820872) (lf 9002839868166017318962) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3195149)) (node (node (lf 1826971) (lf 7896026217641687826484) (lf 1826971) (lf 1826971)) (node (lf 4899528713) (lf 1099000918181838922) (lf 4899528713) (lf 4899528713)) (lf 62129856946281) (lf 3260741))) (node (node (node (lf 9597689991) (lf 7084360451406527102992) (lf 9597689991) (lf 9597689991)) (node (lf 11142112669538808283150) (lf 8855446081551400173658) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 135804116066455) (lf 9003001974662858768392) (lf 135804116066455) (lf 135804116066455)) (lf 136905775554793)) (node (node (lf 13892968591) (lf 138550948364346) (lf 13892968591) (lf 13892968591)) (node (lf 12416622741) (lf 1099000914021089292) (lf 12416622741) (lf 12416622741)) (node (lf 1153045214564941984) (lf 6789203541226405904404) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 2105567)) (node (node (lf 12550627475) (lf 8265042150715703230492) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311917) (lf 1062972119552196658) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315742763) (lf 9003056040948131495986) (lf 7315742763) (lf 7315742763)) (lf 3359007)) (node (node (lf 15100813457) (lf 7379562422871689527354) (lf 15100813457) (lf 15100813457)) (node (lf 58829979639883) (lf 1062977062656868447) (lf 58829979639883) (lf 58829979639883)) (lf 17248952557) (lf 3162451))) (node (node (node (lf 109960827576454) (lf 102265050841116) (lf 109960827576454) (lf 109960827576454)) (node (lf 16174669969) (lf 860285394489851912) (lf 16174669969) (lf 16174669969)) (node (lf 51133398278219) (lf 747674507984289804) (lf 51133398278219) (lf 51133398278219)) (lf 8255135803)) (node (node (lf 1187977) (lf 117661569302606) (lf 1187977) (lf 1187977)) (node (lf 135801968418983) (lf 1004423673115541524) (lf 135801968418983) (lf 135801968418983)) (node (lf 860261) (lf 8707754996888236507156) (lf 860261) (lf 860261)) (lf 8658067553)) (node (node (lf 85837127663781805736280076) (lf 102266124582956) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564847) (lf 122608834625596) (lf 1564847) (lf 1564847)) (node (lf 8389533805) (lf 1062960569982206012) (lf 8389533805) (lf 8389533805)) (lf 3359023)) (node (node (lf 100067236438150) (lf 9298276008120105762874) (lf 100067236438150) (lf 100067236438150)) (node (lf 761869) (lf 9002641686692668473352) (lf 761869) (lf 761869)) (lf 16577880275) (lf 3514795))) (node (node (node (lf 15944059559947) (lf 136350985551916) (lf 15944059559947) (lf 15944059559947)) (node (lf 11289920815357093109778) (lf 1098983321566609416) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 6510321755) (lf 7453313345080875483148) (lf 6510321755) (lf 6510321755)) (lf 68727329366077)) (node (node (lf 14161436819) (lf 138553498501216) (lf 14161436819) (lf 14161436819)) (node (lf 8120705081) (lf 1004413778718703654) (lf 8120705081) (lf 8120705081)) (node (lf 16577798375) (lf 1062940778772791334) (lf 16577798375) (lf 16577798375)) (lf 17248952513)) (node (node (lf 270351) (lf 123156845821996) (lf 270351) (lf 270351)) (node (lf 12027736546106405347334) (lf 1004423676470984774) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1957999) (lf 8707908158857985982556) (lf 1957999) (lf 1957999)) (lf 3391803)) (node (node (lf 102816082665643) (lf 9298276011418640646208) (lf 102816082665643) (lf 102816082665643)) (node (lf 16175079631) (lf 8560054936911655288840) (lf 16175079631) (lf 16175079631)) (lf 136905641320629) (lf 3178869))))))
set_option maxRecDepth 524288 in
private def p25130 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x201439047c990221f223a2c80f0e890d4e40783528f7f203c3df46b790421ada3f1c81f0d6d1d1e40d86b689971f9426547458fc6132a3a1c7e909951cfe3f384ca831b1d140c6472d8e860632388c74703191c3e39f818c81db1cb4076400b8e22002a385c70f00151c16385800a86a71c14005431786a60c5a18cc3530631118e254846287d712b41f541438962050a743c35b1d0d372e2588dca86e70d641b94e5b86b6396a70dc50d1c353abe0d98e329bd71bb46f54e458a823912710c5e71c4137a61a98de89b830d6c6e04da9806636a2129c35f04a50fde25a83f685cb0d7417242e986ba0ba2175c35d05d50c761ad831c86370d6c18d444989661122223c4b3088d1116259844485c70d7417142e786ba0b9a220c4b30881110e2598442897f12bc25f447b896211ea23bc4b108ed11e62588478847713bc11d4e3189e238c26e7c4b31b9d37561ae8dd49d5b1c4c0f28503076938762868e1c8e831d040c64eab804e0dd2754c02701d23a9e730810c901313a429884d50c191d2640487488eef20243bb4dbb9b7609f2752c13b02dd3a8e0ab8bdc9d43077c0f0800d099a073a74fc5f71d3b0dd474dc7a110053a660738e789d2f0924038820e9d2b1ccc4014e938ad215b426c41438286372a748c043009e0ed2747c04f0a1a0e5a05dc0bb016e0062746c665092a1a72745c02d1cd213340e64e898a06369c00681e48e7b1e5c39e4e878cce0c72742c20906393a0e28185348b1716342c584d8900f20244034e8185ee0bfc4524e7f812e05da73ec5030a6139ee27782370399327e1eb83e1193d39e6013810b1cc338f41ba49658bce398248ac965127224ac19289149cef04e4048816e8adf1bc42b7869a9ceb12cc3148389088d398607f842c92e30ed41f6839692cb39844b8832712c908ee018823b03990c7e1ad831e9ce700b402180588eab1e2c3aa4e7191620bcc4664e6f81ea10ba736c02b022e39ae00a80589cd3010c0f24e67896212cc2144e658a16141c36b4e6383fe0c72730c331067a272272fc94f13aa0c9c4f84e5d81ea10b272dc667063d0dce37a8372914f229c17988c09b67140c0f0475f9b661d7a72cc0a704890c861ad83209caf0d6c33383209cab04ec0ba4e538aa601e41084e518b2e164c26c4e4f80ca07f2726c3b507e60e5a725c86f106a020c43f4c999932392c1eb8ca49c970f5464c4e498752327626f8374993332741ee8c98822b00cc08a4e478d861ae432a4e4580ce07f23d0c7d50f411cce3ea87329c87170c2da86d69c8300c40e44e3f8062074271ec7a30e6b1e2c39a4e3b87ba0f7c5ee467389a6135433947138a1a1c4a71cc3590e0207041b94e378dea1a7a71ac813102a1fca719c4a70dd212e2351c09701221a8c02380189c630b147124e2f8ed61cba716ce090dde1b5a715c4b509660e5a325c6430c961b5a3b5c80f0ed538a62b1855f130d389e15f8e258066073a711c4d90bfa15ca710c0ff08610b3e1aa82ce9c3f1c5c3cd4deb86a237aa70ec04f049e078a70dc2d30e2538662758e17845e37b270ac06f0799384e09e81390799384640e875e9c1f1f6439bc8150e6d38362d48e0b9b661eda704c6630cc21362052c54b0b350286050800f0149381e03783ce9c0b153c1e5866909b1380e1ac83729c0313a432485309bff06140654dfd8cca125434f4dfb8b0616a26fcc58303aa09126fbc06f07a137d624a86a09be7129c0da8deb09721e4c3eec7df0fb937c62758def846a37b601881cc9bd706d41b64de98cbe04d418b4de786b619bc2c586d69bcb12c41ad86710dad05e62f380ff052905de0bb818f02f1378e15380e70219378627d803d07011c5e40887169bbf00a406b809c8caf199c36b46538cae1aec3294ddd8e0e1e623f6c0290fd9376e0168dd981be01626ebc0d700b11fb606b809e8f3b1e7440287ec9ba700a46e9470d8e1a20042fc4dd58c5a04bc173405d8026003c02e4dd381ae016a6e8c0e90219373e316812f08891cc63f787309b9b18fc32286d69b97199423b411f89d6072a08cc11f00220462030c06d0135017e030800d00bd37262818dc785b2371602581e49b87154c03c83ce9b8319bc18e4dbf80da091c1074dbd81e203bc0d44dbb8ed6203c3ff4db989de07326c2c4b50b320fda351c16102ce02440d480ef1b091a8635086b90d45361604e801902c2059c6c24db7857a365a6dac5d104f936ce40e87f08f5b203c3d647a589e2073a383c7070f4936c6079811a9b57000c1528daa8e9f203c3a747c58e1a1f123f5c4f506fd1c2638487ea9b5f03d408b4dad802e045a6d5c3150ba209fa3b7c70d0edd1e9e38487a69b530afc0e44da789d607326d2c3ad0a65368e11b8c928edb171429947518eda20143a84da1819e367e3ed87278ff21c9a6cec1290afb04b400c45798afa133c2bc4d9b8256049c00c4715814e03321f1c565010e0f8a389c04f03c90dae1a8836a8c2b160c37484a9014e06cc25c87d70fb61c5438987cf0e4e1fdc23280cb07b6169a063c083018d183e30a84d10c1d366619589c29b2f03cc6cac5dd0529364e0c8819902e936461ef83d91aa1363e09c813d07a136361ec83e11aa5362e0c9819b02e9323e6478c9307be359a647c3e107ba323a6c4c6c10d7204ec18f4d878d821afc0238d85809606a26c1c1b506d1) (q (ReplayFast.packedGroup 6 0xd6c360835d06b20b1415f82b9161a2bd45788af91cf608a4584869b15de19fc18a89b705e6272a7c5c22903a13dfe18a827e9efb176c34b86129ef700e41c04e858a020e524cdc5d501d6107a13ecf7b06b60d747bb8af104fa13c47be81cb133608a457c831515dd09f67bb8af11ef62c347428ac11f16009c7bf85d104fa3e063b8873302153dfe7bb82a715e13a16586835b06ba0d6474280331f022bc40e782a109d62bd47bf830a9ef70d741ac83091ef53e362e885f69f170d6c1ae80e301ce0a445784f7b9ef60d647c28af49f130d7c1ac80df0b8a09c27c3c5db1cdd3e1617988949f070d741ac83089f032c341ae83590066073c2758b071efe227c185863515e93dfe360835d0d9e0d64184864e9ef73ddc578835d06b23df458682a11ef53df67bb8af106ba0d647188ac1053e3dee1848af49ef300b43d24f7786b60d74149829109a23dd600881ce9ee70d741af804303bd3dc62c185a69dd71bac0d88eea9edf1e5435b45e5884e11222f0c5e50bc11a2632e86889edb02140d5815e9ed71cbc0854f698a9215ca78cc0af1e313d9e0a2867108ed02ce37c8650816302c405980189ecb1be47af4f639da20db27b0c62b05d53d7e0dd84be824b186c09282d09e0b0d240fb8f048f031ddc3c0473d866a1cf2714cd9b00320a0c1734a458b02169a4c2ca451c522612522ce290aca29127adcf5b1aae18dc6c04f5b8c6618ec6ac48f391fa235422788f291eb3d6c47648d391ea234a7aec12f089135de32d86de91a7234c22688d891eb114422588f481fb32641ec83e11aed03e607e80f903513d5e2448f569eb711444684f59876614da7abc48b12a13d561ad813b03513d4e09d83209ea30ae47894f4f80da3d362a4820e9e1304ec72d48118bba184229cc48f0abe1b740d78f0910221b7a29bc537099a14e26d0c1ab0e521cec6d04f4b9e12367e6cf80ca8e5b1cb4065418383060c627a4c1af1e113d1e32d86889e8b09dc6f44f4384ee0c5a742c0f305211ef609784468dbf1b7c74247118e221ef239ec1310cba1cf40af4ed38ac23b4a408c7db0d5a20427a0c02f01353cfe364869e9e7b19bc79dc20506413c5e1ad8f169e7300ac6f980189e6f37cc02c4f35827a124c0ba4f33899e135c3084f3189e2072a797c1c90396003c267820e9e5b13a43084f2b86d6057c39d87929e5302a40654f2789e218423e8c1310fa13c962c18df90ebe169a781c137027200623e8c3351e051cae28d80550b4a1cac067472d8e4e1cb23dcc7d10f71197e09d8e568c2b04d432f86149e471aec361869e9e43199c34f4f1f81ea046a78ec6250dad3c6e1dc8f198b120fa278bc66b063e17862f086d69e2b16241214f1380660742788c66f06413c3e33284910d3d3b8e1a08ee29e1b029c0654f0b8d96094a784c48d0dbe0d52783c7db0fd21c9c3eb8e11014e160c6fd87df03da0332778c3411de13c160988f038cba0c62780c54904193bfe370836b0d121e3e3f3878e9dfb06d47384efb9c221c9277cc65f0772119277bcd9b05d13bd639580ca9de712347074ef1835a12347384e0f835e020c7578e0f0fb6061439380ca9d9b16047664eef89a20a52776c02f01393bae1b58ed101953ba676285a68e7b1a2439e88188e73057c39c80ca9dcf010c0f14e859d0a0d52772c50303c53b8e370836a9dc313bc0e54479827a11e276fc58107d13b7628683949c1f06bc70747cd8e6a1f32769c6dd1da63aba76dce1104853b660a2867108f116ae36584468b4b16ac35385a49daf06b476a4ed38fb21f6c3f387e91da53b56375836a9da71a2435685a69da31ca43c94ecf805a073a707ceaf1c1e057a738c6ed1ce13b3605483e89d971fa42d44ec98262057a763c06f01453b163ca87fc9d870d4c3cc4ec18112158c1134ebf805a37fa75ec51b0b0216a275dc3551d731f743fd4eb781be017a75ac51b1bf53ace2c482448e9b1d343fe47398e4e1ce2758c7c50f3d3a1634487e70fb13a067578d9f019939c61b58e638f2639663ee83549c931e8439f47558eaa1d0a711c0331bff13ac0e74df3807e01040d44de389ce14c26d0cdff02bd360e6d08eae9043032c2d3872b8e561ff240fc0290136207600980589037139474f4815870a111a409c02d039120463f485a68f0b1e143f0480f81fe179c14b411d801a005408e46a3805e1a8a402c4ed1c45185623f86149003007c08547f986a237ca063c1ab018d1fde1af8e848fdf008472447df86ae39623eac35f1cc51f4e7408e708e2b009c6f1436d86a20db2121c357048512e60d8871486ab129c25c42d186aa0b42122c357048908fe1ab823e859b0d54166424186ae09023cbc3511b050da61a8836886cf0d441b3436586a20d92230c4a908c11196254846487d312b41f447118f2e1c423cac7970f291e163cb87848ef71e5c3bd47698f2e1da23aec7970eb91d363cb874c8e571e5c395418d8fbe063239dc7df0e751ed63ef87b48f771f7c3dd478b8fbe1f4a394c7df0e51002e3c5800a8f131e2c3c4471d8f161c723b9c78b0ee51c2e3ea870a8fd31fe43fb47658ff21d923a5c7f90e9503b640a80ec8fcf205440947d1902a1f423bfc8150efd1d6640a87588e8f20743a3470f903a1c3a3e7c81d0f9d1ede40e87b68efb20743be47e58fde20023e5c7ef0f951ec640287b08e43) (ReplayFast.packedGroup 6 0x3b2e765836c9f8f3ae42d44ecb9d961e42789c04300563762529cfd1156a3c4c54e8fc709be3f545298a989fa32ad47e384df0d7e1b34542802706ea1e7c3f28fd1157e19343198a5315323f6c44f82af15393f6e7cb82b315253f465428027156a3f1c26f83750f461cd47ee84af032e067c2588fdb1fa20a6c302810d153a05bc24e815b155d3f462768fd09fb72a140138fc709be0dd43d1873514a62a641608a9d1fb62a127eec4b30962038c07480e715522a4c2f384309fb713b430786110d2e176c2ee8aaf15522a4c0ad80e9054604327ecc4b3096203d208ac0f302293c4e27782371e253f5e2ed8e6681eb03d42154fd585360afc16082b3150a2afc54980271713174407383750f321e8c3cf876b0e6a2e227e9c4ef1fa308dc0e54fcf89de3b3a529c1ef14a63f360168e7a9f9712c425a8fc98a8e0f2a7e3c4b3096a0e641d4839d14a62a847e2c04507213f0e37984971ebd3f06338814506413efe1a08b129f7b13041ba4edd809e3b727ddc6f70ca9195e37886569c5f38bc13f45f789ba17da7dcc31304213ede2818f5c9f6b14041c947238e621c8a7d4c5490aed3e962e085769f47151c1e74f958c66147a7c7c55307a13dfe12381e29efb126409e84a29ee704f423d4f5d85a60792795c6670d353a8616982949d3f157c5054e1f8d861aec5e1c6090d35080e3168f5c8283080c0a0831a90230af44084bb18bb62eb62338e6e974b1bb41aa4b898fca2e0613f8715066a17e25b9c017013d2dae0d68f2a96b703740504b5781d617542104b518d2e13b43094b4b801209fa5a3c4ed1ef920363ca880c93b7276c4ee848312591dce13f87730e852d0e2678b3589ae182a597c0d714c12c7e11c809e96270cd44e14b0d875a14ba575c1eb03cd29fe26a84d10a6929860148b0c94ab004400b809c949f0994299491d873214d23aac3a506e91066022805a84fb037404e423186be0d6413841e784fa3e4c0f342139c3e0dd20f3c27d149e247411881e71ee63e541ae835f03be07847508fa5006a004c26684d309e6084c5308a5f16d6389c5ab8a5514fe009c597421386be0d740f084d303be004c27984d5002a00d47d28ea1149e247410a823103ce3dcc7ca8b6b004210643aa8b2f042617545898b4715d62d42589c35f06ba07840ef84f309aa005401a8f9516ae2e245d68aeb96560e04219842c84270d6c1af835d03c2134c0ef801304263a8414d84f3006a3e541ba87990e0e1dac3a28b1316ae2bac58f8b7301ce3dfa589c35b06be084c5a38b1306fe15041f283cf16952cbe10a875505360d741ac85d1165e0c3c3188e9e965f17ac163475586b60d7c10982bf1c622d1c5898b5b1686174418a875516960f3c1f287eb16571c1c588c79906e91d562a087551c8910660108f951ee608c45b5835b06be0d740f084d303be004c10984f309aa005401a8fa503ce2cac58883750f321c1c1bf838107ca10cc1e78b2f0a82019c3a2835308322cd2527c91d04623dcc0f78235149e08dc1f08a7a923b0d741af891c96d70e741d48a68963713c416281d084630d741af8231123b3e8c48e4a7789a615ea48ec35d06be077c265c00d039908c61188237177908c60f3823116363e545c08f7314ee0e7c01c835d06be14fc0ef81e11f4a004c26984f316760f5c5c983cf07a20f941bf87a7099617541ee8ba508ce2ec2118c22906b60d741af820d1f1e082a0f3c4df09ca138c5e18bbd16ae079c58d823112392d5e1ae835f05823a820f3c4df09ca2f0c5ab8fb503ce2cec7d48b6a9f6b2d5c1ad835d06b20aec59d8b6b062a22d417988a29f530a747d44fb389a615ca7d8c4ed0c16135c2b94faf9ee21d7c3ef4fad89da1a5c3054fab8d821b3c32a4fa986b60c544494fa7801a005408d4fa586b60d741af81df002a0a6426a81e083cf0d6c1ae835f05260a4426a801503cd3e8e26681e09f4314fc3a24f9f86ba0d643e94f9d89a60f3a7cdc0e7054e3e5c74a88009f2f13741538f969f331f143d44f978ba217da59ac42d16693e561ae835f0a1a013c0f34f9386ba0d7c6d94f918a5a19327c7c4d30026079a780c5471bed2c3602d8b0980260272583c329116d2be61f68dc2945710d45154af589ea0dea578c4671bed2bbe2dd85788bef18cc2fb4ac18bb6182a543c0ff0bce0a6248dc5470ae51da623384a08d6f160c12087690d6d09f6780827c921713c40e64909841a082c483c4cf001e073213eca8715e22bd448d827d06b606540ce835d06b22be45778b07058a2b040b78157120e242448582f5065224543028916960f246c5438af915de2bc457a8195033a0d741ac8b07158205bc0ab890705e6242a583cb0d12362a1c5778af115ea1b04367803316122c1c327863510fd2c2648d8da695df087410b8aee95e3246c13e82c105660afc57c8b0d15e22b047808a8702ae1744073827d05361c54397876b04fe0f8418a8aef961224745774f0192360d7c1ac89b781ba09a248ec35b06be3c0248dc27d038e37bc4db8ac1150e09f40e286c906b61b040ca819d1cf608a45848af902de2bbc0ab891d12362bd416082b3161a1a6c578867f062a24b248ecaf9161209f4364835b0d820d6448f831515e20aec586869b0cfe24ea48dc2f315f209f4364835b0d820d7448d831506522bc448e82bb0d3526de13e81c50d92))) (q (ReplayFast.packedGroup 6 0x1e8c39a8a8b086a053421d844d00750536087829b1ef100ee05583a109be009c1ba879b0e1226ec28f86e915161e6438384b1035e05340c2803b0fd60f9c05484610906213a230c3550c721f5c3e78460829b06bc02984a5029a0d543eb87db0f9e1c9c06686390266118c358870e8c7312c4418414d890612942588fd7109e29340a64381815626ec1c0845908aa001c01d8639020e06bc24584b306aa1f6c39380cd105d2a6625984b10bb610c2545c0ab06ee14441da83a111a118362ee860c949313c4518c2c1039528ae2ee8297137b08a419043bf89e20efa4cec4f11bdd1cb67c2899c885702ac1d0842b11a1161621a8a04893b00041ba442b893a2bfc2c28a8b08560f54582442b89be02ac1bb8511076a0e844dd84af096212d406b8413093616740a482cb004e0dd43d1879b0e6a1c2428f842b1fae041c0748b008b0b065c0cf851100fa2c740818585160a05c4388c15910cd16162888b1d0206400a24ecfcb1616399c1f08a8a886f039c2e88dbb1f2d10ae3198b0e882f1a6c24e40ab89be02ac2888ad7137a0ea454c40ab8a220b2c2158a2b15ae26f44dd87ef0f321e8c39a80aa877f0b040e740ab8e5a26f400f8a49095e12cc25284b1096a239447488dd11ce041c20b843701561d1409981af077e1614388472d81d2039c5638a2b0bce28c20a6c1ab02b205343964ad795862bf4569c0df1ce52b1e25984b101c603a42188a2a95870ebc4c14a8f8ed61d1413f853b1f7129761608f78948f00a46eb49bb8a2213cc27b84f514ba26f47f882cb09ee13d452e89bd148e0a6c2798ecf1ef213447fe82ad054e26ec5478a3094bb291c14d84f30a22014c1d5851514ba38ac54cc3b511a1297635f86cd001a073c2788a5c951f2bf4525c2d3052a00547ae4a31896612d45184a49896612d45258e8f1491291e27a84f7148e3ff431986cd0a221afc52ec64d11d9291e27a84f7148e3f5c5154a47874a144416584c1148303a473c4a31965a3a3c5794a2b896612d45808e8f16f5276e27882bb1d9d26f625984b514da3a3c52e49bb896612d45a48e8f15ed262e079802f0235260e25984b51f89226644d844d1131117e25784b50b821a0a165c635015a0b2c22f823b15d2137c7eb8adb09e22b0c01884b1096a385456b853d130608d40e8498389e20a6c15d8acf159217540758773062a385c563445f8c6a0b2c22f823b15d1117e2ab8fef08bd1a0e06e84128c6b117c165816d15a50b2e22f8b1d150a0b2c5298fee85972eac05681a50d7e1b3454c868305d22a2c4c1864f157e18d44c18abf13760b2c54982b9113e0aac54e4983858a365c54e8a93053a0b2c4ce4683953202b435f84b30d9a12d47478aa11c62193c34146998366360a341ce31157e18d47ec8aa9096628aa26dc4db1f41117e36386bf1c9e1a7c34c8e4f163a117c4c18aaf15761a0c54e4983846a00cc58d8983178e2e1c5dd4983930619f43408b7093072ee433f8b6888bf1a640198e4f163a02b435f86cd13062c6c6d4864f08be2abc5dc8bbb16aa18d44c589bd1bde133c6df8b1904322da24decb55034a1b341748b05137a0b2c59c80f305723bbc7a8445f8d7e1b340198983163636a432780ad13b628c47ec8a4108be402451d445f88be02b45238e67173d291e31a8a3a94832d4c733845f169d28c62588a3093b712bc0cb819f09622afc54c81750c6a291c520848312ad260e01986c7095e065c0cf84b1046a08a45578321151e05d454e89db062a2a4c07982b9052e13440e7469995be393c5748ff915da19f436386bf0d322c7454280311fd62b7c5748b1d150a065c0cf8173159e260c10c8ac701ba01824c1c4af0962260c48b4ff9963a2a1401884f1039a3fae58e82351509393e58e823b14a52c767fc8fcb07c22c725d5c4f11c4d2e1e3418b74963b02b45748b1d09ba401a58ec0ad1ff22ba47ec8bab17822c745c38feb096212d41e5853b099e00947278b10a00f38c45e34e4f9c9e1d1410a85d51ea22cfa7f5c4b3096a13dc27a90069c9f1d3c3a28e4f0baa173c1898b3f1fea2f1a5c3c3991fd60e845c34983930e120c4c1500d81d609fa7fbcff70f35402e06f802b1cd6046a289c5130e893fe67fc83e107b22e6a7c5cf8b0641401e5c38e8f1615214e4a7808310a53fe68038ff8a0132ebc31a8b52a00f00cc73d500581be103a5a8c5dd057a2d427fccff92007065c0cf807d02de2b4e25784b109352b0e25984b509ee13d45618e8f15a540065178a350906253a7ffc6330c762d72388c71107d13ff625984b5161e3a3c5c54ff987b23fe27fdc035096612d47478391160a0ebc01b8a749ff30f7c5c84ff78e12147a7fac5dd01e60af414b4e67896212d470a4dd18b9e3f9c6e8442b896612c42158e67002a13547154ff3899e08427f8c0451c553fbe36386bf095e12c434d84988e1b1c343cf4a77899a29da5e0c4b1096a01e42a983d2972f177414b4ab5895e12c424c40ad9fde2f0455a83d7172d02ae05580ad06a53fbe7e58b97096212d447383b911b93fb625984b11c413fae25984b1096a0e3c1c884d300260f4a7f4c10b1fcf3a542fc4fe588be239a7f1c5dd0c253c560578f149fc300cc58d4fdf896623927e3cfc706a93f7671e81069fb711547eac7c90f352ad625884b51c2a3f2c55a83e117813f4637585810362) (q (ReplayFast.packedGroup 6 0x13f42cd500f870a1ef24f7c9ef1266120c4f647d181be1f4274ec4e5004e3a742fd47d18b6e1f425e1c2ff11f91f463e88bc304ae100481090350d7a1b2c203903f20461244839900f0f72277a5e1c6c50d7a2f0c84986cb178641e483988f497871f4484a8bc30d8a1af434d8605202a098406e9013212e1f4c12b905d0a961d1a84bcbc30d8a1af434d8605202a425c84c812b1c99426609790968a0f141c0f050978d960aec1734ebb8dd23aec2d35095846e1f42849c69b0c0a23d275cceb920cd421e1408e868fa3421c80990830fa1424627e908f89d614ca5e5cbdb03d62f2a681c47d0d3d1f463e8826a97ef340c62081eb17ed340e0f781e91a0542362759014a0271b1435e901292b7304c67b81ed1a91114648a892108a22446488895aa1173ae476a4bd597aa0e745ed4d7187520e7c6b850898a3a146c480508789de165275ccec51d7125be489896ea10b1ba475d85a28287050c7d15083837a0dca6dfc0211b7d41761da83fd20b94206010881aa0ff173c2e88c08a0fb001c73c4daf805e36ba83dc5cf0bf141e627e907789ce14ca83ac6c50d7a1a6c5e186010b152dae1938b6a9f8f1ba47e350738c0a10ea807ca8b201e00542175071804e206a813c5e7204d256e4ad8934924324844978967066226fa4efc44f11a124a64ef8928a0df1b1435e869ea0db384478a495b938a0cc44b6492192420cf4193895a92432434192892096d704c45b549638ac63ae2494d0491191244e4b18913064a24a2835c5170b51403e3658505201e4102834c1b511a923d647a88e8a0cf1bac1b64eb98dd6169a64bceb90b4925861cf8c96924f0b4482c824092232584493832512214196302864ea0c718143284963867a0c9c4b14961867a0c9c4b0502ba05623a24efd049035a21aa4abc1ff1ea51f4636286bd0d362f0c3008e508f0b3d243c287d09257255c19483411255255e4ab832713bd418635e84bf092232662a583ef079503f664c83df01f920fe4248347107d417e0c884bea0bb14142cd505b9a960f5c6a150598eca1de282bc5430ae5269618e89a4a0ab15c426c502781fe10ba421c281204e0c7a1c1c03d0705016e014805a906f210c19d8341106d210e41e833910852c260068b08a0a70644174500d8ba24032828c11102dd3ff636286cb1ff9413e1ea83df1935413614081409e3704ec78d831ea097355c1f08c8493f31b9437389f8a09306d40d78860a08f0e941d38c24a08b0d1c4ff444f889e23b2821c7bd11a54106282838ea07f06fc25f5035899a40d281ec2a31a3d40ee6a68ccb054e346a479cff911dd234e46988f2a07318042b7503786460ce419d892c9c9b393428283b49ce3139c7385035899e166a819c3390676255a4aac33906762552818c54b079d01ae0358069035140be2a6820ea05b01d40d4502b889a2392814c2811cb6409e0cc82e6a01304bc80482ea80c300c403050258f761e4a811c4fd0a65408626a84d70b35407e17382e50256078a405c6e30be2157c405863ca03b150c2ba501b82764066140831ea02f1b1435e869aa02b13f42984e7189fa14ba2cac5430aed16462ca85909abf39c46af501385821a6a808c02f022d403e2228441025a0e4a804c5e709b1401e6e78308a0070e5c02682ea9d93367422347b9888e3b242204135826a1ee45d54ffd88f606642244ff98be2225a7f7c341122111e624a84789fd70a046ea4fd9825e0baa7e2c6bd0d961932764c129085d398e0d783311d911e5e3768e630f2d3ee61d48bfa8e8f363464383d718fd13ee33b8746870713ec1c14fb5828a04fc2174faf825e0ba2582c74f160935be620839f1add3e866bc83d9194d3e1607c842e9eff0e9c1cd8c2c97871b1435e8bc2889f113c4724f51901e0baa3aec75d0ff93d3e02781e2985f30bc1ce8c4290f321ec22688789e6b0f6c1f4480b9dde202a04dc01701353c6e15a816e9df30ec40228fb49de70ecc02f4eef8fd21682771c3151a7932361eb8c8c9ce30f646494e4f80da027a6becd7d07b232aa715c029013d37e60db816e9baf0fbc7034dbf8ba2206a6ddc045072536d63b5827e9b3f1744073827e9b2f039c6da4d778026083a169c4d1099a0b4c7ae801505312bde3128af6890312046bb4d838b063eba380c1b30e01053626f814c886f0a9c21b465786b6195a5d5c0af1e3504d609a8ef8970f0d247794b7b836639c25b4c3571bf12c1610d8b0496ab0cf476b45e58c4a17925a7c1ad1dc52c6e0dd8f348fef19bc3fb47978dda1e5a585c02d1b4d18d61198f4e8207040c31a4b0580ca14fc0fd4b0189ca2bfe1d3837495fb119c1e84af79b3a00641c5844695e700ac08d47bd8c5a1ef256fc4fd09fe1b5a56dc5dd056e184256bc5031efd0b3e30c82ce958f005c00880db02d6027254cc04d07212a2e2828392909f01240d44831856a05ca3fcc5e1052d1fae2868e088f9f06b40d888228e1f154c03c849507a116462c884d88e03029c6cf8eae8d631bb43fc46398ac21b742d343eb815216041f5451f83821c0425f446380ee11bc1e8446180da084221dc6ef0c990f9e23f8eae870306e4701414d873a3aaa01dc511059610ac545804300a602ac1d084df004e0dd43cf87cb0f461cd43cc870701be0e0421a803b08b618ec52e8b5300b2004454c403b804e02ac1d084df06ea) (ReplayFast.packedGroup 6 0x1d9c10f8243047e3c54195857f03aa237445c88a9096a3c2416b8656844f029c39487bb01922eac02a911711b9088e0dc86f501862c7c473837311d6088c443875f0b0622a4182881511da237437185190b52382c5d5422382fa225c12a887703721bd40618b1f11ce0dcc0438563044e22e432f898b03ea11f424b822311d21d6c0d986e91cb1089e19582270eae1d643be87f31e8a16944548519060a23b258fc13d08f212546fe8173163e05d23afc1b911d6030c37a888704da07540538583048a1d9c3ee875f11ce04f424a8dfd047205d23afc8eb07ce1d7a746c1f503ee197c45c48159f8623a40dc8373060a23b422688e50c5a04bc40a88f48c6b02fc8628f8482fb06e41b982ed0dea0c0485888a911da18640be825504b6097443b882d11d6146431a875f9f8623a231ac6e30ac616943fa87fb100e1f7431e83e70bd63a34473417da16223b40dc8373060222a4443817d04c2098c416875f11d505f681688870dea06e41b98635117221dc0fb83011152075485888ed05da05f4416826711d614642c1874984821d8c3a481f082fb221c31a88b910ee07dc0ea861905da029c11f87630ece1ddc3ee82d102fa446423e849711d21b941aa51199b5205da816c8870dea06e41b98635117221dc0fb83011152075485888ed0c320bb403e80dd105a029c11f87630ece1ddc39482d102fa032a78dc20b00e240b231ac6670cbe3c2478d82b70c6a1a6a88bc3fb11a11dfe09d82cd05a209d4090831f06363d543378e9683070ccc0fb865d047e1d8c3b087770efe060c1685059a0b20b3213dc5d1062a09ea368c6c50da21af456f8e00a22b0c1c889c6050ca5442e18290b38c46195282ac4d309ae0a5c80f4d8189c6137c2728d809ff7182c26a85309df30bfc4654a398ac6159451c4bbb89a6133c2984bb989a6133c2974ba39b9e1c4a5c8c7bd1bae3d3a5bfc62305cd0a0e14182e296733c0c0b749b7846a26da58cc3ed1df12abe0d8883294eb415434d49838066369a26dcaaf015a136c885898314e9136e55782cb004e02b44dd84df06ea1e6459c803b17762e8c5bf8b9117823f2c58c84db17712ce625884b51672018c1e68b9116ff0f641eb90b296732abc165802716720d4c7fd803d16fd44460328352955f44445c88e67155e3f2c1f08bb8a22337c41ec8aaea21f12bc25a80d70825260e1cc839d13062dfa886c0df04d9442e1cc84b3096a0ea41cf80ad21ae2dfa859caaf08be2ee259cc0e901ce2ce25d1c5d10b9e2ce659c8fed1745043e37085612166043a210c0e90b9e1082884c1b902e5262e784813b1caa262c0b951078c421102882c3071c05165e1af85970dad435e280838e9b9712446e548198052435a343c8190d0d440e15d831ea203375487fd0271b9d43f62768572a1f70c141c050f98a32168a87bc1450ce20c7a40cc8190f2a0daa406c80d0c7943d6274860aa1d313b487445d78bb2176c2eb81a308893a7e74f8a0ea1e73ba436b50f183421122334c6690cda136286dc4e521b536b60078daca1df091c6eb50ed84ae375a875c033039943a62a384d88b6316c436b50e7857236c21e0c4ad0952019c2a083c0a1cb134c2bb50e38012022a870c6f70c42193286fc015022d2c7e037802f163d43767588374a1b70dd475890d9895212ac2e7841aa1af01bc00c47c78956129c22a90d10f7e1f1a86ac7cb0f512bd625684ab15e9434e3e58454a1a312a425580e908391e2e01c837c815f02bc3c54797836a1e5a867c5fd0c061642865c35d0c461b5a7c7c0791f1d013e02790caa19b149c29084d896e700445b950cb8a1a0e4a864c629088d431e67583d519c943162f185df0dad430e31286d70bc61122860c50303c917662ec85d70dad057e0d583490106057a85fc4f10c2542f619f836aa177044408980ba9d6702bc75950b98d7e065c70150b78b1207543ef50b58c3e187426c50b38d5a1a1a82ac56b20a942c637d830707013a4e37b8e930c3a17f432740cd836203327b1c52d1f7503367b180cca157149485550af8cca1984361843b0c061ee41c48e08a15b00cc0e443c5878a0fda855c52b1c111d7e28c86e3014e37ec3af8b68a15317f421d50a78c42111a852c4e50e2a17447f350a3871e4104850c5090dad427e56f852ea13b394c1294f0b9e160baa024c049072141ae2c1906aa1370cbc19d89c2a0d71b8c835478b8b123c643c58244966b13b459a85749b33176c214495f9b32426c4ac832312bd426e19b8325134136664b58d99134d42662c0908aa12f14647e85095899a134c2ba5051833605ca058c1930336025c6fc9051022602c2294c54f0795148e29185291c113d4609787bd1b9e375c7a84ee98a4e1484704478b8f761d9a01dc03b0159043e3758ee906cd042608780030211196e28083b10a65168627384d30a8a192c2984465845a3ea21f4c3b90b021b742af84850cb616843fd878b0f7611940c283e8a1273df46fc84a2a0f30bcc45650398a36169257fc01f15fd36be0b68dae93f31b8c4fc4115857204527d7c661207139c62d68e709603008458044798cca11e27a7c62d1f5d375e2868f4e8d6f152c6eb45e5825217921abc3570d6d3c961ab8f2495170fcc54550738b5a41e282ec2ff11d921e643c887ea06b40ac47650098a960f2a3a6d0091b9d07ce3a681f2a027)))) (q (q (ReplayFast.packedGroup 6 0x2344257812110ce015402f818910ee020c06387251c2202841ff85c10b6e23745ee90b71e2a159445481f711dd06260c4821f848223a410f8877037a23b40908867030620b40d58255110e38e4053830511522da43b38729010a032a120c183105a048443381ab043e21dc1118e330dd209547838886844704842458866843f060c416812110ce020c0d5822311de0d2436e8561170e23a439588d1043e36841fc87fb148a2372111c12110ce06f447686fb044623a40e09105112e0d0c0e08183105a04844338083037a23b437d8ec10eb612fc23e8da08447060c416812110ce06f447685630916075c70785110686445444b41bd830620b411188eb037a21dc0908867048223a42b1848b0a32075a120c22311d6060c41681bd10ee048443380830356158c395851911a216943fd8729019602a41fc88dc8447060c416812110ce06f443b808304460284416840511a2017c02a851d0b8a2f6a111c183105a048443381bd10ee020c0d588e904461f6c3938f0d047f097444342238dca122c1aa41f78dea07d40fb88b90cce195c18e82d71c0506f60c486e30a32060c416812110ce06ac12a8887014e021477a8dfa8313098c47541878cce38da0c1c22304b60624476818303ea0484433888703ee22e41338fc111d6239c3718583030e06f4477821f069215847a388170a323bba0dec26711d6160c0c488ed0dc6060c0fa81bd0dea421c3338e8706e622a413a82b705da075430c869b0a320b342ab8eef0ef1061e0c1888703ee22e410a81870cce1bd47708f310d35061e0908867112e0d0c13388eb042a062447688ef0c1e23cc2b08d6d212a378c0c34221a12a378a0c4c1bd0df6441412d818911de098443b818303ea06f444381f71172395c7438373027e0c1414a84d10395062611181890482088411f42418ac21b7444b812110ce0d1c10f818303ea1a247a388b91f82239a113c6fb037a380a110c583102e1fa431c41838446096c443826711d6160c11388ef0dba060c0de812110ce0d242b082411c061bec1104241860a088647685190441089e12d8183037a089c1828372844f23b413388eb04c221dc0c188870b061b8c28c812110ce06f41b98301112e0d0c2b1822184421d742d141838306062613388ea8307060c477826110ee1bd445481bd0242219c1ac8189220a225c1a182f10482089c30b86b30c362394121823f03aa1d22121c4b30a22146c46890af0dae193485490cf0bd6180c46e82b11ca21dd4836888684831bd40de9105112e09841ac827504ee22e43338e5b1d0e0dcc0cf807504b640bc7a686d70c821a6a113c18311de062445486f5037a441444b82f1044e08fe12d8886844f160c0ea905904810626476818311de1b8c45486190dea096c443858303aa146417b8927048206243b18e1106ae201c3f886590c7a168c2f585570d35060e0c1822384c221da10fc121091e219a0c1c26711d615840908867069222a412d888703aa160c12087610eb208820bec4cd09aa184a090c121044e23aa0bdc1e103be134c6bb4121824223b4858889702fa23bc2ce817b0abe095412d88770af220b41a280871c82324a092c6fb070104860be88ef030621dc09088b9066605ec12d882d04ba23ac0928e3911d21224769412582f609744758519030621dc0be88ef0ac2048445c83330db606e41b885a50fe61f9c1118688824305ec0c1887702fa23bc10f812507021bfc47585610d72406c4548d8904ea3d4c0dc90b904923d5417b851902421694167877b0ff90496092822784ba05ea0ebcc971d5d049610f818310ee23ac28c817d11de158418088a90c320bb436d81b902f6096c41685a50fea1fec3bb88070fba049431e81d70af2089c47484891d5d089e416818310ee05f447785ed0bde23ac28c85610b4a1fec3da86310a3e11f424983e311ce0ef41f4874511ba1e641fc8b010a6e017c620421f830621dc0be88ef112e0d147fc86310c1e087c17e8d4c843f060c43b817d11de225c1a28ff90c62183c0dc81c91c82072c10f800f192a133c277813b042235b410d8d10830f14646b5418384aa05ee443817d11de06e40bd887704c2098c41688eb014e1b742c1855f1e4a3dc46c188a90fe6074c3f3818311da14640c382ed06e20c0444b8ff910161aac342822388fa122425f88e8830f38e47a7902a83071bec87d417b82fa23bc2b28887037205ec71c8e0311d21b6437d86ff091223b447585830a3242140bf902b1e4a2e44454417b82fa23bc2b28215110e06e4176817b112e0c0485888a911da075430c86db030622e409d8187024a1de43b28eb316d208fc46e88eb03ea3f0418d883107fe1262092c1251fbe1dfa0c3c61903aa061c05382d1105a1de413387e911d6160c87c4183866619740fb8183030a061c18c878105a105ee0be88ef0aca221c1a28227117219740fb8223044223ac3ad875704ce1ca43be882d0632029c043817b0195089e14d8215037204ec10fcda91c8205ba0bec1b906e605f444b821f105a098412d826710ee221c4758e8d0b06158c11188b9131611f424b88e90dd23aec2d3817f1db61fc2111c583065608843ab87591c221df43f98243048206140ea831911521a9418285a30a3223b210fc17d112e06e41b986f501862c7c473822304c6097443b8887014e021c1138e8d0eb6) (q (ReplayFast.packedGroup 6 0xa54008829309e226f40e848e5895e12cc4729034937b1b1c0cf89bc91cb0a7425986d51646067c2ee86c7095e2d1447488e50c36112c191833711a222e443b8f3b1fb91b5614e829b0daa0a941518103159e38c4565410395da3e2c0814acf859613a43248275034a1b3408f830d06220bac1318e7c8dab0a7414d8acf054e2d145ba8a5d14ce1b5457dc0ad03da00ea36ac4f10c92047c0e7800d21e62d7c27881cf001a29745338fd716ca1b5436386bf10660c4457d82551f0a078a419c3a31f3120be419882f089a20d27c5c3bd16b92b3e14e8b45159e0ef4165429da1f638c47c5829f053a2b3a7c5c29b1f1613ac0e7801121f61b1c0cf81cb04520c845cb8e3116520aa456450fb85363e2c87d82ad0556388c56750fb9f160a6c7118aed05522dd27c5c2cb055a0aa47c5803b16e93e2e16582a9055a2dd4165829f05520a6c0e982ed165213c436681a505d21b1c0cf85dd052a0a4c0088f8aa1f30a9c74c4a59804e008452c50f3896612d428083969de7037c7794f99886a42947cc899aa1bf0be446050d38a0614ca85cc3bd02053e564dd8f94a16f16ec6f150b1896612d486b50af94ce0e7c5af50a9804e169a852c4351bc1428615390a49f972dd47c68b289737003486f4abb8ca240d2552c4d709a215da22fc3d508be3f2c55d445f87ba2e6c1ef845f1549421601b803901552aee25884b51c2a0f741ef8aba9f7f122435846358b3212d41af86349a27181c328485f9f7e217c19488608b7f0c043bf884305ce1ae468945b18b7e16c240ec00f103941fe0148f368c0f181c2ff84d8a0db375c3de506591c6113446f506381e60af408d50598ba2138433f853f0bf21ffc829c74f0ed6185a20fc0e9083d3d2e7e082989e8f3d1c09484428c1b13a4324860c8107020c7a5505189123bf2816c6210ca140ae1e883f6a0371924796501989161c020afc73702bd36162c18d849ff313a43094fdf89ce15d2427c04d109d3f76295852509b136860428da08ce3051433890189c671224719407980f2154c1074ef5a0360a046cd8ef49fb33c041e8854f0d3d3e462c08563211539862968e609f0b074c732850300753dd605e80189ee30cf477e4f4d813202446ce4e8183663a027a3c4410f7a189414a40018002001c0854f2b8a06140402880189e4b199434d4f1d8dba157c7a342d385660b4c0e7476389121d8a78ac50309d219146e685d90aa21362787c2bb1e1b3dd45cb45058a0a428244cc899113d3c1e2f1846908610d9e19f836684f70a9413d46d18da61b422ebc4b30bad1d9e1818766819f14240674aaf836a2aba77dc02d03990a0e09382829deb1b0c1754eef8de63c3a71bc6651c6d3bb63c983649dd706d475d4edb8362419a769c2ff0a323612768c1a104a53b2e0d890989d8316040da908a9d5f199434e4e8d89163bf22c9c59304a539866bb86530c460c223bfc6c30d761dfc18f4e59848e09aa724c16d00de3bb2707c0271c1d38d630f850e9c4f009c0748e0f9fba0dd2705c19320a1362683f8c110baa30e24d8c9b112a30cec19c8950936326c41a089189b0b1bac7654d8389ce15ca612c39f073a30926bec4e506e935de37b8f909ac31bbc8324d138322380a25cc4b91df61f7a64fc3a91a25325e31182e8975736446414ba38d861a725c3cc9f1af92d2e193836a89eb137c0a684f51c911bfe37f8380963f1be425f40cd8dc203322d9c6e90b021f8c3ee85b295630f646b04701810a1c021b3c6e106cd29162e082729317188c1724751862a09fc3a88e44924f04ec18d4423895612a421148f38b8215ca0c1c28105ca0b8c3618182907b1b0c35c865090631bbc8314817894603f240ad0531c05202e7f08176900f1b0c34d47f588fe04d23dac5810ac63aea3c0c2db03c91dfe0c78e028ef706e41b94779833206440b947778326094a3bac0bf1b091d9e1408b7e8ecb04dc08881728ec7157c75d476185fe233a3afc4ed0aed1d761ec8d5c8eb71a5434786d68eaf0fb47d1474d893e03f23a4cbbd07c22ac236fc48d035e1b7a395c309172e0baa393c5430a8a1b5a372c62d0e991b6e19e883c8db31ae42f446ab8c461a9e377865481ff03fc6e74639825218e2039c5db085d01c603880730aa91a9636586bd0ca91a262fe860309b11a1637a8f2a8c7b142431083968c7318842224427871204a4222842709b1186e06388c48c2f0c545a581fc8bdf1a5c48d45ed8d2e43f22d9c1af09060d52119c549046611822d1c6851c6a168a2d3ce61021115fe3168fd88a4f119c813451d85820aec6ea43e997463a3a1f1c39900ad02961f780a4877b13ac713435784e209cc1148252868b00b402c432b8a9e11b41e843198a4e42d2168d0c5085d0b3e86987a8859b0e8c1bf42b180e60fc41e6427788da14a2124c5c50a6d091628184eb0ed9090e1f683928483176c233842e81933b44064423f8dde16cc879422381c610ba10fc4e70b7215ca0fbc4eb0536073a0e0c4b31e3906f62f08298831309340f140cf887e0e5a064c0c902fe033a0c1c199063d04860548eea818f087c475823f03ee07040c1882d031221dc09088670106031c47481bd11da1bec0d580a71e1a1c943938e110fb60d5435382452216075445441f7818e088c47441c1843e171447540c7830620b410f88eb04ba221c05381c1080a) (ReplayFast.packedGroup 6 0xc3a20fc5cf083d213e7a78964908300b448547f989ca3aaa3cdc2a71b2d1d6e38a8e3d1af91d0e0dc8ea48e7f1cfc4bc855f12f51cfe2b18565142d11de1e783cd0a9e11da395c6210ca9002e005884e8e4f002c79b4709801641fa36bc00b1e29141600585048b63002c2d8423f801608fa366c00b0e4d0b4600582d08d8f002c3ad46bf80163c6a0dec00b0379165e00585968d47002c861465780161fe2325c00b213d01ae005806a8bc3002c86245d9801617622e6c00b2145168600585a08b67002c86545a780162b7a2a0c00b1c85136e0058656896b002c2f044b380163d5207cc00b01f112c60058f38895f002c78b44a5801637ca22fc00b1cc910e600586a2886b002c325442b801638b2165c00b1b9907560058de68353002c6de40ad80161b5a055c00b0351019e85a86508077002c42783928017019c77980ad0156075421c84350736019c165814d0f461e7c3cd87350fca1c24215845f00163f5c01d8a5d03d62d4a005c2cb004e02b400586bf0d9a19342528baf1fda2d04073810a894b009c26f800b095e129425884b50c6641c47ca85cd0b9212cc5268a1f146a28bc2d985a68967009c00584b309623fb421880e3021a055c7e5445f95523f5c7f68abf1f2e2a4a215c2cb015a019c26d845f03d6035c739842a88bf02ac0ea84350736002c5a9845f1fae19d47ff8e9d16b9136e16580ad01560e6c03386c70d7e297411d869b08bf009c26f800b08be136c25784b1093e05242d340ab80ce150405683a509be02ac395873f1542443c165859d004e0dd43cd870903d63e545a48a5d17151cfe56180668e5715040338ac3015a02ac1d284df004a0dd40f58b490f3e1f9458e806700161afc3668a5d0c9a2e2c3198f97113e0acc5964541896a019c1d984af200907560ea84af096628a20eac4af096640d41cd80670d7e12cc36681d50caa0ecc50241d58e7e1cac00584b311be1d0c4d48305133e02bc4c6825d04b626cc2a08840815f0754057474385da1d0a46fc2ed08be12cc18386b113d51d0e22f86b08e7f12cc25a88de8e5712cc25883b911e11c2e26a84d10a651506033805308be02a474044f58c3623bc20bc329117107462ea827e834b1344298419f89ca43e2033c19f00ce1afc25784b30d9a2aea0cfc45f09b612bc25984b1206a067c3028498833f002c44b4197846a3902033c1970476019c52984b509623f2485c8a59059602b400584df074a0f645b181570b4d065e0d280670d8e1afc0cf86cd032e193416084f100760efc0e581d30022105c18f872b04c2098c0e8441789e21b1c0cf8b970a820c820cbc1a500ce1b1c0cf86cd032e0b04278803b077e0c340e581d3002228ac1754197882e065c85c84f4882f00c41df86c70d7e1a6c22f8ab509b50b4e73e82ea80cf37c403382d3058242e422f84db0d8e1afc2578197033e12c40b784170dab13ac2dd8237177615da27ac19f02de117c26d86c70d7e12bc2588416820713941cf90f880cf0b4c0cb90b9033e13ac6f7816f060e18c436382b3063e0b041768a5900ce040c5948b750ba213d2081ca590c62002c36a84c506ea1e7c3f2870b16823a64081470b898a002c42f85fa8dab2964318800b08be12bc40d8103157e055c43086b110d50b4e27590b908be136c36386bf095e065c0cf84b1023e073c006801100623f4c114816f06420b4c324841689eb002c40d8b7485a70b4c185cee504b239f2169c197033e05bc22f84db0d8e1afc25784b1082e06943668b9705d60c2c1318531053b135430840678736019a0e8c4af096a104a033c399074a02b485883a714d9002e36a800b00ce3f5c7f68b4080cf002c36a8067168213c436a829b039e00c454984b1096a0f8459f8fc907b22cca033c00b05361b1c0cf84b1096a019c19081d109d6073c007801100620a5c5cb84d7157e0f4c1ec8b9e83a31b1c0cf80670642002c16982cb00460744056829d175e2c8454080e900ca421476187ee83a3074414d8a5d1f9e0f845e342d38016074414d82d314ba204c11a8abe85a71b1c0cf80670642002c05681d1053a2afc540803105a607b4587429d853613c47864067853a002c14d84f5015a0b2c03384f10a8308a40e5406780ce0a6c55f8541137a2a022a0c157175e137c1d48e2689eb0a6c114811e853b002c0e8829b16ea177480d81d100162dd452e8afb14cd002e0e890b9096612c44728e21053a0b2c157870b153a019c0058b1480cf0a6c1178e40801712c425981d121722394710829d05960abc3858a9d16ca03a42e780ad09ba26ec2a0874309ea299c00f90850016019c7338b6289eb12c425981d121722394710829d05960abc5b285cf015a0a6c76784cd09ea3fc45af470b896212cc0e890b911ca388414e82cb055e2d9407485cf015a13744dd829b00462a1458a80650a821cfc385908514ce3f3c1f08b708a8312c425a853f0a822dc47e48b62950b12c425981d121722394710829d05960abc5e083d916c526f6114881291cb1b5459482af15910a7614d84eb03a2073c00690f30062047c75f90b914b20a741578b6514ce2a745af90af01d2139401c83750f3244441148b14853b0a6c27581d1039e00c485c8a8507c23f4c57441d1853a0a6c0e88b5d168a0abc5658e230595074614e86d51646177414d86cd034a239401d81d305d2))) (q (q (ReplayFast.packedGroup 6 0x1d6e013875a890b121478e4ab78dd63af2306c66b156d01861178060856f08bc5b240cf856e1832026c04d019d117e0e9845e9ea3142c056410f867e043a775c5811dd516863168f508a87150c2d04f8b861e20740168e73132e272a78dcf571f16252a147c13f051d366e6cd82e696230d4c5884d51a08a24e2471c4d30026078a463c2ff11191fd617f88e2868f27cc1a389328f3b231c45a88c9110a1fd446145678f3a159a689c3d71aa10a3e1478320976b03ec055485f90be3c6a55bc28906390c6629086f70632344a555caab07ba0f7c55b4aab976a0f845554f9785e622a2529ca53039d3e561f08c1a9e373c6c45f4f8b891e28da143c28706350a36146831c9f0b0cec19c89529eab1a84792849a851f0814147831e9e8f36742224f3b8b161792774cee9178d2f5e79c8bd707ae2f7279cc3e107b230ca79bc0f905a13c6e19389d092771224245893a9e2f424c73f4f1589122882786c6210d4d3c160468d92838307040564ec38de21a7a4c3c98712d9132e0f084cb03bd30b685a8c2d0d1602b2486c0770799024e47281e2811b0234049801890eb243443a4e938966084271ec5d91e59379e33280ac9ac3358442449879fde261a4bdc11102260062486c88106822162132c97b068224320a2c265028a21da6b0ce930c3e35826e6c1d303c2117e0f3845e99f741b42bf48c191820bfc46c428d85120a341844c8d833201ec6cd4bc3864204fc23a831c8c1713b43054b6b885e080a373c6e716d5182e2ec860a94633794250457b89ae15ea0a2c5c102891a8e35190c909b1283e50782f905fa2332507c89f05fe2252303c4f10c0e072a4e6c6bb13970ba417582b30621265e6cd830e925b31a410c8c7c923f133426a860a8667272c496891f066624ea405c039006e33ea205cb91206910263de903484cf2f0c46441458b8a379c0a286230dee085413381cb09e21932133c623060619520a2c0dd042a05140e584f10b8a379c32982670611100e721825f87c232320a2c80b05820acc10a8da91bce0c1c1768a310b8a037c37b840b0812100c32686c30c3e097c0708ab503c2051418e89bf1182390c83483650f1a1df46e6847d02ee27344cb8a0f1e0a24f26e6c6b10aca28520a2c2151b862424752831f028a1d32405ca310b8a379c205840904ce08543298e310c0a424c453880b14b23802518c5c501be08546f386f70812100c7618e3d1c9e373431084f114621952761c25f01be08546f3840b0812100c6e18f2f1d860b048238dcd15be08744b04ec38ca60b14302909301f9373637b864d0d9e1bdc32690e11b99399e316812f1ccd3a667098df89ccf0ba4159857e98d7399c6b64c59994e2f740f68c64979b087410c8c6b179a07b462c4e6799b2067c6934e65984e0ea46b44c6b843a08646354e4f871e0e44265c4cd0995390e67f8c2703da35a2686ce43043a085c6864e439a96086c6844e3d92c22b3c10d8ade9c5b126c79284a29c43072c0e484cf001e0f3a483c3cb120e0f32700cd4b07c231f26f9c96115be08745494de78816102447a4dcd8d8617326dec57f009e1ef2496c325067e24b24e8c85f10e1272e19e83490662272a4dfc9d113c60ccc4df4bc78de21a6a4e8c33f064a27422b6c5690ada38245e34d978c560baa57bc43d015917962aa84d880eb01d4108442795ee109c2f24d6f8cde19ac7ee4d5b89ce15da6a4c5a71c0133762758dec993f1b2c35e865081ff03fc6ea4b718a0243220eac35b015a07545b84c518d9e068c2234bff8d862ffa616d0b50c993096366857497ff15543154bfd8bc210b25f5c00b07292f5647281de88ef11dc07e4bc78c5602b24b0cbd5075225825e0c6ef0b652ebe22f81e4973f0b6c0564b8b85b202aa5bac1791e8d2dc633584d88383070431484d896cb00c4727457b89a215ea5b1c3fb1d1d2d7e67683a917e52d763198c8496a70f646724b4998aa0f5c6284b45946a2d0651d848d129d0e4e2828392967f2cfc5f8839f19b92cfe1d4839d17d518ae315862709b12cce2a780ac965b133c2304b298c82191c0564b238a921362542ca8519212c861a488ce963b382455a4b158fa24072587c3a718252bee49b8331138d2b26564863b0c6e35aa576c3ed1c252ba67f3810c95bf35bc1d4839d18592b3e5678c9f17f92b3e1ce839f17fd2b2e37b8607216a193a549cc2515252b266a686331a912b0e36686c70af5212655a86c31ac1148e37885230d351e0628587808db71b6c4244abf950215d2035c62d025e01ac7144abb9a860f546a34ab58c0a2aa6377869a95431b0c35c864e94b32a8452c892e95430cfc19e8940953b05ac0b280aa8db70cfc36d484990720d244244a939ab60ea460e4a8587522f4a147c28f09b12a0685a842a94db1a442ec4a678bb2136252cc34913c5294e0088474949b01ac04f4a2f80de027a06ccfbb0ca613b485a40d181b2034405541018336068408049eb972e0a4c09389ea945701dc0554a1f80f6006250bc2050aa927ae64b82e909fe14ba4dec29b052926ee6ce84429367435422944b58f96114a23ac4b505290f4e23a83d2935316d481143d38a9e0f4a0a3c665028d267e09f8018931b3f0481345bf850216fa32dc5b909ce196a235c43d08d211ac056800b151525e605d825291e30fb474748e58096011c05548df84c2) (ReplayFast.packedGroup 6 0xa2410847778aa603f22a7c9970df6089c701877704d913d62fa8da7001a0bc46a689ff0a063b9412784f50c0e0b2c2a7866d093203f227ac5f513063a2431182f11a9a23a441e865110861bec139909302ee13d430d86839eae3bf22facef505e2043c4ff8c250af2327c41e8bc11fdd15f60108056821f17d4087822189e237b2087c2210bea043c2be82f113ce23442fd890b0036279c14d8cf1076917ee26f84e31aad088611d810f0442279c46842218bea0bc408788e909da0ed42fd9035166a0e241c28601044213622fac10f0ca623d42be82f10536043c4f388e90bea2f9c32983b5206a0e143414be78ca636045f38cf1076a236460a8fc497cf00840138be699e324b41ba87a30e6a43bc6868d1d043a256a3c7c1ed19ed17d632988f5047613bc32983b50af215dc81a83850443151c2099083118a1ac423e8baa821f23a417885f509d208846d38cdd0576003c496810f17760694298821109fe140487b9058821f18142f588ef11d6043c30d42218bea13a44ff82f1184a2eec846878f04413096274863f0c8a181461245f59b4e003c66e8cf1125a14444748d0b177608442fa86a10d0a36fe23e8d598d62231268eccd11a96055c0844d0b99e214441788d4d0bea23a2678c2f109d633c429b8ff712ce3f7a678cef509d627fc41e8c9f0a4a2afc2a48cf11a161bec1138e0304da064c2c94d0b84d237141394cf19d122f042bc4c1591ae146446c4bf98a9a154416545f591de186c60a88ea8afb27fc178829b13063d047f082b90066279c0e68db9099e3e2c64485f500da118474b8d590222059c259857d206917d6178829b13063f8415c89e7006636e42fa8dbf17f117d668e82190be92fe66858bf903da33c26dfc2f113060ae47a08898991332146448bd118de18cc6df4f8b9a3a08742fa4d0d990a2f440f68c5c925b34344968c869e83260c7f086529ab340446d680f101de03447a04d4d90621bbc3028806932f09cc4cb82689a3b35346098ac91b7e346a2facf5b183617d46ac499781a6094a458cdd52069226647a9035076a375438944b58f3e18cc25a48918ac616923c7c68b0d22070481a45fb8c0a15e22fad0810ba2347217ec5fb098a17d2178cf8b0f1e265c50782f104ba0bf44488b9111310bc63c78997113e0bc44588f8b141e097420549979f16265c1fd902296bb2d746445023839239040e5800f099e13bc8584f8b90ee225c7c588eaa043096c1fe8b91072d3e2e67a8e411e62072c08f8f8b09de14647e2cf5b190a08745644f8b8f1e23b277acbbb1ab53a2e10482689ccf092c8174e3587fa09ca396d09f0e59371605a859291cb23947724d779dca005482a4c159bd627e63c887e913f1290e322863f14851e3e798811f0ca5142e6e787130882110c2858dc4821f37ac3c7810e96270e9c1cd8c14948710ac2ec8ff893ff0d641af8268932f3cc44cb49f98ac216924fbcb9103be375c0f0812d2191279e1d383a5183103ee07d832093c303dc14b49c98b8a09ca4cbc11f0e9b194c47a431f8b8a194a02cceb701be0c7c187805904d2204c1598efb099e00b47e6881d1cd609cc7398f8b132e02ec1fd84051c3e3c2c6e187ed042243dc77a874c863f016440982b314ba0c0c4d8831f1d6e26d6203840504e526c606a8bb4863f3f34409802d1b4e3fc455a8e8b1df6133c75b80df1fe23f14134881d1cd609cc05d83fb04a60f3c108831f1efa03f202cc0df00b1268e833836d13f2290a4cfc9a3065226d249cc93913920cd44ff456fa09a267c18d434793620d1c4d34059845200b47398059008200fc2b7830f0622399c1598f0b04e2278402f456f805a016401f80451ce6017c1148a5d1f9a0bb47798fc51fe2094c71a82710b8e15bc6bb8e6107f610142d9861d038e3cec1db826b815e186c7df88ee84d309a40a2826a93c3101481a440988120c3a4e8c85f13a22c4c4f949c594121ac44f0432f938a0cbc4fd49b98176164a4ccc02b02d2058c39340af937226640578a1c826b279c4c989f7026a27224bfc96b0d6225fa75ec56b204524e64958938844b02241124ea783323af25ffc54708c52ed6014881d013d2bee3658bfe8caf0a5c810865692df009c75340f781ee2ed2489c91315f625ba2c6c145200a15e2287c58d0a1d430e0d4811aa1731be4379860ea1671be48594d9186220c2437c8c7f8c4619325d5cd9117560f5463f50b1879e1d1a5a4cb4916a70f845a950af96660f2a851cb3307a1427e17c82f11149152e2a5854f086a2eea327c6ef0c9d3f9e76784f10ca5379e37a8de69667152c5994fb38d1a3fc26a7c5b3175d33d617c861a91230bdc4484b59899a3eca351c5790dde3f9c32645ab8b561a8a54aca9507c22d6262dc3a50736353a4a0cc5b07c233d2245c48b128142167fb8d82a0ff1ab477f4967a16a20c2132c26512cd3e761f68f9d1b7541b637c864ca0d30bcc45950598f7240d2822d0f71f1d408e2b88c2ca03b40c41e783cd0cda2ca280dc7d120ad40163e886c69fff12540bb4ef99df224027fbc4d3099e14ca7f8c6c30d721932094c447088204a412041a589aa06927f7cf970c3530b63778c2c9fdb06540b74fe789da1a4436685769faf12344814fcf899a43927e5c62b1ded39ae0088e6a9e3b137c7fb83749d7b06440b74b65854a416258ac1451629)) (q (ReplayFast.packedGroup 6 0x12bc21c806a89370f0c24d49839c121a6a0a0c1410636066c795406b895e01aa04dc011013521c64c1887110c1260e19e8b2085f723b430d82fb112d256e2ee898a92730e9c1d28bda84cb296413241838c3e060a495cdf70fe9245e1f880aa8d0f1b843434871867e21c241fd0f7093120e641b883f1071242e7ca8bd0920f087447bc157122d238e0d08c8c9187230c1ef83e11aa9230e64383dd190514a67a98fc10a5122fe01990e68fef0a941578cbe8feb1fd41ee8d128feb35541ea8d528817170420546fd91ee23fc226890488171714205806904b21fd44fb86fd13bd1fd637b86a51c8e16cc6e646fd8816171403483b5089f09646eb440b8fea102c37b85c50d4a391c2d98fee8817171420586fd080a01a413182590fa623045c8844e8dfb1bf4034440b8fea01a4131825908161f4a3fac0690b8a1bf611a85be8dcf262c39646db810a1b9a303d05d0c35159e41482ff1069153e3fa88c28873081426c4395822210e218fc06f040e155214cc0311bfd0886271856706e90456495893881ff00cc6dc406990ee045403480ff0df208843298e390b8209cc81f86970af10886034811509ce16ec71c8273080e3fdc2bb411581fe01a437c82990caa188430f86a50ca63eac85981150442242c79884f121d6181c15d8e39001a004414d8d4d04d20e545fe87f71be626fc453831e8a3b41a446742998532045403480ff0df2047c66e8da7130613ac6a6800f135217141398ff70a6606fc81f90b50a06153c1088ea514610a6671c8068822b01a471c89b481ff03fc0348e39080e100408a87d31182083c3de844e841f013c14c411581fe01a471c8269016a06fc08a8401028a27fc28e8579154a1bcc25f868f1f5a36e4277800d0066072c728820f15860b1c16f8bae8a3b24b40eacdc30e8d045606e80ff80d2045471c89ff04e609a437e84050b1e3d7c2e0849303aa14743e989df1b9e03fc168451d925a3e3c3a341d5822a01a471c82730dfa27fc134858f1ebe124c5b982d1080a00c415b80bb13be142c1294115917e01a40ea8e390db6147405088e3141e1f4c8758033022a387c6d68d9a91c73f84856811513ce0a6c7c58c888a3b01a471c827303aa1bcc77783ff080a028428e869b0a521d1c50787d311820b1c87f844e8a3b01a47778e391e62241c3a387d31182147422741d583aa1b6e0348e39148907560348e3904e622fc05083ff080a238c0ea87d31182045436d48e3917e01a471c8273080a028447181d5141e1f4c46082c705020ccc82341d580d238e40ea48e380d238e413988bf01420ffc2028f31057607543e988c10db737548238e4f0db6021c4b041d584d224b44f3824703a922fe0348e3913910c7e587831e913332d4627821b19b1210e2c087628eff07641344777871601422cdc0ad0b4e166a3a1c5990eea02fc84e45bfa09608347ca83e103da33e2034c06910ed0c662d384d885e318ac17442999e9e0e3c54c850905d1083e7d4859504a5075e172804d05c5043e2cc810e830718841ca410f817e094a035cf1109b101a60eb88f505e201a40bd89ff0306075c0878145076a1dfc74885c107f61c4c6eb825d05323fac28e892d1bda00c405084cf00d6381c0b586a1118a1d0c55d406983ae01a447a41d594b2256a034c0690306075c087814503aa20bc043820d9a1a2f2c0f781e918c5075608785c100d2075c7a781d5041e24b20eac10f03060ed457c83891e9e171c2e0806903ae0bc40ea8381041507562e081d504171f4c3a341d58b82097448481d50d0a205a0eac9090b8e16dc27882bb06320752034c10f006205142db85c7056e028404f838100d21dda0bdc24702f609a42df820d11c6082a3bfcb6307691dde1298268863f352c6a28ccb09c6290218cc9090efe09a20ebc10f03ae060c7dd82898c463fba0ebc10f05e227fc18f890b044200340eb8fbb13ce187c31088d1076a0fec1cb41d78dee18fc18c86cd17f224b20c1c5c5021f0bc408781d7030640d428e820e83070a240eb818311d20bc4723860504420aec3bb862316fe210c30d819903221d0c0b786828eef3fbc0874743867e0c9445f45f597ba07bc65342899fc2075e0c18653051213d414482f103ae0b1c0c18653021e0b7447a9035201e39d41da8e91053240842094299a0ba23120ebc2890306194c17881d71e9e0ae446982e505c60ed435d8191009a380c71a42898306194c087820f818e1f4a104c4452069075e0c1865305e20ae444c417b848e05ea0c1c10f05e208240d2818309d239f429884ff05760b943e9903521ea2dc40c88372830733741448209034a043c17887771b4e13ac4c180110a620b1c27f81830e8606e40b7829903320ba20c1c10f0bea0a2410482f11b4e003c3bb8bbb0a2223a459a8211041e060c342825b17ce3d5c2b181d697cf240417b88ae83af075c41a82f7104d2cd6104828909d614c428084ff05e2260c1638da70022069481a90591e9e3d2a3bbc4f50fa51bee31582e489eb3d3c81a42898412089e2758e7c8413337408782f109ea082415d898b1fdd082627a8da70022260c27589ff05e220f464f82c70a9e0a2437d82270ca216cc13690b5041206f2144c4f5193e153c139810f13060bc41638da7001e0a247fb821105023fba144c5f513060bc41638da7001e353484987771fba) (ReplayFast.packedGroup 6 0x101c590404f91be01e418082690566100c46f80770fa201e406e80b5009e0c0449486a108fa0514070843708a20ff424f825f12220c943da8912893f370c6b28b8b132d11460a2840d093e114412f449f87da410a21bce5b1d0e199c0cc817b139a1a6a201c8df10ed01e603b86a1009e0c3c37a8e2c80ef013c46f82b300ee0c0412d84cb01ba21dc1988e43179a01e448486bf01f90b664df8bcd0e7e390a03bc8df0566013c0a2830f0e0609a406e80d301c223d41fe80770afe21e416c8dc3179a0cce72183e118bd0b6662c840301fa092c1998de5093d01de13481450e060c3c16c8b9f015601dc40b404f818e101c0df830f01a6013c3e886f313e23cdc5b1404f91be037418782c9080e10040a282b3086e013c2bf8e4f12c22cfc56f89c9120e2a4a027ce59009e2a144b08b3f15be272447b8a92886f340439f8cd91ad235b421b8d2691bf0acc12b89fd080e237c51cccfb206927f6130825705662aec18749c198520ea46b546d98d761b6228bc913122a145c543492395f60baa487c3a7184d1afe87b849e8967158c4fe433d9d4e1afc75384b28663051451c4325921e0cc4491832512610cc6198833d138118be1f08c268bbf2f3c1f08c0e887b10f428485df0c5d1b1e29b8ff709ce41cc84290b50d8d2dae0d28f2c907f3c2441f4aed827a04dc6c78aed09ae2daa750cb8704be0abc5a44e9780ea094a732c6bb1305340649082651877199c379869a982b3fe434682ca959f00dc1094a87a09e2a1a4aed0891829256619c895891ef19fc47b446589de1192487c969121e0c9c4ae49bf979a26fa4b9c9730ac6282a4c3c987187607a4680429d899a0a72542cacf152526fe7328a85043626fa567cacf042e25825cfc24f173d1c8e39181069d1b0a9c6b54d7f988a0abc5f9460d9b8218322bec6c11e7d084e2be80210425241e33f89069acb11bc4864cfd9aca308c0f68cfc936b3e840ef89b49abf3b74129810f2081097e12f8d5e8e1b13943864ca38c7a329c1ee8ca28c7b0f841ef8d7e8be713742f9460d8c1a1362112c565044917ce31985f289f7167c27d411d8c7a04740b1800a9bcb379416b90f69ceb170c59941b3955e06cc4644e6f89a6076c7b082111da1319e6338217043a1d6c6824c678eb6319c10c8c7898b3100c5e6cbcd1cde085c62c4e6f9a2e33cc0f68c0098bf317c6484c0b981e0f746054ce187ba0f5c6704b758f7a2dd2526c0a102d6293272fc1b1105906ce0d9882888eb0cfc77f4291852211d271ac4050af1381e7e781e49be717046f3c2370af1317e5e981ed18bd026e04d90108f9f1f3c43045978d1242d42cb45ff8bfe3f726f1cdcf2005373648f8ac108f5141e0f085070ce63d426e2c32911752a062b58a809b4f41e44644d9d8b823542080c253020225e206cc5bb01b115b61ae856c90332c2440c45299b8614a26bcc145203535c61d78f9c96cb08645b24d0d8dd23ad2314c6291a191cae37c872a9aaf0d646f346e18dc242f21e9c23916b501de03b83d293d717744f54a53812e3c5a213c4d1084d1ce60d587388cd73ddc529428d8cd60a322b6c6f10ad935560378fd88c570a1431582e91ca23b42149cccb02ba056c62641759e0605d207dc29501f60a4a665cccb1a8e056463e4d5391c60b9a6a8c0c71aa110fe21f80aa9aa308dc13949f18de61244757462789aa189c80f49e78d76279a4c9ce5f129e27c47468a34918f231c4c942a1854240ea68ec295051e0a4a689c3b507f20e5a687c0bb04e134361c4844090d321a444f4d0b920621b41a088ca99ef003c1e8444b8896218a678c01119b73a8426a8f5c997f265478c89e885230d6c148488b808a0ebc545481994aa2062226c88b089a2232325c68b0d22192a65ac00d1bfd2ebe0898d9d175d32a685d8c62956306e459c4889801e073a226c44d11111d7655886330eba32424eec5e113b9323625d86cd0ae507e618a81f8872b074c0f383949913269c4e1832d1265318e0cd819302dd30be1fa83b490d340cc6a8444b90d6112c4344141863606640a0479d8d621e72612c0b91ee92ff6130831097471aec5d14bf99ec20c3a0a1c1431f912fd634b8fb0922f118c48b4be793ce11125edcd3307b231ea558cab119292f2e1ae824d05b22ebe0b4816301552bde27f86c693bb39bc2348af713b929a61d3839b14d12d8e6e789de966b2334482834110dd2c866de89de943f0e1c1fa83ed143d29165228270929b169c6f1483b929a24cc41d8ecb1285121e48c848713592c3e18e831b0d72063c25f4abb99f6277a518c10f04e127de4bc827093bb178472e42d38c560b4a4ebd09b13e60c8c4eb499f84a609c2197c99f065e0cec19189dc935727dc83348a18d7628c244acdcf2069224e44988a1065222524cfc99f1355178e7e09027063a0c6c2f18fb4953314642d24a8799460f646ba4a598a3237ea522c10f082528c636186cb038127de76285a493cf1b0c36586cf038126364c68a8683bf0f641f08d78828f0bfc437401583c2117c33381d303ce07840ef8bd508be004c00a8146939335c461749bf9f72343a4c3c1eb03de2fd223dc66908f512be2578986936b0f5c64d49538c6e18ec65444af895e27ec1a48934895f0cfc19e8952810706cc041443984d216dc12942a188720ab41508cc08873336c14f8d2880d7))))) (q (q (q (ReplayFast.packedGroup 6 0x3ccc495438b803201141c5840b082903261ca8fc3046e3c8c3678387012e03244e6841281930e5436583851f8608dc81a8603070e1b0c85a8111012e01f402880c904561552064c61b07da316c46883fb026e23ac02980c910590e560288fc30d4e40d2064c0c91db50e1e088823711860e140888073046e01447e1847d0d1a0e1c35386030bfa1a945e0861f1a3a186c7848e010d62226c30d832311750e1e1c28693092a044403982371f8640d43a38c990bae3c9a1c2c11100e61dec11b80511f861a846fa819508fa193c81a8897118a058c1c287471c021c3c191865f0d6222ea1c2c099012205b47a3817904630a840b9c7f7207a334a0b1d1012069044608880730ef61cb209bc3ed0769044602886ab00e602be3bd8a0e80e71dec11b80511f8621240b9807311621f4a039c17300a208dc4248fc31162014411b88491f8601cc1cc88f480e708c40b1811102e60b1c349849500a208dc4248fc3015e01cc00b8137046a1d1c6fc88f5214639ac21e83b4815f058c23e877b1f86271411a8163022205cc0e2849508fa014411b88490ef63f0c7538747206a23141db870f1932142c22186b102020e140574231822208d40ce417382c6125481382bb046e0654088805110923f0c81a84451e9a3a9a0b1c111046a05da088c2370ef63f0c089811102c641bc2be8173012e02441ca816702c212c4205844882e708dc0b186a1057a3c8c6c982e700a221243bd87d3046e230a0b1c051046e21247e1849502e6135c0b181450461058e0898111070e00647e18051046e1dec424816911ea05cc0b184950cc6133c26982c50452405c4c185551b0e0f341fe8a44870f3f0c02882370ef621240b981631e7a198c269849508fa081c16282b9202e06542aa83b7078e104c12b901f0fa61e740574173892a014411b88491f8605cc0a28faf0463102c02f8999075e1b3c82c417380a208dc4248fc311ea05cc06f83af046231444cc423180a208dc424820b9f8640d20b9cfc300a208dc3bd884902da23d40b181110226082c20983b5143e0fb41c38019040205ca105c16d092a014411b88490ef63f0c1fe8257079605ce1da8dd7206a3d3c10540fb955e0db2028c051047201440b985c5012e026407d82311f8605b483784510d3613a473e8b6b05861dec224c413184a112234dc11116d505ce2e28051012e03ec1188fc302e6114631f86ef082a104c85590cf015905ce2e28051012e026407d823109d202445dd8537202a14c473e83190ef20ecc4f88173032606e4224c22b133d065635d880681f737d402885c501f6141c5dd8df70b8a03ec28381a500a2025c6fa8fc308260eb43ba82710dea1a6c361905881f701442e28fc308a1014627585c500a2037c75f82371eb2292c02f40518b8a03ec224805081f727f42e28dff001a003c00880fb032a11262808da481f703ec0cec19d1fd903ee2e28b6b0c921dec2fe863f02ee1a3434986971d4e3ffc05690a30b4e39443448ee50a9a325c07d89ca832b065437784490d861b2c367861f15021a6a224cc631ffe3f0c3778651046e3e0c80b8aa9214642ac1fb840c832b3a9c7ff85c51f8614c40d284ff085e1122028c9fd1d4e3ffc2e28fc3038a014481382b3032a14c427f8449889240d20cac2371a9901462e280511cfa140c11b8b1c80a305dc7538c630b8a3f0c0288ab11e062ce46fc819514ce0b1c11b8a6d17f214c2536ca4b0829299e349868d0c0a169c29849fd8b8a388c1de823713fa353429b49f7845227da525d0ab156927f62e28e311c460ef44fe8237092a3f0c1d68d4d0a62069427f905893fb08dc35043198d261a342ec831893e3066c09b8f2a939b05140b581650e12102a4e5c4cb0e8d272614e84f114cd26fe6af8774931b1a8434f829d09e238224b6cce1218d25861eb8cc2926b25e4136492381ba05da137ce5104dd034607780d08d3b125433286f50d3924466078c050cfe3042484d0cd1fe1241e4b68089126923de06f806891bf066c09d8e9691a713442668a4a8c171a5c30545ad8de213a434585690b5a29b418c487981be00b420c484f9a8635147f28d468f6b2104034475f8b72356a39fc3a717ad103e0a2805e881b103c20643b987721c943db8ecc8e5317440738ae88dcf3ae43c987290f763cd406546bf8a8e1d7a2cdc3a717b9150e2a18abe8aff0b942ee84d88a2f2ccc2cd4507a1562aa2265c6e7141d12ce64f9014893f14041d68242848303e4120449789263d7a207c145081d114606e8414886f213c4c64403854e367a123c24702f63cba1b8c465067b05146ce40c1807e030216cc3a705b10c967e1841485b30e6c61540b585b6078203cc517208d01d62b284b2809f013c0db807701ba37e47528ea7027202d4180826904120b643e882b31cde21dc03c817b00ea272c2678e6480f337e40a4807911ea0e6419242d9809e037405a82d90413100420382b3164102d602780dd1bf204f47538c63036e0c3c1b880b505b21f4434d8f370d860822192c25f170e319c5a442d99bf23df40bb40b5809e03746318077036e0c3c12d833d06e237e409e8ea502ee051420384970a0e0b6443b40778566013c04b8261061e37e47538c6302ee095c0a281c7045201dc3e8849700f2248c6eb83f7076a103203ccaed1c260ff44694077809e09841878a530802) (q (ReplayFast.packedGroup 6 0x1dac13f8c551b560c4c65e80619c2e08bc596403d807a1b5401e85bb09d60c1c181823706e23a246ce8b15132d00f602382c1057e122c159829b198e174401e834f0c62018475b8bf2869f00f41244061874e420201ec5c507320b0415f848b008e0acc66385d1053600f4318830700b242045f9403d857e011c01e8ef317e500f602382bf09d639f465985310a0213cc5dd82c10566331c14d8cdf0732336401e848b0ba2139458088330f321e7c67487070e8a1f941bf83bb0bf20f9467286810796119c675404787c2011a02ec0df00ba35c2023c2bf0566011c62582c1091601841a78b6518910d3e159834f1f1e43dc1148e52869f011c15f85571691011e6f888a100620b0415f848b00c219fc02384e105660a6c07889610ba21454117806d056e385c0518145099e052423083131e120d3c4c487870ab2144a28ac3d716ca32da030c2bf00c20f5c168c8a119a908461178553208a1182030c2bf0a29011e16082bf09161384159829b042a084466085d1008e335c58584eb17d2171458083a721021e643cf86310fca14c42fc84f30ab61d12023c2bf04222b34023821505a22fa477d84cf0a7a0184230453d857e084428ac3e1189d13de063805885a3091c0f68cb08423011c123821513fe087416082bf09160acc10885d105a108460238247042a27fc15f821d05660844168cc4b195e33746f68cc5099e118403081ed17c908662fc8e9b0fdd084615f82110582122c33f84e1053617e440187a11601084610e8047042a0afc1088219161633745e4421993fe0afc5f88c5301aa20746f780611fe50846023824705820afc245867f043a0a6c1088c4709ee0862111c0df1039086627085f90ffe15743a24211808e091c10a89ff05820afc245867f09c20acc14d8ded00da133c2688211062643dc0308be109ee0864111853d11422fb2111c2230ee508662458bef0bf203ac54787fe80c30afc06a806102760b440b58708808f0afc44c82150582122c27082b3053633744b28047043214fc66085d113622fa43f787990f3e1d143f284e10a2a3e32023c215057e226402389b117c5011e15f8215113237b42668cdd12ca0f7465c80dd158a07b46568dc7008e2a7405048998aae226410c821d1891259666b8219197524fe5f98c0f0eb6311249ac13d02dd226e0fa8fc090f30bb403447df81be098403447b5853604623a8c4d91c121b3434f42cd80720b3231cc06d0456028a068c0d1202116a607385d11fd103c61eb80f08b0b0abc07385d10ea1153631c8dcf052903c62ab80f103be326a26bc39b0b0903c606e80f1046a0282078c0dd07ba35d40788ce309c62e4c0a4816502d635744ce8d7b055e0e2c3848c30822f0e9c71340f1972600bc0b6811701a303c40688a54884f135c213424b8a9a092a05fc0bf137d08961a4822485231b2c14843c5875e226a0c4ca490f69011e023818882230bb4088428781720f1209fc13f050d0ec61d8887888ff051423243e787ce1f5c708847f0fb61fa437485830b521f7c05381ed1d0124ae6f589a2916b13a452148b19aee36ca43ac4e913d50d6e1ad8bc290bf0d8442f45ab98a216aa438c87110e915d60a284651b823a1c2ba421389c641f41094847846e38d2403c1ab035a20a2149c2931996320c0ab8cce885f391c352855481f32bc423384d7056210bc56380f88917122c403884719dd228601880dd046a28ba123c229048d226e1f68dba900f201c277823711360f642bb854719cd226e2e08cef07c2122c62b48939cea152a424c4ef0aed211e1f08c56900f08ec62b448b806208d406e8a2f19ce08ec1eb8cee87ef3ff47b983f70d8643c2244c48b091e122449f448b89162852297c4e71ce214bc57b8b5880b7275c449403f80b6298401f80411539012676e810f0092357a1afce390829059e18a8c0282c33a3c172409b846a026c0cb82bf046a0d7c0b081670e1201a2171c12b05c51fde73e8bbb0df50d7e1af8359136d10e621c83810dfe1af449a4439887209ca3cec229046a31a2325c4ed0b5a192a3bccb7512c91db674a8f8c8e1f214477e88468497092c809443f887e02b237ac781132d096e27285f8816b0b6c05a825b061d068e5f381a303811aae3528c2c81ef03dc16e8a2b00311a6e45e82ff1169189e142862685af13ac86941fb800a00d40fd823d03c502d636186bb08be02d2148c6bb05ae0a4230cc3510ae215ac4b343518c0a141c42442f58dd60d4417a86191ede3b6a2ebc6051dd115f63778f548a87391c3528d4e8883228422044b1857e0462228c25700d111260ab8858888b08dc034441981be0ec420c40438086374a21ec5bb09ce150c85b43878c46193a064c43d01920e1c08f8d3e870f0e1c68f80c9087a204c0f78c10884b32d477243858a021db2064c4251a82032406e8385084b08dc1c380ff81fe0b1a1c3c4251a520afc6648387047631ec0ab843d06e2341c10b885902ee36746fc8bff17b510f611b8386884b3f4c1c3c387019235021cac4671f1d0e2e1d390a8870f03741c2cd41046a00c404f806f07ae34ca168d10900b103261f08c7a8133197419a86de8123428c00b82d080e70e140888073046e01447e18387012e026404880c91e1a0e2c3498f3311ea0e5436586cf13910e560288f0d1e66109c793438b9e463b247a3838b084a) (ReplayFast.packedGroup 6 0x309c15f829b062a0c1c2018bdd0ee21dac01887330ffe1c5412d8f8d02920d243188585186601bc763809d028a14dc03b40e3800213dc0ce803d05820e640ad8c45184e084c60083150806038c3b84213833a13dc0ad8c27073200f415982c1057e24fc0b3c14902ae131c5ee415b858213dc0ad8c2900020e640cf803c82b70e64000803d0536056c2e8822080f3009c03c415b82ce00f400084f70582084c01884590292056c61f83d7186a01bc23383cd07fa0272263c0310c711166271839901ce0a6c4b7421387c22f7a0b3c39902ce084a20fc02302ae1ca2109c2c109ee0acc6c4803d0002039c0ce829b1b02084c013837512de1e6419a8db484270b0427b82b31b1200f400080e70536084c61c802706ea1e643b587bf04fe2d5c18a845d18060f5c7c78c3484270b0427b82b31b1200f414d821282cf0b0427b82b31b120e6401e829b02ce088633f822082cf00f400080e709ee0b0414d802709c60dd44b7879902ae1dac5ef827f1c32059a110c4e1042717e440180e38f421fe2000c4f7033a00f415982c10536000427d80e31222084c1cc80c9004e177c74e807919ba18c42648d89042a08841eb8c0b0b3a1574603421389ee0acc0718a5f0582067460284fb000200f414d85df19ba302c1eb855b180e051404786b70a6e0cac21a40e3874e00f400f82b30582032427d84e1000213ac0ce829b06ea1e7c3e580e3083e084c280838b08b211540a48631096e14c429a85231e36128c6914213964a2c9c00f84e106ea1e7c3e587990e0e348401c837d1ef6161c26384f907ba01e433c86770fc60e2c22a87dd042606ac1aa441f807a0acc16080c9003e13ec27083750f321efc071841f0e0e000414d867f1d3a01e431884c9098e14f47bd8d2d07c231cc66e821504420f5c1ee859d1a5634bc2aecbbb15e114f614d803d05660b0406484fb0cfe3a743188001085b13ac28083ad0a69038e15982c1019200f400f84fb09c20dd43d1873500020a6c1c588011482038c216853d1be231c229ec3e109f510b621982b30582032401e84fb053619fc0ab80790b9214f42168c748a7b37c40004515880a069227dc2b305820324272803d09ee06741598c0f00020a6c1c58df10775000615982c1019213dc0ce803d053613ec28a8d3d181e137400f83a90fde1e643d1879f0e9e1cd438e87e50f9618cc1c588010bee3a74000805708b60eec04c83490012132406182b703fa341228ac2b30582032427d867f0a2a13dc0ce803d057e0a6c29e8c0d1676007c2ae8631009e15d41f08c768aeb2cec064867f09c200c4078806f013a052407c8dd11a6915761d38e9c8a7b0acc16084fb0a2a13dc0ce803d053614f42ef80dd0ab700c40138a5f019219fc27083d7180e01bc04e814901f237446044559846a2d6a29ec03d05660b0406484fb0cfe14f227dc2b30582032427b819d007a0a6c6938b271a4a301459285590752007c27083750f3e1f2c3f286790c660e2c2fb845b098e172c7a48f1d09f61f5a2acc03d09ee0acc60282c10192349429ec29b0a791456159819d0a2a349c1ee8d228a2b0acc16080c9033a1454340867f1a75145614d82b3007a067427b82c101921454605853d875218cc74e45159a7234f460684e102b60e2a289c0e7100111863b58402887b10f40ad8157194910f664981591acd08be117831308c2133c70b43bb9a4e055c63c437f8a0213ac6d24371888e40d20b7c1b902dd0d3e11482728697444401a8dda860f055c01180e70ba20c54717810c8607139407385d11701011601680451bb10b6e614875b180908661ef8c22833b08dc6ce823b09de2c5423f814504320afc0bb819d1b721634063800d0de908666ce823b06e2051411b857909de031c6dc800d0aee151c7e782b30a2635e416089ff087a265c3c0858d0d9a10ac10c8913122a14645434219828a15e4379875d1325050609f814080f31c346be403d80f200f41b884ef1cf608dc006830704d20c0c6ce85c101a62c54703825282f713bc11b80478a8e3e9201ec2c1057e122c02382b3198e174403c830700b22fcc01e863105362d7c840409188ce326404840b589ba086203cc0b5046a02d401881cd099a01e415f804705822b9401e834f009e28bc6768bf302f6371c16d417b949a25b205ac04700f20afc62a803d19da0d3c5f980b5045205ec16dc1ed196502d615f8079069e00f40238b5f17e60074160848b19da0acc6638cd905360b6c16480b50f3235f216dc48b003a35f41878cd9198e32f418a848b0f321dac8068ce9042e1d3c7228ce50f461e241b0834b069a05240ae86750ed233aa05ac76b03da09ec6598247197901e627782371cf601e46ce8b15056615d40a289ff06e2003c11d834f007a0b0415f848b05360ff406385791f46265c187867505b616340bb837f122a18cc5434079846e27fc1b8823b09de0afc03c8177016a367203cc2bf056600f41a784ef047608dc73d800d001e0dc403c82c10775144e74390950c1902d60a28b150b1a02d4063899684331a0410c43bb89160a6c6ce85c1018e15d42bc89210cea0dfe6608be919ae174426f821880f327fc1cc8b3f1b3a17040638a8b0eae15d4187899705b616340bb8078869f00f402382c1057e122c159829b1f9a331c66c8ced1b02174431983a51f1a206c3ff8003004a))) (q (q (ReplayFast.packedGroup 6 0x94c728828d00b5028e0008dff00220a4403bc03700020ef47c180091bfe003c14c84e50bd60e2c08b82af1ac63a8403b8c8e8103013c0008ebf1f0600dc004811f042a37fc00d82990b36368c1148c6d00f231e401e8cab09ca0abc1c5403d800237fc008829109d6047c1148649007a2e5c0678bfd20de061c72b84db03360d5a03cc0e70546041c707872f09861314829404f806e00240008dff001a047c14c84eb1d7e3edc027859b18f21d6c65586490615013e0008dff006e002408f82150036013c002c3a700f2015c00280070e46022a03cc71b0e321cc439090e3020d013e0008ebf09d6047c6ff800d0036002401b83df07b21e047db85031f0608540078081009e01e470781070986139439783530e9e07ec0008dff001a047c27582290616192468c407981ce03a469d8d311a6e01de4498afc809f3dfc2278062806f000408f8229000237fc00683bd006e32cc14c8ebf17e6047c2758c55197a0194772823d1f6e331c10a8cd903f20c2c3a986490f422c04245403780023afc1de82991bfe0044007800d023e13ac03c8c5503ea17140318b5307be127c675807719bd00260008dff0036004408f8299077a13ac75f851100122b945f98c5519b2053c0ae815519d6013c06282290b8a32f403180a3091635f43cc870701ca32cc01b9111016a0dfc66f40e5877a00040048ebf09d60a6462a85c500c637fc00d8ae519b2057467580a3091635f43cc876b023e08a465e800d21823edc164827b198d02d665e8cd915ce2b8c6f090a50866048c6748f07031a1d043fd80ed0b4a09d418a82a51349028e27580010c92028a027c3bd0012000408f804f00f308a465e404f877a0024000829918aa33640ae8ceb1d7e2fcc57281491bfe0044007800d009e32cc03c8cdf093e2d4a03cc1f5073e01de5728b53065617142a58463079e2bf419083ef19d210d47cc81a5052e331a027c0011bfe003408f84eb0a061e04772830b04ae0954127842b107100260008dff00360a641de8ebf001209d402785eb00ee056c03c4077854e055c2cd8076809f000414c804f00020a6421e8f83013b13ac324809d014720243688bbb0631027600086491f0601fe2da85c31c7901e67518c268013000414c8009077600047c18dff00220a64275843d007a013e6b68157195500f614885dd019e1a4c34680ad0b163522004c001023e08546ff8011001a0a642758ebf007a055c15783bb17ba166c58084e519b61e6473c8a410e9e00246508179101e179c16a8313045231b47e081fd086214ec5b886e4807b00046ff801b0022003414c8ebf0a220eec6138b6f16da324c48784e519b62c040a8814b19fe1e6401b8acf00fe03141a985c501ca04140c687fb0b4a2272000c10b007a013c00f8001053613942d4829b007a0004027801f01ce3e04081810b033a13dc01884eb02ca0a6c01e8001009e007c03b839909ca039c2018335021a1ccc4018f8d0c62018429a407789ca2e22031c3990a6601862808f7e8063040c08580310cfe00042e8804f007a0a6c1d38078806302d4018810b009e000427b819d007a0b0415f829b1b02054c031806108061dc43b587330f421ffc38a87ef1f1a05245de8631014601dc04e4061816a000408585d10206013c0ce803d05360c4c18a80611a2e0ea40b383350eb5054e085803d0206013c00f800101ce067414d815302d600dc0cf876b0f36100c1648315045e34543898cf2833f007c7b5416b81ce0d4c382872f0ffe1dbc181415380720e7c58840b5833a05ac14d803d09ee0004027810302160b046c080b502ae039c4b7830715be0ea40ef8af91a2d02d62e8801f01ce329c1d480b512de0dd40b381530f3219ec39e846082d706741608d810002042c2e8810309ee00f414d867f02d624e403c416b8cfe107a0b3c3a900f1042e081803d009e007c00080e7033a0b0414d8165074e39e408584c50982360439787070ed609fc18a8d191c322e1c6e18af907ca0b346b94165809e0e9c271803d0002039c14d8e78820700f400080e709ee0674160829b020635b42718165138239e20b2c19d0582040c6b68df107c23252081c10307c2013c0ce82b305820afc0adc3a718d5040e0ce8103000213dc01e890f033d040e0b2815b02921384000803d009e007c073829b1ed60844216876b0f360b24275801f01ce040c0b581668423039c318876d021505ae00f816b0e361cc408541038206322a0b3c03102cd05ae06181451cfa14dc40583e282cf027458480632182202c1a94165800200f402784f70536411c3fc87a30e6a144a0adc4e1007a013c14d838a809f13dc159815b02ce013c1f08bd30422038e1eb8c1e809f056c0b384f717f614fc07182c1185200f414d80010ba20f74611819d09ca299415982bf07c20f5c5e98c1f0d6e00c4037832b042630841108165009e02720b2cc290ba229940a4816b02ca0b6c38a872f0f7e1d144cd84f308660de45f58c1c844318c421a904720e1013e0a28537009d084e27b816702b60f746118a6501f1059e0ad803d000213dc160816707ae30d41f088a117bd059e14d84e10cfe009c2d4415b800213dc0ce803d05823114613815b1802059c85087150d021cbc61e876b0f7e100c189806117ae3e3c1ca845d084230da0adc2c1033a13dc622803d01c6139400085d114f6) (ReplayFast.packedGroup 6 0x9c417681b904da380c35c86bb024a38e401682291ea620740fc8ef7027a00d417b8827115e22b445588a30c2a220a01ac83511fa223447c83e71201007606f81b7028a037400e88790222095c01a8db30422078409c813d09a62d641e8844e806b21e400e82610222147412b80350a22098421f855f0b4a1fc470887fb0fba08dc275814b00ae101c6d38e3302fe0d8c4528b691109015e130843f0abe229c0308a4e806b21e400e8261087e044428e82370abe2fda00ec0c701ba06dc220887904ae08dc00e8425089e00d40e784cd099e363c049403584ae06dc006803303c639fc7538e9909a60b3200ec8790882095c08881b7028a0bb40e3801d05ae016c73e840703322dfc15c8a52803b06dc06e88790162071411482370882095c6eb8111042a030c0a4845d08b217d423082dd05020ae40558177167204f423e8035026a310468b801d00ca022c38f871715be015a09ac1451df2146428d88c107fa101c2a781351dd6099a230c9270d3611840f78c27181e0c5460044619ad23b8c68b445d85da42cc17688790222194c7188a52889f2f5c0f789b4888303740db814510f2110417684eb089e283c5dd87f7038a0ae473b8fca888321e408880dd05da08dc5fb8459192e113c0d0844088b3051477c855f0ec22412227cc9713163a9c15c8e24888308a40db82ed09a2071c27884cb141e2a847a982be887f0514465814505e622ba1afc35f0c1d0e3e1c8838f033a04ec33943eb9db640941f5443d9c7209c216cc3a505b10e46005839086630cc44434367876e3b62198c257014721dc30d8331087a101c0da80a306ce28dc19f856107fa426450e43678146186c43b8331087a158c1fe83671dfa3b0478a4367867e23ba051c3670c3621dc198843d080e158c05183fd087d028e17682f91f2e028c44b443f836a3ae42c088dc86cf186c43b8331087a101c0da814506c2181c49587910fd20ff446e858112c50cc60a288eb0c360cc40da887706ce0bb417c8f9720ba225c468851b014623bc4fc86e0836b06d4474436790ee186c83387910fd2113c468433190ee186c0a2836711d62344198843f0f221fa42008440887f1b845aa88ef1f86219a198c14511d6417437c8363035a219c7e188ef066240e43f987e7090a125c4734367880210f421f81ad0882219c3fe8fc30f2a0d9c477443f887e419c3c887e9089f146c448444191a22adc46e443f940216040a289731d7110f60a288ea85df22a4177889684f702b4332827a886b158475d443381be0004034435f96d61bc408143178b8a192429b422d9bd20c5c098894881231704208822d1462098c1af40318062024201ec031007910b6018875081f300c407c442b806210fa20fc031218503de01880f6880700c435543e58062192a01fc031007d0f8e018852e877700c44e4431980620c621c9c0310c150de601885ac86bb00c45334359806211021a9c0310a850cd60188516848300c4120431380621b1a183c03118290476018811c812700c404943038062253216dc031175d0b560188c8c85a300c44ee42cd8062245a165c0311d790b260188a9c858300c445a42bf80622782159c03113310a6601890a2852f00c42a542918062195a146c0310d450a2e0188b3284ff00c4802427b806242ba12dc031203908fe0188d4e845f00c479b41c180620702110c0310725084e0188b28842300c45ea41fd806211aa0fdc031158500ee018803a801700c400541f980621c9a0fac0310dad07a6018850483cf00c42d841df806208fa0dec0310d9906a601881bc834f00c42f0419f806217620cec0310b99063601885a6830f00c42a04179806212920b5c0310869059e018842a82cb00c4165415b806206a2056c031015902ae01880aa82ab29fc87a4153a15a0004701415183b609a20a7c1b10b0202a43738eda829733fc0f48c268247152447940d18062034208fc6010c12136208bc0110516366a086c00111a6073a085c001058d041e0008ece820b0e6c1d38c1c819f033c66c83d707c2041203cc07900d104161688c4e820700c471e40ed8fee1f4a074cc9907de124420640e5806216e436340cf819e3f345f440cf80a6031611b808100d102d61278ee48147188c418409d818e09a2040c0011dc101fe20384a280f300047204077900e1f3a018c031046e27fa018c9ff00ee00c411a8748806301dc03c80311f0501e611a8aeb152901de03b8df113fe08dc0f381d30da6069c360835d0d9e0d642e28f8906ae01e43288e3100fe423c2808a69114e2a5203fc6c906ba0d642038a950e5a2ad48498aaa80f327fc11b8f9f152901de1ae835900c70004184405b9f262392027c68d0d26117a01ec5a70ca900de000811e801300041df8011172d001601b80090002047c6ff8011001e0a641de84eb1d7e001453d8bdd0452300461383df187a00f46228d7f09ca0c1c6078f3905220cac449854115fa018c7548c36807b00140008ebf05322f741ef8c3d14f60272002c0011f0600143248b6b0c9201fa002c005077a056c000811f0452001401b8009042a37fc00d84eb007a139403b82af09fe190c48e90a8807b032468c83a700f10016040804f00023e0c01b8009023e08546ff801b014600f46b680050186016c028886680b71714000811f0452031c138834700020a641de84eb18c6)) (q (ReplayFast.packedGroup 6 0x6ec0b840f986b2441c5a1405b858a00cc25e841e808712b4500403989d20e12014c4ed00b617ba001c003153e041c55680f900722a9c0148a83004212a425584a700860eb41d78ab314a21fbc3cc879f0f7e1f2c5ab8453152218c415e8db70c1e04646e7820a820f000c54f80291506008425684a9094e00cc1628119023605a40ad83f5143a124c50d403980522a0c01082c500522a0c0198f1e800700e438387990f521f141cd80291506008425484ab00660b1478f8aa708361074262800306e900e60148a8303c600e45448f1314a103e61d283a715660ec452840f38baa03ac21140db804213b42e0891a81af151c1f2821e81a30e9464e406f874a137c86e90d0808712b402140298956129c01380291566137c1d28fdb06e9010e50083d507da2a8a014c04307660eb4014404380862ab435a84ad0302062c35484a701a2037c0378a9f07362824500884b07fe0f744108a0a81a3294404dc3a711a101be58c8aa307ae196c55c40438042009c0218a5100de2a7c04d8ab90d2e02c455980c3873a024a058c4ed0b720ecc82b80468127024c0a6409b89c60f5c551809b07320ecc1ba80931565026e25684a9094e0e6c5008a071412119c23783ff1b963a7a037c88b095a129c0378ab907ae2a8c1e283ed0a122874045c277097602b2037c0210d2e37ca023c5b902aa360c2a28164808712ac2538023153e0e9c22a87cb0f3e2bfc3f784e315662ae42dc837e8053294454f80238956129c1d182cf095a12ac3c5402181f2030c0688021005229cc011809b15b9008e0118021176e034402384a9004e0f5c5c7806f103235c40a48b7d01622ecc1d980431606078c3d587a90e6a1f1438a8421166e2e8427582b7020e10da014c0c30046035c01383dd14fa00a40458bbf076605fc0a5408b808e009c04540d78186034401183dd01362b9a061c0210185034601080dd018704240118ab907ba2ab201fc16d01a1008601f80f3008e12ac253821101b6035c09c8daf0042069c53890d901861f0401d8a790f92114c31b83bd14c500865378b8d0042078209cc0d7008e085c09c81a714dd085e010802714ad04e606d8047011600ec6be879f0f9604e201dc399074e0e6c53c8a6b07da14046b2803a8423011c01f80f301ae03e45378e4914ae009c0458a7904220e641cd8a6b07da127c6b2840d097a002a108c047004e022c53c84ab094e1fe486d87990f3e29c438387cb08ce2bc42298e15099e18c431b83ed14c629ac0f18a5b1d060fec14b40f9834e011a06bc047034e008c1eb8a7c807f03cc06b80f9073200fa0a5c419170903e607980d7013608440118ae701f20f5c56a40f9808e03cc014806f1ae203e45688ad91376052c26b83b315c1084602380f301ae008c01390db011600fc1d98bbf174e0f5c07c8b9481e7042402380f31506009c0458ab3034e3bcc52841a78956129c58083a71fb503ce08481a7154e04240798a9a818743643e087c90956129c06140f3808e43643df87ff0f8a1e7c08480231572138433f907b05360aac1528a9715220ef40798ab30fde2bcc52841a78212069c1088aa2834f042454d84a9094e119c1ca8527175a326454685e31522069c18a84bb13b10846084802307ae2ae2084c3e10211078e25684ab0705052e25584a7074218cc4d98af4821304240118047004a022c1ec8bbf173205fc0a58b8483c30e9c86d417f8046011c1cd8d7d0f321c1c01c8eb714f9052e2568b1907da29f41d38a00827312ac2538454826b0acc7364109808e00940458109004a0e6401180471afa1e6438383e1177e2e141d9803914f9042601183ad02120f845df4109808e0094045407d87c22ea2011c0231b3a12b4253840707fa2872030c4ad094e051402d83fb080a021c426402380fa018401183d907aa2ab2011c237008e018403e8023021213bc27283d9073604e41e08135151904e625684ab0f5e1eb43d38799093a0df2084c3d9153d008e11b814b09de04e40238061004601f40bf82d103f614241ec8aa721b204243e186750f6215ec1e08b23151905fe1ec8a82829716f434a8578827316bc2ca4109808e01842e790d90f8a1efc3cf87ff160217cc528865b156501f60bd823700c2011c2558aa3004a0f7c5c7807d16ee13bc0458b950b722bbc32d83e30b2a1194347869514de05ac5b08b17205a0e9c10b897480fb05ec023823700c22a8c0118ad507be2e3c01284ef01160e6c5ca90db0b722bbc1f18b8d154a1654347869502d640b472e402382f608dc030804700fa0424011808b8956129c04541358b823ea2084c07d004e1374084879f0ea904262e087e50af219d454d82af0c660bf203ec4ab094e01f45518ab309ce16e43af8fa917722a3431883c10f661f2c22b407d87b22e542dc84e70ebe16542a28bb902d618c45a682ad00fa2d82061c633074a114a058c39d1afa024e6ee8af481170e9425a8d7c80fb12ac253815708ae1f34084406184720182032c6f92059018606e85c100c201f42ab83d30af21ad4254818103161aa42538fc308f228fc410885680c31704780857901421a74139405b895a129c20283fb046e25f2023c05b178a13bc11b8047173a08ec1ec8abc80b70f8455e83d711422e7201cc4ad095600e41cf837c80af101402f4035806a181c176801d00be0a247b14035803a) (ReplayFast.packedGroup 6 0x36c47d38bc10b1600ac867824b1c9a1032023c0290bfa04ec33386031f8637e40238213219e162c2094047805204ec6fc816f0dde18142fe8f210cbe199c301807300b61a9c74590b4805300a4039804700d1016e31f818704de0c1a023c6051ef1010e03980688053010c34680291c6205da021c6ef1bfa010c6cc86490c8217f430186051f86084c8678e510b16011c1388059061206dc069840d057e0ed474781e91bc5011e04e8fc304c2104a021c5fd0dde37f432086050c06010c063830880871ee409785a11b9e394481380ad0fd60baa01dc68b0d220de4181400380060bd2017c165020500a630182350c0a38fa011c6c3028a2dcc05084cd14ee07ec26d823312f2094c0178e0a804313a40cf84d8800f13a42808b0c8007000c4ce80208007008c030803b0006009425684a909560e6c014841d0836001c2628b2b06f900a6030803b0736000c01284ad09561f043e287a70f3e3ef41bd402380c200ec010805b00f600a425e805d00862b6401180c3073629c45d383b309d2011a030c02100b601ec01484bd00ba12ec00183ed1aca09dc0058221080a042403e80210052016c1f6807b04ee12ec25e8d650016088420281090086000c044802900b60fb403d8277097612f46b2800b04420e643e3403b8042016c03d8029097a01740218003004a2b4401d8b7900de2e0a02ec4670562090201dc03b00b600a4001802109d2011c20280610125011e2548a07005201ec02d80210956124423380f9140900ee02d807b005212f4001802107320e9401d805d1706011c24880b101270f845c2404780b60e6403d8029097a0e9401d805d1706000c0108c9907c2011c5c2408987c22b9a03dc003008601ec1ef8adc80f701ec02d802900421014030815480f7016c256807b02aa02245d983a501862df41f68a00811300a4010805b0a8e03cc7af8711000501ee02d802102aa16ec06b405b8286000c1ec800300b60f845cc405b8052016c2488021095a211c03d80db140101ee014805b09220ffc6f3405b8052000c01084a909560f641f08b9909da1a5c513833d1f62188416a40298952129c51680bd0006129c0428029028a2142014c003017a02142538851000602f404483e10172010c02d840d012600a4573815716dd00a6014802080b7000c05e83e10956129c1fe805b012601ec509409380060f640218ad502ae2d8203dc0b90086008423383c307da17b45c28ae706b2024c2748bbe80b7000c1f080b90042016c1e183ed0bda01ea02dc00307c20f6402d802117321a5c25140bd80b6129c4a540b980b6129c4a580b900060f7c5b340b98086000c0ab815d15b9016e0218177027a008402d86970172008402d8043067a1a5c849841480b704f402d8003094e0f641f08b9907da2e141cd8a0880f70e6c5c2405b8952129c516813d07f604a424a813d07f60e6423e800307da0f8402180210bd61ad435786a9094e2b9c5c280931466168c51b40438006008425684a700b6010c1ec83e102862e645a884ed0d2e2cc4251883f16c201ec4e98123062a2c5a03dc04300b6050c010800307b20f845cc86971efa128c0a5807b027102e61fd8de680f713b403d847b071a0fda03dc69709da373431085db08d22d1c2c880b902ca0b0c16d80ad1f760a3403d820701e502e60d080bd01720fd44bd90a70c1d052e25484a7008628b20a1c00307b20f7c5c7404380b6010c2028129800600841ec83e107be2e640848b8e8087016c001802107b20f841ef8b99171e1a5c5b0804301b70e941d38b95016229ba021c0210d2e016c5a88b3109da12ac02183ff21fa3da45fa82d51b822c5c3108315139d016e02d81550042151c07984ed01b6176c72e8f8708e607042c5811b846e165206dc0210a8e036c079c4ed0d2216f42b940db8042016c08d83ef01e604e42a384ed01b61a2c0e0411b8a8e13b40a188f281e700841ff8061846e1afa02dc02100c203cc1f8805a81e712ac2538a2900c20fb41f780211762046c0018129220e1aec361839307c20fbc01084a9094e03cc27481a3078628b2030c061027b129c25688e080c3046c0108bb100c204f422181a100b5018609e82771aca018425e84bb02960ac464c842a80c30084001840d075a0f8407986970a8e018487e414b9aca09dc00184bd097612440058221108e127c1f080f3800600945d48b3d177e03cc75880d0827b12b42558a18827312ac2538a288237008425584a71b6e0af47fa814d02362ec46d8800f027204f41f683f9040628a209ecd65079e370c788413980422ec425684ab0272373c501413980422ec425484ab094e0fb41018a111426124c08c411b804236dc7fa814d095212ac0a581391ece04f408d8a10827304e4010414b804236dc7fa9063001e0af40a587790eae055600183e107be2eda0a5c4a90956129c7b3813d07da0fe40a5414d829a00847fa82bd0bba36dc831800d001e00ac0aa862302b6184c33386ef17820a2c1f783ce82b7008427684e9177e0ea453e415587320af42ee88111e5a0a74276824315bd05361f080028297080c51e413d895a12a42558dcf144504e609c800f20c504e615e85dd1b6e3974316812f02720fb42234139881a0f3c85c828a82370fb410140d789d2151c06b891b0c8a2014345818c808f1a5c02341098d2e379a083c493027a)))) (q (q (ReplayFast.packedGroup 6 0x684631825100d6023405089d120b5028629284e902ca19a4322819f0c7e06240378113057607140808429075a028210bc5250312095c322824f0e2602343ba8fef0a2202aa0b7c4e90a22043c12985931ca217fc2ee816f0155084602f8ad31ef200b473589b90bfd082e2fe8e5102cd077e6d08eec80df01bc18b864909d2077c307891f168614c4202820683bf01bc18b864909d2077c308820b0a3e10141ae420b80de192427481df0c22081c101c5c51775077e18b86490bb6180410186490a2901be324831709d2082c2028ffb062e082c202864909d22b6c379806f061e0d7482f81de84170c5c1d686490811081e274903513ce008408f86010a0213f46ab905884072254186402189d2247c5a180210a6107f6349860e815302a42c08e0d1dbd07ee0058b12817f095c05f41f98c3622e419388668097012c17341e99e36128c2bc8ca4837b2aa435085071f65033605380cc82ab433c80b40218b86008205fc091107a2aa2048c0bf20ee140c063809104e502fe37781e904da05542a481bd0a8e188405f841082ab07a413686530d1605520f4c56b0ae2100a0f3c3250b8a00a437785c10c9a00a40ca41e58a3636120f1c44f0e8d078627882bb1fc5051e0a3886083b3066c0c981f8810712340414175835a120c5d241398c3a134426a864f02ce2c7430c90728027003400981d91ded043609c8fee816b0004086800d19e1029605a82a0812b204c205408f85fe1464769836d0d66203203cc0df02ea01e405280df028a101c11b84a311d6328c28c8b45130e33f4461800110d101e603c8095011e029413e407981be01e2052c0dd01be02940bac069025b000418840a5828a101c381823704ae294c05284f506220ad451c40a5880e0ff40db80df028a1f4c187903501a600cc0968175076a1d1c7818389014a09dc21541138226283a0efcbbb05a5069e71d81a6838309346eb41a797b20f8461e40c98192122c06782a5198903260d38d25055e03220d3c2a31d19068e2c78978831b0874224418b86720cdc42c41558dde0552097c32d025d05ce3378a16825b04b43bb403d8c3e00f205ac0b502e5035606a881e830f189421340b1880e02c208bc017022d06160008196830316d4125417f86c224aa0bcc2810add05c6274831882df0bb4265416d860e3cb20afd07f2115020e0418f49030a057c3ec416982f237620b1c349035e12342b084350d5a1b7a0b0c6e314b1057606f845080170fb42068d6504ee12f425d800b0441056e26684d303b61bea0aac6030b2d00862da802082a3187c290850e829b037c735414b823206dc20f41439c8e103416c872b0df2067209ec8310dde181436184ff14e904e63118ef681b7170420880db082503ce496821501e504be0988f428257000440941298d4a1f4a091cafb1aa5046e142810a8227325c39640f38b8223dc6a840ef8b8203ca05ec5bb01e502d615582a9091502ae41688eb0c363f4446e404b816a03bc0258dc90a06079416e82c70156225a05ac04b2182012c05a84e9017a012c08986450615044e17080ad0a0600842a8828b017a044c11a88e28227067c274850305c202b470480bd0223071485f40bd9b9202f2077cdc91e2603bc034408b87f2022a07ac3991d0a2c4a077ce311b92012c772825909d639f428181e505c2194416b80b304ae03bc019801915ae37bc47182dd025e093c1d68413050e0f1c26c80f50db102ae281804b03ca0b74772829b1b92093c055823102130a6c71140ab8a060b041af40719c0a24341e6900900e202aa07fc673031903e60c681e9076903ce6a880c581be0312040c2370101036e2038d9c81af1ef46e781fd204e33ec31a8dbc815f02bc6688fcd088902be1f08c4d11420f5c666408d8c7e0a2c010402f9baa0e5c284816080470bb43bd8023005e011c04681df0c461cb2046c2ed004600a401780470ef60e1c396405b80b6193c06b819480b716ec77440479ac216ec2eb402f805e0bb408888f6805f0bb43bd811104e5008e0118fc305da12540b180da804702bc04680db05da1dec088802f04d209cc378858f015a198401186a100b6182417281db0859008e01786f10b1e02b43bd856d008e076c0118d92805f3c8c0178ba2815f0bb4057408d85da1dec50780db02220bb407c802f0212023413f82df01fd02360db877b0eca2e8c079808d02ee044c0ba4109828a044407c82ed0ef61f4423f899681f3036c17681111f8603e424a816282071a3434980ac81f306dc3bd87650d423c8c81480f905d20b9c7fa81770efe023207cc12b1e0903ce00680130efe3bda06dc2ed0ef61f4a06cc26300d1035e2b480d88187158423a40bd961601a205cc2af054e0ab4029851118fa31c41da8e1b18bd02c627e8145211d028688385db0f71024e11a8e41000208d40a28bb50815022618085a080fb1d0c136407b92b225aa037c649062101b6886806880c313a40c6853280b713c401485dd05761842023c2e900e60542017c237031100a630180290d1600bc2b490b503cd00be014868b0d2e17f430186050dde011c0178213015a16cc3bd8f0d0c3e0b2c59190e90cbe11e46cc861b12be0bbc42740478052180c08d40298052197c3338047045601b43f68e67042601a2023c6ef1bfa00a478490270c0a17f42a6865f0cce180c7e180471b6e) (q (ReplayFast.packedGroup 6 0x2363748037125224ec046407f80ea018c028801d04c201fc49d801d00c601b403a805104c201fc01b89290dd202361aa87db0fd222140b088cc80ff0bfc59a8b411df901d6031801d011a01d44478ef110b501d603a808d00da0bb400e8037018e24a403180510b063d5c3b18ebb1f8e3bf428e85570a36217c31186271fd6045c826876711b619c4218819901ba0ff403f8476811b007401b80c7125201b4031808d0b061d8c467408d818e221203ac06300da0234358807507fa007401b80c71252025c4ca88431321025e031806d011a1ac4374801d006e031c49483550fb61fa43eb87b71c2201d41fe80c501be37ec06e85830ec632fc4f483b71d6607b45eb408d803a00dc78d4075803a00dc063892900da018c03a848912760794198407580c601b4374801d006e031c49483550fb61fa4358807513c61ba401b892906aa1f6c3f486b100ea263c2c1876280eb3434442406d80c60514063801d00da232c0a28d0b1df901b60a28fd710d9018e0638037119200dc47f8063003a00dc494806d10d60d04046406d8abe018e0a2803711f5014601b814500a223ec028801d00da031c01b84af125205144c288c90dd60dac84587910d5a1fa481c806280db014400e8037028a0ff406380dd125221ec257806d130a01d448381e880eb057c7c8848f128901b64fd8f9114490146063809700ea007401b8145125202640b183491e92123403687d91ee2271c3ac80510902089444d89f4813300dc4948145013224dc2b087631c6616043ed89310fd20ff481c892e81330cfc8284097803a031c4388683119d01d6440801d018e21647a487e10f2a2d3c3ed87e9035e051443e87630a72157c2c0903912d20ff4132406d81323d243ec8737091a398c10d878480c725dc50a8489018501460a28074803b10cc00e80370002018a00ec0c5003a014404b80011c01014604b806d00a206dc72a847d003a031c01b81450c3623ac19881b503ca2712028c0d700a200dc06d40e5806e126206bc06d006e0004162874c80db031c06b83ad21da01b206bc0d700a200dc11482b9124e036e00e861b11de3efc6e240d781be0ed2050c315014101e606f80010b7d01b600082c500e6194c03c406380e6294a01cc8f5006f00e401b809c807301b406380e50e5a051420380db0e16037c20080630a6e00e406b81bf163e04f4189851d1efe157c21f40e5828a101c06d8063016614da06dc06d01ae018c20380c70802037c16c820f02861f4a036c0df01ba018c06b806d018a0eac485406d80c6037c06e80d700da0e9c60c40b3a166188c00380b281af101c46840b1a09601be0f6806e80c7036c05881bf163e1be420380c701ae018a058c1bf01b62c7c37c808101ba101c20080df11a20394058816b04ee1cfa072c2d9033a0e447d98471071e128206dc0c706220824187403784ae031c0ae8a49000200dc6c84039a1ae00e403240a181d60742025c04b05c90236247815e80df31741f08cf880db01b41d38bd080db0e64030806d07320394030406d83f63632030cbab02f6230a02fc0df1186036c4618bab0a8e017c11b83fb109100ee67a8896805700ac5cd8dd88043154c2c94007800e00ec2e28061211a2eec0b88020807701bc01d8df11185001e0038061141e001c15d806c800f0184010806109d21714298806f06e613fc80a8d57011a38e40c98bbb000e003c10381ce800f01842e28bbb09d24054003902b0825023603787de80db1714030806f09d203b201dc2370b8a018485b803b212901862e2806080d7433c0b34061818e01ac138806d00c2191429286c5011a42ac20380fe80db01ac036827100c2028411b863f0c8a01bc06e83fd066a1d1a080c0dd0e8d0286035827100c2101c050863f0c8a1cb430285ff051603fe036823704e2037407e8e3121250186080806b04e2037c050864509d214cc030850101fe199408888a7020a00744e8411180d609c427485330a02037c08988d081ff140406f864500de03fc302872d16262342080c64509d2040429980610cce04440be411380de2c4a088c06b00da08a427481010a6601ac13880df00da04440e28140822313a40808645135202840b7410180d609c4050806d09d214946b7828f02ca040415d8d9482030c741fe8180814301ac036863f0c8a01bc0508525203e17747ee8101022209c41fe81131e7a06642128c9682270a44458812705d1044631f806f0c8a044440a406d80de01b2088c63f0c8a01bc77388b100d2380c0c78f3c820318fc03780a100d6149415d901e814301bc27490d313160aec03784e921a614cc4c5864500c221d4333817c80d718fc03784e900d604040508eb721a601a422882e904aa06841ab40a19be20282080ce51049e256a050c06b1de61494050806f00d2040411b84e90bba3f7472881731e1d040603780690a4a0284274863f041619141728b7f049e07d4471819f0221028631f864500de13a4046828b049e15fa035c64500de13a47188df1031208dc114825704aa0844035909121a614cc0308ff706ae14040cd81930342318c2d5816f0636028445381130c0a274408240a18c8a01bc0808171014211b407f416f857619aa080cb1f0526112a050c9d118fa350c1ed8d4a80d70624114825704aa08dc6f88e310c7e191403784e90a4a082c10b816f0336) (ReplayFast.packedGroup 6 0x221c2c880ef00860ce406d89e5006e1c04474403781b63bbc4f683b9006d012e2d980ad06b6081485a40438c0a225a019c0c70c0a00a433386650096246407289a1134e01a44d7804311d61bac01987930e76121c19381311ed901a606386050096269c01489190cce26841938665135a03942418b7a8097199c06386050052012c0af8c888097031c014804b00d21e0c332812f01b627bc6d08932825f031c014804b0efa1e34034892905f20d92034c04b0efa1e3433380c70052010c03b88c511d6057c76a404b8c06382433186650cce1a3432c80c700521bbc02588e9118a057c45c812f045a09d402188a9097e06440a58d9680871bbc021404b918a181401490490c06382433286670cb21b0c37786ed02be012c17683690f261f74034817511cd01a601488668097046406788b9045a04bc4548275053e0b9402581dd06a5010e021868b0d8a1b0c1ff806882bf0c8c19c8924825f04bc7a289488067246401989a0806f06ac01b415d81de0d420acc5c11d850016040800480e3151c0384101820202220aac0ef1ea9054631586fa829f0eac5eb40918b82020404841458b8205120a5c1db0039051611b80888287254c5ae40f58dde1a7a035c253003901967e18b2f01da1bcc7778d551bee38542698f3300d6234201ec043007a019434686030bfa084c2c8807880cb06546f8843a807b3f0c59780ed0de600f403288d10ca2194c06386230e5a03d201ec68d1f862cbc07686f3008600f4468807900d717f4301815500d605b40c182d88187093c00e40bd818603a200ac0150179005e00a8016828300540ec4091802a024209ec01503cd04e600a8d0e826b00547254127802a10f2055c0150155045e00a885280fb005403e4077802a01da089c015069d044600a8356821b00543874105802a10e2080c01513ed03ee00a80fa81ff005472f40f9802a20ea079c0150acd03c600a883681db005458440eb802a070a074c0151059039600a882481c7005442a40e1802a211206fc0151069037600a882281b7005441440d7802a104a069c04703de0092066cbbb044e0bc2062c10d0c0d025e04b8064814740d44ef801501460fe441680c38c3623ac0a788dc818338e481a402581822f4c01280810c5d00960608bd30432025402380c117a60094068879f0f96304c31d904708fa116c77e861a8183030445080e2818308ec61340bd845228c204ac0bd184e37c41f08bd2811300541394069820609ec07e40238046098c0c4402384c6170434286f1028a008c04490750216065404a8069005a39ac40e8ad31dee06a204ac0010113098c12e85c10d0a2f1c3308663121202541868089014740d420289de8047098c6d480228087061405180350085028e0a28b09148e0614205409f810a24f204cc0151055025e003872a811b0c44039407f802a105203cc0150821017e190831b05762a82023c04707c2324445080f0808f35a40238c9107b2017a037c0150269017e0bd8d5c808f08ec6b440358dfe011c0a2881d1c5600d420780570b820fec3a3805f1b8611f4079897e806b00d42e285b70b8e1bfc0374047811a00d420783b300fe011c039826300ae0514029881d04b2030403c8097079e133c76740978b821d1c3fa8f4d0591023601a840f07663f9a03fc2630b6e171c037ca0f0e5a391c2d9404787f6103a01ac6ff006a09a40a2840f00de20747358ad31e9e1bfc02387d30b820fec01a802d0346027c0ea406f80de011e01a86ff00ae05142e08047081e14b41fd80930ca617ac0d9887711de186c03f833f0a52097a03fc8ef0c36159419f90510d0e197445d4035806a01d60a28e7280df015c81a4035881e05141a283fb008208d412c8045045201cc03781c7005a1bfc02b85c100ea325c0a88acb085e0edc01a826a80eb015c0a2805300ea00d403cc82f118a1bf4066844c80eb051440e85c1172243244dd8447030e1f4c3618f3b079a119c030406f8766103a036c5890971015e0a28056809f013c773405183fa00ee79983ba806f02147944033835a2d2a011c069028a1bfc7364017802e003c4bc820104e500761388015803a034c019802301c203744918935002a0392011c0c7003a00ec00a8347002a031c01b8f1b00710056051801d002a2ff400a80230c821bbc06280df00a20a2c344806d0d3e199467b83be80db1a3408180f901d1014600a82ed018e00dc028847d1ab223a2028c0c501ba03f201cc8e90f2e231200ac01d018e005450780c7006e23a446286b108fa014200ac023014601cc063801d006e037c06e80e104ae001c35381190dde188c3968015015e23a446286b110ce05641064023818a00e401180370afa00e400e82fa807300e406380c51b7e1a82031c3cb079a133c4444039806e23a2019c0330295002e1cc800b05b10076062800101be01a400e80390c0a00dc47a803905760074841860501be0ff403183b501ba43b40eb87d300f1018e003803880a3037403040398002007406f88f700a200e406286a100c601b406e890b209601bc06f90ed076901b61fe80c5038e00dc0a28bbb0a6204041e584670c5240d2031c8f700a2181a01cc8f70072014600e8139027a444c00ec05104ae018c00e8037028a01b4374807500fe031c494808d02fe1ac43c887e9012e023c54c81610cfa223a04bc0371689))) (q (q (ReplayFast.packedGroup 6 0xb628f806c804f027c04c4003873203bc020805300ca01bc0168a5d04523de40038e31053617ec02280af0f321e8c3a7876b0f12009c03986751d0e000c0ab90a88007014411a82150f3a321c6428c6f0a7e0c5430b859f01ce09e44ea80e1069a174c0014073815e001c2fd823509e242a40ab8ac10f3a31bc0508c80804f009c11a8c7d1a363424073834a805b014c0208a5d005a05040638229000e00743528ad304a501be4ed804080cb031c0208053005a29740a087a509e22b4c114801d000e01e42c981510251014e4208040808b17ec75580ae80830114020812b00a62c2c0778f5b005603540328143031a2b22020c12b005a07342678ad3044605346ec806d013a02ec082804103723a4a029c04502562c2c329802d01de014c4c0809d00da3bec71c84cf00de0e040dc86bd02d22b4c46f406f946a037c028894f022e020c34c8a3b08fa38dc8004065815e18dc2454045805a13dc0a08ad3008a031c64f8078808b00b4111804509ee2b4c114806500de0b1c21b89bb0182031400a809280df0534111804515a6019401684f702823b3c268806f052a2dd477b86cb018201e2037c0a5112d019611a802d15a608a40228223029a01bc015900b1b26362c00081c700ca38e409283810d760dc2032c01d00e6164c35e80750d4a01947af9034815708f400e400d801a030a053c00d0199028e00688d68127003405e4015801a0052048c00d02710226006887c810f00344ae4085801a049a03fc00d015501f6006822680f700340894079801a044203ac00d096501ce006810080e30034385406b801a2552034c00d03490186006909080bb00348464051801a23aa026c00d10d900ee006807880430034481400b8016008400080608017008471c800d00ae002c010849105623e3c035401d801a0072010c00d0042035c1f6800b00ae1a34014803b00a2440c03e403b801a035c0058229021e0fb403f800700ae1a4c014803b0002071400e81370702088c03a8afd137640d2010c00d00ae1a4c06b846300160fc40108029007601d400083810039002e349806900160034000838100e60222005c00d005201a434b80570206387c73e86930d1a117c08f8075097a017402683f900023adc71c800b1182142c051404d801a12f4248802900d21a5c02b81031c3e39f4349868d08be047c03c807105c2013473483b480eb003424d80d680db003404440698d2600a401d8057801a0fbc02b8c9880c31a4c25e90610069015e24880d6809f003403f40398672077a011ce090bc9006600680d6801f0fb4091400d8032000400c85c5001e024c2e089b50b8e16dc01182151b52072c0e4812b14922d24268800d00222f5c01b8b871f3607b401c8c7f1fe208fc14a89408073024c2e285c1001e26d45c3863311a2227c05c808701bd008e2db80230b8e00d60cf803b002e42fa011c0230126003c2e085c5006a3adc01b88d0806b0064730812c8047024c00c85c1001e171c1b7826304be054c5248b49170e0abc43940198816006412c803500ae008c75b83fb075e0ecc029800f012617043a389b501fa00e431d80f30fa6099c3de9065118e07ac03688c480332b4c75b83b3006a015c00780930b8203f400c80398072128a00cc0930b821d1c4da863b026a07ac00c4023804600d402b800f0126170440b401998c20f5c632400f801e17141f683fb1d6e0b64468400f80320004710826300320004031804f001e0f3c336903106220c2437b816b04b631fa027c019000238841df8dff04c60c4418486f718fd006600c83cd0446102a025c04b1945006620580690126098c0168057006a00640308d65009d006603482631b863f0412c85c5010a171c016801900f6276c3e9807505c6376203dc03500ae170479284a300f5013e0758168803300d402b80930b82006479281150286128c31d863c803300b44ed87a509e202443328159009e1f4c14186fb05c60f2400c4091806a2742042c03500ae00e425189d100f7024c2e08c8e80d3102c77d84cf04460f3a017c02f0e2501964f38ec880b7016c0778c1a80b70f845e888a107ae305a021c0431c7201fa025c1a703de0182021ceb701b100f63198b011faa116a01cc0290ca500de0a789b4802f00a400b803700b605740638089017e007201bc001002d00ce04d8024802f00a400b80ef0379005e00b8029027a1bbc0aa4017805202443508aa90cc600f475b8661202e3fc448480c7003a0b5c00b832b01362f5a014c6030c0a00a437780c70066010c01b803900d224cc6448343009601ea01cc08508fa019401986ef006e181406385b30e5a00e2042c0c70066051407a40658c3618140638033006e051430186ef015a42d4310861f02ca084c2d98043005201a4177808516b603b418f905b1bbe25c4032408581d231f4042886680d3057c025818a806f03bc01986ef1a06031c2fe86031ca2162c4758887006e01a405388e920320432053c069006e031c2fe86031ca2162c47588870b22037406d89e50356029c07280cb0e721c9409881330f6e270c4f68ecd09220d9a072c0c701ba036c042806881bb03a403480370bfa180c2c588eb1dae36843c94069806e031c2fe86030b1623ac2c8802901ba24cc4a180f903621bac1b581210f261eec1ed8ecc806f00a443380c70bfa180c728858b11d6) (ReplayFast.packedGroup 6 0x8a402080050006001c71c80510c362304453862300c622dc0098329008a034c011803e800f0004001802b11a9000667a8041000208a411a80050006031c0558007012e0124004804d007e0b62004c001018e02ac020805500120092003c04100aa0094000801704520014001861b01560bcc00380290056371447f400b8376249c45f8ea48013186c00b89d1003a018c7cb4007802e2744023801d00c5001600180810012031c12480ab00b20ef411a8039007e005c631803d01360252001c0c70016000c0848003000e002c002802100a613ac03e806703ee01740088079137a0684053400b800600140108511045200bc03e82030156005402787d300fd0016063800305da14441cc8005002a01fa002c039025a18c40fb801b000a0bb428881d303e21d2c27183750f221e7c02f87cb08b5000e0638003046e00240058e310ca5002e0018237046a002c7538c630082005c00486530d4a0ed40f08b7f0019002e0058003046e005c00486530d4a00d437c80611189002e055801f005e08dc0018229046a002c02680410012194c3528031001e01e2005c0ab0c36007c0178229046a01040018237002e00240138653006200ec007806913a200da001c00b046e002411a8003003204dc0f1400b846e08d4005803307f22c6c004800300ae078a019c237001633d411b800b0c36002411a80411c02012c00a820d0f6a00ca025c041076a002470e8713076a078c02588f1026e0064316808a8017002c44b40298052225a01fc03f110d018e0328896806b0a6c01a40578536018a009c013110d014611e808480930124443404f910e054444b404d910e32a444b40459c52225a01dc7d5110d00c615d8896805f071c44b4023816e221a00fc1c5112d00760ff888680170104004801d045208d40e381c50016181c654801f058a0ae4007820d00f21b2c35e86c51ca2363446180310bd1007e303805b02920a6c05785fb0715002e114861b0016051c3e982ff003e034a005c1c5038e08d4004822900b6002c15c80b1001f0ed47488ead001e00ba005c009038a071c11a801d0452186c700800b021e00cc106400b876a002400e8229049e09347488ead0a1a05e44e8800b00ae03ac011813701ee00ba019c0af02ae03a4437804d212e219200fc327166a421c45e400989ee031c00480390536007c096801d0076013a00fc01f001200e4096813d11b6186c19d803280771be401d8d910b3200d200fc039025a005c30d801f00aa2544012401f80122342006c71300f1002602080c7030a0ed40068009003230bc1f98078801304b400683b5003e00e414d800b03761be41fc8f65092e00247d3811d20da05f47c390071a2500260dd8039053601ec6318ea71d4a00741848d9100123c2a006c3b5003e00e414d87131bae0c440068bcb1eca006409b80fc801b007c01c829b00a20c4430d83b51c36070400682ed008a006409b8177107e11f4358832f04bd01160dd86f907f2041c11783e8807b0a6c1a3401f818e186c17683b506ee01b400f801500720a6c0cb812d002e0ccc19d833900d603c41f58946803f00e414d8119008a00e414d80b5076a1c4c6eb801f060a095479880890192146443f401f876a375c11e8e910f02387405a824700720a6c0cb806f08fa0e64176861b0d6204b400f86470069007e00b80c920da3e1401280cf003e31ac068803d0f3232545828d1080df01141da8dd700de0ed470e850d016a091c096861b00e2005c0304071802e186c01c829b032e36441fc8b0f09e2084c702903704bd01be12a8876805f3a44017406990be0092033c069004201c2032c2810ece066418d4029805204fc00e81c5012200fa028c017011a01b2010c0070a5603bc28880c7002e01b430d801d00f6009c64f806f0df202cc1fc80670aaa0edc07f805100423fbc032406f8c3623a400b806111de255c20b905080cb157c4d5406191d223bc7788866808f22cc4568ef110b900fe0308229048a094a01bc04701a61e3a010c05113e6038c51086eb0151000602a860700420e6475b800100b5008602a83991d6e009402780ef096e09240438c41004200dc33f803e80430e6404380551d6e225c027800b04920194037802080cb0e64124804f1d6e0154032805b0622021c005804500e6220412a888f03e641aa039c89700df17c401fc03f1885019602782ed1c72283a02ac05501d1013e1cc804e80bf37ac30d40578c02046a029c0a50216225a022c215005900fe005860e8073000444b4037920a002c47e402d818e01b2015c4b7009d00a609d805e804f391c003883c80173f0c01484b101de00a401680270016005c01f86070e8d009e01680291f86005c015803f049238c4013814312722832013c02d00521bcc24880ef1f8600ac6d6803f032a0a6401b8026805300e4000802d007200a423e8fc3008a005c085828101d222e4433861b0db623b2022ce3900523f0c00b87d30ab203bc7008c3b03f100a62f58029008900e67e180e9005a11f400b82fb018e186c44b886700ee00e2022c8ed1f8638e403b8051118a1b8c047404180063ada005c02d0016015c0ca808a805b03bc00b86f3131a000471c801d008208dc0164041805a08d435086f30d3e198c022811f008238e400b82bb1186056c3e94045802e1bcc4c64041802e1bcc04080011319)) (q (ReplayFast.packedGroup 2 0x1e02080050002016c02a8229046a08dc001801711b6186c0038e0100aa0d041948863001622da003c00300820014000805b00aa031c30d88d5002e236c05186dd01f61e4c3ee8229046a08dc7a4886300522c1c70040018006000400380c721bd001e0018001000a001c46d801700862302003c01f0002) (ReplayFast.packedGroup 1 0x5a0104002800100b608d411b800300aa002400b800711b6186c19d8e008013010402d80550146092446c85192095))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25130 : (runProg 6 (evenMask 217) (s25130,get4 s25130 0) p25130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h34 h42 h44 h76 h82 h84 h88 h94 h98 h102 h104 h106
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4093 u12 12) u42 42) u76 76) u106 106)
  have u81 := (R (R (R (R Z4094 u12 12) u42 42) u76 76) u106 106)
  have u33 := (R (R (R (R Z4095 u12 12) u42 42) u76 76) u106 106)
  have u97 := (R (R (R (R Z4096 u12 12) u42 42) u76 76) u106 106)
  have u20 := (R (R (R (R (R Z4930 u12 12) u42 42) u76 76) u84 84) u106 106)
  have u38 := (R (R (R (R (R Z5022 u12 12) u42 42) u76 76) u102 102) u106 106)
  have good : Claims4 f s25130 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3847,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1052,(R (R Z5761 u42 42) u106 106),Z1052,Z1052⟩,⟨(R u104 Z2065 104),Z6791,(R u104 Z2065 104),(R u104 Z2065 104)⟩,Z2998⟩,⟨⟨(R u38 Z251 38),(R (R Z4951 u12 12) u76 76),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1262,Z6028,Z1262,Z1262⟩,⟨Z2351,Z6976,Z2351,Z2351⟩,Z3196⟩,⟨⟨Z455,(R (R Z5054 u12 12) u76 76),Z455,Z455⟩,⟨Z1421,Z6272,Z1421,Z1421⟩,⟨(R u113 Z2623 113),Z7392,(R u113 Z2623 113),(R u113 Z2623 113)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z730 15),(R (R Z5401 u42 42) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1789 u33 33),Z6590,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u63 Z2814 63),Z7852,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3593⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3886,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R (R Z1098 u18 18) u24 24),(R (R Z5822 u42 42) u106 106),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R (R Z2108 u33 33) u42 42),(R Z6833 u94 94),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,(R u127 Z3050 127)⟩,⟨⟨(R Z297 u102 102),(R (R Z4978 u12 12) u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1292,Z6068,Z1292,Z1292⟩,⟨(R (R Z2399 u102 102) u106 106),Z7025,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,(R Z3228 u94 94)⟩,⟨⟨Z512,Z5128,Z512,Z512⟩,⟨(R Z1497 u94 94),Z6348,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2678,(R Z7579 u94 94),Z2678,Z2678⟩,Z3375⟩,⟨⟨(R u79 Z751 79),(R (R Z5525 u42 42) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u44 Z1826 44),Z6659,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R Z2880 u40 40),Z3639⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4820,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1151 u24 24),Z5868,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2236 u108 108),Z6881,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3101⟩,⟨⟨Z349,(R (R Z5002 u12 12) u76 76),Z349,Z349⟩,⟨(R u82 Z1329 82),Z6106,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u49 Z2509 49),(R Z7096 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z658 79),Z5156,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1516,Z6448,Z1516,Z1516⟩,⟨(R u49 Z2719 49),Z7632,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3462⟩,⟨⟨(R u79 Z794 79),Z5655,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1897 u33 33),Z6704,(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R u104 (R u88 Z2901 88) 104),Z3699⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4910 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 Z1222 88),Z5982,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2317,Z6924,Z2317,Z2317⟩,(R u127 Z3151 127)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z5032 u12 12) u76 76),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1387,Z6159,Z1387,Z1387⟩,⟨(R u49 Z2546 49),Z7148,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3268 63)⟩,⟨⟨Z702,Z5359,Z702,Z702⟩,⟨Z1606,(R Z6503 u94 94),Z1606,Z1606⟩,⟨Z2768,(R Z7711 u94 94),Z2768,Z2768⟩,Z3538⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R (R Z5710 u42 42) u106 106),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u38 (R u34 Z1943 34) 38),Z6732,(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,(R u113 Z2953 113),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1064,(R (R Z5770 u42 42) u106 106),Z1064,Z1064⟩,⟨(R u104 Z2075 104),Z6812,(R u104 Z2075 104),(R u104 Z2075 104)⟩,Z3009⟩,⟨⟨(R u38 Z267 38),(R (R Z4960 u12 12) u76 76),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1268,Z6039,Z1268,Z1268⟩,⟨(R u38 Z2362 38),Z6981,(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3201⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z5076,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6286,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2634 113),(R Z7423 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3320⟩,⟨⟨(R u15 Z737 15),Z5416,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1799,Z6598,Z1799,Z1799⟩,(R u63 Z2826 63),Z3604⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4740 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u82 Z1103 82) 88),(R (R Z5839 u42 42) u106 106),(R u88 (R u82 Z1103 82) 88),(R u88 (R u82 Z1103 82) 88)⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z6838 u94 94),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u15 Z309 15),(R (R (R (R Z4984 u12 12) u42 42) u76 76) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1300,Z6080,Z1300,Z1300⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7035,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z551 79),Z5135,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1504,(R Z6408 u94 94),Z1504,Z1504⟩,⟨Z2685,(R Z7587 u94 94),Z2685,Z2685⟩,Z3397⟩,⟨⟨(R u79 Z757 79),Z5536,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u34 Z1834 34),Z6667,(R u34 Z1834 34),(R u34 Z1834 34)⟩,(R (R Z2884 u24 24) u40 40),Z3647⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4858,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1158 88),Z5890,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2241,Z6886,Z2241,Z2241⟩,Z3112⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5008 u12 12) u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1341,Z6120,Z1341,Z1341⟩,⟨(R u49 Z2518 49),Z7106,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3256 127)⟩,⟨⟨Z671,(R (R Z5173 u42 42) u106 106),Z671,Z671⟩,⟨Z1520,Z6460,Z1520,Z1520⟩,⟨(R u113 Z2733 113),(R Z7640 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3510⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u84 84),Z5661,(R (R u82 (R Z911 u81 81) 82) u84 84),(R (R u82 (R Z911 u81 81) 82) u84 84)⟩,⟨Z1917,Z6713,Z1917,Z1917⟩,Z2912,Z3726⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4915 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R Z1229 u84 84) 88),Z5994,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2327,Z6934,Z2327,Z2327⟩,(R u127 Z3162 127)⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z5038 u12 12) u42 42) u76 76) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1392,Z6164,Z1392,Z1392⟩,⟨(R u113 Z2569 113),Z7161,(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u63 Z3272 63)⟩,⟨⟨Z710,Z5365,Z710,Z710⟩,⟨Z1629,(R Z6520 u94 94),Z1629,Z1629⟩,⟨Z2781,(R Z7730 u94 94),Z2781,Z2781⟩,Z3543⟩,⟨⟨(R u20 Z978 20),Z5731,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z2001 u40 40),(R Z6737 u94 94),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2961,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1074 u81 81),Z5774,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6817,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,(R Z3015 u106 106)⟩,⟨⟨Z281,(R (R Z4966 u12 12) u76 76),Z281,Z281⟩,⟨(R Z1282 u81 81),Z6051,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2377,(R Z6989 u94 94),Z2377,Z2377⟩,Z3214⟩,⟨⟨Z491,Z5084,Z491,Z491⟩,⟨(R (R Z1446 u76 76) u84 84),Z6298,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2647,(R Z7443 u94 94),Z2647,Z2647⟩,Z3327⟩,⟨⟨(R u79 Z743 79),Z5456,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1813 u97 97),Z6616,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u127 Z2846 127),Z3617⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4746 u12 12) u76 76),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1109 82),(R (R Z5846 u42 42) u106 106),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z2135 u97 97),Z6860,(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3071⟩,⟨⟨(R u79 Z328 79),(R (R Z4989 u12 12) u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1310 u18 18),Z6090,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7057 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3240 63)⟩,⟨⟨(R u15 Z621 15),Z5140,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1508,Z6419,Z1508,Z1508⟩,⟨(R Z2695 u84 84),Z7610,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3417⟩,⟨⟨(R u15 Z766 15),(R (R Z5571 u42 42) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1854,Z6690,Z1854,Z1854⟩,(R u88 Z2889 88),Z3665⟩⟩,⟨⟨⟨Z139,(R (R Z4885 u42 42) u106 106),Z139,Z139⟩,⟨(R u88 Z1165 88),Z5955,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u44 Z2259 44),Z6893,(R u44 Z2259 44),(R u44 Z2259 44)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u88 Z382 88),(R (R (R (R Z5014 u12 12) u42 42) u76 76) u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1366,Z6135,Z1366,Z1366⟩,⟨(R u113 Z2527 113),Z7116,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3260 127)⟩,⟨⟨Z682,(R (R Z5177 u42 42) u106 106),Z682,Z682⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6470,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2744 113),Z7663,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3521⟩,⟨⟨(R u82 (R Z915 u81 81) 82),Z5671,(R u82 (R Z915 u81 81) 82),(R u82 (R Z915 u81 81) 82)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6719,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,(R u49 Z2921 49),Z3735⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4920 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z6007,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2331,(R Z6960 u94 94),Z2331,Z2331⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z437 65),(R (R Z5042 u12 12) u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u20 Z1396 20),Z6242,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7295,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,(R u127 Z3292 127)⟩,⟨⟨Z719,Z5371,Z719,Z719⟩,⟨(R u88 Z1650 88),(R Z6528 u94 94),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2797,Z7795,Z2797,Z2797⟩,Z3560⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R Z5736 u42 42) u106 106),(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨(R u104 Z2007 104),Z6745,(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z2978,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3879,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1085,(R (R Z5817 u42 42) u106 106),Z1085,Z1085⟩,⟨Z2099,Z6826,Z2099,Z2099⟩,(R u63 Z3025 63)⟩,⟨⟨Z290,(R (R Z4973 u12 12) u76 76),Z290,Z290⟩,⟨(R Z1287 u81 81),Z6056,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R Z2395 u102 102) u106 106),Z7012,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3224⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5108 u42 42) u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1471,Z6336,Z1471,Z1471⟩,⟨(R u20 Z2665 20),Z7488,(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3353⟩,⟨⟨(R u79 Z747 79),(R (R Z5490 u42 42) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1818,Z6623,Z1818,Z1818⟩,(R u127 Z2852 127),Z3632⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4757,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1118 88),(R (R Z5851 u42 42) u106 106),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u44 Z2197 44),Z6873,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u44 Z3088 44)⟩,⟨⟨(R u79 Z341 79),(R (R (R (R Z4995 u12 12) u42 42) u76 76) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u82 Z1322 82),Z6095,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R Z2478 u40 40),Z7078,(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z646 79),Z5146,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1512,Z6436,Z1512,Z1512⟩,⟨(R Z2699 u84 84),Z7627,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3455⟩,⟨⟨(R u79 Z787 79),(R (R Z5634 u42 42) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1873 38),Z6696,(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u104 Z2897 104),Z3682⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4905 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1212 88),Z5960,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u44 (R (R Z2266 u12 12) u42 42) 44),Z6917,(R u44 (R (R Z2266 u12 12) u42 42) 44),(R u44 (R (R Z2266 u12 12) u42 42) 44)⟩,Z3124⟩,⟨⟨(R u88 Z393 88),(R (R Z5019 u12 12) u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1375,Z6147,Z1375,Z1375⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z7126 u94 94),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3264⟩,⟨⟨Z689,(R (R Z5333 u42 42) u106 106),Z689,Z689⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6486,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u38 Z2756 38),Z7687,(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3528⟩,⟨⟨Z960,Z5698,Z960,Z960⟩,⟨(R u38 (R u34 Z1931 34) 38),Z6727,(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,(R u113 Z2943 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4946 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1256 u17 17),Z6019,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2345,Z6969,Z2345,Z2345⟩,Z3188⟩,⟨⟨(R u65 Z447 65),(R (R Z5049 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1405 20),(R Z6250 u94 94),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u49 Z2608 49),Z7341,(R u49 Z2608 49),(R u49 Z2608 49)⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z723 u94 94),Z5379,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1773,Z6579,Z1773,Z1773⟩,⟨(R Z2803 u102 102),Z7815,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3577⟩,⟨⟨(R Z1044 u17 17),Z5747,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R u104 Z2061 104),Z6781,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R Z2990 u42 42),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3848,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1057,Z5762,Z1057,Z1057⟩,⟨(R u104 Z2066 104),Z6792,(R u104 Z2066 104),(R u104 Z2066 104)⟩,Z3002⟩,⟨⟨Z261,(R (R Z4953 u12 12) u76 76),Z261,Z261⟩,⟨Z1264,Z6031,Z1264,Z1264⟩,⟨Z2352,Z6978,Z2352,Z2352⟩,Z3197⟩,⟨⟨Z459,(R (R Z5055 u12 12) u76 76),Z459,Z459⟩,⟨Z1424,Z6279,Z1424,Z1424⟩,⟨(R u113 Z2624 113),Z7395,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3316⟩,⟨⟨(R u15 Z731 15),Z5411,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1791 u33 33),Z6591,(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R u63 Z2815 63),Z3595⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4733 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1099 u18 18) u24 24),Z5823,(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨(R Z2109 u33 33),(R Z6835 u94 94),(R Z2109 u33 33),(R Z2109 u33 33)⟩,(R u127 Z3051 127)⟩,⟨⟨(R Z298 u102 102),(R (R Z4979 u12 12) u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1294,Z6071,Z1294,Z1294⟩,⟨(R (R Z2400 u102 102) u106 106),Z7031,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,(R Z3229 u94 94)⟩,⟨⟨(R u15 Z525 15),Z5130,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1501,Z6404,Z1501,Z1501⟩,⟨Z2679,(R Z7584 u94 94),Z2679,Z2679⟩,Z3376⟩,⟨⟨(R u79 Z752 79),Z5528,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u44 Z1827 44),Z6660,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R Z2881 u24 24),Z3641⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4825,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1153 u24 24),Z5869,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2237 u108 108),Z6882,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3106⟩,⟨⟨Z353,(R (R Z5004 u12 12) u76 76),Z353,Z353⟩,⟨Z1330,Z6108,Z1330,Z1330⟩,⟨(R u49 Z2510 49),Z7099,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z659 79),(R (R Z5165 u42 42) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1517,(R Z6450 u94 94),Z1517,Z1517⟩,⟨(R u113 Z2727 113),(R Z7635 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3464⟩,⟨⟨(R Z810 u76 76),(R (R Z5656 u42 42) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1911,Z6706,Z1911,Z1911⟩,(R u88 Z2903 88),Z3701⟩⟩,⟨⟨⟨Z194,(R (R Z4911 u12 12) u76 76),Z194,Z194⟩,⟨(R u88 Z1223 88),Z5983,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2318,Z6929,Z2318,Z2318⟩,(R u127 Z3152 127)⟩,⟨⟨Z406,(R (R Z5034 u12 12) u76 76),Z406,Z406⟩,⟨Z1388,Z6161,Z1388,Z1388⟩,⟨(R u49 (R u34 Z2547 34) 49),Z7149,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,(R u63 Z3269 63)⟩,⟨⟨Z704,Z5360,Z704,Z704⟩,⟨Z1618,(R Z6504 u94 94),Z1618,Z1618⟩,⟨(R u38 Z2769 38),(R Z7721 u94 94),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3539⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5716,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R u38 Z1948 38) u40 40),Z6733,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,(R u113 Z2955 113),Z3765⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3862,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z1070 u81 81),(R (R Z5771 u42 42) u106 106),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u104 Z2076 104),Z6814,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R Z3012 u106 106)⟩,⟨⟨Z268,(R (R Z4962 u12 12) u76 76),Z268,Z268⟩,⟨Z1273,Z6040,Z1273,Z1273⟩,⟨(R u38 Z2363 38),(R Z6983 u94 94),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3208⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z5077,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R Z1442 u84 84),Z6288,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2635 113),Z7431,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3323⟩,⟨⟨(R u15 Z739 15),Z5417,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1800,Z6600,Z1800,Z1800⟩,(R u127 Z2834 127),Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4741 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1105 88),(R (R Z5841 u42 42) u106 106),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R (R Z2131 u97 97) u106 106),Z6853,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u15 Z315 15),(R (R Z4986 u12 12) u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1301,Z6086,Z1301,Z1301⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7036,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z555 79),Z5136,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1505,Z6414,Z1505,Z1505⟩,⟨Z2687,Z7597,Z2687,Z2687⟩,Z3399⟩,⟨⟨(R u15 Z760 15),Z5538,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u44 Z1838 44),Z6668,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R (R Z2885 u24 24) u40 40),Z3651⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4861 u42 42) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1159 88),Z5918,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u44 Z2247 44),Z6888,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3115⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5009 u12 12) u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1343,Z6124,Z1343,Z1343⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7107 u94 94),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,(R u127 Z3257 127)⟩,⟨⟨Z676,(R (R Z5174 u42 42) u106 106),Z676,Z676⟩,⟨Z1521,Z6462,Z1521,Z1521⟩,⟨(R u113 Z2738 113),(R Z7641 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3512⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u84 84),Z5662,(R (R u82 (R Z912 u81 81) 82) u84 84),(R (R u82 (R Z912 u81 81) 82) u84 84)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6715,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,(R u49 Z2914 49),Z3729⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4917 u12 12) u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R Z1230 u84 84) 88),Z5995,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2328,Z6943,Z2328,Z2328⟩,(R u127 Z3163 127)⟩,⟨⟨(R u1 Z426 1),(R (R (R (R Z5039 u12 12) u42 42) u76 76) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1393,Z6166,Z1393,Z1393⟩,⟨(R u113 (R u82 Z2571 82) 113),Z7168,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,(R u63 Z3273 63)⟩,⟨⟨Z712,(R (R Z5366 u42 42) u106 106),Z712,Z712⟩,⟨(R Z1630 u24 24),(R Z6522 u94 94),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2788,(R Z7731 u94 94),Z2788,Z2788⟩,Z3553⟩,⟨⟨(R u20 Z979 20),(R (R Z5732 u42 42) u106 106),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z2002 u40 40),Z6739,(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z2965,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1075 u81 81),Z5775,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6818 u94 94),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,(R Z3016 u106 106)⟩,⟨⟨Z284,(R (R Z4967 u12 12) u76 76),Z284,Z284⟩,⟨(R Z1283 u81 81),Z6052,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2378,(R Z6990 u94 94),Z2378,Z2378⟩,Z3215⟩,⟨⟨Z502,Z5085,Z502,Z502⟩,⟨Z1447,Z6302,Z1447,Z1447⟩,⟨(R u20 Z2654 20),Z7458,(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3335⟩,⟨⟨(R u79 Z744 79),Z5462,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1814 u97 97),Z6618,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u127 Z2847 127),Z3618⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4747 u12 12) u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1112,(R (R Z5847 u42 42) u106 106),Z1112,Z1112⟩,⟨Z2189,Z6861,Z2189,Z2189⟩,(R u44 Z3085 44)⟩,⟨⟨(R u79 Z331 79),(R (R Z4990 u12 12) u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u82 Z1316 82),Z6091,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7066,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z622 15),(R (R Z5141 u42 42) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1509,Z6420,Z1509,Z1509⟩,⟨(R Z2696 u84 84),Z7611,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3418⟩,⟨⟨(R u15 Z767 15),Z5574,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1863 104),Z6691,(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u104 Z2891 104),Z3666⟩⟩,⟨⟨⟨Z141,(R (R Z4887 u42 42) u106 106),Z141,Z141⟩,⟨Z1181,Z5956,Z1181,Z1181⟩,⟨(R u44 (R Z2263 u42 42) 44),Z6898,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,(R Z3121 u108 108)⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z5015 u12 12) u76 76),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1369,Z6136,Z1369,Z1369⟩,⟨(R u113 Z2530 113),Z7117,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3261 127)⟩,⟨⟨Z683,Z5189,Z683,Z683⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6472,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2745 113),Z7665,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3524⟩,⟨⟨Z917,Z5683,Z917,Z917⟩,⟨(R Z1923 u97 97),(R Z6720 u94 94),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u49 Z2930 49),Z3739⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4938 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R Z1234 u84 84) 88),Z6015,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2338,Z6962,Z2338,Z2338⟩,Z3175⟩,⟨⟨(R u65 Z440 65),(R (R Z5043 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1399 20),Z6244,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2594,Z7305,Z2594,Z2594⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z720 u94 94),(R (R Z5375 u42 42) u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1655 u94 94),(R Z6530 u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2800 u102 102),Z7796,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3561⟩,⟨⟨(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R Z5737 u42 42) u106 106),(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨(R u104 Z2009 104),Z6746,(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R Z2986 u42 42),Z3827⟩⟩⟩,⟨⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨Z1086,(R (R Z5818 u42 42) u106 106),Z1086,Z1086⟩,⟨(R (R Z2104 u33 33) u42 42),Z6827,(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,(R u63 Z3037 63)⟩,⟨⟨Z294,(R (R Z4975 u12 12) u76 76),Z294,Z294⟩,⟨Z1288,(R Z6059 u94 94),Z1288,Z1288⟩,⟨(R (R Z2396 u102 102) u106 106),Z7013,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,(R Z3225 u94 94)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5115,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1494 u94 94),Z6338,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u20 Z2666 20),(R Z7567 u94 94),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3355⟩,⟨⟨(R u79 Z748 79),Z5509,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u44 (R u34 Z1820 34) 44),Z6624,(R u44 (R u34 Z1820 34) 44),(R u44 (R u34 Z1820 34) 44)⟩,Z2855,Z3633⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4761 u42 42) u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u82 Z1121 82),(R (R Z5852 u42 42) u106 106),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u44 Z2198 44),Z6878,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u44 Z3091 44)⟩,⟨⟨(R u79 Z343 79),(R (R Z4998 u12 12) u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u82 Z1323 82),Z6096,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u104 Z2494 104),Z7079,(R u104 Z2494 104),(R u104 Z2494 104)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z647 79),Z5147,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1513,Z6438,Z1513,Z1513⟩,⟨Z2700,Z7628,Z2700,Z2700⟩,Z3456⟩,⟨⟨(R u79 Z788 79),(R (R Z5636 u42 42) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1874 38),Z6700,(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R u88 Z2898 88),Z3686⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4906 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 Z1216 88),Z5967,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u44 (R (R Z2268 u12 12) u42 42) 44),Z6919,(R u44 (R (R Z2268 u12 12) u42 42) 44),(R u44 (R (R Z2268 u12 12) u42 42) 44)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u104 Z394 104),(R (R Z5020 u12 12) u76 76),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1376,Z6148,Z1376,Z1376⟩,⟨(R u49 Z2542 49),(R Z7127 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3265 63)⟩,⟨⟨Z690,Z5353,Z690,Z690⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6490,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2762,(R Z7702 u94 94),Z2762,Z2762⟩,Z3533⟩,⟨⟨Z961,Z5701,Z961,Z961⟩,⟨(R u38 Z1934 38),Z6728,(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u113 Z2946 113),Z3761⟩⟩,⟨⟨⟨Z244,(R (R Z4948 u12 12) u76 76),Z244,Z244⟩,⟨(R Z1257 u17 17),Z6022,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2347,Z6970,Z2347,Z2347⟩,Z3190⟩,⟨⟨(R u65 Z449 65),(R (R Z5051 u12 12) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1407,(R Z6252 u94 94),Z1407,Z1407⟩,⟨(R u49 Z2610 49),(R Z7344 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z726 15),Z5381,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1786 u33 33),Z6580,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R Z2804 u102 102),Z7816,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3579⟩,⟨⟨(R Z1046 u17 17),Z5749,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u104 Z2062 104),(R Z6782 u94 94),(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R Z2991 u42 42),Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1058,(R (R Z5768 u42 42) u106 106),Z1058,Z1058⟩,⟨(R u104 Z2073 104),(R Z6807 u94 94),(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z3004⟩,⟨⟨(R u38 Z262 38),(R (R Z4955 u12 12) u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1265,Z6032,Z1265,Z1265⟩,⟨(R u38 Z2356 38),Z6979,(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3198⟩,⟨⟨Z465,(R (R Z5056 u12 12) u76 76),Z465,Z465⟩,⟨Z1427,Z6280,Z1427,Z1427⟩,⟨(R u113 Z2632 113),Z7421,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3317⟩,⟨⟨(R u15 Z732 15),Z5412,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1796,Z6595,Z1796,Z1796⟩,(R u63 Z2820 63),Z3596⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z4737 u12 12) u76 76),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z1100 u24 24),Z5834,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2122,(R Z6836 u94 94),Z2122,Z2122⟩,(R u127 Z3056 127)⟩,⟨⟨(R Z299 u102 102),(R (R Z4980 u12 12) u76 76),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1295,Z6072,Z1295,Z1295⟩,⟨Z2401,Z7032,Z2401,Z2401⟩,(R u63 Z3232 63)⟩,⟨⟨(R u15 Z531 15),(R (R Z5131 u42 42) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1502,(R Z6405 u94 94),Z1502,Z1502⟩,⟨Z2681,(R Z7585 u94 94),Z2681,Z2681⟩,Z3392⟩,⟨⟨(R u79 Z753 79),Z5529,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u44 (R u34 Z1832 34) 44),Z6662,(R u44 (R u34 Z1832 34) 44),(R u44 (R u34 Z1832 34) 44)⟩,(R (R Z2882 u24 24) u40 40),Z3642⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4842 u42 42) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1154 u24 24),Z5870,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2238 u108 108),Z6883,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3108⟩,⟨⟨Z354,(R (R (R (R Z5005 u12 12) u42 42) u76 76) u106 106),Z354,Z354⟩,⟨(R u82 Z1334 82),Z6110,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u49 Z2511 49),Z7104,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z660 79),Z5168,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1518,(R Z6452 u94 94),Z1518,Z1518⟩,⟨(R u113 Z2731 113),(R Z7637 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3465⟩,⟨⟨(R u82 Z907 82),Z5659,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1912,Z6711,Z1912,Z1912⟩,(R u104 (R u88 Z2904 88) 104),Z3703⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4913 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1224 88),(R Z5986 u94 94),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2319,Z6930,Z2319,Z2319⟩,(R u127 Z3153 127)⟩,⟨⟨(R u1 Z408 1),(R (R (R (R Z5036 u12 12) u42 42) u76 76) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1389,Z6162,Z1389,Z1389⟩,⟨(R u49 (R u34 Z2549 34) 49),Z7150,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,(R u63 Z3270 63)⟩,⟨⟨Z706,Z5361,Z706,Z706⟩,⟨(R Z1627 u24 24),(R Z6512 u94 94),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u38 Z2773 38),(R Z7727 u94 94),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3540⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R (R Z5725 u42 42) u106 106),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1977,Z6735,Z1977,Z1977⟩,(R u113 Z2956 113),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1071 u81 81),(R (R Z5772 u42 42) u106 106),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6815,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,Z3013⟩,⟨⟨Z275,(R (R Z4964 u12 12) u76 76),Z275,Z275⟩,⟨Z1274,Z6043,Z1274,Z1274⟩,⟨Z2364,(R Z6984 u94 94),Z2364,Z2364⟩,Z3209⟩,⟨⟨(R Z484 u42 42),Z5078,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6290,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2636 113),Z7432,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3324⟩,⟨⟨(R u15 Z741 15),Z5425,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1808,Z6607,Z1808,Z1808⟩,(R u127 Z2837 127),Z3614⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R (R (R Z4744 u12 12) u42 42) u76 76) u106 106),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u88 Z1106 88),(R (R Z5843 u42 42) u106 106),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R (R Z2133 u97 97) u106 106),Z6854,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u15 Z318 15),(R (R Z4987 u12 12) u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1304,Z6087,Z1304,Z1304⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7053,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z556 79),Z5137,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1506,Z6416,Z1506,Z1506⟩,⟨Z2690,Z7599,Z2690,Z2690⟩,Z3403⟩,⟨⟨(R u15 Z761 15),(R (R Z5567 u42 42) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z1850 104),Z6670,(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2886,Z3661⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4879,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1161 88),Z5930,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u44 Z2248 44),Z6889,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R Z3118 u108 108)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5010 u12 12) u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1363,(R Z6126 u94 94),Z1363,Z1363⟩,⟨(R u113 Z2525 113),Z7110,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3258 127)⟩,⟨⟨Z678,(R (R Z5175 u42 42) u106 106),Z678,Z678⟩,⟨Z1522,Z6463,Z1522,Z1522⟩,⟨(R u113 Z2739 113),(R Z7642 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3515⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u84 84),(R (R Z5665 u42 42) u106 106),(R (R u82 (R Z913 u81 81) 82) u84 84),(R (R u82 (R Z913 u81 81) 82) u84 84)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6716,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R u49 Z2917 49),Z3732⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4918 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z5996,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2329,Z6944,Z2329,Z2329⟩,(R u127 Z3164 127)⟩,⟨⟨Z429,(R (R (R (R Z5040 u12 12) u42 42) u76 76) u106 106),Z429,Z429⟩,⟨Z1394,Z6168,Z1394,Z1394⟩,⟨(R u113 Z2572 113),Z7170,(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u63 Z3274 63)⟩,⟨⟨Z715,Z5369,Z715,Z715⟩,⟨(R Z1631 u24 24),(R Z6525 u94 94),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2790,(R Z7732 u94 94),Z2790,Z2790⟩,Z3557⟩,⟨⟨(R u20 Z980 20),(R (R Z5733 u42 42) u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 Z2004 104),Z6740,(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z2966,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,Z5785,Z1076,Z1076⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6820,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,(R Z3017 u106 106)⟩,⟨⟨Z285,(R (R Z4968 u12 12) u76 76),Z285,Z285⟩,⟨(R Z1285 u81 81),Z6054,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2384,(R Z6991 u94 94),Z2384,Z2384⟩,Z3217⟩,⟨⟨(R Z506 u76 76),Z5086,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1452,(R Z6308 u94 94),Z1452,Z1452⟩,⟨(R u20 Z2656 20),Z7459,(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3341⟩,⟨⟨(R u79 Z745 79),Z5463,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1815 u97 97),Z6619,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u127 Z2849 127),Z3619⟩⟩,⟨⟨⟨Z88,(R (R Z4749 u12 12) u76 76),Z88,Z88⟩,⟨(R u88 (R u82 Z1114 82) 88),(R (R Z5848 u42 42) u106 106),(R u88 (R u82 Z1114 82) 88),(R u88 (R u82 Z1114 82) 88)⟩,⟨(R u44 Z2191 44),Z6862,(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3086⟩,⟨⟨(R u79 Z334 79),(R (R Z4991 u12 12) u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1317,Z6092,Z1317,Z1317⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7071 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u15 Z634 15),Z5144,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,Z6426,Z1510,Z1510⟩,⟨(R Z2697 u84 84),Z7620,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3420⟩,⟨⟨(R u15 Z768 15),Z5583,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6694,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u88 Z2892 88),Z3677⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4888 u42 42) u106 106),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u88 Z1210 88),Z5958,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u44 (R (R Z2264 u12 12) u42 42) 44),Z6899,(R u44 (R (R Z2264 u12 12) u42 42) 44),(R u44 (R (R Z2264 u12 12) u42 42) 44)⟩,(R Z3122 u108 108)⟩,⟨⟨(R u88 Z391 88),(R (R Z5017 u12 12) u76 76),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1370,Z6139,Z1370,Z1370⟩,⟨(R u113 Z2531 113),(R Z7120 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3262 127)⟩,⟨⟨Z685,Z5191,Z685,Z685⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6480,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2750,Z7683,Z2750,Z2750⟩,Z3525⟩,⟨⟨(R u20 Z922 20),(R (R Z5691 u42 42) u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u38 (R u34 Z1929 34) 38),Z6722,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,(R u49 Z2932 49),Z3756⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4941 u12 12) u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1235,Z6016,Z1235,Z1235⟩,⟨Z2341,Z6965,Z2341,Z2341⟩,Z3177⟩,⟨⟨(R u65 Z441 65),(R (R Z5045 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1401,Z6246,Z1401,Z1401⟩,⟨(R u49 Z2597 49),Z7330,(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z721 u94 94),Z5376,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u42 42),(R Z6532 u94 94),(R (R u34 (R Z1736 u33 33) 34) u42 42),(R (R u34 (R Z1736 u33 33) 34) u42 42)⟩,⟨Z2801,Z7812,Z2801,Z2801⟩,Z3563⟩,⟨⟨Z1023,Z5744,Z1023,Z1023⟩,⟨(R u104 Z2010 104),Z6775,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R Z2988 u42 42),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1096,(R (R Z5819 u42 42) u106 106),Z1096,Z1096⟩,⟨(R (R Z2105 u33 33) u42 42),(R Z6830 u94 94),(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,(R u127 Z3045 127)⟩,⟨⟨(R Z295 u102 102),(R (R Z4976 u12 12) u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1289,(R Z6060 u94 94),Z1289,Z1289⟩,⟨(R Z2397 u106 106),Z7014,(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R Z3226 u94 94)⟩,⟨⟨(R Z510 u106 106),Z5126,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1495 u94 94),Z6344,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u20 Z2667 20),Z7576,(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3359⟩,⟨⟨(R u79 Z749 79),(R (R Z5514 u42 42) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u34 Z1821 34),Z6627,(R u34 Z1821 34),(R u34 Z1821 34)⟩,Z2859,Z3635⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4767,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1129,Z5853,Z1129,Z1129⟩,⟨Z2229,Z6879,Z2229,Z2229⟩,Z3093⟩,⟨⟨(R u79 Z344 79),(R (R Z5000 u12 12) u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1324,Z6099,Z1324,Z1324⟩,⟨(R u104 Z2495 104),Z7080,(R u104 Z2495 104),(R u104 Z2495 104)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z648 79),(R (R Z5150 u42 42) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1514,Z6443,Z1514,Z1514⟩,⟨(R u49 Z2706 49),Z7630,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3458⟩,⟨⟨(R u79 Z792 79),Z5652,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1879 38),Z6702,(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R u104 Z2899 104),Z3688⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4908 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1217 88),Z5968,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2295,Z6920,Z2295,Z2295⟩,(R u63 Z3128 63)⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R (R (R Z5029 u12 12) u42 42) u76 76) u106 106),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1381,Z6155,Z1381,Z1381⟩,⟨(R u49 Z2543 49),Z7142,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3266 63)⟩,⟨⟨Z691,Z5355,Z691,Z691⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6492,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u38 Z2763 38),(R Z7709 u94 94),(R u38 Z2763 38),(R u38 Z2763 38)⟩,Z3534⟩,⟨⟨Z963,Z5704,Z963,Z963⟩,⟨(R u38 (R u34 Z1941 34) 38),Z6729,(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,(R u113 Z2947 113),Z3762⟩⟩,⟨⟨⟨Z247,(R (R Z4949 u12 12) u76 76),Z247,Z247⟩,⟨(R Z1259 u17 17),Z6023,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2348,(R Z6971 u94 94),Z2348,Z2348⟩,Z3194⟩,⟨⟨(R u65 Z450 65),(R (R Z5052 u12 12) u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u20 Z1409 20),Z6260,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2621 113),(R Z7349 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 Z727 15),Z5393,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1787 u33 33),Z6587,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R Z2805 u102 102),Z7817,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3589⟩,⟨⟨(R Z1048 u17 17),Z5751,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u104 Z2063 104),Z6784,(R u104 Z2063 104),(R u104 Z2063 104)⟩,Z2992,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1059,(R (R Z5769 u42 42) u106 106),Z1059,Z1059⟩,⟨(R u104 Z2074 104),Z6810,(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z3006⟩,⟨⟨(R u38 Z263 38),(R (R (R (R Z4959 u12 12) u42 42) u76 76) u106 106),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1267,Z6038,Z1267,Z1267⟩,⟨(R u38 Z2357 38),Z6980,(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3199⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z5075,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1433,Z6282,Z1433,Z1433⟩,⟨(R u113 Z2633 113),Z7422,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3318⟩,⟨⟨(R u15 Z735 15),Z5414,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1798,Z6596,Z1798,Z1798⟩,(R u63 Z2823 63),Z3598⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R Z4738 u12 12) u76 76),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z5838 u42 42) u106 106),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2125,(R Z6837 u94 94),Z2125,Z2125⟩,(R u127 Z3057 127)⟩,⟨⟨(R u15 Z308 15),(R (R Z4981 u12 12) u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1298,Z6079,Z1298,Z1298⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7034,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z550 79),Z5134,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1503,(R Z6407 u94 94),Z1503,Z1503⟩,⟨Z2684,(R Z7586 u94 94),Z2684,Z2684⟩,Z3395⟩,⟨⟨(R u79 Z754 79),(R (R Z5535 u42 42) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u44 (R u34 Z1833 34) 44),Z6663,(R u44 (R u34 Z1833 34) 44),(R u44 (R u34 Z1833 34) 44)⟩,(R (R Z2883 u24 24) u40 40),Z3644⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4852 u42 42) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1156 88),Z5871,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2240 u108 108),Z6885,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3110⟩,⟨⟨(R Z374 u24 24),(R (R Z5007 u12 12) u76 76),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1337 u94 94),Z6112,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u49 Z2515 49),Z7105,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3255 127)⟩,⟨⟨Z669,Z5171,Z669,Z669⟩,⟨Z1519,Z6458,Z1519,Z1519⟩,⟨(R u113 Z2732 113),(R Z7639 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3467⟩,⟨⟨(R u82 Z908 82),Z5660,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1913,Z6712,Z1913,Z1913⟩,(R u104 (R u88 Z2905 88) 104),Z3725⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R (R Z4914 u12 12) u42 42) u76 76) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1228 88),(R Z5988 u94 94),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2326,Z6933,Z2326,Z2326⟩,(R u127 Z3154 127)⟩,⟨⟨(R u1 Z414 1),(R (R (R (R Z5037 u12 12) u42 42) u76 76) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1390,Z6163,Z1390,Z1390⟩,⟨(R u113 Z2568 113),Z7151,(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u63 Z3271 63)⟩,⟨⟨Z708,Z5363,Z708,Z708⟩,⟨(R Z1628 u24 24),(R Z6519 u94 94),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2775,(R Z7728 u94 94),Z2775,Z2775⟩,Z3542⟩,⟨⟨(R Z969 u81 81),Z5730,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1990,Z6736,Z1990,Z1990⟩,(R u113 Z2958 113),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1072 u81 81),(R (R Z5773 u42 42) u106 106),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6816,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,(R Z3014 u106 106)⟩,⟨⟨Z276,(R (R Z4965 u12 12) u76 76),Z276,Z276⟩,⟨Z1280,Z6044,Z1280,Z1280⟩,⟨(R u38 Z2368 38),(R Z6988 u94 94),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3211⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z5080,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6292,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2645,(R Z7441 u94 94),Z2645,Z2645⟩,Z3325⟩,⟨⟨(R u79 Z742 79),Z5454,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1812 u97 97),Z6615,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u127 Z2841 127),Z3615⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4745 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1108 82),(R (R Z5845 u42 42) u106 106),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z2134 u97 97) u106 106),Z6855,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,Z3068⟩,⟨⟨(R u15 Z320 15),(R (R Z4988 u12 12) u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1307,Z6088,Z1307,Z1307⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7055,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z557 79),Z5138,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1507,Z6418,Z1507,Z1507⟩,⟨Z2694,Z7601,Z2694,Z2694⟩,Z3412⟩,⟨⟨(R u15 Z762 15),(R (R Z5568 u42 42) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z1851 104),Z6672,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u104 Z2888 104),Z3663⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4884 u42 42) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1162 88),Z5954,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u44 Z2250 44),(R Z6890 u94 94),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3119⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5011 u12 12) u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1364,(R Z6128 u94 94),Z1364,Z1364⟩,⟨(R u113 Z2526 113),Z7114,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3259 127)⟩,⟨⟨Z679,(R (R Z5176 u42 42) u106 106),Z679,Z679⟩,⟨Z1525,Z6464,Z1525,Z1525⟩,⟨(R u113 Z2743 113),Z7657,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3517⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z5666,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6718,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,(R u49 Z2920 49),Z3733⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4919 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1232 88),Z5999,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2330,Z6959,Z2330,Z2330⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z5041 u12 12) u42 42) u76 76) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,Z6234,Z1395,Z1395⟩,⟨(R u113 (R u82 Z2574 82) 113),Z7172,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z718 u94 94),Z5370,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u88 Z1649 88),(R Z6527 u94 94),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2794,Z7794,Z2794,Z2794⟩,Z3559⟩,⟨⟨(R u20 Z990 20),(R (R Z5734 u42 42) u106 106),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u104 Z2006 104),Z6742,(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z2976,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1084,Z5787,Z1084,Z1084⟩,⟨Z2095,Z6821,Z2095,Z2095⟩,Z3018⟩,⟨⟨Z287,(R (R (R (R Z4972 u12 12) u42 42) u76 76) u106 106),Z287,Z287⟩,⟨(R Z1286 u81 81),Z6055,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2390,Z7006,Z2390,Z2390⟩,Z3220⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5087,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1470,Z6319,Z1470,Z1470⟩,⟨Z2664,Z7486,Z2664,Z2664⟩,Z3352⟩,⟨⟨(R u79 Z746 79),(R (R Z5466 u42 42) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1817 u97 97),Z6620,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u127 Z2850 127),Z3620⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4754,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u82 Z1115 82) 88),(R (R Z5849 u42 42) u106 106),(R u88 (R u82 Z1115 82) 88),(R u88 (R u82 Z1115 82) 88)⟩,⟨(R u44 Z2193 44),Z6872,(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R u44 Z3087 44)⟩,⟨⟨(R u79 Z340 79),(R (R Z4992 u12 12) u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1318,Z6094,Z1318,Z1318⟩,⟨Z2454,Z7074,Z2454,Z2454⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z645 79),Z5145,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1511,Z6435,Z1511,Z1511⟩,⟨(R Z2698 u84 84),Z7621,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3452⟩,⟨⟨(R u79 Z786 79),Z5597,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,Z6695,Z1871,Z1871⟩,(R u104 (R u88 Z2895 88) 104),Z3680⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4894,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u88 Z1211 88),Z5959,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u44 (R (R Z2265 u12 12) u42 42) 44),Z6900,(R u44 (R (R Z2265 u12 12) u42 42) 44),(R u44 (R (R Z2265 u12 12) u42 42) 44)⟩,(R Z3123 u108 108)⟩,⟨⟨(R u104 Z392 104),(R (R Z5018 u12 12) u76 76),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1371,Z6140,Z1371,Z1371⟩,⟨(R u113 Z2534 113),(R Z7125 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3263 127)⟩,⟨⟨Z688,Z5192,Z688,Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6482,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2753,Z7685,Z2753,Z2753⟩,Z3527⟩,⟨⟨(R u20 Z926 20),(R (R Z5692 u42 42) u106 106),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u38 (R u34 Z1930 34) 38),Z6723,(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,(R u113 Z2940 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R (R Z4945 u12 12) u42 42) u76 76) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1236,Z6018,Z1236,Z1236⟩,⟨Z2344,Z6968,Z2344,Z2344⟩,Z3182⟩,⟨⟨(R u65 Z446 65),(R (R Z5046 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1403 20),Z6248,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2598 49),(R Z7332 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z722 u94 94),Z5378,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1765,Z6571,Z1765,Z1765⟩,⟨(R Z2802 u102 102),Z7813,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3575⟩,⟨⟨Z1025,Z5745,Z1025,Z1025⟩,⟨Z2029,Z6777,Z2029,Z2029⟩,(R Z2989 u42 42),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3885,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z5821 u42 42) u106 106),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R (R Z2107 u33 33) u42 42),(R Z6831 u94 94),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,(R u127 Z3049 127)⟩,⟨⟨(R Z296 u102 102),(R (R Z4977 u12 12) u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1291,Z6067,Z1291,Z1291⟩,⟨(R Z2398 u102 102),Z7015,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R Z3227 u94 94)⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z5127,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1496 u94 94),Z6346,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2668,Z7577,Z2668,Z2668⟩,Z3373⟩,⟨⟨(R u79 Z750 79),Z5515,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u34 Z1822 34),Z6628,(R u34 Z1822 34),(R u34 Z1822 34)⟩,Z2860,Z3637⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4815,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1150 u24 24),Z5863,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2235,Z6880,Z2235,Z2235⟩,Z3099⟩,⟨⟨(R u79 Z346 79),(R (R Z5001 u12 12) u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u82 Z1328 82),Z6100,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R Z2503 u108 108),Z7095,(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z656 79),Z5153,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1515,Z6444,Z1515,Z1515⟩,⟨(R u49 Z2707 49),Z7631,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3460⟩,⟨⟨(R u79 Z793 79),Z5653,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1885,Z6703,Z1885,Z1885⟩,(R u88 Z2900 88),Z3697⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4909 u12 12) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1218 88),Z5978,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2300,(R Z6921 u94 94),Z2300,Z2300⟩,(R u63 Z3140 63)⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z5030 u12 12) u76 76),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1382,Z6156,Z1382,Z1382⟩,⟨(R u49 (R u34 Z2544 34) 49),Z7143,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,(R u63 Z3267 63)⟩,⟨⟨Z695,(R (R Z5356 u42 42) u106 106),Z695,Z695⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6500 u94 94),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u38 Z2767 38),(R Z7710 u94 94),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3536⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z5707,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u38 (R u34 Z1942 34) 38),Z6730,(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,(R u113 Z2952 113),Z3763⟩⟩,⟨⟨⟨Z249,(R (R Z4950 u12 12) u76 76),Z249,Z249⟩,⟨(R Z1260 u17 17),Z6026,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u38 Z2350 38),Z6974,(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3195⟩,⟨⟨(R u65 Z452 65),(R (R Z5053 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1412 20),Z6264,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2622 113),(R Z7351 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z728 15),(R (R Z5399 u42 42) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1788 u33 33),Z6588,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2806,Z7849,Z2806,Z2806⟩,Z3591⟩,⟨⟨Z1051,Z5752,Z1051,Z1051⟩,⟨(R u104 Z2064 104),Z6790,(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z2995,Z3842⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25130 ok25130)
