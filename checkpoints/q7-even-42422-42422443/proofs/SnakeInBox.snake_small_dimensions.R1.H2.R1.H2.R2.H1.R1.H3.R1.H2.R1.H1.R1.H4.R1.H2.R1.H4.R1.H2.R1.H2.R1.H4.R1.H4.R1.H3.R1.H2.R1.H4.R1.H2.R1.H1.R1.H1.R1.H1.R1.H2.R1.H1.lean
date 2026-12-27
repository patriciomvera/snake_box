import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s28990 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293533) (lf 57349) (lf 57349)) (node (lf 1826967) (lf 123159664394326) (lf 1826967) (lf 1826967)) (node (lf 7315431437) (lf 891820484734795844) (lf 7315431437) (lf 7315431437)) (node (lf 7718199347) (lf 8707773011286746021908) (lf 7718199347) (lf 7718199347))) (node (node (lf 2885902347) (lf 119856431841296) (lf 2885902347) (lf 2885902347)) (node (lf 16040452267) (lf 1004418174752014344) (lf 16040452267) (lf 16040452267)) (node (lf 1549304248956272664) (lf 6124949611188743929864) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 1153058410315284712) (lf 801731997163995174) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10134659219) (lf 9298140881439586730008) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 1004410478975811604) (lf 135802102669491) (lf 135802102669491)) (node (lf 942183) (lf 1044909887320457224) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 1044936275599523896) (lf 1958079) (lf 1958079))) (node (node (lf 6789122479188201341064) (lf 1687630) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723839311901) (lf 945847187588923430) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040943787) (lf 7453367388276404027404) (lf 16040943787) (lf 16040943787)) (lf 3260715))) (node (node (node (lf 1409359877) (lf 3178857) (lf 1409359877) (lf 1409359877)) (node (lf 15100813469) (lf 8265123247394833252438) (lf 15100813469) (lf 15100813469)) (node (lf 16175079569) (lf 1098986074036666436) (lf 16175079569) (lf 16175079569)) (node (lf 13724936101522781798452) (lf 1098969576328445988) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 86321394720907) (lf 8043744265628499492880) (lf 86321394720907) (lf 86321394720907)) (node (lf 32439284441139) (lf 76972189581324) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003407790235) (lf 7305577260705321746440) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315707) (lf 8560172046994641551398) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182836931262867980292) (lf 9297969746852769595420) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524279136281) (lf 122606686879780) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315693637) (lf 9003056017858387312648) (lf 7315693637) (lf 7315693637)) (node (lf 17249018097) (lf 8707854095871248138296) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698111123) (lf 138555109113976) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705601592) (lf 891817740988891178) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 138554371817700) (lf 9003074034455920082956) (lf 138554371817700) (lf 138554371817700)) (lf 3522871))) (node (node (node (lf 1105927) (lf 3342709) (lf 1105927) (lf 1105927)) (node (lf 126456052375686) (lf 630578720997998600) (lf 126456052375686) (lf 126456052375686)) (node (lf 1089990970954113170) (lf 1004418179181199434) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2023543) (lf 945857082320945188) (lf 2023543) (lf 2023543))) (node (node (lf 9731956871) (lf 98966247473176) (lf 9731956871) (lf 9731956871)) (node (lf 33538661834773) (lf 891789698409218060) (lf 33538661834773) (lf 33538661834773)) (node (lf 8389369885) (lf 1062924286098178056) (lf 8389369885) (lf 8389369885)) (node (lf 139105067180253) (lf 7231952437086679138354) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12147990677) (lf 8855419025868775440412) (lf 12147990677) (lf 12147990677)) (node (lf 136901614297241) (lf 108858027065380) (lf 136901614297241) (lf 136901614297241)) (node (lf 6912794663) (lf 909804095509135372) (lf 6912794663) (lf 6912794663)) (node (lf 3227913) (lf 1062970465587003452) (lf 3227913) (lf 3227913))) (node (node (lf 86322065875085) (lf 123157382692916) (lf 86322065875085) (lf 86322065875085)) (node (lf 1468229558850871302) (lf 1044932977064927282) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 8855513644349823500462) (lf 9002776801278559600660) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3195205))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1342130966965346314) (lf 860288693024784392) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1761367) (lf 1098993765584724050) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 1062957271447273508) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956873) (lf 8265006119719660945432) (lf 9731956873) (lf 9731956873)) (node (lf 93091568025198314593337364) (lf 1098955282677751820) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778327) (lf 7231925392399170682888) (lf 778327) (lf 778327)) (node (lf 974959) (lf 8117459203021131530290) (lf 974959) (lf 974959))) (node (node (lf 14429905047) (lf 131953475846196) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 134153237332004) (lf 138001260109995) (lf 138001260109995)) (node (lf 136905372803301) (lf 9002812825677532119052) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391773) (lf 8560280150977884684358) (lf 3391773) (lf 3391773))) (node (node (lf 221199) (lf 123158187999296) (lf 221199) (lf 221199)) (node (lf 129207314800843) (lf 1062950674377728056) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177961) (lf 9002839851673342902292) (lf 16175177961) (lf 16175177961)) (lf 3490127)))) (node (node (node (node (lf 155655) (lf 3408225) (lf 155655) (lf 155655)) (node (lf 2214830097) (lf 123159932829786) (lf 2214830097) (lf 2214830097)) (node (lf 43435743043599) (lf 1004413780731969604) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662547) (lf 8707854076080038838292) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476770955) (lf 7896026197850478526480) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 1044940126038065160) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398278219) (lf 7231754255613330292744) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315186360) (lf 828753594928267302) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12013723795) (lf 9150666008041444212760) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1004413777510744084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925349) (lf 8560172030501967134728) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 7453367412465659838520) (lf 8658067553) (lf 8658067553))) (node (node (lf 828750302635278472) (lf 1966192) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11658900736126696718364) (lf 1004423674323501094) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 9224444023324234301610) (lf 9002893890470824935436) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457327))) (node (node (node (lf 2483134469) (lf 3375473) (lf 2483134469) (lf 2483134469)) (node (lf 12953329809) (lf 8855446079352376918102) (lf 12953329809) (lf 12953329809)) (node (lf 131956429406352) (lf 1004413780866187334) (lf 131956429406352) (lf 131956429406352)) (node (lf 16980549875) (lf 882803388063301668) (lf 16980549875) (lf 16980549875))) (node (node (lf 79174300680324) (lf 8855419019271705673744) (lf 79174300680324) (lf 79174300680324)) (node (lf 133603213631667) (lf 1004393985764278284) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029609626) (lf 8707529810309797806088) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 8707773021182350671910) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268876947) (lf 8265006121918684200988) (lf 10268876947) (lf 10268876947)) (node (lf 3825639449) (lf 97862910623780) (lf 3825639449) (lf 3825639449)) (node (lf 6778560549) (lf 6789068428839538032652) (lf 6778560549) (lf 6778560549)) (node (lf 17248952513) (lf 9003074058645175894072) (lf 17248952513) (lf 17248952513))) (node (node (lf 8043618171440365453450) (lf 123156980039726) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526433) (lf 1062972119015325738) (lf 12953526433) (lf 12953526433)) (node (lf 7584210991) (lf 882786895388770324) (lf 7584210991) (lf 7584210991)) (lf 3522875))) (node (node (node (lf 4764917767) (lf 3424633) (lf 4764917767) (lf 4764917767)) (node (lf 7046750245) (lf 666607518017028104) (lf 7046750245) (lf 7046750245)) (node (lf 16443400389) (lf 1044946171204460618) (lf 16443400389) (lf 16443400389)) (node (lf 7986896951) (lf 1098979471933243428) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892706443) (lf 123155503644696) (lf 13892706443) (lf 13892706443)) (node (lf 64324987412501) (lf 945860934504169484) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709890977949) (lf 7231871349203642138632) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345131228) (lf 909824986230259762) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3691192343) (lf 100067235512366) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184537) (lf 122609103093796) (lf 136902151184537) (lf 136902151184537)) (node (lf 15638257831) (lf 1062926485121433612) (lf 15638257831) (lf 15638257831)) (node (lf 3375377) (lf 1099008059235991612) (lf 3375377) (lf 3375377))) (node (node (lf 121506840682645) (lf 9298140896832749518900) (lf 121506840682645) (lf 121506840682645)) (node (lf 118211393151111) (lf 122607895019576) (lf 118211393151111) (lf 118211393151111)) (node (lf 13577380161132323242088) (lf 7453286327881157722132) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3162439))) (node (node (node (lf 84122371432583) (lf 7084234350616960499728) (lf 84122371432583) (lf 84122371432583)) (node (lf 102266259726474) (lf 122604673794056) (lf 102266259726474) (lf 102266259726474)) (node (lf 135804116164807) (lf 1062972122370768988) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121131113) (lf 990902974870536228) (lf 8121131113) (lf 8121131113))) (node (node (lf 10805715085) (lf 119856968712216) (lf 10805715085) (lf 10805715085)) (node (lf 134702591025301) (lf 122605478903828) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827031) (lf 9002812823478508863496) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 8117477217419641045042) (lf 2105591) (lf 2105591))) (node (node (lf 31337759285257) (lf 105565330604086) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998078634) (lf 860285396503117862) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 136355080093924) (lf 7453313345080875483148) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408159) (lf 8707908148962381332554) (lf 3408159) (lf 3408159))) (node (node (lf 86441664369572614215221262) (lf 8265105220901695832128) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 119860593516682) (lf 107764957872188) (lf 119860593516682) (lf 119860593516682)) (node (lf 17248952553) (lf 945837291111677972) (lf 17248952553) (lf 17248952553)) (lf 3227987)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 4362346521) (lf 138553498501216) (lf 4362346521) (lf 4362346521)) (node (lf 13893197967) (lf 990899676537126980) (lf 13893197967) (lf 13893197967)) (node (lf 16846315731) (lf 801731996492808228) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476885643) (lf 9150449830861283524624) (lf 11476885643) (lf 11476885643)) (node (lf 16174817425) (lf 1062972116733624328) (lf 16174817425) (lf 16174817425)) (node (lf 104576584825608357357961242) (lf 8707493781512778776584) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 8707691956389057855526) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161436819) (lf 1277980) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 1004423673115541524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 9002902895471056437256) (lf 1990891) (lf 1990891)) (node (lf 8658034753) (lf 8707746009480191049784) (lf 8658034753) (lf 8658034753))) (node (node (lf 3959644179) (lf 119861129461846) (lf 3959644179) (lf 3959644179)) (node (lf 516151) (lf 1062940778773078054) (lf 516151) (lf 516151)) (node (lf 8389533805) (lf 8707773006888699510796) (lf 8389533805) (lf 8389533805)) (lf 3277107))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 9298276025712291807322) (lf 1368103) (lf 1368103)) (node (lf 1522279352254513235) (lf 1004423676470984774) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 139104933028021) (lf 990889780730806308) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3154255887) (lf 85772107743256) (lf 3154255887) (lf 3154255887)) (node (lf 1089973376486105234) (lf 860288693293219852) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 68725987057755) (lf 801715503818375176) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329235005) (lf 7231925411090868355114) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86321931657349) (lf 119857237147676) (lf 86321931657349) (lf 86321931657349)) (node (lf 8120705081) (lf 122607894986788) (lf 8120705081) (lf 8120705081)) (node (lf 16443613413) (lf 8559955859918876213260) (lf 16443613413) (lf 16443613413)) (node (lf 3195139) (lf 1062957271447273532) (lf 3195139) (lf 3195139))) (node (node (lf 33537319477269) (lf 9150593962542034059310) (lf 33537319477269) (lf 33537319477269)) (node (lf 178127595151364) (lf 882803389875388466) (lf 178127595151364) (lf 178127595151364)) (node (lf 16175194343) (lf 1098959680723779604) (lf 16175194343) (lf 16175194343)) (lf 3375425))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (node (lf 3825508361) (lf 122604673597448) (lf 3825508361) (lf 3825508361)) (node (lf 14832672917) (lf 1098989367538212938) (lf 14832672917) (lf 14832672917)) (node (lf 16712130791) (lf 115454224334884) (lf 16712130791) (lf 16712130791))) (node (node (lf 7600842263877932630150) (lf 8264925054926368129048) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638464533) (lf 1004423672578670604) (lf 31339638464533) (lf 31339638464533)) (node (lf 16980386013) (lf 9002758780282980319240) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054703836) (lf 7305793456577180106802) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10268893331) (lf 123156980039726) (lf 10268893331) (lf 10268893331)) (node (lf 1116998273120780440) (lf 120959097602084) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16577781927) (lf 7231871351402665394188) (lf 16577781927) (lf 16577781927)) (node (lf 3490065) (lf 9002920942854914785348) (lf 3490065) (lf 3490065))) (node (node (lf 8117288054694580748428) (lf 123157516910646) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 126457663250566) (lf 891813887665029176) (lf 126457663250566) (lf 126457663250566)) (node (lf 1657395039200706664) (lf 8707664924895688933396) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3293511))) (node (node (node (lf 79174032212100) (lf 8264825971336519286800) (lf 79174032212100) (lf 79174032212100)) (node (lf 1053944579064422538) (lf 891817738707189768) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1108007568553853078) (lf 1062977062656868447) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950943288) (lf 1044950569250865188) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1319057) (lf 138548666662936) (lf 1319057) (lf 1319057)) (node (lf 134152768102548) (lf 1004396185324437524) (lf 134152768102548) (lf 134152768102548)) (node (lf 6510321697) (lf 8560117987306438590472) (lf 6510321697) (lf 6510321697)) (node (lf 2056439) (lf 8560235103986494619698) (lf 2056439) (lf 2056439))) (node (node (lf 84626873552489231146975240) (lf 136351656640566) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35738222026805) (lf 105014501015590) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315742795) (lf 8707691942095406694412) (lf 7315742795) (lf 7315742795)) (node (lf 3178789) (lf 8707908153360427843666) (lf 3178789) (lf 3178789))) (node (node (lf 1564833) (lf 9298167925027583557696) (lf 1564833) (lf 1564833)) (node (lf 6241738821) (lf 122608834625596) (lf 6241738821) (lf 6241738821)) (node (lf 7986913395) (lf 1098959680723976212) (lf 7986913395) (lf 7986913395)) (lf 3178841)))) (node (node (node (node (lf 1204363) (lf 3228003) (lf 1204363) (lf 1204363)) (node (lf 6510092321) (lf 8855401038958056620110) (lf 6510092321) (lf 6510092321)) (node (lf 8781650092016033906830) (lf 1044957722250641476) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867061) (lf 909818389160312868) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1155085) (lf 123154966773776) (lf 1155085) (lf 1155085)) (node (lf 131954281660560) (lf 860268902083624972) (lf 131954281660560) (lf 131954281660560)) (node (lf 138003542139083) (lf 6567707497755597504520) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 1044926379994873894) (lf 16980599019) (lf 16980599019))) (node (node (lf 83417800140907063963435012) (lf 138548935098396) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362543159) (lf 1062972117538930708) (lf 4362543159) (lf 4362543159)) (node (lf 7852597349) (lf 9002920909869565952008) (lf 7852597349) (lf 7852597349)) (node (lf 17249050873) (lf 8707773031077955321912) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361547) (lf 131956428636256) (lf 10537361547) (lf 10537361547)) (node (lf 1564855) (lf 1099000915765919782) (lf 1564855) (lf 1564855)) (node (lf 1135039063399416036) (lf 8707854071681992327180) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3359031))) (node (node (node (lf 10000375941) (lf 3178869) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 122606687084582) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698602707) (lf 1062972120894373958) (lf 14698602707) (lf 14698602707)) (node (lf 139104664461493) (lf 101159096746020) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3154239495) (lf 8043483061248158040088) (lf 3154239495) (lf 3154239495)) (node (lf 31339638579237) (lf 122604942229516) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725718605853) (lf 891787497707962376) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 8707746001783609655338) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10268876933) (lf 138548935098396) (lf 10268876933) (lf 10268876933)) (node (lf 101717107974297) (lf 107764957872164) (lf 101717107974297) (lf 101717107974297)) (node (lf 1892455) (lf 801717702841630732) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 1062960569982206012) (lf 3326211) (lf 3326211))) (node (node (lf 51131384569869) (lf 8265006135112823734324) (lf 51131384569869) (lf 51131384569869)) (node (lf 47834057990151) (lf 945860937054306354) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943791) (lf 7231871355800711905300) (lf 16040943791) (lf 16040943791)) (lf 3506497))) (node (node (node (lf 13355835527) (lf 3539325) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 860280996443275272) (lf 1400875) (lf 1400875)) (node (lf 120960373522580) (lf 1044950575089516626) (lf 120960373522580) (lf 120960373522580)) (node (lf 16577880247) (lf 134148203708452) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224996691971784712) (lf 7084369463003828371480) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64325524299813) (lf 1044957718492545036) (lf 64325524299813) (lf 64325524299813)) (node (lf 1135030266232520860) (lf 8560054936911655288840) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056863) (lf 8560172053591711318066) (lf 1056863) (lf 1056863))) (node (node (lf 12282159251) (lf 1474612) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665770) (lf 127550328922148) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7584161895) (lf 8707610877302113878028) (lf 7584161895) (lf 7584161895)) (node (lf 3277077) (lf 8707908145663846449220) (lf 3277077) (lf 3277077))) (node (node (lf 990879889489035404) (lf 138550948364346) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 6107553867) (lf 1004418177973239864) (lf 6107553867) (lf 6107553867)) (node (lf 16175194345) (lf 7453313349478921994260) (lf 16175194345) (lf 16175194345)) (lf 3244363))) (node (node (node (lf 1138699) (lf 98965710602256) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852390) (lf 909801897895477256) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8120885273) (lf 1099008059235991647) (lf 8120885273) (lf 8120885273)) (node (lf 141303956283625) (lf 1062977062656868388) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3422724115) (lf 8265105198911463276568) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 1004403881905946644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1153045214564941984) (lf 891787497708158984) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023663) (lf 9003056040948131495986) (lf 2023663) (lf 2023663))) (node (node (lf 88520954912905) (lf 1572928) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723570860085) (lf 1004410480183771174) (lf 68723570860085) (lf 68723570860085)) (node (lf 16846266603) (lf 990868890009960460) (lf 16846266603) (lf 16846266603)) (node (lf 3309861) (lf 9003074085033454960744) (lf 3309861) (lf 3309861))) (node (node (lf 1564827) (lf 123159127523406) (lf 1564827) (lf 1564827)) (node (lf 6241738765) (lf 122609640030268) (lf 6241738765) (lf 6241738765)) (node (lf 7986896979) (lf 9002893894868871446548) (lf 7986896979) (lf 7986896979)) (lf 3359067))))) (node (node (node (node (node (lf 90117) (lf 3342685) (lf 90117) (lf 90117)) (node (lf 1826959) (lf 131955757547606) (lf 1826959) (lf 1826959)) (node (lf 7315628045) (lf 1004411581708681284) (lf 7315628045) (lf 7315628045)) (node (lf 111830139851395719213236274) (lf 9002920916466635718676) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5033517067) (lf 136349106503696) (lf 5033517067) (lf 5033517067)) (node (lf 11745419407) (lf 990896930509520904) (lf 11745419407) (lf 11745419407)) (node (lf 189124053745688) (lf 6567671468958578475016) (lf 189124053745688) (lf 189124053745688)) (node (lf 9445854497302812360888) (lf 7231925408891845099558) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10403094675) (lf 8855446045267516456984) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 891794096455729172) (lf 101717107859607) (lf 101717107859607)) (node (lf 942187) (lf 1062924286098374664) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 1062950674377441336) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 720660063086346376) (lf 1753174) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 68723570810909) (lf 1004418176765280294) (lf 68723570810909) (lf 68723570810909)) (node (lf 16846250187) (lf 8117450174931155845132) (lf 16846250187) (lf 16846250187)) (lf 3309867))) (node (node (node (lf 2483101701) (lf 3211625) (lf 2483101701) (lf 2483101701)) (node (lf 10805780625) (lf 8855419057754612645974) (lf 10805780625) (lf 10805780625)) (node (lf 16107962574) (lf 1098986069003329604) (lf 16107962574) (lf 16107962574)) (node (lf 13724936103172250566708) (lf 801734195516096548) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 86321394720901) (lf 8265105194513416765456) (lf 86321394720901) (lf 86321394720901)) (node (lf 11289920813158069854226) (lf 122604942032908) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 9224371956933029675210) (lf 7453151213295266594824) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 8707745999584586399782) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182836931263069331460) (lf 100066027552796) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 4362543157) (lf 105014769303588) (lf 4362543157) (lf 4362543157)) (node (lf 7315693605) (lf 9003074032256896827400) (lf 7315693605) (lf 7315693605)) (node (lf 17249018081) (lf 9003002001051137835064) (lf 17249018081) (lf 17249018081))) (node (node (lf 12550627467) (lf 9298023799943902789678) (lf 12550627467) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 1004411579963850794) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 138554573168868) (lf 801722100888141844) (lf 138554573168868) (lf 138554573168868)) (lf 3359035))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981531652230) (lf 1004379691844468744) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832787653) (lf 990902975072010314) (lf 14832787653) (lf 14832787653)) (node (lf 8121147495) (lf 990893079265738788) (lf 8121147495) (lf 8121147495))) (node (node (lf 11745239183) (lf 100065759117336) (lf 11745239183) (lf 11745239183)) (node (lf 64325524299827) (lf 1004411577950584844) (lf 64325524299827) (lf 64325524299827)) (node (lf 12839492374438441861148) (lf 1098953083654012936) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719085) (lf 7748461271151486107698) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12147925125) (lf 9150566931048665137180) (lf 12147925125) (lf 12147925125)) (node (lf 106115288703129) (lf 122608834625572) (lf 106115288703129) (lf 106115288703129)) (node (lf 16040927463) (lf 945832893064970252) (lf 16040927463) (lf 16040927463)) (node (lf 3326217) (lf 1098999263142838332) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230805) (lf 131953475846196) (lf 121506572230805) (lf 121506572230805)) (node (lf 1468229559387742214) (lf 1062972119552196658) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1974385) (lf 801722101559345172) (lf 1974385) (lf 1974385)) (lf 3260741))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 102816082649227) (lf 828737104602660872) (lf 102816082649227) (lf 102816082649227)) (node (lf 5839151175) (lf 1099000918718709842) (lf 5839151175) (lf 5839151175)) (node (lf 2039929) (lf 1098986069003108388) (lf 2039929) (lf 2039929))) (node (node (lf 1187983) (lf 9150449835259330035736) (lf 1187983) (lf 1187983)) (node (lf 101716973740181) (lf 1099000914021089292) (lf 101716973740181) (lf 101716973740181)) (node (lf 778319) (lf 7748434226463977652232) (lf 778319) (lf 778319)) (node (lf 909407) (lf 8560181060790966075442) (lf 909407) (lf 909407))) (node (node (lf 7896026202252887867526) (lf 136351522422836) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001260109979) (lf 134148203995172) (lf 138001260109979) (lf 138001260109979)) (node (lf 1117024664621465828) (lf 828739301277106188) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490077) (lf 8560235117180634153034) (lf 3490077) (lf 3490077))) (node (node (lf 778267) (lf 136352327729216) (lf 778267) (lf 778267)) (node (lf 120410416439435) (lf 1062972119954849848) (lf 120410416439435) (lf 120410416439435)) (node (lf 17248952557) (lf 882786895388966932) (lf 17248952557) (lf 17248952557)) (lf 3539279)))) (node (node (node (node (lf 155659) (lf 3440993) (lf 155659) (lf 155659)) (node (lf 4362346525) (lf 136354072559706) (lf 4362346525) (lf 4362346525)) (node (lf 12322920488879339945998) (lf 945863686705791044) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662515) (lf 9003001981259928535060) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624254603) (lf 105562780467216) (lf 13624254603) (lf 13624254603)) (node (lf 12953444497) (lf 1044909887320743944) (lf 12953444497) (lf 12953444497)) (node (lf 67626206978123) (lf 7453115184498247565320) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153058410180968632) (lf 7231952430489609371686) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14161207443) (lf 98966515908636) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 945837291984273428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990885) (lf 8707745983091911983112) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 7748515317645549535288) (lf 8658067521) (lf 8658067521))) (node (node (lf 828750302635262088) (lf 2031736) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1564735) (lf 1044940128051331110) (lf 1564735) (lf 1564735)) (node (lf 1941613) (lf 8560181039900245147660) (lf 1941613) (lf 1941613)) (lf 3506479))) (node (node (node (lf 4630618117) (lf 3408241) (lf 4630618117) (lf 4630618117)) (node (lf 15100813457) (lf 9298167937122211463254) (lf 15100813457) (lf 15100813457)) (node (lf 16107962512) (lf 945864779774967878) (lf 16107962512) (lf 16107962512)) (node (lf 16443662517) (lf 891810587452260388) (lf 16443662517) (lf 16443662517))) (node (node (lf 85771571798154) (lf 9150566924451595370512) (lf 85771571798154) (lf 85771571798154)) (node (lf 837769598330101906) (lf 765688908842614796) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 9224371956382669815962) (lf 9002677715489687502856) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 8560280133385698639910) (lf 2072701) (lf 2072701))) (node (node (lf 99516339626131) (lf 9298023790048298139676) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639541) (lf 122607492284452) (lf 8120639541) (lf 8120639541)) (node (lf 15906709733) (lf 666609714691473420) (lf 15906709733) (lf 15906709733)) (node (lf 17248821441) (lf 909834881834975292) (lf 17248821441) (lf 17248821441))) (node (node (lf 1286173) (lf 136351119769646) (lf 1286173) (lf 1286173)) (node (lf 17248559289) (lf 122607492366386) (lf 17248559289) (lf 17248559289)) (node (lf 7449927727) (lf 891794094777729044) (lf 7449927727) (lf 7449927727)) (lf 3178813))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (node (lf 3825524745) (lf 1004384089891045384) (lf 3825524745) (lf 3825524745)) (node (lf 14161584277) (lf 1044957722653294666) (lf 14161584277) (lf 14161584277)) (node (lf 7986798679) (lf 107756703416356) (lf 7986798679) (lf 7986798679))) (node (node (lf 11745222791) (lf 136349643374616) (lf 11745222791) (lf 11745222791)) (node (lf 33538930286629) (lf 945832893937762316) (lf 33538930286629) (lf 33538930286629)) (node (lf 16980353243) (lf 8117315064743311228936) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606975724) (lf 990889780730888242) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5838675991) (lf 102266258800686) (lf 5838675991) (lf 5838675991)) (node (lf 864792845495992472) (lf 115461539381284) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16040911047) (lf 6567788564747913576460) (lf 16040911047) (lf 16040911047)) (node (lf 3408145) (lf 8117477227315245695044) (lf 3408145) (lf 3408145))) (node (node (lf 121506840682637) (lf 9298167918430513791028) (lf 121506840682637) (lf 121506840682637)) (node (lf 127007486173319) (lf 882810542673657912) (lf 127007486173319) (lf 127007486173319)) (node (lf 1657386792662171752) (lf 7748434233061047418900) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3211591))) (node (node (node (lf 84122371432581) (lf 83572547584016) (lf 84122371432581) (lf 84122371432581)) (node (lf 128655344124075) (lf 882810539452432392) (lf 128655344124075) (lf 128655344124075)) (node (lf 1108007568553951430) (lf 1098999263142862940) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131065) (lf 1044946171204288548) (lf 8121131065) (lf 8121131065))) (node (node (lf 10805715085) (lf 123155503644696) (lf 10805715085) (lf 10805715085)) (node (lf 101167217918100) (lf 860278798225293332) (lf 101167217918100) (lf 101167217918100)) (node (lf 1827023) (lf 828737102253850632) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 8560199075189475590194) (lf 2105583) (lf 2105583))) (node (node (lf 1677893641) (lf 1490998) (lf 1677893641) (lf 1677893641)) (node (lf 1126004372998078618) (lf 1004400584578973734) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136355549880550) (lf 7748461250260765179916) (lf 136355549880550) (lf 136355549880550)) (node (lf 3473695) (lf 9003056054142271029322) (lf 3473695) (lf 3473695))) (node (node (lf 1319067) (lf 9150548936441364922432) (lf 1319067) (lf 1319067)) (node (lf 128656686538890) (lf 107758515421244) (lf 128656686538890) (lf 128656686538890)) (node (lf 1974505) (lf 990873288056471572) (lf 1974505) (lf 1974505)) (lf 3277139)))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (node (lf 6509830169) (lf 136355548954736) (lf 6509830169) (lf 6509830169)) (node (lf 16040714439) (lf 1004423676336767044) (lf 16040714439) (lf 16040714439)) (node (lf 16846315699) (lf 828753594659684388) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624369291) (lf 113259361976336) (lf 13624369291) (lf 13624369291)) (node (lf 12886327440) (lf 1098983321566609416) (lf 12886327440) (lf 12886327440)) (node (lf 104576584825608357357895706) (lf 666607514057605128) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255332411) (lf 9002839861568947552294) (lf 8255332411) (lf 8255332411))) (node (node (lf 7748434236364146507923) (lf 119857237147676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 1044940126843371540) (lf 1515577) (lf 1515577)) (node (lf 133056612319460) (lf 7748542312855034740744) (lf 133056612319460) (lf 133056612319460)) (node (lf 8657969249) (lf 7748542339243313807416) (lf 8657969249) (lf 8657969249))) (node (node (lf 3959644171) (lf 123159932829786) (lf 3959644171) (lf 3959644171)) (node (lf 516143) (lf 1062972118746890278) (lf 516143) (lf 516143)) (node (lf 13429788193594314408036) (lf 9002920912068589207564) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309875))) (node (node (node (lf 9463472261) (lf 3506545) (lf 9463472261) (lf 9463472261)) (node (lf 3691372583) (lf 9150666047623862812768) (lf 3691372583) (lf 3691372583)) (node (lf 1522266157846519826) (lf 1044943972181205062) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 16712114405) (lf 1044932977064558628) (lf 16712114405) (lf 16712114405))) (node (node (lf 5301739535) (lf 7084252369413516525592) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376620322962) (lf 828739303625916428) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 53332555816989) (lf 828737101985251336) (lf 53332555816989) (lf 53332555816989)) (node (lf 68726792364093) (lf 9002812842170206535722) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 99516339658901) (lf 123155772080156) (lf 99516339658901) (lf 99516339658901)) (node (lf 66524816023577) (lf 12818284580) (lf 66524816023577) (lf 66524816023577)) (node (lf 15906676933) (lf 8707529812508821061644) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 1098986069003108412) (lf 3219847) (lf 3219847))) (node (node (lf 33537050976269) (lf 102266661453876) (lf 33537050976269) (lf 33537050976269)) (node (lf 15369543813) (lf 1004410480989077554) (lf 15369543813) (lf 15369543813)) (node (lf 16175194319) (lf 6567788569145960087572) (lf 16175194319) (lf 16175194319)) (lf 3408193))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 7046897701) (lf 860278797419986952) (lf 7046897701) (lf 7046897701)) (node (lf 16443482261) (lf 1099000918181838922) (lf 16443482261) (lf 16443482261)) (node (lf 16712130775) (lf 120952453562404) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187857) (lf 9150368770466037219352) (lf 1187857) (lf 1187857)) (node (lf 64325255864357) (lf 1044912086343737356) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101304989) (lf 765686707470549000) (lf 15101304989) (lf 15101304989)) (node (lf 1153060609204256988) (lf 7453367409167124955186) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10268893319) (lf 100067638165556) (lf 10268893319) (lf 10268893319)) (node (lf 1116998273120764056) (lf 120952655151140) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 15503777959) (lf 7453232280287582666764) (lf 15503777959) (lf 15503777959)) (node (lf 3522833) (lf 8560235113882099269700) (lf 3522833) (lf 3522833))) (node (node (lf 990879889489084564) (lf 136351656640566) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 126458200121478) (lf 1004411580903374904) (lf 126458200121478) (lf 126458200121478)) (node (lf 132507192107241) (lf 9002812830075578630164) (lf 132507192107241) (lf 132507192107241)) (lf 3342663))) (node (node (node (lf 83572078723204) (lf 9150269686876188377104) (lf 83572078723204) (lf 83572078723204)) (node (lf 1433647) (lf 891787499385962504) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 1062977070374420584) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554793) (lf 1044956066809085988) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1204243) (lf 7896134288639582126104) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 801722103908155412) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450695200) (lf 8707691939896383438856) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056431) (lf 9002956961756329164850) (lf 2056431) (lf 2056431))) (node (node (lf 84122774184073) (lf 105565599039546) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738222026781) (lf 122606687060006) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315742763) (lf 9002839847275296391180) (lf 7315742763) (lf 7315742763)) (node (lf 3195173) (lf 9003056058540317540434) (lf 3195173) (lf 3195173))) (node (node (lf 1826977) (lf 9298276011418640646208) (lf 1826977) (lf 1826977)) (node (lf 7315480645) (lf 111057050353724) (lf 7315480645) (lf 7315480645)) (node (lf 8255348851) (lf 7453367392674450538516) (lf 8255348851) (lf 8255348851)) (lf 3211609)))) (node (node (node (node (lf 80273610948740) (lf 3260771) (lf 80273610948740) (lf 80273610948740)) (node (lf 10805813401) (lf 9150548944137946316878) (lf 10805813401) (lf 10805813401)) (node (lf 16175079631) (lf 1062957277017636932) (lf 16175079631) (lf 16175079631)) (node (lf 13724936103172250681444) (lf 990883183660941348) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1946263563) (lf 136349106503696) (lf 1946263563) (lf 1946263563)) (node (lf 131954281660560) (lf 666609717040283660) (lf 131954281660560) (lf 131954281660560)) (node (lf 121510733373595) (lf 6789068426640514777096) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599003) (lf 1062940778772791334) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182728842672787832836) (lf 98966515908636) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524816023607) (lf 1098983322371915796) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047258181) (lf 8560235080896750436360) (lf 7047258181) (lf 7047258181)) (node (lf 17249050865) (lf 8117513249515194957880) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550643867) (lf 136354475212896) (lf 12550643867) (lf 12550643867)) (node (lf 1564847) (lf 882810541734133802) (lf 1564847) (lf 1564847)) (node (lf 1135039063399416036) (lf 9003001976861882023948) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3424567))) (node (node (node (lf 13221601413) (lf 3228021) (lf 13221601413) (lf 13221601413)) (node (lf 100067236438150) (lf 105014501302310) (lf 100067236438150) (lf 100067236438150)) (node (lf 16309215443) (lf 1098987168514957382) (lf 16309215443) (lf 16309215443)) (node (lf 16980549813) (lf 882806686598234148) (lf 16980549813) (lf 16980549813))) (node (node (lf 5301723143) (lf 8264843990133075312664) (lf 5301723143) (lf 5301723143)) (node (lf 31339638579221) (lf 882810539720867852) (lf 31339638579221) (lf 31339638579221)) (node (lf 8389402717) (lf 909801896485879816) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792886373586534460) (lf 8560280135584721895466) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12147957909) (lf 7896134290838605381660) (lf 12147957909) (lf 12147957909)) (node (lf 136901614297269) (lf 107758515421220) (lf 136901614297269) (lf 136901614297269)) (node (lf 7449944167) (lf 828739301008506892) (lf 7449944167) (lf 7449944167)) (node (lf 3457287) (lf 1098989367538040892) (lf 3457287) (lf 3457287))) (node (node (lf 85837127537679366701088780) (lf 9298023803242437673012) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 56630687883271) (lf 1004418177570586674) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040911055) (lf 7453232284685629177876) (lf 16040911055) (lf 16040911055)) (lf 3522881))) (node (node (node (lf 11208417415) (lf 3359103) (lf 11208417415) (lf 11208417415)) (node (lf 1342104577880973322) (lf 860285394489851912) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 134155184259220) (lf 1044950569250971730) (lf 134155184259220) (lf 134155184259220)) (node (lf 16577781975) (lf 909834881834975268) (lf 16577781975) (lf 16577781975))) (node (node (lf 1224996691971768328) (lf 9150404799263056248856) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64325524299797) (lf 1062926485121916940) (lf 64325524299797) (lf 64325524299797)) (node (lf 1826911) (lf 8707628889501600137224) (lf 1826911) (lf 1826911)) (node (lf 1007735) (lf 8707746006181656166450) (lf 1007735) (lf 1007735))) (node (node (lf 14429642899) (lf 113261777895476) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 129755190755364) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8121098345) (lf 801717703512834060) (lf 8121098345) (lf 8121098345)) (node (lf 3293461) (lf 9003056050843736145988) (lf 3293461) (lf 3293461))) (node (node (lf 270351) (lf 113262583201856) (lf 270351) (lf 270351)) (node (lf 7181393995) (lf 1004423675531460664) (lf 7181393995) (lf 7181393995)) (node (lf 16175194345) (lf 8117396136133673811988) (lf 16175194345) (lf 16175194345)) (lf 3260747))) (node (node (node (lf 2885787659) (lf 105562780467216) (lf 2885787659) (lf 2885787659)) (node (lf 11142328850567594819598) (lf 1004413776705437704) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8120967193) (lf 1099008066416705644) (lf 8120967193) (lf 8120967193)) (node (lf 141303956283577) (lf 1099005860212703268) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5570207763) (lf 8855401009271242670104) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 122605479100436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 843877) (lf 909801896486076424) (lf 843877) (lf 843877)) (node (lf 2023647) (lf 9003074055346641010738) (lf 2023647) (lf 2023647))) (node (node (lf 101715631349909) (lf 123158187999296) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723570860061) (lf 1004411579695415334) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906726091) (lf 1044912086343712780) (lf 15906726091) (lf 15906726091)) (lf 3326245)) (node (node (lf 1826971) (lf 136353267253326) (lf 1826971) (lf 1826971)) (node (lf 7315480589) (lf 127550328922172) (lf 7315480589) (lf 7315480589)) (node (lf 7986896947) (lf 8560181044298291658772) (lf 7986896947) (lf 7986896947)) (lf 3391835))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 8191210140627507527822) (lf 136353804124246) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1695823) (lf 909834889686761540) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 8560235087493820203028) (lf 16577896691) (lf 16577896691))) (node (node (lf 9597722763) (lf 138548129792016) (lf 9597722763) (lf 9597722763)) (node (lf 16040452263) (lf 990866691188293640) (lf 16040452263) (lf 16040452263)) (node (lf 189124053827608) (lf 6789032397843495747592) (lf 189124053827608) (lf 189124053827608)) (node (lf 1153058410315284664) (lf 8707664934791293583398) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013707411) (lf 9150593950447406153752) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 1004411578487455764) (lf 135802102669479) (lf 135802102669479)) (node (lf 1594336947366314084) (lf 1098953083654209544) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 8658067577) (lf 1098979471933276216) (lf 8658067577) (lf 8658067577))) (node (node (lf 828750302635278484) (lf 1785946) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11658630518499585720348) (lf 990896932522786854) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16846250155) (lf 8560172032700990390284) (lf 16846250155) (lf 16846250155)) (lf 3326251))) (node (node (node (lf 4630585349) (lf 3244397) (lf 4630585349) (lf 4630585349)) (node (lf 12953329817) (lf 9150566962934502342742) (lf 12953329817) (lf 12953329817)) (node (lf 15034073232) (lf 1099000917779185732) (lf 15034073232) (lf 15034073232)) (node (lf 139104933028083) (lf 828760191729549348) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 702640716170477700) (lf 9150548910053085855760) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11289920815357093109778) (lf 860278797688422412) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 8191345281055680184474) (lf 8117233999950018412552) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 9002893904764476096550) (lf 16846250171) (lf 16846250171))) (node (node (lf 86321931657363) (lf 102265050841116) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953542169) (lf 122606955348004) (lf 35737953542169) (lf 35737953542169)) (node (lf 7852564549) (lf 666609713080860684) (lf 7852564549) (lf 7852564549)) (node (lf 17249018049) (lf 8707908139066776682552) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698111115) (lf 113261375242286) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 1004423674591936554) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1957999) (lf 828743699055018004) (lf 1957999) (lf 1957999)) (lf 3391803))) (node (node (node (lf 4764803079) (lf 3375481) (lf 4764803079) (lf 4764803079)) (node (lf 3825524773) (lf 666607515869544456) (lf 3825524773) (lf 3825524773)) (node (lf 16443482323) (lf 1004423676739420234) (lf 16443482323) (lf 16443482323)) (node (lf 8121147447) (lf 1044936275599491108) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892722831) (lf 105563317338136) (lf 13892722831) (lf 13892722831)) (node (lf 29140480991253) (lf 909804096918732812) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101305051) (lf 6789149491433807593480) (lf 15101305051) (lf 15101305051)) (node (lf 141304224653533) (lf 9002839868166017318962) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6641530511650192507012) (lf 9298167905236374257692) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 136902151184565) (lf 111063492804644) (lf 136902151184565) (lf 136902151184565)) (node (lf 16577798375) (lf 990868890009763852) (lf 16577798375) (lf 16577798375)) (node (lf 3178765) (lf 1062977062656868412) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230797) (lf 138550545711156) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736550504854511622) (lf 1098983324385181746) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 62129856946281) (lf 7231925398996240449556) (lf 62129856946281) (lf 62129856946281)) (lf 3293509))) (node (node (node (lf 1677860873) (lf 3539327) (lf 1677860873) (lf 1677860873)) (node (lf 129205167055019) (lf 74771019038728) (lf 129205167055019) (lf 129205167055019)) (node (lf 7986667591) (lf 1044956066809110620) (lf 7986667591) (lf 7986667591)) (node (lf 8121147497) (lf 1044943972181000228) (lf 8121147497) (lf 8121147497))) (node (node (lf 9731940489) (lf 113259898847256) (lf 9731940489) (lf 9731940489)) (node (lf 134702591025331) (lf 105013292859412) (lf 134702591025331) (lf 134702591025331)) (node (lf 1843423) (lf 8117369107938839773192) (lf 1843423) (lf 1843423)) (node (lf 115457138689183988937637950) (lf 9002902918560800620594) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1253401) (lf 138550545711156) (lf 1253401) (lf 1253401)) (node (lf 138001260044443) (lf 134155384815652) (lf 138001260044443) (lf 138001260044443)) (node (lf 1117024664621465828) (lf 7231952416195958210572) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522845) (lf 8560280153176907939914) (lf 3522845) (lf 3522845))) (node (node (lf 188431) (lf 138551351017536) (lf 188431) (lf 188431)) (node (lf 129206509461643) (lf 1098979471933562936) (lf 129206509461643) (lf 129206509461643)) (node (lf 17248952557) (lf 891794094777925652) (lf 17248952557) (lf 17248952557)) (lf 3162451)))) (node (node (node (node (lf 1161938600137375748) (lf 3473761) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 6509830173) (lf 131956428636256) (lf 6509830173) (lf 6509830173)) (node (lf 13893198023) (lf 945863680263340100) (lf 13893198023) (lf 13893198023)) (node (lf 16577880275) (lf 9003056024455457079316) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476787339) (lf 7896071233846752313360) (lf 11476787339) (lf 11476787339)) (node (lf 16174817455) (lf 1062954524547579912) (lf 16174817455) (lf 16174817455)) (node (lf 51133398212635) (lf 8117197971152999383048) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056315) (lf 8117396146029278461990) (lf 2056315) (lf 2056315))) (node (node (lf 12013756563) (lf 102265050841116) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 1004418175557320724) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925351) (lf 9002893888271801679880) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 8117450199120411656248) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959660571) (lf 2064508) (lf 3959660571) (lf 3959660571)) (node (lf 532543) (lf 1044926379995160614) (lf 532543) (lf 532543)) (node (lf 68727060930667) (lf 8117477196528920117260) (lf 68727060930667) (lf 68727060930667)) (lf 3162419))) (node (node (node (lf 2483200005) (lf 3441009) (lf 2483200005) (lf 2483200005)) (node (lf 15101075617) (lf 9150666042126304673878) (lf 15101075617) (lf 15101075617)) (node (lf 1728595) (lf 1004418178912763974) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 909824986230177828) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 85771370446980) (lf 9298140877041540218896) (lf 85771370446980) (lf 85771370446980)) (node (lf 1089973376620331187) (lf 801717705861644300) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1810525) (lf 747672307484622856) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 8707908129171172032550) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537312403) (lf 113260167282716) (lf 10537312403) (lf 10537312403)) (node (lf 66524279119897) (lf 105015708942372) (lf 66524279119897) (lf 66524279119897)) (node (lf 16443580645) (lf 7231790286609372577804) (lf 16443580645) (lf 16443580645)) (node (lf 3162371) (lf 990899676335603772) (lf 3162371) (lf 3162371))) (node (node (lf 51129237069845) (lf 8265105211006091182126) (lf 51129237069845) (lf 51129237069845)) (node (lf 1153027620231119008) (lf 882803388063408178) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449731119) (lf 1044916484390027284) (lf 7449731119) (lf 7449731119)) (lf 3277117))) (node (node (node (lf 79187223900077411688054791) (lf 3187075) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 7046897703) (lf 105012487553032) (lf 7046897703) (lf 7046897703)) (node (lf 16443400341) (lf 1062960569982378058) (lf 16443400341) (lf 16443400341)) (node (lf 7986667575) (lf 108856349261860) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706439) (lf 138548666662936) (lf 13892706439) (lf 13892706439)) (node (lf 33538930286613) (lf 1004418175020449804) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832853149) (lf 8560036922513145774088) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609606975708) (lf 1044932977064640562) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5838659591) (lf 1425454) (lf 5838659591) (lf 5838659591)) (node (lf 1116998273120780468) (lf 115455096930340) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16040911015) (lf 6789149493632830849036) (lf 16040911015) (lf 16040911015)) (node (lf 3440913) (lf 8560199085085080240196) (lf 3440913) (lf 3440913))) (node (node (lf 121506572181645) (lf 9150449851752004452406) (lf 121506572181645) (lf 121506572181645)) (node (lf 126458200178887) (lf 882806688410271800) (lf 126458200178887) (lf 126458200178887)) (node (lf 1657395039200723052) (lf 8117369114535909539860) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3227975))) (node (node (node (lf 684626317392527492) (lf 7895891089861657165840) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 128654538793098) (lf 882780300131205128) (lf 128654538793098) (lf 128654538793098)) (node (lf 999917328870719638) (lf 1099000919389798492) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8658034793) (lf 1062960569982205988) (lf 8658034793) (lf 8658034793))) (node (node (lf 1187981) (lf 131951596797976) (lf 1187981) (lf 1187981)) (node (lf 134152768102578) (lf 747678908379611156) (lf 134152768102578) (lf 134152768102578)) (node (lf 1843297) (lf 7231952413996934955016) (lf 1843297) (lf 1843297)) (node (lf 2105567) (lf 9002920932959310135346) (lf 2105567) (lf 2105567))) (node (node (lf 3825410069) (lf 117659958689846) (lf 3825410069) (lf 3825410069)) (node (lf 1126004372998013082) (lf 860288695038050342) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 136355549880548) (lf 8117396131735627300876) (lf 136355549880548) (lf 136355549880548)) (node (lf 3490079) (lf 9003074068540780544074) (lf 3490079) (lf 3490079))) (node (node (lf 1319063) (lf 9298140903429819285568) (lf 1319063) (lf 1319063)) (node (lf 128657491845258) (lf 122608700391484) (lf 128657491845258) (lf 128657491845258)) (node (lf 2105585) (lf 1044916484390223892) (lf 2105585) (lf 2105585)) (lf 3293523)))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 1138823) (lf 1138823)) (node (lf 4362346513) (lf 138555109113976) (lf 4362346513) (lf 4362346513)) (node (lf 13893165199) (lf 1044942878508122180) (lf 13893165199) (lf 13893165199)) (node (lf 16309182643) (lf 91263491948580) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624500363) (lf 117657408552976) (lf 13624500363) (lf 13624500363)) (node (lf 16107700398) (lf 1098953083654496264) (lf 16107700398) (lf 16107700398)) (node (lf 121510733439179) (lf 6124985639985762959368) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255135803) (lf 882796790993616934) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220629) (lf 123155772080156) (lf 1220629) (lf 1220629)) (node (lf 3825655861) (lf 1044916484390510612) (lf 3825655861) (lf 3825655861)) (node (lf 1876069) (lf 8560199052099731406856) (lf 1876069) (lf 1876069)) (node (lf 8657969217) (lf 8117477220718175928376) (lf 8657969217) (lf 8657969217))) (node (node (lf 6107389979) (lf 131956025983066) (lf 6107389979) (lf 6107389979)) (node (lf 1581247) (lf 1098983323579875366) (lf 1581247) (lf 1581247)) (node (lf 139104396091627) (lf 8560235083095773691916) (lf 139104396091627) (lf 139104396091627)) (lf 3326259))) (node (node (node (lf 10000343173) (lf 3539313) (lf 10000343173) (lf 10000343173)) (node (lf 56628003266567) (lf 122604673818632) (lf 56628003266567) (lf 56628003266567)) (node (lf 1522279351986053138) (lf 1062958376529264710) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 16712114357) (lf 1062947375842476068) (lf 16712114357) (lf 16712114357))) (node (node (lf 3154239499) (lf 85772107743256) (lf 3154239499) (lf 3154239499)) (node (lf 1482805) (lf 1004403881369075724) (lf 1482805) (lf 1482805)) (node (lf 8389369947) (lf 74770817515528) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658419772) (lf 7231952432688632627242) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537345173) (lf 131951865233436) (lf 10537345173) (lf 10537345173)) (node (lf 8120639513) (lf 6375833636) (lf 8120639513) (lf 8120639513)) (node (lf 16443547845) (lf 9002677717688710758412) (lf 16443547845) (lf 16443547845)) (node (lf 3285391) (lf 990902974870536252) (lf 3285391) (lf 3285391))) (node (node (lf 51129237020685) (lf 9297996781644673400884) (lf 51129237020685) (lf 51129237020685)) (node (lf 15302434948) (lf 1004411580500721714) (lf 15302434948) (lf 15302434948)) (node (lf 16175194287) (lf 6789149498030877360148) (lf 16175194287) (lf 16175194287)) (lf 3440961))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 7046733833) (lf 747672311309844488) (lf 7046733833) (lf 7046733833)) (node (lf 16443285653) (lf 990907373118521426) (lf 16443285653) (lf 16443285653)) (node (lf 16712130743) (lf 127550328635428) (lf 16712130743) (lf 16712130743))) (node (node (lf 1224988445433233416) (lf 98966247473176) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325255864341) (lf 1044940126306500620) (lf 64325255864341) (lf 64325255864341)) (node (lf 139103322218653) (lf 7231889363602151653384) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056891) (lf 7748515314347014651954) (lf 1056891) (lf 1056891))) (node (node (lf 12282175639) (lf 102266661453876) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 122610311200804) (lf 1531963) (lf 1531963)) (node (lf 9076870068535266164902) (lf 7748380185467472363532) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178773) (lf 8560280149878373056580) (lf 3178773) (lf 3178773))) (node (node (lf 990879889489084556) (lf 105565599039546) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1035945575865442438) (lf 909828286174543928) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16175194349) (lf 828743699323617300) (lf 16175194349) (lf 16175194349)) (lf 3162443))) (node (node (node (lf 83572548509830) (lf 7084252365015470014480) (lf 83572548509830) (lf 83572548509830)) (node (lf 25841409253391) (lf 1004411577682149384) (lf 25841409253391) (lf 25841409253391)) (node (lf 8120967255) (lf 1099005865245966440) (lf 8120967255) (lf 8120967255)) (node (lf 136905775554745) (lf 1062970465587003428) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1543675923) (lf 8043708241229526974488) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 1004400583371014164) (lf 31339772796967) (lf 31339772796967)) (node (lf 17248821469) (lf 9002839845076273135624) (lf 17248821469) (lf 17248821469)) (node (lf 2056415) (lf 8560280139982768406578) (lf 2056415) (lf 2056415))) (node (node (lf 101715094462613) (lf 1523770) (lf 101715094462613) (lf 101715094462613)) (node (lf 68723839311931) (lf 882810541465698342) (lf 68723839311931) (lf 68723839311931)) (node (lf 7181262891) (lf 882782497342455820) (lf 7181262891) (lf 7181262891)) (node (lf 3227941) (lf 8707908158857985982556) (lf 3227941) (lf 3227941))) (node (node (lf 1269911) (lf 117661569302606) (lf 1269911) (lf 1269911)) (node (lf 5033730061) (lf 122609103093820) (lf 5033730061) (lf 5033730061)) (node (lf 7852679251) (lf 8560172037099036901396) (lf 7852679251) (lf 7852679251)) (lf 3277145)))) (node (node (node (node (lf 1089541) (lf 3309923) (lf 1089541) (lf 1089541)) (node (lf 10805813393) (lf 9298122896727891165262) (lf 10805813393) (lf 10805813393)) (node (lf 15101190289) (lf 1062957271447494724) (lf 15101190289) (lf 15101190289)) (node (lf 13724936103172250681396) (lf 1044926379994693668) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1946296333) (lf 138548129792016) (lf 1946296333) (lf 1946296333)) (node (lf 16107700368) (lf 1004384090159480844) (lf 16107700368) (lf 16107700368)) (node (lf 138003407855819) (lf 666607515668217864) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 1098969576328626214) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182836931263069331474) (lf 8043591149838238384156) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3825655833) (lf 1099000914557960212) (lf 3825655833) (lf 3825655833)) (node (lf 7047258149) (lf 8560280116893024223240) (lf 7047258149) (lf 7047258149)) (node (lf 17249050849) (lf 8560235107285029503032) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698127515) (lf 138553498501216) (lf 14698127515) (lf 14698127515)) (node (lf 1581121) (lf 882798991828877354) (lf 1581121) (lf 1581121)) (node (lf 131957302051044) (lf 8707908114877520871436) (lf 131957302051044) (lf 131957302051044)) (lf 3473719))) (node (node (node (lf 13221666949) (lf 3277173) (lf 13221666949) (lf 13221666949)) (node (lf 126456052433063) (lf 122607492390962) (lf 126456052433063) (lf 126456052433063)) (node (lf 14430134419) (lf 1099000917913403462) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 891813885987192868) (lf 16443547829) (lf 16443547829))) (node (node (lf 5301985295) (lf 9150287705672744402968) (lf 5301985295) (lf 5301985295)) (node (lf 64325255864371) (lf 882782499154460684) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510321693) (lf 990866690986508296) (lf 6510321693) (lf 6510321693)) (node (lf 139105067245805) (lf 9003056036550084984874) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 99516339626117) (lf 8043744272225569259548) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288719513) (lf 122608700391460) (lf 106115288719513) (lf 106115288719513)) (node (lf 7047274567) (lf 76969840771084) (lf 7047274567) (lf 7047274567)) (node (lf 3178761) (lf 1044950569250865212) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280084) (lf 113261777895476) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1468229559387799623) (lf 1004423675128807474) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16040911023) (lf 8560036929110215540756) (lf 16040911023) (lf 16040911023)) (lf 3547567))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (node (lf 1342130966965370923) (lf 801715506838388744) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 134154513055892) (lf 1062964968028889170) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577781943) (lf 990899676335603748) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956877) (lf 105563317338136) (lf 9731956877) (lf 9731956877)) (node (lf 64324987297813) (lf 1062972117002059788) (lf 64324987297813) (lf 64324987297813)) (node (lf 794719) (lf 6789203534629336137736) (lf 794719) (lf 794719)) (node (lf 1007727) (lf 9002893911361545863218) (lf 1007727) (lf 1007727))) (node (node (lf 12282159239) (lf 119858847760436) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 129749620613156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13282196226605860044900) (lf 7231925394598193938444) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326229) (lf 9003074065242245660740) (lf 3326229) (lf 3326229))) (node (node (lf 778273) (lf 117660629778496) (lf 778273) (lf 778273)) (node (lf 50033081278475) (lf 1044940129259290680) (lf 50033081278475) (lf 50033081278475)) (node (lf 1974511) (lf 8560117993903508357140) (lf 1974511) (lf 1974511)) (lf 3342667))) (node (node (node (lf 5033271307) (lf 1179664) (lf 5033271307) (lf 5033271307)) (node (lf 11745452199) (lf 945860934235734024) (lf 11745452199) (lf 11745452199)) (node (lf 189124053827670) (lf 5460866824533992112136) (lf 189124053827670) (lf 189124053827670)) (node (lf 136905641238713) (lf 1099008059235991588) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5570256915) (lf 8265123213309972791320) (lf 5570256915) (lf 5570256915)) (node (lf 101717107957927) (lf 882810540257738772) (lf 101717107957927) (lf 101717107957927)) (node (lf 942181) (lf 945830694041911304) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 882806686598266936) (lf 2023615) (lf 2023615))) (node (node (lf 101715094446217) (lf 136352327729216) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738221977629) (lf 1004413778718703654) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906726059) (lf 1062926485121630220) (lf 15906726059) (lf 15906726059)) (lf 3162411)) (node (node (lf 1237135) (lf 138552290541646) (lf 1237135) (lf 1237135)) (node (lf 7315628101) (lf 134148203995196) (lf 7315628101) (lf 7315628101)) (node (lf 8255332435) (lf 9002902902068126203924) (lf 8255332435) (lf 8255332435)) (lf 3490139))))) (node (node (node (node (node (lf 90119) (lf 3375457) (lf 90119) (lf 90119)) (node (lf 2214830105) (lf 138552827412566) (lf 2214830105) (lf 2214830105)) (node (lf 61028197556295) (lf 909834883244310596) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846332147) (lf 8560280123490093989908) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403029131) (lf 98965710602256) (lf 10403029131) (lf 10403029131)) (node (lf 96218744414351) (lf 1004423672310235144) (lf 96218744414351) (lf 96218744414351)) (node (lf 1794139) (lf 630578718649188360) (lf 1794139) (lf 1794139)) (node (lf 1121531563521933496) (lf 9002812839971183280166) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14161191059) (lf 9298167903037351002136) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 909808494965243924) (lf 135802102669463) (lf 135802102669463)) (node (lf 1892581) (lf 7453367386077380771848) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 7305793459875714990136) (lf 8658067569) (lf 8658067569))) (node (node (lf 828746454143238280) (lf 1835104) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11658900736126696767540) (lf 990883183862710310) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 15772246187) (lf 8707745985290935238668) (lf 15772246187) (lf 15772246187)) (lf 3359023))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 15100813465) (lf 9298140915524447191126) (lf 15100813465) (lf 15100813465)) (node (lf 16107815056) (lf 909835982755938374) (lf 16107815056) (lf 16107815056)) (node (lf 16712114419) (lf 97860561813540) (lf 16712114419) (lf 16712114419))) (node (node (lf 702640716170477700) (lf 8265123208911926280208) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 102816619602099) (lf 747674510333100044) (lf 102816619602099) (lf 102816619602099)) (node (lf 9224371956933029675162) (lf 8559955857719852957704) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 7748542329347709157414) (lf 16846119099) (lf 16846119099))) (node (node (lf 99516071190675) (lf 105563585773596) (lf 99516071190675) (lf 99516071190675)) (node (lf 66524816023605) (lf 105015306240036) (lf 66524816023605) (lf 66524816023605)) (node (lf 7852564517) (lf 6124985642184786214924) (lf 7852564517) (lf 7852564517)) (node (lf 17248952545) (lf 9003056044246666379320) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698373275) (lf 117659421818926) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 1044928579018416170) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584211023) (lf 81367887282196) (lf 7584211023) (lf 7584211023)) (lf 3440955))) (node (node (node (lf 4764852231) (lf 3408249) (lf 4764852231) (lf 4764852231)) (node (lf 2617548809) (lf 860268901815189512) (lf 2617548809) (lf 2617548809)) (node (lf 14832787605) (lf 1044946177043005514) (lf 14832787605) (lf 14832787605)) (node (lf 7986896983) (lf 1062950674377408548) (lf 7986896983) (lf 7986896983))) (node (node (lf 11745222795) (lf 1245208) (lf 11745222795) (lf 11745222795)) (node (lf 64324987412517) (lf 1004413776973873164) (lf 64324987412517) (lf 64324987412517)) (node (lf 139103322218715) (lf 747672308961034248) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527069) (lf 882803388063383602) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1237015) (lf 98967723868206) (lf 1237015) (lf 1237015)) (node (lf 136901614280857) (lf 111057050353700) (lf 136901614280857) (lf 136901614280857)) (node (lf 15638257863) (lf 1044912086343516172) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 1099005860212703292) (lf 3244301) (lf 3244301))) (node (node (lf 88521223348365) (lf 8265123228703135580212) (lf 88521223348365) (lf 88521223348365)) (node (lf 127008023109831) (lf 1099000916571226162) (lf 127008023109831) (lf 127008023109831)) (node (lf 70926084186217) (lf 7305712375291212873748) (lf 70926084186217) (lf 70926084186217)) (lf 3342661))) (node (node (node (lf 9739988966106397196292) (lf 5756068777307456864272) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129204361715851) (lf 74773166522376) (lf 129204361715851) (lf 129204361715851)) (node (lf 5839052823) (lf 1062970465587028060) (lf 5839052823) (lf 5839052823)) (node (lf 8658034805) (lf 1098987168514752548) (lf 8658034805) (lf 8658034805))) (node (node (lf 9731940489) (lf 117657945423896) (lf 9731940489) (lf 9731940489)) (node (lf 134702322573461) (lf 81370236092436) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827035) (lf 8707664918298619166728) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 7748542335944778924082) (lf 2105595) (lf 2105595))) (node (node (lf 2214797333) (lf 102266795671606) (lf 2214797333) (lf 2214797333)) (node (lf 855786745484361882) (lf 860280998456541222) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 131957033582820) (lf 7305739392490930634764) (lf 131957033582820) (lf 131957033582820)) (node (lf 3359007) (lf 8707854105766852788298) (lf 3359007) (lf 3359007))) (node (node (lf 778255) (lf 8043744292016778559552) (lf 778255) (lf 778255)) (node (lf 128657491869899) (lf 1099000916973879352) (lf 128657491869899) (lf 128657491869899)) (node (lf 1974509) (lf 909808493555843092) (lf 1974509) (lf 1974509)) (lf 3195219)))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (node (lf 2214797329) (lf 136354475212896) (lf 2214797329) (lf 2214797329)) (node (lf 16040714443) (lf 1004418178778546244) (lf 16040714443) (lf 16040714443)) (node (lf 16577880243) (lf 9003074038853966594068) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624270987) (lf 8043645186436697161744) (lf 13624270987) (lf 13624270987)) (node (lf 16174669969) (lf 1062924286098661384) (lf 16174669969) (lf 16174669969)) (node (lf 104575551798932480008470554) (lf 8559919828922833928200) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615707) (lf 8560118003799113007142) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161240211) (lf 105563585773596) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 990873288258060308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990887) (lf 8707754990291166740488) (lf 1990887) (lf 1990887)) (node (lf 8658034785) (lf 8560172056890246201400) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107144219) (lf 119860592590926) (lf 6107144219) (lf 6107144219)) (node (lf 516155) (lf 1062954526560845862) (lf 516155) (lf 516155)) (node (lf 8389501035) (lf 8560199054298754662412) (lf 8389501035) (lf 8389501035)) (lf 3227955))) (node (node (node (lf 4630683653) (lf 3457393) (lf 4630683653) (lf 4630683653)) (node (lf 1315106070263537668) (lf 8855446081551400173658) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 63227757748243) (lf 990900776048754758) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980582645) (lf 945853783786012708) (lf 16980582645) (lf 16980582645))) (node (node (lf 85771571798148) (lf 9150593946049359642640) (lf 85771571798148) (lf 85771571798148)) (node (lf 1089971177462849682) (lf 1004400582834143244) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 6510321755) (lf 765686706262540296) (lf 6510321755) (lf 6510321755)) (node (lf 68727329366077) (lf 9003056034351061729318) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12147925139) (lf 117658213859356) (lf 12147925139) (lf 12147925139)) (node (lf 4362543129) (lf 101161445556260) (lf 4362543129) (lf 4362543129)) (node (lf 15638241477) (lf 7453151215494289850380) (lf 15638241477) (lf 15638241477)) (node (lf 3187075) (lf 1044942872669356092) (lf 3187075) (lf 3187075))) (node (node (lf 18143888187405) (lf 9150548926545760272430) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 882810542271004722) (lf 1613893) (lf 1613893)) (node (lf 16175194347) (lf 1062930883167944724) (lf 16175194347) (lf 16175194347)) (lf 3350935))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 7046750217) (lf 74773166325768) (lf 7046750217) (lf 7046750217)) (node (lf 16443482309) (lf 1062972121162809418) (lf 16443482309) (lf 16443482309)) (node (lf 16712130803) (lf 111055640952868) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892968591) (lf 7895990173451506008088) (lf 13892968591) (lf 13892968591)) (node (lf 64325524332597) (lf 990868890211549196) (lf 64325524332597) (lf 64325524332597)) (node (lf 139103053766813) (lf 8707610875103090622472) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606910172) (lf 1098976173398392882) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 5838921751) (lf 117659421818926) (lf 5838921751) (lf 5838921751)) (node (lf 1116994424628740248) (lf 122609640030244) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16577781959) (lf 747674507984289804) (lf 16577781959) (lf 16577781959)) (node (lf 3457297) (lf 8707773037675025088580) (lf 3457297) (lf 3457297))) (node (node (lf 720662262378037388) (lf 9298023804341949300790) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117661570228358) (lf 1004410481391730744) (lf 117661570228358) (lf 117661570228358)) (node (lf 1657395039200723048) (lf 8560090972305744085012) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3260743))) (node (node (node (lf 684626317392527492) (lf 8043465042451602014224) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 128655344099466) (lf 1004410478170505224) (lf 128655344099466) (lf 128655344099466)) (node (lf 1108007568553951382) (lf 1062977068226936936) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121032761) (lf 1098989367538040868) (lf 8121032761) (lf 8121032761))) (node (node (lf 1187977) (lf 136349643374616) (lf 1187977) (lf 1187977)) (node (lf 134152566751380) (lf 1004393986301149204) (lf 134152566751380) (lf 134152566751380)) (node (lf 8657838173) (lf 8117396129536604045320) (lf 8657838173) (lf 8657838173)) (node (lf 2105535) (lf 8117513246216660074546) (lf 2105535) (lf 2105535))) (node (node (lf 3825410057) (lf 123157516910646) (lf 3825410057) (lf 3825410057)) (node (lf 9224227823600260169882) (lf 1004403883113906214) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925227) (lf 8560117989505461846028) (lf 1925227) (lf 1925227)) (node (lf 3522847) (lf 8560280157574954451026) (lf 3522847) (lf 3522847))) (node (node (lf 1319055) (lf 9150593972437638709312) (lf 1319055) (lf 1319055)) (node (lf 1053962173398212746) (lf 108858027065404) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1990771) (lf 1062930883168141332) (lf 1990771) (lf 1990771)) (lf 3342675)))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 1204359) (lf 1204359)) (node (lf 6509830161) (lf 8043744299713359953998) (lf 6509830161) (lf 6509830161)) (node (lf 16040714383) (lf 1044942872669577284) (lf 16040714383) (lf 16040714383)) (node (lf 2007157) (lf 882796790993436708) (lf 2007157) (lf 2007157))) (node (node (lf 7453250302387237781643) (lf 119856431841296) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16107552912) (lf 1099000913752653832) (lf 16107552912) (lf 16107552912)) (node (lf 138003542139091) (lf 6272559592575707807752) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599027) (lf 990883183661121574) (lf 16980599027) (lf 16980599027))) (node (node (lf 29139004497941) (lf 136349911810076) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136309) (lf 1062930883168428052) (lf 66524279136309) (lf 66524279136309)) (node (lf 7315726437) (lf 8707773004689676255240) (lf 7315726437) (lf 7315726437)) (node (lf 8657838145) (lf 8560199078488010473528) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537361555) (lf 138553095848026) (lf 10537361555) (lf 10537361555)) (node (lf 1564859) (lf 1098969576328912934) (lf 1564859) (lf 1564859)) (node (lf 139104396091621) (lf 8560280119092047478796) (lf 139104396091621) (lf 139104396091621)) (lf 3375413))) (node (node (node (lf 13221568645) (lf 3539315) (lf 13221568645) (lf 13221568645)) (node (lf 100617059360903) (lf 14965792804) (lf 100617059360903) (lf 100617059360903)) (node (lf 1522279352254488594) (lf 1062958370959122502) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 16980549861) (lf 1098976173398310948) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301723147) (lf 7895909108658213191704) (lf 5301723147) (lf 5301723147)) (node (lf 33538930286643) (lf 76972189777932) (lf 33538930286643) (lf 33538930286643)) (node (lf 6241869853) (lf 882780298319003656) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658288700) (lf 8560172049193664806954) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 99516071190661) (lf 136349911810076) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288719541) (lf 14965768228) (lf 106115288719541) (lf 106115288719541)) (node (lf 1099008067021611204) (lf 747674506507878412) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3293443) (lf 1044946171204288572) (lf 3293443) (lf 3293443))) (node (node (lf 51131384569877) (lf 105565196386356) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630279) (lf 1004413779524010034) (lf 1630279) (lf 1630279)) (node (lf 16040943823) (lf 747678906030800916) (lf 16040943823) (lf 16040943823)) (lf 3473729))) (node (node (node (lf 11208351879) (lf 3506557) (lf 11208351879) (lf 11208351879)) (node (lf 7046897673) (lf 1004393985495842824) (lf 7046897673) (lf 7046897673)) (node (lf 134155184259268) (lf 1004423677276291154) (lf 134155184259268) (lf 134155184259268)) (node (lf 16577880279) (lf 129749620326436) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224996691971784716) (lf 7896017195049270280216) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33538661720085) (lf 1044912086343999500) (lf 33538661720085) (lf 33538661720085)) (node (lf 16980353181) (lf 7305676339897124077576) (lf 16980353181) (lf 16980353181)) (node (lf 1056879) (lf 8117450195821876772914) (lf 1056879) (lf 1056879))) (node (node (lf 14429659287) (lf 105565196386356) (lf 14429659287) (lf 14429659287)) (node (lf 33539064487979) (lf 127556167467044) (lf 33539064487979) (lf 33539064487979)) (node (lf 1908841) (lf 8560036924712169029644) (lf 1908841) (lf 1908841)) (node (lf 3195157) (lf 8707854102468317904964) (lf 3195157) (lf 3195157))) (node (node (lf 990878240020267148) (lf 9298023806540972556346) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663051) (lf 1004413779926663224) (lf 1663051) (lf 1663051)) (node (lf 16175194349) (lf 7231952420594004721684) (lf 16175194349) (lf 16175194349)) (lf 3195211))) (node (node (node (lf 83572548509828) (lf 85771570872336) (lf 83572548509828) (lf 83572548509828)) (node (lf 61026049810471) (lf 909832137216704520) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510272537) (lf 1099005860212703327) (lf 6510272537) (lf 6510272537)) (node (lf 136905775456441) (lf 1098999263142838308) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1812111379) (lf 8043744270026546003992) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 828743701672427540) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101304993) (lf 882780298319200264) (lf 15101304993) (lf 15101304993)) (node (lf 2056383) (lf 9003001997752602951730) (lf 2056383) (lf 2056383))) (node (node (lf 101715094462601) (lf 138550948364346) (lf 101715094462601) (lf 101715094462601)) (node (lf 33539064504349) (lf 882796792805621798) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040960235) (lf 909804095509331980) (lf 16040960235) (lf 16040960235)) (node (lf 3260709) (lf 9003056064037875679324) (lf 3260709) (lf 3260709))) (node (node (lf 1269903) (lf 119860592590926) (lf 1269903) (lf 1269903)) (node (lf 7315628107) (lf 115455096930364) (lf 7315628107) (lf 7315628107)) (node (lf 7852679219) (lf 8707745989688981749780) (lf 7852679219) (lf 7852679219)) (lf 3342681)))) (node (node (node (node (lf 872488965) (lf 3342691) (lf 872488965) (lf 872488965)) (node (lf 12953329821) (lf 8855419053356566134862) (lf 12953329821) (lf 12953329821)) (node (lf 16174932113) (lf 1062972120760156228) (lf 16174932113) (lf 16174932113)) (node (lf 13724918087124272316468) (lf 1062940778772611108) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9887580933094851559428) (lf 7896134284241535614992) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466419) (lf 105012755988492) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 7231790284410349322248) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 7453367402570055188518) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182836929063844724740) (lf 8264952078723155656732) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8120639543) (lf 105014500835364) (lf 8120639543) (lf 8120639543)) (node (lf 7852630117) (lf 8707908112678497615880) (lf 7852630117) (lf 7852630117)) (node (lf 17249050817) (lf 8560280143281303289912) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550627475) (lf 136355548954736) (lf 12550627475) (lf 12550627475)) (node (lf 11806208975238779568160) (lf 1004410480452206634) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 138554573168874) (lf 9003056020057410568204) (lf 138554573168874) (lf 138554573168874)) (lf 3506487))) (node (node (node (lf 882786900221427845) (lf 3309941) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 126455515504774) (lf 122609640030271) (lf 126455515504774) (lf 126455515504774)) (node (lf 14698569875) (lf 945866978798223434) (lf 14698569875) (lf 14698569875)) (node (lf 9298276040563618513076) (lf 909828284765110308) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9731956875) (lf 9297861658262689251352) (lf 9731956875) (lf 9731956875)) (node (lf 33538661834789) (lf 1004410478438940684) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725987057693) (lf 1044909887320260616) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245789) (lf 828760191998033970) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537312389) (lf 8265105201110486532124) (lf 10537312389) (lf 10537312389)) (node (lf 136902151184567) (lf 108864469516324) (lf 136902151184567) (lf 136902151184567)) (node (lf 7047274535) (lf 882782497342259212) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 1044956066809086012) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280076) (lf 117659824472116) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1468220762757849094) (lf 1044940128856637490) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16040714415) (lf 9002758786880050085908) (lf 16040714415) (lf 16040714415)) (lf 3178821))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (node (lf 1342130966160039946) (lf 1004400582565707784) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 134155184144532) (lf 1062972121699680338) (lf 134155184144532) (lf 134155184144532)) (node (lf 16577650871) (lf 1044942872669356068) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956873) (lf 7896071238244798824472) (lf 9731956873) (lf 9731956873)) (node (lf 93091568025198314593337380) (lf 1098983321835044876) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 778331) (lf 801715504489578504) (lf 778331) (lf 778331)) (node (lf 1007679) (lf 7748524321546269409330) (lf 1007679) (lf 1007679))) (node (node (lf 14429642887) (lf 123157382692916) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 129757338239012) (lf 102816351084699) (lf 102816351084699)) (node (lf 136905372803303) (lf 8560090967907697573900) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424537) (lf 8560199086184591867974) (lf 3424537) (lf 3424537))) (node (node (lf 221207) (lf 119859653066816) (lf 221207) (lf 221207)) (node (lf 12175328519692063694858) (lf 1044936275599810616) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16175177961) (lf 8707691946493453205524) (lf 16175177961) (lf 16175177961)) (lf 3359055))) (node (node (node (lf 2885804043) (lf 117657408552976) (lf 2885804043) (lf 2885804043)) (node (lf 11745452175) (lf 945830694914506760) (lf 11745452175) (lf 11745452175)) (node (lf 189122443132952) (lf 630578717038575624) (lf 189122443132952) (lf 189122443132952)) (node (lf 141303956185273) (lf 7231889380094826070054) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570453523) (lf 9150566928849641881624) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957911) (lf 882786897200971796) (lf 101717107957911) (lf 101717107957911)) (node (lf 876647) (lf 990866690986704904) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 990893079265771576) (lf 1958111) (lf 1958111))) (node (node (lf 101715631349897) (lf 138551351017536) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723839311925) (lf 945860936248999974) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040943819) (lf 1098955282677465100) (lf 16040943819) (lf 16040943819)) (lf 3244331)) (node (node (lf 1564823) (lf 119861129461846) (lf 1564823) (lf 1564823)) (node (lf 6241689613) (lf 134155384815676) (lf 6241689613) (lf 6241689613)) (node (lf 8255332403) (lf 8560199058696801173524) (lf 8255332403) (lf 8255332403)) (lf 3277149))))))
set_option maxRecDepth 524288 in
private def p28990 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x185481350bb8a463faa7ffc2211ffd06561c7819485130e6c144441989d61062251c4e709450c2e1cc830a861f0e64187431187320c421b7c39706dd0da61cb836886cf0e5c1b3447389d211ca238c4e908e111be274846e86130e64184430d87320c32235c4e908d511b6274846c875b0e541d644f989ca13e2255c4e70955129e27384a6894b139c25244a989ce12a2850c34121413f462748fd09fbf0e647ef50b980763e8a425c52d0c7d1d7e425875ea16f04d40c147698ed207a285ac02f076142ce83d8120a16303ec84550af8a1e18fa844c1572112060a3cdc84b0f3542b60cd81cea157187c1d887c5107d42a6046826ca14f1d6c41f50a58b2a165c28943d580be154c1ea50a38196031c00d50a1873219540aa830ca13f134427c509d8a5615a2409c20d102606f43b2c7bd0ec9426e34e8368a13309941b450958a9215a2652c5b10b5e144a424c84b1091236619a831f06622362646cd01191e06cc6534c7da12a32340db81b918f9323665281b31919425e2a48564a12b327464381b519fd424e0299091806a01b2847c27d04d5423614285db0529364e1f984011b25422e017811f20f741241d849cd939a41ea844c4e91f3641dc32d8470a10f23bc032889aa10b161c289508389ca089c38e84f886d70e5c1b5508183d607d40c0507f844e13e283ec57300f6141412f881f0f0b1ebc3c249cd865e0c744e6507b91b60c644715079a0ea41de0298240a0eb15442a68702a0e7086c0c050718d3a0daa800c71b200141be38f83ac9f071bf437d8f82a0db088c0c4506b8a9208f23eac395044a0eb23c3c7d50f0d41a6058827a86db0e5c1b65067872e1a741b6506583360752831c587012a09ba830c7050c321ada82fc5bd0b72144a82ec4630905364603d82609b0711e423b8a0e9b0336046c88d8307e636626c8cd811b220fc46c3505b8a360ec26c8c3f71b01363620783ee9b0336446c683fd1b01416637886e70d11415e0ab846e9eaf0fe41fa8f56a0ab07ac0fa8182a0a7020c13047c5900a1f12828c1eb03ea0622827c0fb005a0b747e9904d9f92047a3adc8050eb5412e29387e5109a20e419a861ea0931f1c3aec7af0eb93e6e2a98f9aa08f14ac2a480aea08b1bdc37986f104720c440fe8288a0870e54395822d0759410638f86cea07f1c2c1d1503d8a3e008c7f4503b8a4615cc03d8feb04be40e63be8770a06f02bc38c8702a06b13ac27483d4a06719dc33f8702a06305ac08f502f8512023c06783eaa05b020c12f478d909a1e32815c591133940a681485270a463d72814ce610a3e398a0c5c5130c4a16620c3c18703da062a813c11108810be61c882f88e7f1cfc3e05025850a08fa811c2fd1f35408604583e8a03f06740cc83e8a03b13a42d1801b032e081280dc7b1203321743c341bb89ba13cc0dd901790121d8642a8760a02b055c0c441e58c8a0792809c7d50fbd02be34c86970a2502ae0558011015d404604583eaa01f14b433e8564a01b078406b500b8d36133c3675009831e124a803c08b07d91a5626e82190d2a13cc3dc880f9022203a802c39106321a5610c83a683cb0e4411985a904f6079417d41958d2a06541ad5003872e1a94800c5af0e053ffe27284d309f13ff627383970d4e1c0a7fdc03d0769076630a8111055d075e0eb81eb03b13fe62a0804b07853fde3b9873f909e1cfa7fac0e700e13fce07680a88d171a7438146878d161ba43434ff18e361b227f7c72f0f7d3fb635686209fd700a41174fe580663f927f4c2d9045d3f9e10d818480ef039403b4825908620927f2c0e501513f8e16c8fe18d5e188239ac735107a18827efc65f02c20c327eec0ef00e13f6e043801500220214073806f1fb305e40b982049faf184c35382b09fab03ec0904fd38a4e0b741174fd18cbe05842374fcf8bea3f3607d84369f9704847e4c7770eb3209c3ac47fb83d21fec42a87689f8f19cc33c87029f8b00ec1da4fc38d36129a03bc089014901d603b800f00e93f062a48fbf86063ef602d82409f773ee40bd81449f733ecc102817502893ede2c3809507d53ed6044827d04d93ece081810104093ec629983b49f5f10341da850907d51b4e27585bf08311b4636886e70da53e4e1738f928fa320143e84fad84fa0a5a7d5c6e50b9e216c3eac85d10511f2642687d48e5f1cbc3e4477d909a1df27d4c0031f4f15cc12f4fa582ae08123f5c7350fd5208e29e83c08e671ccc4114fa38a5e0ed23c8c7350f211f2e39987ca9f431f6442187e89f3f17ac2b3478f8f1e1dfe421877e8e9f20c43a745a382b6057c00d459f8b4614242cf415982ba056400d4f9d82a6054400d4f9b80be09021d2c38d07493e661718f97820a0aba7cac32306560c544e64f93820a3e4630582ae9f1f3e3c78683f51e293e3e1fc83ff1e113e3610d815503113e2e0cc819d07d93e267c48f1908023c227c4c3fb07ea3c427c3c4011e553e0e0e181c904093e060f781f703a935e66bc8d7d07fe3d026bcc40107fa35e215ecf83057a3e027c2cd5b1a7a0b1c6bf42bd857a396415c8ece9f073e0c16782b7059638da15ec2bd05a6389a7c0cf811f073e0c16182d91c493e0e72482bf1d893e0671c8ebf058e3c127bfc6ef0dda3df602b805b04093dee7bd8f7d003e008c6924f7d9ef6324c0148c7c9ef70084013802d18fd) (q (ReplayFast.packedGroup 6 0xd5c5b35195806e3e8a8c9c5f70c3d462e8c5918f87360e540778292a3170e641ca919306962c7c8c78663231607fc1cb81f114a6060c011914316d246545c5867d172a149c2fb91998c3e21048cbc77b045d465612a8b1ea3272db458f825304a22e2c529839b072a03bc8c8c5eb0535463e8c58399072a258c1a6831f16d9463637786fd0d01462e8c38b69163e0afc5b85187872e0e648c3518984aa0b1c5c5867d1729461e15691430c162bac5ca82dd163d46161cc839b2307014c11d5181842a43b24d9c91b138a0dec4d9460f8c26183a8bfc5351f894456113815709f21ba42385105817a445281fc15703051c26258868f0e1208348828383207d45f60d386a7094d45ee38c862f0d0945e63918684817f02fc060801aa2ef134c8bac723219545ce0cc819700d601a400d5171a1ae0e9a8b7c18d0d220d6a8b6c65d0621053e326814f05f545ae29483b0933340ac4cc516988f611d423588e6a2cf0c840a4864505f545368a68422a2cb23ac8b1cd83140145868af8997096624628afc4b1097e244a862c55b218945760b08472917f12c445f515b91de281423d88e691df11d423b88ee829705240a5896c9ecf065c0e74f4b9b0221547a584011ecd042e087810b040945662c889a0a2af10e423551558832108a87ec70b0d1e12d487e5153872e066c102515183360db21aec35d0f4a1eca8a7c08921ab15f4136504b84324352800c19b20e1273626085910e0e083488289cd209515ae2b585070ad91d8e10487510ec640028a6c3d30831452e094813900351d9e3b380d6a29300cc0525147887211ba8a2c20d22091ae634786b8a2870414155514182c211c289fc15708e140fe81f86b6a0971c24825513d8336074a89dc80707211f8e00b81448e771cec3f149cd901a1b744e6513988723f4289bc0352012006a89ad00900d944ce6818e9b048e395a898c155030944be0ce84c903a944b638e90cca2570cf482141bf874a06fc894c7630f71449e05980d6a1ef43dc1d8510b8b22442a892c1970332006a891c19d03a91d9e3a78766a243086c09a9055039d447e0cb812d03a5447637486f10d9d446e3ef840aa233195c381511787b244562d6840a8c1f183c381511380aa01ba888c6a506d9443e34d84c70d9d436e38e90daa21b1c7442e510b816216a47f64809841244141bd8808a21302c406b51078df20a22882c4bf0e120e42881c38121e944062be826a9f4b13a47d250ff8e1643f61d286b9026320dc3d941258262049400d50fb826a061a816c219205943e60f090eca1ef1dec3e350f5841612fc81650f3887212aa404c18d097e08344048761013a06fa878c155061943be01c80a6a1db0e9486b80d6a1d720d42e647658eca2162874c6290d91439e0f781fd030543960aa830ea1c7014c11f504ba0960e42870c549047d12a60ce84a8a1bf154c1e947f78eba1fda2e8c6f908e1172e2e886d70b95437610590d8a1b708b442e50d98e2a0e9286bc7510f71135626a90caa1ab1c5c1d2502d8e2e40b2417c82f0b9d434e04580aca02f06fc80b8390a1a31a6c25448358f7620d2867c22b09f14336115885ca197088427c50c9a01201c2863c4d303a143162d385cea1871f7c3a450c181de01d285bc5ad04f5427e2a490768ea703643a985cea1331fac3e1506983fa0622825c6b9207f20dc404502da05a0e92818c3a3205b1ee44078390a01b1e143b65009809e014410250058a561592800d00d037d3fd60f4881a9fdb035c2e687538ea620d27f4c033014a3f8e00a806c9fa7086c85b48118d1e20427abc0b301b1273641785cc91b3044430a82b090cb20dc35d418b8a62062a431c2d3209506ee10681ba83cb0c7c0f24861804240c242fc51f1fd91a562938fe2871b0e3434a485d89ca427a42dc39b213121561fd8f5690a7009482d484f8d324002426c39320d1210e46c89cc907b0e3481f48318aea40b2408c4df201120160168fd28ffb149c7f447bd8e2e4012279c0331fe90e9e1c683a68723137427942fb87220bea13dc39304f50bde1c882f686b30e3c1ac4279872609e21d1c38d07450e861c683a0873f0e341cf448f89be123a249c4df0925102e271840a8e771ef439d47bb8f7a1eea3d4c7bd0f511e863de87a08ea71ef43a941e9902207a23b1c8110ec51f8640887e08f5f20443fe475190221d42006c7af00191dee3d7877a8e871ebc3a147958f5e1e5239bc8050e6d200640288008fdb20143f6404d90620132417c831105d1e264188788906f215442947a590aa1e9240cc85d10311ce642e87388ff321743fc47df90ba1f7a3d1c85d0f451e6642e8798904f209c41e47ff904e1ffa3fac8270fe91eb641387ac8fb3210c3ec474790861d1a3f9c84f0fe51dbe426876e8e5b213439647e5909a1f92372c8610dc9207e43286e4903b217c372481b90c61b9240cc85b0dc9180e41b86028a0b206c28248179032141240ac8170a091dbe40a85048edb207c282476b903a14120f4c76d03d11d9e3b581e88e771dbc0f447398ece07a2026c73b0099003639c800c8e6f1cdc00647318e620032396c72d001942fe28f8fe886b70e3c1ad435d871e0d72248c4df0921426e1cb909a9f87139c7e1506f872a41ba83fc4e520fd415e2749056a0e30e5c83850bd86861f52811c5532045414e2ba9052a04f) (ReplayFast.packedGroup 6 0x2bae009801901da029a0b4c397073615f48e4400386ae000a05ac0b515d605a25bac51104e12c9e07c80fb164e47045a5473f8e7e0ec25a8c72f0f7e0ec23e2c575201a414a04dc09b0e5909ae1cb8399073609ac3e2826882d32e3c0b48b510a3a146c59c4b51982a14a45ab4169971e02d40b4839b072a2a362f3829494ef14342cc4a718a0e14342ce4a5b872e0e6408282b294b318d4341476b8a2218fa0b4c169182a2ce48c2825514d505a60b48b7514b617dc8da876b167e09545ba8c3507e629c453b8573238e2e823b5d1b50ed62d6c12a8a8c8ed746d429e85f7072e0e641cd8a59230a2934022823b047a00542868271164615cc1f9876b168a1f445a883ea94b317dc1cb83990736095411d823d230a29c400a850d0ae609c452c4a5b94b62a0c5df458f8b1e1dba52dca5b15070e5c1cc839b239e08ea0b4c39707320e6c541816914b6472c8e7c0170566143c11e51cb87320e6c11d4a5b87320e6c593823b00a6095452d4c6f872e0e6461091b1175d05a61cb8399182a2d5c63a8c6f177e00c430582ad05660b9c15a82e5002603cc00c8b1317ba08bc3bc875b0242047c20081ab02d22b5405380e715112a0e5418c15236b31bc8da840115a94726044827096a310141e04a8396a22a0c8c28a6a95072a0c546d18515192a0e1f98a77238e2a0c2b991c895070fcc53b8a710c022a0a53bd18514ed2a0e1cc839b047608f48c280150a1a29f41f6849507fa2a0a538c3f3239620543e58b7507320e6c11d823d230a010400a850d14e229dc8e6c3eb080a208a8e5cb7507320e6c29c853d0486014c53851c9a30a29625a8cb75072e0e641cd8255047608f459c8b3f16c22d6c02080150a1a14e41388b230ae60fcc5a283eb080a208c3e588150c022d2c1fe844516a1471e1cb839b0b0e02541384b8f816a2e3c1cd83990a0e08f28e2c75b0241470e28683ea971f02d45c783b4a35f03e41648b8b214e21828cdc47b14412e2e28c82c91715463e1e185010869461e1e19167886a44a63f587ce915f11e423d88a2914b22944398477115d2e5631a8680971f0e641cd800f04752e2e2fb86ee96eb0e641cd855300be090a575c399073641aa3e2c50d002a090a1c5c57b200d02d63e28b75016a2bac1c58b8b170b14bc7fd4b7f8a663fea5b8c015014d2a961cd839505251f163e28b8507fa0ffc5c78aa507360e542f380ed05312c7e89481bc8f8b02d45758b1f230e0ad42288b750a5200c411787790f8a468458f4b6d8bd6108a5b4c51d14a700c487b822e947714f41de49d7892a401a0f4c05507a502d68e189d70eee209c8c382b5163e00b43bc875b024228ec05a81e9172902d605a9187056a46bc310838116e107a658f802d2386461c15a81e9170a275c3bc875b023e04843b8878d016a05b45b682e516e22da41b982a50c0211145bf4a3b963e07a45c285290a4e2dd42278b9493af2c7c0169187056a08bc40285150a522e545ba91b3147507a658f89d7172a201458f91c3005a461c15a81e893af470c58f802d230e0ad44eb8a3b03d307a43bc4a3b94a62c7c016811503fe07c41cc8395147614745c5825116da19f40c1835096cf17842cf4a3b963e461c15a822e93af2c7c0169187056a273c5ba852913ae1de411749d7963e470c0169187056a07a63ad81e8939f14d48d949a3a09a08ba0f4c1e9024124ae073806e8ddf19a430f40b5816a2e2c1c5cb1f04aa463c529432181de01ba05acb6723862c7c0168115230e0ad405a84fd0a52149c5ba8b95064204843aa87e5089e1bbc31d838a8ddf07c40fc81d287172e1437781f1072a24ac22484f916fe24a4258843686432c7c05a8527172a14a45ba8b67233607a60db8b70816b2c7c5b3802d230e0ad4117877906422e548e2875b230e0ad458f802d2386048408f820714760e5c1c5839907360e5431a863b13e6275c4e789a322ce06340a4879f03d202e405a8736a38b2c7c8c382b516ce00b411787790eb6470c1cb839502422dc41bd897286432c7c8c382b516ce00b41178777104e1de43ad91c307320e548d7832112d146be2fb91af16d1470e07d80f916fe47045b44321a30e0ad430f8b1f005a047c8e1832116d9470e58f802d230e0ad41cc83950c3e047c331816506a147061cb8399237f044430a82b2a37715ec2cc51b3806e0ed28d7c397073217bc2fa82b302222dfa5b3caeb163e461c15a839707322d9c5b482e305ce04145b68b950566149c2f791af236646e61178777104e19ac30f51b3963e007401891bb16e946be5b38b69230e0b9c17191b28e6b1cd43bb4b6796ce2e3c8dc91af154946e68dc8b70a37b20942c94b6796ce2dc28ddc52b0769000e001800504c21e3c1524b67872e0e544b9910116cd46be20191af170946461cd8395232146e61cb839512e6469c5b351b781ca0a4a8d3c3970736469a8dac39b072a03b41495101872e0e6c88051b396e22db45ca86f70dde0e6437e8395171e1b2c35789cf063e1a144f951b18c160ab28d7c40108a22dd28d6c357235715cc6c851a98cd2258a8d3c08904d1469629e91a3808a0f0a8d0c03122d5467e2a383d2a317180407f8434a31305b408f5187a3122da48c3918aa33b209c3bb5189963e0e641ca918b058a0ae45758b6d06960d340be918914a5462e1cc918b12a5466e2278b8496cf))) (q (q (ReplayFast.packedGroup 6 0x190a11ac249194e15a42b385db206502e668880b90bea00dc01e801d001e08d46498ca30a4e01f41c987710c8708bc2d5c2d919390e4e286856f0fca1dbc396843508c20eec8f142359a2208d41c9877b10090e4e11a852705ba17d43f78841086a187c23c904e846b00dc28685f5003a03f43f7875d029b477c65a40fd806e003c40b8434817300dc01e801d0af602e46498cc10a3e471c65a40b9829a0a7c0078013003a00f401b83b31a46161c2bd856f0bea149c05c822f01f603f43b88777149229146548c970efa1dbc413869520763644310861f0b561a443828643103a1e941ad414d806e00f43bf80b901fe03ec64c40b98a4e003c009801d007a00dc1d98d230bea15ec2c3822f0eee209c30f86210e0a15bc3b8876f0fca143421b843509be118434783d3195e02e42318cd68173192c03d903b0e5a0e4c2d5814d017208d41dd804d0dc932be66d8d0f00f60eec396477f801e004c00e803d006e0ecc69185870af614342b785f5192633046578cb101f6147c03d877f04be09cc40b84350fde1fac3ca800d0a0a0a8c11a82f3048632b240bc46108c647b23bfc50d0ade1e0c3bf87ed0e6e205c21a8461077647b2691cd2323df47bc16382c9192547be64c82dd1961348e15a85870af6144428685f505620abc1aa83971a46324c6608caf01f60b5403d91ab19661e0c17e87ed0e6e32b421a804b08c247b61e98cb89a47161c2c1857f0af614342b782dd0a4e0b4c5258ca9192e326c8d582fd0efe325440b853f2312329a688c037007a00746558cc301f63444691852323e1344601b8d111a32330c01e8cab01f60074008857b07da121c8f687e5086e13f48f851ed806e330c01e8cab01f600748f691f49a2300dc01e8cab01f6330c00e800f23de47cc6908d1123eb1d5409081b31a09462681985689a2301f407d87e50e5a34448fa84fd231147d607d91f0a3e703ec28e91f1a3b234128f7c037198600f465591ed85ae34128c4c43508c2118c8c44d118a92151c668804b1a2147ae2a383d0a3d314441374fcb9f9642ea8f3cfd5086e47963f28754a3c70f4c65051e1886a00241e151df85b606cc7ea51dd8afa16728edc5e70b39476616b81b31f9608ba8ebc61b23ab16442ae51d384da143411f51d18b0e0fb28e7c53d239701141e051c785b63f840d9883f0eb63f528e2c2fd0481470634e86caa3130f4c688515d986a0ef2826c823186b44a42194b6185fa0aba5adc7ef0eba047a5a5d04d217518e631c86ca968b197c8ae4b3f8a12141c20683d1166700541f54b27806208ba591c0290046322254fc0ff057e0a9454f822e8f2300b41ab80f904c21e043be87910ee20a9427e822e951302d41cc83950492091c1a5834d02fa19f45444ae580aa13ca552c2a3153f1e343b84a9381da02aa535c0ff0c0210da52dc95512ae0dcc48549b580160a9241dc37512ad1d6638883a68e031034045849507d11bde0738fe882d30e5c1cc8a6b153e05a45b0860b0566004c00c8ff282d329ac54f8169234e2c8a0b4ca6b23822d2c2fa8169153e26d415a8b391076296c572839707320acc00980f3003200bc37b870116b60e2c24384370fde1d74549470194d647045a58169153e26d415a8b391076296c572839707320acc00980f300322a947f08b328def2d2c2fa8aa50c3e198c12c80b50dee1c045a285750eb2141459385390a7e162484e8b568eb300bc3ac8a92964f02d428285390a7e0fcc2898b570a562d6a552c02f107e1d6c549c121035602b241dd1c1169617d415a85110a1630d4591883b16b62a9459f862110721f9421b8487200e2d142ba8a92954b20ec5ad91c1164e2b94288850b169617d415a8aa50c422cfe35591b4954b20e401c8c3516461bdc0fc8a930aea2d14045838b094e07340564a93816a1dbc29f8b570bc2167241dc511186a2c8c8e08b4b0bea0ad405a857316661abc310883910761dbc41285410b260fcc59f85c3168a03b42068426936b47041cb83990556450c156801301e600643058b6116962ce4572802f0bde2ccc16d8a93136a46d45ad4a938d56188441f80ad0eb606ac7ea49b5805e0e5c1ca82db0d5e3f844da89bb107e0dcc8e2416994d605a42928b3882d329ac8e0839707322ce45b0860b05660ab417380f316962b94017851b0a4213f405a83970732182c54982b3055a005c15a8b57153e2d6c5968169164646243aa87e5086a10dc230848707162d14041872d0096467c59f4a6b853e02d453585290a4e471a535ca6b15494646009801901512efe00a80a8971f06ac0554adf802600640534ac98d2a467485f4ab1a13210d2535c0b5048a29aa53ec0fb231129ae5358bbf171e29f254cc4e1086929f605a824714fa2a640728a4694fb00c48e08a7d15922ac45498adf05ba472c4024a93872e0e648c84a7d816a091c54982dd14f92a4e0728a92a323182c17282ac95270e641ca8a6115262a2433e82e5069929f605a82470062470411780e5239629f2535cb8f016a305455d9191048e29aa8e5c5f501f647263b887790eee1f943ad8827086a047c23c861ea38f31bc61082e5236d29ae0728a6a9fc317d47f051b7848a2f2a5dfc399072e450c17180b507360e541228bbf236e2ac28dac50b0a22168261ac397073647225dfc0b5048a091c5304ba18bd6158a5c7c2490169) (ReplayFast.packedGroup 6 0x282c5748a9114162e942018b54974b11442008b3c8b1b16342ae4b938d5a186a548ca0b16bd2a362fa861e941713fc5618a0b151a2e9458c8b931522343c62f4b9389d213ac29f853d18712a46548851d09ce13ac5e1856f07cd2a4603d802909ce13ac3a287711fd609541298249056a2a445f18b93006a05f484980d3013e06ac1f48bcf803205125e1c77d0ede364430085f506aa2f0c5938c7a974b2b0c5d284eb09ca09548e48a4a97530bf411d4ba589fe2b0c27384eb07ce14242018401174a11448d98255150d2e9612a825304922f3a5cfc1d502892a3627f80bb14162bc405d8ba9080610045d28451173d282e3bf84fe8e6b04140a244ff89fe282c5468c7307f61cd25fac0ef08512f3e5378bcf115e2de239ad08f18e62d242298ac318a62fd42238c410bea145c35790bf05b21cd2847c0290056114459e4c73989e11441fa8c1e987330e41ea8b92951b13fc5058a8d18e530c62be826e951b111c2298451151a314c1fa8c24951b2b0c5468451211e30c43e3877b1fd6478616c82c71755423e561851d151a11446048c0f08ca2ecc07f8601058e3fac3b8878d0ede0a942b7857506aa2e7c847824916f130c656184e509d60fd461891c981de109286ac53f0a7a3fd659083d516852a365468c7388a22cf41fa8b48986330244298a7a951b2b0c2288a8d04922de41fa8b7c951b1144546825318622f3c1fa8bd698630b8c37a81fb05fa300e1b69142951b1bb40f9827d21aa005411d82fd075a2a32505c4ff1612282c60183f5160130a6639855c98072b0c37686fb089e2c7434086690886286c2318b0c94172b0c58284eb09d20f5457790a7049e292a27fc4ff2391244e27484eb0a7e14f457783d516091cee49b84b3141d13fe618891307f22b0c62984ff0cd213c227fc6ed0df61a02278c4e509d2139c5058a0f140a23bc2598135126d13be27484eb0a7e14f45be83d51851123639d840a8917140c27f91e088cb13a4275853f0a7a2de41ea8c02880f139427484db09ce13ac4fd8a0f14162814204840709e213bc246848b08ce11947fa51ef84aa2a5a8f6c05300e5461e27484eb17320f5461e4d11820a0ac2618c913158613a42738c4518da14648c38c311826344462b9027177a17dc33490ab058e2d52688cc4512263444618cac318da1bb437d844b18ae1a0433484e909d6286c2318c3107aa429c5c4824f150d286e27484e709d628941ec8a1aa30f478c00080050056007c6098a870896429c62b8c310bea118c8c351e389d213ac29f853d17120f5461849139226472658883f916113fae28e8fea976f0d5c8294b278c16041417382b0922711544898b3d07fe2d52489cac308aa113404c81f303f6139c0ea8b27181e30246098bed091206e44894b27805214741d8851d0f8e1dec593825304920fd45fa82bf16fa2f5c5db82fd1f25471e84c8a6aa37314a4593519b89ce13ac81051638e5e1f9421a84330a020f641de4fd5809615041e048ff8bea23fc7ea50f989ca13a427384792335437e02a9034a14f13a427586e4a09314cc7e24d23a366060a688c42d08ad343e27484e709d60fa41f380190a22110266dc4530d9502ee27384eb012a161c1f740b7816e02ec3964cd7904e186a098c1310d6932e627484e7204d32be45d84af1171241e31d86cc9203047c47fd0a70c4122f60f981fb09ce23fc2598caf1179190e321890711fa12fc4804907896612e44834caf8282074a654c0ed084931ce2e184229897412408d4c1988fe2b663f987c09587291c6508ac31896179c63983fb01da2b62561c4e709d60f9c1f48ac30a1200441da8c18994313942758424992f07340554ac389ce13ac810877f15b210046394a4789ca13ac211482f905e0e9a522c715074120be41787b6917f003c28383b4914b198c27284e908f6458a3f6c8a515b21fb455a8aa3049209545548a43115f014c01a817d0641229654e8ad9005e146c1d887c70ef62ae455182d7164d20760779092902f0bcc15147ed84a62a8a3e2cac307aa2aa23bfc4e709d61bbe2bd83e68dcb01541e744d58e3a13520dfc4c1013a0824383838121f206fa345c6a7034e0db2325c05f21bd190e45c88bf117515b6390868881fb1c6c34540b9817200dc01e8c931a2203f416d8cb4829b22bc45240fd829a20fc01b803d192603ec2fa801d196a477c3aa87e5086a03f42318cb90a8e32fc1c9c5190ddd053601b803d192600743ad814c817300741c98d110a4e02e416e85f5239220121edc41d079d08d63ad87ed023e11e421a40b98726344429385f5006e00f400e800f017247bc11787710eee1f9441384350c3e118423186691942467c65340b99a22149c2fa8037007a007405c8c9b05a646e205cc011007a00dc05c83931a220ecc00e8013001e292c52383db0a26184c8e2823519290f6e29385f50a72190c1f68ca30ada0ad411787710fca1dbc1ed84368adb14e42878a4b148e0ac4157835506020bf43e28c95192e09241b08ca70a8640cc38185e90ad9190e29385f5090e10dc3f7877b0c8516ae2a491c4872700f401b80b901f634442d5803d006e03ec29385f50766007411785270eee209c31086ab0726168465443938d2a327205ccd110bea0ecc01b803d003a143405c80fb1926149c1c98777104e16ac30f86630cd215a465343938a4e)) (q (ReplayFast.packedGroup 6 0x272428d82031472119427284e909b613ac1d887bf0f8e1f0c3e0872f0fca1d7441387f50e6628c45c48a5712262e0c231843313ea28041e180b70092229408d905d0cda063c10687392275244e27484e7204e11144894a5789d2139c07d80f91706409c5b548a588ca139427588a5185128c627284e909ce28c44ff84af140128c625689c90406146c1d887c70eba04541d784e509d2139c2318b83204e2dac22f80f90c12110400980171462295c84582c51641295e23b8d83022e18d44e04a3181f2046c0b2816b00e6295a505c16500d927260188b20928700041d8491396d62e2c5cc473b82d632ba203c1150dda139427481f303f61bec273855712262e242038b7d23362aa40e881b5125e24cc498847509621cec49c862f0d01244e10186ed09d21bec2ab844f0d02205c502844308c62e0a203c2031472045427481f303f62e242038b991226112455481d1170606d4231892e880f1bb437d85570c2e19a434084069227466c5be84e909ce113c5c484491706118c24489fe920b00cc01b8abe917b201481c8830902f19a45cc47ed8dea07ec02982fd238a08ec287876705591f1616e82d717fe0b5c4e78bec8f2708ec3b3c27d06d9080e10187668e13422c08d88ef0c5e1c24478476789d213ac7fa42038406364229fc2fd069906b610481b5035a1d9a101d0a704062fc21eac0ef1941080e8538b4307aa080c073803316f6014c03843d587aa143c2ab851d141614fc37fc02d23b114fe27484e701e603ec22089c889df0b5c5b943d5a1be2d0c27783d51286094c37f4077806601da277d0df16f6014c10086fb053e13bc186824089df437c5bd907721c62d0c29f851d058a09cc5bd805304fa2e8c27784f3040513be016807b045e1dc43be878d04be140c277453f96f6155c27f8a9d15e2080a232c5570a7214fc29e87c50fda437c5bd881709fe2a74101846507aa1e4c57886fe88cb14e429f853d0f8a1fb486f8b2508ca250c37f82cb17e1205e29f853d0f8a1fb4232853916f62c9416282d107aa244c37f47c584aa2c923c9c46505722c9230fc2fd055e005c8e243d589d213ac1ea44ef85e60bf45da80f90545119629e853f0f26461c277846514ea2c92277c4ef0a7a14fc3c991870cd21f1437d85570dda1a0430f8a9d0276114445e461f89de14f429f8793230e19a43e286fb0aae1bb43408b9f0a72045430f8817088622f62728905117a478a40bc20103e6060c19c90a720ee2dea30fc4ef0a7a14fc3c991870cd213ec280861f107e1d6c4e480fb185a2c92277cb9f0a7a14fc29c84ef02d6205c3f68943a14e2dec489c053238913be29f853d1226272437d85570dda1e4c34091870cd21f1437a84e709fe2a741018b25028229d423284512336478c36684ef0912250c2608a3094eb19a427d85011611244e29e853f0f26461c33484fb0a0213a42738557204e205c54e8b2508962dba40bc53d0a7e1e4c8c3866909f6140430f88390f1a14e40b587ed214e2dec5da907701f2205a3c9c53d0a7e13ec280853909d2139c3c989c9204e1134224860912261194220802f01e6005c1d8908b206a1efc0b58b7b14ea2ed43c68c028f2714f429f84fb0aae2da43c98b25163203ec5e9479396d21e4c592853f0a7a364612a87ec8f272e7c29e853f0a0214e42ab90a716f641dc02991c505e62ed459280ff05461e4c3ad8b19185b00b408f4c03902e41da5e9c02d02ca05ac3f690a7006e2dec5f8805323b201b4072820296d311945b48b24973f14fc29e86ff04a62c925b7c465161300c485543d5976a0f545b549c989d213ac5c183d518591fb627484eb14ea0f5452b47c58c2e1bb437d85570d0246a237fc4e909d62f4c1ea8b6e840713a427587c4815b005405640bb95862c2454e8a9109fe02ec571820304922e62101c2e30dea07ec17e8203180502ee05d8a9d05fa3e64285851123b5080e17e8f990a223ed205dcb09153a2b0c05d817d0492095452b40bb96122a7417180bb153a1fb454882030dfd1fb627f8ac304922aa237fc1050dea1bb40fd8039028a07341b686cd236a0ac2101ca9d020a13fc0f981fb0afa453c13687ed00222e7a05dcb09153a0b8c0828cb9152213fc37f86f504061bb42738289017636445548b8316fa00e40a281cd17121b345b9848905b21ac44e44d9195860924584ca9d05c6041465c8a9109fe2b0c37a86ed09ce2a8c5b28b4f00720e2c5a48b25161215f459b8fb5164236440a281cd16aa1b3424486b1132d36460be824f14a12c9627484eb21a92c26273838b16922c942ba851919722d3c2fa876f104220e4334855d0c36170c5844d0f811209b263dc0390dea07ec0828b27003602241b64c738e861f4a512c4e909ce19bc2318a249633115454e4a91953a13fc61c8a9095e305f40729092953b13fc54e8af118722c62629c2fd055930e627284eb0bce314a584c6ab0b3d2bc65748af116122c7461c8ac31226147440a873309fe2a740768ac315d2147448984e509d610a433485c30ab92c2627f8a9d18e6142429a8b0118f60fcc5844c7b89ce13ac04583ee95e315c42b98b0901762bc2639c4ff153a31cc7e28b0098e70fcc8cd8b0898a703b42144c3989d2139c2fa85f7161a409c57a4bc389ca13ac6544ba58b22186a3f6c7ed08a22afa548c7ed08aa2afa27fc4ff0efe) (ReplayFast.packedGroup 6 0x1a9442d47ed8e3e42f23e2c07b1f4d1f0629283b08e7712541f647398cbe45022a2c5430a8a1c0a384c64505f103ae00c801301d6072c05346df833a129a336c1f503da0742332c54b07a1190e02c82048c13182416382c51bf918266e382dd1dc917f62fe8ef905ba373a2fec2c7058a38322aec0b5049209145ee44f183f607e426dc60f0561124627580c50409123e10582150422219a244c48907fa0fcc79a44899e5a0fdc79542e185420b821c6c71707191216116872b09f1120e049849b07d9119e044826e88cb1bac37986c886431c643404203843e0eb20d6c6350d0d059e10681bc816f00b416e88fe80db0b741648b2a808f011c22480b700da113c62b406d8406118c2ab84650406011c03680b70a6a080427481f303f6113c22a8a9d03a2059c8d98183150e05ac45b416795a2009c04e816723662a1a0b3c04502d60f0c6398066816f080c036804709ca13a40f981fb09ce12b405b846308aa07440b384bd096e28820b3c4e509d2139c49e84af127d02de256806d008e112429a81f303f6155c56684ff022a074408a81b5040213940f984e72366060c39d8a8080db155c02382030892113c22a80b70a6a01b48cd8c4107ee30e462f40b78a6a1124227845500da2a748cd84632366115410084e509d207cc2738183016e29ec0b588f7095e23e205bc4e509d2139c2448a2111ee12ec87c8a270c5e286a036ca9d2336080427481f309ce13ac62b8c4508c646cc0c18a8702d623dc1ec88f2808f02dc2ab8047153a1134190855709fe2a74101840700da22bc0d68b2b169e059c231860101fe2ac21eec7e5086906b628d803107621efc3f282551502297c231918a82cf214c52840b78aae011c54e84ff080e3e4c17e80b71546094c55a40b78642155c0238a91153a101c7c982fd233602dc5f183f317ad02de1018557008e2a7422684071f260bf48cd86fb0dda1a241298b4f16922894244845316a901b637d85570dda1a24036866f17862ad2036c4e9140a118c5e18acc80930b94157404782ce101c05b805300c60c84101851b005e0ec43e187f50f8e1d743df872f022a03bc0248463035a011c242866f00da13c41ee8b4f1776102607c82c521150f7627881ab00c611141ee80f30032422c15a9149102e0b145de81b50fd901b610081f3030a2f64036801307b9011e2038321005e080c28d83b10f8e1d740b38463035a119c23a8046835b048c08d82b501e603e41ee8bbb169e182c15782d105fa2f62023c3210406146c01783b10f821ccc232855d0e26059c05b87bf0e5e04542738557041a06b40f08047104610240598483097e12cc456862f1155120e1c88483100e1fe424741ad841a018c08a84db035a0e44403880d0ff21d3c06c8483031e124436f8738890708040f984e710de22ac0c2834906260e3444741ad841a06ac08a84e909b6139c25681b5036e12fc2598459204e0f740798483211622ac0d68a37058a28f2241c6ed09ca1bec27386890c5e190c456834921da27b2024c115040611941e1848308fe002402480470cda1994337811b041a12f410084e903e60e341c8880b101a1e6c3a782fb01b221b4444888d08530cf40c243dd89d2139c1dcc6090881059e20380b709d2139c0b281670c12110400991ec82cf02dc190851b005e0ec43e0873308ca059c23c855d0b8613942758bf482cf0ee405b8321040613942748a010a3600bc1d887c10e66059c3df872f08ca0ef41e18047001211ec2ae85a70e260e4440387df0816170c3f283dd01ce0f6421983f515990f7627284eb08510ee608a84ad08b102de190851b005e0ec43e3875d022a02dc1dc84ad08b2139c30484e9088203cc813816b14be29441628121036e29a21dcc0b7077211140b58a86877302dc08a81f30402060c10183210a3600bc1d887c10e661efc3f2872f09ca13a40b58a8108c603ec5008213076e119426d86fb22d205ac23b855d150228d41de84350b4e1c4c2fc85fd103244ea05bc11503e608040c182030aae0c8428d802f07621f1c3ae87bf080e1bb427284e90df6139c27588e711d2239447587c50e1202dc07980fb01f22eec477860b0d1218d45b040b78772046c05b872d041a063c1ee84db08ce118c51f87fb091d1c2608a81f30402060c27288eb09ce23a427488e7005e0ec43e3875d0c2e182422080f30e111f1608a84e909ce12b425984590236182407984408643080c10084e509d207cc2738913022a0c84537818302d6239c47488eb08c623bc607862f088a23c42588c128643244c27484e7120a303c3048441167a03cc009851d005a1f144d1840700a605941904905922603ec59e851d005a24148ec8bec920b244c59e8905157e1f14203805301ce282c016851d01f6268a489c2030aae13fc54e8abf089a303c2318453182613a427389ff0912466c60448a58c1618fa40bcaa3036a2d523f6caaf0fda290a245c033091513c617284f08f271e4c59582d717551e4e16282c1166d13c637a81fb0c160bf415782ad002e1e4a245c0531255101e101855709162de420384e909ce13ac27f8a9d1552112c8cd8b8316fa118c4fa83d913fd122e10184650dda1bec2ab851b1392229427f8a9d1552122c5c18447089a2e24340881709e1122e23183b10f7e1cbc3f2848b07861dbc02085f50c022e6463d8b6a914b)))) (q (q (q (ReplayFast.packedGroup 6 0x261a31cc7891c8e18e466047898f1218e41228cce8f1333cc1238e908c7309441258e1e84f309e431c8c028e271c4c7568e79048e347a389c71319820924667471384aa3de213cc90704f244ec7fa42798dd6433437c907920ba1e2413c45c18a96104c2e0427986262dec14587ed066e44bc2c586f30dd6169437c8da111da18ec60186cd0a16360c256841308e211ac0a381f512123f8c1b682590e2627444d48a0f0c8a08cc13c47138e261734419880f0722083410988b496f743646c886f30df240e45bd8351052a0a0484d836d05c6415286cd0792072422a86ac83521b13fd686a8422980718ec6014835906a3fd2665ce4b07ea393a65ecccb197a092468e51419a8e091c6ab513b845241ba897c53317e9445e6408249191d44266a3824f1a6d43e6739824f1c3540e62a69039050a08a414a50f7a3723fde294803121ed384e70983509c3339ac1278e189ef3387c1278e78863f0cc418f89689d1f0bc4709c2fd05dd33c601180671fee08ba666c44f0d9d331628e8f78995b384c6628cbf195a09346594cc5998a094c1228ccc998b33146784e139c26095c12582511c39384e7478e13049e3912747c255048e3a3a876c5210a3639e2874c51d0a4614a47ac50df8a9a08fa86ac5bf052940962a69024998b092466250bd81f203ec67150ab8bee188265bce5f1c2e093c65b508f8bea1882845d08b1a0232d41248cc6a117422c72a824f1c29422e12382551d3141e62a190718a56159a82ec631064140e61428295047a0cdc8374c9f805a327a736c521205136467368978917722ec6c850358de61bac3674e6d92220dcc4ba4d919cda36424f4c219042223aa0b3c18f0966059a486c715074d23864f4847911c11e2637986eb121909e617d878904f140c60b58dd4a05f18c434150178c621a12620d09b188241c27fac7150b993fae4c3847b118d22ee7368211041622ea7f1c2b305c63f86088845c90cb451c26c418186fe21940c0481f96f2144a3d4c1f503fa025c7ce438f871e191418b82a1103e1e843d48f4f8e12077c1ad4f4b89961b226c0c2171fc121566c08f4b10aa100c1ff8f4e9fc3027425e901690cb13044324fcb8282075a7e1c4c509093e9e26886cc9e471c4479147898f121e720dec3830379241e37986eb09a2241a43ac211040e21d275fcdd51d7e0b1471c432d8e2e0cb27b6c4c70d91317e1538c5f06d52c960258b249ebb00cc0374061879201824d7c477135d26b623d8479135905360b2814c9e6b041c22b492586f22492795c6f30dd643a2791c70513e139d61f883ff1b1d38d67928d6f08023c3a484c6c7088e0bba481c375124923ee4848e3511f6240a71ac47b08f228a247dc47511f537de1fa8df69b5f36bc1648e349ba30b1c6e840c18182018221ec43d08dd39b610c820d042622ca733c7391b4136ae2a583cc9b07141c6c14da1a2b645926c8c8e1040e24a25eec60b17b9363623a89dc9b0714242e04d778c6e11926a4c57f07d532be04380850409328601d80a498f716041364c7381220812093cf9d024e006a62fc1f5061902b600780ac97bb2f7422e41bd8d1e12e40c781bc837712f40dd43a38a86159a0c0c20b06fa0e8a093c12703012e0e28785110b811d964ad83d912b906f60de876520c10c961928962921b18ec5c1437186fa0dc4486491386d2244c1b54c41834609b221dc43b08dd30e60fa8fc2985318d48bc414580720512607c5770b35300e37986eb0d962fd62bb859c946b3ce451a8f3097c70e0c4874bdd8c2a144a5ecc155068241b25ebc5a308e12de621d9056866706740e8432d84320df45bc4327865a0ccc19388c0865b23141968956922b0e0448a4a2d8dd61be451644a9899e12a25e9c09d12212ed60b0831097471bac37c86809027204c1c84ab5867e1a0a2fec5fd156a39ec5cfc2c905ba38ca5c9c1eb094d2e2e10e84909707135c3664b7d854e41c25bdc2a720e207d41884b79897a40c25b8c7172061211e41b8846956b17f46d646098c122ad25b7c3d913092dae3cd82fa96d33ecc0b1486590ca1eca5a5cf891ae235941f98d6896931acc3578f22964b15041e24b2382c20c3a58cd1bd0ee928ce7b48d9d07ea3d62516c6330d0118e637986eb0c712426519890908ee28b2584c56b159b0d2403a4ab59cce36ac1648e2a956323641884aaf9cc235241fa8e6c9553069c1b74a43948639b473083f11ce9284e02f823e91db23b4509847b1419297e37986eb14bd01ce008801500e52a7e029805106212a460078b70829f1ed43cd814e951300447f14a81804232da53dc59112c929d67d9814494df135c0554a5f89a21b2252bc10b0881290e5218e5d07ee396a521c3f307fa39a251fc05523d528f60cd836a92ef28f41bf837112ed28f64b9837912fd28e66bb83f31ae928de51b8e5b07f634fa51bc40107e6350251ac3f51af928c604480a8944b3d747b683f51b41286e08482ae93db01541e849c9802a09b2489c09104d92416285850705fa471400b82b291ff180454f48f780523f2a479c02916951e46160879091df15fc6c648e78a3e2e4a45bc2db1fc122be8c29078915b0e6c81744f1821a13c2455c51b216903f61cb80fc911f0ba4544488d804e477a444c0bd222d219e10a910890b700c4591481786f645ba405c221225d201e11390148ff7) (ReplayFast.packedGroup 6 0x42ea37fc4e922310d7630782b283ff142c2cc41db850608fa06dc0fb0dfe0b5c27e91e681ab03540ed80da83e307c40ff8182831b0dcc86e818d06b9211634e9040902f08f411d850d139101361bc804c8f4f09a40468c728f430d1431886868f3b0cfc3ccc6550d111e5e2bd83ec8eff2da410247578a5214747874709a2b2267a35ac50707a51a4628685090ac5180e39c8a13164510de32a830c857344940e7416996720e64301816905722bf421b8baf18de0b743488952886f02d41cc82c5086e1916119895285732ce40b48603016a0e5c1cc9143175e10dc1198953058e0ae4610888f179510de1cc839b128e0a844a4416982d22ebc5f4860306ae2e6c8808437183505a659c80b502d22bf417191b682d30ad43488399072e46fc60580fb02d22ce405a81ff0dfa0e6c1ca824905260a54210846f182a17844b7864512d91a461cc8397237e302c07d8169167202d40ff86fd07360e54124823305260a54210846f182a17844a8894f0c8b306c23b88f28c07180c05a8397073608cc4a5460387320e5c4b3453b881a28fa21bc39720c6469c60283fb1575101e1cb839905c60aaa1adc40d07d5078e0f18b5486b313a4275924483c72f0c0f183d5150d078e5688359188a00a40f1835b182614bc27384eb07d20e3e00883b486b710043bf8c6886b32b4401481e3048e2e242a4835907ea304a1acc52f1f3d0c5e23191a485ef02247f242df8a5617842cd41e39586094c12a824917b62a1c023840718da078c16f82e185ba19a48cc42df962213fc5788ad083c717dc2fa8bbd1972315a0efcda31c6e3f3c71741a18bea10da0c9c28d084d06460d08112809b0c5c15086450d221c1430c87990f2e211442882e105be19c435b86b5005a145c17b87a7102e06541ad835903c2077c0f18191032615cc384838f0f3a1e8429d825504923d3c08d87550eae1fcc25d847f0ede1cb4301846300993d3e23c8f4f0f9e1f2c3f5925310293d3e7a787ef0eda494e21986029e9f1e14006825f009a16b41de42f78c321a4438282a1062e1e6432288450ce21e5c16f879b04920bda3d1c22703091e663cc87a31e9d49460ce82210992074a927c65308d5493631986270a25492e1cd85bd0e0549162a383cc834b0694922521f8066487a924c08f07d5491e10d818290b314c42cc47d5834e1a9c1b547bb86921f521d2c8590f760e9291cc531247149160d0801aa4870d1c0c3524183ee12aa91fc447187d48f634f86a30a2548ee29386b105b2423a894d129077d488e2929222a43711f490d9220a47315ec28952378bae1c0a2bac4e309be020c2ba83dea46b1c848fa523381163f92918cc5d088e2c5a917d03d17d54896912903aa45b022c915c039015148a604580a895b30ec456c847ca44f111c565522584e60a5a84cd0990761488e1d89099244317d426f84e10861487e045801aa43b138426e816b08fe484c90dc7e50fe148663fa87cea42f05ac23f4a3b89c6138451d52158fea11fa909c4df09c203ec2195211808a0efa040c77d010209840c8872ca41f01a4836520d881a4812905c72320fd2dc6357851f0b251e2e05e878a843308645b852098732195438151d1812a4742902c05f2409481e2b0855f0a253df67be8242910f23540328886a40b154c1e852038cb611c22b4c50d0a1215a2900c60f055946662939198a3ff019445a460d8c22183438144738cae1c0c3088472a3fb15241204847908e4182303c6070c0a1c0a8fdd0070d4a161c1b650b7817a42da8fcc6510c9e144a8b8c21522e147de1a3856aa1cb0d0487251f58ca61a028f9c21500ca45c68b880d8a3e31c6436451ed8ca608b41a48157227e201c0c2803522b5210e31283208abb0e641a888430aba2cb28f1c65308e1477e4bc8331131547661e68dab2393153c38151bd8a8a158a8cdd05503a1461e39184f88f0f418c14443b988be0ee422c45cd842a0e922d4c5a90b9a1e1c13d478b8b5a44143c5827aa30b25644bc837f131945be2888f98a2d304d40e941238b4e048a53bc50714ed4596821829c9077255441d8964a2b70154038514f8b060f9a897c5790b352ac60b087391fa2284c55850f98c761b42876c62f064143ae2b0855f015d437e0aa83528f171f843c54047808e2b0a091c71521d60e8208ec123000a0472584cb09053943662a385668b9314ac286857920661592249c3d90b4e1c1c2c884b50d1e172441987af0fc2124c0f0840aa0f303ec07c8ed4816f149c05b48b78a3e22da81cc5d5225d403629490ec9cdb162c7364f238e1e3c8a43ac20f10e910ee32b843a90bb089c42e4ff5804a1f02254c69b09512de632b8b789647197c5914a138aa6284a246c4e3091908d607d82349fc716fc2d982948ccb104c3324f798ba641e270dc24d04a6386a74dce93049239226dcce8d1e3e092472145438a8614bc2b34d838afe0f9a667ce9b1cae09247a24ccb81220d7c08681a8997b01543324c8d80a6437a13cc0ef04f1300e049849f035127464d481b313a12dee6658d3c93df3a5472582491e5d27466d48db9049237d24d4cd511a7e09246c242798bba09e2484c20b101d241e63e8907037209548844907a11632348a081b31b5a091c6de48ed997a43e412a82471d5515362a6823c91c315d48068830906b23844f7480f906a24323c4c979071a)) (q (ReplayFast.packedGroup 6 0x182407184268097003420081911b8a100c76b83fb1da6163c768854100960204202809f1d62161c04a91d10e76121c83c8ed508c630d41e240f5812a161c136409f8802003476c85eb0802003404084050b1e3b440258541013e1e0c3e883c0813f100400684031dae3b640c88dc5004e163c7688081080a01ec1fd8ed3081e08c412c828901ea46ac3e28275013d03d602585410e621f2c1e0409f881e05a45d980f320f2125404f80ef00ea10ac2b5829b09ea47b43068440813f41e40798405009615040b48bb319c2027c21584ed09ea18340b5844107821184069d2150f9d027e202804b0a82009c06980f5013e1d1439783c081eb03d407b8bad176206bc0d987690f4a06544c24081801a10042c78ed1009615040c88dc5004e2eb41fd8ed31f6e3ac403d85730c12109c06980ef19c205ac033873d0e821df439780810e5a1d1c3e283c101ea027c13a8277035e1232304c00d080217ac76c458f801a100476c81691766100c76b83fb1da610348f5801500ba0fa424d820509ee2db228ac08f08220fa20c8c401001a064476c45058932453a1ddc5eb0ad50646200800d02d22ecc2018ed707f63b4c0c88ce1006a14147cf850907751416006840107f63b4c0b48bb308063b5c28683bb890603bc2f5842b09ee43220c8c4030802003476b844708a63b740c88e2908020034123858d1d050646200800d1daa17d428f83fb1da6142459f8e291da2118c02283bb1072091c1288e831d823f042f5846d0ad6280c3318ba4801b100c0c88505080600340c885151b9e368c29782471b6616362a48f9e8a2b14146e79195193114167fd84510a5e3bd20c8c191001a100c28285171b9a113c2218dd305c2372a282c51708aa11442258ef705c23bba1ddc72f0fca0efc2188405090e0f9a170c4630a7a19a42fa83bb00120f0c3e7872f0f96209c41088150b1a186a0c8c00d07f6100c0c8809b1b8e114477041919dd211446e4409b967e10341da800f0022470c1e8400d87f60034008809b03220ed42978ee3167e3baa0c8c40307f60034008809b0322009c08a83b50a6a0b8459f8b111c561824334850485c3009c1708e2c8a0b17d48cc4191876a14542218edf167e3b9a04dc09b03210eee2fa853d0a3e118c33484350fce1f94399883923ad0646411851f0322110c00683fb1c5e38b407d85f508c61d0c04a84351962388c3f591950ae6141429e8e328137208c0c88443001a004416e88050ee21ddc3b987e5104e1ccc4b789c901f617d404d858f077610d24e4cfa31de125be28f8afc8b1f147c2fa858f211d208e0c88443089e0034779874319d210fe00a80111fb9064600680110806064477b835b8a6a0ed20c8c4030a3e06441ad852f1c623bd416e88050a7a1ddc3b988270e6619a44b7419188060114718816b104500361fd84030322143421f800d088611247748ef702d62a1c77080451c62208e28f8822801b064428683fb001a3b9c4e48edf150f2b447d749c9887e00340c883fb1dce160c2bf8bb91776142428683b71c5e2a1c1288ef123123b0a006c43f0322142428683fb080600341da800f0e862c441e8840d1dd2113c776474382d603ec013804508c61d0c28089c907852c46770844f1dc9003621f816b01f6064401383fb0bea23cc588800c8e8705ac07d8027008a118c21a87430fdd00367168e2b0b0e388c03d800c9623142428683b51c5a2b46007899f881a0f42006c04508c600343f78434887f100c0c8850906b6110c22791b319c602e41da435ba36633920c8c40303220d6c8d9843f19ca110c671443f86b6267c221840307f63b9c1f5840d1dbe01141f684c5089e3bcc28f816b150e10fc77882dd19e2034c55dc5eb0855267e20183fb06b63ba477783eb08922b44206851f1dc205ac0228e3110470b744028cf10ef202743ad811c86b706441fd840301f60d6c77483ed07d646cc2438405081a339477081df808a118c0ef435b889e06441da80b910460fec4cf8abb1dda0d6c7724abb82d6413a4cfce2d06b638aa411c0fb07f601144cf809b104638b24cfc0451dda208e1f683eb08c6121c20281dfa25210ca0c8c3fb080614d429783b30322006c02081df1dda3be456883ed07d62cfc7798487080a3b9407d84632099077e1d981910036010429783fb0806077c21f88050ee21cbc41184431dd23bd48e68514904714bc7738ef107d62cfc20288231dbd14567748b3f1dc110fe55d8e2e83bf0ecc0c8801b008214bc29a811507f610b404d8e2d07da0fac59f8487080a077a04dc0fb004e0b7440288f701361dc20c8c52f0a6a1454283802707f6100c21f81911dce38b477582e19dda17d41704191802e03cc08a83ed07d6121c0c8840502b60f4c0ef8b111de63be4772853d08c645720efce331c5638bc0ef853d08c6267c3f34b1185ba20143b887770ee61f94413873303423bc476f8afd8cd214f44b7443f888610fc1f68ee891e70b744794ad19dda1cec77b4abb9c621cec7164a87804e05ac12a8e2b1c5e011423191a501f627263e987438eba1d0c08d809d00cd267e3e583bc92df4754311496d8a5a14bc76e4967858e0b6416e8dc292a3254416282d71d9d25466f882bf1ba5253e32a90e49297435c06a4949854e428235dc3830c321aea3ddc7250f75223e22781d290a346b415f877d0ee2) (ReplayFast.packedGroup 6 0x30260728bbf80662efc0384add802a01c255fcc6305ba2d3a036c06d163a2ba41638af480db01b45e382c516c9291e288850b0b390e3e52384eb09ce0e3c1f384e50bce32a455f438f8bce0e3a563c00f177d163e022858e871f0e3c55f8ac715ba313c1f88c1e95bb0ff41fb8c08958f14247e24abf957e2b741fc8c4e957f100c1fb8ac6871f142427384eb20420fa41c78dd1183e100c55f4dd187fa0ffc56e4c5f861e0c4419c82b0950f12ec1c649039206249a186c337150e317c18686e71c5517962f292369b5f36bc16e8dd0a02f00cc89a478d94261ce22c7c46302d603ec23f87f10e5e1f948c7451f8bee147c35785730c4220e43be878d0b1d271e06480cd2295195e32b815b08d92296296867d114912e648f84b9138d403686f83109f5f194c34245cd842a063c2e6480f8b22203a7d1c43908d93e7e7ce81828c8701743214763813a1d8a7bfcf3707ee3cfa36bd13703a1035e06b86d722361d227a8c21b2102073a7a7c2b105793d2e18286609e9339641648e269e87086c0fa81cf0142028c7ce48ff899a067447f4c398872451c2658c389e73015465e465788d61ce432b82ae8d731c1c2c886b89de7131427c81ed228d18462a485668a97152c8e4432d86460cb224bc611092e11024d1c02d13453a7e1fd84011d3d0a863df87c70efa1dec8d582a121753bc66ee82491b493bbe329856c9a9b35341248d6e8baf175c2f28b8983f22e225b5c50b16d53bae383910a8d6f12d435b415d8e4a057276dc69b1e951ff601487fc97bb054c907484381163282327c64f1085101e082840683031c2c0c04b6b8a1e2f723dacb6b0f69357676d800d1ab93ba610a87490e9e40643db884d0dae0e9a773c71d221d09ee825901b04f53b9632a90ec9dc71ee41cf4ee18e4e3ffa730ce611a7923fe10d91688007180400188fe9dbf087c8914ed782ae478a76ac62f0d0d3b4e05991709da3169c4074e919d223c941248e46955f2abc88b8c7e9213169c4844ec3a2ee04d41a94eb1865e47ca730c2491af538be7a18e53058e3b2a716c4bd205938ae0f683ac9c471ca41d64171841e01940b84dcd8b720a226e5c221218d2a1e37886e9150e0daa6e4c36b06ce371e2c28d0e9b8b09f414a4dc3839a36ce04590ee9b27284449984b9141136263288554989700bc07d8c4b0761338e4e08cdd871a26da65ec03700e132e625f838c98e71a84352920698df033c1a480c50525036e0d980da905f1c544174c6d8a561662634c0ef0539315e2f3842a988b1c648664c358e4a08a41d64c218e3240ba60dc7250405305637986cc982709b41b64c0b844a41ba602cf8f1ad92fa637886cc97b73d546c283f91e9928965128d931ea20fec6c44bcb89123ce479883f11e812436108890c82cf045c0b34bc386520cd44b14bbd8e52080a5ddc6e707590a9630082a49773086c0e78bb583ea06125d9c4530d0d2ebe211842b018a10625d6c4d70b412e961fa8f3a963f0b5c41145cd963e1732408c63502760d1c17846b787b22042347c68f0e161ada5cdceed1ac20fd476e43dd907200141ee4b8983f61c0a3c7c5e705390a9607f8357054a1e3c8294b6983360d9a5aac6f10dce1a1259cc719202d2c4637886ca92cf085c06b495192ce25423a9c70d0166169c2ad875295fb0c141204ad1858a3372557d10904aa4502543c1eb075928de38988ed0d66422a4e4c15708d9217638e885c936b07d40f681d28da707bc144430b819e1b4a0aec33f0caa0e64186830b04020574812870292df0d04898496d8436454a411ca37155d0cce10d8332904314c42ce48159bde395c16e8f489027204c16c89509027204c6d882c31b45204e16082db1c6d1e961fa8f368f3b1b1436087028ee7270423d88d4841b083425988128ed7153c32981e88ed316cc65e47478aee15e438147458caa45ea3a1c5090ed510f6329843c8e831be437586888c5b43a48068e610a2e397a312c6250c5a144a39ec7250f391cee1cd80c70126081239bc6530cbe0d3a399c71f23811cc66d682c11c651cb63348e928c1339143348e488b1f0d5c4da8260891b1b1c42c442f82ae0e46329846e84ef0834259839084eb49348fa41af82aa3ef20d0d07b0239065643e8065118d03de32f8bb4813f1c7427c404b87520a7200fc2471c510036200800d009603dc00f80f1013e086c0c8cbd310f9007e00684010096007c07bc0f719c1007e006840107f63b4c00f809302d22ecc00880ef2191027e039801f801a100400f8e8300960924714401f801a10041fd8ed3241a3b4411884031dae0204025816917660644286907509060fac27a85ed082210ac07880ef040a3dfc670801f0f06027c11d825706063b020c8c04b001a10041fd8ed3241a3b4411881910f061df43b8801f19c2014c07780711c5200d485d8dc505ae3b1a00fc7d10a7a145c2018401001a3b5c1fd8ed3003e01148e791a5080a1e2c7db83e91d62125403d907d1daa10bc39b41918802003404f90e319c20034200804b01ef0954714409f801a1004139827d0f8a3ac2025c401001a100c76b83fb1da63b640c88dc500963a0c2a485eb0ace14244b68e29100a1dc43be87e5013e0fb439d848720f2068476a409f87f610040068ed3002a025411f8eb104e61f12040c58309320fb2025c00d08020fec769804b0822))) (q (q (ReplayFast.packedGroup 6 0x16826e4c0891b9209a2663ccc702d636da57ec55115f93f9e7f3859aa06340c467546318c6240be38c86ca82b309048928159040940960fb81ef03a5405e0e581c50409384e7098352a0133c1416e8dd4a00714cc8d94fe7a3f21bea7edc6c30c0d3f66299859c9f8f05fc0bb8a4a9f7705fc0bb82049f730b746bf4fb385aa39627caca4b0151090e3b382429efb03a406e82049e933e747f3431b9f2a254c4ab831b12c51dce3b989629c5744fc5cc4097812e006a66bd23d094532be084816298e7148c2938e0e98c7168c2364c3da43211f2612c7f508f92ffe049808f11492fe616c82dd1bcd2fc630782ae87df12842c183ee97db0d94137427186ca09c25f3c69b03512f261cb8c7309cd2f1e1a487250d092eae0778cbc9733262c4c18475130d2dce0d1819f00352cae01c817302f2292c59580a70382213a5b6c39902aa08123a2c3410e892d9611180c304092d7e4a88f491b4d2d3e31a82f09687069c8314b3d87c21a8c9208418861b0a9c1864b378bbe2cc629590d89657292c01c8125014d2c8626291470dd213e258ec15703092c368518288961309f407a4b0580b6015c1024b01822218545b04afb8bd603bc58444098a52102257cc52521692bd60e0820495df00d45344ae98122081255ac65515692b8e10f90ac958726242c8898c95730b7487b4aa38a56411c89746438c8605bc0b58da48c8732cc0b68c92808f011c3214a9d808e44d254bc047202d152e023854a8daf011c36b45e5808e179253ac047240129a60238a748e77011c39d4747808e1d1a4b6c04712d91e76023879c8eff011c3bf47a7808e1e9a1aec04706b9295e023924a88e7011c23944db808e136a528c0472379292e0238cae8c1b011c3064607808e181a4eec04723b126fe0238f7c923b011c86445c9808e1722457c047241122960238fd88a8b011c2a240fd808e03f2307c0470c1d21ce02391528217011c0854871808e44da427c04720111e4e023884e8ecf011c83a4735808e22ba381c04720651bee02390368deb011c7e346ed808e400a27fc0471fb513be0238fba89d7011c7dc44e9808e3eca273c0470e050816023820487ab011c3068a56871f011c0e08a7486b3011c32183d0853f039c64b420d81de139a100c05321c107ce119878a808f0f5402341e3868e43020c7c50f0a16159a036c18f0419011e023838f03c6080437681f30df601b414f868108a618d40c1835911a913964ee847711b90d6602384e509d226fc23b89c0853f011c10084e509d207cc6d08183027602ee4df89c108ea258a036c4e509d62db2023c0bb053e011c561824900d907ee0728a3080db02ec0fd829f008e01b45a78ac3071e078c2278b3d0a3621cc01783b10f7e1cbc55f8870853f0d6405d838f03c6247415a829f0f262294363844f09d607ec51f806d09de00b416b8bf917e22fb455f852916a113be5a78b4316be2cf455f8521005e2d421acc91d03f60a7c3c98af909de2c8214fc0bb071e078c227845309d607ec51f891d00da0a7c5748b05161a2bd458080310a520ec43df872f157e2be457741fb81760e3c0f181fb14d2294416b8453149507ee0fd8ac30176093c02341fb8176247433e838f03c6080427284e903e6114c0c18da0817702ec5b28bff06b20b5c58e829f178e2a7448e838f03c613ac2288c25006207ec54b8a3f187a45ac3df872f157e2be45cc41fb81762d945ff835905ae2c7414f8bc7123a0ad437a81fb048e1d9c5cc435985ae0a7c5e38b1d123a0ad41c781e3158613fc5718039039a1cd40be91ee817702ec1ac829f17562cdc16e8afb153a247415a838f03c613ac5518035147e05f439a8bf1039a114455c8bed005245ac3df872f157e2dcc57cc0530b552a8e05d8b3705ba2bec1ac8a69166e0a7c5d5891d056a1bd40fd82470ece2dca1acc29f17562cdc16e8afb020a247415a838f03c62b0c27f8ab9039a05140be825514d102ee54e85f5123a0a7c15a838f03c60b6416d8b2b15d2041457c8b3d0a4a0d6456184ff154607340a2817d0cd2294405d8ff516be1f0c3578cd686b30b6457c8b3d05b62ba414f8b2b123a2f243df872f16622c842a482fd20ee0d625e4c525053e2cac48e82b5071e078c7fa8a51006a05f439a81cd154600ac1d84b3185b22a742758359147e2afc5a1435985b2294454e8af9167a0b6c574829f1656247415a86f503f63fd43df872f06b22c843b3c2fd20d61d9c8a14af985b20b6c8208ae8953b01b45a78c6305b22fe2036c38f03c610b4222844700d92476812891d17ce2f2416c8b30923b247457c429f853e0b0c16082bf16ca0e3c81781e290e70e3c0f1845315390a7e14f87931c5521c68538b4290db21c4436847510e538ae14f8e2a8fc7003c3f15041871e11440f14e2ba08238ac59b5041923a2bea817c45315d140961898af9123a409448e8b65059e2cda812c2d305962ffa48ec38f08a6078a25cc4b9097e12c448e4af9a04a40bc57c82cb15f540be16882d7179140965988ae9059a2cda7fcc32906462372715d1e117fe0afc5e34c1f9422307c478400386ae000a6e8c67d0775068601781a086b32afc1ac8b42957f118c7fc44e782fa01d2036c4e709d201b48138abf161932a629382c72155313e33183ba9207240c49c4c1f88ee281a2d6c0ed052d09ee05e85ad04f5) (ReplayFast.packedGroup 6 0x12f449c5169863a31b287fc6dd21fd2ce68fc8b38a2c70c744d8515da3c629828a0d15d12f11b3638c86cca1d707bc20c4097a24a025a874cd4907d60fa4351904ca18b09e43ce4ed38aee26c25bac35f16ea0aca32ec65d21c50c7628685090acd0a3e1478969063a23121b0c58506c209ba766c6f10dce1a02734c3270e0527561c089d49cbb14c436187470b3907fe28881fe9cb7117c22e84c50881373e72d82d7057e373a72dcecd058a37b26a2c70b1da535068b187549a7f35046a28e5d07f234fa6a2c3f107ea35126a0cd411cb60ffc7344ec38cea1d1c9264bc98e422f2262fc15518bd147e161851e9c630504761426b850e09aa35cc4b50d712dae2888b6a967b16dc59e40498c1601225b2c39b16c910f6309914082b7056c21e476784621d9a170c51905c11c3638690c481b700b406d46bb8e0a1aea2aec3950ab92ac632f8ab08b93086c8cd45778aee17226fbc2d705b2378256ec68b204d27ce04680911149251622e845f099a1102494c01115b9045e1038116923f2514494837f0702247a4f8c2d9058638c246ac32f11a9272e6fb837d070636344f949b9802a08fa494c9b9070624a24a2c94513e20df44e550d7892a409a852c10d0409067e0cf8f7c8d071c84341483d99da100467941318e1604c441e436186c20bba6fbc92f08ea24da1b9c37313b1345e10e84cd03a9322e65290d697c73b6c0d446ff8dfe322c1f98c908dff10041fa8d16892f116408583b8864f125c22f4325864e232c192897c8b2f165c38d90a5015e1bfa4bbcdf709cd24668758702919312a44c9483b92ee20ea13dc69d04f522c648c8be312fd086646288c911620862805d1f921d93e0e0d78223160a2d9411f497b8e361b3a48ac91512f53d0e2da854c918703048a545d7973238ac3788df688cb0cac198897c8843024c1f440a38142028c00d42918e722982147c32f0632230a10cd1690431037e210829101be25e213dc63b21d1037e13d80df2016088c148828f1732055c5bc8f4301de293481f834d025204e41cc878d0cbe3f445b08c5f017e3e9422684470d3a03f42eb84649e87088c09d80ef207d0cc6191833112c509ee13d915d01be402c5cc8157026a45cc7e940df81be17847a190eb0c5e43a27a1d00b04f63d0c48c88111f053d0e80581351e8645ce0729173206d037e06f917b8c9e18bc87686f10ca2429487440df8e42402c13d80df22b93e0e4b283811215037e06f8f43826a3d0c7e940df8446039406f8f82a0371a74874500b852225e421082912016406a8b8c69b09cd406e80d8987122212f43c4500b8bda10842f3829122e2402c80d8987130a12bc3c4517188420a4480d898722d72a1c4c651698976233248ac91513394586095813d003522c64668381116145764c68381122124661bf837d123109ee2f5827b01de2cb280dc979065e231a596cb2d202b3a2472a82511a013a26129825719692cb67808e3904aa33aa20fc41f1c7238541268e54883f3a2412982451d3109ee148828f165a107c21080ef0bd6405413d908b14260c147155015965a10847954feb993a36dc1238da687431c441d04b2d85220a3c20f842101de17ac13d833b0682422c1188b2c84f725e44a6896b130e09ec4c04a61918e261c23b8982949b40545cc424b816a2984125824514992cb64bc894d12b2231c4c08323042242dc80d839e863f0c7c4be831912e1298605a8a61048e2cb219ac33512fa0cbc465433586620cd44624f2b9fd6262a58ccb19045d35de6bb8f2aa2b308c411e8767816a1d9a795cf2b1949454e39085db0cee2f223c6c78d01ed364e8b08d929d133a241248f00a28f07540eb80352249450e7298cff04aa3cfa8a0c363021a0aca1b4c36d033e2fc41b44f8380d201ac8b982b903aa05f40b98f830d113c7e6778e439e3e0954721513781160202239c4732406144a89ac0311a7544c67458e3b04923c3a70bc24d04a6385a897c253225309147574d4d9a9a34ea13dc23304f532362da8c8ca2470e5c10246258c4a1b2a88dc62f23e14466274810b08b9445e1b481a89c33386465d4e619cc2353a887c2491a79442e18381629f0f3e7400d84e9030928e651c83fb1f0d44261ea845ca20303dc902873885d70bac22a82ec917f08f445f823a854f058432f82a70621125e24b845ca1d31c6c36546078c0e183c17750e5923612f44e050df83fa07bc0c250dd83de07f40658189030a00d403850d78b12144a73ec09104dd26c6295859c91a323444d689b09cdb14942948e6d1cf904de0458418824f04dc093460d8c0e183422e50cd8df21bac34250c98a8e480a700c39709ce1bb4700412f825e006a863d1f90d012aa63538aa8837b003c0544117822e06f255ac725156942d602383d2a1532c1411d49bf881a108a135c26b03de42a428689bea157452c0c14c218caa0cec61050a78e3222ba575caeb028941f63b38240a0f70c14273465783b2195a700c6a10a2537de37f865b0a2534be35285129a5b37dc700486d9a5a34cc1f98d2e87a3152c1e846598cba1964289414d829a21b22dec5bd0b7241e69268ba2a0eb160c273506b889e1a1a827c70d0e1e2832826c6750cf6139a825c57d0a25411e3078f9889cb13944f05041811a0342819d0330cde19ac7a350378436073a819cf050cd23c022d0c7470f3a)) (q (ReplayFast.packedGroup 6 0x12cc14e83350f0f03b46968e34863710e423491bc829f049c2e687270f0e061c11384f91766049c3c38187044e050c8288b6d2086053c09d831a829f049c2e68787030e089c0a1905116da1c9c27c88070bb6410c06f8639131621f44bc896b13061c4410a8e35074e093c0a74787824e173406f819509661e1c3cc828f0c721ef68bb80aa8f0f037c09381950e4e0cd431c8fff015518e641e8c848b9b049c1dd87230b9a14bc31c85eb063a0a748fc90cf089e45e231cc52f0da617ac8bc86510acd173609383bb0e4612cc2f5831d053a1734115841d01c6433c076878716961ef48288b6d17ba47f431c47bd851e235432a8c288f0f1c8c14a8fb707d60f9c74680150932469a31cc7870c711b4e22784848bb703b464b44b3a086049a085c45d0216396a232d10d0b3d109608482ae86df1344368427f844a388a133c0df084907be3dd829c828707bc8344127828643ec1338293024e050c0c384b30d0e32b413e905920a209fc14e8bd91f260dbc6c88b2c84ff099c09384b3195a08c482c87410e4215b4457865304fd049e0a18267052a4144232812684ff25e44c3896b13060c640a787bc824f050c0c381350966050c133812704fe037c2e686d284ff0a4c14e90dd0bb5049e0a1829504ce0a4c828827f0502443c06f8bdd20da088c0ab8a4d024e0cb64ac897912220cb44c34127830e455409345db8bb60a22133c267096529362a390b48b9b433429683a28967050c8288295164612cc2e680df14e23e0a2e6cb390f1e12ce1dd8b3905262c8c1428143030e12cc0aa8f8d20da0a745cc8fdf0cbe2de409d8d1101fa25644588b2c89672ce45918143030e04547cd8135149a2e6471581ed0446092c7d1813b0de20a744c58911130e25e443e844d088e26144ac8ff11e4612cc1be85cc9673050c1128a4c96470eec65641ad835a3212232c5491f06443a198c33108ca255a3c3c823048a094474f8c8084cf1eec0a1421984ce0a220d6cd6f04aa34ea0adc5bf0616033c3c341438286056c0d68f2a8287050c0ad85e10a562ce20a1c15b028614bc5308f2b0ca618d434287210ace151c927844b05e1050e2f5815b0776298432986350d0a1c9414e80ed0286152410c824b0522483442a84471d1d050e31a86530d0a1c9414e8293018643341448b23169e050c5eb9155812a4552591c6350ca61a14392829d164603b42a38567167e2d2a591c65316461a14392828ea3af151428951d5a3ba2fd41444c6d8b7e31b26e6c5eb035906f61e98015037931b60678288837b037c0de83d284cb09946e6481784fa205a369ce8d0e4a30d41d686d3052d019e01280668d9b1b342cf4b398ad60c7459c8c6c8acb14b42b251cf82822a4a675cc1b19d540c608482b281d3037407484e8a0130d7c0d44e8d853a0a4c0718288984b1f0c3348c2499d703b414e4cb388a20bc2311cf2519e60954723461d8c4613f430e412f828604ba652c6f30d95326e132829295a302241408c7a865336d41238c9a84333e6c7de91e282b73cac4ac8a6102b6194c10c88c70652329406f8721032a1a146598627088a114c7e88c9b055e2b42652c329130e194c2568ca50d0a1c941c68978994b18cc222824b249e436465646738496192a258c4450495086610c8f2a84973f447cd846b08da15447de42198432092c53086530c5e1a2439291851659092e10c824b130e33ac296867301be157c0ca8cef0c4e18bc652898d0dea12c491e89848ce70864339852d118e261c67585670a92151c530900922ae18bc3218985131a12c467782471d1940262a3844d249d0a561ca829499d7256419488c6978719542b647739786232c19588c0864b402471c421984321dcc6754219a062086419287730156080c394842aa39304241584c1b986a306c055510f8bd60a72818c6870bd608643b980ab18360a723b9c0ed04331dcc06f8f2b0d0e0c744d886d1186a443c8e4852f1ff6075c10c9031239b22c44ac51c98d0e063c4ac8a61057a056c157829116464834602510f986a037c18e89b1051e443c29785670a8e0a42887c855084629ee206829091b729ec4b047738ee62aec343477399d6443c6d087730c062f0c19588daa21f443c146842aa21f443c1928ceaa21f0a742f5868699d706546598ceb19ea0b644ac50a388ba125422f439b893e116a14ac39b05270a541494d4fa21e353a6e6d0a31b992a7601a81c903862a72714c1a508410a5606f829496d70b8c5b54b5f96be0b6415f8edc96bf398c1618e289027204c5af51c39b9e39528c5ce33231639c2471c32709cd237e46f847511c546262bd8482a1670b5c8dc50af8a0e42ba852c02f2165042608490a49cbb39742cf47998e461e627c7c35306961c8c6f9c6550d0135a68cd924c980b3e3c602918907e235a2696c98b0ab62622436c86d1a5a0fec2008df2a38314c43a386bd0b3521663a38858a37b41d41f351b79f22182c891c10d0212448c15649c392c6156c4e151ada0ea0fb246dc31511b515fe2bf85830e061a428b8c71f22e121663178858a0eb15fc83a4ff9893a116246acff911aa26da853d0a70695469e457907c9fc304147f0519b8b0a16048265199915e0d2a761c67b1d8517462cf87191cba1a02239c5d108e5463e4c188c708f2262a8c4cf8f1ac93f2e2698fca9d0b352c0068e84a2e7) (ReplayFast.packedGroup 6 0x450a25ac985096a263231fcff10a6a18fc5bc845504462e643698d22a01b45fc2e44d23869a05546914ff1844644343178fe188aa14d411191b3207e2e6248ac59f133224547a04fb38a2a10847d24f818bba2aa2765cb0d05253b1e1cc91bd07d20f9c18282189b0f23b455784030e2535fe75c807b1b0d339667383fd19c9341e6858d0707f6322232bc7390cad2fc605581cb1f292dae7f08aa896bf2d7c76341138036044c0524aa99afe2fc2526c0ab00722932490c45d09962dac7f08440897323b4557908b058612e40dc892091672aa41808ffc891f123c459413382f600e40ba8133051d219e774886693e727cc8a54287850e41026ddcc9d194737b412a8da6990b36ec1238ca2903f207c5a481b5058a356a40fce53058a3b2a095cc851bc5025e0eb8f810256025a089d12502250e3e0fc838e8c5318a440f49ad952226b25bac09116e9345e0ce8d168433031c10c426b83ee09aa1f7c09307dd3e9e25688548baf175c7954e2b9c563caa1c7c1eb071d000e15f80028c4b1c643124f1f855606e40db8d2892bf44940ea44bf92ca242c25f895e853331b414c4bcf80222f3a77bc13f025a006a6eac1d3032e067422042ab9baa3bfc0da8d62820b04147cb8ef705553a0e38e8fa69bef21e4741890a9213255c4b0890b1212256a69fc2af055a04348334bdd9d9226bc69f432589ae167a0d6c1ad1e3d0b3e1928ff1059e3ecc6d342cf859e0b346d84325864a37dc72482db1b4918a63748bdc835b18a41ff81ac9fe30b4416582d31be13f7e08482aa85870b0c8454fd79ff6134c0eb4f8d926624bc23b88b49f07014c65e4f239f360c2c7914c0f95ba303a32cc65906993cd65b0850f23893cce0be87e300df00d40be806e821f043c00d4e77843e451a6bfc39705552e6e0d284aa935f0b6415f8b9a935b2b7c90f419f872e067a469c4571afe1102320c1c70c8123461a4856a919f23444d688cf11a526b646889ad135d38ce155861306d9294635e86c314a135fe79a845e919f11d423d88ce99270e548b884cb17d12e9611390aa8f4b2e943348d7b0f4a3cba5d2cba51e65276639190c6938b2714260891a84b70d5c12d49d5804a00bc649493988c20f0a0ffc1ff14ee14c491c8c0f083103a60a280e90c45249625784bd1261196632c8f0c86c70bfc180836317120812481cd7f1c650dee4d9837b124a24e21bdc38306ee27621b9c90306e627541aa837b120538ce16c8e119a42091c7574d7f85b2334612a824919a10b0e6bf8e77058632c4708824f1c653cb67968e549e97092c7a54f2d8cd23962794ce5521ee3cba64ac24919293c8e509823b0a9a015c20c4f219f26076422c4ec996f63e1476383f5174a0b1c76445c18e8e17042734c159d2a091c67b4add8dd6305246ccadd11b12fa63748be88f531ea40c14f0da01a0d326bfd08b1cee330a358c4830d6111be5ee846e974b2e946bf4e83813a2aba0e4c1c90386081200fcce1003e3a0a664ccc904923422753c24719a9344e68982471d4d3b1e7258ec7058e3cca77bc61322a10d8e102836323913a960d98d969cef0afc16c8ce904aa3be2483c90711d9105e1558a75055a042420b8b8286e70dcc4f246df9fae1b7a731c42f1fa20d32711c6e91c4511ce1188f9b016a11c437484729c6b3d546cb83f51ec933ce0ce84a495072a0c6794e2f8d3a29d2686ce631a1a091c7524e238de21be44bb4d799f320abc0a8818293e327c47174cf3847a42a421e87669807043c6014cc3998639ec1278e209963330c1618cb099df027406a4ced9b5a0b6c73d4c859a560fd46f34c8199020ab45c18a7499030db41b481f717061092614c4711f461bc488b43898f5a0e225f3c45d03b2204a4f8c9f11cee0afc77b4bdd8de21be437e897697b3448c1574bb3867243025a7cc6d1f360c2a5a4ce531b4e06d469e4b398ab63d4a599c13520e52c8e1fa84011ed12ba62c19010949b071c7ca49cb847a1d9c34e8231016a08f411d90a90ece005400b8be6921b094412b8e72907b02445f644aba47a12aa1acc2930bba0a22064c047040a0d64064801a811b02345744807949643ba3dec3d3216a00540d443cf879a0f3c2868b3286eb25e44ba837513191ed606f87bc8d631044102415f96923ca43588f20826f24441bd897480c3057c03040cd810a04da030c0cd00c1052e0a587998f320ffc2008f208f3335c41fe8d6c8f0f35e46ba8f3108063cb2320c12d0382011c00d46299e1e33b412a8e3a8c472b7c0a245cd8c5218dc289433589a243e2147ca4b014d052e7888f0d080635920a1c0bb1396247a093c1270286052c8b2814f845611920a5c5e70287050c2e6812702961c8c3cc868722fe1b4c227920b219e06541478cf319de100c642414b824e053c11581430b9a32b40a58187031206bc2838ffa82971734093814f0456037c0a583350c4618e68868ac2829f052c093829d0e4e049c0a1814f030e12ce113845109f1053e2e6814b024e0cd47ff80ab122221f404e81ac8297050c093848508a2061c2e68cad231e110c12541438b9a049c0a5818702861a1c229920a828712cc0a5814320a2049c1138b6d063e053c259829d0b9a1e1a0a5c14f0b9a049c259829d100e1c8c3cc868901da0a3c32086530c7238d44c488c712f225ac127814b0f6a2432403c5cd029e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23b40dc89108c372b74649453f812a04ec09c8129018212d40ba8395067a0a2c11180bf09d610ec7cc853f0b83111c12584530b7b0b0c4ac453f825201a406f885501ea024c4df8c2886ef0ddc84544b581820d245cc42b989361082131cb2307f63d32060c0c1083a088c04a910d00d204ec0ba831301be167c1498b6504c60eec18e867d2416120c4118a2503020b644b289610b222422131c0c1044601a404a813b052a037c886859f083a05d41318b211f66398c223885484c70304111809502ea01a41498b65221a0a5406f859f083a0ae42de920b0e46114c262853713b23b3421089dd04c6162215cc2930b3e04e409d834d122e08dc8a58e29034620ec0c040c1812a03040ba80df096a0ae48649070857312d406f859f012a04ec06082930186398c2268439088e088c06f8add17d243b41a685c10a7e0ae474645c1812a04ec03480c11cc6111c226817505262d945f490ed01be3c346e2909b180617045ee8a5a8b831e9442c44b992e60ddc487446988d2170225ac069012a04ec06081750446037c25a82931cc60a54223843910aa1cec2bf83ec896b025409d8129018205d406f82931cc62d94226844708721b4425a8dc50d7212e225ac09502ea01a409d8129018210ec1498e63089a14dc82f84470da210e418980df1d1a2d846c9891513e23372036c9111316261c4c2904f00d9098e1498b6501be098a253c83b2115125e0c08a2505b2208a0f8c6e90de2336c88e40c1818202540ba80df05262d940f882639b8a024446141f181be01a404a813b02ea0304111829316ca0a5409484231fc60c2c636873b229608dc1a6826307da45bc0f842638936127c250904d08ad07c61f687fb0351030604a817501be038c149829516ca06bc140809101820c745f686a28183025409d817504460a4c5b280e3035e0a543258129062601a406f80c1068207c41e6840d04c61744761859f148e2fa47cc84ad0586338a131c64b2116125c3de82631075125e1af87d50ff60d9431283cb9b26136447641f18a0e14348058143a39a422a060c095027605d4111829316ca038c0d7809122960a54325812900d2037c1a680c1081a0f2c0a191d5186214c41af82c30175050e325908b028607c43de8263899621520f8c35f0ff619642e6853681830f34060850f06be34420d7c64b051231b46d54181947228d204ac0df00d2088c81f809503020d0c1a382b523ee01a406f91411a5a3ca20c0c63b05de248422f40958446060c0aa809503e2415414590a90692037c2b581810b3e06365618712830302541a48223207e44345cc4095844601a401f8f9f030605540a8905521ce07c481f80df069a0a4c0c08dc504c60a0404a818d1076422c33e8e68831b125c3178719099644220c0c18302aa0d340a8905503e200fc0c687a9030219f47e086770cfe428c63691bc830305541a6815321ce0c4c2de8289035e2bf453890ed158625644bc8911131a36bc0c04497a1a2125a1ccc6f10dce4702060c23722da030215cc39916da042435c41238c4e36e2034c0ef00d101ae37289ed0cb6415a034c127094e0394253806b00d2048c09a8223057107e614a8204832f25b40e981f9032e472419c82b2894f03b4890812281830f3406043a38a32186a12cc22301be0cf414583ab04b1048e091813b089611440948139094e088c07183a3090a482c27c834d0dd21bac5b680df1f62038c31c84b512b118e631c853f1d1912d6149834d0da23c344f88237096918e620386390d7213aa1d1c4a70246114409c8fb10da2038c09d844b02fa04a411180df052a13ac4ac863f0c721ae41d18d930e2a1eca1d1c52f0c2223441d18e8c8f6739cc7bb82d91e7d1c56189871506921e2238ac5571732092c47646b981224022351c7030ad518fe2538123027604e4228844b01da038c111829509d63ec4368817d01be27c46c981a50c7e108c1da852f0d462e641a488b11f0a100c7a246a38496018231fc0ed024604e47d88451094e05f436889f101be34b41a488b11f0a100c251ce5704aa340a137d17d20c609bc35184a28c7345f4688850b076912d60d284b484b318fc21e8c80831b38cc6bc41238246088c077818321ce054c82a8b6d207e07c418984a701be247c31c852f11a20e8c0c786110ad61c0c2128e8d0d1a204c12c89611216255c105818d0e2a0e9c4aa87b30d3a1f5441b896512ba0e0435c491f81be14cc2cf859d17ea29c4886857b229918e6091822301de060c0a990e720aa2db481f84a701be247c1a4828b04761c4c31c8b98923f060c0a9815121ce41545b6834d123e3cd44bec81312b1247e76690e720aa2db4845891f1af2193c8e6491f90260dac52d412381de088c1a3903f1732088c06f83430626443420e8ac312f226044c491410245245e8a0908a90b325f448b8e2d1335186e334861a8c7f08140848b748c4f39cc1228eaa894f115425380ef030d129e2278455094e273c80644a781de129c227920b0682189c31a86750cf619f41a48ff10626112422a85350446037c0f88d791f8a0ed442c8011084618fc48f8d93235a3c8c476491fa2fa20ec6dd881f122118fe06f8423002207c44e291431076247c8be838d235a26ec7918a36894f3fc4227844908aa14d411180df0c7e0b941a191f71fc213e48d986e720aa129c1b584b506e6) (ReplayFast.packedGroup 6 0xfb478a46098efa1eaa2aec6e9162111a634e86ce835f06bc18544578a5e1842192c03301ce2472163c1d503323bda080c1011ef90a9e267861a84f3339c66f86af19d108de9038ecc827b0cf41128bd8812f04f404b85e70b3e436c215414f9d3a38541638e80827b025c3c740bf9b72386c091409f8c1219bc3358e7a812f03bc09385e70b3e025c295809f20ba194c4dd85e7029d027e2f3859f052a03c4071809704f202fc030850906a204f4182879d013e22c209ec29504f20184746910d1b420a9c0b08e7d040902fe0778097024e0d1405f810b883a22c205fc5e70452167c8868266812f179c05f859f0d8a1b04295853110e604f41ca828b00c208dc1a7832501c603c404b803d0a66142c08543258e7211a47e8410b8216368211bc09710e614ac29880bf0bce167c362813d01c603c401e83950a162e8c1b1897c807b0e54030803d14d104f603083531be60d2a05fc873017e14c4299836708bd02fe077812700c215742f3852b06a60d2c32a85d0812f179c2cf83250a6614c422f8457064a02fc41085e70a6214ac28488d3033639f40778f8b17d22b74190812700c20a4c1a983511d1a04f411b809691a7115c1928821043a0752439c0ef024d1576298852b231a157222bc0ed10410c962f38324817f20842f380ed064a2084299853101de049c0eb80bf08ad20862f38914901f1214215461f898212f44ce436386c62f622e9c50b0a0e187a2cac71b0a5a1af42ca85d31fb6475a35cc5df136101ae03589c88847099c770842684cf099c211461380c20a722d1c31312c115de2d3880e87b7018c093437b8af620821b3c485007a08a41ca806101c629a4083c12d137502fe09683ab007a08a41ca80df020e113405f844b088e345c469895f07aa142c00a8c0f11de215209fc2491a8504b6077803d025a02fc1d5828b04520e5409f8015014206640ea820502c20d9c1a28653088e11ac22884530d0247ac2098b6b0d710d9e0b0806102820d3a09fc03d025a02fc14582290b4621cc09f814100c22ac41a7413f84520e5401e812d017e168c80e83ab01be3ffc8f183c9084503a603081cd01d104be2bb8fe6807b0a2c4cd83ab0022003c1ca8061007a09b463d858509ce0f4c1e88653083a3caa01ec03d1336003c03083db14c100f6008800f00c200f4329865f025d00f6008800f00c200f40978fd11e56111c242403d806a00e4145899b075600f40078345067e04fc1c881d90d72271209fc33f068a00d401c828b1336284c01e8011001e08a41ca81f503fa184c1b386b9006a422c09f90ed06f51ae650980df1662257435c499b87560a2c0098011001e08a41ca8061133607d40fe89af068a0cfc3098163249e194c4df89c50cfa04fc2238439090a1b444ac8d9313e127162268680937f004c0078061067e058c329839501be458c2e849af8022003c03089ae9337266c20e8011001e01844d7806122b9266e01a8039051600f4008800f01be266c2b590e1063a063c1a2833f1f32458c1f586b98d7225624ddc06114c1266e008800f00c2266c4d7c12f0e72267e030918e93370eac01a828b001e01841a2833f23c608ec530848508a608a41ca80df01c6256404a82c2825f04bc1a746458c8a251a130c57304c125ce125910708d525a6809910492c301d4093495d8a8e267a4aac4c508723bcc27c86f117250c06273830114e924d62ef916280e3004c00b807092430d0c03a491f809e034248bc60d1cb524562cf84d5085518a61e38628921f0c1411e490b8bce10ac3c78465845a179c2324909960a2bf2468cf9b215207d48f146e591621b940768fca91870fd475146e58dca22c60308f2a8dcb0dbc37283370e560a2c11580df05de2a0c0c646e580c20d4474786e521152166351825510451fee21c8d928f7b1f94219426984da09a42c28a3c8f67161413647a99a563ee469e46a18e321bfc717902e8a7f3f7c5ec819b0d4214fc1b646b58d6a0ed23d2ce4f17f23cea39fccbf02d636b217fc2fd17b1042617f810904091cee22f845d2232133480b85a3088101364ac898d12d601344ba47319906003467347158ad60c742958f7922d247e43ce46ff8dd6329236dc3430525197636d867086130c2432e90f08dcb36448a086cb8d3a1c7436546139fbe3e5c30985111825152e38e90ce87a7152c1e9464f8c9e35e225cca5b06e30dc425c46b98d72060441182bf1d091ae641182470d471bfc683463f9c6a39d45ed4639881e09c2212c41904e3024c2128b88812302445c4858504e1189e49b855b126917067b78d9508063dc229fcd0f1b9214445ec44b59cda40a2249cb5b1f9d017e02f801a8877024c1f5442589420fb218ac323062a25a212cc73317c5088e142907a821302441af91e923910256084809480c303bc076912100c1069665882bf05b233a2060c91106fa25e2033c067004a1cfa030c0ed00c102562128b83155101860778061024d01b61228ea080d3373c39891c280c303bc0608349072a0254094813902ea04ec034822301be0184242910d1f86107422980bf0b3e13ac15c82590302208c4d789c312c225744ad849312c9018606080df11a2030404a813b067a05d425a843b1f321704060833d012a12d429f8395027204ec1118129022a02fc275828b0692037c2118a71047a01840d2806d155e)) (q (ReplayFast.packedGroup 6 0x34540738821a1223fa40a0882083b7008c79b90bf233a48ea05bce6b152602dc7b281ab03b645fc7b541db805a1ab416e88050ee21de43bb872f0eb6209c090811d10be1874004816502d6140423c8d150786039c0ed8f5e816f06ac22784431ed63d8c79b86af016e39aa484c4431ec508d63bb88270ef200b416e85f5046a2a32203c407208d03a614a80e890430a5441041af819e06ba09ec34302791bf637e890893db0a54595438f83ee0e3a27fc29509fd21a638e886883b700dc889405780ae076a143c057050d08662dc821892fb037c38740a5807202940e3829515e9241e483908a92c30ad45f34641807219021cbc5511e950da61cb8368920b3f147eb4807852a201a471c90d1c8521a634d8f6c8e2f014c8a34711844e131427c408d811a09b2103c2070412082c434470f812e4772155cf1f055635b40d98dda88e30d1414d4327864e1c3c38889e0864f283c38b89e280db01b472f412f825e383c1db8df9064e100469a432788e236c44f88327195511c67068db108e232ac019824914a236fa193c24704a236fc1938de086af10344f6412f825e03bc6558db106ae29c44b08a4c825f0d5c0978d3508560d5c2cf84d503210ede6d883b70a5e27c465583570c22091c6df47ab94061644503476981ce00dc02a86b5222610540ab82271f4a449414743b7876e32ac07783b7195636c470682491f0636fa1dbc4711c190d5e1ab83b7195611c612a8db0876f037c3d58df9076e37f402a876922b611c451a47ab81be32f44f88e0d1b62014c1248dbe8b57055c06f8bf088e3100470785e30b550ede4f88e0d1b620edc06f8253049237846df8053191a2bf403a807102ee11c458d85ed11c517a60458033135a02d47ce90168b572c6c1ff83f51c16380c59f857b081a14143d543578bd63832193c3270bd60d5a193c5eb064d0d5e2f48355163609f41428dc10b56012c1ab8df08bd317a4707852b0c2117a62f483278a9208f417e83270de625f42b54327a1c2005c5098fc10c2215ac2978b1b0e06478c19345e98b1627c4655827304fa37042b98db1004631cc12e877d0ee208bc15a86110ba6204a2d5c2fd0b56241400b835d0cfe17a484b4a5180a63f72526c2551c1928f6381812694730a3419e9182946b00cc69a49f193e246546fc49f18bd615ac0c780ef00ea01c41d789f11dae396c21549f18bd615ac07780750ed62f1c14e496f806648a2102c5e70409245648a8190897725bc26084bb126525be8b98a1092db0f1c92740b59eba3fa40278051202d016e11880b51522015c02d90169193075c488404d809a262a342c7210d090d661ac829c82bf057c7828eff0d5a3c0a327c4d511911656298859514a116b60c3864f1771043e10d8061072e066c09a85ad021e060c4b68185109e0d2433b8613179216cc2da892901a1043e2d68135021e061c8a98135021e27740c3410f826a25bc0bb8b5502ee01845dc810f22a125be2d6813503360e5c10d80610cfa061c8568033123916b609a85ad030e1a1c82c91510c9e25bc571856d0ca2326c926496f826a16b482c9151030e193c57186128c9f018408745ad826a066c81b864f00c2086c0bb896d072e16b2327c347043604d44b789f10c9e40024f8c135248e054410d896f13e201245b48349068e0a4c13e9185211527c61a48061053a2e8c7668135248e05441a3821b12de066c3908aa906d527761a4861293b3385c89849c580c20d4a4dfcea71cfd0d8e3078362918b081c10588c492430bc4487c2cf12c50c960e2832491a701847ff872b0e4e0a7244ac6f10dd21d9c487477384fe0a5a3a0d0590e82469a2d6c1fd149a3e5401990e68b37388c23544379136225423a8898861306cc48842ed8626049a15ec0ef22b5012e0258e871c6e091412382491d8a33a457d8ef8840b03b4097c9151525044e4908fe4821f00cc518404b821e3be4025856b021e17ac77c404b821e3be42f5810f1df20c741848283021e3be40898fc1178a0a142a4812f1df600346b0804b0cfe19dc15e852f1dba09c41f98eec80972f147be804b04090af608786111df104be2f0852b025e42720aec05309e5044e762830904fa3acc13983db19d2014c0898efb086e3f72089c10f1df2427c07785490bc2427414e8aa302b9043e71b89d906120a0c5e2859b057a043c0068d60821f014c019848b01ca2bc40bb817f1242044c0878204857b0af4176459b9df6234c15e8efb11a60bb61768ec50aae1a1c2d644379c6e00cc01a8d611ba60b4481d4309938a0c244ee8d61086e26fc674918305262ad43b98ec511a627c2184c2ef146a166c4df8ce902e60c248c14a35937e0a4c67483372305166e4ee8d61137e33a402990e3212608ec14985070a1a037c5d9913b0b3627c60068efa937f10dc4df8ef893bb10dc77c8e37138a122c4ecc25519d1271621b8ef900c226fc674918305260a5c19e827e937f095471b49b180c202aa2d6c66f12c510de21b8d610bd616b24d7c81321ed266e19f829292fb05741494437a1c2016c2a4823d178a003477d85e1213a3b4c21b49618bc241c24afc16b034124867e38a8891df03bc49048d381de43040be8bbf02ca358471b8dd31d9e204c0d988d320063b72469d0b311633f2408e48218fc6013c007838f038e213a3d5c97707a51e3e58291fc8c37) (ReplayFast.packedGroup 6 0xa2c03085cb105a20cc414879b0fc240644c58981118e253423c81e51112260c4b591391309044606f8988821703bc093810b068a037c096859f083a01844ac811114c104b6085822920de03bc14580df072a0d1419f812d12fa29c48388a471a7e08f42e889590cea0b0a096c62f045241bc19f8345083a038c1ca86a112b226ec409812d0079046e1a28c34822303bc09383ab068a0a2c1148395067e234407180ed01be046c0b491f5155e1c4c224844f080604449274169831e19f45c28bd91025046e077812707560d141458229072a0cfc46880e301da046c33e80dd007a258208dd1f521162abc38991b7001a100415f8cb6820f3cac3298a6081bb0eac1458229072a0cfc8bb867d020e0ad406f881301ba42b420b40dd81ba14fa08cc6d50cb902de01b8a50815f144c05787470d9d02b641386948087010c6a340838a46465c3f740438006010c69884551b3e020c16c8d7a8107026c6c5808308aa367c29184510896365c6ca86ad0bea423c41c88410fca1dec21a8005045d020e231844b1b29010e01680030136362c291858b0086367c16e88050ee21ddc3ba872f104e20940418d950886365c356885f0c3a140c28085f30be219ac33385931ade026c6c58ad515a62b5c7d585a72396323c8d980ef175624a403a8509009e0fb424f8fba8107148c11a4043889e14d42248d970b8246cc07d8463191e05ac2c784af097a10cc8f2811a800702dc1f983fb0006361402180ad0a46020c2288d308107020c2278d9e8107201411a84431b29000e076801b003a02b405b83f3000600e46fa80830066148c11787790eb634240b58460803702dc1f98003008602b40cb8f5b0036114c6fa808385ae3cba00dc0b707e602b400181971eb605a402185230ae20a7c0fd8eb701063cbc0cf81ab039a07140e58df5109e00b43c8892b045e3b640b287710ef2182c3be875b04c204641aa80f30566006c0428b6c833f039c291816922922a440438085125627b47dd8df51e1e00b411787790eb629f40cf429f816e0fcc00181971eb6010c14f84531be90a7e05680b707e6000c0cb8f5b0086148c6848023045e1de43ad816b185a03ec0cfc4451ea5065e05b83f30006010c05681971bea0b740cf8d09152606ac797903d0ef21d6c1ee419f81ce15c40558df505ba00b40d584d71e5e42fc35787790eee1dd43ad8827104a134c08e861d16e211ec8154197816e0fcc0018043015a0a7c2238f530bea34240118ac91e5d000e02180ad0a4602dc2b88197089e110c7b9844f033e34841288f271f8a03b4283819f089e348401d824714623abc75e8f4700b64714001804a833f113c63a803b01ce02d40cf8f2702fe05dc192828e833f09147c18eae832f010c056819707b2110c08180e705ba31640cf80b50ef205942d543dd82d604721ecc0430886065c05681031a3603b40b582dd0bb6067e01690bf1e79040e2918102832f02b402184511626065c2218e05033e329c1ec903d1bd90f662fa8777104e1a546f6419f9f8a141c03581e8832f02b4291804308a202dc2b88dfb032e329c07384431c0a17d4231819f0ee21dbc2a08f831b79067e2fa8ded217e0f7434a4197815a010c2288dfb016e008c02284431c0a17d4231819f0ee242fc6f64043816e0fdc05683f31eaa0fec6cb8523008611547bb81231a3a3dfc81e82d90d5e1ddc413908f08963dba091c0e7023f27b441041118ce623b2021c0b707ee0fec6cb83f31eaa010c8bf8f76808702dc1fb8e0707f6365c30b845b008605940b58d1d01ce01d2021c0b707ee381c1ec80ad05ba00b41f98f5507f6365c29182631dea185402180e7175601d47c18051009e2a44091821b032d010e05b83f7015a00b41ec852305ba098c77a8d1d0222010c0228eab1ec2408c4714111816e0fdc056852307f6365c16e8d1d01da00b41ec82631dea044430a83f31eaa00ec471890d11da091c17e82b314623dfc1aa8ebb023e33c443388bc8bb71de42d5c75b08c32e3c08e43d9816e0fdc3578f3e815b02dc1fb80ad1ce5098e07c85f71201067e39787e5077e0f6421840ad816e0fcc0568e5e823f414c3048386815b02dc1fd8d47015a110c228844f1b5a32fc73d8b571ce246cc07d85f50a0e01ac0f48e6508c610d43f28839116e3952035c0e7016a110c01d89c900d61da42d5842a815b114405b8dad00c60fec6a3844f04c6142c73d8b570e7e047c73284431ce203ec0cf8b9f10c21d5405687e508c2462a0cfc44f1cf6110c73885f501f62d5c01080ad08c23f4421a87ef0eba218408d82b503560abc1568a1b033e2b7a056c03b0d6a017402c90170159047e2278263023e110c738411f9cf603ec2fa811f056a17f416a8e4508c610d43f387cb157e174c70e426387f63f146a3411f81f600840b584631a82047a05bc0b71b1e100c7b2858b04c611446ff80b71b1e100c7b2858b04c639ac2918909089e3dac081c235100902de05b8f4d07fa3d940818f4d0bb637fc03081651cd602ac0d58f3721660b5c45844ef8bba10aa081c0ed015603b405b8f4d07fa3d942ed8dff03563cdc0818e6a83b705ac62541038a42311c16b895f016a3452080c10302022b7a05bcc47007602dc6ff8e6b03b6018409a813b025227b48778d15010e021412884ef1e2d076e2258f6308a23d9422a8f6b03b6))) (q (q (ReplayFast.packedGroup 6 0x41463c853b18a2400c61186b307ea2b82359c10518f21acc02a80e718ae039c7ae871591a602aa29dcb630d66483429d8b97049231da359cb63020a31e43598c7701de177c21590c107761c5490546b39876041463c9003184628ec39787bf2341163626f84dd132504165b1858d184604142008ae0820b16346118ff702090ede27184e1242104163598c770b1a308c1db80ed0bd646e41238251056a2e5c5f28fad17fa42cc15f83f3025e012c6288db305fa0412408c25518ed16363598c770a5e0edc123858d172d124e2f584928d6709541dbca9501de2a541db8ae10d66100461146b3a32a31dc7c18249172d0ede4088c2302460edc5fe802d0a46137c26e82d7045e1dc43bc87e51002484c630844318d61acc0db84c290230fcc9198c5083930bbc178833b0f1d054e007801502a607247a445c9826a17223c9c79300d9202e154869b0dad1f5630a867284172444105820910f51e763ce8d4c80db44c44ec806c8f4f1f5412282531d591e763d3824504a6355a3c9c79d0f261e9c20087d59cf2093470f47a79a8e093469b479d9d2210046a64793848a094c6ab84011d590a566938d25049234c2035c29500d5042e14a810a882f0a5420b40af852a02ba0e5c29503951e4614a8fba82030a54080478f852a40c23bfc295171517a614a85e88b2b0a542ca40b5852a02d23bac29517fd166e14a859a8e830a543a04769852a1e3a180c29506010f4e14a83d282130a540844363852a0d8a3aac295122d04ce14a81328e2b0a5438a4747852a35a2111c29504451cfe14a89f28c830a5432041c9852a0722358c2950d61032614a80c886370a5418d473b852a4722386c29515391c1e14a91ac8aff0a542bf4399852a0e62381c29523351bee14a90748deb0a5486246d7852a46f236ac29521d11b3e14a91a68d6b0a5472e46a1852a24622cbc2950b2d1a2e14a89768c0f0a5430345d7852a175a341c2951f0d183614a860c87a30a541e84673852a41f2333c2952099197614a90a88c2b0a5458245a1852a1682307c29515dd0f5614a83d4808f0a540234609852a2a5a2fec2950dad179614a85e48be30a5453a45db852a1d1a2e8c2950f39170614a877e8b570a543d3435d852a0d7226dc29509b516a614a8a4a8b4f0a5448e4491852a12422c9c2951f49163e14a88a48a8b0a542a24581852a183a2b8c29510e1150614a884e8a270a543c944eb852a1c0a274c2950df5139e14a86f4895f0a5427542ad852a13a2154c29509cd090e1468a1284030a541568f910d3a005c273905f0485063e408894f21420d04030820105522c9c2c78679030e0a5403882b109b632340c742a98f7612ba100c2010f760d0432a806105521a0c14e42a9929e1eec32a8061211a1502100d0a10552253c1a086330b1e15242b8851320be1604888820120a1163e3dd83410caa01842b6829c8ae30a542a48d2f0de915065e4829c8a7f08e414944af8caa0d0403086850539127e3458ee710160dca230c2951479115e393871087370a5401b91b312522474284853507da120c1cd4405806e0af20acd125111d03ae3638b6680af03ac6f680571bc605648ca8c9c82b3018c0758ded00ae378c7f585eb08ad03ae2ab80eb1b7504ae01d922881d7015c6f1812b1bde46cc2848535025e03ac6f2866902b2110c1708de882b304bc02b8de308c204ac6f78deb0da21ab450a840307ee34ac6f38843200e26d48ba8fa311fe307a075c0571bc6118479c405780ae143414a849f193a1014029812b1bde0ff41f984011bd6379c69580330916022c90f90111f3a03ac3584057852a127c64e840500a611840958def00ae0fcc6f383fd080237ac69580330116487c4d680eb02b107be2f581ee880b36dc6d38405049237b2202cdb7095e37946d391a10f7e1cbc7ea840508c217ac21344af893e327409583af00aa12bc6f6853b09e621b2257cda7049236da157c071055d127e6d38ca3052a018c23085eb07b60a5c14e83a907563fac2a48057050a403c4d790f70c1e0ad417f44938a5e4362230c0ef193a328c077812b1bde03b469584011bc6037c29786111fd504ae2308c9d20060814095848f812e04b2089c295022511866d3893504aa37b20f7c0ef218207bc2b540c181822562166c293007a0a5a046c29501190ade16582b7059a368a147c29500760a3a21ac4630869081e1038875091d10d68b391a2882f151434443dd9de236d21ecc65711b10e564cd823a84c309846f78d3303723822192c40d20210ace06f856b0dc90a7e24a91d08397072c045849513ae1454288873a85173394670426184c206dc0d98d9884c335f40da8f40845308a40db81b51af508a67528f3e83cb06cc0f241fb81f6124a0f2cd990d5e366a0e2c20b0eb1067e03090c0832f47fc43b412d8af6476a08dd1d10faa418a089c0e50225042e18190a881bb0e0c48840bd90b2000a04ac4bd122100f601e811b025900f643980bd05160e54114812d0e4a037c08580e3067e02540cb89591026037401e4197817a0a2c1ca8229025a1c9406f810b01c60cfc04a80ef0b7a225434040bd81be065c096833f02160a2c4c08989131a25344b580bd0e0e08cc56185a8832f18bc096c0df1a5a04b20b4c0ef05d904b608883bb02160a2c096800307ae262c4c0894d12d21c32096c1110216) (ReplayFast.packedGroup 6 0x1efc911872f076e0b4c1d98b070e022c2a1d9cdc3247d0c6e06d80270636009404183f3244648c218dc02707e62a3a169cc271b862c0a0efc4e309c2137423f87f10fea1cbc3e1848e83970af461b40b581ce02d44d685e911a610441334105808a039c64b8105004e2c5c0e583f3160d072e02280e7006626b40e5845c820b036c02280e709c2137457c87c30fea11fc0b280b4808b00a406d8abd008a2a6c55c8aa08107138426e8ff502d63062022c029154200a491380310052009c56d80db2442020c3f582d30f862acc7fa820d148100a6022840103be00a40228443089604142018b0e820b036c02284050052077c221831b085a0ecc08288050ee21cbc04d8c2f09c6138405c8c65232a484454243b38806011218dc40318850a7e334847c83bf00a4202804501b6077c61f92210fde1dec2018c4308a22c1c4028b4683bf00a402280db01360c6c0ef846b04ce0f8c1d98403053e30bc06d845b170a11b214fc4e109ba1334265829e8767099c59e859b0766318a235c09b08d614ae8ab86e912a911ae01388690136011406d84e309c211ac50e84030b22131450c8c2f0bd611b605c8c6488d7138420d87aa83bf137c27089910136138c26f858d03be11ac4e488f488d7137c04d858d01321074235845108da27240fa886f1b96027445c446b89be445447441df83be100c29541df8bea4884236846b03da1ba432d84f908a2077c5738b0310c60f3457b8fbf15d9077e91087ef0ef6138c26f880501f62d040ef80b9149e46545ac452b968a31546158451079a2c2c2358b8102d6196c83b8a7e86371f4c3e7877b0fd64884201810518aa20142288b0a853f28ac49f8591013a28a406f88a280531014603804501b62cec2018c110052303414f8495173a14ac3b8877d23560d5429c8bb1237e409c39c840d04ce13d418d453981b62cec0228405180e00a46068403182214ac3bb8827092a138c26f84dd1952164429c8a2f143e13d47ff841d128202744544539892a1fda295c805088e2bfa014c0292442020c16c8bea880b0fec02243cd89c613845924045804e0f3460e80db080a30dc0228a8f017231c429785388173138426e80b8808b009c1e68c1d080a30dc06d84e309c2137402283bf0f9e1fd423e847f0cd205ac6388b85162d101601383cd183a026c626852b080a2a3a29cc027079a46cc60e452b804e0f3460e80270a5614bc638825516b914ae013852b18ba0fe42218c668a57009c90e8ffb162d0f3601380db00560b6c1fa8c71189a149461b83cd24463172292c02701b6138426e87c10f7e1f0c39787f5076e11fc547851982ca43021e6c4e309be151c20683cd090310e44fb411d89c2137490b8b14820b2d4c2218b4c817319a461e8a3a80fb2e742ba8c06804f01f405c8105004e04741fa83f1159d047655e83f91821009e06d8105017201f404b8027023a120455e84e309c2137428c8b9d0aea1f6c3eb87f50f9611f451d83bd0cc6305c29c909c8a3325f42be8bad0321120608e80970a4a0fd428c857509022aaa28cc4e309c21f5c3e487cb0f7e123e4a183be823b30041fa8ac0804f025c03e80270172041406d8519088e047460692210fd21f642ba848117390476247809705aa036c08280b9004e01f428c84470b42153c1fa8acb244204743f486ab0fb246d42ba904b1555146657f83f51535123e2f186c50b3d0b562ea8bf4823b036c08285f524421f9441c83a3166e2b5a03ec48f01b6041456280b9180e009c58383ff188600ac911923e804f02e4247810501b6047416a802700fa301c16dc4e109ba193a03ec0db020a123c05c82d507ea01f43bb851880fb0b5408e83f500fa138c26f88270a561f741ef850317d60b6c1c9452b87ea1dec28ccbeb0ffa2cea240c5e723b90b5608e8abd005e146416a87c307610b562f388270b3e1aac55b82db0cd2187208ec4e109ba04745628ad70a56177c35c91dd17ea15e43488aab09d6198c2ba8ab30fb605b43fa8480823b15bc62485df0a561ae45fa85790d2213ac3318bd505aa04745f9456f87ea01f460b85df0a56138c26f8b670d722fd4355856f0af21a441ef866309d61f6c5e6882705aa187205cc0db0172123c3ae81150a66138481c91b310222d642ef86b916ce1a442bc84eb0e323ebc0c38643165e0bc416a88d690230b7440285e70eee209c3b887c90a663f642cf91dd0d5618743318691189215d45d3475d8a663fec49a8b148173123c08280db09c213745bf80b9160e2a6c1fc8b0f08862c2c334921a817304142478533236602e43ae881104aa2d1c1fc8b52902329e41fc8a84817304147d885332366110c05c875d9542095452040b981b602e43ae880184aa2d323aec4df1f9e1fbc3ae888d04aa2cd23fbc4e309be13744c7870f8836264a05cc0b914fd1b8e7f78a3a8c9f30943e0411d89c213740d9816d09021fdc08e42358a4e08d2254c8010985041607681048717137c26e864e820b179c08280990b162a4c153c59f0dc6137c0ee81e70db2137426a84a9145e3fb445341058bce0e2c2cf80ab054e0a7206dc10518f2036c1028ae08d67099c28284f507a1036e06d8b628a77179c38740db8a762a540828c7901b614ac40840db81b63144082812d18f1036e0828c7909be0fd46118b7f025e2d8c1fc8c6b0886318406d8bfc8a77)) (q (ReplayFast.packedGroup 6 0xdec6328027185e10341e789550ddd0dee07583ff005102e60e5802103d2178405c41cb839600a419984d303f50cce26e8986863717b415442df9f420112041c0830042114c0e5c0eb00520fd41ff8c428107020c0f48083004214c42bd81ff089a0a7c0e5846f0b3607b420684f904cd072e27084dd1402037c01484e309c2106c86581ca853f0dec01041ff8a621b0c2f1859883d303ac014840107fe319a0f3c02109be1384229844d22fa3f444ff418b80aa424205cc52d0af602e48dd867903161af42a241d1881a015435941cb9276027444f41b98992067411081d081d7072c0dc8aff0052008427184df09c213740f381e9182206d449689331262107420d83f90806301c60e83e10a6246ec361869b01d507a60f3802903d207ee27184df098a24c44fb841d013a225a0f4c1e7039606e457f802909ba24cc0d98bea83cf137c26e81e709a6133450441e7837200a427184dd1822079c0fd81e913f107ee0dc8c11039600a427184df044207440ce89f703d310341fc8c0683cf06e460881cb0052008427184df03ce135411081d103ee06744fb841b03fe07a20f3c1cb0cda138c26f81e70db2137450489f9033a0ccc3bf81d111d6226410f8eb113c106e60e58021089e075c01480210a6a46cc227844903f60a7c58781b900ad0a7e0da8a85243a31520fdc021089e14d427184df09c213744968933125e24c429583c70136335a0e5c02108a6008401484551822072c0f4c4031839072e27184dd130e260420e841b1229047622a8c00820b138c27083b7077e29b402080351fb903ae215842709aa103c345892e81a728ec1db8a8a805300840148a9b01a6115455e40d380522a6c01084df01d62b2c06982e715422ab48e391a081a7041456080d301d62b2c1d780291536008427184df09c22a848d087bf0f921f94535843108662ab4281800b164e3c841ef917d1fa22b142068a16820b041439787bf0f9e1fac0148a9b0042137c270844d159610c421984fd000a0ec2082c10500522a6c1e683b7154e2074520410582ca138426e847f0fea1f0c8d08aa081d700a454d80db889a0082069c0291536020e2298020808b180407f8a98805300a455e8083159e0ff456d8045158a0084298812c817315ec2ca82de810700a455e802f0042111456592130fd61f0c82d8ad701d62b6c29083b0808b00a455e802f00420fcc56d8045159e03ac2228ad71596146c84c9212808b00a41f88abc805300842248535159646cc90e8a40804f1b8c4554021805200840418a9b004e2b6c02280db01a62b2c2218acf07ee2b1404d8ac1017201ac56b91951481034e014802101062a6c06d802715b6137c7e787e5107222dc55b40838052009c0108adb008a036c0418acb0bea11449108acf0fca1ab441c83a3170a2b5a010c0450042110c0698105008a009c12a811d01362d1c5ae83f716a5047606d825501722d02082c0db008a008422180d3017219a408281cb023a2c0a0e5c0450042110c013809b03962a1453c83f7151d072e022803b0579047601380db09be13745398c2f186e039c35683f71682309c16e89ad0c3a06ac254883e81a7041402290b9004e31c458a8c6507ee312404d8c3300d648cc545406b89c213740b580d3076d008608280452172036c26f806b023a2c5462d802102d607ec16e8b58823b036c0e587f10fca4884400406b820a116c02290b901b6047462d8a7f017246cc615850700d607a208ec0db24421f9441c8c0901b617d4082804521722a2c524839305ba293a082c045024642e401380db020a047414f8c7116b248843f7877b207a2fea053c0a702ea05ec2d4429f820a036c91087e70fe6072e27084dd053d047606d85f5008a009c5458a8f0cd248843f2883908a2239c5424105808a0414397844b008a048c85c802709c229fc62e8c5b234a30ac04d8451187e0fdc62a41058246009c06d8771010629fc62e8b4d207a2fda041c44b008b04140228027023a020c0e5831b07fa48b41f88c4c8637011408e8083020a072c01c802718ce0fcc169d229188504760148abd01b6009c60e804518221ab408284df09ba04745c784c2823b036c0138c1d023a200c3bd82d28397011422f411d820a01140148027023a2af460e8c1114da0fdc4b78c06823b047402281cb150a009c0228c67020a0fcc4b78c4283970474013831b005e0ff454780330a4a072a18dc11d004e0ff458b8a8f16ba05741068b91048a2f8208ec045010504160228029020a0472169d22f167504760768abc820b03b4041c029004e2b6c1fe8ace808b137c27084dd008a020c08e82d315fe041403080e714da05ac18d88fd087223e218dc06109c6137c20e84c511e9041608280ab008901f6045808900f90b4e223811d81b6009c0418c1d181a17d491087e510722fac34a8b3a820b036c0138083183a2fac35784d309be13744c984cf1339020e082804501b60b4c18d80830072073422390d314f230fc012922281070c6c06d82db023a29e40418b0685b700940178a48823b037c06d84e109ba0b6c91187c10f861fd423e866b0766020c08e8b0b15ee15fc4eb42d3820a011418d82d314f2370c1d9ca4901b600bc16d8a8b09c2137457c92230f7e1f0c53f872f0fea12544eb847d20421424331840d14e60f3484a8a5485a7036c0128ff50106) (ReplayFast.packedGroup 6 0x1f641a88df08ee11ec4f54005800a206a035c0051031017646a833100ba063c18a405f8c2a090202ec95711aa0cc418c818f12a501668ae8f2a808f088c1a8402984ce10542f3872101be2b1c332805d18360ea41b18bcb148606544ac82bf0515009e22c85e701be1bcc3908ffd087212740558dd50752009641d8bca804319d438187471f6a1552004c363102500160128005005e002427084dd02d611fc3fa87c3076214840108029040a2d72004c0210012293a010c0270012008402c8a8b0a5a011c53185eb0c22091452a4047808e0166002802502d6034a023c027001200846e88a8a804f00240028025005e416c01387c702d61dec52790b314cd009e0028025005e138426e8c1920b500260048ae5005100260048005004a2d048d087c70ef642cc5f74025801200a4010802522fe3002012c1cb005200945728a6c804b072c0108025182e2cec013867d04a22f32013c0210bd6009a022c225207d00960e58255167500160148021000a00948bf8afe804b00140148025038e01144d8805e808b00a40e38021008a00a40e3806121dd0096002802500520164035807d0382011c092407d800a0164030802921de01ae0148021010a022c0438b6d0b263e4c226806b014a113c03e8c0d05be2ec2052c06109c6137c27084dd094a24f450b88a11442106c27c848514461c744f381bf144d01ae010844d0052137c27084dd039a234c6798a2080b300a404c802109be077402c808b010e022402f81cd0142036c252845500fa301c5ce87dd0f0a1fdc1c58881132e2654775883080bf00a4044808b004211345e78455056a0b9c6068c07173a2ec41528bea80b3008402c804588aa0084226806b181a0ad417382e917622f340128029007203fc30080450fde1e5415182f50202017c5bb406b95d600a202cc0250c8200a2012c009023a0082002c021000a11340048b03000a10b427184e100b200944fa4059800a138c26f848100122c0c002842d004b103458383f103f50016004802909be138426e802516162c0c05c805900ba0594035847f000a1ef43f84059804a2c2c27084dd05b6016458a80b5189e11f202cc02514920b6c585806b00b205bc57b405d80aa3d7202cc02109be138442987bf0fca10cc02280f315e6012417e81e8804f14b40134025805203b401240278a8e158a012c021004e14b4073805d02de059401280290072002426f84e109ba46843df87c30f921f943fa87ff08fa198c0528c2b0a8e01642b1895d23d62e6c38740a5801200a427184df09c210cc218800b01e6140c2f783df014a2f445ea805912b9029601480390042137c26e82e908a6051442581ab0d56130c169402781ce01740b78165004a009c01480390042138c26f84e118b62f7c174845323420e3c3df87c90fca10cc2188045001603cc2818bc1028a0f7c59386df23f6312202ec02701720024014802101d62a2c539854700b225743328a7907e62a3c2f0810480b3005402e80590149032602e8017007207040e380c881d7047c01440e7804a034e27084dd18324682035c4e109ba02d423f4025804e002401084e109ba2d645a08b4d0a8e01ac5278025016a11f4331909d08a62d741fe8b52816b137c27087f10fea1f943e1843109fa0ec2035c009168200a401c806b041a015451f84ff02f21054341406b801200a4073818b1681009e01390c1004e00a403089ec804f00840138a7f149e46843df87e5008a03ac52e40278a36138426e802507621efc3e187e50fea11fc0b782550042137c2708b4d165e10cc02280f316522c9c0f380488013002405a81ff004e034c39787bf00d629fc4298c5a80d7036c01381ff05b602d4069872f0f7e0ec428d8b1500d62a2a013c0b50012008401381df18b6113458a41df83fe28ec39787bf0012077c8d08b4c83bf07fc51d872f0f7e009c010844d23422b9a013c1ff016a009c5ac81ff004e02d401485292342077c3df81650e5e0f342458b8c83ff072c0108009181a07fc0e580b5182e28ec1538028816b008405a85e10a5a0b5453881058732139c80240b981da00a205ac0b50052138426e80b9151e05745c883cd0f9e1fd428c847e817302d405c80db00d62c5a05cc0b5001231742f0829f017102d60e58009005204141998c0d07e630fc1fe80b518a90cce082802902ba00240108445066614841fe81fb170e00bc5a883cc866700a40e58b77079a0a9e3e687d900fa3f92082c1cb001200840828c0d03ff29b4226806b15fd041629083fd0012008408282db07621efc39783b714fe111454241fb820a00845858445161d04160108453089a315205cc02901da026462e8a930bce0a9a004c0b90052138426e80090fce1f2c3f983cd020a072c57f8b7700d629b423f803301ce014c50541cb805245fc01041058fce1f2c05c802108aa0412004c0b909c6137c2709213008a10cc218800901e614042f783c50f9e1fd4014802109c2137423e81cb15fe2bcc29a90b9162a46cc3378a4915ee0b945b081e9849e2bb20e5c02108aa2ec4075cf9303ce2c9a05cc4e309be138407584330862001405c40eb89c613843f387eb0f961f0c1de83bf09f6250a05cc00909fa2d441df4083808e0f42014c333010613d40148fff03f5020e01480eb010602e41ff8b0e8173072c19980eb004202e40f4857b03fe)))) (q (q (q (ReplayFast.packedGroup 6 0x400c1b78bab0a82013c0388f83017e46541da84270a1617742f68457001204f417788d300de44ac146895b0eca19143c58946827b04f46658eca830b0bbc32c4129939e1a1a08ed1951756014c20f40bf806e06148ca91b30a12142c29a90c1023a04a44e3858f027605f4343903312c602fc0d181a716e60fb402a411da18246cc29a91950446061401b811d046705fc030839a830b46cc2df85b3081e104c37586f9200600dc28585350a5e3f740778075002e0144277913f20fe134c27b8711145a11042288a91030a015c119823f0db6270a11fc8150f520fec3d242339e8a395479e81031e8d088e17890330d0e243a110c5e70f2507fe02b8ebf05a20aec71341fd80c2410c13f842a823b3f7402ac055023907ee5cc813b163900163f0800483d31dd48a5408d82ea05ec04641e7898a1d920efd0c1024d035e10a80b301ae46020e7d01f0442494481081ce83bb00c44ea402f805e00b454041bf93a22442071c7191db5021e29780872366049a043c3bb0bd614bc30884930cfe19f40438935076a00448d98ffb0a860c74166846101c60fb4040849d04de22b2071c461059a2ebc1859177084e03c4071803d00120a241b088db239a44ca043c52f076a003c0df85470cca467c0438ba0837f374449a852f076a00440ee83bb0e3213ac0df8edb0d320fb20eec935004a297c27741bf8d422ebc622910d21d6109a072c0e50c1106d60018f7480130ad400482ce82bf0b5c16c812e8213429c1a940bf856a3d3a04fc0b101b2430c882401b836a006c69d801b232a45fc343809f1241006e8ca8109003602fc8bf845a817f06d40778f83232a1e7200dc08b036a11240af919501de3e0c0df801b005a42fc20f401b85ba03bc7c19195006e02fc6b79229003502fe3bb88270cd2187435680be837f400c74841b5836a110c0778f83232a400c74881bd880602fa0dac09901de3e0c8ca9003011646cc29a815f036a39047238e45037e026c1708e3c836b400c0ee81df01363a448d98509080606f40da8f1a83bf400c78c81031e2507761fd8e90836b17d407d82dd100a23cc47b877102ca06d43f28a891f9a0fec243861a837f391c71f83fb1a7506f62219195200604247208e3d1c8a0b84723415f87b633d480181bd02be1b4416782f112c906f672481bd037e33d4084c0b7021106fe72481bd04aa3c9a0ded19519ea14bc72485eb0c22091c749408b83ba022c0df8dd7089e06f409741dd837e375c2f581dd1b4906fe0ef81bf1bbd077e0938401181234a20eec52f0c224654194408b81160aac46441bf837e049a045c2051bb6022c6eb83fd1bbd022e6ed808b1bb241241fb8dde8117022c0e0c03b1fe506fe1028d2901de179c48a41bd8c2e0b3c17886171bba1a1c8d4406f832245040558d7b037a0644055914100ea059469e80711a9e094c0298f831ac601bc79a8d7500ae10246ad41bd815645040c88d7b190e095469e41738466213437082fa8147087488f80a3058e075a092c13b0199047e0f58bb48213113c084912f02210426656844f023e19ac084900308a23c9422183dd02063c7208fc6170d0e185c20f82d91966258a088ce9b1e4d0426124872c81d7093471040cd844a055421440a98a7a10d2012c025007a3f8a012c267077645dc06f86f30dd603ac1dd803d0b4a155c0308111122223148668313105e25e2010c5eb023e1ed4012826701be033405480390076464405587210c1a008491a89448043037c06680a9007200ec56384f3024e1c8431986750cce00840848395061602047fc87068213037c56384f3024e19d406687211b1231b4084829308320d240fe8058823f16bc2d885d920f1032613380751252234c8a4402984fe01d2013c337156100962f5872101be009c0648125023e00e42f386810ada18bc1748453014e071c0e0917509de099c20a8a3106c607e45b4817500520092064c6510191047e85c8fc508aa141c34080c9823e032454840278bd6009c7e2917f0a0e48d40de40278bd645ec0b987210bba183406f8ac70156047c15486810c6a06fc2668026837f17ac39080df158e047c34086350bba0aa4055919122f606fc57281dd0e7a0a347c88dc716d225644c6897506f2422a0eec5eb0e42037c563811f0d0218cc31a81250156108c8c8917b0bba179c0ee802507720f1c70041dd8bd61c8406f80ab1ffe05cc18981cb895a1e220dfc5eb0bce1c84325855304864834329923504ea144c31a86ed096200920c5c5dd055105ce2b6876b024d049637d8324823f1bc432983d2823b013c20c4109855248f438340a78072029c31141058046327a080c411123d03fe4c3891112ea20244c640f385ca04248db40eb8a5a15142b340e78ece08fa057c637015d036e00b835c815f039c38d84d708d202bc87c91b0815f135c073871b08d22c9c81289b50c16447405780db0c5e03cc39d821b06a603aa079c2e501d714fc18740e789ae0a7406dc60b043e1c7c1d6884505ca447c15840b58d7a1b0c05a85e50a62176c2ce40d3826a368205cc3c904cd02d631d85310c5e179c8ee86f90d8e02e414e8e8d00c208741a98127016a1c5a05cc62f0bce1b0c3028a710d8e135410f83ad0172197c19e8da0817319841a78135207e044c0eb40b581ca049a052c34b04723a32043c65309d102160ba8173024d) (ReplayFast.packedGroup 6 0xd144ac4269806208ba10ed19304f21872053c0a701d31eec0ef40a7843a0d1413480a101d2029a134c21d03e200f43dd90c10cee0d14043872504d23ffc2628bcf0e0e028c3518497110d09a62f58268843b17ac10e834506ce203a134c03d085505160508144843b410c61a8aba83e307bc6e8812683d71c9c83f41af8ec63b8a0ccc5231631056601d8158805f00bc6d4417ba23a144a0abc337055504c62728131183d04e6050817b15d504764c08ed112f1028e051890a814b0d8c03440a3807a018406f811d0146029409c859f0d820ca408440a58146037c4be803d023a3a341498061014a154437a8a768273037c4be803d023a3a347df80a301be25f401e811d1d1a0a4c06180f103f2167c13391890ba20c145a740a381be25f401e811d1d1a018409c8351060a028c076920d0d6a384c5bf856b1a5a18fa051c03d00c204e41a880a32182034c733413981be047409c86cd01be047409c897d007a3a345518ecc82730e6433340b989721a748e640a3843a037c4be803d023a3a3414980c30b3e29c426a8fbf03f206640ce879704ce2ebc79181af01720c142e880a2823b047401e8fe304cd047637986f901be167c35a8e82821b07dc0f582ad021a0bba070c08d2085033e25d878880bf0a0c5b6805e811b179c019813502fa0d0c19e8349011a033c07083bb1f2624444ac811d21360ddc4ba411d88a628dc4c640e1851a0d0c19e8349047a0d9485740cf807e0d0c019817d0e520cf4070806106920cf41a18729051a00cc0be8135044a05d440380cf047a3e6c7a187670a0e175c20d907f0a0a3fec24b895881c3256416185dd080d033e2868511047a3e642de408d806608940ba817d06860a34394833d0692205c04685ab0a2215a43768f9903e21d0c2de403381c200cc1a183490da6179c067403381c20d0c19e822500c200cc024860b01eb01c46bc4033844a03841a1834901ea0a3419e8033023a01843a1818322b638ac3788913009904760ab8b9881eb0d245cc806101c200cc1128157207e24a48ad8bd718c6480c37c8597088a4472070c34300660cf4112806101c225641da88130a160abc6bc403f86920eea019c343067a00fc0be8037006603864b089588067179c0708343007e05f4019803712b20e2c16f40e186920cf41a1803f00220a34007823b02fa00cc01b8013009203d408e8139215e17741a4833d06860044146800f007e05f401980370e5203841ab8791090639dc83f8e2b08b21bc41b48c02827300fc01b803302fa0044007828d188203843c884831cee300c22c411d8a1a142428887430d32322c289897b03a211144e4866081eb0a3407a826d0ad2256408e8b1f05bd00fe01f828d067a004c0088343069201840558139009209a45b48379009904e601f837b0076089409c903f067a0d0c1a4896101750dee0308714807f0d241dd8139007e0894146833d001e08ec394834300c20dec87391210bba00246fb437b889e44841bd438b90460b5c0c0437b920e24421bcc4d71fa604d44da4365851a1ca419e82251472042c7e989ca863723bc79942a3885613bc18d41bf93c60e0449b41b18b0a20f2067d04311a601840558fc3019e17ac146841b0bba06fc494891f036106fe4698061090a02ac39584d11f86033411290550306011432e81510eaa1d0c1f380bd0e2506c611285dd0e560d8c2f588d300c205943c88a39084204740df886c819f234c030848501561cac2688fc3019a08940b282cd019e06c41b1836521120eec14491d110da06040dfc82305ae0a8c0df8409038d0d96166837906c906c603085bf0325033e16688d300c2439c067851500c621b40c088231222262416b81b112c6256c3a9887886cb183414483d523a2117443681810e8642bc2b2866110460aa416b86a911b60d943c8871286f30a0c14283d508ba42bc83b905500bd0d862918cc4866714744d1404380863672198c4c10ec50ca631d8e82864b4194050913c85f7095c12782fa863b384466141d3843e06740e98ede862b039409341d38142074a187c50b0a22143c7de847281fb144c34e80fd0b6218920bdc06102f605d440342f580a60d620e3cd4b1abe092469c40d3a25a037c2cf91410ad62b0c2518f44814303b491581cd0142071c2d4813502820d4c1a7848502c2034a050c0a122ea008421542e79cde095468c42df981221b216dc5b516190a6622781d6820314ec07785e70532068a070c0e10201042e0fa810a84e3194420b424d8df609c2082c0110499038e31780e2816b02d405740318062041216ac039071d0b4e01e8acc84b31c7c12c42c7822a207a15dc1f708490ac66c18ec6854b1e9c74841338df618e2088c061026503ae08882a504a603aa155c78f05dd0a9e0308350854b44a473d42a397a621e214fd0ff21a90a2e82285cc84df400406f80af2035014639380df175601d402884b30f4509462f3859f09a2152c485424d803202245864083881a099c15c850509ee13d4041424582ea05ec0fc4243974616dc2dd924c8483118c3d5423fa39a02fa106c5b50b6216cc4dc8d488347179c213419f8e160e94347413d80c21dca096cfb70b0e1ac208ec097017e044c4f78ccf0802398204bc0ef0bce0a5c04b812d084e475420a830a817f00dc1ad811d041a067c05f8267023a43040bf803711a6)) (q (ReplayFast.packedGroup 6 0xad431088410ef60aaa00bc0c9043604d402880df00ba005c0cd8541125201c42798ae3039617f200bc01701be24a402e80c9026a006c2f5810109e60882080c0c9026a003c7a4401780a2099c06f8f8300ba179c0ae8b4b1252040404085b3005201c40648135023e17b4151873509b6197c00b80ba80bb032408f827f00b9047e0288dcd0192086c0fd40f393c603cc507410f96864742014c5eb025200a4064805101be13bc133856d0ed6047c0a1810f00aa106439f90de821f418c087813082871a1c2b6860520b21c8413880210bce21543199084823f15b43b590590e4209c434380c900a2037c27782670bce047c86f8419028611640a883e1249905462b686870c0a3bbc06f80710881050e2b6876b00a2037c39084ef04ce032486f84190262054c3a08358826304c424a90590e4209c43438131167a4932098ced509b1047e08f85892499047e0bc841105e9032606f807480a3014409885eb01be01d40f5904323be1a1c0648453023d032682181310bd6037c03a80c90286089c03889290ae2437c1ac414381be01d411390430e4e014c7ee8741006a047c86f8b6d063d032606f8075044e106c0648053050e09f47ee823b16da00d408f40c981be106c06485eb044104c6028841b01be032403a89290262115c1f441318bce2d2a014c0df005102b606f8293011a01d2030d0bf00c21ddc28180ac823b084c10b886a8213027489340ff821602440fc40f796fa3642079c1bf21ea24da078c45713bd03b61048215124d038e24c84d8818b02c405989a4802f07fc15b808b05ae0b047124013818a0d2430980f1002e05445d58fd301e2004c39080171756054400c8ba5089e021c76680ed018a0d1c5d186cf17561144873834103b210bc1a480a304ce0f4c1da84190a120fb4071814281e31c8407680c506820d1c7c040ed818a113c04380a301ee03141a3844f01da1c840438ecd01e2089c469845106820d2411f905506d61f5425340f1818a0d1c227845106920c4c256881319c503be293836081db2774062c08720d5020e07f887c80c31abc0cc40479076015a012c873007a0c4c01280ed008e03140308fa70f110186030803d01060d2c0128a7b04cd020e08e863b0105011e07780468107047443980a301be03c42b586310d3a042401e80c501da020c6c8818081e321cc07680830146031407780c28107047443980a30da2020c0788061004a21cc73380f281e3037c43980a3023a1b4404182cd01e20094133855d0e3218c4190833b02661a743b4815a823b04740128986823b0424488811d026200f44bf413180c2233419784bd07190476084803d1222037c4c49141139904260a080ed02d200940eb84ad007a1e2207bcecd205d0316043887301ee03148bf844f089214d422a863503ae009413382430cf6199c346862f0c2e00f4077810903ea04740b0924f12da09d47cd840d09561a946c9883b1e7e33fc1278e96823b00f4189818c821300f4030802511760c4c1c891cd004a018409884e5183e04747c640c590e6018401e808701ee3b345d180ef018a04241a580a30626009413380df01da03c40ea81c909ca307c54389e9138228341bf85910e2643f41818a09033a12420eac0f700c221cc01e80ef018a0d2c32a80871d9a2e8c0848313004a47340c68161097621948a1418d804a01840c68c1e83933f44225844303ad031607b8873010e3b34051902f004a01840628a60831b018401284e5150e037c45d8f8d023a13041c0829f1419031607b8873067603bc04380250ca6063406291e3072221947cd87fb11d903160c680f101ee21cc19d80871d9a03bc01e802504ce031406f81f503aa112c22187fb11da0c3c6e2836d03910756927824b081a43cc1e5418d81e203b443980ef0146021c06f821103ea0754221824b03190846439808701ee0cec07780a301be478c7cd818c823b009406f85911972283207bc873007a028c043802501de018407b8211138a1b94225811c842303dc0128061089204767e88da081ef21cc079c03d054d034e88289808187216405ec0031465009601e829301de049c8968313083a037c01e898900c200948bb80bc804b03bc01e8025055e38c406940bd92222314561811c804b03bc01280478146049a012c41d004a03bc01e80470456037c0618e8d024e03cc05e87230566199a05ec06106a203dc8c7404781de00f40308211017a049c37486f10cea011a108c22b00c2113c22491870496463a05ec061007a03b407780df131210740f88025024e0c4c4bc88c70422047456180bd0e3a202a159c0df131208ac030812709f20c4c35f89791302231c4c682110aed0096077803d00c200941618126855f00f4077806101460aba012c0ef004a00f420e8061024e3e3c5d180a306a20acc1719101133d0b0e37986eb0df2295c2dc924d06a618ac31e905e855f0acc1a941ad9f7e112c1c84089811206b2155c523045d09e607c833281b70bf406d91c4835b2b4414987b307560aa20d1c2fd07520eac541414b8202052c49a81ac820303bc0a581a304f2052c602842b090a0aac080417982f24242155c42b090a014c03a829b02f2089c841811f14ee017a13cc5e7029505e60bc803502fa1dd4208868284db05e4030910d085503a603885a7125206a2053c0e9067e029c0f8808712c2) (ReplayFast.packedGroup 6 0x1ccc064917b06de0a34093834f004e3682076c0ed01be29ba078c6f7024d03b606780df0156028481289b50bce1b4406f80b509aa40d4010897b0d3605ec803911d01da18ec14680c50622284c20c826681db179c368897b0d3a05ec23380df016a008414990f905160312067c0df024e005c05540c5869e02341a640c19a0633fc0e7808387ee33ea02ec02500ba020c393841b0182033c821822d066e0cfc06289fb137a239423c89f51ffe443489c892d13fa045c4fb40c58106009402e80c1118e0094062887c81a700940ca40c5841e020c20d80cf051a0314821833f066e009402e80c100ca03643a490190fbe17ac0698231240a42dc4d584790e72269a069d043051a009403a85e70e26009403a841b01da034c1fd8aae81db009420d9191028a02ac9288b6f01a5033e02e89788183106c070888b13b6038407688d3124e027489387490ff2217407088d3124e279435b80f0810700940608313019e05440c791df13160cac4ac87ed061a020a067c0250b46030602e89790182033c0468150819f3cac060833f17790306067818f0182033c19f81de81ef023413f40cf9e560304046828d0c062e62060c05d13c2249c07e80c10e9e203407b8327019d03de02e91450e8a2792067c9e304ee363489c89de8183017449380250212018c07e89e1111602744b381e1031e0c9c0dd8d81022a033c19c80c0819f03f484080cf01ee0302084c02519de222a07ec02500ba249c44588dd00ca33bc02e88dd124e27843a5874f0ec220348a2847b13ca278c32a85eb184226dc07e816709ca30e44ef405d804a0e7402e81530626056c098820702122264475893300ca05543a787b7073e0e9c1be832706762702084c39d004a056c098820702a60c4c20d816102d204243a787b7073e1d648e6833b028504260128109032e3d5c496416982c2106c1ce802502b604c41038153062605a432a833b02d603f41cf87b90ea204260848cee81fb179c07e84b882d70e7401282070bce065c496891b1eae1d3c3db839f01fa0dc20b4c5e702a604c41ce833506a50586012887c8263056c0a98313004a0d040b0841b026221dc449889b038a1ee43d7885d113a1adc22b88968263058442e815b02c20e740a98339239a0c4c10a839f0f72106c1a08751026226340b48619042a1c9c83f8457095a067c198893082d30cc448d416182a60ce41a0815b0626017401288991266283c4e081c506fa1ee40b083311421058602e815b1266054c1a0833913820df45078313038a1ee40b08a09004a226425b876282c3179c265869b12f5056e02e8ee1130d054e02e81df130e106c0a9415599de24ca084c10900ca23920a1c39d23be050a0a8c15502a1054e0aa8267044e01440c44143804a226c50a90871a8a27ea02ec14300ba05540a8815a8287077c02ec05d028617ac772414382860e34256805d073a179c012816102d235dc38d815282d31c6c2f3826f0bba05a487c835282d30aa434b81550672086c7e9807109b6317c54f815d228d05860a1838d095a01742f3911c82b7050c1c684ad00ba179c88e84ad0e36179c81a815385521a6c4924143873a0c4c8ef85eb1785017602e814302aa45ac1898151802e2cca0a1c98d073a050c8ef8a8682870e74390865522d60c4c46a85eb14b101764c691030286017445a832f150d050e4c6910309da0e748ef80f3071a11d48af9139125d01761ce898d220645ac02e832322be246c816894906e501768b5831300422634881805d02a219540a1405d862604d402e8f5082a30c6449141438e421a2434285610abe176491e84e6826324dc08489fa81a7034c4a640f58a3a145c72b40ed842e083c07689e111a6237201ec60b007a0cf407a8f90823f009414e4101804a10aa07dc3370cb902a60a4864900d617fc17c4097817e32d404b8e57014638e40b785330bce00940438ffb1f8a10ac1118187089e24145a488b4812f02a422780a908aa14d47e280968153021c72c80a91ca61ab408f845b0b161b4472885f5017e32d40118f2d0746285441c86870e5e0c5c1278e4d1c2a154c0d6864a8153047c7288451010e008c2ab8e590bea02fc65a8057020203ec0548e4c823f11240438023017e32d4225805704ae38e40b584431ca6162c72c8f2d0da246bc356824f142a389c4788e1524862c02080ce59004602fc65a80570446093c8d78e152046389a04bc1d716922442011c0971e02028c7a28101004610047974023823e02fc0118e54823f04c402b811f089e3d1a098c05702020264098411f812e3c040518f4508863cf40818e54820300946bd8101025635ec01280971e020404094805701463d14797852107fa3cfc72a811f1e8e111479e81431a0205ac0ed8247216206ac74c82b51b9e2a4456f8f34828700946bd896f0201047e01280971e0235ec080812900ae047c7974129814236ca080c0971e02028c0018f44812f025c02b81291e5e040472a82d107fa3cfc2908313044605b422290b11e7904060948f2f012e0c4c7a285e7020235ec0a183f51e6e15ec24682228287025c02b813184522322094c0bf2029025e17680351fba014c04b8f45017e3cbc09184011af5047e55c8e54820308147a24023965a028c7a28d010046115422584512286040409c84031af504067a380a31e8a1ab479e85f50a46))) (q (q (ReplayFast.packedGroup 6 0x3b044288efc8287006c76081271c761d5c784813b1aca0bdc75a8143029a00b40a2414382861dc20a6c22f058a0516091808a8287006c3be8bb71df904ee00d81151f11006e09d8127232a02dc00d8451024606f43ce413b824e400c8ca80b7054904b60fe81de80631c142ad80310dc21b74423867080631c142e7882d1056212441b80308257095475040438006010c0da83f91ed104a611386e70b06050c83f405b813a24da02cc1290276028c06c88d300b2114422a8b85090a04ac0054059825204ec09c8145011a0cf4242872b00b601640ba822711a604b40a18411081e160c1f283e1055a09141b481a880b30d240468059014634b405e4145825204ec09c88d3028a21748e6414581460c4c3c384ad01f1050e24186b1026349240fc40f9922203e40b081af12f1016601f8058825712e436591cc8253089c06c8085031103660be8051023e05f482140b1816203643a687490f3640640b940058c5e045481786970d3208dc0028ecc812f025c5bd4121826a16b208ec0a31dcd042e0f6810a814304d405041098592098a07ac1b703c903b6084827a8067234c18980ed095a04d4019878881db04d40eb80ed11a617ac07a41198bda062a07ac1350066046410d832506ea0ad4084802301ea04d402b89b503ae06ac0b28fd3017e05740d08e4b04923a5208cc13503ae0084062411788ca042208ac2510211044613690c08213179c080403182324182017c1dd006200ba064d0e519c5009601280c881ff009408e40e9804a03a207ec025110d03ee012831a80df009403740b5804a02d207cc0250415037e012835881ab009421b40d1804a108a038c02500e10306012891e815f00940c840ab804a201a054c025158d0286012870c813700948434099804a064a048c0250b4d022601280d081070094442407f804a21e203ec025113501e6012887e80d713340e94039a39a0002005c0010046095404b40018016000468180a3165900060008c870072100c67f4039800200e467b800b0046321c1fd8cfb0136113c221806a80b7009421340398002321c0058b2d01461004681400180020ad465a803900ae0b74682802523220b1466f8f9100ba016a01cc025015608146818039039a48a40418cfe8003002c000405b804a02ac0d582051a06002c0118cb50a3a016c03c81cd00ae01fc682844f00fa33dc38484d3088a266467e847b189501fe65a800b05ba000203ec1cd00ae06ac102800b004632d428e8025089e02bc2228cf719be42f416290a480f301e467f82051a0645fc1fe8cf680f30814681805b0016008c68286d10cd21c22035ccfd19f20b84682405b80b6028c68180210016009465a908b00023eb415a813900ae0b741628d0519be19ec33a860b20460f6417e85d3040233e432b824119f9016e0108cea80b317ac08f400b8776001e2f58005814e047a000c023004a32d45968e892116147412480a31a060014003800104e609f46698059001600b47d480570f020b8c17488271a0a19a410e400b8146340c81d8c870ae6008c28e822f0ee21de43be875b04be20c4005807919f6328409481ab0242015a02cc0230a3a294c67b40018146340c01288950002321c1fd8cfb052e17b42ee824d05260ea407d4001942622540518d03004a000414d847107520eac19b8343021608f411d854d22b21974283850d00d611cc14788fb00b60aec05080c08003284c44a808919a6008c67c853d0146340c65a80250bda177401082a900b201ac0958cfb00fa20c43c1877d0fa21dc415580fd000224e4467407d813200940e08015175208ec19c83370f1a053403e8ee901a901ae67b83fd07e633fc89b8cfa80b3340c012841b15d2017411d88bf00b61222003c005165a028c0118cb521163a240128007052e422c65a80231d122cb40518005000e0924509802510f2251c14980b10752023408588c1041e03643a49019216e256c20d8058800f340c012827304fa334c81d8c8713120084146896310f2255c4a583a0800b2cb40518d03004632d428e908b004a170c2ac855b0122334c06f82cd04e60a140028963015201ac003807e80d7028c68185c70b8a1474532806b0d1a199c68285f300fd02a6012874901aa21e2003c5fb0bf2337c5808cfc800b2cb40118e89211632d428e85c30146340c2e285c70ab2156c1668273004a024406f8c8719a60014003807f8ae61dbc3b687710f0a3ea4155400780fe001c66f407f8676334c17182e500ae341455c88bd0bea33dc67d8cfd108646fc7669150800f17dc31a8d04800b09cc01280a31a06170c04880df190e334c2b98a650152001417982fd19be001c03f85ff0bf601aa03fc8e119f604a402b802d01f22a941174007804a1d243d880d5148a2242002c0a31a0615cc5328f9b06a233e407e87710efa1cbc3b7825f04ba20c4003807f0d260f0c1e08647000a102a07ec0a31a060aac016811100ad02a601283370686220c4b888cb01aa05243a687490ebe1e6c05481710eda00b48cb409184fa032444a829b12c60ea4392833f0cba153404840dfa44a334a064c27d112a0a6c19b83a9075609ac2a680fe80eb1a6431b862f0de22e6489f862904cd009e013812701be009c6058074804f032401380c580ba0312013c62f004d032631d80278bd603dc2f380270f420cd479540278bce) (ReplayFast.packedGroup 6 0x9c005d1410015009e268911a803b17ac00980190e42009a00cc00f1e5617b47ff80170bd6004401085e700ba02bc1a8828d018622fc55740038bd6004401085e7018600643898aaf08861144227800307f60b9c70c8d1302063212009c039006a003c242841b051a004c00880210bce034c351801d00021b4c228815f03ce00a201ac039051a004c00b831301a63cac19f80348073005c009805d0695004e0098039002e02342f58033089e07ac03780130072179c38d8075199900e62f580110042179c00780c28027005c062800f002e02342f580110042179c3908ecd008e004c02185c90d9200e42f387210bd63b343648011004209548e68096808f17ac00880210bce030a00ec0210bce01ec660401b9aa635641f98d508023005c00d801d068e00442f587210836009e0838b94803b004400d840d08360c4c00e8027011a0a340698035930e05844b588c7129a03fc0a480b0804f004420d801b081a00741a58033065900761a082908037004420d89871e56006c019809480370c4c795808d0f11006601085e71b0d00460b0898104ce1c9c00b8fb707ae01744b581f3129a02640088019229e0fa400a8672803325e405980210bce127c08e80d7131a02bc38588d31d62231a008c2671f6e17ac04c85b5001e004401080df115a08645578515019602bc8b081b88023005c7db801b002200642da88ad0512031c2c183e902321ba400e871104cd00768cc835280330a4c008c01b07ae0ea4046828d0052177404680270e5200443788737003a01e400c81f70842069c80f84f10012183c069802b834a0002014c8c1128e256c03f80fd041e027a00cc02700221bc40468737003a01e43948fb706da0c0400c83e900520304044806b0fc6204c4d980fd000100a60468737004e1ca40fc8307218200ac03587e3005100ae0fc802102c617047b380298012230432289b3198d00761f5843b0033005400c808f221607e2008c08d0e52008436b86fb055209341f585050022023c0398edf095e24440698c7c8037083400d872907520a3444a810b0df60934098401b841a3edc01085e70526006c860835306961c8432a82b1115e22cc37d880b0a0a1a7c903883b00161e1a00dc20d0bce006c1a68721003a024c210849b0942069c80f86d5241647c427587350972244430f9142803b007437e822704cd00761498283048a1e4400d834d0e42083401081190dae1bec4058ffd0a0a1a7c903883b008e314c0eb920b2286244416384be80370a4c1418021060a0bf411c83410036244408c80b90a0a453c1f7869b093a1a9c02f8245008e089c73182c70175006e80f821b00bd005e093800f8042179c21f8017003600dc007801d005a2d2c0a5806d010200ac200805d054a17b439a401da18203dc007802923bd003e0108017003600dc2f3800f0bd602f431685ed006a21b4411885500a2099c2d990c1011a00740b2807100ba09247918053018a012426c86ab01da18ec1ae8a2502123a12029c5b3218205fc0468313002e00842f38c6f03c60d8c06482c51d0901262f38021104602f4124805d10da031415a8053009209e474240538bce008442a8a250cd203cc265898c801f4304028826708221e4404680170036003c2f6810f02662bf406f4051a18205dc0468313002e10fc393841b20fe12b402882b902523edc1f484c706da0dcc07c4051a182023400b801b006e00842f3818110ba450200dc5eb218203dc00d8051005200848ef802d00560ffc3c440518036099c7ee804f00aa014c8608791011a043c06f401b80a202b48608021003603647ee804f00a21e44393907f0bce18b4029816500e20b6c0d8811900b619d422280af018a0ad44d482952162365409f8d5480b743047ee804f00a21e44029807105b606c408c822701c2036400d85e70a6e115c7ee804f21821e44029807101d2332c13291f90309006e7ee804f00a601c4860835b00360a3416d805b04ce1c9c02880d910ba1c443c8823f19960bba02dc01b1fba014c15e90c100420c2c06780af0f39006e8d9850906b63f7402990c1087e3e7415e802101c6099c02a83ed019e3e8c075879d0052006c335805b01a9038e056805080ab16cc02a40cf82fa08ca00bd0c10066005a010c0cf02260082066c60702ad0086066841b004103360688a9280430084795812700662a4a050c00104aa008a03dcc7f07f632ea03cc6670e8500ae3ce802b022a0ebc5a5402b822a35c4015805d0bda1e64093843f01021cd2015c58b0f3204042768989005634ec6b7851b241a359c03c84451ad6118c2ad8ad880f335cc0938ab900a643040f4808a805700ac89a402d805a01b60f78126805b006c093806d1e1201ec6b28e3b0eae3c3c01682491d1500b6091848b00f23ad40168293019a460a016c08b005a09cc418877d0ee208bc16b8efc80f701b409d407980a609f48e98293027a01ca036c1430036049c0a28eb500f248cc0a5807b059a0a4c03680510bda009c02980e301cd01ee00b82cc80f3045478885732466359403d8e3b0eae3c3c139903b04be0ad43c2806d0506052c0e88f070a7a1db42f780791222005c050811f15c6087c39d4079a466052c0e88d65013a3c1c32b807908c6435c7854145803605320a1c01b024e050c0a28eb5029b2c2403641459c7648cc6b281151e22)) (q (ReplayFast.packedGroup 6 0xad400680d3008d003619e834900620132005c2b50dfe004c4094009804200640038049131a014415a80dd0045001e4ac801911de256400c83450686000e000802901a632fa000c1150066006402a8019000600b40038001010e374400e800312b20bbc02e80090236007a004c02d0d46091c00d4001800e000c01680430e26002415a8001057e04e400681c68013001c007895900320ea4001800900ba2a4c054815905dd0026016800700862abc0048455004a0a64184400980322564003839d00ae0504005400780320eac1d48017005a0a0c142800700ba016c000805f0012256431d834301a600a40134007802e0a14141801907560ea4001802f010e37447e081f900220ad400080071f0a00541a78305049a3b2200ac087000637445af802d005612d40b28135067a24448fe8041013a019a008c0190752005c1418fc103f2374404383ab000625641a1833705de47f400881c321960082008c015005a216c25a822f0ee21df44ac810d000600e400b827d04e6006412c90f7002201946ae85911e623ae46bf825a805f005c142828300320eac1d4802d008600bc15a8001000e115402c834f060a0c0c0fc824d018500be00b827d00320eac1d48003005a25641a18337005e034c014896b1a3e34243988c8f19b20a848d0402f92b200bc224824b089e13e46d0402f80060bbc228844b09f2092c6d0401f800600b487b803f003e0114686851f137d003e87b804e801700b40438713155e42ec3bb882712b2000c01782e9001e002c654800c805f021c02183090049000600189510002374412a8dce803b001c0158247029d0046139827d00390006001802d00020b5c15f8c98800f000c16c80108007000c4ac8007010e00bc22a80370076022c16b80428077001c0018019005e182c22a8959010e0ea401d81a3050601aa017c02d024e00640018959000e021c0308063005a00ba031c3ab05fa068c142840680c3001c043800312b2057c021403b80860b5c012402f9206010a001c02d00060b9409340038032000c003803305c60d0c19b8345002e016c8df8063010e4124016803b00160094007880500ca268411a86691a35000e15a8007010e00b400b8019073a00cc05182e305ca0d0c19b834507520eac7bd80ef008608bc3bb87ad00ae000c8118285050600242c08355070a0e1c017844312e60e5c154843d0c2a32bc0fc405781de00b47bd822f008600940078aaf0eee06cc1c4403ba09200ec37f81051fe500be13080f50d5e04ba003c02f0776001c017c017005a00cc017895900320ea41d5804300ae01847c98407050a240a030c95905ae057c036802480af00bc4ac804305ae00cc051802d05fa1c4c0278025027210045574043805a0282012c02d004900be01980a30c5a005c139802d056a0b9417182690ee21df400c839d07520eac19b802f00060a0c142800900b643dc016801d04aa010a027c04f048e04aa027c02d199100960128255192901160168d0b048e3a8a01fc02d182900be01684b504d21ddc3d68827005e422c389800f00160e1c1aa91bf21ee018430e908f167100ce0168126803b322468587c519a9006e00e801a805b00648608225005a0ad4022817d069200fc019803d807a00a40344033a182011419e817d005a00cc4b0404583fa430201bc2cb00ad00b601b90c112b20d0c08b8033181243dc0168253024a460c0f7827304fa010e7ac80751b0900de86089590686045c0198c0903de1e4a019c0b7006e021c8608c0900321eec1128fdd009e005c014806f050201144c68c0b0fda1c7c021803280df1eec0438029006e3f74027822505121bac1d6807100ed011601b8fdd009e0a0403781350062075c227804480df1eec0148037044a024405f8087026e244403b835f07060bac4ac4033814a2562018c13500dd00966d68dbd048e329a007c00f2115008e01c8023000200cc018802480b301640104077804608941a180fb12b201a401e815f19d901960418065119901d681d8eb680e704b400c407191a60082037c05b15c5015e168805680db0a0c8db406b85ca0bfa031c2850506011602283ab0752002600480cd12b1017e0f885490012036c177895880bb473c09c805d05aa2bac10f831480bb04d411280850155016e02d819b1525016e02d812700ba087c10180e50dce04841b6405d80b6049c0788077044a2eec1b6405b95260eac7ff802080ab01440104045859e0bc44ac4031890a01244c684ad0062014404d8959008a00e2029c383004501161c187630b22215c35d4031890a12b419e822d00a20124189806312b201640c18045028e00e44c683830062274c50285910ec619343cf883305f6172a018c61900610146821834922ee43040518049131a00e42c88a93015e034c648404b814e0eea024c4d1090a0062013c0271a3d011e0138cc0804b156c03e400380060092021c003022100e60018988806b000c63440338006189a014c0031a59009e0018ac28043000c08040198006047a00bc0030599004e399871f067a17c2008c2bf0095003e38986af0017330c668831c8007006400b8033001e02342f580110042179c001800b0185000e00c885d0022005c00980190672099c791800f0005007674f88c31d510066009801700320d142f3801d0bd6106c0f180110042030c31a8ecd01a2) (ReplayFast.packedGroup 2 0x3201cc051804b0002430400382b500060014007800c80070004860817d02fe001c15a800505a6000c01e800a8007000400282d30005001601a80008007263400389110052014a000c019000e002400080050006003e0028135001600a405a8068800300040048019000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28990 : (runProg 6 (evenMask 217) (s28990,get4 s28990 0) p28990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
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
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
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
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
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
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h82 h84 h86 h88 h94 h100 h102 h104 h106 h108
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4273 u22 22) u36 36) u86 86) u100 100)
  have u81 := (R (R (R (R Z4274 u22 22) u36 36) u86 86) u100 100)
  have u33 := (R (R (R (R Z4275 u22 22) u36 36) u86 86) u100 100)
  have u97 := (R (R (R (R Z4276 u22 22) u36 36) u86 86) u100 100)
  have u20 := (R (R (R (R (R Z5198 u22 22) u36 36) u84 84) u86 86) u100 100)
  have u38 := (R (R (R (R (R Z5373 u22 22) u36 36) u86 86) u100 100) u102 102)
  have good : Claims4 f s28990 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3747,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z753 79),(R (R Z5775 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1943 38),Z6535,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2932 49),Z7150,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4794 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 Z1159 88),Z6008,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u44 (R Z2265 u42 42) 44),Z6715,(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨(R Z3118 u108 108),(R Z7321 u94 94),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z434 65),Z5050,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,Z6132,Z1371,Z1371⟩,⟨(R u49 Z2515 49),(R Z6836 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),(R Z7640 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z612,(R (R (R (R Z5374 u22 22) u36 36) u86 86) u100 100),Z612,Z612⟩,⟨Z1516,Z6271,Z1516,Z1516⟩,⟨(R u113 Z2739 113),Z6993,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z788 79),Z5853,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2076 104),Z6566,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2990 u42 42),(R Z7187 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z275,Z4889,Z275,Z275⟩,⟨Z1236,(R Z6035 u82 82),Z1236,Z1236⟩,⟨Z2341,Z6739,Z2341,Z2341⟩,⟨(R u127 Z3163 127),Z7359,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z484 u42 42),Z5114,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1404,(R Z6172 u82 82),Z1404,Z1404⟩,⟨(R u49 Z2547 49),Z6882,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3295 127),Z7683,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5417 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1628 u24 24),Z6314,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7036,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3579⟩⟩,⟨⟨⟨Z88,Z3849,Z88,Z88⟩,⟨(R (R Z967 u81 81) u84 84),Z5955,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z2135 u97 97),Z6608,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3018,(R Z7232 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4938 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1294,Z6067,Z1294,Z1294⟩,⟨(R u38 Z2368 38),(R Z6762 u82 82),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3211,Z7568,Z3211,Z3211⟩⟩,⟨⟨(R u106 Z504 106),Z5184,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1430,(R Z6199 u82 82),Z1430,Z1430⟩,⟨(R u49 Z2610 49),(R Z6909 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3353,(R Z7728 u94 94),Z3353,Z3353⟩⟩,⟨⟨Z702,(R (R Z5547 u36 36) u100 100),Z702,Z702⟩,⟨(R (R Z1788 u33 33) u36 36),Z6439,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2855,Z7081,Z2855,Z2855⟩,Z3633⟩⟩,⟨⟨⟨Z139,Z3884,Z139,Z139⟩,⟨(R (R Z1048 u17 17) u22 22),Z5982,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2189,Z6671,Z2189,Z2189⟩,⟨Z3068,(R Z7255 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u104 Z386 104),Z5008,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1311,Z6099,Z1311,Z1311⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6808,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),Z7601,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5337 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,(R Z6230 u82 82),Z1491,Z1491⟩,⟨Z2684,Z6970,Z2684,Z2684⟩,⟨Z3452,Z7791,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5713 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1911,Z6487,Z1911,Z1911⟩,⟨(R u88 Z2898 88),Z7117,(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3759,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z760 15),(R (R Z5779 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1990,Z6540,Z1990,Z1990⟩,⟨(R u113 Z2946 113),Z7168,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4832,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1181,Z6018,Z1181,Z1181⟩,⟨Z2300,Z6721,Z2300,Z2300⟩,⟨(R Z3122 u108 108),(R Z7332 u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z446 65),Z5054,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,Z6140,Z1388,Z1388⟩,⟨(R u113 Z2526 113),Z6845,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),Z7644,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z616 u108 108),(R (R (R (R Z5379 u22 22) u36 36) u86 86) u100 100),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1526 u22 22),Z6280,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2750,Z7000,Z2750,Z2750⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z792 79),Z5857,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6572,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u106 Z2997 106),(R Z7217 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4895,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1274,Z6040,Z1274,Z1274⟩,⟨Z2345,Z6746,Z2345,Z2345⟩,⟨Z3175,Z7375,Z3175,Z3175⟩⟩,⟨⟨(R u106 Z489 106),Z5144,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u20 Z1408 20),(R Z6183 u82 82),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2551 49),Z6889,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3299 127),Z7687,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z669,(R (R Z5469 u36 36) u100 100),Z669,Z669⟩,⟨(R u88 Z1649 88),Z6344,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u63 Z2815 63),(R Z7043 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3860,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z974 20),Z5959,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u106 Z2170 106),Z6619,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3031 63),(R Z7237 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4948 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1298,Z6078,Z1298,Z1298⟩,⟨Z2378,Z6769,Z2378,Z2378⟩,⟨Z3224,(R Z7580 u94 94),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5314 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1439,(R Z6204 u82 82),Z1439,Z1439⟩,⟨(R u113 Z2624 113),(R Z6915 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3392,(R Z7732 u94 94),Z3392,Z3392⟩⟩,⟨⟨Z710,Z5580,Z710,Z710⟩,⟨Z1809,(R Z6452 u94 94),Z1809,Z1809⟩,⟨(R Z2880 u40 40),Z7099,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3642⟩⟩,⟨⟨⟨Z172,Z4740,Z172,Z172⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5988 u94 94),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2229,Z6696,Z2229,Z2229⟩,⟨(R u44 Z3085 44),(R Z7268 u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z5016 u36 36) u100 100),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1330,(R Z6104 u82 82),Z1330,Z1330⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6817,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),Z7608,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z579,(R (R Z5341 u22 22) u86 86),Z579,Z579⟩,⟨(R Z1495 u94 94),Z6242,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6974,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3462,Z7815,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z741 15),Z5739,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6494 u94 94),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u88 Z2903 88),(R Z7122 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z764 15),(R (R Z5785 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2007 104),Z6555,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2955 113),(R Z7175 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4857,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1228 88),Z6024,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2318,Z6729,Z2318,Z2318⟩,⟨(R u63 Z3128 63),Z7341,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z5078 u22 22) u36 36) u86 86) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,Z6156,Z1393,Z1393⟩,⟨(R u113 Z2534 113),Z6855,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3271 63),Z7650,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5403 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6287,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u38 Z2767 38),Z7014,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,Z5868,Z917,Z917⟩,⟨(R (R Z2104 u33 33) u42 42),Z6588,(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨Z3004,(R Z7223 u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4905 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1286 u81 81),Z6054,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2351,(R Z6751 u82 82),Z2351,Z2351⟩,⟨Z3196,Z7413,Z3196,Z3196⟩⟩,⟨⟨Z496,(R (R Z5152 u36 36) u100 100),Z496,Z496⟩,⟨(R u20 Z1412 20),(R Z6188 u82 82),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2572 113),Z6898,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3319,(R Z7695 u94 94),Z3319,Z3319⟩⟩,⟨⟨Z683,Z5504,Z683,Z683⟩,⟨(R (R (R Z1736 u33 33) u36 36) u42 42),Z6411,(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R (R Z1736 u33 33) u36 36) u42 42)⟩,⟨(R u127 Z2837 127),(R Z7052 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z984 20),(R Z5964 u82 82),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u106 Z2180 106),Z6627,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3049 127),(R (R Z7242 u82 82) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z349,Z4962,Z349,Z349⟩,⟨Z1302,Z6088,Z1302,Z1302⟩,⟨(R u106 Z2386 106),Z6778,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3228 u94 94),Z7588,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z5323 u22 22) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1445 u84 84),(R Z6218 u82 82),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2635 113),Z6922,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3397,Z7747,Z3397,Z3397⟩⟩,⟨⟨Z719,(R (R Z5613 u36 36) u100 100),Z719,Z719⟩,⟨(R (R Z1814 u97 97) u100 100),Z6459,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7105,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4747,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1075 u81 81),Z5994,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2240 u108 108),Z6703,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3093,(R Z7280 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z5020 u36 36) u100 100),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R Z1340 u82 82) u94 94),Z6112,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u44 Z2467 44),Z6826,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u127 Z3253 127),Z7620,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z586,(R (R Z5350 u22 22) u86 86),Z586,Z586⟩,⟨Z1501,(R Z6250 u94 94),Z1501,Z1501⟩,⟨(R u49 Z2706 49),Z6980,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3488,Z7840,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z745 79),Z5749,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1929 38),(R Z6500 u94 94),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2914 49),(R Z7127 u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3769,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z768 15),Z5825,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2029,Z6560,Z2029,Z2029⟩,⟨Z2978,(R Z7180 u82 82),Z2978,Z2978⟩⟩,⟨⟨Z247,(R (R Z4864 u36 36) u100 100),Z247,Z247⟩,⟨(R u88 (R Z1232 u86 86) 88),Z6030,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2329,Z6735,Z2329,Z2329⟩,⟨(R u127 Z3152 127),(R Z7350 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z480,(R (R Z5087 u22 22) u86 86),Z480,Z480⟩,⟨(R u20 Z1399 20),Z6164,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2543 49),Z6862,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3291 127),Z7665,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5412 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6292,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2800 u102 102),Z7032,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3842,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z961,Z5890,Z961,Z961⟩,⟨(R u106 Z2110 106),Z6596,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3009,(R (R Z7227 u82 82) u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z317 15),Z4916,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1290,(R Z6060 u94 94),Z1290,Z1290⟩,⟨Z2358,(R Z6755 u82 82),Z2358,Z2358⟩,⟨Z3201,Z7451,Z3201,Z3201⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z5156 u36 36) u100 100),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1423,(R Z6194 u82 82),Z1423,Z1423⟩,⟨Z2594,(R Z6904 u82 82),Z2594,Z2594⟩,⟨Z3327,(R Z7710 u94 94),Z3327,Z3327⟩⟩,⟨⟨Z691,Z5538,Z691,Z691⟩,⟨Z1783,Z6426,Z1783,Z1783⟩,⟨(R u127 Z2847 127),Z7058,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1023,Z5970,Z1023,Z1023⟩,⟨(R (R u106 Z2184 106) u108 108),Z6662,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3057 127),(R (R Z7247 u82 82) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4980,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1306,Z6092,Z1306,Z1306⟩,⟨(R Z2398 u102 102),Z6790,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3235 63),Z7594,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R (R Z5330 u22 22) u36 36) u86 86) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1469,(R Z6223 u82 82),Z1469,Z1469⟩,⟨(R u20 Z2654 20),Z6930,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3417,Z7766,Z3417,Z3417⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5671 u36 36) u100 100),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u38 Z1873 38),Z6472,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u104 Z2891 104),Z7110,(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3665⟩⟩,⟨⟨⟨Z194,(R (R Z4785 u22 22) u86 86),Z194,Z194⟩,⟨(R Z1151 u24 24),Z5999,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u44 Z2252 44),Z6711,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3108,(R Z7290 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u1 Z414 1),Z5043,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1364,Z6124,Z1364,Z1364⟩,⟨(R Z2503 u108 108),(R Z6830 u94 94),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3257 127),Z7631,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z602,(R (R (R (R Z5363 u22 22) u36 36) u86 86) u100 100),Z602,Z602⟩,⟨Z1507,Z6256,Z1507,Z1507⟩,⟨(R u113 Z2731 113),(R Z6988 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3495,Z7852,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5764 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1933 38),(R Z6512 u94 94),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2926 49),Z7136,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3749,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z755 79),(R (R Z5776 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1944 38),Z6536,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2935,Z7151,Z2935,Z2935⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4797 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1161 88),Z6014,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u44 (R (R Z2266 u36 36) u42 42) 44),Z6718,(R u44 (R (R Z2266 u36 36) u42 42) 44),(R u44 (R (R Z2266 u36 36) u42 42) 44)⟩,⟨Z3119,Z7322,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z437 65),Z5051,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1375,Z6135,Z1375,Z1375⟩,⟨(R u49 Z2518 49),(R Z6837 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),(R Z7641 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z613 u108 108),(R (R (R (R Z5376 u22 22) u36 36) u86 86) u100 100),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1519,Z6272,Z1519,Z1519⟩,⟨(R u113 Z2743 113),Z6997,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3794,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z789 79),Z5854,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z6567,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R Z2991 u42 42),(R Z7189 u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z284,Z4890,Z284,Z284⟩,⟨(R Z1259 u17 17),(R Z6036 u82 82),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2342,Z6740,Z2342,Z2342⟩,⟨(R u127 Z3164 127),Z7360,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z5117 u36 36) u100 100),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u20 Z1405 20),(R Z6174 u82 82),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u49 Z2548 49),Z6883,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3296 127),Z7684,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z658 79),Z5463,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1629,Z6316,Z1629,Z1629⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7040 u82 82),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z969 u81 81),Z5956,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u106 Z2167 106),Z6615,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3023 63),(R Z7234 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4939 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1295,Z6068,Z1295,Z1295⟩,⟨(R Z2371 u42 42),(R Z6763 u82 82),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3214,Z7572,Z3214,Z3214⟩⟩,⟨⟨(R u106 Z505 106),Z5185,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1432,(R Z6200 u82 82),Z1432,Z1432⟩,⟨(R u113 Z2621 113),(R Z6911 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3359,(R Z7729 u94 94),Z3359,Z3359⟩⟩,⟨⟨Z704,(R (R Z5548 u36 36) u100 100),Z704,Z704⟩,⟨(R (R Z1789 u33 33) u36 36),Z6444,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2859,(R Z7096 u94 94),Z2859,Z2859⟩,Z3637⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨Z1063,Z5983,Z1063,Z1063⟩,⟨(R u44 Z2191 44),Z6672,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3071,(R Z7256 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z5010,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1317,Z6100,Z1317,Z1317⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6812,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3244 63),Z7602,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z562,(R (R Z5338 u22 22) u86 86),Z562,Z562⟩,⟨Z1492,(R Z6231 u82 82),Z1492,Z1492⟩,⟨(R Z2694 u100 100),(R Z6971 u94 94),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3456,Z7805,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5715 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1912,Z6488,Z1912,Z1912⟩,⟨(R u104 Z2899 104),(R Z7118 u94 94),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3760,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z761 15),(R (R Z5781 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2001 u40 40),Z6546,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2947 113),Z7169,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4849 u36 36) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1216 88),Z6019,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2303,Z6723,Z2303,Z2303⟩,⟨(R Z3123 u108 108),Z7333,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5074 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,Z6147,Z1389,Z1389⟩,⟨(R u113 Z2527 113),Z6846,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),Z7646,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z617 u108 108),(R (R (R (R Z5380 u22 22) u36 36) u86 86) u100 100),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1553,Z6282,Z1553,Z1553⟩,⟨Z2753,Z7006,Z2753,Z2753⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z793 79),Z5859,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z6579,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u106 Z3001 106),(R Z7218 u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4896,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1282 u81 81),Z6043,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2347,Z6747,Z2347,Z2347⟩,⟨Z3177,Z7392,Z3177,Z3177⟩⟩,⟨⟨Z491,Z5147,Z491,Z491⟩,⟨(R u20 Z1409 20),(R Z6184 u82 82),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2568 113),(R Z6890 u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3300 127),(R Z7689 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z671,(R (R Z5471 u36 36) u100 100),Z671,Z671⟩,⟨(R u88 Z1650 88),(R Z6408 u94 94),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u63 Z2824 63),(R Z7044 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z978 20),Z5960,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u106 Z2171 106),Z6620,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3035 63),(R (R Z7238 u82 82) u94 94),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4950 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1299,Z6079,Z1299,Z1299⟩,⟨(R u106 Z2380 106),Z6775,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3225 u94 94),(R Z7584 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5315 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1441 u84 84),(R Z6210 u82 82),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u113 Z2632 113),Z6919,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3393,Z7744,Z3393,Z3393⟩⟩,⟨⟨Z712,Z5583,Z712,Z712⟩,⟨Z1810,Z6454,Z1810,Z1810⟩,⟨(R (R Z2882 u24 24) u40 40),Z7101,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3644⟩⟩,⟨⟨⟨Z178,(R (R Z4741 u36 36) u100 100),Z178,Z178⟩,⟨(R (R Z1071 u81 81) u86 86),Z5990,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2236 u108 108),Z6699,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3087 44),(R Z7269 u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z5017 u36 36) u100 100),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R (R Z1335 u82 82) u94 94),Z6106,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6818 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),Z7609,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u44 Z580 44),(R (R (R (R Z5342 u22 22) u36 36) u86 86) u100 100),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1496 u94 94),Z6244,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6976,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3464,Z7816,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z742 79),Z5741,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6495 u94 94),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7124 u94 94),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z765 15),(R (R Z5786 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2009 104),Z6556,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2956 113),(R Z7176 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4860 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z6026,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2319,(R Z6731 u82 82),Z2319,Z2319⟩,⟨(R u63 Z3137 63),Z7342,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z455,(R (R Z5083 u22 22) u86 86),Z455,Z455⟩,⟨Z1394,Z6158,Z1394,Z1394⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6857,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u63 Z3272 63),Z7661,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z5408 u22 22) u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6288,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2775 u22 22),Z7015,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3831,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z922 20),Z5869,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z2105 u33 33) u42 42),Z6591,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨(R u106 Z3005 106),(R Z7224 u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z309 15),Z4910,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1287 u81 81),Z6055,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2352,(R Z6752 u82 82),Z2352,Z2352⟩,⟨Z3197,Z7422,Z3197,Z3197⟩⟩,⟨⟨Z497,(R (R Z5153 u36 36) u100 100),Z497,Z497⟩,⟨Z1413,(R (R Z6190 u82 82) u94 94),Z1413,Z1413⟩,⟨(R u113 Z2573 113),Z6899,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3320,(R Z7696 u94 94),Z3320,Z3320⟩⟩,⟨⟨Z688,(R (R Z5522 u36 36) u100 100),Z688,Z688⟩,⟨(R u106 Z1758 106),Z6412,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u127 Z2840 127),Z7055,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z985 20),Z5966,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u106 Z2181 106),Z6628,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3050 127),(R (R Z7244 u82 82) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z353,Z4964,Z353,Z353⟩,⟨Z1303,Z6089,Z1303,Z1303⟩,⟨(R u106 Z2387 106),(R Z6782 u94 94),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R Z3229 u94 94),Z7589,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z5327 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1446 u84 84),(R Z6219 u82 82),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u113 Z2636 113),Z6924,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3399,Z7756,Z3399,Z3399⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z5615 u36 36) u100 100),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6460,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2886,Z7106,Z2886,Z2886⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4749,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1129,Z5995,Z1129,Z1129⟩,⟨Z2241,Z6704,Z2241,Z2241⟩,⟨Z3099,(R Z7287 u82 82),Z3099,Z3099⟩⟩,⟨⟨Z406,Z5030,Z406,Z406⟩,⟨Z1341,Z6119,Z1341,Z1341⟩,⟨(R Z2478 u40 40),Z6827,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3254 127),Z7622,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z593,(R (R Z5352 u22 22) u86 86),Z593,Z593⟩,⟨Z1503,(R Z6252 u94 94),Z1503,Z1503⟩,⟨(R u49 Z2707 49),Z6981,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3489,Z7841,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z746 79),Z5752,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1930 38),(R Z6503 u94 94),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2917 49),Z7129,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3771,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u79 Z785 79),Z5826,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2064 104),Z6562,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2986 u42 42),(R Z7184 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4866 u36 36) u100 100),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z6031,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2330,Z6736,Z2330,Z2330⟩,⟨(R u127 Z3153 127),(R Z7351 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z5105 u36 36) u100 100),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1401,Z6166,Z1401,Z1401⟩,⟨(R u49 Z2544 49),Z6871,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3292 127),Z7674,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5413 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6310,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2801 u86 86),Z7033,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3845,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z5891,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u106 Z2112 106),Z6599,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3010 106),(R Z7228 u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z318 15),Z4917,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1291,Z6062,Z1291,Z1291⟩,⟨(R u38 Z2362 38),(R Z6756 u82 82),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3203,Z7483,Z3203,Z3203⟩⟩,⟨⟨(R u106 Z501 106),Z5166,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1424,(R Z6195 u82 82),Z1424,Z1424⟩,⟨(R u49 Z2595 49),(R Z6905 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3345,(R Z7711 u94 94),Z3345,Z3345⟩⟩,⟨⟨Z693,Z5541,Z693,Z693⟩,⟨Z1785,Z6428,Z1785,Z1785⟩,⟨(R u127 Z2849 127),Z7060,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1044 u17 17) u22 22),Z5978,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R (R u106 Z2185 106) u108 108),Z6663,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3061 127),(R Z7249 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4989,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1307,Z6095,Z1307,Z1307⟩,⟨Z2401,Z6791,Z2401,Z2401⟩,⟨(R u63 Z3237 63),Z7595,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5332 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1470,(R Z6226 u82 82),Z1470,Z1470⟩,⟨(R u20 Z2665 20),(R Z6960 u94 94),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3418,Z7767,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5709 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1879 38),Z6480,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u88 Z2892 88),Z7114,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4788 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1154 u24 24),Z6000,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2261 44),Z6712,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3110,(R Z7291 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u1 Z415 1),Z5044,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1366,(R Z6128 u94 94),Z1366,Z1366⟩,⟨(R u49 Z2509 49),(R Z6831 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3258 127),Z7632,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z603,(R (R Z5369 u22 22) u86 86),Z603,Z603⟩,⟨Z1510,Z6260,Z1510,Z1510⟩,⟨(R u113 Z2732 113),(R Z6989 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3496⟩,⟨⟨(R u79 Z750 79),(R (R Z5766 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1934 38),(R Z6523 u94 94),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2927 49),Z7142,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z757 79),(R (R Z5777 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1977,Z6538,Z1977,Z1977⟩,⟨(R u113 Z2940 113),Z7160,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4798 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1162 88),Z6015,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u44 (R (R Z2268 u36 36) u42 42) 44),Z6719,(R u44 (R (R Z2268 u36 36) u42 42) 44),(R u44 (R (R Z2268 u36 36) u42 42) 44)⟩,⟨(R Z3120 u108 108),Z7330,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z440 65),Z5052,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,Z6136,Z1376,Z1376⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z6838 u94 94),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u63 Z3265 63),(R Z7642 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z614 u108 108),(R (R (R (R Z5377 u22 22) u36 36) u86 86) u100 100),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1521 u22 22),Z6278,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2744 113),Z6998,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z790 79),Z5855,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6568,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨Z2992,(R Z7215 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R Z294 u86 86),Z4892,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1260 u17 17),Z6038,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2343,Z6744,Z2343,Z2343⟩,⟨(R u127 Z3165 127),Z7361,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z486,(R (R Z5128 u36 36) u100 100),Z486,Z486⟩,⟨Z1406,(R Z6176 u82 82),Z1406,Z1406⟩,⟨(R u49 Z2549 49),(R Z6884 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3297 127),Z7685,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5465 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1630 u24 24),Z6336,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2806,(R Z7041 u82 82),Z2806,Z2806⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3858,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z972 20),Z5957,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u106 Z2168 106),Z6616,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3025 63),(R Z7235 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4941 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1296,Z6071,Z1296,Z1296⟩,⟨(R u106 Z2375 106),Z6767,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3217,Z7577,Z3217,Z3217⟩⟩,⟨⟨Z506,Z5189,Z506,Z506⟩,⟨Z1433,(R Z6202 u82 82),Z1433,Z1433⟩,⟨(R u113 Z2622 113),(R Z6913 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3372,(R Z7730 u94 94),Z3372,Z3372⟩⟩,⟨⟨Z706,(R (R Z5550 u36 36) u100 100),Z706,Z706⟩,⟨(R Z1791 u33 33),Z6446,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2860,Z7097,Z2860,Z2860⟩,Z3639⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3886,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1064,(R Z5985 u94 94),Z1064,Z1064⟩,⟨(R u44 Z2197 44),Z6691,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u44 Z3079 44),(R Z7262 u82 82),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z5013 u36 36) u100 100),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1318,(R Z6102 u82 82),Z1318,Z1318⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6814,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3247 63),Z7604,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z565,(R (R Z5339 u22 22) u86 86),Z565,Z565⟩,⟨Z1493,(R Z6232 u82 82),Z1493,Z1493⟩,⟨(R Z2695 u84 84),Z6972,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3458,Z7812,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5716 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1913,Z6491,Z1913,Z1913⟩,⟨(R u88 Z2900 88),(R Z7119 u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3761,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u15 Z762 15),(R (R Z5783 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2004 104),Z6547,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2952 113),Z7171,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4853,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1217 88),Z6022,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2304,Z6727,Z2304,Z2304⟩,⟨Z3124,Z7339,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5076 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,Z6148,Z1390,Z1390⟩,⟨(R u113 Z2530 113),Z6847,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),Z7648,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R (R Z5381 u22 22) u36 36) u86 86) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6283,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2755,Z7012,Z2755,Z2755⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3828,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z794 79),Z5860,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2083,Z6580,Z2083,Z2083⟩,⟨Z3002,(R Z7219 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4897,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1283 u81 81),Z6051,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2348,(R Z6748 u82 82),Z2348,Z2348⟩,⟨Z3194,Z7395,Z3194,Z3194⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z5149 u36 36) u100 100),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1410,(R Z6186 u82 82),Z1410,Z1410⟩,⟨(R u113 Z2569 113),Z6891,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3317,(R Z7693 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z678,Z5495,Z678,Z678⟩,⟨(R Z1655 u94 94),Z6409,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u63 Z2826 63),(R Z7050 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3602⟩⟩,⟨⟨⟨Z113,Z3866,Z113,Z113⟩,⟨(R u20 Z979 20),(R Z5962 u82 82),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u106 Z2172 106),Z6623,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3037 63),(R (R Z7239 u82 82) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4951 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1300,Z6080,Z1300,Z1300⟩,⟨(R u106 Z2381 106),Z6776,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3226 u94 94),(R Z7585 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z530 15),(R (R (R (R Z5317 u22 22) u36 36) u86 86) u100 100),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1442 u84 84),(R Z6211 u82 82),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2633 113),Z6920,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3394,Z7745,Z3394,Z3394⟩⟩,⟨⟨Z715,Z5606,Z715,Z715⟩,⟨(R (R Z1812 u97 97) u100 100),Z6455,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7103,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3645⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4745,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5991,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2237 u108 108),Z6700,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3088 44),(R Z7270 u82 82),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z5018 u36 36) u100 100),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R (R Z1336 u82 82) u94 94),Z6107,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2454,Z6819,Z2454,Z2454⟩,⟨(R u127 Z3251 127),Z7611,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z5346 u22 22) u86 86),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1497 u94 94),Z6246,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6978,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3465,Z7817,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z743 79),Z5746,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6496 u94 94),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7125 u94 94),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z766 15),(R (R Z5788 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2010 104),Z6558,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2958 113),(R (R Z7177 u82 82) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4862 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z6027,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2326,Z6732,Z2326,Z2326⟩,⟨(R u63 Z3140 63),(R Z7343 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z459,(R (R Z5084 u22 22) u86 86),Z459,Z459⟩,⟨(R u20 Z1396 20),Z6159,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2541,Z6860,Z2541,Z2541⟩,⟨(R u63 Z3273 63),Z7663,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5409 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6290,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2781,Z7024,Z2781,Z2781⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3832,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z936,Z5874,Z936,Z936⟩,⟨(R (R Z2107 u33 33) u42 42),Z6594,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R u106 Z3007 106),(R Z7225 u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4911 u36 36) u100 100),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1288,Z6056,Z1288,Z1288⟩,⟨(R u38 Z2356 38),(R (R Z6753 u82 82) u94 94),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3199,Z7424,Z3199,Z3199⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z5154 u36 36) u100 100),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u20 Z1414 20),(R (R Z6191 u82 82) u94 94),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2575 113),Z6900,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3324,(R Z7708 u94 94),Z3324,Z3324⟩⟩,⟨⟨Z689,Z5531,Z689,Z689⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6416,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u127 Z2841 127),Z7056,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z986 20),Z5967,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u106 Z2182 106),Z6659,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3051 127),(R (R Z7245 u82 82) u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4969 u36 36) u100 100),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1304,Z6090,Z1304,Z1304⟩,⟨Z2390,Z6783,Z2390,Z2390⟩,⟨(R u63 Z3232 63),Z7591,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z5328 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1447,(R Z6220 u82 82),Z1447,Z1447⟩,⟨Z2645,Z6926,Z2645,Z2645⟩,⟨Z3412,Z7763,Z3412,Z3412⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z5653 u36 36) u100 100),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1817 u97 97),Z6463,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u104 Z2888 104),(R Z7107 u94 94),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4757,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1141,Z5996,Z1141,Z1141⟩,⟨(R u44 Z2248 44),Z6706,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3101,(R Z7288 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z408 1),Z5031,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1343,Z6120,Z1343,Z1343⟩,⟨(R u104 Z2494 104),Z6828,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3255 127),Z7627,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z594,(R (R (R (R Z5353 u22 22) u36 36) u86 86) u100 100),Z594,Z594⟩,⟨Z1504,Z6254,Z1504,Z1504⟩,⟨(R u49 Z2719 49),(R Z6982 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3491,Z7849,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5762 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1931 38),(R Z6504 u94 94),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2920 49),Z7134,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨Z35,Z3773,Z35,Z35⟩,⟨(R u79 Z786 79),Z5827,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2065 104),Z6563,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2988 u42 42),(R Z7185 u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4867 u36 36) u100 100),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z6032,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2338,(R Z6737 u94 94),Z2338,Z2338⟩,⟨(R u127 Z3154 127),(R Z7352 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z482 u42 42),Z5110,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u20 Z1402 20),Z6168,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2545 49),Z6878,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3293 127),Z7675,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5414 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1606,Z6311,Z1606,Z1606⟩,⟨(R (R Z2802 u86 86) u102 102),Z7034,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3847,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z965 u81 81) u84 84),Z5902,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u106 Z2113 106),Z6600,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3011 106),(R Z7229 u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z320 15),Z4919,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1292,Z6063,Z1292,Z1292⟩,⟨(R u38 Z2363 38),(R Z6760 u82 82),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3208,Z7487,Z3208,Z3208⟩⟩,⟨⟨Z502,Z5178,Z502,Z502⟩,⟨Z1426,(R Z6196 u82 82),Z1426,Z1426⟩,⟨(R u49 Z2597 49),(R (R Z6906 u82 82) u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3351,(R Z7720 u94 94),Z3351,Z3351⟩⟩,⟨⟨Z694,(R (R Z5543 u36 36) u100 100),Z694,Z694⟩,⟨(R (R Z1786 u33 33) u36 36),Z6436,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u127 Z2850 127),Z7065,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1045 u17 17) u22 22),Z5979,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6667,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3062 127),(R Z7253 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z5002 u36 36) u100 100),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1308,Z6096,Z1308,Z1308⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6806,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3238 63),Z7596,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5335 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1471,(R Z6227 u82 82),Z1471,Z1471⟩,⟨(R Z2668 u36 36),Z6961,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3420,Z7768,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5711 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1886,Z6482,Z1886,Z1886⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7115,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R (R Z4789 u22 22) u36 36) u86 86) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1156 88),Z6006,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u44 (R (R Z2263 u36 36) u42 42) 44),Z6713,(R u44 (R (R Z2263 u36 36) u42 42) 44),(R u44 (R (R Z2263 u36 36) u42 42) 44)⟩,⟨Z3112,(R Z7292 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u1 Z424 1),Z5047,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1369,Z6130,Z1369,Z1369⟩,⟨(R u49 Z2511 49),(R Z6833 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),(R Z7633 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z605,(R (R Z5371 u22 22) u86 86),Z605,Z605⟩,⟨Z1512,Z6264,Z1512,Z1512⟩,⟨(R u113 Z2733 113),(R Z6990 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3517⟩,⟨⟨(R u79 Z751 79),(R (R Z5767 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1941 38),(R Z6531 u94 94),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2929 49),Z7144,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3758,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z759 15),(R (R Z5778 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1989,Z6539,Z1989,Z1989⟩,⟨(R u113 Z2943 113),Z7167,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4816 u36 36) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1167,Z6016,Z1167,Z1167⟩,⟨Z2295,(R Z6720 u94 94),Z2295,Z2295⟩,⟨(R Z3121 u108 108),Z7331,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z441 65),Z5053,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1377,Z6139,Z1377,Z1377⟩,⟨(R u113 Z2525 113),Z6840,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),Z7643,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z615 u108 108),(R (R (R (R Z5378 u22 22) u36 36) u86 86) u100 100),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1522 u22 22),Z6279,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2745 113),Z6999,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z791 79),Z5856,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6571,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u106 Z2994 106),(R (R Z7216 u82 82) u94 94),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z295 u102 102),Z4894,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1262,Z6039,Z1262,Z1262⟩,⟨Z2344,Z6745,Z2344,Z2344⟩,⟨(R u127 Z3166 127),Z7371,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z488,(R (R Z5138 u36 36) u100 100),Z488,Z488⟩,⟨Z1407,(R Z6182 u82 82),Z1407,Z1407⟩,⟨(R u49 Z2550 49),Z6885,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3298 127),Z7686,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5467 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),Z6339,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 Z2814 63),(R (R Z7042 u82 82) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3859,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z973 20),Z5958,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u106 Z2169 106),Z6618,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3030 63),(R Z7236 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R (R Z4942 u22 22) u36 36) u86 86) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1297,Z6072,Z1297,Z1297⟩,⟨Z2377,(R Z6768 u94 94),Z2377,Z2377⟩,⟨Z3220,(R Z7578 u94 94),Z3220,Z3220⟩⟩,⟨⟨Z512,(R (R Z5313 u22 22) u86 86),Z512,Z512⟩,⟨Z1436,(R Z6203 u82 82),Z1436,Z1436⟩,⟨(R u113 Z2623 113),(R Z6914 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3375,(R Z7731 u94 94),Z3375,Z3375⟩⟩,⟨⟨Z708,Z5577,Z708,Z708⟩,⟨Z1808,Z6448,Z1808,Z1808⟩,⟨Z2870,Z7098,Z2870,Z2870⟩,Z3641⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4733,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1065,(R Z5987 u94 94),Z1065,Z1065⟩,⟨(R u44 Z2198 44),Z6695,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u44 Z3083 44),(R Z7264 u82 82),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z5015 u36 36) u100 100),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1324,(R Z6103 u82 82),Z1324,Z1324⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6816,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),Z7606,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z5340 u22 22) u86 86),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R Z1494 u94 94),Z6234,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6973,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3460,Z7813,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z739 15),Z5738,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6492,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7120 u94 94),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z763 15),(R (R Z5784 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2006 104),Z6548,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2953 113),Z7172,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1218 88),Z6023,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2317,Z6728,Z2317,Z2317⟩,⟨(R u63 Z3127 63),Z7340,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5077 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1392,Z6155,Z1392,Z1392⟩,⟨(R u113 Z2531 113),Z6854,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3270 63),Z7649,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5392 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6286,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u38 Z2761 38),Z7013,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z889 u17 17) u22 22),Z5863,(R (R Z889 u17 17) u22 22),(R (R Z889 u17 17) u22 22)⟩,⟨Z2099,Z6587,Z2099,Z2099⟩,⟨(R u106 Z3003 106),(R Z7221 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4899,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1285 u81 81),Z6052,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u38 Z2350 38),(R Z6749 u82 82),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3195,Z7396,Z3195,Z3195⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z5151 u36 36) u100 100),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u20 Z1411 20),(R Z6187 u82 82),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2570 113),Z6893,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3318,(R Z7694 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z682,Z5497,Z682,Z682⟩,⟨Z1712,Z6410,Z1712,Z1712⟩,⟨(R u127 Z2834 127),(R Z7051 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z980 20),(R Z5963 u82 82),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u106 Z2179 106),Z6624,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3045 127),(R (R Z7240 u82 82) u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4960,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1301,Z6087,Z1301,Z1301⟩,⟨Z2384,Z6777,Z2384,Z2384⟩,⟨(R Z3227 u94 94),(R Z7587 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5321 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1444 u84 84),(R Z6212 u82 82),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2634 113),(R Z6921 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3395,Z7746,Z3395,Z3395⟩⟩,⟨⟨(R Z718 u94 94),Z5607,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6456,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7104,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3647⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4746,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5992,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2238 u108 108),Z6702,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3091 44),(R Z7271 u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z5019 u36 36) u100 100),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R Z1339 u82 82) u94 94),Z6108,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u44 Z2466 44),Z6825,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u127 Z3252 127),Z7619,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z5348 u22 22) u86 86),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1499,Z6248,Z1499,Z1499⟩,⟨Z2700,Z6979,Z2700,Z2700⟩,⟨Z3467,Z7837,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z744 79),Z5748,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1923 u97 97),(R Z6499 u94 94),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2912,(R Z7126 u94 94),Z2912,Z2912⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z767 15),Z5823,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2013 104),Z6559,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2965,(R Z7178 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z244,(R (R Z4863 u36 36) u100 100),Z244,Z244⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z6028,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2327,Z6733,Z2327,Z2327⟩,⟨(R u127 Z3151 127),(R Z7349 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z471,(R (R Z5086 u22 22) u86 86),Z471,Z471⟩,⟨Z1398,Z6163,Z1398,Z1398⟩,⟨(R u49 Z2542 49),Z6861,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3274 63),Z7664,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5411 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6291,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2790,Z7031,Z2790,Z2790⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3841,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z960,(R Z5886 u82 82),Z960,Z960⟩,⟨(R (R Z2108 u33 33) u42 42),Z6595,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R u106 Z3008 106),(R Z7226 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z315 15),Z4915,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1289,(R Z6059 u94 94),Z1289,Z1289⟩,⟨(R u38 Z2357 38),(R Z6754 u82 82),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3200,Z7450,Z3200,Z3200⟩⟩,⟨⟨Z499,(R (R Z5155 u36 36) u100 100),Z499,Z499⟩,⟨Z1421,(R (R Z6192 u82 82) u94 94),Z1421,Z1421⟩,⟨(R Z2593 u82 82),(R Z6901 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3325,(R Z7709 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z690,(R (R Z5532 u36 36) u100 100),Z690,Z690⟩,⟨Z1765,Z6420,Z1765,Z1765⟩,⟨(R u127 Z2846 127),(R Z7057 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z990 20),Z5968,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R u106 Z2183 106) u108 108),Z6660,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3056 127),(R (R Z7246 u82 82) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4973,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1305,Z6091,Z1305,Z1305⟩,⟨(R u106 Z2393 106),Z6784,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3234 63),Z7593,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z5329 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1452,(R Z6222 u82 82),Z1452,Z1452⟩,⟨Z2647,Z6929,Z2647,Z2647⟩,⟨Z3413,Z7764,Z3413,Z3413⟩⟩,⟨⟨(R Z722 u94 94),Z5662,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1871,Z6464,Z1871,Z1871⟩,⟨(R u88 Z2889 88),Z7108,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z4758 u36 36) u100 100),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1142,Z5998,Z1142,Z1142⟩,⟨(R u44 Z2249 44),Z6707,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3106,(R Z7289 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z411 1),Z5042,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1363,Z6123,Z1363,Z1363⟩,⟨(R u104 Z2495 104),(R Z6829 u94 94),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3256 127),Z7629,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z599,(R (R Z5362 u22 22) u86 86),Z599,Z599⟩,⟨Z1506,Z6255,Z1506,Z1506⟩,⟨(R u113 Z2727 113),(R Z6984 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3493,Z7850,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5763 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1932 38),(R Z6511 u94 94),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2921 49),Z7135,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3774,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z787 79),Z5829,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2066 104),Z6564,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2989 u42 42),(R Z7186 u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z268 u22 22),Z4877,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1235,(R Z6034 u82 82),Z1235,Z1235⟩,⟨Z2339,Z6738,Z2339,Z2339⟩,⟨(R u127 Z3162 127),Z7354,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z483 u42 42),Z5111,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u20 Z1403 20),(R Z6170 u82 82),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2546 49),Z6881,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3294 127),Z7682,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5415 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1627 u24 24),Z6312,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7035,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3578⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3848,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z966 u81 81) u84 84),Z5930,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u106 Z2116 106),Z6607,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3013,(R Z7230 u82 82),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z328 79),Z4920,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1293,Z6064,Z1293,Z1293⟩,⟨Z2364,(R Z6761 u82 82),Z2364,Z2364⟩,⟨Z3209,(R Z7567 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u106 Z503 106),Z5179,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1427,(R Z6198 u82 82),Z1427,Z1427⟩,⟨(R u49 Z2598 49),(R Z6907 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3352,(R Z7727 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z695,(R (R Z5545 u36 36) u100 100),Z695,Z695⟩,⟨(R (R Z1787 u33 33) u36 36),Z6438,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u127 Z2852 127),Z7067,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1046 u17 17) u22 22),Z5980,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R (R u106 Z2188 106) u108 108),Z6668,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3063 127),(R Z7254 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z385 88),Z5006,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1310,Z6098,Z1310,Z1310⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6807 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3240 63),Z7599,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5336 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,(R Z6228 u82 82),Z1490,Z1490⟩,⟨Z2678,Z6968,Z2678,Z2678⟩,⟨Z3434,Z7773,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5712 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1897 u33 33),Z6483,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u104 Z2897 104),Z7116,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4793 u22 22) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1158 88),Z6007,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u44 (R (R Z2264 u36 36) u42 42) 44),(R Z6714 u82 82),(R u44 (R (R Z2264 u36 36) u42 42) 44),(R u44 (R (R Z2264 u36 36) u42 42) 44)⟩,⟨Z3115,Z7297,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z426 1),Z5049,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1370,Z6131,Z1370,Z1370⟩,⟨(R u49 Z2514 49),(R Z6835 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),(R Z7639 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z608,(R (R Z5372 u22 22) u86 86),Z608,Z608⟩,⟨Z1513,Z6270,Z1513,Z1513⟩,⟨(R u113 Z2738 113),(R Z6991 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3521⟩,⟨⟨(R u79 Z752 79),(R (R Z5774 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1942 38),(R Z6532 u94 94),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2930 49),Z7149,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3746⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28990 ok28990)
