import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s40407 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359023) (lf 7748461254658811691028) (lf 57349)) (node (lf 2214797329) (lf 105562780467216) (lf 2214797329) (lf 2214797329)) (node (lf 127007486189767) (lf 131956025983066) (lf 127007486189767) (lf 127007486189767)) (node (lf 139104396091627) (lf 1004411581708681284) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624270987) (lf 3178845) (lf 6936804527508742930474) (lf 13624270987)) (node (lf 25841409253391) (lf 123155503644696) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512453668770955282) (lf 129755190755336) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712114405) (lf 129749620613208) (lf 16712114405) (lf 16712114405))) (node (node (lf 1946361877) (lf 109960827002896) (lf 8707746009480191049784) (lf 1946361877)) (node (lf 135802102669491) (lf 927847081589604396) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 909832138022010900) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245805) (lf 101162049536008) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1286173) (lf 1638467) (lf 1286173) (lf 1286173)) (node (lf 8389140541) (lf 113262180548666) (lf 8389140541) (lf 8389140541)) (node (lf 1925283) (lf 846774592856358962) (lf 1925283) (lf 1925283)) (node (lf 17248952513) (lf 7231952416195958210572) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1335435) (lf 3522875) (lf 882786897804951572) (lf 1335435)) (node (lf 8265006124671490523280) (lf 136349106503696) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 13490503876) (lf 9298140915524447191126) (lf 13490503876) (lf 13490503876)) (node (lf 16175194347) (lf 1098986074036666436) (lf 16175194347) (lf 16175194347))) (node (node (lf 79174300680324) (lf 3342691) (lf 8707755008982864412714) (lf 79174300680324)) (node (lf 1433745) (lf 837755296490553372) (lf 1433745) (lf 1433745)) (node (lf 14832672917) (lf 860290892316508172) (lf 14832672917) (lf 14832672917)) (node (lf 16577650871) (lf 134155384815720) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691175955) (lf 864780749122306076) (lf 7453367414664683094076) (lf 3691175955)) (node (lf 35737953558553) (lf 16107044908) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218715) (lf 1062972117538930708) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513900345000124) (lf 1098989367538040840) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914386186381) (lf 16644595832) (lf 103914386186381) (lf 103914386186381)) (node (lf 138551150198940) (lf 119859653066816) (lf 138551150198940) (lf 138551150198940)) (node (lf 15906676933) (lf 1062947375842844722) (lf 15906676933) (lf 15906676933)) (node (lf 3178761) (lf 882782498684698636) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 6936741474914936373286) (lf 13221601413)) (node (lf 12282290311) (lf 109961363685400) (lf 12282290311) (lf 12282290311)) (node (lf 981897982089117834) (lf 122609640030271) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194349) (lf 1099000917913403462) (lf 16175194349) (lf 16175194349))) (node (node (lf 11745222795) (lf 3424627) (lf 846774592386596914) (lf 11745222795)) (node (lf 133603213631667) (lf 8265006121918684200988) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038939215052822) (lf 76972190007308) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410315284664) (lf 765693303332175880) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 31337759285257) (lf 123156241842220) (lf 1098981670956892220) (lf 31337759285257)) (node (lf 16711622809) (lf 1135017068938100782) (lf 16711622809) (lf 16711622809)) (node (lf 1827035) (lf 1004423674323501094) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 8117234002149041668108) (lf 2105567) (lf 2105567))) (node (node (lf 8117414155484147122316) (lf 1135043456478969976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559225) (lf 16107765872) (lf 12953559225) (lf 12953559225)) (node (lf 66528037642343) (lf 105015709335608) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326229) (lf 1098955282677825548) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9739988966106397196292) (lf 3195219) (lf 846767996390572070) (lf 9739988966106397196292)) (node (lf 1053944579064422562) (lf 105563317338136) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998018190) (lf 122608163454984) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880243) (lf 122609640079442) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 3473789) (lf 9003001997752602951730) (lf 5570207763)) (node (lf 466965) (lf 8265105201110486532124) (lf 466965) (lf 466965)) (node (lf 1549291054346977304) (lf 860280997248581652) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16846315739) (lf 1062942977795899400) (lf 16846315739) (lf 16846315739))) (node (node (lf 101165808427156) (lf 963872585778118714) (lf 1099008059235991656) (lf 101165808427156)) (node (lf 9224227824150620029098) (lf 1117002670965456950) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843877) (lf 1004411579963850794) (lf 843877) (lf 843877)) (node (lf 8658067553) (lf 7231889365801174908940) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826977) (lf 864770297587662864) (lf 1826977) (lf 1826977)) (node (lf 178127595151426) (lf 1117015866312949856) (lf 178127595151426) (lf 178127595151426)) (node (lf 16040943819) (lf 105015977639996) (lf 16040943819) (lf 16040943819)) (node (lf 3195173) (lf 765693307493105684) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155655) (lf 3375413) (lf 8707691946493453205524) (lf 155655)) (node (lf 6509830161) (lf 927851484065415184) (lf 6509830161) (lf 6509830161)) (node (lf 127007083520135) (lf 136354475212896) (lf 127007083520135) (lf 127007083520135)) (node (lf 131957302051044) (lf 945863680263340100) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 7453250302387237781643) (lf 3293533) (lf 8117396148228301717546) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 7896134288639582126104) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430134419) (lf 134148203995144) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 134155384815704) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268876947) (lf 1080953530431176720) (lf 909828285704781880) (lf 10268876947)) (node (lf 135801968418983) (lf 1638444) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 945837291984273428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067049149) (lf 909830483788398600) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 33537050976269) (lf 123158725419104) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094009373) (lf 131953878499386) (lf 4094009373) (lf 4094009373)) (node (lf 1876069) (lf 1004410480989077554) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 8117396131735627300876) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3440961) (lf 909808495569223700) (lf 1089541)) (node (lf 368645) (lf 9150548910053085855760) (lf 368645) (lf 368645)) (node (lf 58829979639883) (lf 9150593986731289870426) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943823) (lf 945864779774967878) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 3309929) (lf 1098971775352242218) (lf 1171471)) (node (lf 1974465) (lf 981870486713892892) (lf 1974465) (lf 1974465)) (node (lf 120960373522580) (lf 882782499154460684) (lf 120960373522580) (lf 120960373522580)) (node (lf 66528440295513) (lf 666609712007053320) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10268893319) (lf 1080953531236483100) (lf 8707746011679214305340) (lf 10268893319)) (node (lf 8120705081) (lf 1008923970718318636) (lf 8120705081) (lf 8120705081)) (node (lf 139103053766813) (lf 1004396186532397094) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056891) (lf 1098999263142838280) (lf 1056891) (lf 1056891))) (node (node (lf 103914654638229) (lf 1008919579315667022) (lf 103914654638229) (lf 103914654638229)) (node (lf 516151) (lf 138551351017536) (lf 516151) (lf 516151)) (node (lf 7449944167) (lf 1099000916571226162) (lf 7449944167) (lf 7449944167)) (node (lf 3293449) (lf 8707754992490189996044) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3162443) (lf 6936777503711955402790) (lf 1006706695)) (node (lf 1507494) (lf 1008889885857513496) (lf 1507494) (lf 1507494)) (node (lf 1695823) (lf 122604941836296) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 990902975072010314) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892968591) (lf 3375481) (lf 9002857882564526833714) (lf 13892968591)) (node (lf 1089971177395601554) (lf 981894680399265820) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135804116164759) (lf 1004423672578670604) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056315) (lf 882786895388639240) (lf 2056315) (lf 2056315))) (node (node (lf 48932092846089) (lf 138549404860460) (lf 1062957271447437380) (lf 48932092846089)) (node (lf 94902964506261946789871642) (lf 131953073193006) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6510321753) (lf 1062972118746890278) (lf 6510321753) (lf 6510321753)) (node (lf 2056415) (lf 6272640659568023879692) (lf 2056415) (lf 2056415))) (node (node (lf 270351) (lf 900803498021683216) (lf 270351) (lf 270351)) (node (lf 12953526433) (lf 981897981886939214) (lf 12953526433) (lf 12953526433)) (node (lf 1621361843598311524) (lf 1098983324787834936) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3490073) (lf 6789149498030877360148) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1188963496839159812) (lf 3359063) (lf 8707745999584586399782) (lf 1188963496839159812)) (node (lf 4094009387) (lf 9150449835259330035736) (lf 4094009387) (lf 4094009387)) (node (lf 7583948817) (lf 108864469516296) (lf 7583948817) (lf 7583948817)) (node (lf 9224480056519836713138) (lf 122609640210514) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 3408255) (lf 7231970454783723536440) (lf 10134659219)) (node (lf 7852236821) (lf 109962840096812) (lf 7852236821) (lf 7852236821)) (node (lf 51133398278219) (lf 828743699524943892) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 882803388063301640) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959644179) (lf 1135009371618508858) (lf 3959644179) (lf 3959644179)) (node (lf 1548349) (lf 131953610063926) (lf 1548349) (lf 1548349)) (node (lf 843843) (lf 122606955724842) (lf 843843) (lf 843843)) (node (lf 8658034753) (lf 765688909446594572) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826971) (lf 981863889644126224) (lf 1826971) (lf 1826971)) (node (lf 1459221259480481796) (lf 117661569302606) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15772246187) (lf 990895278490615868) (lf 15772246187) (lf 15772246187)) (node (lf 3326245) (lf 6936777493816350752788) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 7453331363877431509012) (lf 1138821)) (node (lf 12953329821) (lf 1080973871396290576) (lf 12953329821) (lf 12953329821)) (node (lf 8486466157489772093634) (lf 138555109113976) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1957999) (lf 990899676537126980) (lf 1957999) (lf 1957999))) (node (node (lf 9887580933094851559428) (lf 3408225) (lf 7231970447087142141994) (lf 9887580933094851559428)) (node (lf 11745419407) (lf 8265105198911463276568) (lf 11745419407) (lf 11745419407)) (node (lf 8929206034056095482002) (lf 1004384090159480844) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 1062972122370768988) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268876933) (lf 107212584615960) (lf 101162049798200) (lf 10268876933)) (node (lf 9076653869361651925158) (lf 123158724870188) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605853) (lf 122605479329812) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224653501) (lf 103361072824328) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85835946946058649289785356) (lf 13825065027) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 106115557187741) (lf 927851487286640704) (lf 106115557187741) (lf 106115557187741)) (node (lf 860261) (lf 1004418177570586674) (lf 860261) (lf 860261)) (node (lf 3252619) (lf 7231970430594467725324) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 1062930883168370708) (lf 4630585349)) (node (lf 30239724199943) (lf 7084252369413516525592) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175328513094792527882) (lf 9298276029010826690656) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040714415) (lf 1004423676470984774) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301723147) (lf 3244397) (lf 7305739413381651562546) (lf 5301723147)) (node (lf 1466419) (lf 95667980976156) (lf 1466419) (lf 1466419)) (node (lf 134155184144532) (lf 1004411577950584844) (lf 134155184144532) (lf 134155184144532)) (node (lf 66527500640313) (lf 846753699786227720) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642899) (lf 100060054863916) (lf 9002956967253887303740) (lf 14429642899)) (node (lf 106115288719513) (lf 1135026961187029036) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980353181) (lf 860290894061338662) (lf 16980353181) (lf 16980353181)) (node (lf 1007727) (lf 6124985642184786214924) (lf 1007727) (lf 1007727))) (node (node (lf 103914386137229) (lf 1117010366271782998) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564855) (lf 8855446067257749012544) (lf 1564855) (lf 1564855)) (node (lf 7986798631) (lf 1004411580903374904) (lf 7986798631) (lf 7986798631)) (node (lf 3244301) (lf 990868890010189836) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3342667) (lf 9002812839971183280166) (lf 2617368583)) (node (lf 10994520702001000833034) (lf 7084369463003828371480) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 43435743043599) (lf 105014500835336) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255332403) (lf 122609103339594) (lf 8255332403) (lf 8255332403))) (node (node (lf 1140973577) (lf 3506553) (lf 9002902918560800620594) (lf 1140973577)) (node (lf 3825623061) (lf 113260167282716) (lf 3825623061) (lf 3825623061)) (node (lf 1108007568553951382) (lf 1062954524816015372) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615675) (lf 1062930883167813640) (lf 8389615675) (lf 8389615675))) (node (node (lf 84628054252200188107194376) (lf 837769597188259894) (lf 9003074065242245660740) (lf 84628054252200188107194376)) (node (lf 103916399648939) (lf 900825490804703286) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321697) (lf 860285396771553322) (lf 6510321697) (lf 6510321697)) (node (lf 2023615) (lf 7231871351402665394188) (lf 2023615) (lf 2023615))) (node (node (lf 778267) (lf 8264825971336519286800) (lf 778267) (lf 778267)) (node (lf 581699) (lf 1135020369217814606) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 1004410481660166204) (lf 7449976939) (lf 7449976939)) (node (lf 3522845) (lf 8117315071340380995604) (lf 3522845) (lf 3522845)))) (node (node (node (lf 5033271307) (lf 3178841) (lf 1098969576328855590) (lf 5033271307)) (node (lf 59927477723179) (lf 981894680130830360) (lf 59927477723179) (lf 59927477723179)) (node (lf 184725470298128) (lf 115455096930312) (lf 184725470298128) (lf 184725470298128)) (node (lf 68727597867109) (lf 1098993765584724050) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12013723795) (lf 89620667195420) (lf 846777890921480248) (lf 12013723795)) (node (lf 31339772796967) (lf 109963377033260) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072694811) (lf 846758100181942292) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727329366077) (lf 97863514603528) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550643867) (lf 927847087293972544) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311931) (lf 9150593966940080570422) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925349) (lf 122606955855914) (lf 1925349) (lf 1925349)) (node (lf 17249050873) (lf 6936777489418304241676) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564815) (lf 900815592649768976) (lf 1564815) (lf 1564815)) (node (lf 1026930679425286276) (lf 136353267253326) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129722662957) (lf 122608163815484) (lf 62129722662957) (lf 62129722662957)) (node (lf 3326247) (lf 801722103438393364) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 846758100785922068) (lf 1138823)) (node (lf 15100813465) (lf 117657408552976) (lf 15100813465) (lf 15100813465)) (node (lf 8486466157489704943750) (lf 9150566958536455831630) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 122608700686404) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321394720907) (lf 3162467) (lf 846770195413827626) (lf 86321394720907)) (node (lf 131403384971431) (lf 8855446045267516456984) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443400389) (lf 1004396184787566604) (lf 16443400389) (lf 16443400389)) (node (lf 16577880279) (lf 129749620686943) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677910035) (lf 1134990677303123992) (lf 9003002001051137835064) (lf 1677910035)) (node (lf 1515577) (lf 13825065004) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861148) (lf 81370840555540) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139104664395965) (lf 107759119400968) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127663780156267462668) (lf 16107462768) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105565801365660) (lf 1117002671636545600) (lf 105565801365660) (lf 105565801365660)) (node (lf 7852564549) (lf 1004423675128807474) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 8117414146134136815628) (lf 3326211) (lf 3326211)))) (node (node (node (lf 172037) (lf 3260741) (lf 9003001981259928535060) (lf 172037)) (node (lf 1324114369164140550) (lf 8264843990133075312664) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 120410416439435) (lf 122606687084582) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211049) (lf 1062958370959122502) (lf 7584211049) (lf 7584211049))) (node (node (lf 9731956875) (lf 3457393) (lf 8707691962986127622194) (lf 9731956875)) (node (lf 3959840787) (lf 102265050841116) (lf 3959840787) (lf 3959840787)) (node (lf 65426915254343) (lf 945860934504169484) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775554745) (lf 76972793364488) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7896026202252887867526) (lf 1335340) (lf 1098981670956761148) (lf 7896026202252887867526)) (node (lf 136901614297241) (lf 105564793733166) (lf 136901614297241) (lf 136901614297241)) (node (lf 778331) (lf 1004411579695415334) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 6936642381429482881036) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6936696433977169445004) (lf 1135026963804553306) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11806492703664705601592) (lf 13826064462) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781959) (lf 105015709204536) (lf 16577781959) (lf 16577781959)) (node (lf 3490065) (lf 990868890815528972) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208417415) (lf 3260753) (lf 7231970444888118886438) (lf 11208417415)) (node (lf 129205167055019) (lf 8855256894083166552088) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405532684431) (lf 122607492284424) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846332147) (lf 1098989367538212938) (lf 16846332147) (lf 16846332147))) (node (node (lf 10805715085) (lf 3375485) (lf 97863514914866) (lf 10805715085)) (node (lf 417813) (lf 131951865233436) (lf 417813) (lf 417813)) (node (lf 53332287348761) (lf 1098955282677751820) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980599027) (lf 828755793682972680) (lf 16980599027) (lf 16980599027))) (node (node (lf 87971199107220) (lf 1080963977066709046) (lf 129749620686936) (lf 87971199107220)) (node (lf 138001394393259) (lf 8855301946572114755638) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709958095008) (lf 860290894329774122) (lf 123709958095008) (lf 123709958095008)) (node (lf 9445859000902036996286) (lf 9002758782482003574796) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319067) (lf 85771570872336) (lf 1319067) (lf 1319067)) (node (lf 1630403) (lf 1008926176720978010) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 909830485197799484) (lf 16040960235) (lf 16040960235)) (node (lf 3473695) (lf 6567806583544469602324) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10403029131) (lf 3293529) (lf 9003074048749571244070) (lf 10403029131)) (node (lf 7315234829) (lf 1135017067461705752) (lf 7315234829) (lf 7315234829)) (node (lf 50033618214931) (lf 122610311200776) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114419) (lf 122610311200856) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161436819) (lf 89619861700624) (lf 9002857885863061717048) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 109963645501484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439131) (lf 1004410478975811604) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658288700) (lf 882806686598234120) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627467) (lf 1008911876090257472) (lf 12550627467) (lf 12550627467)) (node (lf 33539064438813) (lf 7896071256936496496698) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925351) (lf 1099000916034355242) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 801717706465624076) (lf 17249018097) (lf 17249018097))) (node (node (lf 2214830105) (lf 100065222246416) (lf 2214830105) (lf 2214830105)) (node (lf 12027664488512300269574) (lf 131955757547606) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429734148749317144620) (lf 1098983325056270396) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3375405) (lf 6936804515414115024916) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 90117) (lf 3408175) (lf 828743701202665492) (lf 90117)) (node (lf 4362346521) (lf 8265006115321614434320) (lf 4362346521) (lf 4362346521)) (node (lf 113812943986823) (lf 136354072559706) (lf 113812943986823) (lf 113812943986823)) (node (lf 139104396091621) (lf 909834889686761540) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476885643) (lf 3195229) (lf 7231952432688632627242) (lf 11476885643)) (node (lf 11142112669538808283150) (lf 131951596797976) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102158438020456222074355730) (lf 129749620613128) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980549861) (lf 129757338239064) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677893637) (lf 10939924496) (lf 9002893914660080746552) (lf 1677893637)) (node (lf 101717107859607) (lf 963875879145439276) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 909808494965243924) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245757) (lf 1062950674377408520) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51129237069845) (lf 1638595) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738221912093) (lf 117660227125306) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990851) (lf 1004406082942500914) (lf 1990851) (lf 1990851)) (node (lf 17248821441) (lf 7305739392490930634764) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597579) (lf 3350935) (lf 8707745989688981749780) (lf 1597579)) (node (lf 1368227) (lf 138548129792016) (lf 1368227) (lf 1368227)) (node (lf 1646790) (lf 9298167937122211463254) (lf 1646790) (lf 1646790)) (node (lf 16175194343) (lf 1098986069003329604) (lf 16175194343) (lf 16175194343))) (node (node (lf 85771571798154) (lf 3178857) (lf 1062942977796276266) (lf 85771571798154)) (node (lf 1974447) (lf 864776894657429532) (lf 1974447) (lf 1974447)) (node (lf 16443482261) (lf 846753702135431180) (lf 16443482261) (lf 16443482261)) (node (lf 9150697582724241866934) (lf 1099008064269221996) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838659603) (lf 10940022812) (lf 882808886963765308) (lf 5838659603)) (node (lf 66524816023607) (lf 16643981356) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709890977949) (lf 1098983322371915796) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513899808129212) (lf 129749620555784) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506572230797) (lf 16912449603) (lf 121506572230797) (lf 121506572230797)) (node (lf 138551351550108) (lf 123158187999296) (lf 138551351550108) (lf 138551351550108)) (node (lf 16443547845) (lf 1062972119552196658) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 882782499758440460) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3227975) (lf 765703202024013862) (lf 13221666949)) (node (lf 15503646887) (lf 10200907800) (lf 15503646887) (lf 15503646887)) (node (lf 1053955576127045770) (lf 12818571352) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17248952557) (lf 1004418179181199434) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892706443) (lf 3178869) (lf 8117414167024857743410) (lf 13892706443)) (node (lf 133603213598867) (lf 9298023790048298139676) (lf 133603213598867) (lf 133603213598867)) (node (lf 103367511432038389123694614) (lf 122604942458892) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905708437688) (lf 801722100888010760) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 48929945329673) (lf 131952334995500) (lf 9003074060844199149628) (lf 48929945329673)) (node (lf 1116998273120780440) (lf 113261375242286) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1827031) (lf 122606687420454) (lf 1827031) (lf 1827031)) (node (lf 2105535) (lf 666609717644263436) (lf 2105535) (lf 2105535))) (node (node (lf 8117414157133615890572) (lf 5756068777307456864272) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197728441) (lf 16644636792) (lf 141300197728441) (lf 141300197728441)) (node (lf 66528037642341) (lf 122607895380024) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375385) (lf 9003074034455920082956) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1188959098322862084) (lf 3227987) (lf 8707709970787567370278) (lf 1188959098322862084)) (node (lf 1053937981793255562) (lf 7600923333064909127704) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8781650092016033906830) (lf 107764957872136) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 990907373118521426) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422773267) (lf 3539325) (lf 1062947375842918450) (lf 3422773267)) (node (lf 958521) (lf 8265123215508996046876) (lf 958521) (lf 958521)) (node (lf 1549304248486510616) (lf 1004396185324437524) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16846315707) (lf 1098971775351734280) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269787) (lf 1008908582051905594) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 117659958689846) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876645) (lf 1004413778987139114) (lf 876645) (lf 876645)) (node (lf 8658067521) (lf 7305676342096147333132) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269911) (lf 109960826814480) (lf 1269911) (lf 1269911)) (node (lf 178125514752004) (lf 1135030264822464608) (lf 178125514752004) (lf 178125514752004)) (node (lf 16040943787) (lf 103360469073980) (lf 16040943787) (lf 16040943787)) (node (lf 3227941) (lf 8707628896098669903892) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155659) (lf 3391797) (lf 9002839851673342902292) (lf 155659)) (node (lf 6510092321) (lf 963880281084444688) (lf 6510092321) (lf 6510092321)) (node (lf 127008023109831) (lf 138553498501216) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554573168874) (lf 1004418178778546244) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1155085) (lf 3342685) (lf 828755796904312874) (lf 1155085)) (node (lf 11745452199) (lf 8265069170114444247064) (lf 11745452199) (lf 11745452199)) (node (lf 16309248211) (lf 134155384815624) (lf 16309248211) (lf 16309248211)) (node (lf 8121147447) (lf 120959097700444) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312403) (lf 1134996725959720976) (lf 8707773031077955321912) (lf 10537312403)) (node (lf 135801968418967) (lf 113263120072748) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810525) (lf 1004418175557320724) (lf 1810525) (lf 1810525)) (node (lf 141304224719085) (lf 945859281344233480) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51129237020685) (lf 131954818441328) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389107757) (lf 136351925076026) (lf 8389107757) (lf 8389107757)) (node (lf 7315726437) (lf 1004411580500721714) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 828739304229896204) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3473729) (lf 9002920916466635718676) (lf 872488965)) (node (lf 827437) (lf 9150593946049359642640) (lf 827437) (lf 827437)) (node (lf 50033081278475) (lf 9298167939321234718810) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943791) (lf 1004418178912763974) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154255887) (lf 3342697) (lf 9003074050948594499626) (lf 3154255887)) (node (lf 1974417) (lf 1008892084880769052) (lf 1974417) (lf 1974417)) (node (lf 134155184259220) (lf 1004410478438940684) (lf 134155184259220) (lf 134155184259220)) (node (lf 66528306077785) (lf 765688905285599240) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12282175639) (lf 1116982328255512604) (lf 9002893916859104002108) (lf 12282175639)) (node (lf 8120639513) (lf 1117010363385823276) (lf 8120639513) (lf 8120639513)) (node (lf 16980386013) (lf 860285396503117862) (lf 16980386013) (lf 16980386013)) (node (lf 1056879) (lf 129749620686856) (lf 1056879) (lf 1056879))) (node (node (lf 103914654638221) (lf 1080977171206242382) (lf 103914654638221) (lf 103914654638221)) (node (lf 516143) (lf 9150512907644345892928) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 1004406083345154104) (lf 7047274567) (lf 7047274567)) (node (lf 3326217) (lf 909804097522712588) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3195211) (lf 7231925408891845099558) (lf 1543577607)) (node (lf 1400875) (lf 1116976278525018136) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 105013292728328) (lf 5302214727) (lf 5302214727)) (node (lf 7852679219) (lf 1004423676739420234) (lf 7852679219) (lf 7852679219))) (node (node (lf 7600842263877932630150) (lf 3408249) (lf 882803389405626418) (lf 7600842263877932630150)) (node (lf 1089973376418857106) (lf 1008916278163537948) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135804116066455) (lf 105012756545548) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615731) (lf 81369766199304) (lf 8389615731) (lf 8389615731))) (node (node (lf 84628054252200188107210772) (lf 11678277678) (lf 1098986069003272260) (lf 84628054252200188107210772)) (node (lf 94905178124558541550665770) (lf 136351119769646) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 70925010313305) (lf 1098983323579875366) (lf 70925010313305) (lf 70925010313305)) (node (lf 2056383) (lf 6567788564747913576460) (lf 2056383) (lf 2056383))) (node (node (lf 778273) (lf 83572547584016) (lf 778273) (lf 778273)) (node (lf 17248559289) (lf 1008919579651211342) (lf 17248559289) (lf 17248559289)) (node (lf 1621361844068098150) (lf 1099000916973879352) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3522841) (lf 6936723450620822208532) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1138699) (lf 3424599) (lf 9002893904764476096550) (lf 1138699)) (node (lf 3020251149) (lf 13423018008) (lf 3020251149) (lf 3020251149)) (node (lf 7584096273) (lf 122608834625544) (lf 7584096273) (lf 7584096273)) (node (lf 2007157) (lf 1062964968028889170) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 3441023) (lf 7305757431078695960632) (lf 10403094675)) (node (lf 958485) (lf 11677319212) (lf 958485) (lf 958485)) (node (lf 67626206978131) (lf 860288693830090772) (lf 67626206978131) (lf 67626206978131)) (node (lf 9298289549712696230074) (lf 909824986230177800) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107389979) (lf 109964049014848) (lf 6107389979) (lf 6107389979)) (node (lf 4362575931) (lf 138550679928886) (lf 4362575931) (lf 4362575931)) (node (lf 942187) (lf 1004423674591936554) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 8707628891700623392780) (lf 8657969249) (lf 8657969249))) (node (node (lf 1237135) (lf 1008885487811002384) (lf 1237135) (lf 1237135)) (node (lf 15369576645) (lf 119860592590926) (lf 15369576645) (lf 15369576645)) (node (lf 9224444023324234301610) (lf 1004423675799896124) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162407) (lf 7231925398996240449556) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 7748479269057321205780) (lf 1204357)) (node (lf 15100813469) (lf 1117002668415320080) (lf 15100813469) (lf 15100813469)) (node (lf 7896134315035445444742) (lf 8265105228598277226574) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584211051) (lf 1004423676336767044) (lf 7584211051) (lf 7584211051))) (node (node (lf 9887652990688889487364) (lf 3440993) (lf 7748479281151949111338) (lf 9887652990688889487364)) (node (lf 16040452263) (lf 9298122867041077215256) (lf 16040452263) (lf 16040452263)) (node (lf 14832787653) (lf 860278797688422412) (lf 14832787653) (lf 14832787653)) (node (lf 16712130791) (lf 1098999263142862940) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312389) (lf 10939990040) (lf 1062950674377670712) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 131954818023468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057693) (lf 990873288258060308) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224522429) (lf 1062952873400696840) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85837127537679366701088780) (lf 14362632278) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 139101174472891) (lf 963880284305670208) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852630117) (lf 105015306551346) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 7305757406889440149516) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 1098959680724205588) (lf 1409392645)) (node (lf 1324087980348203014) (lf 900805697581842456) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 12175328519691862294538) (lf 9298276037806919712880) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8855513644349823500462) (lf 108864469794886) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154239495) (lf 3342701) (lf 828760193877082162) (lf 3154239495)) (node (lf 3959873587) (lf 100066027552796) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 909832137485139980) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943288) (lf 882782497342062600) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12282159239) (lf 102265520603180) (lf 990895278289256508) (lf 12282159239)) (node (lf 136902151184567) (lf 1117015860944044076) (lf 136902151184567) (lf 136902151184567)) (node (lf 1135030266232520860) (lf 1004406082137194534) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007711) (lf 6272559594774731063308) (lf 1007711) (lf 1007711))) (node (node (lf 121506572181645) (lf 1008926174237950042) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564847) (lf 9150593972437638709312) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 1004413779926663224) (lf 6912794663) (lf 6912794663)) (node (lf 3260685) (lf 76972793987084) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4765048839) (lf 3178833) (lf 6936804525309719674918) (lf 4765048839)) (node (lf 10994736874783114616842) (lf 900819991233216536) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 131405532717255) (lf 122606686879752) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 1062960569982378058) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140957193) (lf 3539321) (lf 8707773027779420438578) (lf 1140957193)) (node (lf 499763) (lf 117658213859356) (lf 499763) (lf 499763)) (node (lf 1108007568553853078) (lf 1062926485121916940) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255332411) (lf 1098959680723648520) (lf 8255332411) (lf 8255332411))) (node (node (lf 101715094462613) (lf 864791194952532022) (lf 1062960569982451786) (lf 101715094462613)) (node (lf 103916399648923) (lf 105565330604086) (lf 103916399648923) (lf 103916399648923)) (node (lf 8657838169) (lf 1004400584847409194) (lf 8657838169) (lf 8657838169)) (node (lf 1958111) (lf 747674509863337996) (lf 1958111) (lf 1958111))) (node (node (lf 188431) (lf 9150269686876188377104) (lf 188431) (lf 188431)) (node (lf 614467) (lf 1008923977697722454) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 891817742196850748) (lf 7315742795) (lf 7315742795)) (node (lf 3359007) (lf 747678908983590932) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2885902347) (lf 3211609) (lf 9003001991155533185062) (lf 2885902347)) (node (lf 59926403964941) (lf 1008916277895102488) (lf 59926403964941) (lf 59926403964941)) (node (lf 184725470445584) (lf 122609640030216) (lf 184725470445584) (lf 184725470445584)) (node (lf 8389599349) (lf 1099000918718709842) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161207443) (lf 10939293740) (lf 8117414170323392626744) (lf 14161207443)) (node (lf 30239992635415) (lf 12214255660) (lf 30239992635415) (lf 30239992635415)) (node (lf 104575551798932480008470554) (lf 1004406080929234964) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727329235005) (lf 1062947375842476040) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698127515) (lf 963875884313002048) (lf 14698127515) (lf 14698127515)) (node (lf 4094124077) (lf 9150666024534118629430) (lf 4094124077) (lf 4094124077)) (node (lf 1990885) (lf 1062972119015325738) (lf 1990885) (lf 1990885)) (node (lf 17249050865) (lf 7231925394598193938444) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826959) (lf 95667175669776) (lf 1826959) (lf 1826959)) (node (lf 1630279) (lf 138552290541646) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 1062954528037240892) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162411) (lf 801722104512135188) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 8707709960891962720276) (lf 1204359)) (node (lf 12953329809) (lf 119856431841296) (lf 12953329809) (lf 12953329809)) (node (lf 13490503876) (lf 9150593980134220103758) (lf 13490503876) (lf 13490503876)) (node (lf 7449960495) (lf 1062957277017636932) (lf 7449960495) (lf 7449960495))) (node (node (lf 86321394720901) (lf 3195235) (lf 8707709972986590625834) (lf 86321394720901)) (node (lf 131403384971407) (lf 9298167903037351002136) (lf 131403384971407) (lf 131403384971407)) (node (lf 14161584277) (lf 860285394758287372) (lf 14161584277) (lf 14161584277)) (node (lf 16577880247) (lf 129757338239080) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910023) (lf 89620667007004) (lf 1062950674377801784) (lf 1677910023)) (node (lf 4362543159) (lf 14362001452) (lf 4362543159) (lf 4362543159)) (node (lf 1567320846287716380) (lf 122605479460884) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 139104127525053) (lf 1062957271447273480) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85837127663781805736230924) (lf 16107044931) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138551351550138) (lf 1135017070146060352) (lf 138551351550138) (lf 138551351550138)) (node (lf 958565) (lf 105015306682418) (lf 958565) (lf 958565)) (node (lf 3350935) (lf 846753702739410956) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 1062930883168501780) (lf 4630683653)) (node (lf 12282355879) (lf 9297861658262689251352) (lf 12282355879) (lf 12282355879)) (node (lf 129206509461643) (lf 122608700391487) (lf 129206509461643) (lf 129206509461643)) (node (lf 70926084186217) (lf 1062972120894373958) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731956871) (lf 3482023) (lf 9002839868166017318962) (lf 9731956871)) (node (lf 7718002739) (lf 9297996768450533867548) (lf 7718002739) (lf 7718002739)) (node (lf 48934106488855) (lf 945832893937762316) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956283577) (lf 1062926485121237000) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1253401) (lf 548908) (lf 990895279094595644) (lf 1253401)) (node (lf 12953526425) (lf 13423198254) (lf 12953526425) (lf 12953526425)) (node (lf 778327) (lf 1004413778718703654) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 7231790286609372577804) (lf 2105595) (lf 2105595))) (node (node (lf 8117288054694580748428) (lf 1080987066810892384) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96718788228421268288241696) (lf 14362935382) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 101161445818424) (lf 16577781927) (lf 16577781927)) (node (lf 3178773) (lf 8707854071681992327180) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355901063) (lf 3293521) (lf 7748479278952925855782) (lf 13355901063)) (node (lf 129204361715851) (lf 9150404799263056248856) (lf 129204361715851) (lf 129204361715851)) (node (lf 1071978770998051014) (lf 105015708942344) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662547) (lf 1099000918181838922) (lf 16443662547) (lf 16443662547))) (node (node (lf 87970662170764) (lf 3391869) (lf 1062947375842787378) (lf 87970662170764)) (node (lf 958515) (lf 136349911810076) (lf 958515) (lf 958515)) (node (lf 66526426882073) (lf 1099000914021089292) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599019) (lf 846770192460890120) (lf 16980599019) (lf 16980599019))) (node (node (lf 828750302635278484) (lf 1135007172595253302) (lf 134148204068952) (lf 828750302635278484)) (node (lf 102816351084699) (lf 9150449851752004452406) (lf 102816351084699) (lf 102816351084699)) (node (lf 1153045214564941984) (lf 882810541734133802) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105473) (lf 6567806579146423091212) (lf 2105473) (lf 2105473))) (node (node (lf 1319063) (lf 8264843985735028801552) (lf 1319063) (lf 1319063)) (node (lf 1663171) (lf 1117012567778066522) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 1004413780195098684) (lf 16846266603) (lf 16846266603)) (node (lf 3490079) (lf 6789167512429386874900) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11476770955) (lf 3342681) (lf 6789203553321033809962) (lf 11476770955)) (node (lf 59927477723149) (lf 113259898847256) (lf 59927477723149) (lf 59927477723149)) (node (lf 12470512453668972421186) (lf 12818645000) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549875) (lf 6980100184) (lf 16980549875) (lf 16980549875))) (node (node (lf 7748434236364146507923) (lf 819744752043212816) (lf 7305793459875714990136) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 12482723884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 891817739512496148) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672121417788) (lf 909828284765110280) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111115) (lf 1116998271643877440) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860077) (lf 9298023806540972556346) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990887) (lf 860288695843356722) (lf 1990887) (lf 1990887)) (node (lf 17249018081) (lf 8707664920497642422284) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214830097) (lf 9150404794865009737744) (lf 2214830097) (lf 2214830097)) (node (lf 12027736546106338197510) (lf 136353804124246) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788193594314407980) (lf 1098981670956818492) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3391789) (lf 7231952420594004721684) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 155653) (lf 3440943) (lf 8117396136133673811988) (lf 155653)) (node (lf 6509830169) (lf 9150449830861283524624) (lf 6509830169) (lf 6509830169)) (node (lf 127008023060679) (lf 138553095848026) (lf 127008023060679) (lf 127008023060679)) (node (lf 1135039063399416036) (lf 909834883244310596) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624369291) (lf 3244381) (lf 7305739408983605051434) (lf 13624369291)) (node (lf 11142328850567594852390) (lf 136349643374616) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14698602707) (lf 129757338238984) (lf 14698602707) (lf 14698602707)) (node (lf 1135043461982863588) (lf 134153237332056) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10182728842672787832836) (lf 927831143100301328) (lf 891813887195267128) (lf 10182728842672787832836)) (node (lf 135802102669463) (lf 1008911876090232876) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029675162) (lf 1004413777510744084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180253) (lf 1098979471933243400) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 33537051025421) (lf 113263120769102) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311917) (lf 119859250413626) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990819) (lf 882810542271004722) (lf 1990819) (lf 1990819)) (node (lf 9482761497348356702400) (lf 7453313345080875483148) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1335443) (lf 3375425) (lf 9002893894868871446548) (lf 1335443)) (node (lf 1400995) (lf 9150512881256066826256) (lf 1400995) (lf 1400995)) (node (lf 1646788) (lf 9298276023513268551766) (lf 1646788) (lf 1646788)) (node (lf 16175194319) (lf 1099000917779185732) (lf 16175194319) (lf 16175194319))) (node (node (lf 85771370446980) (lf 3211625) (lf 8707854088174666743850) (lf 85771370446980)) (node (lf 16174669969) (lf 109961632120860) (lf 16174669969) (lf 16174669969)) (node (lf 16443285653) (lf 1004406080392364044) (lf 16443285653) (lf 16443285653)) (node (lf 2039929) (lf 1099008059235991647) (lf 2039929) (lf 2039929))) (node (node (lf 5838921751) (lf 981874339434151964) (lf 8117450201319434911804) (lf 5838921751)) (node (lf 66524279136281) (lf 16912449580) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353243) (lf 1098959680724262932) (lf 16980353243) (lf 16980353243)) (node (lf 9335178535360133824700) (lf 134148203937800) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121508719730843) (lf 981897979403911246) (lf 121508719730843) (lf 121508719730843)) (node (lf 532543) (lf 131954281152576) (lf 532543) (lf 532543)) (node (lf 134156258156740) (lf 1098983324385181746) (lf 134156258156740) (lf 134156258156740)) (node (lf 3227913) (lf 8707745985290935238668) (lf 3227913) (lf 3227913)))) (node (node (node (lf 107762072780933) (lf 3260743) (lf 8707628905994274553894) (lf 107762072780933)) (node (lf 8486322024707295297670) (lf 963853888912719896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173196812426) (lf 129755190755423) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140753663541484) (lf 111063492919370) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11745222791) (lf 3277173) (lf 846774593460338738) (lf 11745222791)) (node (lf 837769598262853778) (lf 13423050780) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804116164807) (lf 990896930777956364) (lf 135804116164807) (lf 135804116164807)) (node (lf 140754200477880) (lf 828743699054886920) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 48932092846101) (lf 136350381572140) (lf 9002956971651933814852) (lf 48932092846101)) (node (lf 1531963) (lf 119858445107246) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 1062954526560845862) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 8707529812508821061644) (lf 2056439) (lf 2056439))) (node (node (lf 270363) (lf 6715299469142098378768) (lf 270363) (lf 270363)) (node (lf 12953559201) (lf 16913072252) (lf 12953559201) (lf 12953559201)) (node (lf 13282196226605860044900) (lf 1062950674377728056) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408153) (lf 6272640663966070390804) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1188963496369373188) (lf 3277139) (lf 9002857875967457067046) (lf 1188963496369373188)) (node (lf 1053944578863022218) (lf 8265006119719660945432) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7584096335) (lf 107758515421192) (lf 7584096335) (lf 7584096335)) (node (lf 16846315699) (lf 1004423677276291154) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570256915) (lf 3359103) (lf 1098976173398753330) (lf 5570256915)) (node (lf 499733) (lf 9150566931048665137180) (lf 499733) (lf 499733)) (node (lf 1549304248956297240) (lf 860285395295158292) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 16846250203) (lf 828760191729549320) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959660571) (lf 1080966176089964602) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150619963546) (lf 119858981978166) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876647) (lf 1004418177033715754) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 765688908372852748) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269903) (lf 9664036880) (lf 1269903) (lf 1269903)) (node (lf 1459221259480481796) (lf 1117024662405972080) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250187) (lf 122608163684412) (lf 16846250187) (lf 16846250187)) (node (lf 3260709) (lf 9002776801278559600660) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 9518817189505810874372) (lf 3424565) (lf 7231970434992514236436) (lf 9518817189505810874372)) (node (lf 10805813401) (lf 981894679593959440) (lf 10805813401) (lf 10805813401)) (node (lf 118211393151111) (lf 136355548954736) (lf 118211393151111) (lf 118211393151111)) (node (lf 138554371817700) (lf 107758515585092) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 24740957921293) (lf 3318163) (lf 8707691958588081111082) (lf 24740957921293)) (node (lf 11745452175) (lf 9150512885654113337368) (lf 11745452175) (lf 11745452175)) (node (lf 14698569875) (lf 860268902083624972) (lf 14698569875) (lf 14698569875)) (node (lf 7986896983) (lf 120953259155548) (lf 7986896983) (lf 7986896983))) (node (node (lf 86321931657349) (lf 734172511369134104) (lf 945857082723811384) (lf 86321931657349)) (node (lf 135801968320663) (lf 117661166649388) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057755) (lf 105013293285396) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719037) (lf 103359999082504) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51131384569877) (lf 136352864952440) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389107741) (lf 138550948364346) (lf 8389107741) (lf 8389107741)) (node (lf 7852597349) (lf 909832140035276850) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 8707691942095406694412) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 990873288056700948) (lf 1409359877)) (node (lf 160535408902148) (lf 9150666003643397701648) (lf 160535408902148) (lf 160535408902148)) (node (lf 12175328519692063694914) (lf 9298276025712291807322) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911055) (lf 108864469663814) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301739535) (lf 3178861) (lf 6936804531906789441586) (lf 5301739535)) (node (lf 16174817425) (lf 1134992876326191132) (lf 16174817425) (lf 16174817425)) (node (lf 134154513055892) (lf 891817738975625228) (lf 134154513055892) (lf 134154513055892)) (node (lf 66528306077753) (lf 801717702841434120) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429659287) (lf 1134996726765027356) (lf 909830485801779260) (lf 14429659287)) (node (lf 66524816023577) (lf 1135024762163740716) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101304989) (lf 1004400584578973734) (lf 15101304989) (lf 15101304989)) (node (lf 1056863) (lf 134148204068872) (lf 1056863) (lf 1056863))) (node (node (lf 121506840682637) (lf 981902377450422358) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581247) (lf 8265105220901695832128) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 882806688410271800) (lf 7047274535) (lf 7047274535)) (node (lf 3178765) (lf 945832894541742092) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3244363) (lf 801731999043043366) (lf 2617319431)) (node (lf 32438747504683) (lf 1134990677302935576) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214671) (lf 81370235961352) (lf 5302214671) (lf 5302214671)) (node (lf 7986896947) (lf 111063493050442) (lf 7986896947) (lf 7986896947))) (node (node (lf 1187857) (lf 3424633) (lf 882803390479368242) (lf 1187857)) (node (lf 8929061901273685835922) (lf 1117002669220626460) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553951430) (lf 76972794044428) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615723) (lf 990873288056143880) (lf 8389615723) (lf 8389615723))) (node (node (lf 84628054252196339615170568) (lf 963865988708352046) (lf 1062957271447568452) (lf 84628054252196339615170568)) (node (lf 94905178124558541550665754) (lf 138550143057966) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555800609) (lf 1098969576328912934) (lf 53332555800609) (lf 53332555800609)) (node (lf 2023663) (lf 6789149493632830849036) (lf 2023663) (lf 2023663))) (node (node (lf 221207) (lf 7895891089861657165840) (lf 221207) (lf 221207)) (node (lf 9445602264933595545760) (lf 1080977173689270350) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1621361844068098148) (lf 882810542942093372) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3391773) (lf 7231871355800711905300) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1812045835) (lf 3490135) (lf 9002920926362240368678) (lf 1812045835)) (node (lf 7315234859) (lf 927851484602286104) (lf 7315234859) (lf 7315234859)) (node (lf 184725470445646) (lf 111063492804616) (lf 184725470445646) (lf 184725470445646)) (node (lf 68727597867123) (lf 1062972121699680338) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013707411) (lf 3506559) (lf 7453331383668640809016) (lf 12013707411)) (node (lf 11363716799950966112276) (lf 837769590141796396) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 67626206978123) (lf 1004403881905946644) (lf 67626206978123) (lf 67626206978123)) (node (lf 2072701) (lf 97862440861704) (lf 2072701) (lf 2072701))) (node (node (lf 10537361555) (lf 12886237248) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026797) (lf 9150512902146787754038) (lf 35738222026797) (lf 35738222026797)) (node (lf 13060808272824844976194) (lf 105014769811498) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 8657969217) (lf 9002776796880513089548) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564823) (lf 1116971880478507024) (lf 1564823) (lf 1564823)) (node (lf 13490495621) (lf 123159127523406) (lf 13490495621) (lf 13490495621)) (node (lf 1941613) (lf 105015977771068) (lf 1941613) (lf 1941613)) (node (lf 3211559) (lf 7305712375291212873748) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 846758099712180244) (lf 1335429)) (node (lf 10805780625) (lf 1135017066924834832) (lf 10805780625) (lf 10805780625)) (node (lf 8486430125394151096454) (lf 9150548944137946316878) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211047) (lf 107764958167108) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887652997285959254020) (lf 3490145) (lf 846770194340085802) (lf 9887652997285959254020)) (node (lf 16040452239) (lf 8265123213309972791320) (lf 16040452239) (lf 16040452239)) (node (lf 16443482323) (lf 1004393985764278284) (lf 16443482323) (lf 16443482323)) (node (lf 16712130775) (lf 1099000919389798492) (lf 16712130775) (lf 16712130775))) (node (node (lf 702645114753925252) (lf 1080953530968047640) (lf 1098979471933505592) (lf 702645114753925252)) (node (lf 9076653869361651826838) (lf 136352864600108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567320846489067610) (lf 1004423673115541524) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 139104664527069) (lf 1098981670956531720) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127663781805736280084) (lf 15033720928) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021021) (lf 981894682815184960) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693637) (lf 97862910935090) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 7748479264659274694668) (lf 3293443) (lf 3293443)))) (node (node (node (lf 106501) (lf 3195205) (lf 990873288862040084) (lf 106501)) (node (lf 1324114369164197927) (lf 85772107743256) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 99740291233317385788735498) (lf 122604942254092) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 122608834904134) (lf 1974385) (lf 1974385))) (node (node (lf 5301723143) (lf 3285391) (lf 8117396152626348228658) (lf 5301723143)) (node (lf 3691405331) (lf 7084387479601361141788) (lf 3691405331) (lf 3691405331)) (node (lf 48934106587207) (lf 909804096918732812) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950812216) (lf 76971719622664) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429642887) (lf 102259078152236) (lf 103361073053756) (lf 14429642887)) (node (lf 12416639129) (lf 1135030259721961516) (lf 12416639129) (lf 12416639129)) (node (lf 1826911) (lf 882810541465698342) (lf 1826911) (lf 1826911)) (node (lf 974959) (lf 6567707499954620760076) (lf 974959) (lf 974959))) (node (node (lf 121508719730837) (lf 1080983768276009050) (lf 121508719730837) (lf 121508719730837)) (node (lf 1581121) (lf 9150666030031676768320) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 1004418177973239864) (lf 16040911047) (lf 16040911047)) (node (lf 3293453) (lf 1062926485121859596) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208351879) (lf 3211601) (lf 828753596807315494) (lf 11208351879)) (node (lf 10994736881380184383498) (lf 100065759117336) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 113813078204559) (lf 105014769303560) (lf 113813078204559) (lf 113813078204559)) (node (lf 111830139851395719213236274) (lf 1062972121162809418) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10035172900632860393480) (lf 3187075) (lf 9002920932959310135346) (lf 10035172900632860393480)) (node (lf 4094058517) (lf 119857237147676) (lf 4094058517) (lf 4094058517)) (node (lf 9076798001593970114710) (lf 1062972117002059788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255266875) (lf 801731996492808200) (lf 8255266875) (lf 8255266875))) (node (node (lf 101715631349909) (lf 12215148598) (lf 9003074068540780544074) (lf 101715631349909)) (node (lf 138001394393267) (lf 7600923349557583544374) (lf 138001394393267) (lf 138001394393267)) (node (lf 106390194929471084095537184) (lf 828755794152849450) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958079) (lf 747674510937079820) (lf 1958079) (lf 1958079))) (node (node (lf 778263) (lf 7084252365015470014480) (lf 778263) (lf 778263)) (node (lf 680003) (lf 1117010368754810966) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 891816086688284732) (lf 7315742763) (lf 7315742763)) (node (lf 3408159) (lf 8707610881700160389140) (lf 3408159) (lf 3408159)))) (node (node (node (lf 5033517067) (lf 3227993) (lf 1062940778773151782) (lf 5033517067)) (node (lf 4094009357) (lf 1080973871933161496) (lf 4094009357) (lf 4094009357)) (node (lf 1728595) (lf 12818513928) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 120959097602136) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013756563) (lf 102265520676922) (lf 846777891995222072) (lf 12013756563)) (node (lf 65424633258023) (lf 1008906378532012076) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 882810540257738772) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68726792364093) (lf 1098976173398310920) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627475) (lf 981890282822516800) (lf 12550627475) (lf 12550627475)) (node (lf 4094124061) (lf 900825491073138746) (lf 4094124061) (lf 4094124061)) (node (lf 1876163) (lf 1098983323848310826) (lf 1876163) (lf 1876163)) (node (lf 17249050849) (lf 801717705391882252) (lf 17249050849) (lf 17249050849))) (node (node (lf 8191210140627507527822) (lf 7084369458605781860368) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 47834057990151) (lf 119861129461846) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788193594314408036) (lf 1062952873400983612) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309867) (lf 8707664924895688933396) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 9002857866071852417044) (lf 1335431)) (node (lf 15100813457) (lf 123154966773776) (lf 15100813457) (lf 15100813457)) (node (lf 13490503876) (lf 9150666037728258162766) (lf 13490503876) (lf 13490503876)) (node (lf 7449927727) (lf 1062957271447494724) (lf 7449927727) (lf 7449927727))) (node (node (lf 702640716170477700) (lf 3260771) (lf 9002857878166480322602) (lf 702640716170477700)) (node (lf 8781505959233624260750) (lf 9150666008041444212760) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443400341) (lf 1004400582834143244) (lf 16443400341) (lf 16443400341)) (node (lf 16577781975) (lf 134153237332072) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691192343) (lf 819744752848519196) (lf 1098979471933636664) (lf 3691192343)) (node (lf 3825655833) (lf 14630469676) (lf 3825655833) (lf 3825655833)) (node (lf 1567320846489067548) (lf 1062954525352886292) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 9445872513900345131228) (lf 1098986069003108360) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 86322065875085) (lf 16644333688) (lf 86322065875085) (lf 86322065875085)) (node (lf 1135012671898730652) (lf 113262583201856) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 827461) (lf 122607492726834) (lf 827461) (lf 827461)) (node (lf 3449251) (lf 8707709956493916209164) (lf 3449251) (lf 3449251)))) (node (node (node (lf 565253) (lf 3342661) (lf 1098959680724336660) (lf 565253)) (node (lf 11745419399) (lf 819738698689380376) (lf 11745419399) (lf 11745419399)) (node (lf 129207314768011) (lf 107764958093380) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584194665) (lf 1098987173548294214) (lf 7584194665) (lf 7584194665))) (node (node (lf 11745239183) (lf 3539313) (lf 7231970451485188653106) (lf 11745239183)) (node (lf 32439284424723) (lf 900825489059872796) (lf 32439284424723) (lf 32439284424723)) (node (lf 103366625961301253300994070) (lf 1004418175020449804) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140754200477940) (lf 1098955282677071880) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 48929945346069) (lf 117658683621420) (lf 9003002003250161090620) (lf 48929945346069)) (node (lf 16711688377) (lf 927851486078681134) (lf 16711688377) (lf 16711688377)) (node (lf 778319) (lf 1004418176765280294) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 7748299120674179547148) (lf 2105591) (lf 2105591))) (node (node (lf 8117414157133615939732) (lf 1117024659922944112) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11806492703664705601568) (lf 14631370842) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15503777959) (lf 122607895248952) (lf 15503777959) (lf 15503777959)) (node (lf 3277077) (lf 9003001976861882023948) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 3342673) (lf 846767995316830246) (lf 13356032135)) (node (lf 129205167022219) (lf 102264782405656) (lf 129205167022219) (lf 129205167022219)) (node (lf 999912930287337614) (lf 122607894986760) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662515) (lf 115461539430482) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 3416479) (lf 1098976173398622258) (lf 1204243)) (node (lf 7852154901) (lf 138548935098396) (lf 7852154901) (lf 7852154901)) (node (lf 66526963769369) (lf 860278798225293332) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599003) (lf 93464394285064) (lf 16980599003) (lf 16980599003))) (node (node (lf 101165338640532) (lf 864793393975787578) (lf 1099008059235991640) (lf 101165338640532)) (node (lf 138001260109995) (lf 13423263798) (lf 138001260109995) (lf 138001260109995)) (node (lf 1153045214564941984) (lf 882798991828877354) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067577) (lf 6789167508031340363788) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319055) (lf 819734300642869264) (lf 1319055) (lf 1319055)) (node (lf 1728707) (lf 1135026966287581274) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 945859282216828988) (lf 15906726091) (lf 15906726091)) (node (lf 3522847) (lf 6936741465019331723284) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13624254603) (lf 3391835) (lf 6936777505910978658346) (lf 13624254603)) (node (lf 11068532865973856059404) (lf 117657945423896) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12470404365078690807826) (lf 6980100104) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139104933028069) (lf 14966128728) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1220629) (lf 837759150552727568) (lf 882806687940509752) (lf 1220629)) (node (lf 101717107957927) (lf 109964048203820) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 891794096455729172) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852565098911132447113276) (lf 101160975794184) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698373275) (lf 1135012670153392192) (lf 14698373275) (lf 14698373275)) (node (lf 4362575917) (lf 13423296570) (lf 4362575917) (lf 4362575917)) (node (lf 1892515) (lf 1004403883919212594) (lf 1892515) (lf 1892515)) (node (lf 17249018049) (lf 9002812825677532119052) (lf 17249018049) (lf 17249018049))) (node (node (lf 4362346525) (lf 102264245534736) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504384708614) (lf 138552827412566) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788191944845590572) (lf 1099000917242314812) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3457325) (lf 7305739396888977145876) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 90119) (lf 3457327) (lf 828743702276407316) (lf 90119)) (node (lf 4362346513) (lf 13422952464) (lf 4362346513) (lf 4362346513)) (node (lf 118210990497927) (lf 131956428636256) (lf 118210990497927) (lf 118210990497927)) (node (lf 1135039063399416036) (lf 1004413780731969604) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624500363) (lf 3277149) (lf 828755795830571050) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 138548666662936) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309215443) (lf 134153237331976) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 134148203995224) (lf 2023543) (lf 2023543))) (node (node (lf 86321931657363) (lf 1008895936393117712) (lf 8707755016679445807160) (lf 86321931657363)) (node (lf 100617327796375) (lf 1135012667535654956) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 945860935041040404) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067180221) (lf 882808885621522440) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51129237069837) (lf 117661167280214) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311901) (lf 123157785346106) (lf 68723839311901) (lf 68723839311901)) (node (lf 8929278100447367282850) (lf 882803389875388466) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 828739303156154380) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 9002902902068126203924) (lf 7158066364012550996100)) (node (lf 1466531) (lf 8265105194513416765456) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 8855446081551400173658) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 1004413780866187334) (lf 16175194287) (lf 16175194287))) (node (node (lf 85771571798148) (lf 3260777) (lf 1062942977796407338) (lf 85771571798148)) (node (lf 1581201) (lf 10469343260) (lf 1581201) (lf 1581201)) (node (lf 134155184259268) (lf 882810539720867852) (lf 134155184259268) (lf 134155184259268)) (node (lf 66528440393833) (lf 1099008066416705644) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10268893331) (lf 1008895937198424092) (lf 882808888037507132) (lf 10268893331)) (node (lf 4362543129) (lf 1135020364117164076) (lf 4362543129) (lf 4362543129)) (node (lf 14832853149) (lf 1099000914557960212) (lf 14832853149) (lf 14832853149)) (node (lf 9445872510601273245884) (lf 1062970465587003400) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 88521223348365) (lf 1008919577168183374) (lf 88521223348365) (lf 88521223348365)) (node (lf 516155) (lf 136352327729216) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 1098976173398679602) (lf 1892455) (lf 1892455)) (node (lf 3260681) (lf 9002893890470824935436) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3342663) (lf 9002776811174164250662) (lf 1105927)) (node (lf 1515687) (lf 981868287690637336) (lf 1515687) (lf 1515687)) (node (lf 8634058124478159274122) (lf 105012755791880) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990771) (lf 122609103208522) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 3252619) (lf 8707709977384637136946) (lf 13892706439)) (node (lf 1089973376620322978) (lf 963880281889751068) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 118211661586583) (lf 990868890211549196) (lf 118211661586583) (lf 118211661586583)) (node (lf 140754200461496) (lf 846758097832804360) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 48930482233353) (lf 136352529055788) (lf 107759119564868) (lf 48930482233353)) (node (lf 33539064487979) (lf 123156980039726) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843297) (lf 1062940778773078054) (lf 1843297) (lf 1843297)) (node (lf 2056431) (lf 9002677717688710758412) (lf 2056431) (lf 2056431))) (node (node (lf 270359) (lf 7084234350616960499728) (lf 270359) (lf 270359)) (node (lf 17248559293) (lf 963883583377424462) (lf 17248559293) (lf 17248559293)) (node (lf 1621357445551800420) (lf 1062972119954849848) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3424537) (lf 6567788569145960087572) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1188963496839159814) (lf 3293523) (lf 882796792335859750) (lf 1188963496839159814)) (node (lf 8633913991695749628042) (lf 8855301930079440338968) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6510206993) (lf 122608700391432) (lf 6510206993) (lf 6510206993)) (node (lf 16309182643) (lf 115455701016658) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 3383707) (lf 9003074055346641010738) (lf 5570453523)) (node (lf 958525) (lf 837765192095219756) (lf 958525) (lf 958525)) (node (lf 1794139) (lf 1004400583371014164) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 846774590507466760) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107144219) (lf 1116994973108994106) (lf 6107144219) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 123157516910646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942183) (lf 105014769680426) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 8117333081340843999244) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564827) (lf 963849490866208784) (lf 1564827) (lf 1564827)) (node (lf 1459221259480481796) (lf 1135043458961997944) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250155) (lf 990896933999181884) (lf 16846250155) (lf 16846250155)) (node (lf 3309861) (lf 6789203541226405904404) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 7305757411287486660628) (lf 1106053)) (node (lf 10805813393) (lf 1008916277358231568) (lf 10805813393) (lf 10805813393)) (node (lf 127007486173319) (lf 138554572243056) (lf 127007486173319) (lf 127007486173319)) (node (lf 138554573168868) (lf 122608700555332) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 80999653353768227677749252) (lf 3375457) (lf 9002839863767970807850) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 9298086838244058185752) (lf 16040452267) (lf 16040452267)) (node (lf 16309182611) (lf 666609717040283660) (lf 16309182611) (lf 16309182611)) (node (lf 7986667575) (lf 122610311299164) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537345173) (lf 89620398571544) (lf 990893079266000952) (lf 10537345173)) (node (lf 7010591510958326464662) (lf 119860189937708) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 81370236518420) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224653533) (lf 990895278289027080) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51131384569869) (lf 13825761358) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570745373) (lf 13423345728) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047258181) (lf 1004413779524010034) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 9002839847275296391180) (lf 3227907) (lf 3227907)))) (node (node (node (lf 73733) (lf 3522881) (lf 81370840498196) (lf 73733)) (node (lf 1368103) (lf 702645107706527768) (lf 1368103) (lf 1368103)) (node (lf 12175256455500754599946) (lf 9150666047623862812768) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911023) (lf 122608834773062) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154239499) (lf 3195245) (lf 7231952437086679138354) (lf 3154239499)) (node (lf 131954281660560) (lf 900815593455075356) (lf 131954281660560) (lf 131954281660560)) (node (lf 1098999269451923604) (lf 891789698409218060) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 66528305946681) (lf 828739301008310280) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12282159251) (lf 100066497314860) (lf 9002920938456868274236) (lf 12282159251)) (node (lf 12953526455) (lf 1008926169741606956) (lf 12953526455) (lf 12953526455)) (node (lf 139103322218653) (lf 1004403883113906214) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007735) (lf 1099008059235991560) (lf 1007735) (lf 1007735))) (node (node (lf 121508719763613) (lf 1008923975214694486) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564859) (lf 8265123235300205346880) (lf 1564859) (lf 1564859)) (node (lf 7986798663) (lf 1004410481391730744) (lf 7986798663) (lf 7986798663)) (node (lf 3195149) (lf 9002956940865608237068) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764803079) (lf 3260747) (lf 8707664934791293583398) (lf 4764803079)) (node (lf 58827831894059) (lf 95667712540696) (lf 58827831894059) (lf 58827831894059)) (node (lf 61028197556295) (lf 122605478772744) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255332435) (lf 111057654505546) (lf 8255332435) (lf 8255332435))) (node (node (lf 1140973581) (lf 3449251) (lf 9002893911361545863218) (lf 1140973581)) (node (lf 466995) (lf 1135017067730141212) (lf 466995) (lf 466995)) (node (lf 999917328870719638) (lf 122604942589964) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615707) (lf 81370839941128) (lf 8389615707) (lf 8389615707))) (node (node (lf 84628054252200188107210760) (lf 963877534318641198) (lf 1098986069003403332) (lf 84628054252200188107210760)) (node (lf 94905178124558541550600218) (lf 102266795671606) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8657838173) (lf 1099000915765919782) (lf 8657838173) (lf 8657838173)) (node (lf 2023647) (lf 6936723446222775697420) (lf 2023647) (lf 2023647))) (node (node (lf 221199) (lf 8043465042451602014224) (lf 221199) (lf 221199)) (node (lf 565315) (lf 1117005970708299854) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 882808887433527356) (lf 1925227) (lf 1925227)) (node (lf 3490077) (lf 747678907909849108) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2885787659) (lf 3539287) (lf 1062940778773020710) (lf 2885787659)) (node (lf 33538124898317) (lf 963880281621315608) (lf 33538124898317) (lf 33538124898317)) (node (lf 184724396556304) (lf 122609103093768) (lf 184724396556304) (lf 184724396556304)) (node (lf 8121131123) (lf 1098993770618060882) (lf 8121131123) (lf 8121131123))) (node (node (lf 14161191059) (lf 3539327) (lf 7748479288848530505784) (lf 14161191059)) (node (lf 1499191) (lf 864791188308672556) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 860290892853379092) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329366109) (lf 990889780730806280) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361547) (lf 13087801408) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026781) (lf 8043744286519220420662) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892581) (lf 93465468461098) (lf 1892581) (lf 1892581)) (node (lf 8657838145) (lf 6789203536828359393292) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826967) (lf 1134986279256424464) (lf 1826967) (lf 1826967)) (node (lf 15369543813) (lf 131955220676686) (lf 15369543813) (lf 15369543813)) (node (lf 62129722712109) (lf 103361073111100) (lf 62129722712109) (lf 62129722712109)) (node (lf 3309863) (lf 7748434233061047418900) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 8117414150532183326740) (lf 1597573)) (node (lf 12953329817) (lf 113259361976336) (lf 12953329817) (lf 12953329817)) (node (lf 8486466154191170060422) (lf 8265123242996786741326) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211023) (lf 107759119622212) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887652997286160605188) (lf 3514795) (lf 8117414162626811232298) (lf 9887652997286160605188)) (node (lf 96218744414351) (lf 9298140881439586730008) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832787605) (lf 860280996711710732) (lf 14832787605) (lf 14832787605)) (node (lf 16712130743) (lf 129755190755432) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 1134996726496591896) (lf 8707854095871248138296) (lf 1237015)) (node (lf 9076653868811560468630) (lf 138551887888428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1567305453124927516) (lf 105013293416468) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 139104664527037) (lf 107758045659144) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127663781805736280076) (lf 15033172035) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139101174472861) (lf 1008916280579457088) (lf 139101174472861) (lf 139101174472861)) (node (lf 893029) (lf 122607492595762) (lf 893029) (lf 893029)) (node (lf 3318163) (lf 846753701665669132) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 8707854076080038838292) (lf 4630618117)) (node (lf 1324114368627269638) (lf 8043483061248158040088) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 129207314800843) (lf 122605479125012) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856946281) (lf 1062958376529264710) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301985295) (lf 3441009) (lf 828760194950823986) (lf 5301985295)) (node (lf 7717969971) (lf 900822190524940316) (lf 7717969971) (lf 7717969971)) (node (lf 48934106587159) (lf 1004413776973873164) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955258445145505848) (lf 990868890009567240) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14429905047) (lf 105564055535660) (lf 1062952873400926268) (lf 14429905047)) (node (lf 16711622839) (lf 1117024657037197356) (lf 16711622839) (lf 16711622839)) (node (lf 794719) (lf 1004410480183771174) (lf 794719) (lf 794719)) (node (lf 974943) (lf 6789068428839538032652) (lf 974943) (lf 974943))) (node (node (lf 121508719730829) (lf 1117012565295038554) (lf 121508719730829) (lf 121508719730829)) (node (lf 11806208975238779568160) (lf 9298239982621621616704) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911015) (lf 101160975851576) (lf 16040911015) (lf 16040911015)) (node (lf 3326221) (lf 1098955282677694476) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355835527) (lf 3244369) (lf 8707691956389057855526) (lf 13355835527)) (node (lf 102816082649227) (lf 7600878297068635340824) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717199) (lf 105015306240008) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577896691) (lf 1098989372571549770) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956877) (lf 3219847) (lf 990889780731117618) (lf 9731956877)) (node (lf 7852236851) (lf 123155772080156) (lf 7852236851) (lf 7852236851)) (node (lf 66526963769431) (lf 1098983321835044876) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255135803) (lf 846767993437601800) (lf 8255135803) (lf 8255135803))) (node (node (lf 828750302635278484) (lf 981884785264377910) (lf 1062970465587003480) (lf 828750302635278484)) (node (lf 103916399583387) (lf 8265006136212335362102) (lf 103916399583387) (lf 103916399583387)) (node (lf 140752589668572) (lf 1004403883382341674) (lf 140752589668572) (lf 140752589668572)) (node (lf 1827007) (lf 8707610877302113878028) (lf 1827007) (lf 1827007))) (node (node (lf 86441664369572614215221262) (lf 900805697044971536) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1614019) (lf 1135024767264325718) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 1004411581171810364) (lf 7181262891) (lf 7181262891)) (node (lf 3440927) (lf 9002758786880050085908) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597722763) (lf 3277145) (lf 1098969576328986662) (lf 9597722763)) (node (lf 7315365933) (lf 1117002668952191000) (lf 7315365933) (lf 7315365933)) (node (lf 63228026216531) (lf 14965997576) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028083) (lf 120952655151192) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161240211) (lf 734172510832263184) (lf 8707709980683172020280) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 1116992771199516716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439179) (lf 882786897200971796) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419772) (lf 846777889042399240) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111123) (lf 1008911880586788928) (lf 14698111123) (lf 14698111123)) (node (lf 8389107771) (lf 105565599039546) (lf 8389107771) (lf 8389107771)) (node (lf 1876131) (lf 1098971775352168490) (lf 1876131) (lf 1876131)) (node (lf 17249050817) (lf 8117369110137863028748) (lf 17249050817) (lf 17249050817))) (node (node (lf 1318945) (lf 900819990696345616) (lf 1318945) (lf 1318945)) (node (lf 12027736550504854511682) (lf 123159664394326) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 110016824881924623630630956) (lf 1062972120223285308) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3326251) (lf 9002812830075578630164) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204363) (lf 3506491) (lf 882786896731209748) (lf 1204363)) (node (lf 15101075617) (lf 131951059927056) (lf 15101075617) (lf 15101075617)) (node (lf 13490503876) (lf 8265123247394833252438) (lf 13490503876) (lf 13490503876)) (node (lf 7449731119) (lf 1062972120760156228) (lf 7449731119) (lf 7449731119))) (node (node (lf 702640716170477700) (lf 3309923) (lf 8707746001783609655338) (lf 702640716170477700)) (node (lf 1581231) (lf 9298275989428408090648) (lf 1581231) (lf 1581231)) (node (lf 16443482309) (lf 1004403881369075724) (lf 16443482309) (lf 16443482309)) (node (lf 16577781943) (lf 134148204068959) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838675991) (lf 837759151358033948) (lf 9003074058645175894072) (lf 5838675991)) (node (lf 8120639543) (lf 15033172012) (lf 8120639543) (lf 8120639543)) (node (lf 15101305051) (lf 1062930883168428052) (lf 15101305051) (lf 15101305051)) (node (lf 9445872513900345131196) (lf 111057654333448) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103914386186389) (lf 16643981379) (lf 103914386186389) (lf 103914386186389)) (node (lf 1135012671898730652) (lf 117660629778496) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16443613413) (lf 1062954527366152242) (lf 16443613413) (lf 16443613413)) (node (lf 3383707) (lf 9002857861673805905932) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 9003074038853966594068) (lf 10000375941)) (node (lf 15503581351) (lf 864774695634173976) (lf 15503581351) (lf 15503581351)) (node (lf 1053962173398212802) (lf 122609103093823) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577380161132323242088) (lf 1098987168514957382) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892722831) (lf 3391859) (lf 7453331380370105925682) (lf 13892722831)) (node (lf 102816619585683) (lf 105563585773596) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038939215151126) (lf 105012756414476) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315284664) (lf 747678904554258440) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 48929945346057) (lf 119857706909740) (lf 1062952873401057340) (lf 48929945346057)) (node (lf 136902151184537) (lf 1117002670428586030) (lf 136902151184537) (lf 136902151184537)) (node (lf 1843423) (lf 122606687289382) (lf 1843423) (lf 1843423)) (node (lf 2105583) (lf 666609716570521612) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615939724) (lf 1135039058432458864) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11806492703664705568800) (lf 15034024032) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1108016365720617126) (lf 1004423675531460664) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3293461) (lf 1062926485121990668) (lf 3293461) (lf 3293461)))) (node (node (node (lf 891803995751956615) (lf 3162451) (lf 8117414160427787976742) (lf 891803995751956615)) (node (lf 837765199679471754) (lf 900825488791437336) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1071978770998050958) (lf 105015977410568) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880275) (lf 115455096979538) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 3441021) (lf 990889781536456754) (lf 3422724115)) (node (lf 499769) (lf 9150512887853136592924) (lf 499769) (lf 499769)) (node (lf 1549304248956297302) (lf 1004393986301149204) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16980598971) (lf 93465468026888) (lf 16980598971) (lf 16980598971))) (node (node (lf 101165808427158) (lf 12483584058) (lf 1098999263142936668) (lf 101165808427158)) (node (lf 7010609527555859234970) (lf 1080973873946427446) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 140752589668512) (lf 1004410480452206634) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658067569) (lf 6936741460621285212172) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564833) (lf 837748699420786704) (lf 1564833) (lf 1564833)) (node (lf 1613893) (lf 1080987069293920352) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 1004418178241675324) (lf 15906726059) (lf 15906726059)) (node (lf 3178789) (lf 765693306419363860) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11476787339) (lf 3490139) (lf 9002812842170206535722) (lf 11476787339)) (node (lf 1433647) (lf 119856968712216) (lf 1433647) (lf 1433647)) (node (lf 12470512451469747699730) (lf 14966128648) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980582645) (lf 129755190755416) (lf 16980582645) (lf 16980582645))) (node (node (lf 1677893651) (lf 864780748316999696) (lf 882806689014251576) (lf 1677893651)) (node (lf 101717107957911) (lf 12885426220) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 1004411578487455764) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792886373586534460) (lf 990893079265738760) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8043618171440365453450) (lf 1638563) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362575901) (lf 1080973874214862906) (lf 4362575901) (lf 4362575901)) (node (lf 1990891) (lf 860290894866645042) (lf 1990891) (lf 1990891)) (node (lf 17248952545) (lf 6936804511016068513804) (lf 17248952545) (lf 17248952545))) (node (node (lf 6509830173) (lf 900825488254566416) (lf 6509830173) (lf 6509830173)) (node (lf 118211393167559) (lf 123159932829786) (lf 118211393167559) (lf 118211393167559)) (node (lf 13429788193594314358828) (lf 891820491177246788) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3506477) (lf 7453313349478921994260) (lf 3506477) (lf 3506477)))))))
set_option maxRecDepth 524288 in
private def p40407 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1efa917c59f0e2e1a12916c83d0f83208c3e0522b8ae215cc375445f8a7e02fc22f5229875a1e0c10f83cca44f1e0c2ae52258eee1c8a911c619075602ac14343bd8ec20e941058385077948863b183baa43f0f3c1f2c59507c9487603791f6a4370f642a285430831484e3c19212a43305240a18ffaa42f0a7404080c90885485658f85f31815484e29f821f0abd484610a9151817e036a0b0c59b0b2e45420aec15d03b60582907c0f909210be61d482f8a41b1b1c41a51ad874a46b2905c03107c948261ec805701921062903c07d088148160b9816f0881480e2a1860f004e05b40fa520188d6119450b51ff904a20064738800a3fb077c0f880daa3f722443e6c8dd0f9947be096815ea3b71b6c36c8586a3ab2a9c2878b1c814f178431940a38146004405351d380fa110a8e7c6dd0a521c8a8d3c5450192469a8e4c07d0889471e370848b0a09470e4168895912e22528d6c20b077d443610a80db02b201f46dbc03f2352009a4d1c12b042e0cc40af499b8dae05ac1a648b1875e1b9c41fc6210eb11f0e29f852d0ab51e8e2a083af0dd21d623cfc04307e11e5e33f87208387199c07c82c8838307040ec81c28f2308b43c6c0630f131f84363c8d70f45048e8888123049115d609d806482473bf40178123221216242ba85a122261b1c11687e30f2222c42e991db222a1e2431e85f68f131bbc88784a12386400a363c5770ae209b48e991ad210d15d68ed91150aee15cc87e85750d8e0bac17382db200643c485980ed05960b241a88137210e473c7c3803f036204540af8215014d1b1e77e90fd005e048c88483d30b121e322bac5750ade1b1c3c4478d8fce1e5c41d83e68f133bf487e802f024644241e9858923b21e2477e9105009e00bc091910907a620fc225919a8d8f017421284168d871b7c3ac44ff8d8e1cf43614123a3f6476c88a85750ae2048c1e783d521fa44342d09113088a13dc27e910f0dde18f44d1899b08e31dcc38e4123a3f63bf48ed91150b1215d42b8812321fa1684889844309fe3e1c0208471045a09dc17580a521e206c480144718c7a15d42b891fb088611243f0878d10aa11c43cec0cd014113fe2248279045a1f843c6885523f912f68f087e2824747ec2ba8571088a048c8ed91fb1dfa0f7c2ba85710ade110c21284a7096211d427f848501fa2eec25e8047009e47ba25ec3df1dfa47544198789107e109422488350f1a1e8c8cd84bd023e019225ecefd0aea15bc6dc8dbd1b76441425e841708aa21a402d879f03ea1f0c0fb814b00c9048e8ed91151dfa475441a878d0f4620cc3c4885f07be36dc6dd91ff09ce13dc8e3910d0c92120423d800902460394212850b0a4e149428f8ac5178a2efc0ff87610aaa472444980d10f3a01843e3814aa3ff47ec2ba8571088947f6069863d08e147ee77e807d1f0e00ac043908704d601ac2c4822d0fc61e443d891f6a3f31bbc2fe51f7805647d60698092a3e71c6c30543e1879e0f828f8c5d30bf10fa61e783e8a3df105c88251ed842e056a8f5c20d02b547a61f285fd23cf20dc8f0c8c71161476e8ed85a321fa00f42c491e1045947961068217073147868f0859f222615dc2ba85711b7236f413c826d04ee3e1c84390f104c60994146835121660b64801803f036246ac04e918f23c708540af51e18b4643f401e83cf0b120f942cf911323a6168c87e803d0b12477e41d879723bb1f9c11651db8fce1e5c41d85a321fa00f41e791d48fe709543f9878923b320cc1f451d78d4204dc18951d58b120fa2424c84911aa20ca8e9c26d04f2421c03d8f86a3a3212446a87dea39f00dc135859d0459473633286e90595472e350813709a147260ff81d70aaa1f4c473888ea38f139c27b910d07aa19240708480a387127c8e147bd916a1ef28e2c1d710fa23743ea51c385d644528e0c09308d217e28dfc04107e123463e4889711a146f636e8504a37701ec04e51b58a7e157a2ffc3db236917ee2ff85630bf546e68dc8155022946e68d481f502a604528dbc5d30bf946d62f48087088546ce3738360a36315942e351af80f646b61458262a357045400f91a901b202728d4c0eb01d207d28cec4cb0d451fae8ce87eaa34f18c422f47278a8a18c423147258e4a1cec39351a580b6009a8c3c227230d1fc62a2845e8f371e6c3f851a391aa21228d0c789107d467e41f919d91aa228a432c8d50fe52106420884a8f271e4c432519b8b560fea452c78d1149159e2e485670ce921063c68840a33317f442488d511591fb646b87eca32f23543f551958b5a17228c9c20f013606ea307c131026a009a305c60f0ae2182a8c8c133025e009a8c7c129024e009a8c6c6dd02e614128c5c3a507792d6e07682c894b7023406a4a5194b629a4195831f14a129a652d8b5b063a29a252dc32906360c9c52d518984460a5c12f518781da1974164518583b6078c0df5183950a302426c8bfaa3030834095815ea2ff05bc0b98444a2fb07740f281bea2f70bf41a15177844615ec1608244a2df45c48bb916ea2f33dc416d8f9ea2ef0b8c16790c8a2eb1ac40a48a84a2e30b7c8b851738e861cec0b88362a2df45bc8b8c2e705a642ea8b7d0ad05b643e28b6d0f50c7a43da8b5cbbf08d6281a8b4c05500b207d28b3c335025605721f1c3cf07c545960178039006a3aa28b1c20b0775) (ReplayFast.packedGroup 6 0x11843a684d2a56307f4957c76d23154ab610e91b4a5571cc41a752a98f7220b2953c543090a4632297c52f25354a963b7918aa3f747ec0cb52a380fa0292950c6dd0a0d22f641788bca53f1e1c419529d843a15723e2c7cd0f894a6e109855ca5331f244165297836e157294ac52d03754a4e10c855ca523187c144528f8f2620e2946c6cf09e94a1e0f5815ea4db155437d9227918a2242910c3c10745487610c91b4a42f20ec3ed520b80fe47e604387f0a3d31e543ed51d983ae22fa8d7c62508c146ae1069286a3371894322516387fe134a886c0f90cce0b2a52dc6f90b261bea477c3db221923b62cc91d891d700fc8d548e9879e47a22b3c58d0acd239e1ed92168f2300bc3c848e58b2647e246ec1fb14b5156e29f855a91b709cc90e43e780620f9a41fc6db107d235e111926c8b630eac2d848d58a7e489a467c3a52441231e1e7920a91770f448cd48978d261af23cbc7710f2d223611291ae877f0e941df428787560a1a21ac3d308690fde1e883f687fb0f441fe42fb87520bea144c3ab05110a0e1d5828288630f4c21842f787520bda1a5c3a706950a161d5828490ff0e948b143bb874a0eea1dcc3a507710ede1d283b6906300ec1f1447f87aa11fa1fcc3d107f10fee1e883fa88f70f5423d448387aa120a23ec3d508f913ce29c84f28faf20c43eb482f906220ba410c8311041205e41888168f9720c43e541d7912e075a3e7c8970f9d208e44b887e8f73225c3dc47c9912e1f22006c82300191fa641187e88f6f208c3db47ab90461eaa3cac88d0f292226446888890f3223443c485b911a216a3dac88d0f69219e4468866917322ec45c48079176201a3fec8bb0ff919564678654901b233c406486b919e21aa44ec8dd1139231646e88da90fb237443e481b91ba206a405c8dd10151fee46e87fa913f239c44f479991ce1e62434c8e710d120664738818901f239c40748b5916a2312443c8b5110d21de45a8876910b231c4424857918e215a426c8c710991ec646387b090e7235c439485591ae215244cc8d511311e1e46a878690bf235442f473991de1ce2460c8e90e7122fe4768738914323ac39c489f91ca1ce232ac8c10ca9227645f86548adb22742b6489b913615b244cc8990ad91f76450856c8fb7227c2b641d78fb6075a3ecc7d903ad1f5e3ee81d68fa71f5c0eb47998fa6075a006c79900191e563ca800c8f1f1e3c006478b8f1600323c3c78700190d261d38348869b0e9c1a6434f874e0d3a27ac53909e912fe29d84be898714ec26144c18a761302217c3d3085d10ce1e98432885b0f4c216448187aa12022aac5370aa94a061129280a4f3082c93c5273875e49ca8dec5412379157e29f855ea4b30eb492c52358a8648d2932c22524c9496e1d7925aa5171dbc8d6520587b64812903c3db240d483e333920ea3930f6c8e447c384261f0a8e6c2272399266e1d3899aa3a70f6c8e9479f87ae1e7a8dfc3d7237d471e2a091c6a3670ebc8d9518d8a52463214ec3b30539118e2a2846284bf089412f4263844a098a130c22504c10fc61eb83f08a031504280444787b6111a220c3db088110fe1ed843e96b7089c5ad445d8a8a117222dc54508b511862a2846086230ec4188431587620c5218bc3b1062d0d9e1d7836686c30ebc1b0435f875e0d7a122c223048909961128264a31301fc8c442c5844e0b12164c227059112461ee8490882f0f6420b44d58a861352269c54309a513462a184d0861f0ec4187431387620c4a166c22705990b1e11382c68597089c1654267844a099a20cc3d9083110561ec841488230f64208441387b2104a221c3db088511161ed8444899b150c26644cf8a86133a1e6c3ad079914262a085088a0b150428245038a82140a283c5410a0d45fe1ed917e8ab314fc2ac45578a7e155a2aec53f0ab949ee1ec927aa49b089492651cb8a86472a0e1c2270385475e1d891d6a513224c3e3c8cf0f8d4a1e08781588fab1f540eb52858af61a12436c89710d9204e4678812a50701540fa5281851a01fc131527f8c02180c2c3527d80ba108293dc05d0b7a1062062c0c50182009a93cc5370ede15522adc52b0ab549de9388644a4eb1b7429487208fa320c43e852678416499a939c6df06c149c631186210b0d49be1d8812b061d233646788cc9d9b49bc766818d031e3aa2766cecd03123ada937cec71d62062c787526d85160982935c73d0e8a1c72934c5430d3a101426952678a6e1dbc2aa91c3231549961ed85e90b0d498e01f91ba86c70ebc1b1526183b2497e0f181568fef208c3fb525d8b7616dc3ac525b8dbe0d8a41fc773107d49663bb83cca4af16ac02792558b92494e03287a991521e6e44687a88b6302ac14442f58b62193417a856d04721e6c4504365875e0d92928c3af0dbe0d92927c171037d49362f4808704c9492e3ae86730df149262c785c8a48f18bc315858689c712d4271524580de09522afc77f0abd490e5038ac5011a2c22920ca6b1776136c5e147f384e61fca91fc4db09b22f8291ed23d0292050c79b523d9f0e050479f43e78b1e0f9a90ec5d500de487412a88650f5948ee76c8fdb0286421a91cc7450e761b1291bcc01181e14346035235825a13421f2c03707c948ce0ec81e302b11fce2ca85d5079e01bc01b87f29077223441d523183b2078c0af47bf911a)) (q (ReplayFast.packedGroup 6 0x1bc04a4c93868e17549224c519926351469582db1a960b6466e8c51005e4f943f3822d0b3a129469a4c939a8a34ac16d8d4b05a634c416c8cdd075e0eb41cc839b03621c5c64953e598a200bc41d93e507c634d29f2cd451a560b6466e82db27c94fb61d783ad07354fae03d825ea7d31a941a153e78b56013c1fe53e5894a352a9f1c5ab24914f8601e83e2a7bf194c073847ea7bb1d0c3a886c09a8b0ebc1d882c726de197466e82eb1a95324e6a2827919254f6e38b839aa773136c9dc53d98702233a5e6c80f10492f2e5e693d9179611a450753d988d611945044bcd94222f342338bdea7af00f49ead1df07c14c1e3329306a7a7168c8df53d18cf61a0c92353cf83ba1fc29e6c7930ad94f2e0968158a79301340188065241a0f8a8d2c1f501e646929e3c17d0dd214129e2c771278719fc36053c1817202ec01353bf8a5a4a6e3bd929a91bb2374954d2a9077d235610f88d4a77b1a7c18b53bb8ef646d29dcc11f0d1212fa9dbc81b11814ed62868c02984b137426c8c24a7672fcc2328c0e9b6f01ec1128db6a763137426b84cd14dd47ee8fd855485f70c9408e868b05f5485690a8c06a75f125428453a1a742446c3579160a7431aac358911ea72f29cc91fd23f17a54e560c6818f1e7d4e469938b310a1e2ab2993c50d0a262aa298ac5f30dfd28ee2868a3a829f08140a752e9a54a2f5426e8a6ea54b135c26c8a76a3f31a2435a40f789ba460a079c0f701e607d28e7c485099930be543851314692e2e08e811f16c52d2e10183810ec60c9c1dd4a2d875e05c40fa49a1818e1894993499f82e20d922f7d1772629130e3b585f30d9e143437d40518a5e47e4028938c869308ec14e42f5824a1a3c974882880a328b4107939723f230bc2a280bf05420a9c9a19391013602644cf89a116962e9c4ce8b2317861864105933526264e545c585ef0be209341b693a1254a300c4148825231a05cc4358801103211d4142828700a2073c0e9834905ea130c230873f0eaa473c0fa81b1231e46441a18a5105b23f6a261c3f307fe130c5fd533584c618a499a4c2f8a5e30ba9cbc52f272e30be6048a2d183b11945f84a2da3f23032512ca25185e28b42338c1c944b2894235846918352896515846514494eb631880c908c14d960929364a5a70db412692d2a75711ac5f053a9835246a29ccd36f22dd4e5e9cb9398a74f0acc83e53a5869e4e748c553a384164e86126836d0dae05ac952939f869e4e7640d8826a73347e49a1852f27194e5e8fc852f27324e5c989939b80f61ff29ccc2a127194e5e2f691f90a5e4e349cac08b054e30345c58b4b174e1fe459147fd8bbe098a3fcc61906da093413e87f90ffa2004415828703924aba8fcc2ab23f14c4e1ca9312a727082c95251f994424e4415482a30ee6082423393930bda18043208b4b17e22e9c59180ab23f22e2c130824d0e560db404580d3254a20944008819050e1cc41a5834f02d6300c9ca871705b63b8a9cac5290a8a463493a849d038147e636f839523f14e4e9c884670ee6466c5f851f982e249449c491f904c51cae126836d04fa1fe43fe880110561caa9c8c52f18111cae143872b23154e369c68a20a71f05c492d538d981211ac606538b863627ea9c4c1e525020d929abc6d726ad4e1e0848111004d4e1624284d0a6eb4dd40bb82c4a707167c3425381809a08e29bfc1eb062d4dd60e19375058d4df62f38264a6f704040fc8194a6f31b3c37d53779812144c56d53758cca14129b9c39b03794dc6159899aa6df03b4162536d826e134a9b5c12d09a54da624287450a094d5e126922326ae0d3a9b3c65d245d4d9634782f8a6c7057c0ae8111231d4d8600d81148f8b1f140c8535f8e761cfc9aec50726b707943f853598fa2065a9abc81b10054d563e387d2a3d301342d691e8a6a70e9c40c8799069a045c9a8c2b106254d3e0f28506a69b229444d534b890a472a9a4c093268f1edc41e5345914a20d29a1c20f22a14d067cc80d31e1d4cfe1098558a67b0ffc22d533b843a156299cc47509514cde3e38829077d4cd62f487f0a6671dd42ab48238efe155a27ac82302ce1b3c0eb84b709e94cc6201845ca65f04ac0ad532d843a4bf2995c2ab0c154ca64358892a64f100c230532587fe106a991c2a90c154c868c5931f832e4c763e7882ca5cb4b941f4531b8cc21a8a98cc09b24054c5e0b6816f004d4c5618382c8a62705c4928531182da042c0de530f8e7a1d14391530d812a17f43db88b2a61749d424e81bca6131a643ac53078cc21d62982c61f050d4c0e108924ea603172497fc8a50fc14bf63ba855aa5930e1c96452fb8efe157297cc5df04c14bde3bf87c2a5eb1d8c979d18b25e31bec977c8c5104d4bb60868107004d4bae126834ea5d321ac260452f8eea14ba973c10f02b94b963f4883ca5c707ac0ab52e187764a640a752dfa3220c5296ec6e90a114b6e347812509814b660958312a5af00fc04f52d58f9a1f523e8c7d111c54b4e0b586d7069d4b3e7b2827921454aae400881925560a1a8c9c20d23264b3a968c67b0e394b3e8c78158a59b07740f58158a59704ac18a52c98ec6462a963c1730a0d4b162de8416a587079406d52c1842614b42ac52bf8e2e12c295ec4bd0bf94aee106810f03754ae61f9841ca56f05f43748506a56b0ffc22e52b387fe) (q (ReplayFast.packedGroup 6 0x51a2a36c59d007a08b2a35c59d27ad51a63298480a8cf050c03254658b3e518e2ee860c91a720bc46954618ed21ad4a2fc8d3105e0efaa2ec769077d516e0c08398a8b30134a114c6da32e08da273c2b109ce16742cd8c6c89cf39bc2738d1705d6512474e54578026007c05054558baa17e2a29c019014151460c080a2a89f004ca26c01f013d512e009801f014951261d783b11a61511e1758c6c9cdf0ebc1d8936e9caf15cc2bf860c99d7013403244e7875e0ec49b7944709ce00f41e78a690b5a0ec41d68c4b009a0f9c419883d106a465c3d588a504720194924831f02761a941a18cea89cf511c01e8a690b5a4fcc1d783b107660eb417582e5058a0b1c06e801f0c8e15fc32e826719ae35d47378df909ce08b4136839b1d461c6c25744e7879e1f7c42f8899090217542eb84e71d46500472b544785620ebc1d8936f18da0bac67a544584f208b2a21c4e90865507e2d5804f283d510625e85f8a85f013ca174dff8bf237fc459543f8b5650f631e85c6a877025428891b6a8730ecc1d682aea86f018ca1ac7a90b8d50ce653826b1ab550c635885c8a85f112c1fd542d889601c421851f78f6a47da726c5d50ba635b49a68e4ca85750ac018802b194d50ae6318037188d32ce64b934d1965324e2d585c69083210421847f599261fd43da8cdca85300e40178c4aa84f06c4052542596a20c945cc4e0380de01c46ad934d1c05508e01883e9241a018aa10c031107a20d43d588a500ca0c94924541d8f560192a0cc5790c19500e1d783b107662d3e130940304bd29a65348b4f282316442ce8e14a813204c3e954078af21812628c56f0af218225a7cc5114d22d3a9f6c5c70c6a182a9edc11f23f22346468814aa42f18d42e34b838bba474a5a7cb83169d38f60278064995b15fc3424b83875e0eb46568b831b0a485c1698e2127b637326e9c13b27d135ee38b93ec970735eca0882d3170638f49f6803d280e374a71ec03d280e1c5c6e9cded1ba60fa4a048c5e970700f4a038e3d1d3a16ac643804f170550466568da527ae0ebc1d68d451aa209a49ed8d7e969f35ec5a7540f85b6366a6bdccad05b60b8c1238d7aa42f0b6c6c24dc1a42e0fa25a7cb4f075e0ecc6368cad1b3e00f46e08579282208b4136940ea823507462b4e3784da08b26e0c03d075e0ec41d982450032315ca0e822d04da5042656c3af07620ecc16382c50af6006c1224c6d875e0ec47108d311b092d3e5a78247059e3702634c06f01252d3e6568c6319022d3c6348c6c99f722942e34c69a69a00f4a108c54969f00f41e78c69084e174c67d8b4f0fba37fe3f4822c98d3501c2d58c6899f71d2c1d7875507620ecc67d85790bd6091400c825e969f0ebc1d882bb056e2d3a67dc3af076609b41308c54995b501c1d783ad283237fc71b803d07d220f43f4822d05b20b4c13c8cfb1ba634d4656542184da4f52a0ec0310fce20ec90f54198b56013c01794191c3650743ef87e70fc246843cd88a5283f22ec03184690b8d50761d783ad045a0b641698cf51b9a0e6413c81b1194d50664639409805e16ac02783b3075a20f441a87ab114a018c2e380cd0c6a0aba9a6c3af076637262f4808704cd2e0e46383b1075a20f441a87ab114a01942e4813b06561a941a18dc894d329a41f58c5114d2168c1d983b10ade09141d7857300360b345c18e851c670b6c6c94e2d85b6315a683c64b1a034d342e44b83a80e2e0a63ad2ff0b8d316e2ea889897071d0c3a886bd03da134c62d8c751c662e0c71e4c758e86077c5dd8bc31a02135c250855d177d316e3a187510d7a321c63d8b838d562f0a534cc512832314463a8b8314d103de2598bf701ee29f2534c24718f61d0c1d88751075a1b1462d86b114d131d65c18c749853175c2184b8398a230a45c14d0183be07b40ac8743096a29ac26c8143177e341c249855c9853501c0f683af0eaa07c43a181df07621d441d98461236a50243cf91bf07e205648fe800f0022004c12285790af6110c166940d1a02091c36284b3185238b2259c4b32306135c26d8a80a83713a456a4c2981a6112c50b4b838ea23144a0381ed09a60ec45b183ad173e506453e8b830642091c6dc4b838ea23144a0381ed09a6506453e8b83028e05243a88c51280e07b42698a7d075e1d0c1d88c2917f61af433c82c6a833501c0f681df02b2505e211879e97071d44628940703da134c53e8147028605243a88c51280e07b42698a7d07622d8c1d78b830e8630a45fd86bd094a0acc6724c2987621d44628940703da134c5b183ad173e1d0c0ef876905f613744078bf7104a156c3e183bb17fa0e1c56948458f262112515c4d91851289e26d84dd144d28a651489d309b228aaa0ac7890459495e2c686ab24ad504e29e80b703ad27164e28323138d504612f8d50a81f09846a84d8d8b363a72680cd0105b23632a06cc8d05b2326aa05c74b03ce126424f8504a813108ca03c3b1076650162de805d0489500e2bc8019048950062ee91c8a7ff006404f51c18fbe1f9c3f191a30f6a47848e08430a7fb01c43f387b501294fee2d583f6a7f313dc8e453f780ea175c21953f58e320e7a9f9c3af076203e433382cca7e3177430253ef8dda18129f2cbb5064a2d626a5c3af07664faa6a2c3af07664be269ac1b1073134c632e82c69a570ebc1d6839899bb) (ReplayFast.packedGroup 6 0x54245178e68aa13142c23a84a6aa0f370c728849b1cd213a429f85411cfa2b962a48bfe95c714fc2a08ae309ae2b92a7ec2eb1a3528be1ee920f145d53c62a185410a8a110421f801f0afe12423d9c7b30f7a04126e1c5410a8a370c9038ccea9df150c2a28e7d082253baa4ec4a30e3d370e05a8a371a3652f46e18df11d3609e43a48741021e541c2518e8f0e461bd40c78aac9b8702d451b8d1b021e28dc68d94bd1d3609e42cb94d71ae21754a4e87ad0f6e2194459947b0bfa0d146e154d78a82151404385e9088d527601a94bd1d3609e463480d318fd370e376839d0782370c17182cf1d42367454ac0ed151719741654a3781fa246605a878f83de07840ac40b5816a1bb43c794db0a7e150429981811232127c25184951c32346c734803b1062038491649cf8a7e151451b40b5939e1d4c3a0853f0c8a02d45408a4d88ca2a0a05ac54514f502c605880b50f0d273e543878f0e2a273a51bca8b09ae2a324e7d4db12331d0429f874f1cfa1af4259478f8f1e273c747853f29ae2a6a3c7ce8f12321e3c1c58df08f1f3a3c29f8541139e28dca78949d0f1e3a6c52681b11a3609b416c8d7106a23672526c279199d1e3e747853f0a82273c51b94f10f1e52741c883690cd60c642f68a4d152a2994367876307722a3e97786f6949b535c747478f9d1e14fc2a089cf146e53c475094fd1a36541c0d88ccf05b636743c7826b1ae20f04523c35107351e3e747878f123314fc48c850d149124662a08a468f1f53f468d8e8f0a7e15044e78a372a0e06c46678ea10302536c2a28a9712322a3c08582db006a3674a7d8e6908f213a47288a4d059615ec2bf844700d60064043921b1ae238d41358cdd07ea1e3a526ce8f139e3a8416d8d9d29fa346c29f8541146e541c0d88ccf06a229341358d70aa0f3a84a7bc2e71be1273ea7b89cf2a0b346ca7ec2eb1d4153ee2a18541298953dea6d867f29f9273ea6d94fb139d53ce00f801b01da486c6ce857928d2111c2748e50939f53cc75089cf199e00fc08a80ed145f0b6c6ce49cfa9e253dca798e8f0a7e28bc4e7850f14920b6c046826b1b3a54144e849cf8a82291c16d808d04d636744e795059ae20a9ca814a2f945e0b6c1358d9d1ae20f04a81c351073154062878a7ea9ff0c5c1a154f3a9fe3674a7b82db1d4206c466794db0a7e1c5c74d8279149219fca798a4aa9ff53dc1ca87410e9e03b4165865d0d7a536ca7ec53f096639f2a7bd4f70e921d0439094db29f739f424e84a51cd2386425a8e350a8a150ca7cd27b1a864f2463f54f79be23a3c0f081e91a3606f40c68a34a9e353c475082e31b8553d62868a86946f28dca7a8a950a262a5aa7ac50f0a222a6aa79c4d71cf953c66e194db03de150c3a7854505c20b3c68d8d9d230e39f424e831524f639a4a77c4b51c6953b605b9304a9d7150c2a08bf50a1a2ff2916d22d020921ce4398834a9d3282c5e98467178d536ea6d82ab29c5539ea5e8644a9cb06cc05154e38a8628642a1854529c2119c5f454e18a7e150c5fb54db8a7e150c5fb94db0a861514a6fc46517d153763d887a4a9b7150c5fc54d983e6078406d478f8f621e3a9dbc6d7276e4dc2a6bc5491cf953563b683b8a9a70e1496254d184161dbc367850d07024f64a67d2ef0df15336a0a8068a47f1a9429f854309ba48fa8cacccf0b1e330c8ca94cd07d220f441a88a50f56333c2a185451892533c93d94c11961533e6248ccf0a7e150c2a28c950b5a01342e3806500c6137426d8469182553360188c48a32b465466754cb81de12428cac3cf232a22a441d83e7189153262e286350c0d531e16c8c9ca98b0f7490754c387820d0aa60c835114a20f43d588332342507aa5fccb124f63252a5ec5410a8a52ee2ee843ea32b163c2a1854527c632c493d919519294bce374817d06c94b163b186cf25e528ee02e92c4946f28dc51d8a38a9731de436246c38ee61b0aa5bc33506294b0e9a285c6945307649614a27944e28a2a5ac21d277552ce1518262a7df18d49f754b184d64912a21c071288552be40d834ca95b09ac77054ab85b60bac76154a98fbe08b2a53d1c104f2165c11651dd8f6a47728e0c0710ba64702a52c2cb294715fc13254a18ef21af4a4fc74d0c8952761e0839aa9371aac26f54998bbe1832a4bc5df0c11525614587fca927164411654918bba110aa47c5e90889523697f822c812f034c04b548b80e2024a072c3d501ca01b43c3548982e61422a43c5d3290b18f42fc54838b5a013411b548186a20b2aa3fc395059551f62d5804f07f550be2d5942e908b120442288baa8f717541399244a8f31b7c38f54778b5a4e02a3ac5ab0b9151be3f6878aa7eb0bf416452e5810a021c1b24411884a10428ccc0710ba646642184cc5806a00bc7594cb999360b4c6508ce5198a4b9424e8cb8a5cb167401e92e527ea51a4a06d28f07d14fd61698ca11af633442ce803d09d238dc6594d1d8fda1f82672c3af075a06d49fa4ce189ce338467282d305b233ba672cce505ca35fa670c4e7281a51d42738ce11af634726cfc7690776354646986b49a3b51bc67282eb1b4933866a58ce11a3a0b646cf4ce18b3a00f41f4883d0fd23544670826d28d9354616c8d5104da51aaa3ac4e71b0a0b6467a5473a59251c63cc8824a64307f4990546f85b60b64691546981ce)))) (q (q (ReplayFast.packedGroup 6 0x2aa444c8c030a7e150c2a284291836305428784d915be043c4e74ccf8a861504a654aa98a8615042b586472886532c7394a2b806e163c1f48839116a129c2c785430a820f7490780ef0922191c2bf85730cea1bb437782db2992368a48cc3e5016a392c74a80710b1a22b448c8a2b1c260fa441a88a51cf21aac9244a2b816a3a542c687410e9e126c73286bd1cf21aac45683d30a7e150c2a08545146e12d4718927b1a8231e402685c9114622a43c3879b08f228ac0324a378a862fea48cc02b18f122b62a185450b5a16ac6a0927b1c61213e38b8dea8f27177c30343e5811602d40f081e91232345468281bb00e20f94690884f115a126467c858f006e0fa4419883d0f6e02540c7879319e522b668a808b03c207a40dd8d0b09d214fc2a08aa9165e063c9938cf30e2e2cc2427c9191a0a345404581e103d206ec1f28d21109e1c5c99183a2909f09d467947f789d251a23c9c71710be468c1d087931a1613a4a2194690bae339c1a88ce28f271c5c2cf87490a8607a42a083dd241e126432d836719f248bc11285df0b1e00dc1f486a50b0e181c41a85a70c6a22942e243e580e202d42c585d307ca342c24c8cf9006e0fa4419883d106e468c3db91e1199d0f962e983d3016a13a4a218851109e468c3fb8793106622b4a3483e519ce33e42d18a3719c609e42c591b70dda1bd46798c2d86a20e8251bc65d016a162c3a0874f04e651ec8db83450dda1bd467982c70d0a0e7419986c4923302d4252849d123228dc0378c2d1cf239947258e1307aa175c2c7803707d220cc41e886510be354c54a8d9901ce194c23f800d113212d402385a7243638c2616c0b5094a127448c8a371ae230b47034d718bae30b470584e92886214442787f70f2651a46c48a951aa70d14a584c2d8b1e00dc1f4826b1859346e07682ca946f1d240f48d5f1ac635946b5858f006e13a41f48833107a20d441b91a310be1edc45291e1288651a468d85651aa635cc32e80ed05960d9491786a52491246624e84a50e8214fc2a1874f0a82246451b8d711c1e382c7038e1309d2174c5fa8bff2886136426b884f14fe300c3c986c5067251a48c38d889ae302d41e783e504f230b268dc0710ba6333e219827900e250ea51bc0b50e8214fc2a1874f0a8239547488e831cda387c274858f006e2fd45ff83e909b2135c4198a7f1806217c362833928d2461c6d149198b3e02d448c84a5093a28dc04581e103d215040df8ccf1c16381c7098dd109d2063c5544ccf806a31fe2c883e9185b00d4596c59123bd2b8e6ed82d31a7636cc6c782fd230d28de01a85910a86151413a8ae31ba237ac6f28ddf1bb613a41f48833232e468c42f944328d215942b58d83090211ec8c38009096a0bbc6eb927b047234ca48cc717293102d648c80b5199e28dc13a826b04f237c46b88e9b15c71c5c2cf9498946f31fca358e18945f1974a4040b59cfa246405a8e8f094628da05ac919016a04ec2a08545185a20cc42f8a2f15c62cb424e803f1cd212d471a94f302292cb62858c7f0a86150468d84a907ba483c16c8d9c95c702d451784d9185a20e444381810a2e147457189190a8212740d88e691be213a437a8e5128023a6a517cc2d1066217c8d18919016a04ec2a08a37093a00fc7348a2f022a06c459694011ca213a423e847b001615ac2194a2f9232127473480dd01da28ba596ce9b0a161d243a085431be21c8c37a8277165930b663f8e19185a0f8a51bcd1b146e02d263fc919016a129473e8ae39a3628de0a18c7e8b675374031405380a616cc1fd4a2f9b3a194c23f4919923202d429f85431cfa136c26e8bf6923302d409d87410a7e150c3a78e7d0d7a460a05acdc31ca228bc2e989191c322b8c74794191cd213a400180b51d421924240800b000a10cc424921e816b50647348ae31d1e370c72884e912323864517800328d2367451b8d1b016a461a001c5d310c61e4c42688390866000c90f40b5816a07bc0f0833502bd50662a1854107ba483c6ce941905b2346aa0cc5430a820f749078d9d093a0b6c7504ae395c639a424b94191a352b8e6e18e5115c620cc51789191c3216542e983d329b628dc68d84a31d42192444c85a729dd50662a1854107ba483c24a8d9d05ba3a82616c03118fd2b8e51789191c3216541f0491995c639a4a868ea1145e17b46e18e5129b61d243a0853f0e9e150473e86bd12321284747871d09d21bbc61684d718552b8e05a81ef03c2126c0ac47dda83a1f72517c0b503de07845178ae32a163862571ce7d016a07bc0f08159145e536c2a18545093a39a425a94f91c6928be5718ccf1d3614fc2a08ea1145e3a3ca8281b30a661c6ca7b53398ade5062571ce9b29fa543470c80372a123a3c2a1854115c639a41ee920f093a367468d80df0316541c0824ae3816a542404581e92576543470c80371b86394474794db03de150c3a7854509d24ce473e84b51c6a49ec1f1883310be51a46ce91870cba0c5419c922f15c6063c6f8550d816a07bc0f0950b894a0562a84c4a31231541e3de883907c553f65178e8f12323a846e18e5100e2536c3a0874f0a82128424b8e191cd239f435e80370b320fa441994fd08f2541c2128bdaaa0f14fc2a084d717fd53f62a2854329b612d471a927b1a86370c72883d30f0e013463f4a2f9d42150c2a094fd2a0e) (q (ReplayFast.packedGroup 6 0x16446ce83e519220aec2b885a319f20f3c01e83e9106620f48cb88990fd21934671949304ee33cc4468cdf00f60994131827f06a2339c15b82348c9b164471b44478a82151403e84468c77174c2ea8d0529ae338a15dc0b50b220f9464885430a82309c68583dd241e196c24a84990922339c68a8cf90026007c68883e1106a215415d80cd0c7a152423942bb8b2234541f088331b3a0f3c44c86510c9a20d44528839110e30dc2a181e103d214d404e8181037a510c2e3924905760b3c31b863b0be61a94676889f0a3a1a141e0882509ae0e548d68b78a88716449eb4c278bda0f9464880b50ea61d0429f8541288633e424f8d152962341427486450c7a532461354cb8a7e15045ff94c98a923442a58c5410a8a481aa54d2071a0952161a88cf2a88716446ce803d07d220d4452943ca877150c2a086490c96342ca628ce6a83b355c1f04cb790660f8264ccc9929ae32daa0cc5d311314f568ca84a11955316e2c58c5aa68b0b241b3532780f60292922c32723bf052c94c83ba9d4339542748e6c9d370aac3034e7d8546181a593c467164d357e2d685ab1aa5355e9a29248965b1bbc33a48e9965a49221f2c3e5016a355c4748d5f1a4238d473e94f11cd938d62a185450b5a16ac71a4e7d8a8215142c894d71be23a6c73e85cf087d3a6ea6b8df1006a1644a544e8f803e045273ec3d510ca226492286530c920d146d18a951d4d389e02687909ae706fc08a4d5f87ca355c47480b50baa535c6f88591290a00d42c88e8e91d30f94a6b8d5719c6535c01a8df11ae602d473e88e91ad6389c2c887530e82191431e8d5f0bf63a3e45987e92889357e29f85410a22144c61348e9816a1644a6b853f0a82151421f85330b9e128437688e91abd389e01a85910a8215147134e7d806a16442a085450302389e71387e70fc61ed48f0809500d6111c2e794849cd31d4c0f98e51855e091c14e4e27806a1644a224df184f209ac6b94d57a97a0f92680c65d0d8a48ba637c0ed0229014e2258052965b4d141f443e587ca34046ab8e2718de39442508b2d0ba637c405a858b092e51141e987df0fce20ec1f48e0b1c4a12e432488989ca30f942518d0098df37c405a849729261f9c41d84a118dd39060c08532944b1ac45124b2d965a00ac6424b2d816a2cb405a84a11c3e163c1f44e359c7649ec6a44e279aae0f946808e271c6a09d46fb4e35836a128c1358d731d4e38d41e0839906a20b6c6d14e359b8e0b8c7534e279aae022c05a875303e61d0429f81e10a8a18f43228bef180e119c06d8a1e9be312847134d579a020f942508df11c4e128c13a826b1c6a02d42c883e9106a22946ab8dfd036a1c6c91085b327c649242d689ce9aaf02d46ab8e411c8706d438d92209c8320d445285430a8a39049f18dd724f634cc2d692489c831aac6f24d579aae0b8c6d54d57836a1c6c1d082e305b6355c1a88d7c9c6b128413a8dd1036a1c6c2518e2505c60e8c1e08dae9be30f946f88d009c4f00dc0158c669c33177c1324df1894600d405a8591094237c49ea8e249be300d405a859127aa37c425082db1b1138062eb88989be3128c25080b50b2200d411687e7107637c41f48e2505c636ba6f8c591006a08b43f3883b29f6091c6f88c6f9c86381c63783d507cd37c62c88035045a1f9c41d87df232e53ec1e983e91c4a382c25c8c671a6e192444c94770bae0bbc6af936f06a20b9c6e84dc384161dbc1df91c324f1340604581f303de14fc0f08c4f1a22056406d80d31396538c26c8a1c98771aac68044118d5634421f2c08b03c207a41f284111a2a06ec61d4d9d8a8615142d685ab19be49ec67f4c3b9a4e02d43a0853f0e9e344435e86ab1b3a306e56d850f18112466566850f17c1152e2a0854508962f22208c3e5123210442a58c1b09361d043a786bd187614fc2a18d9d23063024087850f15b536762a08c029877150473084e91805306e48c83e50822152c24d80b518361aac73084e9011607cc0f0854118ee036c0698a1a983714fc2a08e891ce613a45ff85430a82135c5fa45b38b661ab43558dbc8b673a243588dca8a9702d472d85b30a961aac72345b38e821d3c35e454b8a96391a2a6c53f0a8615045ed8be117aa4a94287810f1599152e29f8549181113be2a185450b5a16ac69d927b1c4d11e623c83f50f0d12e62a185450b5a16ac228cd3724f63802214c5b30121104648c83e5082210a4703444f8a7e150c29a85410a8a113a214c0b51c4a383c355807107a630ec3a787410d7a14fc2a185350a821514633802b085234dc93d8e010842113e5e78be117b62f54228844f0a9a152c27784ed097612e48ec44299c1e3894355858d0a8615042d6804d0b92228c8cb878728ee129c1ee920f056a3622208c74f07ca1d0435e8919016a163c01b83e91066468420884290d56306c63b8d71809a034ca114c1b816a354c723942f18ed10a601b858f07d220d44528c1b0851354e2a185451a7e49ec7174411816a10442d685ab139d104605a8e89006e163c1f48835114a20f43d5874f0e821af421484a7199e15ec20883f3083648fc71e8c8a8823150c2a284111c81306e2d685ab139e129c2a185410a8a0f749078adf945649ec554c2db1b1528ae16d8d2c939f150c2a28d4f24f63902214c0370b1e0f3c2a08a2b1cb63a241f488332346) (ReplayFast.packedGroup 6 0xf9415d823505a6219a240c5ad0b5613bc61082cf0ffe357c2b085430a8a49ec16c82db05a60f9415d8481139e375c11a8e350362128c45684a509721084515923f0a9a19fc9104a2b805e0fa441e93d70f5609b40348d61019a498a277cd5f0b5616b40f7874103c21d3c27787ff02be1b148ba44ef8b5616b465884ef0ad30bac4e744ef9962197417285ad0b5653ec5bc8cb101c2357c0a1802d0ad2169c2a18545145649ec90d8adf09de34cc023801b0f4208d43c382cb00de0d4469444ef8b5a16aca7d8b7901c2357c0a1802d0ad2169c2a1854524f6486c56f8d33008e006c3d0878705960d446948075296213ba658c5ab0b5a15842d383e50576120411a8e35005e32c44e7918705fa34e466f87e7045a09dc4334cdf8ad220ec1f384a5097132c62d685ab0b4e0b9c54b4c218a8615146104c6b8cfe0e8a61dcdd724f634ca61bc7530e821912615c83723c217d2610cd8b24f634b25bcc5430a8a34f493d8e2a95bf486c02380649553150c2a28c6b24f6314a54bc2bb07ca08d417187ff10ce28ae1238d3890cf00fc2a1854524f6486c6998019284d1ffe2a185451b6249ec69747dd800a10443e4c9cf0a86151456f4481800a104405a85ad0b56273c51580b50a86151493d85ab155108d62a18545297d00161f280b50a86151400285ad0b5652fc05a80050b5a10442d589cf0b4e0aec3a0874f007e08d424081b10d7a1ffc69c921b0de7006405244818e9207a41b2936f05fa1f2211ac0b50b5a16ac4e785df0fba01ec13283510f91001605a8591057603b4a7d841107ca1d243a085410de6336c739803f2802396c54b8d4f16f204540d881b31d2a1c8427480050bbe4e6c13f848116b60bbc11a919711464fb2240c5731cf900166fe94fb1ce60f543a481e91af20d942eb82690596191c44c87db0fbe219c116800509012de62a094011cb653ec73983d50b2204ec645802f009a01943d09197046e51dc13f82ef16b64e6c3238e011af12a5e2a094011cb653ec73983d5007e02d42c880ed0e9207a411782fd0fba273c5ad936f1af20d9432385d70362226408a8c8b0f4204ec0178e3c8de7091c37947ff85760bf45ad857326de15142a1927b29f61d2429f81e90a822a5c1b287ff0362505c253871b0a651ffe1f280b5189232c401794c302761ffa54bc2bb05fa4dbc2a2854324f603b41f280b503c207a41a887dd27aa46546558cb1037e010c08a813b152e00bc3ffd25719851f7617e8b5b0afe2232379c2bb07ca02d4379813b0ffe1f742ef939b00f609fc13283510f922a5c017804d00ca08dc598d1970f412a5e1738c608fbb1504a0080b50b2253ec3ee8d3d1a7634a469f83d50c92175c61d47dd8a82500409d80b50b2253ec54b86ab1ad2391c7308c7707a6175c324802f009a1f7254bc0b50b92229c45a83350e9207a45ad936f0c8e0d940d886750dda48823ffc591192a330c62486ab16f11bce37982bb166210443ff8a96966310441f280b50e8214fc2a1874f0d7a330c3559182952f03b43a4874103d200fc08a81b303620d943908e5705951ffe15d80ed07ca07840f485df2736098413193d506a200446b946f3857603b41f2875303e60a7412594d70de6325401f811503621f261738d328de709fc05a859108221d043a786f30d561af42e488a3232e08d4177829f06851bce15d84110bda0f9466180ed29f60c643a48741007e04540d981b10e421f246f286f31cf11f26723853f0a8615041738deb1bbe13a45988c2118562a5c13e811f040a052c3e487fe979301342e487eb046d2b8e03d82628a97177c4464411857602d43a0874f0822152c2518ae31b7e0b3c16f8d991a0237aa571c4a50946384c01e859107d220cc8cb8bc9094622b43a481e91bd60b4c6cc8a95230e0d9417782fd0bbe01ec1318c371a81152e15d83e527aa3322208c0b50b220aec1f28541082215b4a008cdf0a9613bc703803d07d220cc41e8835232e1fa44528cf91b662f245718ddb05a608b46c78269230e358c17785df00f630dc1314cf989de164416782df0b92363c6ed86a526cd337e05a8591093a1d043a78e0b007a0fa4419919719be1b146da82cf05be36449b38dde99bf02d45e4849d0e9207a46ef82d31b222a548c3836505de0bf42ef807b1a7a098c2d68c3784fe08d25e4c717036248825bcc02f009a49522a5c4e9082202d42c8853f0a8615042a2842517b22f242a58413008e15247078c7708ce508a2a5c4e90a92152c717464d8f56211a2b6d1951955104625282bb87ca02d464882bb1a4210442c8864d19f200f41f48835114a20f43f4859f1b3a15b43238b7919c6492411686a504d248bc679464d8a825004682849f0c9a3452328c5a1237d15b62a094011a0a0f4c2c88d9d106620d444c88a50bae2de467144119a4e50ec2a083e519220aec69094011a0a0f4c05a85911b3a104467c85a10082194444d856d114a22d468886ab0b8a19d4613c6350dda182a5bcc5911b3a177c90b86088ca315041f28c9105763484a008d050b9e175c671807b04c6182431dc2a501411046a1d8541280234141e985911b3a00f41f488331132173c2eb8ce300f6099416d82e7290a339a15dc3e5192215042a294a9057602d42c8863b1b3a349ca1d83d31136229431e84110b89193624c8d0b09d2532a15dc63b016a))) (q (ReplayFast.packedGroup 6 0x36760fe92c890ff1dbc43f4d438a8246321f3c3e71a85362e11382251af30e6c6b9c3a302e20d9a6b0c58f118d2e065c384671701357e02092a29a9f01bc6a4c5d504a516662cc83e89a7f13dc2224d3d8d424db269cc5271a7134ee34582f89a73121469bc1730a0934ce0f181db037534be02b81f49a5b090418a4d2985ca0b4c7f845b1876e47fc2d84d01841e02ec0fa4cf999f20b6c16c902699f33fb417590d099bf337c87282eb1fe5337e16d82d9207932e665c8ca6996307a40f38c95a60e0b2a62cc545017e07d2629c2030295310611183d90b7a476a61dc50f0aa9270e0fe82070406270a61cc6a509662fdc26e8a7c87eb135c1fa4c37910a218a610c2b305d92f56314858697a71d1c3f84bc780f609925bcc73f0e8e1c7256fc7710d791f7610883cc88f3059c23c465383fe065223cc1ff032d0fd63b391f887a308d41e881e103d215042a283f50932194c3ee8cc31cc20f9401980fd093e06ec73c818b11d2506c72394d7088252f46b4806b1d0609cc04a8ad515a211e43d647dd87ea12643ee8adf093e399256fc235096a08d41fa87dd093e53842a1854517d21d4c3a0844b08ca392ca738bf88fbb08d432983f50a7e150c0f081e90a161f7425a84a5037623a45fb8a2b8a86150448cc50f17e923a62a18ad28fbb142c32983f5093207840f48cbd07ca03f40dd80fd031607bc0f081590fba31ca329c3f5046a4f4c223c3f308450fd611a83d1090224642c783f507ca0aec208849d11d228ac6618e831cc2365c01e86531b82173c2e984471c8d28ae47483f50576127448c8a2b046a163c01e83e9106620f442f87ab1c7a31cc62c84b527bd28ae2c78235145648fc9f18a6d915220ec1f048e987ea0aec20883e512320f9c8c38a9505fa29b456f858f0902327c01e86b111d12b7e11a891907ea104415d8a9507ce461c17e849d14da163c24094b115be36d46e38db3007a12d42e983e9106646848d183fd000e10cc27484a31b7d2b7e48c83f5057610441f3918705fa2a5453686b10b1e1204a0e4a6d8b1e3a0c6de803d07d220f43f4822d05be09b46f28a3786a235a2279c465161510ae2a1854107ef196c24843f581fa0fd41fb850b0952150c2a083dd241e10ac25dc2d91b2d10ae2a0854307ba483c0a182d918b10fde1fa83f7092a39e40a18c7887ef0fd407e81e103de056411a83f3084224642c7803b07d220d4452883d0f5620cc8d0853f0a8610ac0a18c73096a0fdc5e9442ba34200ec2c78235283e31da1fbc3f309021d3c9d884d90b8a11941fb43f581fa07840f78159046a0fcc21089190b1e00ec1f4883d0f561f0441983e70e8214fc2a1874f0a8215145378a7114da29cc1fa8a3715be10ac06e80e101be39846c892a50cba4fd4362442b87ea0f4408280b10f0e07fc0b3842b09762a5c63b44bb8a6a12ec25a8c41238a13ca56fc0fd03c207bc0ac853f14e61514536803b07d220f43d5849518f22a5e2338060946f03f42a185410a16143c25481050cb603742484919846a0fcc0f7853f0a8607842a08e0f123203f4633842102b2050c5378a7114e612d49528e0b0cfe125453c850d1c2528ae95c82349233383c11a83f30576127470584b50946384c210853f0a8615245e948ad8cba1a123ffc35106251f262cf85df10cd15a68fc8869119115362cf922f0e2e15fc30344b986a2113e03d828b04bd0f9e69f823509720f9c69b844f0a8615141f282bb192a126ca588d3d1a7612d42258bc687cf12e411a84810e821d3c2c7803d0ad20aec3e48d3d092e12746a086bd07ce15323e4c4b507d220cc8d087c88ad300f411a858f07d220cc8d084810ad21f261fe804f18a515a611a85430a8212d469e83dd241e0b6469644b9846a0fcc20d82350e821d3c25c85691a8112e63e48d3b097208d22b4c49f0d7a0f9c2498569146d1f2611a83d107e61204a6b8d29296232541f287c9297a35242c585d50836127c2498d4f1a7a038425a8649279a11fa3e4d4b1192a0f9407e8d410a7e07840f494b1192a06ec0c587c88fbb050c51a47c98a922b5a227c0fd0e8214fc2a181e103d21d3c2a087c91a82113c69d94b1192a06ec0c58ac715962b2426b850d12322b3c33f86bc8f9308d43a085430e9e127c35e83e717aa124c2b4c4b51a79113e11a8c3901fa150c0f081e91a82113c6a78569093232540dd8d3d031612d4563444f8e821d3c33586ab0d7a113a2b4d4b11a76127c6a084b98a7e1514225854917d90f9e6a786ab1a7d08d62a185410ad20aec11a8b7907ba483c24e87c8846b15a415d83e7139e08d469c82e7097215ec54b423587ce273c2b485430a8a49ec11a82e30fba1ffa11ac3e7139e19241ea856907ca08d42c884811a9228ac44c88a3115928ae2e785d3088e34ea1f3c3d50ad20aec1f384a508a10f9e2b48aa90b2212042a1854507ce104441a88a5115a49eca1e8e3a915b1644240943d1a9111462a1854508a115a66a985430a8a0b843ff856905ca30ea2b4c56905b2308412385910902197445685c70b921a94917863d1a9122b65548143005e0b6461094fb16f203841e088a90f7e1e6c0828069030203341cc83a306a21c5c61b8e6890cf1c5c30344ef83624b5a25cc2db05c630843ff82fd16b512062d685ab155216ac2d684ef18420b642d385ad0b56120469c84ef1842) (q (ReplayFast.packedGroup 6 0x14ca60ecc1d1819542e2da950a8f1722943c545838592160c8c74811902234ea40bc3a70d160c7c1598739102e2084ae4cd3b2b8f07341a654af8a4a1c725c8c46717214ffe46993fea3bf136c8ef4811a95e2042ae2c52b0e41560e1ba837715851f063e088aa8fa30e343e8419b8202066aabad575175153e60b3931ea7b714ac9ed92d124e1253e4a79582a5073fe416c90aca2971d543a9914b25060912a6dc5210e392816a6d8a050656271aa6dc3270652274a9c5d38b29b628129c5c329271527eea7c91b493eb11ac5d249c593f62714196832513e927ee50289d3064227eaa1dc1f9020250eaa0ad41500c92f563a68bd50045289e09d8a26ab8703bc25355c1a21a2a5425455bf8806017a968c7470e7e4b42a9ec7470e9a54f2adec76d077556ee1598b66ab731da41dd55b78a1e2e82adac5b5083156ce8cb9476ab63197416455af817e1172ad6c7670ed22ec2a26c769289956ae3448b4aaa4b29641918a66a7cb54949f2514b80b25612518c20b03fe081451850cba2960b6c86542678bc6099aaacc1012ab156a669e92e8aab31dacaac559f8ade567aaa7c01d0032003c120919100bd4e5e4058826a5d34ba49cb5549aa9e552255dc36b06fe0e0455d55a794ca07e456051df823e477aaa6c65d2a9956962cb94ccab470ca45b0419b86fe55bc98e819aab2f03b4acb55a1974a2e8c2328b9cab3f15c43195597ab2e4f02acec68316f1566e2ca9422a5870e04961559983fa0dfcab7931d03214c7e0fe837f263e55baacbc583059156163aa87470ea61cfcac255958bc2110aac9c07900ee07d2ac8c0410139563e07a83530589563602b8414ab17178c131558985664d92ac3c08303e9561692e8244ab07463c8d55581833a0292abfc2cb062d55f61ee83d7094d1bce00786f2aa9b553425647d18d9e14440b387d0aaf7076c18955798bc60982abbc86d105955d62888ba0aaa3149caa85573864a1374102876705ba0df4414887e85bb047434582dcaae304ac19a91e2aadf07f41bf83baaadb15ec2bf8632a9cf04041bf81f9077620a441687c70f9e539a3e8c1950fa2492aab5c525238d2a861bf836b154155a6342916ea36f0d848db83629aa305e41314b4b865a2d2c3398d50aacf121c268556583c646f2ab1c4cd09321082ab0c03f0229557e2ec8606aabb088c1138310aab7178c571555983f2155444988910f8e1f34a73d4e70295555e2ec86088f1b00bc3c68dc097ab0ffcaa340238c5a2f5200bc01700460292aaac32723bd554e1c68aa2aaa3122c69b51df840604041bf91deaa9f0f741ec84ccaa9b089c1ee86670b0d244648789110b0d251e4a289470b0d552e0d180a4aa93183c2695547890e1332aa2c4872395550e10c855eaa83032c0fa49d583fe2752a9fc07f04c554f628481e309a91f5640d87d4aa5719cca9553db8d064f6aa9dc529258d234646886b4aa730d4413053b78a724edaa9bcb4708ce2d0aa9ac21f0abd54ce09b8316aa63049425f552f8e7e1d3435e53b787524edaa96c04f27ce19363268062aa571bdc39786b4aa530e4c165552783b21412a92c32d06422dcaa91c20f18b1548628983872385547e29584b0aa3b078c18b551b823a34eaa8cc6c70f15545e08e951582021f12a89c68909811f160fc87c50295544609a8244a7c7013c9f18c92aa1f1d543a9874d062e54361ad81f4a99b00bca66550b87fe18ca9aad355029554260178dc1009e1e32a83c1370629541616d8f7898db31b43ef54fd872a1c8aa7cc1db09a550fea1f8b2aa9ef3f3c16c904ca9e740bc16c90d8a88b03d4a2254f183fa0e1c467487d90fa209a8eec03523ba31a2a77ced105b23bca9acc16726b24de276ac2d91da952aea558ed305b23bd20a8c1511d9d47468e88432833306640e2819a9de300e4116415185b23bc20a6c151038e0532a73c1cd0329538616d8f7aa9bb29ac5c7832d1785536e18f89f4a9971da4970c20325c153262f98ba8a98717cc5e254bf981a135c5fc54b782fa0d9aa54d20d00d1521e2d69483290b1fac2e342fb8ed2080c17d544d8776234c35b53db8e8e1cfc9ed544586a60b2a16ec7c71026233469d814b05ba1ad2a21c7a100c54ffe3ae86730d694766345811d23b1292600793fe948b292426b8a44a87f137426d8b289657292c59984d916554f3601f93cc979b01e40d080a485f70bec5e683baa87b06dc258543b829607340c85413836e028a9fad1a902294fb629880a2a38749e48e1887ea7c71ea403153db8a561c729eac04f28454f360d8944d02294ec60798490a6db08ec18a5367847636c298ad20d118d4b2641d8d60a58719cc19490f885330a6431952b980f60282952cb2515f60dc457f529785fe495e07882c8a4ab0d944cf8179014949265988062a47f083c0dc520fa5860fa28e2c00b012946de041826291db0f3c47648dd840e23723fac27b0fe946b626d93da9973178422245b1840e16c2596c4e71971164e2c98b2ca32b162ca1e40978056025a2f7c0590bdd46363af9314a307084c94b48e78766239a658c0f5196130ee0ff8c3a88f3143c23c5175806a5112433c59f10cd1b0e1d786c29cfb00dc1f44e698b1650fa71dc595236d38de2c594869c6b0eaca094d4f84e6353a696c1331a5938be1c192b09b8300bca494db1825652da662c03d1989) (ReplayFast.packedGroup 6 0x14dc7438831107221dc2708143191110be038842e87f314e429d80e108f903be0778e2307f2396424188530a7a14dc2378c8901de388c2508e9307f2396424188810a7214dc28b8181019a034c0518cd8890714f429c853b2346217c216842f0ad6002c241849b1ce10fe60778e230942369c7528e3f07f14fbe29e85390a7614dc5ff8beb17ea1e7c2ac83ff03b6133a1fcc0ef1c46126c1fc93c70a7214dc5ff882318010fe66d383f8a7af1dfc8cd43f981de388c24d8ea527ae21841fc53d78a7a14dc42a846d1c7f18f474f4da79d2603bc71183d70a7214ec2d085dd093639c4431847b28d2191c6d382270b0e38fc9e383f89c7f14e429d843f17ea102c34e84cc87f30fe473848638a7a14e429b886110c62154442846d27de14521fcc5390a7611f423d946901ba191c1658da681df14f429d859d191203bc71f804f07f2468441988c69aef06c49514d4d8a7a14dc9eb40ef991235dc6a6805d07b2088c29e85390a6e4f8441988352346217c42a846f01a6336401f80ef004e01ac03e842f1cb103be29c853b01ba03bc23e8e70a7af4f84b31846e9bf714f429b96649aef01342ce8169019a034c66c93d70b3a00c429c853707d220f441c87ab110e019409d93cd1bf60e24134838b1aee146493181b31d2505a62ce945880e72194039825502d21e1ab42c6b10b9910ce2e98432ad0700ac03154218b5a013441994212d03465c9c0520b8c4a482c3fe567f940e2efc2338bb8acfb55e46e487f0acf7148446a56798cee19f4011567787621a5c3ac548f810e523ab37c05d2cdd4f3e9e78558aceb08642ac5673802a00840505169a2d20912b38c2eb05b63faa7bbc2db1eed59be2de8414acdb2c5c3398b14acd71a74269537d86b24df2b34d307058d198e331865f0eb1599e2d083f0accb4f84b31846c88e711ccb31c857106d598632c86570eb1065e0fd838f011a065a9dcc6df06cd4a661039291870a462a6dec10b022603126dcc0b7252121166de8db903e9193e3b7820b077e20a446686890d6e047c94c832d0d121dbc1058537074a119431c8dc3077e20a441287c710d6227c62995132772193c27580e1009e211294cc32d253122ee414886b2a26119c649919f1175597e34986910b0d59762ef8bc6acb71a2426d86b6a5970ce496556598a56155ab2bc6950d7959563b8867f112e54bc56f86450d2249fab29c6952ca30ffc8b181eb08c1593e15a82f8a533053c94c928aaa27047c26d9512ac9b0ffc211563b855e0324318963b234d517e3b3832928be0fd2b25c43908c559263b8871cac8f0ffc9d644f1865a4a2a25fc61f075614e4414882d104a21ac71a889f09e212fa91fc20f247e1c6c0dd564580421112b21c67715bd01a685982db2229019e0dd808b19c10006034800100cd5836b06851aac831dec2ab563f8b721d62086c6d70391041e0868107076603140fa816f25d958f6111829cac77493414e43f789620fdc2545181866a4602b1cc207231558c6b18845aac6f58d457e8381162d58d61be838b173558ce08781bca80f15bca034583844e049c0958582ac63105c02b87f0a6b307ec1c7808d26b158be2f2843eac5b176c3034811838e071440855c79052209440988192b8e0be2b15c5310e4958a63a3873b0c894e968eb910d2395200e29588d4869f091c18b41cf8cfe2b7a0e4c36d049a1db430c834f050e07240e793a4869f200c400881b104a0d3c0e292aeab5b0f4405a556784324eea5dbc76b0ec22edaaa8c02d07d117be07885ee8533178c14c55478d32559aa8dc7652b590c96192951aaa771a64aa3455b8432156a2ccc0310b3145d62cb9174aa0f1b84aa8543f8dba54ea9c7c6a12a0d46961ca938e96570f648d244f58a7213d2522cb2b287e2912b11d6231819589e3b38554ac4b479c1f05623980e13745414c1b9836300aaf7d61f2bdd3d8613c826d1ec1588658c8b1f08ca2c82b0fc2772c3d2a865508afeabfb57f47df561f84f209b47af561d8c7a57c2b0dc465131558661ff8d3cac2f3e6c1359098ac2b078c282560d910a20da967d2cf2c19584e10e9150ac23298426c8b9e853316dc14c44f3962613cc588560f9f1a09ac84655ff84f257fab06d0a304d63ed2b05c21501b55826acf9556abc7578c5e04c2980ea30a2b03cf9704d64252755c2691d5549260269248ac0b1684aab56038b224582b00c5910b2e16748a64003800651a2424c849086156be31491c92b5d5756aea8bc2abff09b47554a578646295aafec26b214d52b6a568ebaa59f09b496740a788a6029a80fd01f028243f2afdd09f04d244a2afcd18f02bd52a64638031295157de1349136abeb09e495e4b7580723b2255bc26d1db12a96136908294732a9455e8afd06f22dd2518ca3914612a96552838306de2be2552caa506da2ada5aac32516a957ce13c911aab4f2c8c26e8a42946328c4ad355f184f23e6aaf7cf9d04d6426aaf6c73f255957ae1bc8b76abd3005401080a48ca7059c2878652abcf16448ee55e58eda0efaaf1c4651771578626992e8abbf088c12455dd8b421092aedc8b90c7d57660a18ff8917b1db431f88bd255d477613591dc9aa349cc6a8925aabaf076c0f580daabab137453555d39596137451955d19622137452055cf87b20f5c20e4a399462080c0fe8a38ab9b03e425655cba70a))))) (q (q (q (ReplayFast.packedGroup 6 0x126c431884b195d218e1eb8041237e108c4318875091a122c24289a50806008c66c8026934b14f429d8537182a590460948758a7a14e4a0084f70aae1cfc3bd93cf1831218e29e853910ae0ffc24289a490af14ec29b89af2c8226c200bc3d7085e03bc66091bf0846005c24d884a802f310c29a84ab05b60b8c6ca8dbb05ce089c07680171bc516968d0885f090611ec714447d8866137c21780ef0a7a14dc2d284a1093611f49f7885b10c611ec6388e5f01a63844237885710e9216e2ed85dd0a0111f673b8e631c2211f423d45a58866137c2d280ef10b6220e4418e1105d6343a441c87110be11ec441849305d6344a441c2eb1a11216e1eb842f0a16212e29e85390a7614dc255884b10b6264c5fb8be917ea155c200848b26be21e62ee858690b714f429c83ff090a2faa425c5390a76220a2d2c42f01de108c1f8879f00520bac29d8c4d19fa034ca9644df9d0203bc29d85370d56137c219887110be11ec735849b05d6347a219c4330b4a03bc2c68da6906319043ac45a5885e03bc29e853b0a6e37ec2d2883108de11b406686350c12555c2e785dd10b6028c425808d24862b4499e8ad290b714e429b852f287e2ffa425c58d0a7a14e465a842d234632da418c58d1a491696077858d0a7a14dc30586350b4913de29e85390a7614dc60f83ff182d10d6996860a886730f470e80ef085e14d463284331b820b6c17182e705d6361c6d68dcf19ee089c0768017195209ac6ae949706a219043218c94802f00fc0d88bcd002e46e49e080a2886738343f388791c2203ba005c00b011d10be27b80ef086616242178435109618f441882e705d6216c6af81b3036e33c242dc4a11a05212e31e883110b6392417382eb1bd2344c0d88d5e906314f429b883108da2154425485b8c7a14f429b86ef08da215442d88af115217d42b2919490bb189442cc7790c8917163bc96568a331decb2b44358b4215cc2c48e810d56384443b88a705d6347c16d82e30b9236846e285ad16b60bf46a3442f8b4210d431e8cd3006a10bc0c08c8301a614f429b846f10ba1eac3db9683000e024221ac42f0b42162429e853708da216c45484351d021aac2e644358a7a14dc2368859110e060428c843505ce0bac65181b5191d146629c8537086a331c3778518885f10bc29c853b07d6171442f847b1976220e5dd84851779171629d853710e2526c660442f8b42162421a853d0a6e10bc429846f01a6320a217c5a105c637141738df5188a15cc2b785352342468c241842f1c72394c17582db1a3e368402180ed288a46e41f5852388aa563221ac53d0a6e18f413c846d10aa216c45788a90bf217ec2b286730b8910ce27b85a10b1203bc74c8433199a10d42918e8d186e399c24d83eb1a32062c562479d89423462291c5390a6e0fac5df851f177910d674c84351d1a0bac1738d19036a37ba21ac181006a09e429e85390a6e1bbc8cc85191c9e222c3db8cdd05ce35bc6f7924d072a2c92219c4f70082168474c80ef0a7214dc21a81810a463a34377879d0a3201ac03e88811c9e468c21945238a7214dc0db8dd51bde1bc4602852318151e7629e85390a6e1bbc28c888310aa1e74237443589ee01042d08e990a7a14e429b80a500d601f472785d3086a212c42a8d7708dd145638d81b72826182c15683a289ef145427b80ef191237641738dce9bf714f429d8b1b16124c9458c4dd98e360bac67b82e3036a3762644c51509ee03bc29e85371c3a37ec702885308de033464480a29c0b15c48d1885f106238149fc8e089bf713dc65484f71c3a03bc2b9853d0a6e37ec237885d0f6e09e401a82eb18d20b9c16d8cf71aba373c6c380ed2901382623d8e089c2314ec29b949a9bf713dc6fd451589ee145470b4dfb81a631926bbc0cd0145309e2ea92bc910b00fc6bb451589ee03bc708853d0a7214ec29b856b1c3a383435584df10ea215c442846d184e14526ecd2211b59353603e803f01411b6e03e80a08ad714f429b863d08da216444386da89ef03bc2b584f71a99369e6ec8da69bbb349429e85370c7a11b26a6c5891bb2377429c85371cee33049f08d4d107203344438e3e9bbb16246ec803707d220e444385390a6e39dc17382e30a2a145c6f18dbb0dda06049104dd98a7614dc35583e110e6137a6d3c53d0a6e0f8441a885508da18f474045a59a4a11b227bc56b01de169427b8d4d1bf6033431a860b0e3637540518da69bab14e429b85290a5e2ffa6d3c2e7194513de2c4803d1c460fa46fd88330c6a46848d1848305ce10bc27b91f31bb113de8f9853d0a7214ec6ee8dd509ee2ef45f583ff17e910be29e8539085d15ae07785890a7214dc63e856b1d1a231c6d38839019a034c4438ccd1c7f514428b456b8b1200c47118e670a7614dc24b8d1907d220e443b856b1cf5388e1f4928f08f5369e29e853708de3496b3183e0991306cc0db8cf705d2373a23dc6490a7214ec23d4c378a7214ec32486db186e11ea36dc5390a6e1bbc28a43f98a7614dc0a184e107f211f642f887081df322474f80ef1a4a11f442c88770db5336603b807d0fe120c629e85390ba610b236dc53b0a6e3a1c2b5c14309c111f623e8e230a7a14e429d853708da11bc31a863d019a034c7528cd90b42028c305860925821b6c5ff8d3917ed120e29e853b27f511f60778d250a76) (ReplayFast.packedGroup 6 0x35ac63c802f0c6e38c493d8d41009a129468a843d05c236fc1e08e79028601943d382d90f7a3664082835128b518de24585a51d2209e466494b11c96112c31b84a51a2918de63c84991cca39e407e81ef0a8607842a28143096a056454445a58916126473283d50c6e332401a826b04ea35ac6f594d70bbe219c7258635016a56b41f280710b2212042e3843d114616943c346378916129402086550c6e31e232ac1e103d237ac0de8269014a01ec6b546378916129468a8039087a1504a008e4b093239941ea85a30e2e182ca4c86351ad601d405a95ad0b2212042e3804d0f15122e74a848b1ad609b474882eb05b60b8c6cc80051b7d174642493e08b4b013463c448b9d2a0bac245453d890202d2245c48b1a2a0f9466484df80f6135601f942689173a541738dea88af09b4134884f1d2110f607080df1b3253ec73242f78b424fc20eacc6d0459074618f82b30d161b443ae8673087a202446488d918421acc37b858b03aa20741a6834b03a209b440b86370b5200e463a822c83ab19cc368875d05660c7c21e88d90dee1be4285868b11921acc2c58809184200e407e95c708ae233c40982f7064a34ec9b285ad022e075409088170c2218dc2e8848b09aa137c29e82a9153114f619d91ec89bf00e45328bb112f22eb426f873d246a4e1423a8baf0caa144444c87bb0209137e2f6864489ab2354b3a882314cd122e28981050f82171a22bc31f0566204221ec80f10325722219c6f70e6218fa217c39324b50f7634086790b0d05ee1d9862f0eb103be0ff91fa802f005c29e853917d614ec29e801701de05ec2428be882f710bc0ec851f0a0a1cec2ab417782f605da1edc12d039708340ac40ef8a7a14dc5f68017802e03bc0e584831361072e29d853717ee005e1ee80ef0f061dd43bf853b086610f45fc8b9f17fa147c00b866b0e66072c396853b2cea4cfc53e8ad3065a0e1c1ed8a8f2b7110f621980ef0ef614ec5fd443387ba122c07743dd90ea03bc29c848317790f6e00b866b0e6e072c396863d10b50f66352868487af212c23040ef802e218421980ef0cb6195c1eb885507fe0f645e984d087b314e429b8bd887af005c077865b086614d41eb845310e103be2198861002e14dc07785a3264a2efa077c43301de0f6443085350a6e10f4242887107fe26221ecc3dd07b60f6426f443d804610f460a847d0b0e10dc3f881f10f3a1d62077c0ef0866218400b85390a6e125443883ff17b103be43085370a722ffc21980ef090a1692077c43310c203bc0f2845726d21352077c43310c203bc3a386e108c103be21988610a6e121428281e301de11841ff8bbe935311f42c384370a0d10ce21988618aae218428f887490c3155c8da81db03ba4acc28f8860934f196432d8d3691a70cfc10b83cc83370c9c0cd48798b3e191242dc3bf10af234c359479d8e8a131442d44d583e207ac29a875909aa1b861ff89b089ab135427e845a87f30f6c2cf887887af598432d865703da134200bc857002e0f5c1fc801710ae122e39e851f270a076c2ac44838e7e1cf4b28443d8af615f42058c14885f147c2ac43f98a7a14ec5f483f9002e215c217853b0a3e55f42ab855926be07640ee8437238e11844c9858708022eea1fcc01710ae1cfc1ebc51f0aad005e60b843d1362215c217853b0a6e0f5c00b83f907fe100c4d7848d09160fb401380230872030c3f843f987ae14ec29b8485135e123424583ed0926008c37084610872120a00bc43d136210bc00b885707ae14ec29b8e7b084631f473383f907fe100c2008d19135e11f425080430b4a141421c8176887b26c442b8017085e14f429d85371826269c4d48c17183212141f6843d080a11f473d8c7d1cce14041fc879c9833305c29e85371352269c29d8c131362215c00b842f090a0fb421e8407080a11f473d8c7d1cce0fe468c84a10a0a02140bbc177004d305e21289b0887b1214a9d91cf099e1d1434e81e30c1e161c21e8508982b008c22d8461086e07acb35858697a7078c0f58bd30a1126c629b8bbe90b7079422a850890af14dc42d885690e3133c26681eb0e9a118242dc8750a7a14e442d8bea87774bc41dd485b90e2216c2668539136121c642d873d236a076c267853910e226c61ff8bbc934b59142c3485b90b621d629c853b17e9218e3ba965890b714f4430885b10ea0ffc431487590ea1564453c493083921d629e853903b60774269874d10e9220e200862d08c121d62308bea90e314f4431c53917d5218629c8bbc90b714dc42bc53917fd215622d845d0e9a212e0f584d48dc3116c22e8747269d169628085030e8e4d6a2b5c17d25b9137ea9e845a88fb1b84372858688f718943f8446d817e1182219c53b0a6e2fda077c74d08a6135200bc433002e18f4077853d0a6e11f472f847b08da218204fc04100fa027a23ec0ef0d5611f400b4433802e03bc21986ab08fb18f42c68e1110ee229c2e6443381de005c2198e0d08fa03bc2b5801688db2154236447d892639da219c58d1bb9005e21984df08fa03bc00b850b0942220a241c0c7004d005e1eb842f01de005c3558e1110e2217c23d8483095632ec2d280430f3e21d442d884b08060ffc20088570b0e1b848e3850101d60214013484b934a474c28085030e8a078c268448381de005c70888712342120c35583d7085e)) (q (ReplayFast.packedGroup 6 0x1a5c4044983ab9e260a6c2c13b1c7935de98a80649adf1d1439d86c09ad71afc3a2871e9acf307c55d4d5d823a0ea496a937a9ab70b648704d4d84220e5c92c4d479d563ac26a0cf771f7934fe09684ce8ab71dd42ad4d3583c6076c0de4d2b8c4a116a393c0c90e4d34969ce899a9a3f404480b84e920253466545910d01ea46f268ac20d1459344e2cf86089a1f406c17591429a1b0b9c55d4d098e1e1c143ac4d038e0e4ce267ec5d90bb61d6267dd5932a8133de81982db1fe133d617182df227133c62ee8c130b3e0fe433d860c99cb0c1ca864cd38e7619a2666c7010e0a12c2664c1b3267d331ead38b1e995b15c46564a6781f2472a52cca59063a299a660c13118e132fe3a6873f0d8910ee061843a99771f842b28cfa926b1df449a4a678636299a65bc4dd238532d63bb947894b329641938b58995f098c12f8ca98bce0d8a653c5b90d2a1062651c1b12ac1323e82386ab208532265d184d7173d320e05f80b9088531f62c785ad241d10ee21d87f098f31894ada4c758116036a638c69509a131b693d841c98cb1a84a994c639aae3582626c3ff08d9311610b932e98871b9c1b34c3d8b5a50c261bc5bd048e475c1224c278f52172227dc5e509f61112610c0870bd2098a60fc2db05ce0bac7f44abb95760b6417290c8957740741698ff6956b1a5c96548d3823a502419247f586de4ac23f9c625081a11822fbc77d11a50b5e12f80c32cf9000e55d8e7f000637842fb8cbf1a96359c1368597075e0eb416b81b11a1a00e43f9839a8bef0eb41d98c1f1ace01bc01a8abb1cfe09e455a8c210fce1ed404780cd075e000c6f087f50b2e1f8c8f082af0c6a30dc2fb4c21957645d473f4c1f957639fc13c80350b2e1fd455a80031bc20ebc1d983ad1b9239141cd80710dda4c3255dc0031bc235ec60f8e84956b000c6f083af075a516a3fac3af076617542e98d671b92391216bc3ad075e000c1cc8de085ab127c0de400385ae000c68682d52892364a174cabb2b062ad216bc0031a1a0ba47424003875e0ec49b78d9300060b5c74240038006129415c43478556515a001c0031cfe0d1c6bd87f4868f0d1c6108d928feb3a147198347a7e651241ef83af07624dbc2564003875e0ec460f8e85000634c46c94003868e022c1ef8ce10006359c136803d0b2a0ebc1d682d31bc206c41ce87f38dda309c1164347997e00dc0018d670b2a1fd40c08d2b1bc20d1c3f947f584e60ebc1d68cdd0fea1edc6f088b30e5a30de376839a8007000c610c2d31bc1000e1d983af1b92391460f8e850b2a0f3c53483b11a9632fc01b80710006343406f8c3718421c6473a818b15622acc73e8231253d30de60f8e8507660ebc6e48d4b0006077c0f383ad03761c641cd4c21875e0eb41cf40039c8a307c7428ce51cea127472e84e90005307e1d783b105d60b6c686936f1b25306615990ac982f150c9844c15a60e0b32302c5730c09304e2588d3f09592f4e09b86a104760c5a5d8c4cb08312ebe03e845fabda117a5d6c20f03792e369f28a9c96a7167473e4a4d9502293453d4afb83be07b40ac4af38ec6059c288932095db0dbc9588165273d2b9e36f9224953301344d8c58f284507461bb81d0935f05cca1f8529037a35340df49798cd61c824b7c25f00fe561a49ac33312631a5c36248d992de25b401348c986520c9c542414d829a080c99b48bb8bba111243aca61063a2d4a438c5810aee1832430c2691ed5216e01b83e9268e024242ac855164a0dc457d4855870a0db45c6484face2433c16c9024909716742c890fe909316042bb8604903b2bfc1948b22902f0894b1e48098ef20cdc36247c19ec2427c1358fa48f7751bc11b42b9902e202401a8e030f761f0453483af07624dbc6c282b312620ae470a8c63009a51bca3b48098f820ebc1d68ca709ce33846a58d851ab60d1c69a8dcc8f7720243dd8ce08f831f0440bccf505b2511a3e0c7c114d20ebc1d883b30f762b9c49a8231102e380c01a936f1b0a0ad43c387df282208b240bcca709ce361440882d31b9920461d783ad1a691eee1d783ad0f7620246e68d35194d1f061d783b115da20242738ce10f823612404c08b04f250cc6a28e1a8f830ec41d78aed0f7637341d6839905b606c47108ca71af609e470d47bb84ee09a470d8d451ab51e762cb944122e91e2e5798aff06462c8a39bc5ad0b8d1cce1d783b105890fd6101820713a1053e26e8829119a21ac3e3832d08d61d9ca89811f2cb60fd40a7858d009e22ea396c5d50bf919560378786887b195421e853f0dc31514b1046558caa164405a46558c6a02d421e84810b8e22ac3f48dc118f118de06991dc8b4b4d24463448b896a4f9a22bc8c7107a1edc8fa443d8916169470983cf007a167463c84571c9618dc66483e500e210f44638655253d18de2458c790c6e195602695ac8c6f169470986551d22167463c88c7107a1eac13b8deb0c6e00f424580652b3604ec06693cd28ae345416c8a2f1b31195631b939b04fe31e42d28e130b3a0a2c6a088c71066465ca4180b48c6f115c7258c790b4a384c2ce803d079e150c2a28d6b04d209ac03a85d71bd633242e888c7089620cc41e8e310f5649ec6a0804d284601943c380cd027603fc9e68d1488af122ca6b8d6b04da115ca328e908b4b122c2a185450b4a3a4413b826d1bd6) (q (ReplayFast.packedGroup 6 0xa044b4824d20fa0acc16d895b213a252c342428185e20c64368890b00e607444be82270aee1604112835f02e2058c49681fd076e20b43e7828120fa0aac16c86070322022caf7428185e20c640e8897d0c4e089c112835f02e224b40fe83b7104a20b472589b90a720c944ad816306c21b24368890b07560a041a089c10ed21a2c44f8619055626fa140c1d112fa24b40fe8627075600941118015122e045408e810103ae0a047e542f180e6189c0e8897d044e0894178824d12d2392c1af832502e226e40b1895b125a14e40fe831b069a20b41db42f183a225f41138223044a410483e908105e2256c4a5926f13820cb448b46d18c4e01cc0e8822512fa1b444b4836d049a23dc4ad894b044e41f42c285770d0a0b6c84e48f78c4e01cc0e8822512fa1b444b4836d049a089c9d346d183a225f410386270156033403983ab044e00841118225002a392c1af832502e226e40b1895b013a24b429c8383011a3d3c7b882f105e651c41db43718a224dea1a6c6270756089c1118225063642b4829908105e60a040eb424f85662552118c7632c72367447b407383a224dc4a483710462246c0398d9d104e2314113822322de26ac3358dad1d0a24bc49f89591c9624ca039cd9d104e231441288190b0a089c2bb85810afa089403989331c960d8449f87450d921cec2888e85249619ac35e8946846307444a48371126e1d8c4a88933136a0c641dc8825103201ce368876311e6089c1118073125e31944a58335127a251448784db2b5501ce313822704460894159907d209243141a68ee7049e08c46e0802f00e61f7a4dac951126607444a48371126e089c11189ab12b236b44974959863630624a8c227044a369a1b8c937044e08941b8838706be05c448d494b844e088c19b8dac909b2134614437186e224da48ac1730a4e4aea484c20d2c650dde29d8689113d0c961138223044a0d841af87452a3907461538627044e15dc2c08225100a0c940e882a912b20ddc6f589510c0e24bc2f9837b049a426a1bbc32503a22014154891d0aee00842c08225002a181c04e892f071e57ba0e8c1d10552161411380250aee00842c08225002a45bc342877d0bee1f741e6811503b20d7c303809d06ee57bc941831d121d074619d833d0aee16143428227004a089400a81d11a1a04546f5837683a30c9419d833d0aee161434289090c6a089c2c08225122a37ac4a581d10ce6181c49985f32285252e3138227044a259c159907d049a251248ac227004a005408a8c1f1575242615489090c4e02ac1138225055224544de820103a225947258deb06be26d449481630a7214441c68d5c864b2014485895b12960cec19282a9137d252e4a589ab8b0a089c2bb9568900b089c111832f06220c3c39e81db07990c9648b82011296270431380ab100a25a41928948900b1d9431386190756089c1128e4b06c20d7c4dc86c902c614e48ec4325922e252c4e08627049a488c402881305660c924a5c227004a088c1128015067a1df42fb87dd079a36b448b892d022a07644ad810106be0c741bb8ff8923f085c92c437586ea24cc1c4891e86eb0dcc1ba891a86ef252c1bb838b1265252e4a4837312d1241633f84fe8c4f252c31382a1120a26ac23382a3121126ae40b82a31355189e313894b054626ec15089049d3f4ee41cc49078ec64a62482c6271296205c74f890708ca24127b5c49109550dc61b889329ec33d8449489bf15e626d27b0c76d1ec224b44dc816726413d862f9891b15e624fa1b7cf6112360dbc4994f6186da0e0c48f4eab840e5792752c93712fa0dec4ae462792960a84481894b0446089474f89990c4e0a740ee855e9d3f252c40b8e9988d2263a40bc0c90c62205a74ac6d702d608043b291d89d270aac3044e918aee16043044e8d84d63b6a743d13d05b6430a742c5111b893a063af85f30ded2aee1138aba9c9705f47254e7f843a142c2ac46ff84264a5237ec6ff0e521bf273dc2bf06cd39e64c18a2901364c5a73bc6312b2939d61cb92249ce330746044e6b8cfe1d1456f4e6786c60d7c732c5e715c5378e0b88deb06ca19946f14e6393061de493b48ef930602fc908842511de01f4020918e98a713646294c2b8aca30aa5eccbe3159614445ec4e5f8b5a16442e44e598076396272ec03b01c2396691683e89ca707740f293729c9f1d8ca6783b883ff07fc0fe81fb1405392e11382250dd20d9a724c1fd03f623fa722c5130df538fe241919a9c73444c13690869c671de435e4ab7956e3c0a718c7790d7d38a6aff94ac9c471d1c3904e21874a059ca39419781564b540cb4e1d87221f7270dc26306c9385e0188d769c2b0e4c1574e138d160c8c35a4e118e8a1c82706d51900c9382610195e49c0b1d841c29279244e4de2701c5ed25e937fe08086529bf71dd494e4c3b8ece30ea6fad2892c4d37be7ec82db1fc937ae1c88da69bd30f0480e4c53823e314a6f1c73b05920cbc3ee4de1848a09226eed52924b137661c38af29bab02fc2314dcf89ca21cc1f14dcd8682057227ac3a509ea20b46ce4dc9a11e09ac7c7419583fa059c0ca4dc58d9e1d8c37c4dbf811a4c823fbc03d0b3a1fda6ddc2791f0d1fdea0687f69b5b1a5c1884da782e20d7a6d0c2e705ca40ca6ccc7150c19365601785971bfd364ea108d609b0f12b438c84a89013) (ReplayFast.packedGroup 6 0x17246e9806493830aa41cc406783ce077c03349bf921e05624dec05b1a5d26e62889358936b08bcad6925c935741f413690c68a5308443bb839702e6350c294930a9353031c01349a5841a078c0dc89858132026c48749098a4e05cc4844983890a4e14292956490fb059c946887d29e118ee03d939b0c76525a4bec4cd1a7a1a64164497580fa010405085a10bba3a4a396c26d0b2e20dc8f0872d0dda32b24b8c0792b0117363a6873f0d7d172e28f855d03b64e122b0c5cd0ac2172a4b4c02d28cd25962da963e891f123c32e80fa92bb0ca49ff93d887bb260c1ee495b930626924acc983135111f64c1847c82ef260c0bb4957930636f24aac9832631254e4c1931692a3260cb2f41079306041a4a7c98325bd25364c196789297260cb2a4949930657e24a3c98327b5250e4c18bd4927f260caa740239306008a49bc98327a124ce4c193c0925f260c976492d93064e1a495c9831b6d24a64c19246924f260c8c9492593064d8a490c98324fd24764c192709237260c90149179306476a488c9832321243e4c1918e8c1f260c30740279306009a2c3c9830b0d243697786fc8bf71bbc2fd490ba37a0e7247fc9852c36262247ec26d04f23d2247dd04504d63d5a1f3ca6907ce07d247cc69529711e562b9879491ef0e1c74248f580ba30da479c6dd295d0486090964e8da71da436948f19b1601ca476c1751cf5238e2dc8bb08fe7031c3f9489b86623112402c12923c50fd610583f48feb1a44b2147ed8ede2eda21dc629087503164c1827f0c4e03123edc94d129d1d763ae952a8f2b15ecaa642dd863e0b723c3c31d2a2d1bee01e88ec8dab56bc23646d3865a477a0cdc20303351b46113959686eb1d8c5a5436f864e539a17dc32d2995093e2db914a8393031cadf40e786420bea057c5950be901ce05780730556240a057c62701ce24e4126822503920334b398f5f01a63b6a039c9390392089431380e7049a089c83e824f015e01cc29885810aee02bc30480730e4a088c113930f062e34d4252842512fd0c960b593568393089c112807324e624e40e4836d12bd07264b682a703910bce4ca8465131d0bc605f87f0839307241b582f112d90726113822500e649cc17881c912b90bc61548227044a01cc939895f015e01cc17982111a9a26bc1b98627075616142bb85810afa0cf419d832f11f2250c49f8947122224bc05586190a723a520e4c37d126502be49180af120624e403995e90392089c11292730aee1604192895d06de3a4caf741c9876a0a9c0578227044a01cc93986270042005447c88fd013a0bc2057c0af0c4e0eac2c282270aee00842c0857d002a033405581fb03920dd41da92290da2059404e86d3100a0cf419d892f128e24441598d8111a51b4e17886268da302bc1ba922903920334113822500e649cc0128021002a0274499808d1ee20cec08a82d91e710dd6113822500e649cc4af8375127203340108015013a07ec31380ab044a0234b0f872a86eb0334113822500e649cc4ae86270042005404e893705e30934178434d85a63f1a15ed39323fe0a220e4c227044a01cc9398374815f24e40578627049a039e113822500e649cc4af40af815e039c15382a911f225042358942815f039c4a081c901ce089c112807324e6189c1a682ab126e23cc48d894306de2bb430c87f50daa1b4c4128801050e02cc05782bc869b089c112807324e6189c49b891b11f20dbc0b280ab27264aac41242f38c4e0a0613f82ae8393039c113822500e649cc49940e7844e089403992730c4e072447a896305e625741b78281272641f4066882510020aac4b28619050e02cc0578edb005e018c3d087ab0f0e20f406f80e727c23f74849849b21210bce113822500e649cc15388fd08d60aa44b241c983920bccaf48325844a0de415585770b021824af741c985e6089c112807324e6249c1ba82250c4e0aac49482232082186447882a712423b6c9c981c9009a209436a86d3057a20040578286857b0894113907d0446410484c8edb0b5a164401787db11361e543f682bd27010bce0108015013a0a0449182f1844e08941bc907d1ebe023447f8805056623ea140c01500420274113822500e649cc1b78f5f1246023448141d192ee23fc233897080e7189c03981d1049a0bc411288712bde426c140967283a307444af428180e60a042f98231855626620e8c2f1050201cc11382251c960d7c192817103a208c44ab891d03fa14445798279258908c61188227044a0d8439d835f02e2392c140834d0a164a7447b851305e50d36113822506be05c41a6808b04620744140876302c60d843648e4b05e24c8436882ab1ec11b463b192f50df6082c10188e3124e2434417956707720c8c495434d869a08c603981d105021d8c113822506be07641b0873b0d9205c472582f10042005404e82312c3e209c46286fb0a16157436888f7924a143449346d18df63914179c51113650746113822506be058c0b883251c960bc4140807303a2189c1d58021044600544ba8953124214e428886d111fe0274724808d032e3d3c1798f708da30d34113822506be05c4af4434d85e201cc2bb8581044a3a6caf742f1850201cc0e88227044a0e141c78ea51b4e2482140c07303a2089c112897d05020db41c189691b4e24b2140c0730c4e16141138577044a)))) (q (q (ReplayFast.packedGroup 6 0x38bc0fe882d0f9e0644045808d01b62872199c4110302206c25980fd0a7e10fc58f8c0706662fa45d143338a7e10fc5408411030239246038617163e206c25980fd0a161d243a0872d06661d94604867f0f2e1c741c98dd71a360cf46e582db1af90cce29f8a810e5a0e242a08bff0a862fdc3a4874f0f1e03dc9e2879706660e4c5b38b870d1e4eda3c7c5430a7e2fdc08f854117fe059c3e2808d054e2872396c7410a7e1d3c18c832b2786302221fc4110302368a208c4b301fa14fc2a0878f082210fc91b810f0e5a2c943f68c3f29d6047c26c85410a8a38ac667c2050a1a0e2c9228ba08e5b182c07e853f163e2e8c90a8c0b070a338a21fc6ed0f1e12cc28585410a8a33fc6fb8ccf093a19fc7078e61007a16741f48839110e146c2748e47297a535c21f8e830e5a35a2667c50b09661e3c67f8df702161bb43a487410a82151438e87212976375c0d88395199e0b2c72a82db1ce638943fb8e5a9cab32746c88d8f1b122d4c274960c9bef042c3a48741094a1c743908e891bae0e541658d2185b6365a67fc4b30822152407e853f163e301c5d1810f17d314fc54082030a862fdc08f876d0e9e0df492281cf01ed104629f8be9163e12cc07e84110c164854605838b19c737dc0d883e519a9104625980fd0a161d243a08e75072e10443904be9896603f428587490e82150c2a0854519c633fc3b5846517d22fac53d850d040a2fcc1cb8d4d0e421e5c18c866b235a2fc267fcce3096603f428587490e8214fc2a185410a8a48dc5fc8a83072e353410287210f2e0c643358e710a9e46b2671c10f096530fea7a8a7e8f1f14fc2a08e491c062b5a259c50b03c207a42a084b303763924701878e924f0cfc9e2478f8576142c0f481e1096606ec29f8ad702021e3c540481b8a7e1504370c6e118162ffc2888ad68dc3249c56e850d15a913ae13c8d208967142c3a481ef0e8214fc2a181e119fe13ac40d871d0dc22fdc68881590cfe12ca370c4eb0e9233fc3a0850b10361c7469085410a8a481c6828da3187e2c84600826d09d2338c3708d0a9b4715047a44c3f8e921d0428587230e3a34842a28395187e119458c4c3f8a8215149038d050a1609b4671807b04be1b8468584e917d611a41508a1a8dc301ec112842b1a2219fc3709456903733fc2758e931a4113ae67f850b0a7e13aca7d881b187e485416c8da2987f14fc2a0850b19fe13ac40d92370a82151461f850d1cd930fe2a28e2a924f143c2898c04903753ec3a487410e3a10ac33f801f004a512ca2b84bb0dc314fc2a181e9124e03da275ccff0a821514903850b0e921d0429f85430a6a1b8474a8c3f1caa3a4c38e87230cfe0da47528bf7163e2fb45ff8c07181209b427587650c2e1a2416c8d631182363c40d835113362e1a7a4ce031c913a9674a85410a8a481c2a48e469d2b33fc370853f0a8215142748c0117fe39b62328bea8dc3142c3a487411cda3a4c38e867b0e463a5474d83950a7e0b646c882cb003e515c370826d1aca0a8412f4e9b8a7e15041cc82d91b220d446b2826d1d33475458f4e958e921d0428587230e3a39d4a25839315160b646c84e938a7e15042a29215246e2c942f98e2b88ca2fca592cb1d0a1a2c9267fc5410a8633fc67394c51c553a161758e7299cf39ec69382db19cd39ee17582d91b5138ae2858cff0955380e2328ad90a1e30026ebc57f0ae6182267fc60b0a82142c2a181e103d2167c38b8609037a15e42bf944b0de6124490d850b03c207a40de85410a8a481c7018e7b19fe375c715818d283539ee28581e103d206f42258e498a7e15042a28beb17da143c5684e458a7e15045ff8ad709d206346ef4e0383d2142c0f081bd0a7e15146828ddb031a37ae56b8ad108ca2b626e9c1ef0a7e07842a280fd028605645264dbd8b4218226dbc04d1b5b013c11a4da7801e514a515ca2b11d1362e70186449b0302b498245218a424a72651c68f2a6120c6321883096970bac7a249999f8609ac855498f835646ea4bec0c3018e24b2481c0ed1945159e4be8131099d0f8635583e1107220d445a88a50acd21c60be86e925e60d8c610856b838615aa1a5c31909fd074649c899910e2263c0e8862500e615dc2c0834b072a1834322434b8c4e0d2c126895e86972664438834b169659cc11382251eb60b6c7b648718f0236021a5c999055226640e8919b1206263c5a588710a5e25b44ca8073072a189c0558369044a4e4c4128801103224e44af824d050e1cc41a582db01a63b8a6c0c73b0ee623c24c7c07313320aa41d183990b0200840e88e4b044a089c9dc81e50c4a263a6aecf8f05b63dba697c2eb1fcd34366e0802f0fbe1f9c3f091970f363116452947705de2aea61bc11f2489307e36785111c9d0dc60b38370983331941a14bd5841a4aec087925e976f127c2124bb187820aba43ec51110f92d2e5a589998c4e09fc157921313312d2e5a581d100e61de48cd871710e12d2e0e880730b0a089c2bb8225245e1a143868b4b233626664ca890308d626625a5c7190a5e4bf446a81d91d3d2bce0ee91b4931f11143f841d1931e2bcc4cc8b4b055207425a5c021004a007400a921311b1263e57989991696240c97b898e9697240c1128227076a01cc1d183992772076497e898f931e119c4ca4af39d32240a576c485099d0a0631a82809577) (q (ReplayFast.packedGroup 6 0xcc42a28125240e3a841368277038e13a46ed81031ac5071e2a08543298a377c6b2810386a201ec151825e816f02c43a087490a16040c38e80b71035040e198850b03c207a408181c7093a10ac1a381ba838f02c429f8541055a2ffc58f81c7024b049415294d71be10a9613c8ea0838f040c058853f0a820ab45ff8b1f0a8a481c7508277038e13a46ef8d9103620b6468541c79bb6363c0d882d91a09049666a8cbd04da13a464c41038a7e0ab440d867f18121d2405887410a161c8c19881e9024a040ca6b836713810496156853f15ae02c458f849d0856512c092818b09d50496a638c9082070cc4154853f0a820ab45ff80b11d422c7c13c8ad702ce1d243a0850b10361c8c5d183290ed2566416c8e9b09d2363a058c2ad066202c42cf8103024a0bec29f82a5038e2d9a17dc74903d24694a4c8366854b07bc3a78317045e56b20e3c53f163e2e1c1b982b31b061c5c154839a824b040c058853f055a265458f83310eae1d240f7874103d21d3c40d8ad70cf61c5c49083891b060d8c4da8b87062e56ea081c0b10a7e0ab458f83310e9207a408180fd152a461c151812510362b5c38b838907ca0d949cd8ca4824b0cc42a08545297614fc1568bff0a861f14087880901ed040e2a08543298a040c05885410a8a52ec29f82ad163e206c56b8717071233cc7228dda820702c432e859f0a7e0ab458f850b03c207a40de8717245e302c30694990b9e08ac29f8541055a2ffc36786a50a860ac433589970a8a2fb45fb83310ea607cc29a874f297202d4ad68481045e0a745a383ab0c3e397c451833d11322e8c34684770ec6227446040ff86821b12058c5410a16150c058881b016e531407f810f095502de29f82ad066202dc67382fb021e2a0207fc331055a14fc54082fb0a821514a5d8bff0a86531420840b79a423a22058c53f055a0cc405880ff063214fc3a783291c623022058c53f055a15045ff87490e82142c390810301622a041b4854317ee14d43a780b703a6071c0928b67054a0e5c1ca8ba3170e0edc36b8825066a4d4a152c53f055a150c5fb80b7024a2d9c3a487410a161c840588a810662180c300899503de1d3c15482a3066a36c4696824307320c4c8bb8586816f14fc156854117fe1d243a0850b0e42040c1b48331054a2b5c1548ba303fa02da152c53f055a15045ff87490e82142c390810306d20cc41cb8ba3016e081c1558a1c8207059c0b58ad7072a2e1a07fc2a9174502de1d2853f0a8a2fb429a83b7105a38d40eb82a5168d02c63a487410a161c841b486ed0a7e15041568bff132e15145f68b1f0a862fdc1988535023e0bec1998ad7072e0e545d18b87074a080c19386d702d602dc5a383a7020603fc73d82b10a3a266c440881f0162075a1d3c53f0a822ffc0b58203074a150c5fb811f0a8a2fb429a9355054b02b41528a1c8667150c29f82ad17ee047c2a08bff0202059c1f2872d2a290bee09d85430a7e1d3c71980f6855b150415683311c92206c515833305f610fc15483d0816f0e9c05b87d525d510fe102811f09b215043b783272aaa2a9c56a892306fa119c43f89d912962b6c1528689097e2ac21e8d5b7157d0beea808a34855b0ccc1988541055a0bec61f8541064e0aa421f42fb855a0c641998d4d05f60dd64648ba70656298217dc2ad06321d043a793c2855b15242a28375055a14345f983310a822c941998c3f05f612cc3f6836929d618d40f981ef03c207a43a780b51c6621141e8850d0966081408f8337067a15845b5843f11461a3c3b7887f25c2465c25f9482855b0cc41ba8541164a0ccc61f82fb09661fb4a75850b03e607bc0f081e90e9e151460282ad0376481c68880b51c66211472383d10cf212ec72f88a3066e468c16393f7146d0ab63b085410a8a2fac08f80fd05591fb6a75811f0a1607840f485410a8a06fc0de920701fa1fb45f58c050ec20ab66678467055a286a3f6c74f1c661f1624e84119c8e13a4730437586ea1d3c0e7437580a20bee19882a90a860ccc29f8c390ece0cc42a085450f8a0beca758c3f087e1a2408f820506fa0dd443f8c0517e612fc15184108f8b151458c84670f2f0aac4f242fb8dda150c29f8c390ece06042a085450f2e2fd45f58a7f0a362e84344811f040a2204445837d2ae60bec92291970f565134233802d28ee36b403147978546142c3a4874103c21e5c3e28a61274629749898395249e4e6c39147c58a8614fc61c85450556538c3e28b9d08ce28023e2c11f0d1208143b3928b029e12fc50b47978a8a2d0c23382ab13e51e3e511850d143510465a6850d16890cce208833306621e3c724861f05462ac2208c4110f1f07bc8d544ed855659fa259d3b5182110fe5d0850d1751104619983311036104456d843f05520ca455f443f86660cc4553843f05522afa21fc37d074a23a440d841115b61a243b384d70a822b543a987410a6a151443f88250c8a227ca5d84ed1c8d10463a7867f1c650cce19881810a1e39242a084670556286a198c541096610440c08e4910360ccc701853f180e1d3c07e8b1f0712185c21f892718121d942a18bf70d1206043c78331054e028a198c53f0a822ffc0f785350e9e329461a8393170e1b5c9db873916ce2084198935113351e3e29f808b011a536450e443f8a7e15045ff8167180e2c7c0f981e11746) (ReplayFast.packedGroup 6 0x240c7d4826b2141240e13682791ec523be5c889fe91d711f428348e9a21a4adca6248cb84ee232613a8fb4918733dc17582d921b9230616c82e1216522c6289850d1591227e0bc8175004d22764528560810b0214222488b9266036a43dc1dd25c521de1d8812b03e9219e6b9836082af083c21f4107825a08340838156908b034c78a483f842a02f40fa483986a24432418c0c5053920861458c20903f016402a81f490370794902917f0c52118222bc03108ad202e0278141005a01923f6c35b03e91f569de812f09211f160ce81f48f1337e416d8d7e8eb31b7c1c987208eaf183c0898d328ea71e0c956474f810607d23a4cb0929862f02220c44308821794282474183ea254c331472d8d2a1b12002c00513791bee00289648daf001441846c3800a59a2346c00511dd198e00293f48c9f001467d45e9800a33f22d9c0051a2916be0028d088adb00146724545800a25ba2a1c005182905ee002817a8a83001464a4107800a041a29fc0052b2514f6002866289d70014b3044e3800a45a2270c0052ced12ee0028d00896b00143614481800a4c1a23fc0051655114600293a8887f0014516443d800a24aa079c00501e510c6002883e8823001492e43fd800a22c21f2c00523710f8e00291a887ab00144754331800a1d620fac00503e90aee002866327610a968d39334846b00149268c210bd2021c11280412392357c95c85ff19064f1c0be820f16564eb20f9c5df04c2308495b41ef8aca10c20f0c32d0c9d056e5f88a2108ce302205bc7e1114a324a05acb9309b2297a058c2ef27d10016002843f005e0f5405a82bb090216446db814300ca1eac45592171ba500161ea80b7016210f425082a5000a322c63385410b3629b2002c0b7000a0784058843d094203f4152815b03de1d043a780b50d7a0f9411a822f07820d0c177831728ee240c8cb8cab0df612ea05bc1e103e60a9400280b707c636441988e8512060f9465e43e387aa10441f183fc887f0a9464582eb189d0ff615280b1087a02d42458c8b18ce0bac2508c4e87c710fc25a803d07c620cc42f864908fe002429e83fc887f0a94645848b016910460f091a1106610fc9f08410887f211c3d583d5096a0784152853f0a86151421f8d271916050c016804f15222a5c544443f85d60aea208c005016e02c421e80fd0942362448183e5195507861ea81f308a207bc0f08159016210f4250813b087e319c705802f09c2138c208887a89c30a942b68e24887f07bc0f0815901fa04ec152800506d202dc21f803d0b3a0fa44198839234221dc2758e7305da322c25a848b09c6202c02784e10ece232c1fe85af0d6513ae2ce803d07d220e443b813b09d631cc271856d8d5602d2275c59d007a0fa441e87ab1b0911460f781e102b202c421e84a102760f5415284511c4a322c9e489ce88a307bc0f08159016210f4250813b0ada319c228842b0f5622ac275456d8b3600f41f48835114a15049e482350169150655484eb816a12fe3558e5e89770f9466d43d587aa344425d813b18ee02c421e84a11c1e12fc9e48d52897f02c421e84a11c1e31dc01783e3082220f225dc0b71b2e0f5468880ed000a02c421e81b52ac20f9466143d5854a0bac74442a5854a56b405a84bf097600e4058843d092a15042a284eb297615b42d98c671c16383c70381431b6e0f5407080712a3210aa2d9c4bf016210f400284bb016a56b42758591090200e438c83e9106a229472f85c70d4a18d4656886689d7164427585b31892330c0a19551241a10aa2d9c535190a3a0c0a193c88a6b09e4a3544eb98ce32ac7078e1f028645d43c4842a897f0014058843d036e1c64910815a854b02c424f843c800b0014058843d054a318417284a3189d0a9600280b1087a0a942518de505ca0aea152c0b5000a36dc058843d0946127c15d89690f5620f46b082e51ba100161528dfd05ca02dc6d48d2702b602c421e84a11c4a0014a3582771d4d0a9617382a4885700bc67542a585d633cc058843d016a12042508de51ba231843558d570b3107ce058843d08ea125424b833082b710fc0ad8dcb03e60b9c6d541f383e610fc0ad8dcb0a8202c421e853f05d633b40da853283e710fc0ad8dcb016a163424085410a8602dc6be94c51b6a19241ea80b1087a1514376871b1b8e0bac1f28c9f0b66481c33a8db32832230a0f4c01f04c9056e21f81f303de14fc2a181e103d210ac0ad884501ee10fc2a08543016e35f4a628db5085633b40f481f303de078442280b1087a1d3c24f93c51b5e1674058843d0a7e15041528e411cb902de16980b6897702c421e84a3057502de16c80b6896720e45a9433393a2273426b89d2816f0ac419980b7057511de0079360816f02c421e84a3087e02dc16d8dca816f0f94058843d09460ac405b80b1087a00fc0da874903d20f041cc932706cd0cce199842b19e510fe21f82e1057510fe18c81ef08560b3c07e81e107ca0b8c16f8cdb1b5237f40af8902885702c4251843c88231eac71e4333866637f41698da8855b2f8c1568a78874f163ca0e43478b220134686433385b60b9c6c143318a82150c67394c51d0a342a17dc2a127350ab626c8bd6854b050c0a28c5c838f01344b44125840630da081c20b09ae1a244ae40b799b60b6c64e40b18a82150c05b94c5016214fc1568bff163e))) (q (ReplayFast.packedGroup 6 0x18341f886dd002222ea556c38106fe2ab28c8c7690771463e0208c34a2ff1914310c6210c460f7274fce9f074545a62ca96250bf12a8e67685be81df470c0778aa2a297574458a50f9ab3a43e2208ca69082143e6968891c9cc702e405d892c8cfb528433e8e62a1d7068454b50b3808236ca856ca431636136458f50a18af24cd420c4dad8c8a2f763118dac97b3163459248b197b222c4567850f17b9427eb2b849918e1425e10e80daa12709d41348f66a0fb43c413a8f869cf3078c04489109ab335146ac4ab980e639e40de436d86da0e0c55c5057abae0562829cf7f04d6420264ac6030c02190c4a88c950e021b5a0bac36502ea249c1b05047a12e09ac7cc4b2d965a3382822d60704ea09a47b24d59994209ac6ac50438a6207023b0c76124d9404e5148d889f7b167c6bd8fbc9fcf0b246bc4da9945247f48a88da89fb358445d14fbd9c1e33527d4cc3f15013e3621195a89eef482c3fe801908313d6e5dd8f5b1785379601e8b42826304c46f24d0d8d3a34327b7c533036a12b27b1c08912a605e41cf4f61a10609ac7c04f5b89ae2efa7a4c3af03e93b8633f96489d6b162c75a4edd84ee09b484c4eb58b5a381a753c7430eaa1912752c05b025a1062750c5ad290a51da74dc26d04ee410274ac591164939867308ee09d27420413690f69d131cf4a4f4e858af21062239c4731cf93a0e01e8c7c9cf709b413c8f689cdb16447364e7584da09dc76d4e7383420d4c1cf4e6d805e4f8a430d5ef04ea2182465c8cb1f2d377e6ef89489cc309a47894e5dabee428a72dc0410149396620380269cab036454b800511c5210682b91072216014e2eb8075089621040294e49a11a09a487b4e47a08a09a48314e4589b22eea720c5e704c1232646491369c6709e47c44e2f9d5e09e47814e2b84ea3e326ddc27704f23dfa3f6c3b10fd92dee13c8eb48fdb04dc3f691d696ef583c13c826d1eb921566dd911286f32f0c3398bc485d30de4174437b90aa2ddc1bd8ba886f30e0c1c7837916f538961218e1e96c31dcc38f432396c229dc529832314bd2b0e1be838907162b0a70fc6010c06245c6b44e0f8e0e176c3064e0b977a2cec5df8b8f27462df25b0d42506420cb45b04d03845e29a41228d031591381ea1a80009c0b2eec5e28b8f1786040c5df4e03828a05247604d0183d61fc2073c9ff1426039c4fb4cfd9a0233f26fec351058e15fc5e34d0989d634226fbc6a125d137c62f585869bcb12242674ddf807e0572682c3670dc634126edc07d08c534561a881c3088217aa4b8c03f12e1299e53391d687fb0ebc19883fd1a29374e37183669ba333640524dc78e8a371a652cca50a89372e4a886bc8d331dcc34c833092ab02644aa4d978bce365a6e3c5eb19d936de37494b699c706ac6714db58b3e32b43034db38a7e02926d7c4eb270536b63108ce4998700646614dab834214fc327800f014136a600284188d331bec20b86991241368e08087d09b3350148eb8a3a9b2f0d641304d918ade138a6c7c005082d362610781ba9b0b1d141aa83169b0710442714cff82863c0a384c70919fd35f6a0181dd2a7e15e42714d738c021dcc30187071ad333b41984d658e8a0d541894d638f0648726abc005082520fe13f86270342026c41f4cdb99b640226a9c77109c1349ea2595608acf070c2b34d218bb6345637185869767305c34e8586946f28dc5d94d118a1a3812686c4050b7d342e2338b9c96632cc403249c7840a271a684c53d095d3416373858698bb317476881451e45340691e8ea9028a3ad267fc713066133f691e8eae99f73e1c3558f8a99ef03cc0db84aa99e71bec20a4ced8d3e1a6c2c34a2784fe189c1d9825706ae243c0fa4333944e0cca675c47d19cf05dc283462b84fe189c317862b19cb0f74a974ce3a8ae028409c853e8bcb17941984cdb85b242e25efc7650ece2f7a66ac6b90d760cc2667c5df0b0d330e00f813896db1c6c1d1445188a206a40cf8b6c997b12045ad4cab86ae020c70c4ca586ae07d205ac0b5172d327e3838711066132765a8831f173120fe1d9890f107d313e0a48c4e991701fc06546af991632748a086af2269327635686b12271326610681b88db3183436c8586992b254435f4c91a0123c0c0a19112991743e487a86ab21e1321677186ab1db931de2f485af0c1931ce03d8e6704bd319e03c809c98c34f548754c5d829205048184c4f82824052624cef72bb243c261ccedd02823f7a61bc22f14d2120418485e90b0d30d603c954a982b08bc53481f51222138a602c7710e3d2fa64a98bac97af1dbc0cd4bab83ca2e4e0ee81bc972306b40d181f4971b050caa88e59107a00243d5896896db04e40fa4b578b3e36625a9d0f905d63fe244ec5990d56227441a4b4d921e16ca5a5c70b09d52d1602080a09687163c9074b2b85d63e7a592c04d0b5a50da585c53f01412b262088244956352e427f859f12a12aa60768026952f036406b81f4952316442cb8fbe9513245c38e4a6d857e09740134a37863e2d5a516c9e113ba0c8c4f645fb8bf6278a515c1770a09274623e8500939f4f94a928b8c939b2eac1908b6c8bf72c2c2338b10897b12f42fd49bd8c1e133a4dac5df2a71266e01a948a92df09e42e9879c92cb174c8e847ad98d219543d6494b96963f0a495c2eb2271249e24082c89207) (q (ReplayFast.packedGroup 6 0x50cea9f8ca4a7bb14fc96b52a581da150264ac01b0196477a5a8cc950cfe4f72174c2e92549294e5298a5f063a2d428bfc2ab03a245faa18c0a319c7028400c8ce297c71fc456780c7082d2f465e88a1508ce2f8a375c35d0dd5398673a8e609bb701dc6ed4a4b947a0c7c525542785ce440aa12c2a929b950863128cd891df23bc5cb51e7a3ce0fa273cc1eb1cf1507604081f4a83710146908b06a8332d2c38086fb1c41504636f8398a81b0a8c61043fd8b7e0ff2a04cb1f1632119c4f2437b86f64a9295fc10b033a00140134e93891a34da615c3e918562d0a724c2ab03a20ff43a2899e954b2a948804a9f9c9209dc7494a9b8e364afa549ca931536135c54f5253a4a6171aa01d44f2ac14ffe33d86830b0d4fee78282eb1d894fe617182cf1de94fde85782db220512f62cb84bd04594fd60f58c70a7e71f0c05153f18596359a9f7c7150c154fa624f88d4a7cb127cb2053db8eea182a375c5e70dd54f66af98f8aa7ab477c16452c98a561c9288ad46b21d133d667a91149293010c4a452878f02466a8abc2170f020f327d8d15704f23ec2851c3c71b2e0cc284ac1dd250d3ed6203805e857b186415e4fa19ade592212dc25b05393d9631e85608fdf06c40514631a92e555c14e427ba90609ce96487ee84e309e47d040c98c620322137c27104e6428c137913684e709ec139909484e33d947da82711f2d397672e827704da4252064c0c905394f46aea8bbe98cf319c1b2536986621bec3514e2b806200ec7624dbb9b7638ac9b453c3a9922e925a7c3c7078a365c5a7957923120cc41868ca49863477c1664c239862136c61149b98be61d7c4dc4cfb99f63e3a9e0c1b11a4d0f5606b83d4a76b0b3c17190dca76301ec9d4c28f2b154e9e01182f0a73f12748e5539d894a10929c3c37d24cd317662e82e104da3f7a9bdc08d08f1445687882e722294de68ef82caa6e71df43ee53699efe09e487b4b9b924e070c07684aa959f008c22d438d959e2e6c1c68abca1af0b6485e4def9bde0b64175907ea05b435c16c902ca2b309d47df4fb39f6609e48ac5363abe244fa9b0cfa304f245325cacbbf1b862e3a567c38106fe2b3a465cb9b172e14345ca48c9919209e4465535fa26e18f489a504f9faa0b6482753598c8a466caca4b9d940211a45ce5357aa6e27ca9a9d4e11f854d469a88c068a73047c29c535189b2537c5fc4861ac3e21829a7cfdd1f96403c0299010a69b31e4322534985fe0d4c0fa5347a2c209e47e0534585ce0b4c867533d8e7e0a7299bc70b0e0235a2992c6312b694c66a4791a69603119c5804ac383c62b0a0d7d1a724f506960d781a503e913e625884f909592bb657692e8a62f05dc28453158ea21d0c35e530d835606840fa4dc78e9a371a942c56f25094c2e165956d0a81477e07891dea613497430553079a1a245a982c6230b7d4c0688e82db216d24c63bd8930a5eb1a5c35e52f1a5a20f72977d00705b242da976c59f0bd21c0430352eb8b224c0411652e3ab6219747a4c0f501e23d2416344f989f21242944c5e50889304e60984ad0afe10dc24846bf8ee21afa2f2c5e10bc933962f0862d19c92fbe5f79288a403008c2364befa402287c2338beea5c3397c2c8948ca5bf1c0c93f52dd8e9a0bc46534c17982e2efa96ac0ed2b994b462f385e319a94b2e38a8db4a563272c54192ab88d62a02916c6bb24594a7e305877124ba1af2586cb0d1482136c58a528fa51e3082946c03d25194a663b887209ad30ec46b452959f620624816528fa75a17fa946c03500723cea944ca1d17da11a4603527f8e8a1cec35e52798e9a1d1c3348022a4ef2c8c52184db163549c6af18bbea3771dc48dd4cdd83023372936c02308c1497e56c8ba5180e5484607525d8b3e1c2c2f48608a48f30445d3838715b518162bf8604a48b2c844f2846b163d48f691e82e505a63fca91ed0c505b24062916c6b90bd20f72561c1db037129b61128a6c846b4d3411a453983fa14e2556cac3155946762dc919ca32717748c9483f813220fa6bec2971af9384e3b48e12934b01cc4d247958afe1e528dcc66523711d663bb87588a431dd429048e380b6238a710c6030c020aac0e88586882308bc208419783f6065a27ac51109e9169601885a48a7314e471048d38752234a913c2032489378e1c88de29b7f0e0c6df456d876215b23cec2790f39078626d81e0a447082ca2f4bf1a446119c5f884dd14f5488e4e584dd1441486e5008d0b1745485e17282e72015483e5918b1f09ae2c6a6f8c2ab03a237c2906cc89174d481625684b10a4e12426d1cbc517862b145358bbd03f2368a901c3132aba24428fdc073125e32628fac5090926141a475c509092e23aa4a7d55d129d327664e831b2b4547b660483291745478ea3590fc94a70c6c1938a52a3bf03d40fa51db803e05e49a251d98cba0d8a8eac51317890eee3b183ba951f34a480a82d92181233e3b18a8f119d4746341891ca39f183c2684df1923a37c2722c20514c1389625480f307ed305e7228a6a9243180c3b98921122e305a5d9c773045e29a41118e24960f2ecc1984aad955a554c58351c392a2073a8ddc9511b961c0419851b986aa0b1a8d6c0990136009a0abc3a302ae0e6a09ac13512a92d863fa867f039e1d14349892116c146a636f8b60a3331d1c39151938b42) (ReplayFast.packedGroup 6 0x53d680c8fdd1d8e3ce42c88636a7332bec1a150c3a186062c9cc5427a186405a9ccc2d91ee1430e16c90c29c3f0b7ca134b558762387a4e6cb5513994cc69cc8b52a6071c9ca7a5291818e4cc27b1c69d2a793a4e1c893029afb149c749472d8ef61cb212dc76325210306060825a996b0e4c65a45e383ca35f214dc5e305352aa61138aa8999f089466749bb83a20aac4dd4231846207424c5c1d10556262a68ac3531a29395600c8f6291d711f447541978756065a70fc7731c3d2ae61078ab8982b088c60a4c37844e30da27ac1fd09e92d863a88e548c2b01cc5b046138c26185444c559da13a3e7aacdc2e321d12cbe59a8b2f0a222aaaacbd3a926315656124940508451d6697c87590f254276135909caae755cc5a955939a42267a5aac32d16a9563620194e6a903078c0f59480831b55d40c7818d1e6d38062d68e00ab0f091c06482ae9d1f00447475585a7520cc2ac1d52b2b03044c0858026aafb177c94055759ff243cc0c58f7ea89351241c4837f16095126555837d15812a86a248aa0aad326a43f843e18b1a0f82aaec5df1aa24be2a78c52509214dfea2b80a326260b3298cc1e90661410e98c80c893eb27d4500491faa760aba0bcc60b208605e419d891e82f3410c0bc94f1055e091c21285a10086555ca4b81091061410e0bc8c510c1607448218777084a16842509478a087410c0bc94f10686182c1578247084a168402184a10c6231bc708937ea9e3375c8b794f116b5547e23589d882f305e4966815d067610942d082af048e18c2a87c5df25f254fc9ea8d5081eb0b2416380f524a112be117824882f305e43058dd71ace2d4c19782c9058e070c07a9251292e16842564179895e05e2a78c249283b08ec15744af98a207442d0860b29e20fb430485dd2aae375c6b38b5306860c041d885af095603e4a8a4179a086359c5a9917b0686182ca8f8b531ace0c0417f83b11bae182c11081790bbe50742d784af221a1b7c1ad938903e950761d8829b2a1e4de214dc29b2a7d05e62588b531ace0c041d880a31bae182c2d7817926f24db614a82ae82f32d4c6b382ff03a2494415f8179008a009c0e48beea1270214a0e88baa087182c8219093034e00fca2b92fd1bae1b6c0e884250b425452849cd672086515c6eb860b05920b2c1d893132736525c2a5828d0b42092417f8b910961410e821810f212516ce68d8b5b025616ca849c60b26da08444d792fd2ab9411e8499046aabb182c108956922fa388c0df808529ad4db6305852f055e410c3058dd703a24db41a182470a6245f48c28e231c220a7418b8d1b01da095c5f7955d0226009a9b6c2af2086375c3059569230a38449b6957396b645baab4c5310c15559611d938ea087410c3055217a8d6440a5a9d551242e2d4aa29c73d28a5558668d916eaabb090409981c893ab08244ea55539a420d92aa8c2e105be0b8c80e527da4fa0912aa7ce79061d55361218248aa97107caa0d405049136868ef82c492573684495550baa161332a9ec405099944be3cf852d038142fe85f82db225d3c2e78580d31f2954ee904927b05392e765ce8ba4aa6755d455f553183e21d543f8513da02e0bac89e552d880218b422d552b82de0222a92d519058d54762ed83af236605d4a8cc3b1060217a2422c8451f3d24ae4959014aa2f1fc422e862d082d40e675482eb1d79356e6ad9038aa2b54045f7550da372563c6c155019352008c3f854fba88a06eaa7ac45b08ba0154ac2456989b61a2408f8569098153c63ba89172b8922261a191cb25d11476444851ca9d70c041aa8330a9cf26a42305451a01a0bac895531b875e0b120bbc17728a1355e2dc931a98b331646ab43c387861e12a71c4a729b2124295fc1a7257d15ae2b582c6a9c30b143328364a9bf01fc02bc05701955366ae184b0972751ac15c481b88c2206c5c954bfa97e301aa6bc7f117dd017e02f8026a60f4c1c58340e781ce2722a67c2ef0685532e3bd8dca835f06bc20f47d58af653143ea436f8eda0dbaa64c5df044a16f4a028d211ad1531e51d91cb2809530e0f281dd037152460409490a9633314a3394b0a97b461c0e184a8917f186445f5485a90a0cc24d4c0c3135152de02a8460a96308b4a3587df224e4164ad98f06a95f1e6c21554ad88c2030c45d549f97f2537c5fb4e63abae085406d8e6302b1388e39f8e228a87477c2a1549b971e0dfc562548d8e7e16fa708c73d1c2145ae8b58bc0a9170b941739024a90b104431954818112183a0eac5ad03a951e648b8720a8e742f416d912aa8e34dbc5ad8665133d51be4888316a8d30b1c6b354678b3a166c2c8914ea8cb2fac600846914354c1e3a39306a8bf55dca895125a8d644928e6d1cd1a6d516e39e87450e9a2c1a927cb5b0592049c0ac50e18382493c68d4e87a1c23a1a89cc4ad0386359a870c2e705a64382860d0c105ce0b4c86e50c1a2720b6c86054538e8a1d343a88b06810b17740424f499e920b228f5c6fb0b0d24be49791eaa3cf069c585464f835a068c3274af7a3ce17e2525ca4b063a0cac57b435d96460cac52141e98bce0d740f48542a8a311f4284544d971e0ca45e1544986da57ac55f544797c20ca45cb5253809a16b49295441943a023456b4b71807600c47634a37946e0c6c1948b7080bf243c02f543592fa21ea3a7c07f0e9d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x854155915111fe398a3cac15902561e549274895a2523c4c9e4906290ef4a84712483f9b6a375cad6415f83ce07940af47db8f820cfc4d88e288f13454415592708e131d1439d92ec82bf477cad84069a76a01a2077c21501de057c095870905425652384c709042a03bc0af812b03da078c15091bf1b220922384c21501de1b96aeb815e8d8f4f1c485468d8af63782086ca3b049103be077810f042a1a3404d8099021a089c4df410d81de1a3404c809b021e043410a93cb02b226fc09389a5044a161431381b7095659d42488db7078237341cd88c319be37bc028895f0d5609346ad854912811a360778255821e0952280c26b04da252a260c58d098103be077811102a6085428080730d1a39bc6d98e628d1b03bc2808073021a04442508e632cea054c8608e870a92085419d8db328921e2233ad15505b6434a280c3c101de04240888153042a48841cc83af07ca36cc28043e5875e089c1a9893307c914067318a29044a4ee2132d3c7249a099437285008cc3457c16d90de8b07182c628947881df095410a80ef00e601044df807b02b2049c966923310ee04346b394e1249d158e2d09496867f39ecafe4255a59a582a077c3c1067e0fb410a92cd01de08943ed89be81df0cfc966821502b20e641a283eb0556373457d93cb246621dc1d1946925fa1bb408683ed0542091c1b48129063204ec74f82270562493c2c181c30c8e1984ab5806b0956142c384956d08924844346808b08460fcc12a80ee89831aac33a4255819a09541f780010f42468c2b182eb0981158e8148c291fc113068b0826d2151095606682550456130400087a10ac618f41368eb5191d158e2b186ab05d640c22b1d155215641e41e98e00898307141368c8484ab0aac066822b04aa00043d387ab116a22ac33a85611cbe18f483c4255838a18f460641c59da20bac79740ef842a056408b92cd246621dc9e5821502760aac066883f2a3603bc1f780010f421b1c43287e1005e08b42b1859704aa429a077c8d90d561a9c57780ef1a76071440a889510da15542608b2891b323642c88dc11de23b4a46cc7e70fc61e6c8f080011e4238dc797483f85562ccc41f8b3687df3cb41758ece867f0854966923310ee2bec19d833f0ae615dc1f793d5137e3a7c3edc07b01b50436252810d02b90f469c88b2e821b043425285a3067f08548df9056821b127c25285a3042a48cc0ac81270252043449e849f021a1294919833f238e168c46c433f8676043424f84a52cea1b849668215246621dc0ac81272b622462086c33f094a4b3410a923310ee056409395b102520fb424f84990cfe19ec8de92fd07a2469495d8a65235a189c4b18977136626ec086894087a30cec9668215246621dc0ac81272b620c642d182ab07a2546c60443d1842a056408b92cd246621dc9e58ba316ce265456b8bf717fe07f4ab78167105220b44099589170e496c9dc948f144e4e9c5a38e3517d90cfe252821502b204a40939233093e168c3ed893d0fb60f442529233259a0fb424f8499042a25849e38503128a0cfc1ce8073137e01f406d49458a8e4b3410a923302b24ddc4a249618fb6129424f85470dc24b3410a923302b2251610a8877024e56c419d8919955a0e8ca1347db87a212949668215246621dc0ac81272b6204a424f84990cfe46f43ed91a5257629948d6862712f626dc4b393a312891f6e1e8867f093e12949198499237a1f6c10a92cd06320aac19d8549181a20fe3b58ba718062b6c0b38c75263d1f6e2a384a5093e168c3ed8215246605640938129107e246449ed2bb235a161446c4919a4661b848e388d986821a1241fd2cd042a48cc43b8159024e56c481647db87a212949668215246621dc0ac81272b62127c24c867f237a151c816805118350f4619d87db094a48cc24f86a50b461a148e3821507da16144df939707a205649e5831911b10f4619d86a5259a0854919887702b2049cad883190cd61a148e383d08fb712949668215246621dc0ac81272b624f2c1f68319093e126433591bd06760f4426b88d9175a469495d883f272e26143ed8973135a24f49d1896091b3135c3b388d92bae2e7c5698bf5011653e246cc91915a50f469668215246621dc0ac93cb0ece40b469483d110fe20a446691f91c262d8a1e8c129024e0f4446c939781324aea532c3971759271e1fa89c694070fd4532820114054c8608783a2a39f4e5c1db4f6d84da3db259ac28d144d2c16180836294cb0fd44e38a649557541c4ac40ef81de2c149908aaa95eb09b48484aef95de370c57a46238c463432244c01f0912473a593cb35164e27ba2b3cd3d0acd06b605181ad16152a8e301860115462d52a39d0c116b624aa96ad2d5124d4d169a29472ab5f013411955ad98a21a8c92e546998a2375caab86a3193d4e661ff8acea6370e6ca344a6394c627824e3c209138d0eee1c283baa3d70eb49cc4927a636249a8f3c0a3007e479a63cc5e923d5067e0cf811496031d346328317026631e2531cb0116091a7e03b80ca82f71a7c0bd4a5794ae298aad5d231212a0222777cf2905b63bba776cf2505b63bb2ad3cfb705b63dd29bbd3771821286650e84d71431568e2898a22ab071044122553da2fa560aa46c73d29194aa610392a901a91e3e3c78a1c991703dc8604297852e322a936c40124d9) (ReplayFast.packedGroup 6 0x294153816d158e2ab403982a1048e28a4aeb831900f20aac30583c31a1e48543a48425084624ac2a4913d0a660fb41f584930ae602fc0e492b3080205dc6108861215915ce155860b00f258845268861144e308493f91f487870aac3058ac7155a343c1e184250e910f0ea5a82ab158e2ab43058d0f0e92359c03c8343060224ac99d90970172087403995d700f20fb4249888b09a20afc12f886124ed05b605282a1048e0a9c0b683c3296a1094aeb815703ba1e221e1c16d0d4a0e8c80995d702ae02fc0ee839b145252d41e1857324fe23c4155860b0d4a404c51495d722ca01e4066849307da31c44458da901f6169c1a89621149a4b3c19f8e29028616442e488a90f36018c280804d1f8915ce62c849318e10f0e155860b2bae055c05f839b22ca03344d68351134a58820b6c39b2bae01e41a18d8511e2055c05f80bb0172077415580cd0c1605b4022888b057e23b4610857282db0aac1cd95d700f20d0c6c288f10746404c0ab80bf017607740b683c30cea225467982bf07da222a33ac079068605b469e84231c0916165488fc31f823d644df8ebc8ae70e6c6c291651af22254a558cdf04c633e42c885cf009e4f8c031863d0f424d4c33a91a3285905b61d1852d2025029603c82ab014a15cc15382470b0a05b41a1887703461c94708929e90ef14c45d6416d80e6035c04c809b041e0aac4888a97172210fc0b687251c22375cabf458585420a9c05285730132026c0db839521d64fac2c28337096243ac0db81a101ae083c03c8877130e0fac27c48778ee206dc29782ab0ca226dc47986d524e1161603c834312220bfc313895f1bde093449c4573814a0a9c15085730b0a0cdc10780d71ace1b8e6d08f4902e21b8c43b83648b0b01cc06b80990136083c03c834312222e4421f8d67221a12aa2b9c2a1054e02942c283370b0a50f40d080d702ae026404d820f00f225ec46c822723be3d2430789bb0ae613e24bdc22515c6183c2b884f9000a2cca46cc39b24fe219a2c2c39b01ae055c04c809b00f20d0c488857d0b0215dc2c288f11c96256c39d874705e2460c17944f9884646fa052c8d909f2029419b80d901ae1dc4155944b1ace3d244938dd70e3d029627c88d9054e03646b3807906860bfc29f932d014a010421293d1125525068208941213113e646c8b5f054e0cdc06b80d909f21fd47a444f98fea2b7c34a839900f21bcca25897b0272010427c8a9696bf236403c82a7048e035c06c839906864d2403c834318ca4cb41cc82ab0de6512c4bd8011008210949388c132a2d25ee5e6897a966f01ec99a497b814a01ec9dc48d9854e2cdc46c8b5f01b2035c1508aad12f60cdc6d088710a661b8489e497b955a01e41a1897b05fe42ca5afcaad00f252d499d834305fe2a5c8c7897b884a0aac305897a966f23646b34b33a1422b8a597c46d24e12ca603c80f6958f083c5634afb89261342563ca2903712126a0385a110921e4c68240a78b6a029a54ccacd17322f6c6ec8be694cb01e4155914b2c4259345224a3385ae242a513cc1d196e56824ddc05b0271261e0028987137612aa4dbc0d9008246fc5e6856f152e00144db8416937f18f459249bb898e04e24dbc4c7095526ce5618545158610fa4d8c2ff01de07d24d2c903067e269471449ad99f252ac66f89a58b56013c0318591184d26365f694ed168d262660885f31819261e67b944a930b2b3456384db146525ee3a48d0e92ef1a5456f4973817602fc7428c828dd74de418b448189021bac198496baa5e1af4493801b194d197e26285b90cbe1a8a38fc73f0e8e1c7a4b3c72f0d65258ea9f8ca90a8925862cb95f522e9252e6d08b5b0cca15fc70d49458df6105a44acc65277a10621e1c713078521de5718c730afe3d220b0c59d02c120fe111805d004d201603995528f2b38a43e0859d29511b9698e81948d0b3a7c1af43f7845e29a4997926109c509561178a690bd21c443838c9f0526521210ac073122e4a62077c08306b6528c9bc4079842a01e40878255013602644df91ab024e03bc9e589a5036e0fdc725815d0b0a4814335833b1b9a0e6c2ad842512890f9e7058b0884ab095403cd57101de109410a83e723de1b9403c80731bbe01f440290952a2e0a84155815d24620924122856f0af62d6c73392710ab6559c342956087cf03bc21283e689ab0b4c1738ef487cf1b9426a811102a6035c03c80ef042a04ec19d824712e236cc1f38e6f10ed0f9e0fa83e705724f2462f44d58dca01e410a8afb24664f2c077813b05560d0419d824705421e546398e6710ee44e491e883f09a921de51c925b07191a361be83891579135644a863d16262dfc5af82b3135501e61538078887b0c6c1948b7280f313541cc83af00f21b9410a80d705422014918843d0d1a3a7a26ac07902b90f963fe8e9e85e70bcc11840798dca035c26a86e500f601e400f801101de0cec74f83992b62070c1f284ac89ab21dc26a86e4928b25ac4c489872446263243bc21527960cec1cc83af07461b94077821502b248cc3ca8d87024e4ee41508c2115c621dc2bf94f0927b55743c9468d8d1a2d6a46cc2a707451b9646c82150dc9236610a88d925fa488449e49419db62a64848493d80e6398a48cce6b1809242e12f826100323a1246cc8d901de109247fc1cf0e7a1d14a4e930e91b3)) (q (ReplayFast.packedGroup 6 0x51824bdc3ff09062bcc230497787fe1cfc3a689fa92e3053c278496b8bba344a4b1c2631d3d257e8fe83c292b709dcb0e494b89ba08146fa814a929301e49568a44928b0b14163801f294525069be958492773ccc1368f44927324e45d18203150124e61058e4491ff2e8c1938a8091e71cfc8cc48f19bd2402a476c1130376010425448d982ba08644a445cb8a3e12142e5855d0e8a549a445c45b08c207ac849487786620c0436147db806a08b23d6c02f28291e56a9f87f08e2714f458384908dcb5014a5b82448da72f04503846917711b4658989e308d62c422f3d4831e2d14066a382751d1912eeae98acc88ef0fb402243d580f20f521e1c119066e0a9c05282ab08ee0f0c25d8a29048e0a849958dd718a22d6c280955d24b61b44107852f0bcd1b460668425147225048bc826b161112ee052811908ee0f0c15586750366182c735929887870cdc153807905564f04aeb8a2905424cac6eb87110e362d6c94e83e5041e4d0c25d80db2c12524464f92dd0786107c3c443e59d1e0f92280c4a10b42085223bc1190da2246423b820f0a0204643698425296a1e22369c0a508ee067404c820f05421b44039850102320cdc15382ab019a035ca3383e3129646b421280472c6e1d249a294231e251b460528477036214040da820f2676179e21287888a0311dc1078119066e02941558043277e179caeb8a292686036c15086d10a02258c43096208a0304640528477036a1404363d27f2c91140608c80a508ee083c2f380db017228a4aeb84bb054e49fc28045e7814a046423b93bf008601e41078337055602640d8819d00e6035c54b83e30c1e26eca978423165d11de08c82a7014a179c212824708ee23fc15580cd155a1d248948f1302d2418a23bc079084a52d423b82ab07460e643b886df2cae2514a978b2e8ceb01e469345e78232029403c94b5054e126c02184a1022a31bc93f80eb2c92141437083a31d0d161624286e082db1cf4669411bab3a1aacb0b411982da029403c82ab2bae28a4153824705420d0c08d860b1bae04641079343097614bc06d80b929221ff4a1f93131a3622541e1841f07cd0f0e2d09416823305b4155811b1bae182c03c82a70686029415082471452575c18c8e8f265a1ff408c92511a360c5c1e18e10823328a403c82a11d1e1ff41538e9f18de010c155860b265a046421293d0823301e41508e8f0ffa0a9c74f8c6f008600a45b683690556182c9968a31063204642128ac5172a2f0c5c78a6b0a1e1b4c2c28bbc823705b40528a292bae046c10784bb01b602e42f3865580e656022f3c16d0236083c06d80b91452575c25d8079054e0d0c0528247036a179c9358317044e56022f3d5d7054e091c03c8343041e036c05c839b1b0a14064789580823701e40b682a7068602941238319023614041e180a502da0a9c12382a100f20d0c08d85011d1e0bbc51482ab0e4a1e14556865529622184131958b04be179c58283308cab126c02191cb18de322a280c0792bae4ab4964873d062e31bc021933b0a3e10946d1411b80f20a9c18c9221265a046c1e1c50b0942125c21288891729046e03c82a724424cb41cc86df06d20a8412395d701fa0c64066871d07861d6c63795030052010c28087db0f2a046c2128369054e01e45c793d1244d140603c8a31198e1b1a0b6c50100e6029401f80791a4e25c404c8079054e05b454b4525855610d2280c0a500f24f021b7cb2b1e71074e0e993952529074e80a8f97031644ca0b6c9110685029605281d302da0a9c1b785011ace109451482ab07d614942498655265a01e448c8343239603da32acdd70e1e525c30492512a49149639284ab292e4944886450180f24cb460b897727a10dbe49581d3814a0a9c0b68a2900f20aac292836f0e22375c91f842508461684a4b86091d3e16042ee9519274e19d20a6c6090bba4e9a08cc0790556033456b8ba31502301c4cb8b47076e04043b68619105220b4412814d244e1f1c3e7880103a6046c08c943b050e018c32a87a086df02940b6836f0a62404a1b7c16d014a0a9c1cc86df00f2091c150932d146214941b48a292bae0aac1b78425084621dc445850b0e261bec2808ad9146a2b5c23284d915a21eb4569450190ee0c6403c8501017e4acc07b88f32a5e0fac19b87f515be0bc44ad86871842310c15886e52c220edc414882d10261f3c46c8a7d26ca295246ccb8b09b237fc17c8b6e8dcb2e8c5408bff076e0404372450180f20aac52695a102020edc41688250f9e20040ca8501131a136451388f32cae2fd2445c07905560334b2483c301ee540c1ff8e29067e293473881430d56072243bc0790556588485687ad817e4aca1b7c3990dbe01e4518836922ca0c6415586c706de2afc56c8a3515ae11949c38ad10a162de4b248c4d15b60784569436f86d20c6403c82ab0f5a142c1b79387174a5564530436f80f20aac6038ba306de2a023d6c6df2bae01e41e19503259d1b1e03c82ab019a2a9c57f893b14862bac59083b70eda1864414882d104a55543e387cf1002074c08d811928761eb4143467592d60d0a292c0a502da4cb42b98369054e28a418c807914622e3c1db8829105a1f1c3e78ac506d22efc5358dff02022ef462985250b0b1b1c2428bba8ae7083c3c443c3a4d65924a7f41c9a2ca161413c903e82db) (q (ReplayFast.packedGroup 6 0x129415c83b1230e29a411781ed0e86077c3a883ad049234a45c9849d09464f84268855d107a20d43d588a51a760d0c05a86a506fa397c6f64d3b94d207b41d783ad027646ac2158a3918bd34a66a581e7075a06c474f4cd39c9a3a5a5c9c4a5172532667539438986348cc64c4be7841a48cc0de4adf821e37321b3c17106cd0d7e0b8947106bd26ee12b82ae8537116c14d845c93070a2c1244367a5c60d9a0cfc1e303ce3292075c0eb033d160e3bb8cd2829b09545148089829a1abc2c18e231c2201cc12a82ab189a260caee94bb292e10941f69481091224cc26980891cb1160e12a82ab0e0e1c442c195df23fa0a84aee84231bae31e40a686a12a810536aee85832bbe0aac6eb814d15be108a4afcf0505b63b922c1c95f04ab289c21282ab0b06375c2d086090b0205341f68bcd0e220aac124825516c2108a2c1c6af0b06036461886af1376035c711807305561cec150939b1a52375c69d842508460fb447a925517cd34ee0398d3b08da0bc466c8b53007e4afc9514d3ba4f6108a694c24918631abc4dd83c28b0701cc15595dd0b052f9e8ef8c3117ce0c1c29f4d13a0a64452682c07905562934ad0832d1ce10536155814c8d5f10941f685a119e6108c02e85310a561c6c3878a2719a6241403982ab1bae32aca4b93a7160e2a843574cf3944e0922357c6af1ce1334e10d83cc944f0f0c1d68a26996f32dc13c82771e9d32de83182751ead31a601a826b18d132ae2ee8dbc9953440431e90fe985b30b45a94c8fabce420a641c03525c130f61019460960f227c9284a2d87f213fa060c58712520302512c73d0602249a49ec53f00f60bfca3848498efe0aac0e8893d1092180c38a86011b9524f649e877f236a077c15581d11092180c30087050c822c1a424c77f0f86147c90991b503ee142c2f6838d109124f6aa1924090932f145de92c5171d193e6d3864f01451ede253879f09551ebea5694ba8eb31b64390860c8db3176c36c46d1803e004412b883087cb23d451d43d5854e0d0a1acc59f2c5a557c66a8db484a71ff497c85df01220b3c16c8253055e075469488f085030a04ace8f9f127a0d5c2d09344850308bc04881d5059e0b6412991fd07863722129c0790bbe32ac6a2953f01b6083c10d83e50786402a0eac2af07820922048c09120a243942c883591dea00bc02681d51efa034cb4183570f1a2c943d090cf04d609d413c8635232e41fc86490e7290647cc2d0827f0eb20aba0eac7af02760a047fb90e5012241442d68ef50b2232dc86481d50c6a171ca4388ab04fe1fa46e0827704d2094c87341d5a1ca3bd43d7813b05023fdc04890510b5a32dc864859103aa171ca4388ab04fe1fa41ea8dc104ee439a0ead0e51dea1ebc09d82811fee0244828802f196e432401f804d06b2164431e90e707aa09fc0ea8269257241fa1eac7af02760a047fb8091196e43241ac8da5055e4e6c124907f067a09a40bc83d50da206cc46a47afa1ca024482885ad1dea01341ac859108561eb43d087ab232e22ac9c09483232a171c2e4827f21ce18d418f939b055e42ec83f83c104d24322140d0e5012241442d68ef506b2164407e82e12176359c1e087af08561e843d591971156520c14085c68f5f3bd40a190dc86b34374066809120a243942d685911b4a3bd4017804d00c61eac45585c9187a1a9408c90ba86af034c0b44253a73641fa048d0e501220a2c83f827f0b223bd412390bb053e0a8411d83571efa32a413587db0fbe1f8443288a504a615942e486a514590d5e04882a10546091c85d828b20fe0a4c1708ff7191e09a48649413196e13bc86e84ff2cea336451240b78b2202dc6e0409199a633cc7be8ca9006a43942c882472176323c13c827504d6341487390c920fe0d5ca4a8c8306b23a3c0c091a501221ebc3db88a5107a344c73e86351092433a1accda519e63df46478d0504ea4324135907f04f2439c2ef94951a523bd41238c8306b242ec8728079055e13fc31a86d724164e2c73686a124f64342694c35906ae0e441e283c71d1e50cc0958d82991f3bd412390bb1a5243946e087e70f36323a694ccf319063df2689d0e50b225a1486e4d0584f209ac87392f920fd0f561ea940299e733cc123916e99f31a5c35f4cf780f2028a679ccf300f21fbc669c24719a642ea679c247217632dc669c2e11fed32de6d281b107aa4f32647cc8f000132a6038806f21aa208483f49bf81a626fa647c14921b928b60698a2c990b0a8c3fe4c8381a63bd263ad3cd036205540a993dc988726a495a42679252099a613c7730c89307696687f0982755242448e5897cf009c12082cc87eb0fd41df481b9036474a5d6d48b28a12e4602687ac97174214136910696ff515c1654b738dbe53f25b7d4fb038108fe11f829c847b08f41574b63927e0d0a5afc2af0522092232ac929055d05be0df816f0ca92cce1548342869f0d3c1a1413580e604d48c24b2f8e9a1d54711925d11e52cae01a93fd0fb52c4e83282db20912c1619d82ae95e741144d64adfa4f60922566c26b2115289e03c83c313f70ec498a834282fb05f46db85ef03e902163428db7010926ee3a1874b0e4126dea2b8830935b07040e98aa692f7070c9e3937492ef25dc4bd46eb887e1baa4d2c4a311a9107624d841c932f092c1178282930f080c26d8689065a) (ReplayFast.packedGroup 6 0x9ce01785ad0b2201341398357047208dc7a382ef04fe51ac6c98c7d18c635dc805863d0d4a04ec1a1903f11e24e6c1348fe486070c0c183900b07cf0b3c048436d970640aa042c0d30f21019e301836d00ce1e7c1f880130c82021438a871b0e0a180c3008773055607446b489271acd02161b6860300ce0fc41518641001e1e7c3b98085049208bc5d98a691592340c3808b52810b0db4301806707e2004415187fd05521904009800f0576180415581d1048e02141f38b5515461ad409b841287cf180c1f880110ffa0214320800f0f3e18043b982ab03a212cc20984b512a20f9a25ac4b50a36327c0e044b58ea2079c0ef81bb0a3512ce301879f0c021dcc15581d128a612cc36b81df03da4f2c84f834289671c04b2b83e7acfe4a4c1a140858c82180c1f880130ee60f9c49384b326261a14042935a896719043018601055607448e1860307e2004c162800f0f3e0d0c25982ab03a247ac966869908c112ce38387011acd0f9e30183f1002618043b982ab03a22d546b486b523263402033c0670a621c6c38a836d057618043b982ab07ce0aa4151864109ee4b546a884b287cf019c29887050e361c541b682bb0c0618043b982ab03a20a8c32082a91ad20f9c25988772486139a259d243147245e21f3d2d51aa1019e1b682bb0c0618043b982ab03a212cc15186410552091c03383e70e0e1c5c1cc8d69075e12d44a8834325261af435b85868d7b14f43db46b7875e15ec37d8c8b251e02148ed897b11750f9e30186010ee60aac31a87590b4e490ca4d8f911bca3e6a033c6030c021dcc0338759038246142bd810b07ce1ad62bd82ab03a233b49de84b505950f9e087852f0ee62d6c1a18d510cfe49d41f340678c0618043b982ab03a218d438387171ad2019c64f89510686198695d810f2465019e53482b92856019c63e8e6f281e3a7228dc6030c021dcc25a83a10b7e1d6227bc6410a3512ce15d836d0966180430184f70c820aa464e851b9766092227bc2ab03a2254433f8e30896f0c9c53544b3961212dc58482ab140e17b415182a916762e3c055820709ee14bc5df928b104a200440c851b096513de1558a07161218d49218ac51f160e246f28e830b5216c2259c181262613dc5be888709661caa28dcb3b0496482ca768bb889ef1bb49898b7d049a4b4c28d9088896f0aac7c08f6124860a8c905852f2cfd0db6212819183220a8c32084230e9609220c8c6410c02180c15581d10d7a470c18c84a11046126c25280fd07da0aec3b982a90546091c211836d075e12d436f93c728361a1c67685b91aae38449b484f71eee46941b48dd3010a058c0f287f1055618d40ad921b28121da48c88829104a233440081910d6a1adcad38eed00561f5406989f31b72285a0c8c15b232220b43e7882503221aac3308549288254120c8ca19074a54dc10380ab0f321c4c2a494411f5e064425b8ae08e2735040698eee86db180430182ab03a2470c411877325f227ec08783990eb210040ad921b28120db438949fb8c0618043b982ab03a227ec1a192a516aa33b46b4831708021b74b178e788fab034c5ec46bd8d7a0a8c32084230e972ecca0246c38ee60aac0e8927b00ba31043128d6905462b2235ec6010556074430191c30d7a1dcc3208423260e1b0a389c11b20891b0e320877328321c4c361865f1aae12ac38d8d668d871dcc25a8c9f0d86359a389c6030c021dcc15581d116aa33b46b48c770dba1f5425546bd8c06180415581d1238619a6534822f076247ac12442bb8556515c05185310576079c0ef875514d21af40de822f0e2e019c3288975287e19a42bd8d0d1ed519a615d86bd0556028c29881e703be06f403389750eaa07c43b986510fe20ec4a2b89270e2e1d2c3a88da71c4219a424384918832108a15dc6410556028c29894570c0618043b981d123860aec3288ce30962333454d84a909224cdc38989091665338e15d86510c020aac0e886032386028c15485311b4e1dcc0d8803f2b02043c3ac86db0af650fc1518ce31a760d0c99b94e299c70aac051852f0492090ca028c8b88b659fa15dc2bb0849124615580a30a62515c30186010ee607442588ccd09524ffc6ad871285770aac05185310ee62d144ba804100ee50fc2488b0b19c60aec645810f17ce1c5c2554ce38a62180c30082ab03a22484a2d8f63193e126c69a4c8b855601042488b0b168a01ec05193130c02074430191c30a5e14c43b98ce319861d6469a93370af6346c645449185562d1403d80a312ea50fc30081d10c06470c297853128ae1dcc0ed81a7035608343ac857b24d21244255933701ea03dc5474ce38556028c0e88d7319c5356e3b986dd082209223b0c6cf0a1a1d826a5c1e503ba06ea1d0c39907420eb464f4759855607449ff875887f7475c61b938e83df468c8d0804f089607bc1fd4d3b9726069c29f8137068534a61b98324862349ec188484190824232187c133061d3116419883d106a465c3d58c449727022c69d84e71a52022c69d84e71726352c04882d31bf1352e0458d3b09ce0b6c1738d7e9a77077c3a191b5000634ec40881ed0ea2126c6a584d11652028a6a5c1ed07620eb46a3d1ab068534ee5c99314902312bc53446bd8d7a2e4c1d783b110224cc235ec2ab172607b43a183b10ea20eb435e83432356028a5c9d39d0006)))) (q (q (ReplayFast.packedGroup 6 0x7be02781ee91d358841559408888702044d484428acf159c47449599982472c16449559cde32f2342c7170d0924860398b068183008406041c98b2e07220cfc1e5033d1abe38a86ae91e32e4c63a4267844a099a389cb9323cd12260098488803b007438941e98e7607a221ac775086922ee3a68a24911f0e4c57348878186592a0afc1d902bd21a65018547138d0a5e02a82968f8b4ae410dc2ab0435027601f809d034e2e4c3e247d78416151c518807913a91b9e3738d148f97004472a47bb8b1630aa3dbc02317c51e662ec951c8f2b00fc95f47598b2a2bda0bac3af02e91d2e1d690a28e57083c4aa4713801e5632383d1bf225d1b0e2bf95248d7b2e4c9ee41e98e8e07a2303c2ab043646cc93986068d6f51ac7c044358dba536a1e1c6cf14190bee1a084fe843710d42d280790bbe525caee928105f6036c10d83c309fe53749e881228d3345dc2c38243059106360c695751f12062480243c38b4a35141e146859a8a2d2c32e828f2ab916962cf9496864b0eb419282a716120aa43058dd70c760cbc2d2916b043e0a7ca87450d978a14345de45a5864a16941c48373158a4c4c5be4325854e4c8c5848a0706d20e4c5be829f05522cec5e0846b064a2efcb3d8bbc8c7748a48b545a58b4a0a9c3058bc10146281c297846b177d16966eb860b054e45ac29792431ebe48a414f8b3b065e03d4126927316f915f62d08cab274d146e26884cf0b72105227ac5a128c5103e34084fe87eb050c5c8414f8c5a053c28d845b0816103c17891a707ea13dc27a453b8c7a365227ac33d055d10ae53989c908d629d21fac62d2a62053c2b7857d0af246ec306414fa34e54b431682f108b60fcc20587f1015207740f581590a360c6427a80170af62eec29d863b029e142c1fa832f05520f0421586850b4a2f7c3b58be48d0b2c4472e92cb28e516961048555112621ac23585a487eb1ad41fa82091b8615549948698829f18b43f881dd03d6056428d83192a5a116c2058bbb0a761a140a786b58d6a1d9c3b48b968d6b2f843b78b98829f18b43f881dd03d6056428d8319234e54b4178845b07e6102c05484f5177614ec3428017029e18ea34ccb992a26297a1facbe114e62e5ca89957707e9053e5c78bc314d62efc0a783f48d0b469ca96862d05e2116c1f9840b0fe202a40ee81eb02b2146c18c84f50af60cbc1e0842b17562bcca2782c9151d18ee18c80a91426272450789f1023e544c1028767075621bc434882f0f961f5c44783f5029615544ff850b03060f045d589d68a7718b43f881dd08b60fcc178952d0abe46d4909875b0a76284c4ff89c91422544cabb8e088a772e3c10383bf105221ac29d45a594ea544c5f2453b9786544c53544f5a5d246d42ac92fd24264b043ad851f130a2eec27a8b9909b6297a27ac53b074a270c1df8829104a21ac2d2816709ea1e6408f8a788b4b2f6ca898a708a3718b422d85bd049113de3bc934c896b0bac8a744b38efe4d32215c62d0af230843ca4273a47232fc2f5405384e640fc029902509663b4c81e84b5107a1fa42158dc0896b40f40298d61204910ae769903d04e640fc13b901d04da3f9425a898327d610ac80543038b1e0c0a139c053204a1674769827320162d4c167809109ee3d1c069835723ba3f5c7f2828b136913de02984138a2a12c2140c60b1bae515ca3f80a284e73b4c25a903c84a7471c4ac405380a63b4a0e4c07122ea25942e98279165614444b04053882640fc1398053195640aa029d03d00a637043f387b503920a047a34053a07a014c209903f03923d1c1398d2304d609d47f2901d0bbe0a2ca9c825283df01c401580d303de510a209d03d082612d48054413a07a0c6431e8412839340f427b81c90c7a168481f41c9808209cc31e81c9207d13de81e8413096b091c0294413a06640f4139900b02ba13fc358814915390c0ea1180070b4909ce139903f0826409418184b38a6a3d1a181d03d1da6014c123900b05460c0c7f293eb16a610ae16783510121104e2098f4706063f94139903f0c6a0a8c610896f2055104e1818fe505560db602092b8860709cc81f85d51da618d41368d9484e73b4c81e805305460aa481e864105560744123859104e6409c2de940516aa402c6918b53059e0c0c1cd80911aca0c2436b4273a07a3b4c1398f470c6a324c45191a128fa1124225836c84e740f4769863500a6034c73690270b7a09ca18ec52f014509ce81e827304d609d47f2901d048e0a2c80589b507cd09ce2c88d230fb61f9c3da883b1cfa4094139902b0503266c0698ed284e7168411185dd1956183432089210d8508e62c8863d23621e7211bc27f019a07520e4c65112ea182c6eb860904aa218c2c080a5a8ae5452029c02f1fae16b42c8804d00a63d1c0698b252bce1e3403186351fca072413a87a10bbe40748cb823704fe54e41404053805e3f5c2d68591009a014c81f863d232a2c94a4388a3115222ac066827f232e1e6c3f4823908563704177813b063a09dc805901d11e20d0ca5081d480a73f5c1399025008200bc2d68591009a16844ba863b20563f941e9807500a6409c2098269014a09fca4387bb0c6a0374aab8830882700bc026878d292603343ef80a323464b0461484492811029612489750b42348c80e8e0f014a2d1405181d500ee4c3423d88e30dad) (q (ReplayFast.packedGroup 6 0xec6a0291cb24f50a6e9d68c21053506b680c81ad20360ec479c823984724bfc8ba43b1876240441d6900d03de139e02086da876306b480d863d1d8e0eb480681ef0ba636543ce826d1e720db47ee43ad9d8e06b480d85952032358441a88a5075a3f2c1d7c63d1d050eb680a81ad2036091c7fc863d2d090a96136945483df07bc06b80d91d8e00bc06681ad2036406431e8e951cda3f2c80783ad04da3f7403d88210516091c152825f280a1fb493d43ad835a406c2cb80cd299a313c1238ff883df06b480d85971d8e00bc79c8279054253d43ed8c21238240420d6cec700e607bc79c83ad0b4225d402086510f8a3f740d69017075e3fe41d882ab0c8619040518da701421f0c66c88e900ce0a8c99c93571c9233ac1268b810f1d0ec602089750b4201cc6eb96050c16218c48280a510c625d417885831a090ebe0f78f39075a25d403985a1008219440d690170f8a3f741d78c512c0a182c36c886324aa0ec42a4901487632c7c5c3824d048e2d1c15089b6875f000c0f78f39075a25d403985a1008219440d687c51fba0aac32186410146369c0508cd90f86254c4748067048e0a8c99c860d269e4d5c67588050bd210641268b85098a347a0d6c003084606b44b080a328ae14c472b860b2672540432186d911c631e21d6d019201a0ebc2128247075a3f2a1d7d00d2032163c7fc83af189e52a20f7c08b29ea139c02983b10b4215d480881ef201e525cabe802b011618d4321864108f6266c93d828b0b7a091c2fec3fb280915d6a068caa89cf034c80c83b10b421644015808b29ea139c80793e303de18d4655901089cf000c80c84e71f962c9431a87090f261a1438586fb199d139e2ef8073292a16f446b80830b0e34848ec43b1a03216440458073201a034c1ab94231f9653d4023828b292a177c97c801f048e0ec21d9d3e71c7a136ca3a43af87be3b1c1d78fcb1b263fe421283ac875f3b1c1d780d31e710ec67fc8b53059e167c34c8fe8875f4f840668835114a20cc8d1859d16e20f7c2a583b11686324c2d3900f0006152c7ee80730146515c1d98449185240442ee9401075e114c97986430a82359c1fc8b57134d0ece02e842508290ec67ee80cd0c6a0ebc808846918510ebe36d94010026375c4b592f327e10eb67638d61107a2dc441a88a50f5620cc8cb858f009a16b4a3b82ef064a2aea1d0c04318dd0ae615c827504f2450a15ccfc304ee3e7a0f6c5110d9e209c462924a83bf29fc5418a35139626e454341cf8e521bda0ded1230a6a44da0acc3ab117d00de533883e8007000c408402980e2174c8f44003805200dc0e784a503da1d0c0ef8751093e1264a05855d09a2000c0ac92e90cfe06f20f3c02f25c106f60e783af03be079c1d6839b06f6379c0de88b080530ebc1d9802907420ec415c8ea304f209b466b93eb1ae90ec664382b91d463a746e087e1114a29a42d691948743139c01483a118f600bc15c8e9719a615d41d8822c8aeb0ebc1d9827904da332c9f58d6c87631f8c8f083b111ca3a2a1d8c03709420bac68b43a187420ec41758c4a876339bc71643a1805e29a402685ad09ce0ec41d68003262a1aac2e488a906861e6c2ba42cd8fc2229431e87368573073cb33803680530ae401480370082010c31a82cd14d2323468b8c4b0faa014a166c037008200a416682d90741139e2c88d8c874329a464d8c571b361f5404842cd80261cca15cc2b9006e01040e781df0f1245aa15dc4a1037d07c64e68a571519073e15d83a1172629a411781ed075e07c41d68c99019a50a412481cf02ae0dec6f98ded18be18f474a41cf8762326403c83ad06861d440e742bb87422e4c15d94390c16095433f866885770e845c983af07620aac15d94571cae0b341d783ad06f60e6c67782d91afd0e8653483af0eaa077c0f38751075a139c8fe85fd0f4a351464b94390c6a332c2c8873711561fa46e0826919420e846bd839b0c961c6c73781ba8f4b47f464c45fda3fa50e427380d3005629a402680630f4a1ec48fe8c990c6a17f2378c06709e917f66a280d3005629a474a8c691ad9139e8fe8c99188e47f463d8d4518aa50e431a84e711561fa42c8826b0fb5139e53485910e6d0ae63a181df236900de37884e70bfa00dc15c8c4b0f7a14d464047bd9af60bac64346f18bfa00dc7378c570de232046bd82db190d1bc62738535057117f62fe84e789ce1ef46708b930c97335c16d8c9a806f00dc2fe87bd19c22e4c66b82e7194117f615c835714d100de01b8d4518f60ae401e8c5f18aa09a4a4987e7107617f45c989d5188d17f662f82e5189500de01b85fd011609e44b345fd99c22e4c650827719a100de53485fd0b5a0ae41e7803709ce1ef4670803d29262e4c3ef87e319ae328464d8cd123c21bc43258e3b18b632ca01bc2b9006e31fc2fe49d58b1e39f22fec2b9075e0eb46f68e9719a6165401e8277045a1f8c8f085fd0dda0dea3dec7bd1659259e13a8d591be51ef65c98ce08f671db4ab747a784ee09a47f1408f92ce57ea004c0d3001101864d4845c801700ac0a180098016018400380090f66023a005c7a70f4a1ef43d8800b0209271e8e28104938707f4a2e49b39d9a2a9a0d6cc35152e06b24cdcf3920321f547e54985a98626ca4b3c27715e9259604c819d12222a5a394c72912cd258615586af0c15) (ReplayFast.packedGroup 6 0x2aa22dfc22716c616fc536858688c71974108888f26220b2a09ac52f0cba089c09a9313111e2dcc157828b04b2161ca46916b08022fba09ac65d16fd029638587010b3e014419886d72aad01462cf80670e2e1c5402881c1094a118ca4b9045084a2c22028c0670cae1c5c03987150cfe01440d3819d007e029406b8751000604d462886a2814b014401f881b2802019c32b871700e6167c29780a480a318c41538631103650043a682f100f2019c23186870cfe19ac2978051149a56841948c3c8c63019c2cf94970e2e1c5469a8bab08c6195c49f82af0c6208ec9bf8a8e927f14bc108853f168a10948b5481b8cae1d3438b80730e2a50fc6a183f90bba16e424e881b03811fd608792e888c7019c32b871700e6167c38a867f0a5e525c23185b907f21fd449f89bd01ee103420383a8937b0704039953c8e57035c395493f8e9a1c5c03986570b720fe438a867f0fea14bc03393d1127e12945d587f101ee101c3958bee927f01cc29780f7098a132c20384a92b02026438947f58e2e1c543fa446380ce25ac033859f0cfe3144a4b874d0e2e1c54297893f137a00fc04d8bab08c62fba4dec74d00ce167ca4b867f0a5e1c5438b8c51127e26f415380a11bb62fba4dec74d00ce14bc4de82af0e4e2fba4dec52f1baa2b8249fc65700e607048be952b093a044cac089bd127e1a8a583c2ab03a22472313c27f0c4e24a20acc28f2af1005e00b8158832f005c0cb4af7802e4d52469c01711a51f6600b87d883af005c0eb4739802e1ce24f5c70d0e060cc24f4caa92405278602685ad1889277e4f089eb13be27a4692939295eb446416d90b495cf1cec3b98d788d23126c918850489230aac0e8881116a2124440894b90556074455894570bba028c6d385df0d2e32fc3bc8927055248e49df8cbf10ce1a446538ae188460ea2348ccd90fe2116c3ca8e528923204415581d1156212442ee80a3277e167c24f842529721a543498691055607443db967e9023124457086778ef21ae42f4859f0556074433b891d10212b86248859f0ef21ae4564c5e90c1912463bc82ab03a22b243288b45112e595c6d38bdd19b21242564d27f0c820aac36b86910d2a028ca2b8ac919b2028401f92049593028c21293bf2cfd172e2e5873d0e761cca378c6f11955095612a8650957702fc3959342956b0c341828248954751ac77c4a9d99da1b5a238d62908e11936225864c8feb043c5f3467d8fea19f254dc63d0f751936a3e804f0c99215e3b4885713852a5e2cb92bd04592a360e882af1252394253ac293055d2896512872494e3478471b4a6984f224ea533d03104f23cfa11fc23f055d28e651c805314af0b640484a3985b634ba512d4110e3918be6e482eb1fb609ac79b423f8c5e08fa50fc389020206b24b2c9d915a211a456c40038006259250dc0032a4524f6001893c8c9f000c327474f80061d3a508c0031b551bae00186ea9407000c5a7417d800605f24a0c003128104d60018134930b000c4c2411980060462445c003111527f6001950c90ef000c43b49b1800626c24fdc00326911b8e00186e281df000c0774481800612024ebc00325e1273600194ea9373000c63c49b7800635ca4d7c0032861269e00195969337000c849497980064c624b3c00318b11e5600187948a87000c2a1496180062c2a0f4c00303d1256e0019368924b000c9bc491b80062e6a472c0032511234600191de834b000c0d2472b80061caa384c0030e1122fe00192d09163000c98645e580061792450c003261121fe0018c9e903f000c9164811800646ea3eac00319491f4e00190ea8f7b000c6c747b1800634223d2c0031b5d1e4e0018db288a3000c22847878006360a3bbc00319a91dbe001881e8eab000c63b475180062a5a3a0c0030e81001600180048df7000c37d46d780061b5a331c0030cc517a600185e88b5f000c2d74545800615122a0c0030a8114fe001853e8a7b000c29e44eb800613aa271c00309c511fe001847e81e7000c0794431800610c23a1c00312350f8e00183e28663000c19841f5800607d2399d385090a5852394c00305560744238843127fd1bde16782e11fe51b6e58a832b1481155617180528a6f000c985801f192903fe07f85f7156a0ce434b80792972507207fc5370efa1a5c07f453786721a5c56f93c5074510be0619580875313b4938437396f63c8a08ec2a7023905ae10281f915ad0476197811d13f22da4235880316cd047619d811d02cb272c54188032555047619e811d10064e3208ec6f7023a0ea4197833b067a1b6c3bb8373143e200c60396230a6e1d9c16e88930aaa142c0b28ad9072e0a7c10889af26222cbc5a48c01124e02ac8d287d302d62e220b2c08d071230ec3c38c0102c605944bd842f17110dce1b986f7840a08040fc8a1d0a5e27621b9c80322d61d94345832f067a1b6c18c877707820f2414f83730146256c37b8ad728820e240808f9d1e72109425281788def005c3b2868b023a0ea423584dd13e6276416e8619020222844a588d10d92142c4bc4373935e14c45979311124e469437b846b13e6286c4fe861906e64eda37bca1d168e2ffc6948b868db7200c9224699ab7a21fc60341fd83f607f4530807914011a1618d8a548cd30c9c43a421984322492325c11f0ede1364aaa435980060d622bac95305a9))) (q (ReplayFast.packedGroup 6 0x7de55381f715b910ce56b886315b62b5c9098add155a1be4ab38a3524262afc10184332c811be656c885515b91ace3598d6315ad1ace154837790ee2b620fbc12d15a60aac2af88230efe27640fb821f0a16147c55f8ad5074a1d8c1c289070d9e4b1441288270bda23146e2866b1b165284308837715b504b60968ad9055654d441189d9157e142c28f89070ec60e1456a88270d9e231437c866b0b8a492c56d412d92ee2b443af8abf025a1acc51a475f92ee2b443a9846913b11ace2f98203070a11a44ec933b0867142c28f92c515a9073e3af8433119a073c35988e10e6a576a219c75f116e237c219412d903a01e44ec887d15ae04b420ec46b15b104b669f841d2a862b5c966807913b204b423392b315a1207603c89d907fe2074568487daa8621f44bb8ac490fb01e44b2487780f2547a42ac5f3154d207622480cd12ca119caa18ad690372ef443e8ac48feb1dd4949478f855607445ee474f894e14f4a71469f80aa1a7a391c8b1098e12a2385cebb04ee3ac2373d2e92b525444af0465588c207ac2694631a22621546ca46278942129438e45b39e7a4f7c79a4555828a33fa279c02f16e9118e3c78d3708832764ad18a1c872f0b842aa437f861a07d218ad1cb1072475a17ec1590a82007c49f88d082f703040088019003e1d3c4908a8a826b04041bf81ac81eb26c497140f1854e19fc03c834305fe03d409a830122f603c415580cd01822284b00817b011e3984a11804d05db3a6c723417b80f219fc1a180f501b2035c17f865d124a10fc9968a3106320ac43358aa715fe0dfc0bd40f580f219fc1a183010556030432e822701ea1c54385859f0e0216944dc929d0662008c2118f8d208a13ca07ac2a101e2197411380f518421a0c9d3932d026310941d440f58182218407a8a8b0dbe28a41b240f58cfe01e41a1831901820ac433580ed057e2b1c9968a31154205ea078c0c10cba04c43b886b901e20b2407a801f134d04c62d18079018219741a18499093e129417f80f1239637ec39d870b02624ba48df8266826301e41f680f7026204d4133c8c9135904d606c80d701de1d42098caf301b2035c92a892481e319fc95682ff06020aac0608499093e129415091cb11422cbc39186df1c8232c43a88b2915e5030632e82270e2e1c3438c944502621a0c33f80f10782030403c929d06860c0417f89eb0046099c212849923962ca409a88e8818303c412386830e321c3438b865d044e0304a5e95c1139a24dc48e81d481e303c4212813081e3126417691cb0cba511438c91bd0e2e030415384a50cfe1c34113954d27fe0bf4165839901e21f4c6c442fd854e4a7403c839506a20bf418a8e5b0876341407b8e38862b03dc96742fda53a207474c8949221d0bb632e94450e3212648de871701820a9c386929d00f219fc92b8d3114a21d441a2839506a22ddc74c8eff1f12445c46d9088858f0c1c17f824882631c6438b87031dc204c2133c65d06a228bc00f8266826b1d4496741318cba04c4164801b1a620e4c38c870d0e2e1c0ca5e80c100f20d0c12482a12b0504c609889eb06120c0412441318d061c5c09880c10e321974113891d12523854ae041318e1a0a9c1638719253a01e497482ab0cba511438b82270d06008c1768249060e0a6409a8751259e207409842ed8e1a0a9c1638719253a01e4974865d288a1c5c17f875105da0e5454a8d8885db0aaca8192cf09e50b1e8e5865d01f254a438687031a7a1bec35089eb044e1c5c38c8683126e1ca401182af253a0ea20bdcaa714862bfc08091cf05d904c688791131f0e072488440c18262197406082cb003e0b1c8868a950b460a5438680cb044e472c17e8929004614dc38687190aae19fc8b3817b04410bf632e80c1058e0b2c381870d0262007c54a82950196138443b815d10c644348e5839902f70a7c12f80f7259e4912098c0c101962702060c5a30cba089c23180c0819309241519582818303244f5865d288a1c6406080f9237a0afc00f80130b46089c33f886307e205ec098945307fe1b9a0bdcd570d4615e4222845b17dd032632e83930b46089c32a40c18cba0b24060839306a2168c32e94450e321c34381822705fa0c54157817b0192189c2c385eb0932110218ac5a30b650bf61c982fc81830e4c2d180c105fb0bf418483070fe90306113865d0b461c0c38680c107260abc48e89cd049103060bd80c0852b032c05141358e1a1c0c1138411061217949ff40cb826a0e54065865d0596007c16387191a321c343818cb913d621dc1848248819704d432e839505960b1c00d801f0e1a1c0c1cb80cb060221dc4a08295062a1a0c54643158cba089c8e84295852a18c49b640cb8cba04d41ca82c7059604bc00d801f0e1a0e5c40d88b1137627ac18a829326da466c06549bb826a0e5432e82cb003e0b1c097881b116224fc11386831b8d24fe146825e903704d41ca8a950cba1c645b781dd0596089c163812f003e0e5c29786830fea1d346e3825f0546535a3fac65d044e27ac18a891d14e904d634181348c63189406545bf86fa0bb209ac1350b6719741138463923a309a09ac5310cfe19749878463026a07048c38a95093a044c98991cb0c6234b40e08113262618c48be85b311e64c3c11382470b7e4c4c0e0852f055e09642c384090fea232458446319376) (q (ReplayFast.packedGroup 6 0x1bc1ab946b1fb63f2413a94951ff2021c3e4845780ea3ffa225d4971fb50f66152863d200d0a962258f3707be0f64152900687b3112c79b84571fb6152c7e483d9200d115e2258f3707be51ac136826920123fe428a900727c220d445285610d4a132c258406f80de167413584568897401c6748ec50b1e034c23989d5106a229441e87ab0ac25a0ca5480070092012c26e894b040a216c0c38af6854b0a9480443d99c5631f2152cffb0c7a162c9f0883d106e1fa48f082a51fb63b141ec844a8b13525c0339498816f402476290070c7a08e479b8041016e3ff412495df00ba13c47ff85d30a7636547ed82772572260c9938ff90642501205bc0b71cda09b406692b91fb515361a88a388997153438b86410c861e921ecc595118e20d4452803d200e092431e888d0f7615842b8857f0dda0f62225cffb28da09b42258fda89730a7cac1444b96a628e4140c351178e01ec6fe857f127e0b2ca228925002604bc3a8898e80eb19f4029859b16a628e403a80d31e6e0a04804863d0a763f6c1a88dfd27d60bbc1458ea11f910a060698f3705021a247ed428181a63cdc21382811ff9109ea17844b109a210a140c515019a12c428a85a10082028c5a282811c1e2f3427f81ab267e01dc36b900302ba07d426580f680eb19f4017842700a6166c5a98a390c9a3ff425c90090b1a11248d389b51fb601d42eb86370ba23cdc2c48ffa897300bc5a98a3900a618f411c853b17b23cdc7ed84b91f91163633e802f0c9a3ff4029859b16a628e42c68f3723ba3f6c1a88e1902b2007c2a082cb0e22190c302458d96a628e42c6868986a259722c6c67d0b123fec0b48fc9084a59ba2c4cb531472014c0208bcd09fe400c12486ab088e1d44510453b8bae09b429d448b93d64a121c6cadf07450bee051924307460e347588f9b1f2e18d42c48f9f113a16343558f910ac2122c7c982eb05b606b47b883a105460bec36045898146490c1d1838d1d623e6c7cb86350b123e4c2d5848b0ac2171c352858b0d663e72245c04f114622a48d0879b09161a247ca46b39cae4e0a2c4c0a324860e8c1c68eb10c6a0a8c3598cad0d8216242c5860d1f391b067cb86c105de3a847a7824714763dfc9a586b115311b06a028c9d1e9e3dfc39b8343115204eca5746b39d623e5c31a86a510121584a0288a91e9e1e6c41d804d12d206b42528d611f211a264b481ad093a126c7cf889d1f2119f61cb93fa8ab7484c5f744f1808201f402e85bd0446357c050872b12a603644b982a11829111e183940505420a8c6eb937f0c15107606985970fb61e443f3800723ed0dde1038201147d0c468eb84190b720c421a5c3770cfe0d2a207c3770cfe1dc418c8d4d0d821a5c5294051a61e014470841a38346026c04c89110ea10dde18c8d4d06e90c3e120830e86431f4c09791ac82df083c9888073235a05bc0e042dd8dda18d43058a430be603241c782dd1396028c17bc08d07463e7216ec6ed0c6a182c52185f3019229846ce8827118a0e3c16e86fd0cd60e8c1718a2721ed0b76285851326762a02137c51f104507de58d8bfd29a62fd20f0d1ff120d05ae03390f9025b019c61340c9825a2b4c06481f7157e09bc56b816b15b211ac0f0840f13b105ae0fb8abf02d603240968ad30d1209bc56b87d709ae51843358dc30a16257456e806708e109be0b581f7157e03243b4826f146a01e44ec8207077e209c462855b15ba2ab433996750a16147c6e28ad484df03243b4816b025a2b4c10183bf158a20a443584472a2507de0b580c9025a2b4c3598a3509b62a9c0fb82a915b209bc559832f10062b7430585f3222509be06486b3146a0a9c4ec8201025a2b4c1548ad90eca07dc55384db05ba200c46a88df15ba142c339838b231907de56b82f703ed05ae064816b065628d20b5c16b06520322096c12d158907de1548ad882d71acc55f412d82d627640968ad708ce5934568412d90c604b20b5c2ab02d61cfc6268deb265a04b656e812d154d05ae06482ab15b21d9403c8a35255a2b5c0b58deb09ba0a9c55f84f110520b74b0c8ab2819307dc1908377146a2b1437c8adb09b22b4c34a826f0192151c513956307fe37aa190c41d13b20c84207c07914690c86137831901922b640fb854715b619f455f8e0910522b146f5886b066e2acc21183f307fe1d7a137c0c915b207dc190846b04de2762190c377146a03240fb8ac50a8e2b6c49184d915a6103c6f589432ca509be33e8abf06ee28d40648ad903ee09bc55983211c122b14414886b0a8e2b6c6f58cbf084631341f9875fa5b62b4a37cc9d9083b07dc064841c84df09bc33ec1f701922b6417bc2a72a3d09be33e8adb01922b640fb85471bd611ac56289d90d2e0a8465f93c5084a0bc417b8aa71abe30841d1826e8cfb07dc2a38377146a032426c8ad3158a58646f54433a4721e1a1bbc1f706ee032615481f715b62afc2198ad10c4a032418c928b10522b143e388132ca62b4c1a08337146a2acc62982d926c90326064843315a2189455f81f715b6248c42e85ed154e2d4456e8e5726720e1468894b924ce2b543a2850b145a4d72064c43315a218940fb8adb01920d0451a84d915a6594c56240c995b620243bc9239158a268406444338556276423381f795b62b5c2198ac51246208c0fb867d0c02180c32089510b5d) (ReplayFast.packedGroup 6 0x1cc474815b0cfe124427a9339293227442ca47138a92411a387c07324c601ec0ce81a71552009c639828d07c51c1672e92b911911bf60d682e125051bee9b186f984ee4562360c1ad04ee40ea357c0792452455c8b540298056162c01446898fb2201c143463b8fe24fd43db4637894a06b2318c1c11d9a0322301c217113621ec9714601a4f255a22e6c07903a225f423d44e980f22c12231c3c11af10f66ac3891e86b30d640e884250b4213d499c849b13a2182c41184630dc20aa431a85cd048e488455683d888c70d64212849b094a1734085824703a210942d0860b055213d499c89d1104618d436c94990dae22ec6bc886706f60f642318f0b218242fc2748ae48b9b0d6421285a103a2028c30593390db21c4c087881105520d0c18286d686b30aac1ac8a26888f125438d8447055218ea223c5cb0e2a13fc52884468b971c6c03987050b96180c3008a9c8b97125438d87150b9605e4295916a8b971c5467c42cb803e1b4416545838c822d522b6d3ab17c9125638286af0e361c3c38a8495088e160c2e684e100f2294a2a5d3a70751125603c84470e36160c1ba44478e2a13fc2988447092a490c0518cfb17851256223871509fe048c03c852b27a1111e38a84ff00ce1c6c357817886e31f5c0ff8ac086231894096430d80f229aa091cefd2222048c889863d061a12bc82a82391f0e0c4488485d30a763654843827700f60a2c878825f06a20f94882942f233e39a2188c82106e238e48f1430d8246444c1869109084a0dc411c8f86861b048c88985d3061a109431e86310a76010495c9086824712bc82a84471f0e034c24a84230246579c84341238b7a048c66785df00ba0a2c46b940522ee0c449058608892b111c7c380d3005612bc82a8591092a421c4108983043644244f1864d20fa44144da8d98892b18dc7c34447895e41542a59087088e194424a90f104d2478a24ac4af20aa048c2c884470ca243f4017854b210e088c6b08833107a20d48d091a30f562294a0f9105147659bc2248c2922121774229860d28a621fa223c54b210e0c34212841908462d140518041091209a487885190362111c460807489135024a10924486e3048c273830d237d0d8e015858b137d0c368888efd0846109412482a100ba5014186911304723e1c06c80d709e2442429d908700f62cdc12f856d06210c36124842508464444066821b210e0c34af38f86861b0aac02080d92656095405289050f2622846eb830d233906569dd868903a2218c9609213236a156439e873b092a134424491cb03c60dc40ca82e92b620d8a1b8c369032b156424a91b50e7a48d48e5921325821a24335855f10c6172c4bb80c914a214441b88b9d032a303c5f9846914451a262ac875300f2128c960868883bf077c52146898d120c6439683748d13218c55680c90cd6172c2888101074606b2288ca61150e307c53f4195865a270c41388c50d4a0e1c3448511032a23da344c5cb177a25dca3285cb18020e1c19689c3104e231499d850b0ce6463458e4195a426218c2e58371065a270c41687cf05d606521b8c181174e30449238d9d105a1f3c1b88c028b97147c2e54605841a043c9e545d78ed21d8c61944fb94d224ec1358fe284cb111427d84fd04ca239a2e8c1410286443a29ccbb914d603245de8b8f140e2eec5e280ad0a7116e6430836505d24d044ef459583821b84823458f9956581422d4505945214122c6c099122222c22a0c33106aa1502292cc0f08d6302a28cc7d30356258228ac0670c11132e17282e700a511ce13c841c87cf0b8c1f3445784920a84213444b8e2e3a7ca8c891a8833577421184250896019c21195dd084a112c411855f03ba19043bf8755054613d423d84270492108c29292132bba109422595431046157c0ee86410efe1d5415184f508f6109c72b94990b72084c05181db03b20e8c40282e908ae329c20c86a10685115e21284a1035a45942118fb5093e115c35282eb20ca3e7c84e92e12281115e3a2895b0602359a225d6050a4a484c1578457089647cc9ed855688af182c3ba87150aad112e2928cab234e07440bc877b2996146493f86fb0bbe54ea213d27b098a0ec2209c60b27de1c6c0bc43d9a0be44ec7cc8f0f268200d474a42558556095430543578f6a1efc0c589c686431de46d6423791fa23ea0bec59704f22caa05bcab52b0501d611b8f3702fa3fec05b85a112ea3ffc02087c51fb63b1480384271ffa400c124822300ba16f436c8075093e12648028a2b200215242748bff10460a96431860a80eb05f47fd82371e6e02dc4ba8fff00ea401a05bc17d016e3fea11bcec5200e034c0be8ffb047240242d082490b220a947368ffd0c6e08dc7ed82a30c82190ca6492f8854b18d411bc59102fa3fec11c90090b4218dc225417d82fa0a84152863507b2402480383571e6e51ac9f08833232e11cc7ed82691ff208dc28a83df0642507420987090e2e52f46bc4321853e05f61ec90091c560d5c15290070b1e3b1479b946b27c253047fe86351066465c2398fdb04d23fe411b805d0a2a0f7ca02817d055e12c449a84ca82fb088c1ab8f37200e0f6480480d701b20a9c1908399074605f438b940108ad08de9f08833232e401c7628fc902d208dca4144739d8a4e6c2a5827f29063f221abc3d920123b1480382a50c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x48dc77f408980260224153842309fe129424c8cbf2472092415083b1280a0bc405f8d5309e2575c9a18157155a127c6248c4f0c610226a5a84ff094a0574009842300d232fc42c9239149a0bc405f8401054e092415084f10dca208452195d71aa6055c43040238dc24b9c7d440158046053c31d401380d248e427f85a3094a12649e983f1093e003c0088013002a022408d813d926a1df425c8248823713fc33f815d0cd648e408d873d027a196c8e58c1702ea34cc0e08313145e13ba0bac0c918d6074a09ec15d024601d460b8c710e661d5c37080c9155a3bfc2e88510823732fc91c86c509c21a5432d8c170245022627f849f094a05749e993bf12624fa4064865b18d60632034c11b02ea13fc044811b00d20aac3208635046205d45a89339083212942d0949909ea23e424886a5027a127c24c875313a22bcc60e8595215905d608d80690c8616840ba86b90cee2b220bac069023604f404486350462190c32085a1112e1b646e5861525ea1a142ef81750d86359a08dc1d700d20a8c154813d0556022431a82310c8619042d0819107da1bc434281830d6618342f485db08324ce472b949903ee256c32f919d2732101c255940902b64c5c3278533208a564c1bd811a83ef54646b341d780d202240eb81910d65075e03482a3027a022432185a1032218342f4818304925014184916e8307108c04441779432288209ec0690112047608e85a11c1e1b5c28a83690c8619042f682a9027a526472b841902ee202434a8d7907460ac42b58adf1272196c12487771236142c0c18ba317422ea47ec876083070edc0fb882910264d945b592c516c905de044841900d204f499c8e570b421834a4c82a9023a383c36b864302ee1a8c0c181d701ee08561ba812283af54642314183866a09220bbc08900d20474124813d0112106403482a91cae168428a86350462383c36b86a107da4ce4342922f0846197c203919d02ee12ac6a38532827b019c034411d8b42383c36b82a90546019c2d09499084616847079405061235e2044c08900d218d411885a10f3e05741f8800f0c86190415582a9054604b437882491cae4ce41228c3707f60f943db87972582208c28f8538811316848df879f00d2190c32082ab0112047415482a3025a1bc430685db027a124c58482fb0f3252243838e0a827b2bcc4118b090e262efa08ec5a107e200446428068811316842c485a107e2004c70780690dae019c45d846280d3168404495571956060c09e85a10112182c628818304aa129410a8563023a375c2d095570c160224628818304aa129410a887f0ac6075c1a486a30fde010c655844b134601a2225c1d1055e507441880ed2a9d0d2604483d8823b1c4430495571bae0744123811d151a07540f289570895095620c808903a216846558dd7069209521ecc4191bae168465581d106934e645f742559bae1684aab860b04aa21fc628856301121c5c0eb86a322ce01a62b180890c1631442d095570e2e21fc0eb841901ee375c351842307b20d240ea830900d10d26904834887b304741ec42558832060c65585a12aae31446eb860b0112074410a80a50192028c0e98bef2732307433f80f6842b08540bc41838b42555c628860b0112158c38a85af0306104c0ebc4ff0d2a04741ec84228307218c8b5413d8da64f3c8b540898b4232acaab82f126560a8415380790ac64cb449c8607092a0224ad08a4d11d20e94193812300ea48ec09e81431df63bfc2a48bed180e2d1c22695e5049a20b45c381d72626060c0644089894a022412a8a2881131684044879e8c0f4cac9968cab0b42555c17882a700f2289c07880a50e2e129430380c9154207bc0808a4c8e4701ecac8470b8e1609e413a8f128dd7007c03d883082d70aac0e8816a8dcf29c43f1469380ea0b9487b43ad85c20b7c1d6468589420d62334c4951bf510f651b846b087a2d6418f8bb48baf462c95785d68cb721d433486848c5b3eec13590a48aef1a4c982452382a605540fa44efa59e2c2220bd52f0c5218b41ee43db944a0e8a191c5a30cba2c1a0e5c3e715e903ce62e812280b306dc0d581b1058e0c8c0e5804109ce46fc9e9851901ae15dc2558cf300b203cc8d64323836e4cfc153916a839706c4163807d064601e40e583db259a057409482af048e105c73b928f05390c8e0db81ab034206c419185230e461ef2191c1b7267e0b1c3e2928f064613bc32d874914a6048c3aa91168cb719fc7d044ef836e13bc96f8ee089df06dc99f81ab073645ac1d48a2701ae11b43a3836686474cfc191834309534f4409142c78556504c41184e700fa13bc3e28e892c520aa439484a9058e057412494b90546196c97486e7098e148c45883a28cb73a24a5c94dd02450b1e3e4807d055613bca0984e70952196c3e296291d121ca41548823074606ac1518247184235e407c95b1058e202437585231a7a3812081ca7914e6297c537810314ed1f26155941309ce01f427784b08f8b01f444289750f8a0aac03381d1267233c23e2c5dd0c1215dc6288975110a01f467845158bba145430647bb9e0609dc55b8ef705023b9416c84df00e91a5e34b894e806f4e3c01b95488f2f45ac695967e80530f4c01447938f2e2c823c3c56308491d8eb0b826904ea3da23afc45d19ca11823aac549177d1d4e24c84a50b42) (q (ReplayFast.packedGroup 6 0x2d740f683391c0907b608c8971066e2f0a085c0f3075207448b581df02e618942308797110e077406395810376042c19288111c09042e312888726b221643c08e0481e70ea40e8916b03be05cc312810b01e658c4086846103ba2eac16381ba81e70ea40e8916b03be042c31281ed08c2221c0f580c7125e2c2414d933901e60462085c6250216044c08694e683db074408681df82e618943f984851a72140c3a2873b08720f5cac0840b08fa21e425540598a1a151c2a4850b177a143c064805902d645aa02cc97f00b107361538b8e80b301e420783a9017e016409187f108ba16d431493ff144d0166a47820f01b650048e4809b0af216045848e5d0b1a01620c9c3c103230f9c6ae418d93da0c7c4ee416593122c8a0a5c71f0cf64742095c89311221f1c3e6814b039a064a08cc18d1506046454381df05ba0644540818d1506119408c8a87031a2a0c0958191031a29ec9588191150207b412581df14c2083c0b280bf2726209c3fd80db011609f452141ed83da083c10a819115020634541846522a229ea10ac18d15060464543812b03220634526808b0322077c49c8a6115020464543818d1506244c10a8a4f08d6272c107809b013202fc52183850ff2096c52e8827087e231448884c314fe4bcc6db81b712f5085615081ed831a064495841df8322063415392b083234b0406481910232063430589cb03da2a0c5438a4303be028c2f9808d0a3e3eea0c8d4b503222a120f6c119150e4b0428588d5031a0b745414191a582032408c8a87242629841c38d9d267607b428f8a7e82cb04640c88a86823329ac431818d25620854126818d023203dc1298a4c823308540b283750231094e1298c4d2bba555a08cc215049a0464091424d90c619fc0b2824d06862a040b28a610cd62a149118a7d0d4204dc0c68a6b22c62932126ca8102ca2a140c68a6b14c219ac9118a7d14860df49c988251032095412680a5055e032cab291a514aa2974953937114fd09565408165150a06345358a610cd6488c53e89130cf61a0c12a896b2732293212ac16514c20dd4521837d031a2a0c12a90f7153e36ec2f8807b01461eec72d80cd295243a212ac16506ea0324530866b150a488c53e8a4306fa4e4c41687cf031a2a0c38c80c10732475c52a868b10ae095431e8cda84ab03f424e8653278e29fa129cc4d2c8e0ffc3a68b790c52229ca854165831a0a9c0b2424d84a6093436f8395133e086cb15425384a619ac2978a81031a08545428913244629f433d8683149a0ffc900424d849a094e1538a60849b14bc52e818d06d629341078a5d0696454452182a1144e293c16b824d2102423c9e0823185d601d210ac2530462085452e42538cfe094c51384fe84a7085452e86df01921dc40c68a83139619fc1298419086a1c7465a8a7f0a16298452181670eda36fa129c18d256108c636f83950cfe074c6024215842a14c473581d31dc1085633f81d3042a2a040c68a83123208c4530846b054e272a118c345076a0e6210ac771083219fc2958e6b0e39075e8d282ab019646a20c6c2a9031a0dd4404865a831b063454082ab1396119c53d8625025a244c535818d150229840eb8dc30a160aac4e5846714f630bc61f842502e6471c4d0806907da0facb148ce7155635f421b844324d9075e0c68a8114d60aac0eb80f717e207de71f83ff00d2106a0ebc91317ba1de4535864503a701a42124191870a290a0c6c18d14f64f5c20c8a6a831b0aac4e58a61040e064454281d300460c64a2e8825100201a405684490ed218d452182a325ee293c0c680c9014636e4125833f011a237454894cf1d41074e2128a6a832329ac48984190641060e1c1808d04f9055e0a18074825717cc52140238026008c09581570306108c9e8418d9396293c6c08a7a8307048c0ab82a90046004c0bac42329b9055e09582a90046004c0ab873d26d6108c7ad8123084651320abc023084604ac034813da33613b2095c2ab0efe4fccaa1813d02560aa431a823100d21dfc32292f7128e0e8a09ec06927ae0aa415186350026290c5918b190f262bfc5758377015a0cb4a2e861f104a2004257828882570aa4009806906ea36ea011c13d025604f41558022827b01a4151824927ae208c24983b08257004c03483a90c4a04ac23082a91d12195484a8f5b042904ae00982a904920a8ca63849b02ba02269e882148047022412482a9054601a4b1481d10026108c02e85bd280a008c1ba812301ee331caa293a511ea0fac1f6891d0b0e29b42f584f116ed008e04482a30492108ca02805d055201a4b148e89027648c40ae918102564b6402189e90936028c26882b107624d3425086910b9a1dcc04383a3004616e2044c1d1002601a48b58bef271a108c20083ff011203dc0bb94bf246205741f592e709421d9423580fd094a032412993a103f62ffc31e87d102ce14943928a89078e32248f6959901a63c02044c013271a048c09e831f065202244d189f523d904f60918013271a0cac958411b9c522ddc0a084fa811327e45b3846b16d1004e0348cbf10b213fc252815d0112004c9f292b0802702240e884ff094a0574009842300d232fc42c84992472092402e811b027a196c49888ff064e27d208dc069197e216427f84a52472004c09180750aaa050c780863d07da241424f96411456) (ReplayFast.packedGroup 6 0x196432e91b6877f048c54f914a877b052408c43bb859e3fc21c3ce0318710d7e71492cf02922dda1a4c10f19ed03ee9e48e6080bf48cc03c81d100be243c07d43479cba4fac46442a580e601042ba41f3887a4e2a0b9c7a7035905be36a9206816b00d4a534067854a18d415486430c8201a41af80670e36390c5b6839b03021f0c29383471ede02d446194672956213c66f8b8d113a014a05ac9cd0385019e1af8069054a0a8c32086430552019c1c3833703e60a94154882302de019c1af838707360d241558069084a05cc4348369048e190432181d1063217b4335859f09d60ef435c877707fa1e8c36488cb016a233c2058bd0870f0a94411816f00ce0d7c034842502e6091c320864305521e9497494d9077e0d0c2a08c6486930a94033835f00d20a8c320864305520cdc1a481f3894e49fc2e294d90a7a3f9c0f994e286930a94154882302de019c1af839b055601a4212817310d20da412386410c860c642f6866b09d60ef435c87770aee1e8c3648387016a102c47783bb17a105be0b782a506be0aac478849100d2190432187b1245e12c20b7c069084a0d241ec8bc506be0a94034842502e6190415482ab03a205bc4db8342869301a41eb84b106920d7a1ebc6ed054a0aa4034835f048e1904321839b07f60f5c1a4c59f06910fee4e6895487af519cad390cb1dda35c483882db20990d7e1eb83d9054a01a421281730546091c3208643055218d418c93391cae0ef4a3383fb06861244b1b840f06be1ff400f8927085e45e21afd6370302106c1af94c303822b0c98d81ad28a210fc2858b8d04262e521afc35f26de10be9a28d711625106e1b7947122f1103e7838f111d063b5a1fdc33705de01a415283d71cae4ce41de946707b210940b982470c860aa431a87c32c6e4f4482e8f0d1d4244d21ecc2a500ce01a421282a505520aac17d42ad818e10bc6a540b5816a233c15643d780ce0a921dec2a50556074440f9382854b0f641eb8425077a16840e882a50f0e2fbc6eb8c512c0a1b642c7958707960cf4197895a87b30f5c21283bd07b106761ff819c87e300140a98d2687af0a941de916a877f37dc1a143bd829a0a94513859f1d22375c4b5854a870f2bf458b92c5161d0dde1e4822086431dc46b5416f8a5e45ac298806702dd05ce1c3820d0c820c840b98d2b111624543e2890882e70ddc1c381730c8208349e587bd025a4ce2190c38725820ea20b9c387258208340f181e502e6266c190438780ce0aa403c82fa86ef019c03c810f05520bea0cbc77d032d0d6630580a501450d2638b860d0bb20d1e38b8fbd0d650ce6a1a84608327064c8bc40b9841e079405c80bb2b0206ea196c20328be5172194c5710afe17745674233809a347411941f1938a273c23481f0864f09e47b6424d8b2e580a0a6c425029a0c9c1558dd71d222284126845708450536155814d0c150c9e5138425055632ac211932b0e2a37ec38b8b2f05e21c5c15382ab1142238c38a8b2f0542109c3808777043603c41b080a500f212941a18aa1112a06b437990c31bd5089619e93728367085c19d91ee834f0f1415740f381e628e20cec19d08b503ce17180f2833b581420d419792a21b120b3c167032d054e03c815502a61af20b7c67f08e104962c892528207043c6184061948a304c8a54005807e069c0ce81b303623324030816f262201cc0878005084610943ca84a509360fac112807d00f612243008bef054605ac19383b106b20d0c72e8c6501ed001601f81a7033a06cc0d88cc900c205bc9888073021e03f4002958100ee01f4190916a800b01cc002810329ce26a420b8b6282072f2c477816b0bf60df419383430d6a3e3469e94e9024a040a193c779092245fca50416fa62201cc087816f126600145b1875f15c10c8623d83a880c30cbc0d882a9034e06cc9888cc900e6043c01f80610f2a026403e853f198645ac0398c430ab501860d881a703664c44039803f08460a9c190806100fa369cac04321854e0aa46648bca863f2f4c1a14313a24e4164783830d8b5a0d1a185c62d04da09e47b342dda462138a0dec1bd1f2d0b466108faa858f09dcaf8414b80e6052a018c03118f909961458a0284b7004437541d7872a075a03fc07f127d07f606088ac8197029406541f9807a13ca0cfc1f903f903be0ec819e803b0794077401b8036007212ac1ab1421094e01087ca849b0aac2be4225834e24f210ac3e727ed03be0ec80ee83db08944eb41df8a9a2d4a097c92706121502085c30b03e903ce029809105a228e202cc56d1425005e079830d054e2e3c19380f30a1601640858017158a0a9c5c7830d0dba153c2a482ab17821ecc41687cf10521f1ca4d8101024a50ec5dd808b090a1412085c01723aa2b1200bc547075203cc00b846d0a1601640b987471afa25fc5848a1b021604cc69b84751a7201e42a48b5d1776328c437882f025e2f141de81cc825f14a4207928b171d005e28585470752016407980bf025e153c2a4897f002d04be3f88747258d005e1558bc1041e05cc00283f30752286c21c843708a62aec0858a3b177635f409786c916ba099496d868f167621b400b410ba35a4d0a079c5470a1645ac0b58547075245ac0e880590a9e15442a4850b140e2f1428980c903be2eec079810b07e60aa418c8547171e0efc414886b25b6))) (q (ReplayFast.packedGroup 6 0xd0428283b5289a022431a80c710c208241308f7f21ee42042ea879c84c30ed4044963706d6526a104c089018e218428283b504120984b1b836b86d6075c57c42618a0a0aac04480c710c2278c1038341076a513458a945d104a200457480ab0c6a00742c885110fb61f8445285c70e6e16a414442098112031c4308505076a526c00e86350b2214443ed80350fc2098445291b10829031e28283b50c6a3084063949b003a08242c88511006a09848ba8cbb0829144600e85910a0a0ed41a08635048e3ac47a7850d805e093220ac6350f39082628283b529360d04a2680890c6a3dfc87b896f21d9031e063820884c3022400e8505076a0d0431a82471e26418c126d2531d4204eca6740c7a58214141da808903ae58dc0b88c2106820ea423d80c7018647ec126420981120aac610815904c2097c16b86450af2006420a877f0f2d07ee10481fb25822e5a282c2a9171d0d060448340849b4f441264503848e447a262cc211d3d0fe68d2839501961c921aac1710dfd0c9613b82751f490c161509404858f48e46bc429591622ae2131c3f9274d027e7c58acd04364f6204ed24928ed000e03c80031a4d015657193b10faa32b418289ea80a33e5c11c9136803b0154045829509ea007489f809d29ca014204ec295035a0bac2624055803a44fc033809c803b3c44163805504923c44830804d04c6165c0178295003a08b43f3879b064a027c002913512d206b2192c59700aa3c44017801d045a1f8c8f0912d23e21f9c3cd87df234641840268295226a389c4b48469035a30a41aa909880ab098c7888295058e010402a92b91db901561318f11058e010414a92b90b2e3c44017822d0fc647843f3879b0fbe0b1c131909923463c4412390f5064a44b461491f108d2015400042c79f360b1c20e44f5811244fc27a826384c6449a27ac089227e3c4415184f50ba617548968c21213113d614a8089227e18d46ca8edd06da1bea262c35922810c9614a84e6863b050c0d64295852a0c747cd8325029a1942192c31d1f3644fc06c80d7064a06b41f1801d0b2e0a54788831d1f36010403c80cd00e61e440238027235a3a3a192c01d0b2e3c4406694cd1c4e0504830824721e90c7614a808b00d204ca14acf1100f20a54033814d21ea04641928b8f02924cac2238dfb04990146028913a852b449c89f8263803a51aa028c50b1f3602243058051002e2efc6fd831c80a30224033814d01460d6402886bf02f1007600e8edc826744fc7cd86fb083a3c4204ecf9b21ea01a4893859d1e22034ca548055829244d200ec2c700f6098c01f83f121ea0b3c17190c522822aa400e918702661d44931809d01964a0402a86971959098e16381ad247a0b84175801d21ea450432e8263252e1d42131c2e121ea0bac8a085ed04c64a0445f82951959098e9d8807b0bda03d41e484f51cca098c1578777098913d613f828b20c201ec27a8b45224d13d69f08833232e515cad88f1105de56ba279c03f0e1d13c60918b77148913be7bc827921c50e7e1cf826089db3d0c13c903a899f0d448f282fd86a20bf2266c08910b10e7e218839e898b309c656413d811204f2261c4d3095d12e6044919a895f048c5bb8b0c892f550c2994461815211ea1e1c2ab03a2251a1d5c1d119ce4b1c5244355a4c6001412443398286494a194c5a303f90b2e044860a849b12245df424387561a2210ccc9d04760c64a6e936724de1d3434d82cb0432511a044c2430112108a121c0670556074412683291562190404483a904860d5423081eb06722bb21aac0890c8209341d484610556019c0e883291562048ca1a82a906e90ca604482ab03a20ca41d4424d8c8602248da81dd235e09343218067243a208ca128849024507ee0fd820715790bee1e18a148487022431287af1a5504762bd824316b502b605580ad167902260348425011228ec08e40898112047603382488113019c47c82a30c86047415482ab03a216f42579405298e160c2cf8b53092e155c044810f05f50476151811d00ce092451d8355298d047608e842486ab59bc31284c510fe0a8c25786d7280a0f941aa934b245512be2de80670c82190c15185fc89230ab43f8447591ea49ea135ceaf04d63b62213c423084e092222fc6fd05be105e1728074868318d442c94a113161882126c067120a093415583a92426590429682fa849b0ea4a5a86d284070d0427f84a502b902fe2cd824c817b142c60892a1183502ee03c8b8f12fe02ec5df83a9091202fc20b87f08177117c5dc8b8f00f2046410182ab17824abc4128801212e02f459d8db9045e53b412581eb03ca087441488cd0176259c5dd94b5171e0aac5e0876d00f204645e194dd2cb6261c31e866b144e210205dc45f171e01e484b80bb03d652d4a6e933b265a146c5e284752582147c40d4489802e499a20bc41727a1003e00780ea890b4ba4091447d955a05c41bd447184ae2502236ca93184a308a231c1ad1192050c3854457a98e13348e584cf0d3a078c271445387462d4a226c2ab0cd2182a225c07916190b1602e842280ff0f04076950306a206a403f89b10589110e2508724887b216419194a0886b0a7c271442f892a4caa20dc5570ab21cf4abd440f9b761ac437d440b80f204621fec27907f7336c17082cf1fe90f66147897881bf037c70643d78afe) (q (ReplayFast.packedGroup 6 0x577c12482a1009e212c06690e918c200f2025c04704360534066836900e60924150804b009e01bc87f8ef9210609a4a8490fa80df51acb1a80a50d19013e2cf814d2cde0f942de865d04c5012e023821b05ce485c134908e8093011c024836914520534a4d9637041e12540df4049808e053402e857300f2017451882a1008e086c0a685ed055603345e080490d6e2bf45518ae90c3222f41818c8e8093011c10d8d130556053402e8bc100f228c41508a29019a3d84135859d02d24f84a1194a910660124025804f07463a7c5b691a304461bb438b87110202372431780ed00de3d747a68f83025e59bc053844918523e12037c047043609ac7b0806f1aaa42240c3809f07c22bda023c2ab008e2c84a358ca8808f02ec1249601019a08740d181e9156e2a94a11804f17160c1421280cd284601240238249045e0a9c15095df0556017403c8bc102fe4f04126822395962abc15e8abc82ff01e4066817f295107a606b80d9054201740f441a3843a035c06c82a1153e45b459b93eb0346018a10ec0d701b20a8402e8369153e07a659b93eb0752068e15082492a961fb463640bb854e09240d18b771b7620841b484250175068e0f4946b220105fe08093c100e905d6155949e82df0e448b98e1c821b0bac881405d8492088c15082a702ea05bca0294b500ba4cec99681a30942127c229405d849205d410e82a101ae05bca02805d054e088c03c84252cde04341f294dd175e2aec59b813711a21d442268b09153e39cc1a9852102fd093606b809b034616345f4416fa67605d4217932d043a4eec15384230a3e05bc03c82ab019a53743a491071e06442c88d802f0c9907a61558b210c7a3e2c20e8f0082eb52d41249613054e0a8403c933b03d209340ba41e9a55a1cf499d844d0492425cb0982a103d20936b3783b10413124c21241e98246575c03c842309a6130c22591890bc61ffc6dd40f580a20072058d037206a08e47a040af93063082056c01d00023e62049d3af0a0d0166215805906561212031c0a9178100f60498eb1006a018c01e80690e1602b4789801d0b22082c8e082a318423c22049c063007a024c1b640ad81260074031803d00d23c4c31e8b2106da1c2a049c01d00c600f40348f130c7a0aac590801d00d23c4c31e870b01ae0364049824719e60fc407a81ad05b23b9a049c0d900f6010403c82ab00e63bdc15082a704922b8c9f58579182a227c1ad830f14b100f6031803d1e26019c0448ef705c6169478a403d9e0e00f4031801d0bda18f41d7921f1dae20d441b828b114a4784049870b15c6173c05786ed048e3bdc7b282e30d4a32b478a4093a8d63c1a031c01d1db6018c783803d01263c4c730863d0baa1d62049c07300ce022477b946b0a020b8c16783ad1e2a3b9c01f9187152a1c24001899f18cd018e03180691e25018e76d8e750baa018c00e85910c7a17e445987e91de218da031c01d0b223b6c2ea863d1cea17e445788a51e2a3d943558f0c800308e4034803501163c4c0698093011601a400087ab11561e848cb886100c63c4c069842300a202c40568249081e260c10482af13465012056c08b006a091c65b80ad290609fc27440b1811601a40288f1300021eac455886100c6034c01a824d04c21a9420786ab0162091c8a181ad196e168c16c809d218e0bbc0f488ad0686127c912426190c2164472f85c913a6082465b85a7058a0a2c1228935055d02c635580b0849b3c4c231814921ee091c65b84bf016312948a14063816200043d480628163022c0348f1301a600d4049c20b0f1a1f9c00387b50125018e034808b00f23c4c069803500a2018c1538247196e397c058809c80c701e41de90f68003022c0348f1301a600d40008063009a32dc12390f702920142105c5911b821f6c75842098c6a158427a4121a23e0b6c85c40d5864e2662063c16b05564fb2016c02d067102ce4e484db141502a615180a925821414044962906820ed4a26813d0ee62efc5e283b506f23814a688d39177902a60548505076a18d44c5808907461dcc6138947027902a628280a906fa0982054c0c7068214141da944d011218d400e820901522a7c1f882471cc206b4176802d0b220932056c6351d2902a615583410a0a0ed4a268289104e1fec412880104120074063808b0496308457193eb0b9e02cc13e858b015227c4a768a0908c21414155808906820ed4a268289104a20044f894ed14124f5c507820b104e1fec1148a131202007413e858b105a1f3c4148813101a18d414182870b5a1cdc39a88a3115222643df866f28c213744e4833510e227dc5068121056e11e408285be8153092c15583410a0a0ed4a268289104a200441687b9003a022c31a8207015202ac06a850d050502a6571955b01160dac0548b3701590dae2828341167e1da4044801d076a513431a92a9290e309c1238cad168219cc83240b3818e2b8caad824b05560d0428283b5289a0a2441288010112007431a82491dee1644017822f01662cfc6138cad25862d02059c283050a02ac05985a9286d0a268c883b7040e284a104c01d018e022c1a08505076a513415589e3162a2ba4103876928ba02ac41292a910020a24124899704110a2600e86350b22370418687e1051222942d485c684130224155863521ee42042ea853b22d243b427390e8818f) (ReplayFast.packedGroup 6 0xcce0018b26865b004c60941f3800607ca02bc00300ad065e0098196864f000c1ac431580060dda0f8c00303e101860098060834f000c0d3430f80062ec2182c0030f2d0636001818c8607000c3f74177800605da17ac0030e450bce001870485e3000c1b842d78006139a16ac00314c50b160018412857b000c34f42af80262d32065c00301950aae0018a74854f000ca6f42a5802615d2150c0030a6d0a5e00186d2852b004c44f4289800650720eac00303a9095600182548507000c5af426b802651ba134c0130db108f6001823c81cf000c073426380262362130c0032b0d093600189ae844f000c220422380265602110c0131455087600182968437000c4fa4179800605e2107c00317390816001916a83ff004ca7341ef802626a20f6c01328a507a600186bc83a3000c6d341cd80064d5a0adc00302b506fe0018bee8347004c475419b8006486a0c3c003066505fe0018b44820f004c083417580261d020b4c0032571053600181fe8257004c4a940f18006515a06dc01312a10366001963a81af000c50240cd80064b5a05dc013125902e6001938c8147004c3a140a18026245a04fc013121d027600180a08137000c051409980060aba045c003044101e60018900804f004c0134073800627ba037c00313d90176009858680b7000c4f94055800627fa028c00313c5012e0018a0e8093000c50b40478006287201bc0031425009600189e68043000c4ed40178006280200ac00313c9004e0e88003802a4b0400b8015041e000c009934301b60bcc01b80b880270a9c00982f3002a035c04c809b00f2046400b800306320aac49c95a108460fcc01083691162163401286990c1e4d445fc82f516d1008600b8015041e004c21183f300960aacad088e90006001403c811900ce0c6401082a505aa101c2048175065a39c433f81ed08fa398472e814303dd009600b84230026005404d82f30132083c06b88b10c1e05d40d081b706d201e408c80030632382441388c511d2001415583f316c2016c23f832d2b6a12ac73887770cd627ac3648e8117e611946054013802a083c06b8003000a005c03c84230096100c20083ff004219ac24f82a5052a0f04009802512da26544c9813924460cdc4ce4013800600540028079049a004c1a14017802a083c3c4804b00064f4c5134015802e011c2058003144e19ac0288049054e30245d1898717ee593400a404980a2000c51380490d02012c8df84f9080257a400940518816000c5138049008e01e41558deb054e56841f88051068631ac09a40518092000c51383f10542035c06c82ab008e0a9cad08deb0816022c18c83371ce2546c08081352b320e8c1cc89fb00aa058c9dc40138026000a00bc07902320144024808b00ba0054153964d01922e7c00b854917ad005e00b80510006289c00a80c92c9a017418c952117f619fc5fe405d89b2005c15380c900ba01bc3258ba680df000c51380670cfe2ab41d1935e80bb000c513804706320aac606867f24bd004e1ee86b90d761a0433c8012802f032426e8205000601240458319002e589c080812a802f01440018a270cd60c6400b85130a1e108c20083ff07e601bc5fe8bf513261a0c33d8587086e4e9a028c003144e19ac023831900f20aac5268ae107e6012c24c80511ce201bc02e91cb07a901460238079055629346f58003144e0124045833d0cfe56840288bd680df1d9c2b4405d808e05d2028c047055637ac28993b2809f2ab401e40498092000c9108003009600840248067094a0a9c556803d003a06b402881430815012e2128014809328a4001806700f2289c15082a7048e03c4024804b24b62a841a18c65002a108c0278a3310c1013e023800300ce0aac5908a6526bd012e0248079008e0a9c5188003144e03c43358247054228a4aeb831905560da42628343062e3194343874d05e2568473880f71b3d0126001867f144d011e023933a802b0aac00a8bc0808f0aac02480471781012600a8047800600de5db8a268043289c001401580420aac01b8749002900de0108bc4802b005473f8003054e07340108319144e19acb1b802b921a5352010d32d002b0ea45df803714524d0c0108003054e019c03c80cd2936011c01e8a27048e0a8400e863d0b223e7483194590056477404e912921360bbc25284990b460b5c610834307ae0052023d34300060a9c1d1949b1452008403c8a27054203c426282f1171e12244a693d080430a9c2c08021044e01cc40b8962806f25fc00182a7063201e45df80470136026400b8b9527a200dc60b4047854e2e3c5df876b011601e408c80170336032201bc72b0d2a1034aa440138bca4e9a001c0030026109401b400380f2000c1538374806f000c1538079096e2e3a001c04f0096000c009804701b2000c02082a100ba01e409180f70846101420383ff2bbe0924122842711ea0c1c29f8036808f0924150814d008e2ddc027804900ba01e4091842301ee0c54a024047809e0174023404f8026000a024c0030026000c03480490097017403c84a880930a8402e80790492012406c80d70246108c53280f7280a2a7c09b87ed0a89012602e8dbb008f29940914003854e000c0258047009210bc03c93c10961000e0258049008e086c0398b5322de00fc33a800328e1012e0258047009e1c5c995404f808e)))) (q (q (ReplayFast.packedGroup 6 0x13340fe40fd81fa19f211fc2091df201a47818ed90baa3c0431e879c841f08fc1078f04847f00f420b8209094a3be2111c4a51e09086e1048ef9093e082477c84a127f5083e173803c841308240138f028413083c104803d04ee51aa104c2090bda137c55b946a841f14d4757420987be01d42f68aa31c5e09dc55b803d04920a2c9f5835105b23b920b3c3a306aa0e6a08fc6ab0b3221cc2724017802e218c10d40178446083c10d82a3167208245cf954302322bfc08f826f01922ea400b8ba12a66059a111c21b25ee083e111820f0191088e16581811752005c57f809b27860e3c17b420fa582086a104c20f174a086c0928b8f0abe208c0ed820909a1083e10d8635041e25dc5c7421b9746005c10d8b8e8443126c0ae421b9a16002410d41d3821e01dc0ae419d8cfe06740338918833b19fc3b883211ade004c0e987212ace0672103c283047d080e4c18098826b29346f581352b4107fe0448df083f7043c22841f7870e48ea0ebc06710c10676033844683130224a504187840e07ea0a9c10f02a5052e044814a82f302241e14177811219120b6c08903ad05360449628824b02247444117985a03ca019c03306ad044e9fc895e82230224259410b811213da084c2550135039e2bd8fe6804305343eb802105e1033e1f18b5b019a511408540cd878e150205ec213087d02ee3b2863e804f009c044809f0131003e122800f09c5009e0e980670492260c14f823b004d021e052815c804f019c124822f004e13fc0438c9d22de45c4079895f014a4f0407380d303210296918810f1d3d009e013809fa426004a013c08705961c5c03487010e2a02942cf808900ce004ca4b83270fea0d845508905004e29446894087810e027c16480891bad027e0768067002610640ae82cb088e4cca043c2cb00261dd403385cb0aad01ce25383a10955009e033824901120a22009c2cb0112004caee82048027022462880690026019c304955704d2177410281bf09fe05e4162819d26ba1c443a740138112004c102401b81120c9a009c0890c1619fc044860b0e2e0294193896b0b3e525c0338013024601a400d8d1301920e24663401380d202243058717014a0c9c9f7896b0b3e525c03380130037057408881092b56092441f842080271bb41ba835d24b2411c3b1904503b21ac405e401184061082004c31103ee004c008800902b9002e04486351c520cfc092823680130c6404486250c8a1d6c94396290012004caa1801110ba4b34212842308f60b5c1f9833505463084967800b2356198408181170a160da46bc8aef16460ac434582f9102a203c436882525b60ee4581400b81120e8c0664009884a004c00892cd110611ec154923301122174312801b07da0fac32296290012009c1d1836505d20074009801102ba0aa4044885d259a58a4312801b08f60024919888307da0fac322802707460d94174954305ae2184591813b0eb601cc0058f9d0d560b6419a8eb12b4a21146988f70804f021c926948f24ca009c04f82c3091a123c0b6400b81120b5c00580bb07461c2a05dcaa703120e8c01e40738632022431a817700e6033c069920d019223749074073a2ca2a4412380ba8017034c0bb400985ae0574919813b0112060495d8915093e523c12381130012002c27d8b230d5619cc76780d300e5002e1758009a2ca0354029800b00123cb2005c00b04723cba005c0d30015044e8b280890c6a2a4405d82eb1d7a3f0419c8f5881773aa479892531e85004e212802301124f5c71f885d01ee022421286250022004c05d80cd84ce127c49540bb8c4a006c0448c271d124a1c212824710ba0d0c1518423080219141cd80bb057e0b041f6802708760fac02e40bb8c4a2b9c18b8c211a01004e66c817e8023004406680bb002612e43c087730efe1cec044885d0c4a006c2418aad084a010c24d84a104421b848999341030d0046066801309721cec31281130022007c06181ff08f60ffc97280870176004c25c87810ee61dfc044885d10c229141bd80f48227189400d8222819b189400d8cd90446033205dc625021e04446e88625003612e43bf87730226109408780130f021cec05d85cd08724b9437082e90159044e0878497017610e42e6401389721e043b993210226189400d84b90f02004c3bf873d0112217415182491c7e108ca0289e90186336423d8c2106ea13c2089c4b90f021dcc08983a2802712e43c0808910ba189400d830f06861dcc3c083a3035206d41f8839b0c4a088c0098353010e27ec573430f89721e043b9932084b70b9417090f28043081c0104137840a59340df40d985a63faa03bc059048e026c03381b700ee0d641e080d90a5e06fa03bc077084a01dc02c830f048e03c40e883c1013606dc00281ab008205fc0b48519018a096c3a38423264a131c09b836d095501de02c8205013606dc0d5855880b3019cb14809b036e06ac06383c1000a01640548423026201040bf81690a3201dc1a0836d86ce0e6a1a0c04105ae0d0425584c7298a35e2098c42501510166054805900ee05fc21240598782031c1cd80672c52026c0db81ab25f60a8c4fd8d7900f62cdc0bf81308007000c02c436b80064fb2059c00301650d6600183f885f7000c27942ad80060bea009c01305590d4e0098490847f000c11f4219802608621a0c0030755) (q (ReplayFast.packedGroup 6 0x2417a8aad0276005431a8591005e00049298f4f048e0882004c0210152001400586050746026c004808910c223a2005c005027602a42118425008e0024010814d024a005493d82491b62002c011802d2356040c752812701cd00b655683a30b22075c0008b911e9d008e00280a90012108c93d8249024a36c421282a302a6026c9668041235608340e98129054a1b8c6b3400b81520024211927b000a1094151890b054e002c17a807b00820aba005c005024a36c4054842500420a8c005810310e21b8455685330159002e05480090546108c1538005049204ec21280470042005431a80ef0746148c33091ab22ca127c75285910b4e381c92980d31eb20bac79840058152108c0238089002a18d40118247000a002c016804901ee0d0c2c882ef1d423d4c239906e809313340858019275100b601c8424801700b4005809a805b001401180a9084a0084044802d259e075c07b814d011210f46bc402d801223a2005c005004602a4211842500120a8c020814d011207444748059021604ac1b280f7068d001601182470152109402380090042049400a80890c6a022c8e584d103c6076c47480490106002c02c8041000a0bcc17681730b2200b2005c0210106091c0548425008e022496781d7015e06d48b284fb0286002a057c1bb094a06241a140838746026c0eb4049815200244748125011613440f581db03c610940238021029a02241518c210a1200e402486e10a663ec408c81430162010c33140498152049404584d103b6078c01189390092109404182bb1585020e09282a304960c640548423084a0da405783b7104a200406384a50312020a063d165048e011c00a80890c6a164406380d308e62c9482740c7802a16448b282470152108c023863501061334308808d290e2c940688286811b3d2c16c8f30811702a4004808911d2022c01182470c461094010814d024a00541f583ed0926126c24c8487065a062402e815b011a07fc03e80d6811b01ec12e839b0381022e0548423098e101c21280090042049404482a30116026c47495cb0b0a0c2c153854503ea0fb414a408381520024151847518320922024c0a90012066a023c0c7010602a400480210112011c01e870b06660e0416a4047818e02340c0808301520024010808905460da41cd88e9033638a4610835101be022400488e91c52092c15181cd002a108c1b9847504920c64023855327261524412882710022314a76804917e6264405582870e62187430d8e4f2496296c68340479816011c0f0898c81bf3bcc775817d1d59031e0988039010602a40048089018e398447440c7829a00840548009054635e41cd810900ee17bc124408d810604c405480090042053404482a3013623a4714870b184203bc8fa86e10a663adc13c8f268107008497b804f8746013a010c0210ee604b40bc813c80431dcc25c80df025a1e3c09686110ee612e4092843101120a8c00a8635011a04ecaa181cd0336056c3b4816b018e092c9409579296605b40418021084a127c38f859106d2133c8c5882510020a14143822f0b5a02ac1248e070a4652aa063c0c7002a0224430871901af035435592ce811b04b406380150112035c1a5816d02b22ddc12383430b220bbc04640d781ae03241c1801681af04b40a580fd025a18443b984b9018e02241518249045e035c4318375039a16c40cd40d781ae2ddc211950308e903f600a8591025a031c123834305de0234a818b010845023604486350119037e43188e8811b08dc7508e2880e30b7c01a401580e2005404d80df015101c600a80890136008c00280770d820b9400e40158152002404680fd0bfe01c400a80890c6a0aa4b008cc50df64d841f4883723c206647df8fab0ba617d43768a4709de0b6c16c8fc11e8606d47dc87f7093a3eb20ccc0890046091c29a90751ae23caa046c07101120234a35914d08e63c62038c015015201c406fc00925ee23a2046c2a3033101c60118015011203f437d82a31b2e01c4046806b275252cc12f839506a213bc16d8fc10eee32b2046c08900e203f415182a90df6049405784ef0046022475c82471eaa0134054800901fa17fc7d583d3011a3eca057d5390862291a046c02f011a3d0c25282db1f8101c613c80230112091c054800901fa17fc00a818122a641d4795802f00e201340698428811b050c06f401581120a8c05480090c6a023400a819901a63cac3ce80af0baa3c7c2ff8ede8333022431a8fbf1d7236542ea85d305a23da2046c2a90192067c00b8023048e049404482a30152002418c833f0df61be41258c21073e0edc4168825104e1f3c40087fb009202340c18eb91f563d542e9804d03322634aa181191f66208c21284a104110666046846726f62fac21692b710a2142c3d58dc312d20662024c05b29da0122104c27909da050c75c40fd81120cfa040d0ff223614d47c540238152008c21240578102015a05ace33222d02be2cb80b4807301040b440358072083c07e82091df201a47818f010c7a086c77f84df1d5e38bc01a84bd044500e607e82091df201a47818f010c7a086c03a8039015e1e7475782351df61eec11fc58b0dce08b2057c2091df201a407e8f030ba602bc77d40fd847e3abc10780fd060601d207ec2091df201a455b8f03041e03f42d18f010c7a0b645908ee50646) (ReplayFast.packedGroup 6 0x1ac40a28dce8077000c145803b2452020a01dc00310c60d441328a468073009c1fe401ba426000a002c56f0af216dc2dd81970915000e0098005007200ec14582471b2e03bc041940504ca0e441c9835100361d349d492d902323a3c07983fb197e000a00dc005007200ec145808304ca0d4423a9405048e0e4c1c883c701de365c1b485bd000200b43f884e1250215c46568193022e044c06981a3044e006a01dc005005a02a48d38083280a268c1238001002605da01cc01300022184054828b010600e40ee8211042e4cd408c8e8f143e032201cc28b0106000405480130df6091c6dd802d24b20f3439f877d0fe2022c94086ad195a0ae2002c005053602a2002c005002600044304005800200b400280a9060a1c9c981845d08b654b494882470216030c3a680b7083e010c4f4400585160a6c6cb80ef0106042c05083c7000a1d2a00dc5330395000e0098001005a0494049832b0dc214cc05a4001800200e42124001819e006c12380030516000403d93ea8007033c04d8247000648e4482803b018e029c6bc403b8006091c14f8935010d000e123803b013e01ec909829f02ba021c9d28002810f026c1e3807b013e033c69883fb026a353438186f32b0500ee06780390136091c06b80c7014e021c9e08a5107f604d4376803a8137091c04d807b089e026c9148013013e05cc54f8e610282027204dc039019e00b404180b9003602b404d81072582469c0d783a8815b020c145802d153e398406f91a7015a052472e40df81060a2c54f80d7007200b48d381110e5a06bc06f4039819e00b4034849f0236049c12380390106035c145815d153e39748d3816d2c82044201cc2470071049e1238041019e026c9e981ab0072035c973824d032a04a201cc09b019e03c408d806900f62a2c1fd92e70072046c08c826d03ed046e25280cf848e033c5a9809f01060a2c08d8069153e398472e81490136043c08c411b848e033c5a9809f01060a2c06b84ff004e2a7c2128c9c819f091c06780830516026c0d8802702ba056408c40fd8462447a067c247005a0a7c06782bd01fa116404d809f01e606dc2b384aa81fb091c04f80f3013604bc0db80f90955033e123809f01e60f141e3807b053e033c0fa8307049e150a067c1a10135029e06080d7074602260d592e280af484c041403f81ae04440b7402d82e200fc01684a5084a037a016c02d0136091c013882102a500fe0b88027104200b404d816f007e015c14f823b011102760ae811881130e8c431867f024d015e410802d0136009c0b8803f02de112404e89030b7a0224123810b00ae02dc25280a6816f009c08d83f70231029e04d80271206020c1e384eb0216033c21283e4813b009c714809d067d02260b88027104200b404d8e29067e05bc2f085b7052602240538449120602762d5947d108e46843d588a3101613ec2529601198a17241958e3c805b00b407e8293014e108c03ed213015d00b6123802d00fa031c148805711aa108c057407d805a00fc1238171104205e403e80f1013a07440d888b1034206ac05b80d702721d1439d870311ca1ba41cd413986ce04e4386839a82730cc40ae8139099223b205bc03f02f222c40e8829f078e05f43a280b682fb00fc1e381ab034201f404e802d11ca0cc427e88ec82f300b4123802710422f540bbc35f023100b601f824702e2009c41081b7036a046c0168118807f009c4108e6110c201f404e809b05ae00fc0c09601011e05cc5c68e5c82e3091c0b8807d013a00fc16b8027104205ae0ae842502d505c6410802702de0b8c06a416f848e2dda097c3c7025e03ca02bc45500ad027e1a483f11a4e35349e093732452027c03d829f27d605bc72e8a9f077a39820b7d3eb27820fc40b783f1274a29141ae812282df4cc452584a504924a1493e83be82db05cc7308143015905ae5848a6b02b307dc1cb826d192101ee03d8391013501ee04d817100f60cbc14f83cb1cce03c4493955b1bc501ee04d829f02e2387439d836515c61cf40b7822502d605b403d8d2d057e32b417d955102b105b604d81711c3a1cec1b2829f15c615e410884e3049105ae431801307261b7c1b5922482cb1a9c7404089852602220add483009a2cc20acc0f303be52920a9cb77029b0b8427d414b8d4a3d9209ec4b5204104dea0280d0807701d455283fb25de00ec54d4135978a17cc031413184fe020a000c001040504b60008134825700041034129800204da001c0010005049e00081f2824b00040b24111800207c2085c001034d04260008b20820700042eb40fd80020aaa073c0010541037e000829681af000414440d180020752063c001050502e6000823c8163000413040a78002029a057c001040902b60008a4c815300040df40a180020a6204cc0012b3d022e00080b88113000431940838002026202cc0010f0901260008b48808f02ac10088d2805b128c0ae4023814217ac02e402185a6024200cc7df0aca5a0200ac67f0d8d002e26a803c80130c04240400185520002002c21d0ede0dfcac140018042001497b83a30152109400292f701361dfc8da81d9008e00840a6801500120d941748001011218d44308f9d1ebe17546ca4009800a1dfc0bb91b503b6208c0548423084a04949d4801915f60442002c0a9084a011c0108125000a002c30292350746))) (q (ReplayFast.packedGroup 6 0x2e44713804d01ca011a058c0b1011504068a78f1d061a41aa078c0510116091c0338045003a020c19783f1230e06f4078807d057232dc35585ad074d03c601e946b2256416435581e680a3022c12380670092011415880b101060f2419e833b01e20b94265815f1a6201ec0dc8425020251ac58a8af1154e01445208f3b030a011a078c1c30116019c022803d035a12b40af8d3100f606e40de80f1028601f49e48cb6820309d413b8f4481e32a9c0808098819b3f34810830d1d9102c619780828117033402280830fba08941088d4d0e7602c404f808b04922a548c38cad060e4e2421f408ba452004c078810b28d5009601286ae80fb022c03e40cd819a0924a02800108422c22085c2b905c636ea066c0cd008a0924000810b152a009c0419229134624d4251849d278e223c8e583d1148a449416f812282170924000804501f351ac078ce1f2b3644aa066c045016300ec04ec03900ea0b9488a409980222902022c42501321094124809d008a009c07680b1152a461c517823b060e127406683c513460e440f4810a819b0114058824901ae461a058c04504920474000809d28d602c4ac780cd078a10d2066c24900023274091910321fe1aac58a40b1808a009c124809d01da08ec06b83c5078e268c04f82fd0216199c6ee80b0813b011412484ff230e24d406b4045884a011404cc3c1012702bc584404581260114044807b01e1011604e83c7078a0114049815d0cba51140138249053e0bf44fe8935060e0c240fe81f5013203e4212810a813303340f780988217000422b86db095d02762128093004e00dc0a981f92c0208b43f3883b02ba29ac9f0809c81df3e8c759830d1ea1022612480c10746031c06b80888127024c03b8093004e0a040b5409d821600d478b81451d91024e07783c10126019c0b0946b01a6291c41c8d86812703bc1e0810d03f204f41238111061a024c04e8083028609fc0ad4111a0d60bac7e6410d9d920bac78e40ef872e009c03a802d05d603bc086410ba432407a083c2db218d040e1758a5681ff024435590cc81e303c454540fda19a3dcc641904a81df14d47c7403985be00e206fc6f725dd036e06d81ac81b3036417290d681b303640d640db85b24122037c33d067601ba069ce2901aa4b3c19f86ab00ad033e355801a80bf1c0c060870d0cfe168c24c80c9277211c412c8257051a0a3c32b81ed0a46256c1f6805e8193189c91940a99cba39840a1817280df108c07b83ff0151009604180118232009400885f6804b0cec012803b021100960648025067600ec58f40258366033c069846b00de135c01240d388d60cec4d1818d0245033e19d803a81931e0c90e8118802303fc09b80108093020c0249213168d016e4318013094a110a024c05b08d6012205dc8d500ce1dec94d83da816f05240ab40b5872e048a059c0bf045902c601d86db2cda485a057c003010502b616790d880f309fc0534063a08602a202ac47320d1012e0ad9064806f0304523402b804e3fd413c8f34802f009c9a34003853e00dc00b800301622f12001c06300061a94a26804b1d56209c462818700f200ac056805528c100ae03180790c72000c2e085c3009611ac05a86a5289a3aac41387fb105e0e943b286a90d561ce401586cb0d9e1b344c08899110202bc28580010aae156439f81dd053a092c0c1851680f302d403180030d4a51340e780558ce6000a025c0b500061a94a26806300aa01e405b804b10c62f141c29191105622e406480b30176073c30b866d0ce2184c429846e816746444178863178a0e9403187650d5218e4355873900560ab428585570ab259d439e81db270a02ca064c00300aa0e148c88827118a20a4466875c816f151c05740b5826a02c643180ae815b1cbc0b240a7804e0004385916502b632da050c47104b2036a04ec02704e2452204dc02721b609e47ba4093804e3cec13c90228117009c1924087a18e09e47b8407d804e3e4413c912880bb26140eb4037815e218cb1a4003800209240578863178a000c01b92c1009d00de1e0838b0079000e001807d006e02bc4318bc5026a018c5cc8187070a040c2348827179e1fec058824b01a609f2001c0af2426218c041827f2c6e000c9df83a280af009c000833f003608da01fc3e7024100ee000824880730b840d6402d872e03f200dc08304fe16b45e44003804e00040ce801d007a04d48318e5f0fd6520a000c00310c60b2c0438039048e000c4318547000200b44308e290036020c148833f04a64b3c1af811f0f82098c12380390cd6006c27f8083000200b48d3803e8073000412380390076009c02e8001048e00e401d802710c205bc06a80570006218c2a3808b134a035c10c838d14a5022e0138247007200ec000814d02dd017602e815280af015c001403b848e000c000828b0076020c3c1821f24520da46cb8411032626941fb8cfd023100e60018863000200e402e8027011603540b78861134a020c05c80d707460a440fd810f0e5a5372045c03900060a2c04189a50076009c13c83e70a050176001808708320172043c0030516015a02ec001273a035201cc0390076000402e802701a9017601c803b00060004016865d010e168c9f4812b00ba022c03488608117009c1398328810f00e401d80030a8e0004946802702de0cfc3e084fb259e) (q (ReplayFast.packedGroup 6 0x129400f8337066a22b443180cb11e6357c9938023029e04b200fc003002e0024ad8801f02fd006600b800900ee022200bc0170032092406b8b530006002499895730afe1994446899f06ca48c41d04019802e002412383f1099624ac01e801d035a011401782eb20ca04c40ad40178012020c00b824909fe000411d878b006a048c181815d00b1005e03b8009802e000c2528009053e006401c80250c0600ec01a8123005b02dc04c4025804e168c19e832f115a34c424f888e8033002414f80170cba000c19483c507820f1ca2280d1126a10ca00bc00900060a7c00b801924522d4c1248cf50936000427f8025094201cc5228211230a551c8704019802e00240018067065e0cec025804301da4dbc08a84a11d25005e004829f000601a41e283c1078e03444fe802d13460904183804301da128408a8aa902ea3a4c06180e6801300240018027094a459400b8039003200d403a81230d2636ec05b82e50b2e3dfc11687e70066127c12d4019802e00240018027094a091c00c801d0df60b947678fd31e8640ec02685970109006600480030b46005c12380270032016c45686bb0d720cdcad880dd003e00dc4d38860806f000c24f84a50382013c5568045006d016e00c801700060024252849f0382009c24c88630cfe4c3c02d82ff066a222418a847702f6020c03080bd10c1016e004867f0006005c24f84a52b620d0c06e813b00b601e4041405b8382091c4d98037a2ca524c3f387b50f7e164418687ad000e00dc172810520be062c7a74037835a3cc47e8818f012900660048003002e127c01384a504cd005e00b80030012129432e80c1003212641948959006e016c03481531b9a059c856405b82460b848174019800600242528069006e005c0a9832901823734352916529261f84452801900b200d41708f651da1016605b811880331f9c3da87df10ca054c8b2812300320b841a28fdf1e7e33741ce401982460b847ef8f3f28f640c200bc00900060ca419b91b90eee18ac0414009802e000c0458067017e091c03f804301da126c02d84a1018a0bbc19b8335239604540c080090572016400e8f2d22be3f0483b91610dea00bc3ed8019152d016603382b9017e02c402c803d1e5e3af479486f50fb611b43f385470a3901666e0830d0fce3d643da80968013000c0458017048e01fc24d80ed008612840628335022a473419b82ef00b6019c17380a9007a0074870821300b2023c105808310c20a3c004408f8fbe465ca3b905d20b6192404740c5800601fc2508067017e25ec5ad936f0afe199405482b9018a3cb47e09077009a0212062c067057201fc25080c525ca1112062c067018a0c347ac907920e6072483640c59e5e3af479481c91e4102c60338fb701e24572054c067017e0b9c01e801d015223240678cb681530b9c01e802f003a191c03380b301ea023e3f088a50fca22d425f84c120c61bbc82f407f80ce132c0d6836f007a007468782eb04f20c34832404b89960dbc00e82391a1d005e04580670006091c0418017008603b4250807f018a20c439f952f16f20f6c1cd810f035227ec1a14017810609fc045824700ce02fc02582ef011e0fbc05482eb002e456c1fa907681533d0c7e984ed04661f6a047c08b048e020c13f804b05fe0bbc03380a9011e02c406a408fa2ca019c05987df232e023a054c08b048e020c13f804b05fe019c05f80a901a602c641c9503051a069425540a985d6459403380b30fbe465c05886ab015102c676594831f9d012e8b28067017e03ec069810901661f7c3f388650f36012c06682eb1e8640ec6a78fe08097459403380bf01a602cc3ef9197009618f40e2948320f1012e3f088a50fbe465c432806705d602c40258d4f2072520c798410b90c6059a07dc351128903c683883631e490336029915b07de071c83b40a9a2ca02cc3f088a505d602a47b280b185d63f5425f903080973f14186804a81530fbc04ecf4308e640ea047c08f047240e4a3b8f58811f0714a3b90788117000c034802d008613fc25082490002020c06b80b904fe260c5ad936f0f162aa43238345006a048c035802f01661f7c3f28865116a09448479089211a422c3558592805b00b41cb807505d63e3c11c911c80a301a4020811902d202a2012c13b004a020a025cee305d63b02022c31d0079000e028827f008a0a7c04e8067048e000c045804b0cba461cad8925701620d0c35d86b907b2023a058c13b2356512c05386fa811f023c17680a901f5012e114806701620fc4265892b007a06b400e82eb0286012a058c07d0df61c2c13d8cb68117000c04e824700a20a7c022808b230e51ac18982e50199022e0588003013a019c1238051053e0114045936f16b6043c2bf86652712148c1ad829d0e3e51ac07840b1808a0274028829f00060d0c0ce8247084a02c2078caad062502f614689b08007014404e829f048e0cdc19a800305fe019cb00805104fe0114a35831305ce0b9406683f10202331454a822d0fbe465c07880f910c602f455640f9a73e2912078d0670bce451a05ec52d22fa02f2058d46b2c6e0c4a001c4250005027602880450492000411d809d230e03e2045d46b1759014604580672c02091c02480450562014407882e70162070c8c383f1198a0ae4116946b0fbe3e9c8a2914f1e3a41ac8cb92e128ee) (ReplayFast.packedGroup 6 0x600240008017001200040118027000e027c14f8003078a002c00d8249134a00ec002800f01020044056400b8012000400a80228003001c0048003000248a422f916f0042004c252801e800300241248001000e0a7c1e2800d004e002c04f801b134a001400789a3126a004409184250db5003e16e800e8023268c49a80f8801b0004005809f094a0032005c01102ba00b400540078012000c00c8017001200640118027000e000c0418025049200ec4c180d7003a1e2c040402580064f0426f80a48047000c06f4019800e002400c8027003e0086038803c803f0924000801f05a60b3c88a401f805e09240008dc10fce20ec001801f05be42f490f90c6803f0004001946b215d006600482490002164400380030032009c04180d704fe260c05293c1198a524c3ef87e710ca20ec00e878b0d6e007c4638034803f420c6a79100803b2414163401b8006064401f85350429006600482490006000408480270c7a0fea008c011000600d41708ec2802f007416f82d3216d001e0018009000e037c00ac4a500060f9c98040078012000c003916f094a117a003c0090006001c01a93f9059e0b842528ec2800f00241248001000600bc6e087e70f6a001c02180830172031c06b8983014a4f040758e9f030206a40fd80a3094a01ac04a8190801b000c0348191047200fa003c009049200046e087e1114a1f9c3cd87df234221940178591000601a41fd801102ba002c05b83b300ca0034003827f130608ec6a48a3f147a0c6c83d4011859e0b6403a400d800601a41fd814b0006003447a940500160574079849f083603da006c0031fda0b84858400b800623041dd81228013000c03382470012005414f83c10792003401e800b05a60fc42528ee9003651aa006c06700060044006923d003a0fc416986f928d64332006c0672c0200bc0248003002e0fc400c807d196e232443083cf009a092c00d80311c2e508c9f08619028e04fc055883d0486058c0718caf00d6003200dc003003609d413b8f7a8037000c0434019ac020064a35800320960b4c82c4019805e08b43f387b50fbe465c4328049000651ac5c892e11c4e51dc00c82d3056a0acc15b8f91225200a4a3d91211842424200cd0bd1ee6011c03681850129005e033800301b2005c026946b003201ec9f5801e8033000c06c80670032118c70b401980060b9400d40118006129491e833b067a019c00180170022127c03d88d527d6006400fc17305ca0b644d540198006331c547401180920cec19e80670006006402e8a8f0042007c0084021a7d212ec50f8118803316b40268591093200bc001822d0f1a1eb497587df232e217ca3b8a8f008a050c26d82d30b66011c0728fee802b091c00a80190042008c1f8800a8047000c01183f12479008e033960107e200bc00180d90046005a010c077003300541238021003251ac78c806728d603bc11c8f1a8043091c00a80210032019ca3580ef08e64532010c01500320082011c9e127c1008600a8067198a580411687e7107635840338015048e0c3402a80ee802b0024123801500421294001923d0016005c017830d010609fc0ad813b00a1008603b80158012091c00a84a500ce000c547923d0016005c186808304fe029c00fc4630286006e169802a802f000c00b82e50699005e00180da802b0024252824700ce000c00b80150036007c01091751d520b6475640218b220b3200fc00329dd006e0018ed51d7d005e00485a3048e000c00d8017003e020c11580210d4a19fc35d805701420e6a010c083063e042c07b401f80ce007c001809d05b23de423990e2803f019c001830d011a08e4827401780ce000c00b8a6705b2026a00dc0930012091c03383352466127c95d83a30106017c1cc4017800653cc18694f6802b000c0a8400b800600f417282d31d85002612380670006005400483c10016359c00e8b1307e243040c9801b1906005c355849b28d644aa00dc01500060ae413c8106802f00bc00e80bf000602cc6418b910fbe1aac26d885f01224f7c898400980120fc400180771acd0026004801700331094057401780ce0024662824701661f9c41d801728d6000c08082db01fe03f200bc067017e000c77688c721950026123800900ce02fc001810307e252ac66f805311860b6c355801b1f8d002600a8067017e091c00180090266002c58990c1061a033c15c401580060b9c0104009848e002424d80430006020c00b84a1002a06a400c839b278e008c05d855d003e0d0a011c0630105007e39e873f0da209aa00cc043094203ac041849b048e218c8de8062802b019c08a83a301d20054935834e802f020c02180670006055408783a307322cd436f93b903ca4cf406440098006040ca558cdf00a60b6c7e3802b0619000e00b8003001201a414f809f00f644349f580190072007c54f8022803f00640048017013e000c19d8025099624ac909804500de29aa00cc009002e01ec886809f053e000c1e283c1078e484c06889fd02ba000449a91cb148a0ca405a40178006002400b84a50932006400f82490002008e0348039006a048c03a8693005e02dc1728597045a007487787e701c21efc08281811abe08fc876401f8032000c0048017093e168c32e80690082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40407 : (runProg 6 (evenMask 217) (s40407,get4 s40407 0) p40407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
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
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h38 h40 h68 h82 h84 h86 h88 h90 h102 h104 h106 h108 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s40407 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3536,Z7112,(R u1 Z3 1)⟩,⟨(R u15 Z763 15),(R (R Z4850 u38 38) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1797,(R (R Z5808 u38 38) u102 102),Z1797,Z1797⟩,⟨Z2781,Z6536,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z233 65),Z3742,Z7423,(R u65 Z233 65)⟩,⟨Z1141,(R (R Z5025 u38 38) u102 102),Z1141,Z1141⟩,⟨(R Z2108 u42 42),(R Z6022 u68 68),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3005 106),(R Z6683 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4011 u36 36),Z7650,(R u26 Z471 26)⟩,⟨Z1371,(R Z5365 u86 86),Z1371,Z1371⟩,⟨Z2342,Z6138,Z2342,Z2342⟩,⟨Z3208,(R (R Z6826 u68 68) u116 116),Z3208,Z3208⟩⟩,⟨⟨Z671,(R (R (R Z4555 u36 36) u38 38) u102 102),Z671,Z671⟩,⟨(R u26 Z1513 26),(R (R Z5672 u38 38) u102 102),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2536 113),Z6407,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3299 127),Z6972,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,(R Z7134 u116 116),(R u65 Z29 65)⟩,⟨Z810,(R (R Z4874 u38 38) u102 102),Z810,Z810⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),Z5856,(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R u127 Z2834 127),Z6566,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3774,Z7459,(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5076 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u106 Z2180 106),Z6058,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3063 127),(R Z6708 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4146,Z7689,(R u15 Z524 15)⟩,⟨Z1400,(R (R (R Z5387 u38 38) u86 86) u102 102),Z1400,Z1400⟩,⟨Z2377,Z6164,Z2377,Z2377⟩,⟨Z3226,(R Z6862 u68 68),Z3226,Z3226⟩⟩,⟨⟨Z705,(R (R Z4616 u38 38) u102 102),Z705,Z705⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5720 u38 38) u102 102),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2573 113),Z6443,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3351,(R Z6996 u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,Z7296,(R u65 Z68 65)⟩,⟨(R u84 Z951 84),(R (R Z4942 u36 36) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1919 u102 102),Z5930,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u88 Z2889 88),Z6600,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z340 79),Z3837,(R Z7583 u108 108),(R u79 Z340 79)⟩,⟨Z1274,Z5144,Z1274,Z1274⟩,⟨Z2214,(R Z6083 u108 108),Z2214,Z2214⟩,⟨(R Z3120 u108 108),(R Z6733 u68 68),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z579,(R Z4298 u86 86),(R Z7731 u116 116),Z579⟩,⟨(R u84 Z1440 84),(R Z5472 u36 36),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6280,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),Z6897,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z722,Z4730,Z722,Z722⟩,⟨(R u88 Z1643 88),(R (R (R Z5758 u36 36) u38 38) u102 102),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2652,(R Z6482 u116 116),Z2652,Z2652⟩,⟨Z3420,(R Z7035 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3699,(R Z7350 u116 116),(R Z163 u36 36)⟩,⟨(R Z1071 u86 86),(R (R Z5003 u38 38) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2028 u104 104),(R Z5988 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6656 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3877,Z7629,(R u1 Z415 1)⟩,⟨(R u26 (R u18 Z1302 18) 26),Z5179,(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6110,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3162 127),(R Z6791 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z4490,(R Z7852 u116 116),(R (R Z617 u68 68) u108 108)⟩,⟨Z1495,(R Z5615 u36 36),Z1495,Z1495⟩,⟨(R u49 Z2509 49),Z6316,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3267 63),Z6936,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4788 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5784 u36 36),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2738 113),(R Z6514 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3489,(R Z7079 u116 116),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3563,Z7116,(R u1 Z9 1)⟩,⟨(R u15 Z767 15),(R Z4860 u36 36),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1801,(R (R Z5812 u38 38) u102 102),Z1801,Z1801⟩,⟨(R (R Z2802 u86 86) u102 102),Z6547,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z244,Z3747,Z7430,Z244⟩,⟨(R Z1154 u24 24),Z5030,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2113 106),(R Z6027 u68 68),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3024 63),(R Z6688 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 Z489 106),Z4038,(R Z7662 u108 108),(R u106 Z489 106)⟩,⟨Z1382,(R (R (R (R Z5373 u36 36) u38 38) u86 86) u102 102),Z1382,Z1382⟩,⟨Z2347,Z6147,Z2347,Z2347⟩,⟨Z3213,(R Z6831 u68 68),Z3213,Z3213⟩⟩,⟨⟨Z688,(R Z4574 u36 36),Z688,Z688⟩,⟨(R u26 Z1517 26),(R (R Z5677 u38 38) u102 102),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2541,Z6412,Z2541,Z2541⟩,⟨Z3318,Z6978,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3616,(R Z7149 u116 116),Z35⟩,⟨(R u26 (R u18 Z881 18) 26),Z4892,(R u26 (R u18 Z881 18) 26),(R u26 (R u18 Z881 18) 26)⟩,⟨Z1885,Z5864,Z1885,Z1885⟩,⟨(R u127 Z2846 127),Z6579,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z300,Z3799,(R Z7487 u116 116),Z300⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5083 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R (R u106 Z2184 106) u108 108),Z6063,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3079,(R Z6713 u68 68),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z543 79),Z4178,Z7695,(R u79 Z543 79)⟩,⟨(R u26 Z1407 26),(R Z5404 u86 86),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2384,Z6236,Z2384,Z2384⟩,⟨(R u63 Z3232 63),(R Z6880 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z709,Z4636,Z709,Z709⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5724 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2595 49),Z6448,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3357,Z7007,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3661,Z7321,(R u1 Z89 1)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R Z4948 u86 86),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116)⟩,⟨Z1977,(R Z5956 u68 68),Z1977,Z1977⟩,⟨(R u49 Z2920 49),Z6615,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3858,Z7587,(R u79 Z346 79)⟩,⟨(R Z1285 u90 90),(R Z5152 u36 36),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2231,Z6088,Z2231,Z2231⟩,⟨Z3124,(R Z6738 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z585,(R Z4310 u86 86),(R Z7761 u108 108),Z585⟩,⟨Z1468,(R (R Z5478 u38 38) u102 102),Z1468,Z1468⟩,⟨(R u40 Z2465 40),Z6288,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3255 127),Z6917,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4741 u36 36),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u88 Z1649 88),(R Z5763 u36 36),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6490,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3437,Z7056,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3716,Z7360,(R (R Z167 u20 20) u36 36)⟩,⟨(R u18 Z1081 18),Z5010,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u40 Z2040 40),(R Z5994 u68 68),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2961,(R Z6664 u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z434 65),Z3882,Z7633,(R u65 Z434 65)⟩,⟨(R u26 Z1307 26),(R (R Z5317 u36 36) u86 86),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2300,Z6121,Z2300,Z2300⟩,⟨(R u127 Z3166 127),(R Z6808 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4510,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1500,(R (R Z5622 u38 38) u102 102),Z1500,Z1500⟩,⟨(R u49 Z2516 49),(R Z6332 u108 108),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3271 63),(R Z6943 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4794 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5790 u38 38) u102 102),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2745 113),Z6519,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3496,Z7096,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,Z7120,(R u65 Z20 65)⟩,⟨(R u79 Z787 79),(R Z4865 u36 36),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1812,(R (R Z5816 u38 38) u102 102),Z1812,Z1812⟩,⟨Z2806,Z6555,Z2806,Z2806⟩⟩,⟨⟨(R Z269 u38 38),Z3759,Z7434,(R Z269 u38 38)⟩,⟨(R u88 Z1161 88),Z5043,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2135,Z6032,Z2135,Z2135⟩,⟨(R u127 Z3045 127),Z6696,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4060 u86 86),(R (R Z7679 u108 108) u116 116),(R u106 Z500 106)⟩,⟨Z1389,(R (R Z5378 u36 36) u86 86),Z1389,Z1389⟩,⟨Z2358,(R Z6152 u108 108),Z2358,Z2358⟩,⟨Z3218,(R (R Z6836 u68 68) u116 116),Z3218,Z3218⟩⟩,⟨⟨Z692,(R (R Z4591 u38 38) u102 102),Z692,Z692⟩,⟨Z1529,(R Z5709 u36 36),Z1529,Z1529⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6428,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3322,Z6982,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R Z7165 u108 108),(R u1 Z39 1)⟩,⟨Z934,Z4910,Z934,Z934⟩,⟨(R Z1894 u38 38),Z5871,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2852 127),Z6588,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3813,Z7569,(R u15 Z315 15)⟩,⟨Z1235,(R (R Z5093 u38 38) u102 102),Z1235,Z1235⟩,⟨(R (R u106 Z2188 106) u108 108),Z6068,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3091,(R Z6720 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z551 79),(R Z4263 u86 86),Z7722,(R u79 Z551 79)⟩,⟨Z1426,(R Z5411 u86 86),Z1426,Z1426⟩,⟨(R u106 Z2393 106),Z6250,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3238 63),Z6885,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z714,Z4686,Z714,Z714⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5747,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2609 49),Z6460,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3375,(R Z7027 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3670,Z7331,(R u1 Z100 1)⟩,⟨(R Z1044 u17 17),Z4980,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1990,(R Z5966 u68 68),Z1990,Z1990⟩,⟨(R u49 Z2930 49),(R Z6620 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u40 Z360 40),Z3863,Z7604,(R u40 Z360 40)⟩,⟨(R u26 Z1291 26),(R (R Z5157 u38 38) u102 102),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2238 u108 108),Z6094,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3128 63),(R Z6746 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z591,Z4422,Z7768,Z591⟩,⟨Z1478,(R Z5598 u36 36),Z1478,Z1478⟩,⟨(R u40 Z2469 40),Z6298,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u127 Z3259 127),Z6922,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4747,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5767 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2701 49),Z6496,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3458,Z7064,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3725,(R Z7391 u108 108),(R u1 Z201 1)⟩,⟨Z1085,(R Z5016 u36 36),Z1085,Z1085⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z6007 u68 68),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z2976,Z6671,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z446 65),Z3903,(R Z7638 u108 108),(R u65 Z446 65)⟩,⟨Z1343,(R (R Z5342 u36 36) u86 86),Z1343,Z1343⟩,⟨Z2314,Z6127,Z2314,Z2314⟩,⟨Z3195,(R (R Z6815 u68 68) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z647 79),Z4522,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1504,Z5648,Z1504,Z1504⟩,⟨(R u113 Z2526 113),(R Z6340 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3291 127),Z6960,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4803 u36 36),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1761 u102 102),(R (R Z5794 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2766,(R Z6524 u116 116),Z2766,Z2766⟩,⟨Z3506,(R Z7102 u108 108),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R Z7125 u116 116),(R u65 Z24 65)⟩,⟨(R u79 Z791 79),(R (R Z4870 u38 38) u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1817,Z5830,Z1817,Z1817⟩,⟨(R u63 Z2815 63),(R Z6560 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z275,Z3765,(R Z7441 u116 116),Z275⟩,⟨Z1168,Z5051,Z1168,Z1168⟩,⟨(R u106 Z2170 106),Z6044,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3056 127),(R Z6703 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4119,Z7684,(R u15 Z513 15)⟩,⟨Z1394,(R (R (R Z5382 u38 38) u86 86) u102 102),Z1394,Z1394⟩,⟨(R Z2372 u38 38),(R Z6159 u116 116),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3222,(R (R Z6845 u68 68) u116 116),Z3222,Z3222⟩⟩,⟨⟨Z696,(R (R Z4610 u38 38) u102 102),Z696,Z696⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5715 u36 36),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2549 49),Z6436,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,Z6988,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3637,Z7169,(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R Z941 u17 17) u20 20),Z4917,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1912,Z5890,Z1912,Z1912⟩,⟨(R u40 Z2865 40),Z6595,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u79 Z328 79),Z3829,Z7576,(R u79 Z328 79)⟩,⟨(R u26 Z1241 26),(R (R Z5129 u38 38) u102 102),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2197,Z6078,Z2197,Z2197⟩,⟨Z3101,(R (R Z6728 u68 68) u116 116),Z3101,Z3101⟩⟩,⟨⟨Z562,(R (R (R Z4278 u38 38) u86 86) u102 102),(R Z7726 u108 108),Z562⟩,⟨Z1430,(R (R Z5455 u38 38) u102 102),Z1430,Z1430⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6260,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),Z6890,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z718,Z4706,Z718,Z718⟩,⟨(R Z1628 u24 24),(R (R (R Z5753 u36 36) u38 38) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2634 113),(R Z6474 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3397,(R Z7031 u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3692,Z7343,(R u65 Z128 65)⟩,⟨Z1064,Z4988,Z1064,Z1064⟩,⟨Z2022,(R Z5980 u68 68),Z2022,Z2022⟩,⟨(R u113 Z2943 113),Z6627,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3873,(R (R Z7624 u108 108) u116 116),(R u88 Z393 88)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R (R Z5162 u38 38) u102 102),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2249,Z6099,Z2249,Z2249⟩,⟨(R u127 Z3151 127),(R Z6781 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4458,(R (R Z7846 u108 108) u116 116),(R (R Z613 u68 68) u108 108)⟩,⟨Z1482,Z5605,Z1482,Z1482⟩,⟨(R (R Z2502 u104 104) u108 108),Z6306,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3263 127),Z6931,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4759 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5779 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2727 113),Z6503,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3464,Z7069,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3730,Z7397,(R u65 Z225 65)⟩,⟨(R u18 Z1095 18),(R Z5020 u36 36),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2096,(R Z6016 u68 68),Z2096,Z2096⟩,⟨(R u106 Z2994 106),(R Z6676 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3986 u86 86),Z7642,(R u65 Z452 65)⟩,⟨Z1364,(R (R Z5353 u36 36) u86 86),Z1364,Z1364⟩,⟨Z2328,Z6132,Z2328,Z2328⟩,⟨Z3200,(R Z6819 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z658 79),Z4539,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1508,Z5657,Z1508,Z1508⟩,⟨(R u113 Z2530 113),Z6348,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),(R Z6968 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4829 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1787 u36 36),(R (R Z5804 u38 38) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2776 u38 38),Z6530,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3527,Z7107,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3538,(R Z7113 u108 108),(R u1 Z4 1)⟩,⟨(R u15 Z764 15),Z4855,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1798,(R (R Z5809 u38 38) u102 102),Z1798,Z1798⟩,⟨Z2790,Z6538,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z237 65),Z3743,Z7424,(R u65 Z237 65)⟩,⟨(R Z1150 u24 24),(R (R Z5026 u38 38) u102 102),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2109,(R Z6023 u68 68),Z2109,Z2109⟩,⟨(R u106 Z3008 106),(R Z6684 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4014 u38 38) u102 102),Z7651,(R u26 Z473 26)⟩,⟨Z1375,(R Z5367 u86 86),Z1375,Z1375⟩,⟨Z2343,Z6139,Z2343,Z2343⟩,⟨Z3210,(R Z6827 u68 68),Z3210,Z3210⟩⟩,⟨⟨Z678,(R (R (R Z4556 u36 36) u38 38) u102 102),Z678,Z678⟩,⟨Z1514,(R (R Z5674 u38 38) u102 102),Z1514,Z1514⟩,⟨(R u113 Z2537 113),Z6408,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3300 127),Z6973,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,Z7135,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4875 u38 38) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),Z5859,(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2837 127),Z6567,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3793,(R Z7481 u108 108),(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5077 u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u106 Z2181 106),Z6059,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3068,Z6710,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4154 u38 38) u102 102),(R Z7692 u108 108),(R u15 Z525 15)⟩,⟨Z1401,(R (R (R Z5388 u38 38) u86 86) u102 102),Z1401,Z1401⟩,⟨Z2378,Z6166,Z2378,Z2378⟩,⟨Z3227,(R (R Z6876 u68 68) u108 108),Z3227,Z3227⟩⟩,⟨⟨Z706,(R (R Z4619 u38 38) u102 102),Z706,Z706⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5721 u38 38) u102 102),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2575 113),Z6444,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3352,(R Z6998 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3645,(R Z7302 u108 108),(R u65 Z70 65)⟩,⟨(R u84 Z952 84),(R (R (R Z4943 u38 38) u86 86) u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1920 u102 102),(R Z5935 u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u88 Z2900 88),Z6608,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z341 79),Z3842,Z7584,(R u79 Z341 79)⟩,⟨Z1280,Z5147,Z1280,Z1280⟩,⟨Z2215,(R Z6084 u108 108),Z2215,Z2215⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6735 u68 68),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z580,(R Z4302 u86 86),Z7732,Z580⟩,⟨(R Z1443 u90 90),(R (R Z5473 u38 38) u102 102),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6284 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3252 127),(R Z6898 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z723,Z4733,Z723,Z723⟩,⟨Z1645,(R (R (R Z5759 u36 36) u38 38) u102 102),Z1645,Z1645⟩,⟨Z2658,(R Z6484 u116 116),Z2658,Z2658⟩,⟨Z3432,Z7036,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3701,Z7351,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1072 u86 86),Z5004,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2029,(R Z5990 u68 68),Z2029,Z2029⟩,⟨(R u113 Z2955 113),Z6659,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3879,(R Z7630 u116 116),(R u1 Z423 1)⟩,⟨(R u26 (R u18 Z1303 18) 26),Z5183,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6112,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3163 127),(R Z6792 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z618,Z4498,Z618,Z618⟩,⟨Z1496,(R (R Z5619 u38 38) u102 102),Z1496,Z1496⟩,⟨(R u49 Z2510 49),Z6320,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3268 63),Z6937,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4789 u36 36) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5785 u36 36),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2739 113),(R Z6515 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3491,Z7080,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3564,Z7117,(R u1 Z12 1)⟩,⟨(R u15 Z768 15),(R Z4862 u36 36),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1808,(R (R Z5813 u38 38) u102 102),Z1808,Z1808⟩,⟨(R (R Z2803 u86 86) u102 102),Z6548,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z247,Z3749,(R Z7431 u116 116),Z247⟩,⟨(R u88 Z1156 88),Z5032,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2115 106),(R Z6028 u68 68),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3025 63),(R Z6690 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4046,Z7665,(R u106 Z492 106)⟩,⟨Z1383,(R (R Z5374 u36 36) u86 86),Z1383,Z1383⟩,⟨Z2348,Z6148,Z2348,Z2348⟩,⟨Z3214,(R Z6833 u68 68),Z3214,Z3214⟩⟩,⟨⟨Z689,(R Z4578 u36 36),Z689,Z689⟩,⟨(R u26 Z1518 26),(R (R Z5678 u38 38) u102 102),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2542 49),Z6416,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3319,(R Z6979 u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,Z7151,(R u1 Z36 1)⟩,⟨(R u26 (R u18 Z882 18) 26),Z4899,(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,⟨Z1886,Z5865,Z1886,Z1886⟩,⟨(R u127 Z2847 127),Z6580,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3800,Z7488,(R u15 Z308 15)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5084 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R (R u106 Z2185 106) u108 108),Z6064,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3085,(R Z6716 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z544 79),Z4182,Z7696,(R u79 Z544 79)⟩,⟨(R u26 Z1410 26),(R Z5406 u86 86),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u106 Z2386 106),Z6242,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3234 63),(R (R Z6881 u68 68) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z711,Z4638,Z711,Z711⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5730,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),Z6452,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3359,(R Z7013 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3663,Z7322,(R u1 Z90 1)⟩,⟨Z1023,(R Z4950 u86 86),Z1023,Z1023⟩,⟨(R u40 Z1978 40),(R Z5958 u68 68),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u49 Z2921 49),Z6616,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z349,Z3859,(R Z7592 u108 108),Z349⟩,⟨(R Z1286 u90 90),(R Z5153 u36 36),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2235,(R Z6090 u116 116),Z2235,Z2235⟩,⟨(R u63 Z3125 63),(R (R Z6743 u68 68) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z588,(R (R Z4334 u38 38) u102 102),(R Z7762 u108 108),Z588⟩,⟨Z1469,(R (R Z5479 u38 38) u102 102),Z1469,Z1469⟩,⟨Z2466,Z6290,Z2466,Z2466⟩,⟨(R u127 Z3256 127),Z6919,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4742 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u88 Z1650 88),(R Z5764 u36 36),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6492,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3439,Z7057,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z194,Z3719,Z7361,Z194⟩,⟨(R u18 Z1082 18),(R (R (R Z5012 u36 36) u38 38) u102 102),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u40 Z2050 40),(R Z5996 u68 68),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2965,Z6667,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z437 65),Z3883,Z7634,(R u65 Z437 65)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R (R (R Z5318 u38 38) u86 86) u102 102),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2301,Z6122,Z2301,Z2301⟩,⟨Z3175,(R Z6810 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z634 15),(R Z4514 u36 36),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1501 26),(R (R Z5624 u38 38) u102 102),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2518 49),Z6336,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),Z6944,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4795 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z1752 106),(R (R Z5791 u38 38) u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2750,Z6520,Z2750,Z2750⟩,⟨Z3498,Z7097,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,Z7122,(R u65 Z21 65)⟩,⟨(R u79 Z788 79),(R Z4866 u36 36),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1813,Z5824,Z1813,Z1813⟩,⟨(R u63 Z2808 63),Z6556,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z270 u38 38),Z3760,Z7438,(R Z270 u38 38)⟩,⟨(R u88 Z1162 88),Z5046,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2167 106),Z6038,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3049 127),Z6699,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4086 u38 38) u102 102),(R Z7680 u108 108),(R u106 Z503 106)⟩,⟨Z1390,(R (R Z5379 u36 36) u86 86),Z1390,Z1390⟩,⟨Z2364,Z6155,Z2364,Z2364⟩,⟨Z3219,(R Z6837 u68 68),Z3219,Z3219⟩⟩,⟨⟨Z693,(R (R Z4598 u38 38) u102 102),Z693,Z693⟩,⟨Z1530,(R Z5711 u36 36),Z1530,Z1530⟩,⟨(R u49 Z2546 49),(R Z6430 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,Z6983,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R Z7166 u108 108),(R u1 Z40 1)⟩,⟨(R (R Z938 u17 17) u20 20),(R Z4911 u36 36),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R Z1896 u38 38),Z5872,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2855,(R Z6590 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z317 15),Z3817,(R Z7573 u108 108),(R u15 Z317 15)⟩,⟨(R u26 Z1236 26),(R (R Z5118 u38 38) u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2189,Z6070,Z2189,Z2189⟩,⟨Z3093,(R Z6721 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z555 79),(R Z4266 u86 86),(R Z7723 u108 108),(R u79 Z555 79)⟩,⟨Z1427,(R Z5413 u86 86),Z1427,Z1427⟩,⟨(R Z2398 u102 102),Z6252,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3239 63),Z6886,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z715,Z4694,Z715,Z715⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5748,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),Z6464,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3376,(R (R Z7028 u108 108) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3689,Z7332,(R u1 Z104 1)⟩,⟨(R Z1046 u17 17),(R Z4981 u36 36),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2015,(R Z5968 u68 68),Z2015,Z2015⟩,⟨(R u49 Z2932 49),Z6623,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u40 Z366 40),Z3864,Z7610,(R u40 Z366 40)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R (R Z5159 u38 38) u102 102),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨(R Z2240 u108 108),Z6095,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3137 63),(R Z6747 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z594,Z4426,(R Z7815 u116 116),Z594⟩,⟨Z1479,(R (R Z5599 u38 38) u102 102),Z1479,Z1479⟩,⟨(R u40 Z2471 40),Z6300,(R u40 Z2471 40),(R u40 Z2471 40)⟩,⟨(R u127 Z3260 127),(R Z6927 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4749,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5775 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),Z6498,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3460,(R Z7065 u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3726,Z7394,(R u1 Z211 1)⟩,⟨Z1086,(R Z5017 u36 36),Z1086,Z1086⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R Z6008 u68 68),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R u26 Z2978 26),Z6672,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3911 u86 86),Z7639,(R u65 Z447 65)⟩,⟨Z1355,(R (R (R Z5343 u38 38) u86 86) u102 102),Z1355,Z1355⟩,⟨Z2317,Z6128,Z2317,Z2317⟩,⟨Z3196,(R Z6816 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z648 79),Z4530,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1505 26),Z5650,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2527 113),Z6344,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3292 127),Z6961,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4804 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1765,(R (R Z5795 u38 38) u102 102),Z1765,Z1765⟩,⟨Z2768,Z6526,Z2768,Z2768⟩,⟨Z3517,(R Z7104 u116 116),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,Z7126,(R u65 Z25 65)⟩,⟨(R u79 Z792 79),(R (R Z4871 u38 38) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5833,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u63 Z2821 63),Z6562,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z284,Z3767,Z7442,Z284⟩,⟨Z1171,Z5053,Z1171,Z1171⟩,⟨(R u106 Z2171 106),Z6050,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3057 127),(R Z6704 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4126 u86 86),(R Z7685 u116 116),(R u15 Z517 15)⟩,⟨(R u26 Z1395 26),(R (R (R Z5384 u38 38) u86 86) u102 102),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6160 u116 116),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3223,(R Z6846 u68 68),Z3223,Z3223⟩⟩,⟨⟨Z697,(R (R Z4611 u38 38) u102 102),Z697,Z697⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5716 u36 36),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6438 u116 116),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3328,(R Z6989 u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R Z7170 u116 116),(R u1 Z44 1)⟩,⟨(R u84 Z948 84),Z4920,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1913,Z5914,Z1913,Z1913⟩,⟨Z2870,Z6596,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z331 79),Z3830,Z7577,(R u79 Z331 79)⟩,⟨(R u26 Z1242 26),Z5137,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2198,Z6079,Z2198,Z2198⟩,⟨Z3110,(R Z6729 u68 68),Z3110,Z3110⟩⟩,⟨⟨Z565,(R (R (R Z4279 u38 38) u86 86) u102 102),(R Z7727 u116 116),Z565⟩,⟨(R u84 Z1437 84),(R (R (R Z5464 u36 36) u38 38) u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6264,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),Z6891,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z719,Z4710,Z719,Z719⟩,⟨Z1629,(R (R (R Z5755 u36 36) u38 38) u102 102),Z1629,Z1629⟩,⟨(R u113 Z2635 113),(R Z6475 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3412,Z7032,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3694,Z7347,(R u65 Z129 65)⟩,⟨Z1065,Z4989,Z1065,Z1065⟩,⟨(R Z2024 u104 104),(R Z5982 u68 68),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2946 113),Z6628,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3874,(R Z7625 u108 108),(R (R Z401 u68 68) u104 104)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R (R Z5163 u38 38) u102 102),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2252,Z6100,Z2252,Z2252⟩,⟨(R u127 Z3152 127),(R Z6782 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4466,(R (R Z7847 u108 108) u116 116),(R Z614 u108 108)⟩,⟨Z1490,Z5606,Z1490,Z1490⟩,⟨(R Z2503 u108 108),Z6310,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3264,Z6933,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z743 79),Z4764,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5781 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),Z6504,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3465,Z7070,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3732,Z7411,(R u65 Z226 65)⟩,⟨Z1096,(R (R Z5021 u38 38) u102 102),Z1096,Z1096⟩,⟨(R Z2104 u42 42),(R (R Z6018 u68 68) u116 116),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z2997 106),(R (R Z6679 u108 108) u116 116),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z455,Z3998,Z7643,Z455⟩,⟨Z1366,(R (R (R Z5354 u38 38) u86 86) u102 102),Z1366,Z1366⟩,⟨Z2329,Z6134,Z2329,Z2329⟩,⟨Z3201,(R Z6821 u68 68),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z659 79),Z4546,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1509,Z5662,Z1509,Z1509⟩,⟨(R u113 Z2531 113),Z6402,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3296 127),Z6969,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4836,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1788 u36 36),(R (R Z5805 u38 38) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2777 u38 38),Z6531,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3528,Z7108,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3539,Z7114,(R u1 Z5 1)⟩,⟨(R u15 Z765 15),Z4857,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1799,(R (R Z5810 u38 38) u102 102),Z1799,Z1799⟩,⟨(R Z2800 u102 102),Z6539,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3745,Z7425,(R u65 Z238 65)⟩,⟨(R Z1151 u24 24),(R (R Z5027 u38 38) u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2110 106),(R Z6024 u68 68),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3013 u90 90),(R Z6686 u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z481 u42 42),Z4018,(R Z7655 u108 108),(R Z481 u42 42)⟩,⟨Z1377,(R Z5369 u86 86),Z1377,Z1377⟩,⟨Z2344,Z6140,Z2344,Z2344⟩,⟨Z3211,(R Z6828 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z679,(R Z4558 u36 36),Z679,Z679⟩,⟨Z1515,(R (R Z5675 u38 38) u102 102),Z1515,Z1515⟩,⟨(R u113 Z2538 113),Z6410,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3316,Z6974,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,Z7136,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4881,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),Z5862,(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2840 127),Z6568,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3794,Z7484,(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 Z1218 88),(R (R Z5078 u36 36) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2182 106),Z6060,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3071,Z6711,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z531 15),Z4170,Z7693,(R u15 Z531 15)⟩,⟨Z1404,(R (R (R Z5389 u38 38) u86 86) u102 102),Z1404,Z1404⟩,⟨(R u106 Z2380 106),Z6167,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3228,(R (R Z6877 u68 68) u108 108),Z3228,Z3228⟩⟩,⟨⟨Z707,Z4630,Z707,Z707⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5722 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6446,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3353,Z6999,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3647,Z7305,(R (R Z87 u68 68) u82 82)⟩,⟨Z969,(R Z4946 u86 86),Z969,Z969⟩,⟨(R Z1922 u102 102),Z5947,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6610 u108 108),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z343 79),Z3847,(R Z7585 u116 116),(R u79 Z343 79)⟩,⟨(R Z1282 u90 90),(R (R (R Z5148 u36 36) u38 38) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2229,Z6086,Z2229,Z2229⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6736 u68 68),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z581,(R Z4306 u86 86),Z7758,Z581⟩,⟨Z1447,(R (R Z5476 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6286,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),Z6899,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4738,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u88 Z1646 88),(R (R (R Z5760 u36 36) u38 38) u102 102),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R Z2668 u36 36),Z6487,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3433,Z7053,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3703,Z7352,(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1074 u86 86),Z5008,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z2038 40),(R Z5991 u68 68),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2956 113),Z6660,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3880,(R Z7631 u116 116),(R u1 Z424 1)⟩,⟨(R u26 (R u18 Z1305 18) 26),Z5185,(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R (R Z2268 u36 36) u42 42),Z6118,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3164 127),(R Z6806 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4502,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1497,(R (R Z5620 u38 38) u102 102),Z1497,Z1497⟩,⟨(R u49 Z2514 49),Z6328,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),(R Z6941 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4790 u38 38) u86 86) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5786 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2743 113),(R Z6516 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3493,Z7081,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3566,Z7118,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z785 79),(R Z4863 u36 36),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1809,(R (R Z5814 u38 38) u102 102),Z1809,Z1809⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6551 u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z261,Z3756,Z7432,Z261⟩,⟨(R u88 Z1158 88),Z5034,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2116 106),Z6030,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3030 63),(R Z6691 u116 116),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z496,Z4050,(R Z7673 u108 108),Z496⟩,⟨Z1387,(R (R Z5376 u36 36) u86 86),Z1387,Z1387⟩,⟨Z2351,(R Z6150 u108 108),Z2351,Z2351⟩,⟨Z3216,(R (R Z6834 u68 68) u108 108),Z3216,Z3216⟩⟩,⟨⟨Z690,(R Z4582 u36 36),Z690,Z690⟩,⟨(R u26 Z1519 26),(R (R Z5679 u38 38) u102 102),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2543 49),Z6418,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,Z6980,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R Z7163 u108 108),(R u1 Z37 1)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),Z4901,(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨(R Z1892 u38 38),Z5868,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2849 127),(R Z6582 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3810,Z7567,(R u15 Z309 15)⟩,⟨(R u88 Z1228 88),(R Z5087 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6066,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3086,(R Z6718 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z545 79),Z4186,(R Z7709 u116 116),(R u79 Z545 79)⟩,⟨Z1413,(R Z5407 u86 86),Z1413,Z1413⟩,⟨(R u106 Z2387 106),Z6244,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3235 63),(R (R Z6882 u68 68) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z712,Z4674,Z712,Z712⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5739,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2598 49),Z6455,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3372,(R Z7024 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,(R Z7327 u108 108),(R u1 Z91 1)⟩,⟨Z1025,(R Z4951 u86 86),Z1025,Z1025⟩,⟨(R u40 Z1981 40),(R Z5959 u68 68),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u49 Z2927 49),(R Z6618 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z353,Z3860,(R Z7594 u116 116),Z353⟩,⟨Z1287,(R Z5155 u36 36),Z1287,Z1287⟩,⟨(R Z2236 u108 108),(R Z6091 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3126 63),(R Z6744 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z589,Z4346,(R Z7766 u116 116),Z589⟩,⟨Z1470,(R (R Z5480 u38 38) u102 102),Z1470,Z1470⟩,⟨Z2467,Z6291,Z2467,Z2467⟩,⟨(R u127 Z3257 127),Z6920,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4745,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1655,(R Z5765 u36 36),Z1655,Z1655⟩,⟨(R (R Z2673 u20 20) u36 36),Z6494,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3452,Z7058,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3722,Z7376,(R u1 Z199 1)⟩,⟨(R u18 Z1083 18),(R Z5013 u36 36),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z5998 u68 68),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨Z2966,Z6668,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z440 65),Z3885,Z7635,(R u65 Z440 65)⟩,⟨(R u26 Z1311 26),(R Z5340 u86 86),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2303,Z6124,Z2303,Z2303⟩,⟨Z3177,(R (R Z6813 u68 68) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4518 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1502,Z5630,Z1502,Z1502⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6338 u116 116),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3273 63),Z6945,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4797 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u106 Z1753 106),(R (R Z5792 u38 38) u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2753,(R Z6522 u116 116),Z2753,Z2753⟩,⟨Z3500,Z7098,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R Z7123 u108 108),(R u65 Z22 65)⟩,⟨(R u79 Z789 79),(R Z4867 u36 36),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1814,Z5826,Z1814,Z1814⟩,⟨(R u63 Z2811 63),(R Z6558 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z272 u38 38),Z3762,(R Z7439 u108 108),(R Z272 u38 38)⟩,⟨(R u88 Z1165 88),Z5047,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2168 106),Z6040,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3050 127),Z6700,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4110,(R Z7681 u108 108),(R Z506 u90 90)⟩,⟨Z1392,(R (R Z5380 u36 36) u86 86),Z1392,Z1392⟩,⟨(R (R Z2369 u38 38) u42 42),Z6156,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3220,(R Z6838 u68 68),Z3220,Z3220⟩⟩,⟨⟨Z694,(R (R Z4606 u38 38) u102 102),Z694,Z694⟩,⟨Z1536,(R Z5712 u36 36),Z1536,Z1536⟩,⟨(R u49 Z2547 49),(R Z6431 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,Z6986,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3633,(R Z7167 u116 116),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z939 u17 17) u20 20),(R (R Z4912 u38 38) u102 102),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨Z1897,Z5878,Z1897,Z1897⟩,⟨Z2859,(R Z6592 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z318 15),Z3823,Z7574,(R u15 Z318 15)⟩,⟨(R u26 Z1238 26),Z5127,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2191,Z6071,Z2191,Z2191⟩,⟨Z3094,(R (R Z6726 u68 68) u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z556 79),(R Z4267 u86 86),(R (R Z7724 u108 108) u116 116),(R u79 Z556 79)⟩,⟨(R u84 Z1428 84),(R Z5414 u86 86),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2401,Z6254,Z2401,Z2401⟩,⟨(R u63 Z3241 63),Z6888,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z716,Z4698,Z716,Z716⟩,⟨Z1606,Z5750,Z1606,Z1606⟩,⟨(R u113 Z2632 113),Z6472,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3378,(R Z7029 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3690,(R Z7338 u108 108),(R u65 Z126 65)⟩,⟨(R Z1048 u17 17),(R (R Z4982 u38 38) u102 102),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2016,(R Z5970 u68 68),Z2016,Z2016⟩,⟨Z2935,Z6624,Z2935,Z2935⟩⟩,⟨⟨(R Z374 u24 24),Z3866,Z7611,(R Z374 u24 24)⟩,⟨(R u26 Z1294 26),(R (R Z5160 u38 38) u102 102),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2241,Z6096,Z2241,Z2241⟩,⟨(R u63 Z3139 63),(R Z6766 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z603,(R (R Z4434 u38 38) u102 102),Z7817,Z603⟩,⟨Z1480,Z5600,Z1480,Z1480⟩,⟨Z2477,Z6301,Z2477,Z2477⟩,⟨(R u127 Z3261 127),(R Z6929 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4757,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5777 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),Z6499,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3462,Z7066,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3727,(R Z7395 u116 116),(R u1 Z213 1)⟩,⟨(R u18 Z1093 18),(R Z5018 u36 36),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2083,(R (R Z6010 u68 68) u108 108),Z2083,Z2083⟩,⟨(R Z2986 u42 42),(R Z6674 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z449 65),Z3927,(R Z7640 u116 116),(R u65 Z449 65)⟩,⟨Z1356,(R Z5348 u86 86),Z1356,Z1356⟩,⟨Z2318,Z6130,Z2318,Z2318⟩,⟨Z3197,(R Z6817 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z656 79),Z4534,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1506 26),(R Z5653 u36 36),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2528 113),Z6346,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3293 127),(R Z6966 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4827,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1783,(R (R Z5802 u38 38) u102 102),Z1783,Z1783⟩,⟨(R Z2774 u38 38),Z6527,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3524,Z7105,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,Z7127,(R u65 Z26 65)⟩,⟨(R u79 Z793 79),(R (R Z4872 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5835,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R u63 Z2824 63),Z6563,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3771,Z7443,(R Z294 u86 86)⟩,⟨Z1181,Z5054,Z1181,Z1181⟩,⟨(R u106 Z2172 106),Z6052,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3061 127),(R Z6706 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4138,(R Z7686 u116 116),(R u15 Z518 15)⟩,⟨(R u26 Z1397 26),(R (R (R Z5385 u38 38) u86 86) u102 102),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6162,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3224,(R Z6847 u68 68),Z3224,Z3224⟩⟩,⟨⟨Z702,(R (R Z4614 u38 38) u102 102),Z702,Z702⟩,⟨(R Z1549 u90 90),(R (R Z5717 u38 38) u102 102),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6440 u116 116),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3333,Z6990,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3641,(R Z7171 u116 116),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u84 Z949 84),(R Z4939 u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1917,Z5915,Z1917,Z1917⟩,⟨(R u40 Z2871 40),Z6598,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u79 Z334 79),Z3832,Z7578,(R u79 Z334 79)⟩,⟨Z1247,(R Z5138 u36 36),Z1247,Z1247⟩,⟨Z2211,Z6080,Z2211,Z2211⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6730 u68 68),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z569,(R Z4290 u86 86),Z7729,Z569⟩,⟨(R u84 Z1438 84),(R Z5465 u36 36),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6272,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),Z6895,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z720,Z4722,Z720,Z720⟩,⟨(R Z1630 u24 24),(R (R (R Z5756 u36 36) u38 38) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2636 113),(R Z6476 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3417,Z7033,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3696,(R Z7348 u108 108),(R u65 Z130 65)⟩,⟨Z1069,(R (R Z4993 u38 38) u102 102),Z1069,Z1069⟩,⟨(R Z2025 u104 104),(R Z5984 u68 68),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2947 113),(R Z6654 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z406,Z3875,(R Z7626 u108 108),Z406⟩,⟨(R u26 Z1298 26),(R (R Z5164 u38 38) u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2261,Z6106,Z2261,Z2261⟩,⟨(R u127 Z3153 127),(R (R Z6788 u68 68) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4470,(R Z7848 u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1491,(R (R (R Z5608 u36 36) u38 38) u102 102),Z1491,Z1491⟩,⟨(R Z2504 u104 104),Z6311,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3265 63),Z6934,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4786 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5782 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),Z6511,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3467,Z7071,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3735,Z7412,(R u65 Z227 65)⟩,⟨(R Z1100 u24 24),(R (R Z5023 u38 38) u102 102),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2105 u42 42),(R (R Z6019 u68 68) u116 116),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3002,(R (R Z6680 u108 108) u116 116),Z3002,Z3002⟩⟩,⟨⟨Z459,Z4002,(R Z7647 u108 108),Z459⟩,⟨Z1369,(R (R Z5363 u36 36) u86 86),Z1369,Z1369⟩,⟨Z2338,Z6135,Z2338,Z2338⟩,⟨Z3202,(R (R Z6824 u68 68) u108 108),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z660 79),Z4550,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1511 26),(R (R (R Z5663 u36 36) u38 38) u102 102),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2533 113),Z6404,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3297 127),Z6970,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4840 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1789 u36 36),(R (R Z5806 u38 38) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2778 u38 38),Z6532,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3531,Z7109,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3540,(R Z7115 u116 116),(R u1 Z8 1)⟩,⟨(R u15 Z766 15),(R (R (R Z4859 u36 36) u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1800,(R (R Z5811 u38 38) u102 102),Z1800,Z1800⟩,⟨(R Z2801 u86 86),Z6540,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z239 65),Z3746,(R Z7429 u108 108),(R u65 Z239 65)⟩,⟨(R Z1153 u24 24),(R (R Z5028 u38 38) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2112 106),(R Z6026 u68 68),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3018,(R Z6687 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z486,Z4034,Z7658,Z486⟩,⟨Z1381,(R Z5372 u86 86),Z1381,Z1381⟩,⟨Z2345,Z6146,Z2345,Z2345⟩,⟨Z3212,(R Z6829 u68 68),Z3212,Z3212⟩⟩,⟨⟨Z680,(R Z4566 u36 36),Z680,Z680⟩,⟨Z1516,(R (R Z5676 u38 38) u102 102),Z1516,Z1516⟩,⟨(R u113 Z2540 113),Z6411,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,(R Z6977 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,Z7144,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4890,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,Z5863,Z1871,Z1871⟩,⟨(R u127 Z2841 127),Z6572,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3797,(R Z7486 u116 116),(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R (R Z5079 u38 38) u86 86) u102 102),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R (R u106 Z2183 106) u108 108),Z6062,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3073,Z6712,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z539 79),Z4174,(R Z7694 u116 116),(R u79 Z539 79)⟩,⟨(R u26 Z1406 26),(R Z5396 u86 86),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u106 Z2381 106),Z6168,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3229,(R Z6879 u68 68),Z3229,Z3229⟩⟩,⟨⟨Z708,Z4634,Z708,Z708⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5723 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,Z6447,Z2594,Z2594⟩,⟨Z3355,Z7000,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3651,Z7306,Z88⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4947 u86 86),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1923,(R Z5954 u68 68),Z1923,Z1923⟩,⟨Z2912,(R Z6612 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z344 79),Z3854,Z7586,(R u79 Z344 79)⟩,⟨(R Z1283 u90 90),(R Z5151 u36 36),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2230,Z6087,Z2230,Z2230⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6737 u68 68),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z583,(R Z4308 u86 86),(R (R Z7760 u108 108) u116 116),Z583⟩,⟨Z1452,(R (R Z5477 u38 38) u102 102),Z1452,Z1452⟩,⟨Z2454,Z6287,Z2454,Z2454⟩,⟨(R u127 Z3254 127),Z6900,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4740,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u88 Z1647 88),(R Z5762 u36 36),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6488,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3434,Z7055,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3704,(R Z7357 u108 108),(R (R Z166 u20 20) u36 36)⟩,⟨Z1075,Z5009,Z1075,Z1075⟩,⟨(R u40 Z2039 40),(R Z5992 u68 68),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2958 113),(R Z6663 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3881,Z7632,(R u1 Z426 1)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R Z5315 u86 86),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2295,Z6120,Z2295,Z2295⟩,⟨(R u127 Z3165 127),(R Z6807 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4506,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1499,(R (R Z5621 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u49 Z2515 49),(R Z6330 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),Z6942,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4793 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5788 u36 36),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2744 113),Z6518,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3495,Z7095,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,Z7119,(R u65 Z19 65)⟩,⟨(R u79 Z786 79),(R Z4864 u36 36),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1810,(R (R Z5815 u38 38) u102 102),Z1810,Z1810⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6552 u108 108),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z268,Z3758,Z7433,Z268⟩,⟨(R u88 Z1159 88),Z5035,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2119 106),Z6031,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3037 63),(R Z6692 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4058 u86 86),(R Z7678 u108 108),(R u106 Z498 106)⟩,⟨Z1388,(R (R Z5377 u36 36) u86 86),Z1388,Z1388⟩,⟨Z2352,(R Z6151 u108 108),Z2352,Z2352⟩,⟨Z3217,(R Z6835 u68 68),Z3217,Z3217⟩⟩,⟨⟨Z691,(R (R Z4590 u38 38) u102 102),Z691,Z691⟩,⟨Z1520,(R (R (R Z5708 u36 36) u38 38) u102 102),Z1520,Z1520⟩,⟨(R u49 Z2544 49),Z6420,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3321,Z6981,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3619,(R (R Z7164 u108 108) u116 116),(R u18 (R u1 Z38 1) 18)⟩,⟨Z917,(R Z4905 u86 86),Z917,Z917⟩,⟨(R Z1893 u38 38),Z5869,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2850 127),(R Z6584 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3811,Z7568,(R u15 Z314 15)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5092 u36 36),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u106 Z2187 106),Z6067,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3087,(R Z6719 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z550 79),(R Z4262 u86 86),Z7711,(R u79 Z550 79)⟩,⟨(R u84 Z1425 84),(R Z5408 u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2390,Z6248,Z2390,Z2390⟩,⟨(R u63 Z3237 63),(R Z6883 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z713,Z4678,Z713,Z713⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5743,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2608 49),Z6456,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3373,Z7026,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3666,Z7330,(R u1 Z92 1)⟩,⟨Z1038,(R (R Z4957 u38 38) u102 102),Z1038,Z1038⟩,⟨Z1989,(R Z5960 u68 68),Z1989,Z1989⟩,⟨(R u49 Z2929 49),(R Z6619 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u40 Z357 40),Z3861,Z7596,(R u40 Z357 40)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R Z5156 u36 36),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨(R Z2237 u108 108),(R Z6092 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3127 63),(R (R Z6745 u68 68) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z590,Z4348,(R Z7767 u116 116),Z590⟩,⟨Z1471,(R (R Z5589 u38 38) u102 102),Z1471,Z1471⟩,⟨(R u40 Z2468 40),Z6292,(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u127 Z3258 127),Z6921,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4746,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5766 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,Z6495,Z2700,Z2700⟩,⟨Z3456,(R Z7063 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3724,(R Z7390 u108 108),(R u1 Z200 1)⟩,⟨Z1084,(R Z5015 u36 36),Z1084,Z1084⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R Z6000 u68 68),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u26 Z2969 26),Z6670,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u65 Z441 65),Z3886,Z7637,(R u65 Z441 65)⟩,⟨Z1341,(R Z5341 u86 86),Z1341,Z1341⟩,⟨Z2304,Z6126,Z2304,Z2304⟩,⟨Z3194,(R Z6814 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4520 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1503,Z5638,Z1503,Z1503⟩,⟨(R u113 Z2525 113),(R Z6339 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3274 63),Z6959,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4798 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u106 Z1758 106),(R (R Z5793 u38 38) u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2757,(R Z6523 u116 116),Z2757,Z2757⟩,⟨Z3505,Z7101,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,Z7124,(R u65 Z23 65)⟩,⟨(R u79 Z790 79),(R (R Z4868 u38 38) u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1815,Z5828,Z1815,Z1815⟩,⟨(R u63 Z2814 63),(R Z6559 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z273 u38 38),Z3763,Z7440,(R Z273 u38 38)⟩,⟨Z1167,Z5050,Z1167,Z1167⟩,⟨(R u106 Z2169 106),Z6042,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3051 127),(R Z6702 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z512,Z4118,Z7683,Z512⟩,⟨Z1393,(R (R Z5381 u36 36) u86 86),Z1393,Z1393⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6158 u116 116),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3221,(R (R Z6843 u68 68) u108 108),Z3221,Z3221⟩⟩,⟨⟨Z695,(R (R Z4607 u38 38) u102 102),Z695,Z695⟩,⟨Z1542,(R Z5713 u36 36),Z1542,Z1542⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6432 u108 108),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3326,(R Z6987 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,Z7168,(R u1 Z42 1)⟩,⟨(R (R Z940 u17 17) u20 20),Z4916,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1911,Z5882,Z1911,Z1911⟩,⟨Z2860,Z6594,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z320 15),Z3828,(R Z7575 u116 116),(R u15 Z320 15)⟩,⟨(R u26 Z1239 26),(R Z5128 u36 36),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2193,Z6072,Z2193,Z2193⟩,⟨Z3096,(R Z6727 u68 68),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z557 79),(R Z4270 u86 86),(R Z7725 u108 108),(R u79 Z557 79)⟩,⟨(R u84 Z1429 84),(R Z5415 u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6256,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3242 63),Z6889,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z717,Z4702,Z717,Z717⟩,⟨(R Z1627 u24 24),Z5751,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2633 113),(R Z6473 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3380,(R Z7030 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3691,Z7341,(R u65 Z127 65)⟩,⟨Z1063,Z4983,Z1063,Z1063⟩,⟨Z2019,(R Z5978 u68 68),Z2019,Z2019⟩,⟨(R u113 Z2940 113),Z6626,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3868,(R Z7623 u108 108),(R u88 Z382 88)⟩,⟨(R u26 Z1295 26),(R (R Z5161 u38 38) u102 102),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2248,Z6098,Z2248,Z2248⟩,⟨(R u63 Z3140 63),(R Z6768 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z612 u68 68),Z4450,(R Z7844 u108 108),(R Z612 u68 68)⟩,⟨Z1481,Z5604,Z1481,Z1481⟩,⟨(R (R Z2501 u104 104) u108 108),Z6304,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3262 127),Z6930,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4758 u36 36),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5778 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),Z6500,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3463,Z7067,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3729,(R Z7396 u116 116),(R u65 Z221 65)⟩,⟨(R u18 Z1094 18),(R Z5019 u36 36),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2095,(R (R Z6012 u68 68) u108 108),Z2095,Z2095⟩,⟨Z2992,(R Z6675 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z450 65),Z3978,Z7641,(R u65 Z450 65)⟩,⟨Z1363,(R Z5350 u86 86),Z1363,Z1363⟩,⟨Z2326,Z6131,Z2326,Z2326⟩,⟨Z3199,(R Z6818 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z657 79),Z4538,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1507 26),(R (R Z5654 u38 38) u102 102),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2529 113),Z6347,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3294 127),Z6967,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z758,(R Z4828 u36 36),Z758,Z758⟩,⟨(R Z1786 u36 36),(R (R Z5803 u38 38) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2775,Z6528,Z2775,Z2775⟩,⟨Z3525,Z7106,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3595,(R Z7132 u108 108),(R u65 Z28 65)⟩,⟨(R u79 Z794 79),(R (R Z4873 u38 38) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5853,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z2826 63),Z6564,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z295 u102 102),Z3773,Z7451,(R Z295 u102 102)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5056,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u106 Z2179 106),Z6056,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3062 127),(R Z6707 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4142,Z7687,(R u15 Z519 15)⟩,⟨(R u26 Z1398 26),(R (R (R Z5386 u38 38) u86 86) u102 102),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u106 Z2375 106),Z6163,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3225,(R (R Z6860 u68 68) u116 116),Z3225,Z3225⟩⟩,⟨⟨Z703,(R (R Z4615 u38 38) u102 102),Z703,Z703⟩,⟨(R Z1550 u86 86),(R (R Z5719 u38 38) u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2572 113),Z6442,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3341,Z6991,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,Z7172,(R u65 Z66 65)⟩,⟨(R u84 Z950 84),(R Z4941 u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1918 u102 102),Z5922,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2881 u24 24),Z6599,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z335 79),Z3835,Z7580,(R u79 Z335 79)⟩,⟨Z1273,(R (R Z5139 u38 38) u102 102),Z1273,Z1273⟩,⟨Z2212,(R Z6082 u108 108),Z2212,Z2212⟩,⟨(R Z3119 u116 116),(R Z6732 u68 68),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z574,(R Z4294 u86 86),(R Z7730 u116 116),Z574⟩,⟨Z1439,(R Z5471 u36 36),Z1439,Z1439⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6276 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3250 127),(R Z6896 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z721,Z4726,Z721,Z721⟩,⟨(R Z1631 u24 24),(R (R (R Z5757 u36 36) u38 38) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2645 u116 116),Z6480,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3418,(R Z7034 u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3697,Z7349,(R Z139 u68 68)⟩,⟨(R Z1070 u86 86),(R Z5002 u36 36),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2027 u104 104),(R Z5986 u68 68),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2952 113),(R Z6655 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3876,(R Z7627 u116 116),(R u1 Z414 1)⟩,⟨(R u26 (R u18 Z1299 18) 26),Z5170,(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6108,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3154 127),(R (R Z6790 u68 68) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R (R Z4478 u38 38) u102 102),(R Z7850 u116 116),(R (R Z616 u68 68) u108 108)⟩,⟨Z1494,(R Z5614 u36 36),Z1494,Z1494⟩,⟨(R (R Z2505 u104 104) u108 108),Z6312,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3266 63),Z6935,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4787 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1712,(R Z5783 u36 36),Z1712,Z1712⟩,⟨(R u113 Z2733 113),Z6512,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3488,(R Z7077 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3739,Z7422,(R u65 Z232 65)⟩,⟨Z1129,(R (R Z5024 u38 38) u102 102),Z1129,Z1129⟩,⟨(R Z2107 u42 42),(R (R Z6020 u68 68) u116 116),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3003 106),(R Z6682 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u26 Z462 26),Z4006,(R Z7649 u116 116),(R u26 Z462 26)⟩,⟨Z1370,(R (R (R Z5364 u38 38) u86 86) u102 102),Z1370,Z1370⟩,⟨Z2339,Z6136,Z2339,Z2339⟩,⟨Z3203,(R Z6825 u68 68),Z3203,Z3203⟩⟩,⟨⟨Z669,(R (R (R Z4554 u36 36) u38 38) u102 102),Z669,Z669⟩,⟨(R u26 Z1512 26),(R Z5669 u36 36),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2534 113),Z6406,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3298 127),Z6971,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4849 u36 36),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1796,(R (R Z5807 u38 38) u102 102),Z1796,Z1796⟩,⟨(R Z2779 u38 38),Z6534,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3533,Z7110,Z3533,Z3533⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40407 ok40407)
