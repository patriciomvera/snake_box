import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s31324 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837759151358033948) (lf 8707854084876131860516) (lf 57349)) (node (lf 1515685) (lf 8855446047466539712540) (lf 1515685) (lf 1515685)) (node (lf 184724396556304) (lf 105015708942344) (lf 184724396556304) (lf 184724396556304)) (node (lf 141303956283577) (lf 101158827950088) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 24740957888523) (lf 981886984287633466) (lf 1062942977796407338) (lf 24740957888523)) (node (lf 102816619585683) (lf 1080987063388209196) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711885001) (lf 1004406080929234964) (lf 16711885001) (lf 16711885001)) (node (lf 8658034801) (lf 16375414792) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429642899) (lf 79168327221264) (lf 1098993770416455740) (lf 14429642899)) (node (lf 103916399583387) (lf 8264979114614571089974) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876131) (lf 1062954526560845862) (lf 1876131) (lf 1876131)) (node (lf 3359023) (lf 134153572483084) (lf 3359023) (lf 3359023))) (node (node (lf 1319055) (lf 1116971880478834704) (lf 1319055) (lf 1319055)) (node (lf 113812943986823) (lf 1117005970708299854) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175177957) (lf 909834883244310596) (lf 16175177957) (lf 16175177957)) (node (lf 3539297) (lf 1098989369685524500) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1335435) (lf 105564055535660) (lf 8707691956389057855526) (lf 1335435)) (node (lf 1053944578863022218) (lf 131948911951916) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 981902380672499858) (lf 14966128648) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846250203) (lf 801730896981164040) (lf 16846250203) (lf 16846250203))) (node (node (lf 11745239183) (lf 117661167542358) (lf 7969876243231931924530) (lf 11745239183)) (node (lf 31339638464533) (lf 109962840408110) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191345281055680184474) (lf 1004393987374891044) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3187075) (lf 882795691481792524) (lf 3187075) (lf 3187075))) (node (node (lf 118759605141652) (lf 8043564121643404345360) (lf 1099008064604700740) (lf 118759605141652)) (node (lf 35738221977645) (lf 8265105215404137693238) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315693605) (lf 134153237774378) (lf 7315693605) (lf 7315693605)) (node (lf 3375425) (lf 6567779561946705330196) (lf 3375425) (lf 3375425))) (node (node (lf 4362346513) (lf 85767544471580) (lf 4362346513) (lf 4362346513)) (node (lf 14497161412) (lf 981897974504915022) (lf 14497161412) (lf 14497161412)) (node (lf 8855513644349823500462) (lf 108864469794886) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3539313) (lf 6567806592340562624548) (lf 3539313) (lf 3539313)))) (node (node (node (lf 11074183301) (lf 109962841055278) (lf 1098997067474993190) (lf 11074183301)) (node (lf 25841409253391) (lf 109964048203820) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 122607492284428) (lf 1761367) (lf 1761367)) (node (lf 16443482301) (lf 945853783786012680) (lf 16443482301) (lf 16443482301))) (node (node (lf 3422724115) (lf 1080977171206242382) (lf 7969840217733447778360) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 1080963973643681844) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810589) (lf 945860936114782244) (lf 1810589) (lf 1810589)) (node (lf 3195149) (lf 1062940778772611084) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 7896026197850478526480) (lf 1099008066215313500) (lf 1286173)) (node (lf 1581121) (lf 1008908577555513402) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 122607492726834) (lf 16040911015) (lf 16040911015)) (node (lf 3293511) (lf 6789167512429386874900) (lf 3293511) (lf 3293511))) (node (node (lf 352291) (lf 1080949679992504348) (lf 352291) (lf 352291)) (node (lf 129206509461643) (lf 1117012562409111636) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846315731) (lf 1062972121162809418) (lf 16846315731) (lf 16846315731)) (node (lf 89620667195420) (lf 6936804524210208047140) (lf 89620667195420) (lf 89620667195420)))) (node (node (node (lf 1188959098322862084) (lf 119857706909748) (lf 7305757423382114566186) (lf 1188959098322862084)) (node (lf 1433745) (lf 981897974504865836) (lf 1433745) (lf 1433745)) (node (lf 8191327264458147414166) (lf 122610311200780) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105595) (lf 972880879511109640) (lf 2105595) (lf 2105595))) (node (node (lf 46732801187861) (lf 1080987068958376032) (lf 972878681561825336) (lf 46732801187861)) (node (lf 16711622839) (lf 113255335444532) (lf 16711622839) (lf 16711622839)) (node (lf 1013431976714764448) (lf 1004403883113906214) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490079) (lf 846777889042399244) (lf 3490079) (lf 3490079))) (node (node (lf 846764701413228692) (lf 109960827142160) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1663171) (lf 1008911876090396736) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 891817742196850748) (lf 15906726059) (lf 15906726059)) (node (lf 3490133) (lf 8117396136133673811988) (lf 3490133) (lf 3490133))) (node (node (lf 1368103) (lf 1008916278163537948) (lf 1368103) (lf 1368103)) (node (lf 5302181903) (lf 122608834625599) (lf 5302181903) (lf 5302181903)) (node (lf 16577880247) (lf 134154915668056) (lf 16577880247) (lf 16577880247)) (node (lf 927831143100301328) (lf 882795693897973796) (lf 927831143100301328) (lf 927831143100301328))))) (node (node (node (node (lf 90119) (lf 927848736091652124) (lf 1099008062457217060) (lf 90119)) (node (lf 25841543503883) (lf 819750793317302316) (lf 25841543503883) (lf 25841543503883)) (node (lf 63227757764691) (lf 107764957872136) (lf 63227757764691) (lf 63227757764691)) (node (lf 1121531563521802424) (lf 129749619933192) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 9887652990688889487364) (lf 109964049014848) (lf 7231952437086679138354) (lf 9887652990688889487364)) (node (lf 1089973376620322978) (lf 109962840145966) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398278171) (lf 1004413777510744084) (lf 51133398278171) (lf 51133398278171)) (node (lf 8657969217) (lf 765693303332175884) (lf 8657969217) (lf 8657969217))) (node (node (lf 12416376981) (lf 927820693310373904) (lf 1098999267974676540) (lf 12416376981)) (node (lf 7010609527555859234970) (lf 8855301946572114755638) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892515) (lf 860285396771553322) (lf 1892515) (lf 1892515)) (node (lf 3506479) (lf 115455700910092) (lf 3506479) (lf 3506479))) (node (node (lf 1269903) (lf 8265123208911926280208) (lf 1269903) (lf 1269903)) (node (lf 118211393151111) (lf 131954818023508) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211023) (lf 107764958167108) (lf 7584211023) (lf 7584211023)) (node (lf 3342691) (lf 1098997066267033620) (lf 3342691) (lf 3342691)))) (node (node (node (lf 7158066364012550996100) (lf 10939433004) (lf 7969840207837843128358) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 100061195714604) (lf 59926403964965) (lf 59926403964965)) (node (lf 51133264076883) (lf 16375341064) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846332093) (lf 972867685371379720) (lf 16846332093) (lf 16846332093))) (node (node (lf 11745222791) (lf 131954818441328) (lf 1098987172675502130) (lf 11745222791)) (node (lf 31339772796967) (lf 927837186387722286) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 1004400584444756004) (lf 1810525) (lf 1810525)) (node (lf 3252619) (lf 90166933094412) (lf 3252619) (lf 3252619))) (node (node (lf 6107144219) (lf 837748699420852240) (lf 1099008065007353930) (lf 6107144219)) (node (lf 12953559227) (lf 9150593966940080570422) (lf 12953559227) (lf 12953559227)) (node (lf 15906676901) (lf 1004406082942500914) (lf 15906676901) (lf 15906676901)) (node (lf 3506497) (lf 7748371182666264117268) (lf 3506497) (lf 3506497))) (node (node (lf 10805813393) (lf 1080949679992438812) (lf 10805813393) (lf 10805813393)) (node (lf 58829979607051) (lf 8265105228598277226574) (lf 58829979607051) (lf 58829979607051)) (node (lf 13577380161132323242088) (lf 134153707708486) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3449251) (lf 7305676355290286866468) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 963865988708352046) (lf 1099008062591434790) (lf 1105927)) (node (lf 11142328850567594819598) (lf 981890277923356716) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103367511432038939215151174) (lf 122608163454988) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058959936684220) (lf 134152364376072) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10403094675) (lf 123156241842260) (lf 1098981675519934520) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1008908577555300404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 990896932388569124) (lf 778327) (lf 778327)) (node (lf 3490065) (lf 846770192460890124) (lf 3490065) (lf 3490065))) (node (node (lf 51131384569877) (lf 8264979093723850162192) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705601568) (lf 9150593969139103825978) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1108016365720617126) (lf 860290895269298232) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3244363) (lf 1098971777499217940) (lf 3244363) (lf 3244363))) (node (node (lf 1400995) (lf 900822190524940316) (lf 1400995) (lf 1400995)) (node (lf 15906611403) (lf 8265123247394833252438) (lf 15906611403) (lf 15906611403)) (node (lf 16712114419) (lf 1004423677276291154) (lf 16712114419) (lf 16712114419)) (node (lf 119857706909763) (lf 1098979475154468900) (lf 119857706909763) (lf 119857706909763)))) (node (node (node (lf 145136608681988) (lf 109964250497078) (lf 846770195413827626) (lf 145136608681988)) (node (lf 1974417) (lf 117653516222508) (lf 1974417) (lf 1974417)) (node (lf 1777753) (lf 129749620613132) (lf 1777753) (lf 1777753)) (node (lf 2105535) (lf 945863679390810120) (lf 2105535) (lf 2105535))) (node (node (lf 83418980840616371454885892) (lf 702640709660016656) (lf 1062950674377801784) (lf 83418980840616371454885892)) (node (lf 2039993) (lf 1117005965339246644) (lf 2039993) (lf 2039993)) (node (lf 843877) (lf 1004410480183771174) (lf 843877) (lf 843877)) (node (lf 3260709) (lf 1062950674377408524) (lf 3260709) (lf 3260709))) (node (node (lf 990895282651873428) (lf 1080973871396290576) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1459212463387459588) (lf 8855401031261475225664) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16846250155) (lf 972882535489667132) (lf 16846250155) (lf 16846250155)) (node (lf 3490135) (lf 7231970434992514236436) (lf 3490135) (lf 3490135))) (node (node (lf 10847144907794593103878) (lf 8265069172313467502620) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 131405532717199) (lf 14965374984) (lf 131405532717199) (lf 131405532717199)) (node (lf 9150697582724241866934) (lf 1062972122370768988) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 963877532305375248) (lf 891802893152731172) (lf 963877532305375248) (lf 963877532305375248))))) (node (node (node (node (lf 1138821) (lf 1080971123422527516) (lf 8707628905994274553894) (lf 1138821)) (node (lf 58827831894059) (lf 1080959575597105196) (lf 58827831894059) (lf 58827831894059)) (node (lf 63228026183699) (lf 111063492804616) (lf 63228026183699) (lf 63228026183699)) (node (lf 8255266875) (lf 828743699054886920) (lf 8255266875) (lf 8255266875))) (node (node (lf 1171471) (lf 105564055699520) (lf 8707691962986127622194) (lf 1171471)) (node (lf 33538930286643) (lf 6863008546213539004462) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357961242) (lf 1004423673115541524) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105569) (lf 81370839941132) (lf 2105569) (lf 2105569))) (node (node (lf 14563942549) (lf 1008885487811002384) (lf 7969885260326791331908) (lf 14563942549)) (node (lf 9224227823600260169882) (lf 1080973873946427446) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 1004410480452206634) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 1062968266563715084) (lf 3424567) (lf 3424567))) (node (node (lf 1564823) (lf 9150593946049359642640) (lf 1564823) (lf 1564823)) (node (lf 8486466154191170060422) (lf 1080981571735781462) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194343) (lf 1062957271447494724) (lf 16175194343) (lf 16175194343)) (node (lf 3342697) (lf 134150351552532) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483101701) (lf 123158389325868) (lf 1098981674311974950) (lf 2483101701)) (node (lf 33538124849165) (lf 1116992771199516716) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132995624981) (lf 105014366601228) (lf 51132995624981) (lf 51132995624981)) (node (lf 17248985325) (lf 828753594659684360) (lf 17248985325) (lf 17248985325))) (node (node (lf 1187857) (lf 113260637093966) (lf 1098999267303587890) (lf 1187857)) (node (lf 65424633159703) (lf 1080959575597416494) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332555767837) (lf 1004406082002976804) (lf 53332555767837) (lf 53332555767837)) (node (lf 3326211) (lf 801731996492808204) (lf 3326211) (lf 3326211))) (node (node (lf 12550643867) (lf 79170474770448) (lf 134154512302162) (lf 12550643867)) (node (lf 532543) (lf 8043645209526441345082) (lf 532543) (lf 532543)) (node (lf 1099008066820014244) (lf 1004411580500721714) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195205) (lf 8707601874500905631764) (lf 3195205) (lf 3195205))) (node (node (lf 1581217) (lf 8855220867485170778140) (lf 1581217) (lf 1581217)) (node (lf 12175328519691862294538) (lf 8855446074954330406990) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1990771) (lf 972888583004946506) (lf 1990771) (lf 1990771)) (node (lf 3219847) (lf 8707628904894762926116) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 1080971124630487086) (lf 1098976177022189610) (lf 4764803079)) (node (lf 11745419407) (lf 113263120072748) (lf 11745419407) (lf 11745419407)) (node (lf 119311441748167) (lf 122608834625548) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056891) (lf 972878680487821320) (lf 1056891) (lf 1056891))) (node (node (lf 14161207443) (lf 1008923977362178134) (lf 882806689014251576) (lf 14161207443)) (node (lf 66524816023607) (lf 105558753935412) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827031) (lf 122606553202724) (lf 1827031) (lf 1827031)) (node (lf 3326229) (lf 990885382684229644) (lf 3326229) (lf 3326229))) (node (node (lf 85837127663781805736280076) (lf 7600923328666862616592) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17248559293) (lf 1008916280579457088) (lf 17248559293) (lf 17248559293)) (node (lf 1621361844068098148) (lf 1004411580903374904) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3211601) (lf 7969795161945964691476) (lf 3211601) (lf 3211601))) (node (node (lf 55528894341157) (lf 7600923335263932383260) (lf 55528894341157) (lf 55528894341157)) (node (lf 15839346884) (lf 8855446081551400173658) (lf 15839346884) (lf 15839346884)) (node (lf 8121147479) (lf 134154513014866) (lf 8121147479) (lf 8121147479)) (node (lf 79169333854224) (lf 7969840206738331500580) (lf 79169333854224) (lf 79169333854224)))) (node (node (node (lf 5033385995) (lf 1008913531129298998) (lf 8707746001783609655338) (lf 5033385995)) (node (lf 32439284441139) (lf 136347495596076) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526963769429) (lf 16376389644) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056383) (lf 134153572483080) (lf 2056383) (lf 2056383))) (node (node (lf 1237015) (lf 900805697044971536) (lf 8707746011679214305340) (lf 1237015)) (node (lf 94902964506261946789871642) (lf 131948912214068) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 843843) (lf 945860936248999974) (lf 843843) (lf 843843)) (node (lf 3211559) (lf 972880879511109644) (lf 3211559) (lf 3211559))) (node (node (lf 270351) (lf 8043708236831480463376) (lf 270351) (lf 270351)) (node (lf 15369576645) (lf 8855446067257749012544) (lf 15369576645) (lf 15369576645)) (node (lf 1639371844329750628) (lf 105015977771068) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3473755) (lf 846758100785922068) (lf 3473755) (lf 3473755))) (node (node (lf 15503581351) (lf 981870486714220572) (lf 15503581351) (lf 15503581351)) (node (lf 1071978770998050958) (lf 105014366601224) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13872528070710259417176) (lf 16376127592) (lf 13872528070710259417176) (lf 13872528070710259417176)) (node (lf 1008895936393117712) (lf 909817291662245924) (lf 1008895936393117712) (lf 1008895936393117712))))) (node (node (node (node (lf 1138823) (lf 100066497314860) (lf 7969795171841569341478) (lf 1138823)) (node (lf 129205167055019) (lf 13422198828) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410953375891) (lf 122610042732552) (lf 120410953375891) (lf 120410953375891)) (node (lf 2056411) (lf 972858889278226440) (lf 2056411) (lf 2056411))) (node (node (lf 3154239495) (lf 1080971125838446656) (lf 8117414167024857743410) (lf 3154239495)) (node (lf 33538661834773) (lf 8264979110216524578862) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733373595) (lf 1062972117538930708) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018049) (lf 765702099425329164) (lf 17249018049) (lf 17249018049))) (node (node (lf 118757994446996) (lf 6862972500923845558288) (lf 1098997069488259140) (lf 118757994446996)) (node (lf 35738222026781) (lf 981884780365381686) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315726437) (lf 105014769811498) (lf 7315726437) (lf 7315726437)) (node (lf 3391803) (lf 129749620686860) (lf 3391803) (lf 3391803))) (node (node (lf 8191210140627507527822) (lf 837755296490553372) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118760746303684) (lf 1080987069293920352) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943791) (lf 1004413780866187334) (lf 16040943791) (lf 16040943791)) (node (lf 3309933) (lf 7453232293481722200100) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4630618117) (lf 95668450787374) (lf 8707755006783841157158) (lf 4630618117)) (node (lf 11068316684945203691532) (lf 981886979388424236) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933972254741) (lf 105014769303564) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248919741) (lf 93465468026888) (lf 17248919741) (lf 17248919741))) (node (node (lf 2214731785) (lf 1008919572671741987) (lf 7231970454783723536440) (lf 2214731785)) (node (lf 101717107957911) (lf 864791188308672564) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853149) (lf 1004411579561197604) (lf 14832853149) (lf 14832853149)) (node (lf 3227913) (lf 891803990382395404) (lf 3227913) (lf 3227913))) (node (node (lf 12550627467) (lf 1080943082922737680) (lf 134154914955352) (lf 12550627467)) (node (lf 1581247) (lf 1008916280176803898) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 972882534818578482) (lf 7047274567) (lf 7047274567)) (node (lf 3342661) (lf 6936723450620822208532) (lf 3342661) (lf 3342661))) (node (node (lf 15101075617) (lf 109961632186396) (lf 15101075617) (lf 15101075617)) (node (lf 15772377291) (lf 1008923970718318676) (lf 15772377291) (lf 15772377291)) (node (lf 16443662547) (lf 111063493050442) (lf 16443662547) (lf 16443662547)) (node (lf 3408255) (lf 7969795170742057713700) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11208417415) (lf 105564055535668) (lf 828755796904312874) (lf 11208417415)) (node (lf 131403384971431) (lf 123158724870188) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116164807) (lf 122609640030220) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007735) (lf 882808885621522440) (lf 1007735) (lf 1007735))) (node (node (lf 7748434236364146507923) (lf 1080983770423492698) (lf 7969903268128231079992) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 113263120072756) (lf 12953526455) (lf 12953526455)) (node (lf 8657838173) (lf 134155385208868) (lf 8657838173) (lf 8657838173)) (node (lf 3490077) (lf 846774590507466764) (lf 3490077) (lf 3490077))) (node (node (lf 121506572230805) (lf 8265006115321614434320) (lf 121506572230805) (lf 121506572230805)) (node (lf 614467) (lf 8265069192104676802624) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 1062972119954849848) (lf 7181262891) (lf 7181262891)) (node (lf 3277139) (lf 6936804515414115024916) (lf 3277139) (lf 3277139))) (node (node (lf 10773348927598900822020) (lf 8855301932278463594524) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1695823) (lf 122606687084582) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 122610042863704) (lf 16712130791) (lf 16712130791)) (node (lf 864780748316999696) (lf 1098981674177757220) (lf 864780748316999696) (lf 864780748316999696)))) (node (node (node (lf 11476885643) (lf 109963646361658) (lf 8707836073776157229098) (lf 11476885643)) (node (lf 32439284424723) (lf 1117010363385823276) (lf 32439284424723) (lf 32439284424723)) (node (lf 14564384969) (lf 1004393986301149204) (lf 14564384969) (lf 14564384969)) (node (lf 1958111) (lf 134154512121864) (lf 1958111) (lf 1958111))) (node (node (lf 1237127) (lf 8264843985735028801552) (lf 909830485801779260) (lf 1237127)) (node (lf 94905178124557991190806554) (lf 1080983764853276724) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892581) (lf 990896932522786854) (lf 1892581) (lf 1892581)) (node (lf 3375405) (lf 134153035546636) (lf 3375405) (lf 3375405))) (node (node (lf 188431) (lf 963849490866536464) (lf 188431) (lf 188431)) (node (lf 12027736546106338197510) (lf 963883583377424462) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1639371844329701420) (lf 134155385405500) (lf 1639371844329701420) (lf 1639371844329701420)) (node (lf 3408225) (lf 882786897804951572) (lf 3408225) (lf 3408225))) (node (node (lf 8486322024707295297670) (lf 8265105201110486532124) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6510206993) (lf 105014769303560) (lf 6510206993) (lf 6510206993)) (node (lf 13872528070709319761976) (lf 81365202731016) (lf 13872528070709319761976) (lf 13872528070709319761976)) (node (lf 1116999919636250640) (lf 8117540260117842952228) (lf 1116999919636250640) (lf 1116999919636250640)))))) (node (node (node (node (node (lf 90117) (lf 864780749122306076) (lf 1098999266364063780) (lf 90117)) (node (lf 12349391012) (lf 9150593952646429409308) (lf 12349391012) (lf 12349391012)) (node (lf 184725470298128) (lf 122607894986760) (lf 184725470298128) (lf 184725470298128)) (node (lf 136905641107641) (lf 103358119641096) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 24740957921293) (lf 1008908582051905594) (lf 134151827947562) (lf 24740957921293)) (node (lf 133603213631667) (lf 1117015860944044076) (lf 133603213631667) (lf 133603213631667)) (node (lf 1117015867454570696) (lf 882810540257738772) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8658034785) (lf 134156257165320) (lf 8658034785) (lf 8658034785))) (node (node (lf 12282159239) (lf 819734300642869264) (lf 972880880585080892) (lf 12282159239)) (node (lf 138001394393259) (lf 900825490804703286) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925351) (lf 1062972118746890278) (lf 1925351) (lf 1925351)) (node (lf 3408175) (lf 1062958370958917644) (lf 3408175) (lf 3408175))) (node (node (lf 1564833) (lf 8265105194513416765456) (lf 1564833) (lf 1564833)) (node (lf 127008023060679) (lf 117661166649428) (lf 127008023060679) (lf 127008023060679)) (node (lf 1974509) (lf 1004418178778546244) (lf 1974509) (lf 1974509)) (node (lf 3162467) (lf 7969939277134040809492) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1597579) (lf 13423108140) (lf 1098979475288686630) (lf 1597579)) (node (lf 8633913991695749628042) (lf 837769590141796396) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089988771729391762) (lf 129755190755336) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846119099) (lf 828752495148040200) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892722831) (lf 119860190797914) (lf 882803390479368242) (lf 13892722831)) (node (lf 33538661720085) (lf 963880283097710638) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029675162) (lf 860280998322323492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195139) (lf 891802890870751244) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 8264925050528321617936) (lf 1098999268645765190) (lf 1269787)) (node (lf 35738221977629) (lf 8855401025763917086774) (lf 35738221977629) (lf 35738221977629)) (node (lf 6778560549) (lf 134155385258026) (lf 6778560549) (lf 6778560549)) (node (lf 3408193) (lf 6789140490831622602772) (lf 3408193) (lf 3408193))) (node (node (lf 6509830161) (lf 963856087935975452) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 1008919572671791182) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 122608834904134) (lf 1974385) (lf 1974385)) (node (lf 3252619) (lf 6789167521225479897124) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 927837191689322542) (lf 8707854085975643488294) (lf 13221666949)) (node (lf 61026049810471) (lf 927847081589604396) (lf 61026049810471) (lf 61026049810471)) (node (lf 48934106587207) (lf 105015708942348) (lf 48934106587207) (lf 48934106587207)) (node (lf 15906611389) (lf 972875381952888840) (lf 15906611389) (lf 15906611389))) (node (node (lf 5570207763) (lf 1080977173353726030) (lf 8117414170323392626744) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 864793387331960884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 1004418176631062564) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 134151558971404) (lf 3244301) (lf 3244301))) (node (node (lf 33537319477269) (lf 8264961079325340647440) (lf 134156257165416) (lf 33537319477269)) (node (lf 11806208975238779568160) (lf 1080966172667183162) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577781959) (lf 1062972119552196658) (lf 16577781959) (lf 16577781959)) (node (lf 3342663) (lf 6936741465019331723284) (lf 3342663) (lf 3342663))) (node (node (lf 417827) (lf 819740899725983772) (lf 417827) (lf 417827)) (node (lf 8634058124478159274122) (lf 1080987063388209236) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315699) (lf 134155385520202) (lf 16846315699) (lf 16846315699)) (node (lf 10939293740) (lf 7969822192339821985828) (lf 10939293740) (lf 10939293740)))) (node (node (node (lf 1188959098322862084) (lf 123156241842228) (lf 7748479281151949111338) (lf 1188959098322862084)) (node (lf 1974447) (lf 1008919572671741996) (lf 1974447) (lf 1974447)) (node (lf 9076798002144061571222) (lf 12818645004) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105591) (lf 103361072824328) (lf 2105591) (lf 2105591))) (node (node (lf 10182836931262867980292) (lf 1117015863829921888) (lf 8707836081472738623544) (lf 10182836931262867980292)) (node (lf 1581241) (lf 981897974504865844) (lf 1581241) (lf 1581241)) (node (lf 9445746397716005191840) (lf 860290894061338662) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178789) (lf 882806686598234124) (lf 3178789) (lf 3178789))) (node (node (lf 990879889489084564) (lf 963880281084444688) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1728707) (lf 1080969471202066496) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 1004411581171810364) (lf 16040943819) (lf 16040943819)) (node (lf 3359063) (lf 828743702276407316) (lf 3359063) (lf 3359063))) (node (node (lf 30239724199943) (lf 1080973872201596956) (lf 30239724199943) (lf 30239724199943)) (node (lf 100949364644899552838074382) (lf 122609103093823) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577781975) (lf 134155385634904) (lf 16577781975) (lf 16577781975)) (node (lf 927848735286345744) (lf 8707745998485074772004) (lf 927848735286345744) (lf 927848735286345744))))) (node (node (node (node (lf 155655) (lf 1008895937198424092) (lf 6789167522324991524902) (lf 155655)) (node (lf 58827026571307) (lf 837765192095219756) (lf 58827026571307) (lf 58827026571307)) (node (lf 47834460741651) (lf 122608700391432) (lf 47834460741651) (lf 47834460741651)) (node (lf 1153058410315055288) (lf 16374661128) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 9887652997286160605194) (lf 109964250579008) (lf 7305739413381651562546) (lf 9887652997286160605194)) (node (lf 1089971177395601554) (lf 95663149187118) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 67626206978123) (lf 1004418175557320724) (lf 67626206978123) (lf 67626206978123)) (node (lf 8657838145) (lf 828743699054886924) (lf 8657838145) (lf 8657838145))) (node (node (lf 14563860629) (lf 79170474704912) (lf 1062952873401057340) (lf 14563860629)) (node (lf 9224227824150620029098) (lf 927851486615552054) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990891) (lf 860290894329774122) (lf 1990891) (lf 1990891)) (node (lf 3162419) (lf 134154512121868) (lf 3162419) (lf 3162419))) (node (node (lf 1564827) (lf 8855419019271705673744) (lf 1564827) (lf 1564827)) (node (lf 8486466157489772093634) (lf 136352864600148) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584210991) (lf 107759119622212) (lf 7584210991) (lf 7584210991)) (node (lf 3178857) (lf 8707854076080038838292) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1089541) (lf 117658683621420) (lf 8117414160427787976742) (lf 1089541)) (node (lf 33538124898317) (lf 963870381587218476) (lf 33538124898317) (lf 33538124898317)) (node (lf 48933972369477) (lf 16376389640) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846266589) (lf 90166933094408) (lf 16846266589) (lf 16846266589))) (node (node (lf 13892706439) (lf 131954818703472) (lf 1098989371698790450) (lf 13892706439)) (node (lf 31339772796951) (lf 8265069182209072152622) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332555817045) (lf 860288694903832612) (lf 53332555817045) (lf 53332555817045)) (node (lf 3285391) (lf 1062939679260966924) (lf 3285391) (lf 3285391))) (node (node (lf 6107389979) (lf 864770297587728400) (lf 8117540285406610391122) (lf 6107389979)) (node (lf 12685107357) (lf 9150666024534118629430) (lf 12685107357) (lf 12685107357)) (node (lf 16443547845) (lf 882810542271004722) (lf 16443547845) (lf 16443547845)) (node (lf 3522881) (lf 7969732111551181389844) (lf 3522881) (lf 3522881))) (node (node (lf 12953329821) (lf 1116978477548273692) (lf 12953329821) (lf 12953329821)) (node (lf 12175328519692063694914) (lf 8855401038958056620110) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194349) (lf 134155385487430) (lf 16175194349) (lf 16175194349)) (node (lf 3506553) (lf 7969759141945038684196) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1006706695) (lf 1008901984982138926) (lf 6789203553321033809962) (lf 1006706695)) (node (lf 11745452199) (lf 1008911876090232876) (lf 11745452199) (lf 11745452199)) (node (lf 103366625961301253300994070) (lf 107764957872140) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153058959399813308) (lf 846777889042399240) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 12013707411) (lf 123158389325908) (lf 7748515317645549535288) (lf 12013707411)) (node (lf 1515577) (lf 1080966172666970164) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 1004423674189283364) (lf 778319) (lf 778319)) (node (lf 3195157) (lf 882798990016725004) (lf 3195157) (lf 3195157))) (node (node (lf 51131384569869) (lf 8855274904083629555728) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705568800) (lf 9150666026733141884986) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1621357445551800420) (lf 1004406083345154104) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3293515) (lf 6936777493816350752788) (lf 3293515) (lf 3293515))) (node (node (lf 1466531) (lf 8264979100320919928860) (lf 1466531) (lf 1466531)) (node (lf 15906611397) (lf 8855446079352376918102) (lf 15906611397) (lf 15906611397)) (node (lf 16712114405) (lf 122609640210514) (lf 16712114405) (lf 16712114405)) (node (lf 123156241842243) (lf 7231970443788607258660) (lf 123156241842243) (lf 123156241842243)))) (node (node (node (lf 1138699) (lf 927841589735833654) (lf 8707709972986590625834) (lf 1138699)) (node (lf 16174817425) (lf 119852807913516) (lf 16174817425) (lf 16174817425)) (node (lf 53332287348821) (lf 129757338238988) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056439) (lf 972885277557686280) (lf 2056439) (lf 2056439))) (node (node (lf 10537312403) (lf 6420169578360718196752) (lf 134152767471672) (lf 10537312403)) (node (lf 1531963) (lf 117653516222516) (lf 1531963) (lf 1531963)) (node (lf 876645) (lf 891817740720455718) (lf 876645) (lf 876645)) (node (lf 3309861) (lf 134152767078412) (lf 3309861) (lf 3309861))) (node (node (lf 990895282853224596) (lf 1117002668415320080) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1459221259480481796) (lf 9150548936441364922432) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15772246187) (lf 1004421476776607804) (lf 15772246187) (lf 15772246187)) (node (lf 3359067) (lf 7305757411287486660628) (lf 3359067) (lf 3359067))) (node (node (lf 10847144912192639614982) (lf 8855364982673246896156) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131405532684431) (lf 105013292728328) (lf 131405532684431) (lf 131405532684431)) (node (lf 2039929) (lf 134155385667676) (lf 2039929) (lf 2039929)) (node (lf 981874338628845584) (lf 8707755005684329529380) (lf 981874338628845584) (lf 981874338628845584))))) (node (node (node (node (lf 1204357) (lf 95668450738220) (lf 1098971778707177510) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 100059182432300) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438002440724053245970) (lf 122609103093768) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255135803) (lf 846758097832804360) (lf 8255135803) (lf 8255135803))) (node (node (lf 3154255887) (lf 981890282822516800) (lf 1098979476093993010) (lf 3154255887)) (node (lf 31339638579237) (lf 7084369475098456277038) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510733439179) (lf 105013293416468) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105537) (lf 1062930883167813644) (lf 2105537) (lf 2105537))) (node (node (lf 14564139157) (lf 1080943082922672144) (lf 1098993770953326660) (lf 14564139157)) (node (lf 1548349) (lf 1117002670965456950) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 891817740988891178) (lf 1990819) (lf 1990819)) (node (lf 3506487) (lf 134154914824204) (lf 3506487) (lf 3506487))) (node (node (lf 1826967) (lf 9150666003643397701648) (lf 1826967) (lf 1826967)) (node (lf 8486466157489704943750) (lf 1117010368754810966) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 1062972120760156228) (lf 16175194319) (lf 16175194319)) (node (lf 3178861) (lf 1099008061383475220) (lf 3178861) (lf 3178861)))) (node (node (node (lf 4630585349) (lf 131952334995500) (lf 7969876236634862157862) (lf 4630585349)) (node (lf 59927477723173) (lf 864793387331960876) (lf 59927477723173) (lf 59927477723173)) (node (lf 46734814781461) (lf 122606552645644) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248985309) (lf 846767993437601800) (lf 17248985309) (lf 17248985309))) (node (node (lf 1140973581) (lf 113262784577614) (lf 1062947375842918450) (lf 1140973581)) (node (lf 93696104730989123407855638) (lf 9150593962542034059310) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305051) (lf 882810541331480612) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 828753594659684364) (lf 3350935) (lf 3350935))) (node (node (lf 14698127515) (lf 963849490866274320) (lf 1099008065544224850) (lf 14698127515)) (node (lf 516155) (lf 8265006138411358617658) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 909832140035276850) (lf 1892455) (lf 1892455)) (node (lf 3227973) (lf 1098968478964285460) (lf 3227973) (lf 3227973))) (node (node (lf 1843361) (lf 819740897712701468) (lf 1843361) (lf 1843361)) (node (lf 14698537163) (lf 9150593980134220103758) (lf 14698537163) (lf 14698537163)) (node (lf 7718199347) (lf 1004421477716131914) (lf 7718199347) (lf 7718199347)) (node (lf 3416479) (lf 1098971778572959780) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4765048839) (lf 1116988376039227438) (lf 6936804527508742930474) (lf 4765048839)) (node (lf 16040452263) (lf 13422460972) (lf 16040452263) (lf 16040452263)) (node (lf 135804250415315) (lf 111063492804620) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056887) (lf 101162049536008) (lf 1056887) (lf 1056887))) (node (node (lf 12013756563) (lf 1080981571400237142) (lf 8707746009480191049784) (lf 12013756563)) (node (lf 66524816023605) (lf 963875879145439284) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827023) (lf 1062954526426628132) (lf 1827023) (lf 1827023)) (node (lf 3375389) (lf 93465468026892) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663780156267462668) (lf 864770298930003984) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9445602264933595545760) (lf 1080973874617516096) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925227) (lf 1004413779926663224) (lf 1925227) (lf 1925227)) (node (lf 3244369) (lf 801722104512135188) (lf 3244369) (lf 3244369))) (node (node (lf 10773132750418740527108) (lf 864776895999770652) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15839494346) (lf 9150593986731289870426) (lf 15839494346) (lf 15839494346)) (node (lf 8121147447) (lf 134155385585746) (lf 8121147447) (lf 8121147447)) (node (lf 89619861766160) (lf 8117414159328276348964) (lf 89619861766160) (lf 89619861766160)))) (node (node (node (lf 5033517067) (lf 1080963977066709046) (lf 1098986072626987050) (lf 5033517067)) (node (lf 30240126951443) (lf 981902372551442476) (lf 30240126951443) (lf 30240126951443)) (node (lf 123709622509769) (lf 860277698713649172) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023663) (lf 972888576092618760) (lf 2023663) (lf 2023663))) (node (node (lf 5838659603) (lf 7600761199080276983824) (lf 1098986073834946620) (lf 5838659603)) (node (lf 94905178124558541550665770) (lf 1008923970718318644) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 843811) (lf 1004418176765280294) (lf 843811) (lf 843811)) (node (lf 3309863) (lf 990895278289027084) (lf 3309863) (lf 3309863))) (node (node (lf 221207) (lf 8265069165716397735952) (lf 221207) (lf 221207)) (node (lf 13490495621) (lf 9150593972437638709312) (lf 13490495621) (lf 13490495621)) (node (lf 13429734148749317144620) (lf 122608163815484) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3490139) (lf 8707709960891962720276) (lf 3490139) (lf 3490139))) (node (node (lf 12282290311) (lf 1008892084881096732) (lf 12282290311) (lf 12282290311)) (node (lf 1071978770998018190) (lf 122606552645640) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13872528070710259286072) (lf 16376389736) (lf 13872528070710259286072) (lf 13872528070710259286072)) (node (lf 1008885487811190800) (lf 7969939285930133831716) (lf 1008885487811190800) (lf 1008885487811190800))))) (node (node (node (node (lf 1204359) (lf 100060054863916) (lf 8707664934791293583398) (lf 1204359)) (node (lf 837765199679471754) (lf 5637570604) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605092909203) (lf 120959097602056) (lf 133605092909203) (lf 133605092909203)) (node (lf 2056379) (lf 1062930883167813640) (lf 2056379) (lf 2056379))) (node (node (lf 5301985295) (lf 113263120769102) (lf 846774593460338738) (lf 5301985295)) (node (lf 29140480991253) (lf 8855274920576303972398) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003407855819) (lf 134153237594132) (lf 138003407855819) (lf 138003407855819)) (node (lf 17248952545) (lf 801730896981164044) (lf 17248952545) (lf 17248952545))) (node (node (lf 972878685320429716) (lf 7084333429808762830864) (lf 1098999268511547460) (lf 972878685320429716)) (node (lf 33539064504365) (lf 1008906378532257846) (lf 33539064504365) (lf 33539064504365)) (node (lf 7047258181) (lf 122606955855914) (lf 7047258181) (lf 7047258181)) (node (lf 3440955) (lf 16375414796) (lf 3440955) (lf 3440955))) (node (node (lf 2214830097) (lf 864776894657429532) (lf 2214830097) (lf 2214830097)) (node (lf 13490503876) (lf 1117015866312949856) (lf 13490503876) (lf 13490503876)) (node (lf 16040911055) (lf 1004418178912763974) (lf 16040911055) (lf 16040911055)) (node (lf 3342701) (lf 747687705076613156) (lf 3342701) (lf 3342701)))) (node (node (node (lf 2483200005) (lf 819750800632234030) (lf 8707773021182350671910) (lf 2483200005)) (node (lf 11068532865973856059428) (lf 1008908577555300396) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 51132995510293) (lf 93464864047116) (lf 51132995510293) (lf 51132995510293)) (node (lf 17248788669) (lf 1062942977795899400) (lf 17248788669) (lf 17248788669))) (node (node (lf 10035172900632860393480) (lf 1008919577168183374) (lf 7305757431078695960632) (lf 10035172900632860393480)) (node (lf 135802102669491) (lf 109963377033268) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832853149) (lf 909832139095752740) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 909818389160312844) (lf 3293449) (lf 3293449))) (node (node (lf 14698111115) (lf 1116971880478572560) (lf 1099008065946878040) (lf 14698111115)) (node (lf 1564859) (lf 1080973874214862906) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 990896933328093234) (lf 7047274535) (lf 7047274535)) (node (lf 3162439) (lf 7231871355800711905300) (lf 3162439) (lf 3162439))) (node (node (lf 1335331) (lf 927827290380206108) (lf 1335331) (lf 1335331)) (node (lf 14698504331) (lf 1080981565829988436) (lf 14698504331) (lf 14698504331)) (node (lf 16443662515) (lf 111057654505546) (lf 16443662515) (lf 16443662515)) (node (lf 3473791) (lf 801730900605157412) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13355901063) (lf 13422198819) (lf 8707691958588081111082) (lf 13355901063)) (node (lf 131403384971407) (lf 131954818023468) (lf 131403384971407) (lf 131403384971407)) (node (lf 118211661586583) (lf 118760074313740) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007727) (lf 891816085010481160) (lf 1007727) (lf 1007727))) (node (node (lf 1220629) (lf 1080987063388209187) (lf 8117513249515194957880) (lf 1220629)) (node (lf 136902151184567) (lf 13422460980) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321697) (lf 1004396186532397094) (lf 6510321697) (lf 6510321697)) (node (lf 3522845) (lf 97863514603532) (lf 3522845) (lf 3522845))) (node (node (lf 103914654638229) (lf 8855301925681393827856) (lf 103914654638229) (lf 103914654638229)) (node (lf 680003) (lf 8855365002464456196160) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 134155385372728) (lf 16040960235) (lf 16040960235)) (node (lf 3375445) (lf 7231952420594004721684) (lf 3375445) (lf 3375445))) (node (node (lf 88255274414894044026257412) (lf 927851484870721564) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302214727) (lf 105014769737770) (lf 5302214727) (lf 5302214727)) (node (lf 16712130775) (lf 1062968272133914712) (lf 16712130775) (lf 16712130775)) (node (lf 878307490117713936) (lf 7748515306650433257508) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 13624369291) (lf 109964250529850) (lf 1098997067743428650) (lf 13624369291)) (node (lf 63225878470707) (lf 1008926169741606956) (lf 63225878470707) (lf 63225878470707)) (node (lf 16711885015) (lf 1004396185324437524) (lf 16711885015) (lf 16711885015)) (node (lf 1958079) (lf 990910671452045320) (lf 1958079) (lf 1958079))) (node (node (lf 1499287) (lf 8855139796094808195088) (lf 8117513251714218213436) (lf 1499287)) (node (lf 103916399648939) (lf 1080987063388209204) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925349) (lf 1004423674323501094) (lf 1925349) (lf 1925349)) (node (lf 3391789) (lf 972885277557686284) (lf 3391789) (lf 3391789))) (node (node (lf 86441664369572614215221262) (lf 981863889644453904) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504384708614) (lf 981897981886939214) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175177963) (lf 891820491177246788) (lf 16175177963) (lf 16175177963)) (node (lf 3440993) (lf 1098986071150592020) (lf 3440993) (lf 3440993))) (node (node (lf 1368229) (lf 8855401011470265925660) (lf 1368229) (lf 1368229)) (node (lf 7583948817) (lf 122606955347976) (lf 7583948817) (lf 7583948817)) (node (lf 136905775554777) (lf 90162369495048) (lf 136905775554777) (lf 136905775554777)) (node (lf 89620667007004) (lf 972867686445547556) (lf 89620667007004) (lf 89620667007004)))))) (node (node (node (node (node (lf 286725) (lf 109964250284060) (lf 1062939679261524004) (lf 286725)) (node (lf 1400875) (lf 9150666010240467468316) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 105015977410568) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284696) (lf 107756703023112) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 24740957888517) (lf 1080966176089964602) (lf 1099008062859870250) (lf 24740957888517)) (node (lf 133602945163411) (lf 1117024657037197356) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398278219) (lf 1004410478975811604) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658034753) (lf 738671705165299724) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429642887) (lf 864770297587662864) (lf 8707836083671761879100) (lf 14429642887)) (node (lf 102816351084699) (lf 864791189650931766) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 134153237741606) (lf 1990887) (lf 1990887)) (node (lf 3440943) (lf 134153706717196) (lf 3440943) (lf 3440943))) (node (node (lf 1826977) (lf 8855401004873196158992) (lf 1826977) (lf 1826977)) (node (lf 118210990497927) (lf 119860189937748) (lf 118210990497927) (lf 118210990497927)) (node (lf 1941733) (lf 1004421477313478724) (lf 1941733) (lf 1941733)) (node (lf 3195235) (lf 1098993767732101140) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1335443) (lf 13423370284) (lf 7231970444888118886438) (lf 1335443)) (node (lf 33538124898341) (lf 864791188308672556) (lf 33538124898341) (lf 33538124898341)) (node (lf 1089990970752647314) (lf 129757338238984) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846332141) (lf 846766893925957640) (lf 16846332141) (lf 16846332141))) (node (node (lf 11745222795) (lf 123158725419104) (lf 1098986073163857970) (lf 11745222795)) (node (lf 11363464596172608782356) (lf 1008916279371497518) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 9224371956933029609626) (lf 1004396186398179364) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3219847) (lf 972867685371379724) (lf 3219847) (lf 3219847))) (node (node (lf 1946378251) (lf 9150368766067990708240) (lf 1062958370959196230) (lf 1946378251)) (node (lf 35738221912093) (lf 9150548930943806783542) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443613413) (lf 1004403883919212594) (lf 16443613413) (lf 16443613413)) (node (lf 3440961) (lf 6936714443421567451156) (lf 3440961) (lf 3440961))) (node (node (lf 6510092321) (lf 981870486713892892) (lf 6510092321) (lf 6510092321)) (node (lf 50033081278475) (lf 1080977167783460942) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211049) (lf 1062958376529264710) (lf 7584211049) (lf 7584211049)) (node (lf 3375481) (lf 6936741473815424745508) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221798021) (lf 927848737299611694) (lf 1062940778773151782) (lf 13221798021)) (node (lf 11142112669538808283150) (lf 105558753935404) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 65426781003847) (lf 122607894986764) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058959936815324) (lf 990889780730806280) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 5570453523) (lf 1117005970372755534) (lf 846777891995222072) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 109963645501492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794719) (lf 972882533879054372) (lf 794719) (lf 794719)) (node (lf 3293453) (lf 801734195516096524) (lf 3293453) (lf 3293453))) (node (node (lf 33537050976269) (lf 9150404794865009737744) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705601592) (lf 8265105217603160948794) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781927) (lf 134153237839922) (lf 16577781927) (lf 16577781927)) (node (lf 3162443) (lf 8117333085738890510356) (lf 3162443) (lf 3162443))) (node (node (lf 1351843) (lf 8264961085922410414108) (lf 1351843) (lf 1351843)) (node (lf 14832722117) (lf 1117015860944044116) (lf 14832722117) (lf 14832722117)) (node (lf 16309182643) (lf 972892981051457618) (lf 16309182643) (lf 16309182643)) (node (lf 102265520676922) (lf 828752498369429540) (lf 102265520676922) (lf 102265520676922)))) (node (node (node (lf 145136138895364) (lf 131952334995508) (lf 7969840210036866383914) (lf 145136138895364)) (node (lf 1581201) (lf 1080977167783411756) (lf 1581201) (lf 1581201)) (node (lf 9076798002144061472918) (lf 14966128652) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105583) (lf 1062952873400696840) (lf 2105583) (lf 2105583))) (node (node (lf 10182981046450943836164) (lf 1117015865977405536) (lf 1098997068682952760) (lf 10182981046450943836164)) (node (lf 16711688377) (lf 1008919572671742004) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564941984) (lf 1004406082137194534) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195173) (lf 972878680487821324) (lf 3195173) (lf 3195173))) (node (node (lf 8117414157133615939732) (lf 981894679593959440) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1613893) (lf 1116998268757901376) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 1004413780195098684) (lf 16040943787) (lf 16040943787)) (node (lf 3408215) (lf 8707691946493453205524) (lf 3408215) (lf 3408215))) (node (node (lf 56628540203047) (lf 927827290783072284) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405532717255) (lf 14966128703) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577781943) (lf 120959097700444) (lf 16577781943) (lf 16577781943)) (node (lf 89619862028304) (lf 1098986072224333860) (lf 89619862028304) (lf 89619862028304))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008913529384468508) (lf 6936741474914936373286) (lf 77978150488493595035746308)) (node (lf 58827831877675) (lf 109962840096812) (lf 58827831877675) (lf 58827831877675)) (node (lf 63228026216531) (lf 108864469516296) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153058410180837560) (lf 738671705165299720) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 9887652997285959254020) (lf 927847087293972544) (lf 7748461271151486107698) (lf 9887652997285959254020)) (node (lf 1089973376418857106) (lf 1008901980485484590) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133398212635) (lf 972882532805312532) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105593) (lf 846758097832804364) (lf 2105593) (lf 2105593))) (node (node (lf 14564139159) (lf 963849490866208784) (lf 134153035907132) (lf 14564139159)) (node (lf 9224227824150620029082) (lf 109963377279030) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925315) (lf 1004406082405629994) (lf 1925315) (lf 1925315)) (node (lf 3424565) (lf 990910671452045324) (lf 3424565) (lf 3424565))) (node (node (lf 1826971) (lf 9150566924451595370512) (lf 1826971) (lf 1826971)) (node (lf 7896134315035445444742) (lf 981902379933450326) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449731119) (lf 122608700686404) (lf 7449731119) (lf 7449731119)) (node (lf 3211625) (lf 1098999265290321940) (lf 3211625) (lf 3211625)))) (node (node (node (lf 872488965) (lf 119857706909740) (lf 846767996390572070) (lf 872488965)) (node (lf 59927477723179) (lf 1008906378532012076) (lf 59927477723179) (lf 59927477723179)) (node (lf 48933972369429) (lf 105013292728332) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846266557) (lf 1062939679260966920) (lf 16846266557) (lf 16846266557))) (node (node (lf 13892968591) (lf 136352865214584) (lf 972875383026942002) (lf 13892968591)) (node (lf 30239992635415) (lf 9150512897748741242926) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555816989) (lf 1004403882979688484) (lf 53332555816989) (lf 53332555816989)) (node (lf 3293443) (lf 134151424737292) (lf 3293443) (lf 3293443))) (node (node (lf 10537361555) (lf 109960826880016) (lf 1098997070427783250) (lf 10537361555)) (node (lf 12953559197) (lf 900825491073138746) (lf 12953559197) (lf 12953559197)) (node (lf 16443547813) (lf 1004410480989077554) (lf 16443547813) (lf 16443547813)) (node (lf 3547567) (lf 8117306064141126238228) (lf 3547567) (lf 3547567))) (node (node (lf 15100813469) (lf 900815593455075356) (lf 15100813469) (lf 15100813469)) (node (lf 12175256455500754599946) (lf 9150548944137946316878) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17248952557) (lf 945866985240674378) (lf 17248952557) (lf 17248952557)) (node (lf 3539321) (lf 8117333094534983532580) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1543577607) (lf 1008913530592428078) (lf 6936777505910978658346) (lf 1543577607)) (node (lf 11745452175) (lf 1080969471201902636) (lf 11745452175) (lf 11745452175)) (node (lf 103367511432038939215151126) (lf 122608700391436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1126034063100707004) (lf 882806686598234120) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 14161191059) (lf 131952334995540) (lf 7969876246530466807864) (lf 14161191059)) (node (lf 35737953558581) (lf 109964048203828) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843423) (lf 105014367158308) (lf 1843423) (lf 1843423)) (node (lf 3277077) (lf 891806189405683724) (lf 3277077) (lf 3277077))) (node (node (lf 85835946946058649289785356) (lf 9150422809263519252496) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12953559225) (lf 927851487286640704) (lf 12953559225) (lf 12953559225)) (node (lf 1621361843598311524) (lf 882810542673657912) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3342667) (lf 7231925398996240449556) (lf 3342667) (lf 3342667))) (node (node (lf 1351717) (lf 8855274910680699322396) (lf 1351717) (lf 1351717)) (node (lf 129757137682628) (lf 9150593984532266614870) (lf 129757137682628) (lf 129757137682628)) (node (lf 136355885498596) (lf 1062964968028889170) (lf 136355885498596) (lf 136355885498596)) (node (lf 734172510832263184) (lf 7305757420083579682852) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 2885787659) (lf 927848737836482614) (lf 1098981674580410410) (lf 2885787659)) (node (lf 131954281660560) (lf 123151745450028) (lf 131954281660560) (lf 131954281660560)) (node (lf 66526426882133) (lf 16376127500) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056431) (lf 107759119400968) (lf 2056431) (lf 2056431))) (node (node (lf 10537312389) (lf 702640710196887568) (lf 1099008063799394360) (lf 10537312389)) (node (lf 33539064487979) (lf 119852807913524) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 1004411579695415334) (lf 876647) (lf 876647)) (node (lf 3326245) (lf 882808885621522444) (lf 3326245) (lf 3326245))) (node (node (lf 270363) (lf 927820693713305616) (lf 270363) (lf 270363)) (node (lf 11953940565910645915652) (lf 8265123235300205346880) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9224444023324234301610) (lf 990896933999181884) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391835) (lf 7453331363877431509012) (lf 3391835) (lf 3391835))) (node (node (lf 12282355879) (lf 9150512887853136592924) (lf 12282355879) (lf 12282355879)) (node (lf 1071978770998051014) (lf 81370235961352) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 70926621024345) (lf 129755190755432) (lf 70926621024345) (lf 70926621024345)) (node (lf 981891930814890000) (lf 1098987171735978020) (lf 981891930814890000) (lf 981891930814890000))))) (node (node (node (node (lf 1335429) (lf 10939170860) (lf 6936777503711955402790) (lf 1335429)) (node (lf 90068884532266470469812234) (lf 102258474123308) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020455122562727954) (lf 122609640030216) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2056435) (lf 882786895388639240) (lf 2056435) (lf 2056435))) (node (node (lf 5301739535) (lf 1008911880586788928) (lf 7231970451485188653106) (lf 5301739535)) (node (lf 31339638579221) (lf 8264961095818015064110) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510733439131) (lf 122605479460884) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249018097) (lf 134150350864396) (lf 17249018097) (lf 17249018097))) (node (node (lf 14564139169) (lf 1116971880478507024) (lf 972885278631592004) (lf 14564139169)) (node (lf 35738222026805) (lf 927841584434233398) (lf 35738222026805) (lf 35738222026805)) (node (lf 8929278100447367282850) (lf 972882534281707562) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326265) (lf 1062970465587003404) (lf 3326265) (lf 3326265))) (node (node (lf 1564815) (lf 85765396987932) (lf 1564815) (lf 1564815)) (node (lf 119310502125765) (lf 1008926176720978010) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194287) (lf 134153573490756) (lf 16175194287) (lf 16175194287)) (node (lf 3195245) (lf 6272640672762163413028) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1409392645) (lf 131954482479148) (lf 8707745999584586399782) (lf 1409392645)) (node (lf 59926403915789) (lf 109963645501484) (lf 59926403915789) (lf 59926403915789)) (node (lf 51133264076869) (lf 105014500835340) (lf 51133264076869) (lf 51133264076869)) (node (lf 17248985277) (lf 828755793682972680) (lf 17248985277) (lf 17248985277))) (node (node (lf 1140973577) (lf 963883583041880142) (lf 134152364818482) (lf 1140973577)) (node (lf 93696104730989123407757334) (lf 9150666020136072118318) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101305051) (lf 1004410480049553444) (lf 15101305051) (lf 15101305051)) (node (lf 3178761) (lf 846767993437601804) (lf 3178761) (lf 3178761))) (node (node (lf 12550627475) (lf 981863889644191760) (lf 1098999269853724760) (lf 12550627475)) (node (lf 516151) (lf 927851486883987514) (lf 516151) (lf 516151)) (node (lf 7449944167) (lf 945860937054306354) (lf 7449944167) (lf 7449944167)) (node (lf 3260741) (lf 6567788569145960087572) (lf 3260741) (lf 3260741))) (node (node (lf 12953329809) (lf 837755296490618908) (lf 12953329809) (lf 12953329809)) (node (lf 15772278987) (lf 9150666037728258162766) (lf 15772278987) (lf 15772278987)) (node (lf 16577896691) (lf 990902981514461258) (lf 16577896691) (lf 16577896691)) (node (lf 3359103) (lf 6789203550022498926628) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11208351879) (lf 100066497314868) (lf 7231952432688632627242) (lf 11208351879)) (node (lf 16040452239) (lf 117661166649388) (lf 16040452239) (lf 16040452239)) (node (lf 135804250415303) (lf 122609103093772) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056879) (lf 1062950674377408520) (lf 1056879) (lf 1056879))) (node (node (lf 14161240211) (lf 1008926174237950042) (lf 1098986073566511160) (lf 14161240211)) (node (lf 1405189058732695606) (lf 1008911876090232884) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1843297) (lf 1062972118612672548) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 1062942977795899404) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663781805736230924) (lf 7896071233846752313360) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 565315) (lf 1117002671636545600) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 1004418177973239864) (lf 7315742795) (lf 7315742795)) (node (lf 3342673) (lf 8707664924895688933396) (lf 3342673) (lf 3342673))) (node (node (lf 10773348927599370608674) (lf 8043645193033766928412) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 129757137682628) (lf 9150666044325327929434) (lf 129757137682628) (lf 129757137682628)) (node (lf 7986667575) (lf 990910678095855704) (lf 7986667575) (lf 7986667575)) (node (lf 819744752043212816) (lf 846766896878944292) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 11476787339) (lf 1080971125167358006) (lf 8707755008982864412714) (lf 11476787339)) (node (lf 32439150206995) (lf 1008923970718318636) (lf 32439150206995) (lf 32439150206995)) (node (lf 15101272279) (lf 1004392886789505044) (lf 15101272279) (lf 15101272279)) (node (lf 2023647) (lf 111057654333448) (lf 2023647) (lf 2023647))) (node (node (lf 5838921751) (lf 702640712344371216) (lf 8117459208518689669180) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 1080981565829988404) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 972882534013272102) (lf 942187) (lf 942187)) (node (lf 3162411) (lf 103361072824332) (lf 3162411) (lf 3162411))) (node (node (lf 221199) (lf 8855364976076177129488) (lf 221199) (lf 221199)) (node (lf 1026930679425286276) (lf 9150666030031676768320) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1639371844329750572) (lf 1062954528037240892) (lf 1639371844329750572) (lf 1639371844329750572)) (node (lf 3318163) (lf 1098981673104015380) (lf 3318163) (lf 3318163))) (node (node (lf 15503646887) (lf 1080949679992766492) (lf 15503646887) (lf 15503646887)) (node (lf 8781650092016033906830) (lf 105014500835336) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872496543862660726840) (lf 134156257845356) (lf 13872496543862660726840) (lf 13872496543862660726840)) (node (lf 1008913528579162128) (lf 8117513238520078680100) (lf 1008913528579162128) (lf 1008913528579162128))))) (node (node (node (node (lf 1597575) (lf 102265520603180) (lf 1098976176753754150) (lf 1597575)) (node (lf 1053944579064422562) (lf 119852807651372) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 133605361344659) (lf 122610311200776) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315739) (lf 134150350864392) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731956875) (lf 113263121031246) (lf 8707709977384637136946) (lf 9731956875)) (node (lf 33538930286629) (lf 9150422825756193669166) (lf 33538930286629) (lf 33538930286629)) (node (lf 120410684874907) (lf 134155385077780) (lf 120410684874907) (lf 120410684874907)) (node (lf 17248821441) (lf 828752495148040204) (lf 17248821441) (lf 17248821441))) (node (node (lf 118759605059732) (lf 900815592649768976) (lf 1062957271447568452) (lf 118759605059732)) (node (lf 33539064504349) (lf 1080963973643927606) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047258149) (lf 1062954526829281322) (lf 7047258149) (lf 7047258149)) (node (lf 3506491) (lf 134156257165324) (lf 3506491) (lf 3506491))) (node (node (lf 4362346525) (lf 109961632120860) (lf 4362346525) (lf 4362346525)) (node (lf 118760746303684) (lf 1117024662405972080) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040911023) (lf 1004421477447696454) (lf 16040911023) (lf 16040911023)) (node (lf 3285391) (lf 8707610890496253411364) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 837765199141748782) (lf 1098993768940060710) (lf 4630683653)) (node (lf 11068532865973856059404) (lf 1080966172666970156) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12544200349672429731908) (lf 122606955347980) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16443613405) (lf 846774590507466760) (lf 16443613405) (lf 16443613405))) (node (node (lf 10738606222) (lf 1008919572671742019) (lf 7453331383668640809016) (lf 10738606222)) (node (lf 135801968418983) (lf 100061195714612) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843421) (lf 909817291058266148) (lf 1843421) (lf 1843421)) (node (lf 3326217) (lf 972868784883023884) (lf 3326217) (lf 3326217))) (node (node (lf 14698373275) (lf 7084369458605781860368) (lf 1062970465587101788) (lf 14698373275)) (node (lf 1564855) (lf 8265069188806141919290) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 1004423675128807474) (lf 6912794663) (lf 6912794663)) (node (lf 3211591) (lf 8707610881700160389140) (lf 3211591) (lf 3211591))) (node (node (lf 303139) (lf 85767544537116) (lf 303139) (lf 303139)) (node (lf 15772246155) (lf 1008926169741606996) (lf 15772246155) (lf 15772246155)) (node (lf 16577880275) (lf 122609103339594) (lf 16577880275) (lf 16577880275)) (node (lf 3506559) (lf 8707664933691781955620) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13356032135) (lf 13423370292) (lf 1098979475557122090) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 136352864600108) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116066455) (lf 122610042732556) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007711) (lf 909830483788398600) (lf 1007711) (lf 1007711))) (node (node (lf 46732801122323) (lf 1080987066810892384) (lf 1098993770148020280) (lf 46732801122323)) (node (lf 1515703) (lf 123158724870196) (lf 1515703) (lf 1515703)) (node (lf 106390194929471084095537184) (lf 860285396503117862) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3359007) (lf 1062947375842476044) (lf 3359007) (lf 3359007))) (node (node (lf 121506840682645) (lf 9150449830861283524624) (lf 121506840682645) (lf 121506840682645)) (node (lf 1614019) (lf 9150512907644345892928) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 882810542942093372) (lf 16846266603) (lf 16846266603)) (node (lf 3391829) (lf 7305739396888977145876) (lf 3391829) (lf 3391829))) (node (node (lf 15369281669) (lf 109961632448540) (lf 15369281669) (lf 15369281669)) (node (lf 5302214671) (lf 105015306608690) (lf 5302214671) (lf 5302214671)) (node (lf 16712130743) (lf 1062968266563772504) (lf 16712130743) (lf 16712130743)) (node (lf 109962102702096) (lf 7969876235535350530084) (lf 109962102702096) (lf 109962102702096)))) (node (node (node (lf 13624500363) (lf 927843788759089210) (lf 8707854088174666743850) (lf 13624500363)) (node (lf 92487031301390908245950482) (lf 1080983764853276716) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101272265) (lf 1004403881905946644) (lf 15101272265) (lf 15101272265)) (node (lf 9445859000902036996286) (lf 134154914824200) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1761431) (lf 9150287701274697891856) (lf 945859282820808764) (lf 1761431)) (node (lf 103916399648923) (lf 1117015860944044084) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990885) (lf 105014501376038) (lf 1990885) (lf 1990885)) (node (lf 3457325) (lf 107759119400972) (lf 3457325) (lf 3457325))) (node (node (lf 1319067) (lf 1008885487811330064) (lf 1319067) (lf 1319067)) (node (lf 118211393167559) (lf 1008919579651211342) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175177963) (lf 1004411581708681284) (lf 16175177963) (lf 16175177963)) (node (lf 3490145) (lf 1098987170662236180) (lf 3490145) (lf 3490145))) (node (node (lf 12416508069) (lf 8265123215508996046876) (lf 12416508069) (lf 12416508069)) (node (lf 7584096273) (lf 105015306240008) (lf 7584096273) (lf 7584096273)) (node (lf 136905775554745) (lf 93461307031560) (lf 136905775554745) (lf 136905775554745)) (node (lf 783715955829489692) (lf 8707836070477622345764) (lf 783715955829489692) (lf 783715955829489692)))))) (node (node (node (node (node (lf 548869) (lf 927831143905607708) (lf 134151425294372) (lf 548869)) (node (lf 32438747504683) (lf 95661001654316) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033618231379) (lf 122608163454984) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153058410315284664) (lf 6979420168) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 9887580933094851559428) (lf 1116994973108994106) (lf 6936804531906789441586) (lf 9887580933094851559428)) (node (lf 837769598262853778) (lf 864786790262145070) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 67626206978131) (lf 1004411578487455764) (lf 67626206978131) (lf 67626206978131)) (node (lf 8657969249) (lf 747678904554258444) (lf 8657969249) (lf 8657969249))) (node (node (lf 14429905047) (lf 109960826814480) (lf 1098997068951388220) (lf 14429905047)) (node (lf 138001260109979) (lf 8265006136212335362102) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892547) (lf 134155385225254) (lf 1892547) (lf 1892547)) (node (lf 3457327) (lf 111057654333452) (lf 3457327) (lf 3457327))) (node (node (lf 1269911) (lf 9150548910053085855760) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 123158724870228) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 1004423676336767044) (lf 1957999) (lf 1957999)) (node (lf 3309923) (lf 8117540251321749930004) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1597587) (lf 113260637044780) (lf 7748479278952925855782) (lf 1597587)) (node (lf 24741897609229) (lf 109963377033260) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929206034056095482002) (lf 16376127496) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332125) (lf 882795691481792520) (lf 16846332125) (lf 16846332125))) (node (node (lf 13892706443) (lf 123158725681248) (lf 7969885250431186681906) (lf 13892706443)) (node (lf 1499191) (lf 1080973873409556526) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 860285396368900132) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227907) (lf 990882084149297164) (lf 3227907) (lf 3227907))) (node (node (lf 3959660571) (lf 819734300642934800) (lf 1062960569982451786) (lf 3959660571)) (node (lf 33538661785629) (lf 8855446061760190873654) (lf 33538661785629) (lf 33538661785629)) (node (lf 15906676933) (lf 860290894866645042) (lf 15906676933) (lf 15906676933)) (node (lf 3473729) (lf 7231862348601457147924) (lf 3473729) (lf 3473729))) (node (node (lf 1319069) (lf 1008892084880769052) (lf 1319069) (lf 1319069)) (node (lf 58829174300683) (lf 1117005965339295822) (lf 58829174300683) (lf 58829174300683)) (node (lf 7584194665) (lf 1062972120894373958) (lf 7584194665) (lf 7584194665)) (node (lf 3424633) (lf 7231889378995314442276) (lf 3424633) (lf 3424633)))) (node (node (node (lf 107763146588293) (lf 95668451049518) (lf 134151559512102) (lf 107763146588293)) (node (lf 11142328850567594852366) (lf 963875879145439276) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 47834326425623) (lf 105015977410572) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058959936815292) (lf 1062947375842476040) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 10134659219) (lf 119857706909780) (lf 8707709980683172020280) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 102260219002932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778331) (lf 1004421475165995044) (lf 778331) (lf 778331)) (node (lf 3326221) (lf 828755793682972684) (lf 3326221) (lf 3326221))) (node (node (lf 51129237020685) (lf 900822189719633936) (lf 51129237020685) (lf 51129237020685)) (node (lf 96718788228421268288241696) (lf 8265123232001670463546) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 134155385323570) (lf 15503777959) (lf 15503777959)) (node (lf 3195211) (lf 8707628896098669903892) (lf 3195211) (lf 3195211))) (node (node (lf 1368227) (lf 7084387479601361141788) (lf 1368227) (lf 1368227)) (node (lf 15906463941) (lf 1117024657037197396) (lf 15906463941) (lf 15906463941)) (node (lf 9224480056519836713138) (lf 1004421478253002834) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 113260637044803) (lf 8707691955289546227748) (lf 113260637044803) (lf 113260637044803)))) (node (node (node (lf 145136608681990) (lf 837769590745808950) (lf 8117414162626811232298) (lf 145136608681990)) (node (lf 1974465) (lf 1117005965339246636) (lf 1974465) (lf 1974465)) (node (lf 9076798001593970114710) (lf 129755190755340) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105567) (lf 134153035546632) (lf 2105567) (lf 2105567))) (node (node (lf 10182981059645083369476) (lf 1117024662070427760) (lf 1098999267706241080) (lf 10182981059645083369476)) (node (lf 16711688377) (lf 1080977167783411764) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564909216) (lf 882810541465698342) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227941) (lf 101162049536012) (lf 3227941) (lf 3227941))) (node (node (lf 990895282853224602) (lf 1008916277358231568) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1459221260487139394) (lf 8265105220901695832128) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16846250187) (lf 1004418178241675324) (lf 16846250187) (lf 16846250187)) (node (lf 3424599) (lf 1098979474080727060) (lf 3424599) (lf 3424599))) (node (node (lf 56628003266567) (lf 8043708243428550230044) (lf 56628003266567) (lf 56628003266567)) (node (lf 113813078204559) (lf 12817891336) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577650871) (lf 122610311299164) (lf 16577650871) (lf 16577650871)) (node (lf 107212048072720) (lf 7969885242734605287460) (lf 107212048072720) (lf 107212048072720))))) (node (node (node (node (lf 1106053) (lf 1080953531236483100) (lf 765703203097755686) (lf 1106053)) (node (lf 32438747488267) (lf 1008901980485435436) (lf 32438747488267) (lf 32438747488267)) (node (lf 50033618214931) (lf 122608834625544) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332411) (lf 801722100888010760) (lf 8255332411) (lf 8255332411))) (node (node (lf 9887652997286160605188) (lf 927848738507571264) (lf 828760194950823986) (lf 9887652997286160605188)) (node (lf 8929061901273685835922) (lf 1080959575597154350) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104575551798932480008470554) (lf 990896931314827284) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105585) (lf 882786895388639244) (lf 2105585) (lf 2105585))) (node (node (lf 12416458901) (lf 981863889644126224) (lf 1099008064067829820) (lf 12416458901)) (node (lf 9224227824150619963546) (lf 1008916279908368438) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925283) (lf 882810541734133802) (lf 1925283) (lf 1925283)) (node (lf 3359031) (lf 118754235842572) (lf 3359031) (lf 3359031))) (node (node (lf 1237135) (lf 8855446040869469945872) (lf 1237135) (lf 1237135)) (node (lf 8486430125394151096454) (lf 1008923977697722454) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194347) (lf 1062957277017636932) (lf 16175194347) (lf 16175194347)) (node (lf 3309929) (lf 1062930883168501780) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1409359877) (lf 123156241842220) (lf 8707709970787567370278) (lf 1409359877)) (node (lf 59926403964941) (lf 1080963973643681836) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995625029) (lf 122605478772748) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846135485) (lf 134151424737288) (lf 16846135485) (lf 16846135485))) (node (node (lf 7600842263877932630150) (lf 113255335444515) (lf 1098997068280299570) (lf 7600842263877932630150)) (node (lf 65424633258023) (lf 1008901980485746734) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398294557) (lf 860290893927120932) (lf 51133398294557) (lf 51133398294557)) (node (lf 3318163) (lf 765703198936973324) (lf 3318163) (lf 3318163))) (node (node (lf 10537361547) (lf 927820693310439440) (lf 1098999269451071570) (lf 10537361547)) (node (lf 105565801365660) (lf 864793388674187322) (lf 105565801365660) (lf 105565801365660)) (node (lf 15369543845) (lf 891817741525762098) (lf 15369543845) (lf 15369543845)) (node (lf 3178821) (lf 738671709728833556) (lf 3178821) (lf 3178821))) (node (node (lf 1319057) (lf 8264925057125391384604) (lf 1319057) (lf 1319057)) (node (lf 12175328513094792527882) (lf 8265123242996786741326) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 140753663541484) (lf 1004418179181199434) (lf 140753663541484) (lf 140753663541484)) (node (lf 3187075) (lf 765702103586127908) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 1080959579020197934) (lf 8707664936990316838954) (lf 2617319431)) (node (lf 16040452267) (lf 1116998268757737516) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215052822) (lf 108864469516300) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153055660864929980) (lf 909828284765110280) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 12013723795) (lf 131954482479188) (lf 8117450199120411656248) (lf 12013723795)) (node (lf 66524279136309) (lf 927847081589604404) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827035) (lf 90166933577764) (lf 1827035) (lf 1827035)) (node (lf 3293461) (lf 972870983906312204) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663781805736280084) (lf 900825488254566416) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559201) (lf 109964048367680) (lf 12953559201) (lf 12953559201)) (node (lf 1621361844068098150) (lf 1004410481391730744) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3490127) (lf 7305712375291212873748) (lf 3490127) (lf 3490127))) (node (node (lf 29140078338053) (lf 900825489059872796) (lf 29140078338053) (lf 29140078338053)) (node (lf 14765605060) (lf 9150666042126304673878) (lf 14765605060) (lf 14765605060)) (node (lf 2023543) (lf 1062972121699680338) (lf 2023543) (lf 2023543)) (node (lf 89619861700624) (lf 7453331372673524531236) (lf 89619861700624) (lf 89619861700624)))) (node (node (node (lf 5033271307) (lf 1008906383028650038) (lf 882798992432857130) (lf 5033271307)) (node (lf 1466419) (lf 131948912214060) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 16375341068) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056415) (lf 1062957271447273480) (lf 2056415) (lf 2056415))) (node (node (lf 85771907383428) (lf 7084252365015470014480) (lf 882808888037507132) (lf 85771907383428)) (node (lf 67623924949035) (lf 123151745450036) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 1004413778718703654) (lf 942183) (lf 942183)) (node (lf 3162407) (lf 945859281344233484) (lf 3162407) (lf 3162407))) (node (node (lf 270359) (lf 7896134284241535614992) (lf 270359) (lf 270359)) (node (lf 11953940565910645915652) (lf 8855419045659984740416) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941613) (lf 1004423675799896124) (lf 1941613) (lf 1941613)) (node (lf 3440987) (lf 7969840197942238478356) (lf 3440987) (lf 3440987))) (node (node (lf 11745419399) (lf 963856087936303132) (lf 11745419399) (lf 11745419399)) (node (lf 999912930287337614) (lf 122605478772744) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66527500640313) (lf 129757338239080) (lf 66527500640313) (lf 66527500640313)) (node (lf 1008885487810928656) (lf 7969903257133114802212) (lf 1008885487810928656) (lf 1008885487810928656))))) (node (node (node (node (lf 1597573) (lf 4496719916) (lf 7231925408891845099558) (lf 1597573)) (node (lf 102816082649227) (lf 105557411659820) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361377491) (lf 118760074313736) (lf 133605361377491) (lf 133605361377491)) (node (lf 2056427) (lf 945837291111350280) (lf 2056427) (lf 2056427))) (node (node (lf 3154239499) (lf 1080969474624847936) (lf 7969840214434912895026) (lf 3154239499)) (node (lf 33538661834789) (lf 837765193840148526) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003542139083) (lf 1062930883168428052) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018081) (lf 747687700647411724) (lf 17249018081) (lf 17249018081))) (node (node (lf 101165808402580) (lf 783705503489703952) (lf 8707836088069808390212) (lf 101165808402580)) (node (lf 35738222026797) (lf 8265069186607118663734) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876069) (lf 1004423674591936554) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 134155183292428) (lf 3359035) (lf 3359035))) (node (node (lf 1826959) (lf 819740897712635932) (lf 1826959) (lf 1826959)) (node (lf 118760746303684) (lf 1080983770759037018) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943823) (lf 134155385471044) (lf 16040943823) (lf 16040943823)) (node (lf 3244397) (lf 6936723459416915230756) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2483134469) (lf 136350381572140) (lf 1098986072358551590) (lf 2483134469)) (node (lf 59927477723149) (lf 102260219002924) (lf 59927477723149) (lf 59927477723149)) (node (lf 51133264076821) (lf 122606686879756) (lf 51133264076821) (lf 51133264076821)) (node (lf 17248919773) (lf 846770192460890120) (lf 17248919773) (lf 17248919773))) (node (node (lf 1140957193) (lf 981897981551394894) (lf 1099008063396741170) (lf 1140957193)) (node (lf 101717107957927) (lf 837769590141796404) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810651) (lf 891817740586237988) (lf 1810651) (lf 1810651)) (node (lf 3211529) (lf 882796790993436684) (lf 3211529) (lf 3211529))) (node (node (lf 14698111123) (lf 1008885487811067920) (lf 1062968266563846232) (lf 14698111123)) (node (lf 516143) (lf 963880283903017018) (lf 516143) (lf 516143)) (node (lf 7986815079) (lf 1004418177570586674) (lf 7986815079) (lf 7986815079)) (node (lf 3293509) (lf 6789149498030877360148) (lf 3293509) (lf 3293509))) (node (node (lf 15100813457) (lf 864776894657495068) (lf 15100813457) (lf 15100813457)) (node (lf 13893197963) (lf 981902372551442516) (lf 13893197963) (lf 13893197963)) (node (lf 16846332147) (lf 1004423676739420234) (lf 16846332147) (lf 16846332147)) (node (lf 3383707) (lf 6936777502612443775012) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355835527) (lf 102265520603188) (lf 7969822195638356869162) (lf 13355835527)) (node (lf 96218744414351) (lf 119860189937708) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441649815) (lf 115461539381260) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056863) (lf 134152767078408) (lf 1056863) (lf 1056863))) (node (node (lf 14161436819) (lf 1008926176385433690) (lf 7969885253729721565240) (lf 14161436819)) (node (lf 12953526455) (lf 1080969471201902644) (lf 12953526455) (lf 12953526455)) (node (lf 6510321753) (lf 134153237725220) (lf 6510321753) (lf 6510321753)) (node (lf 3440925) (lf 134151827439628) (lf 3440925) (lf 3440925))) (node (node (lf 103914386186389) (lf 8043645186436697161744) (lf 103914386186389) (lf 103914386186389)) (node (lf 581699) (lf 927847081992372288) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 122607895380024) (lf 7315742763) (lf 7315742763)) (node (lf 3162451) (lf 1098976175545794580) (lf 3162451) (lf 3162451))) (node (node (lf 10773348923200854310916) (lf 8265006121918684200988) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15839494340) (lf 9150666047623862812768) (lf 15839494340) (lf 15839494340)) (node (lf 16712130803) (lf 1004423677678944344) (lf 16712130803) (lf 16712130803)) (node (lf 837759150552727568) (lf 8707709969688055742500) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 13624270987) (lf 864793393975787578) (lf 909820590197129258) (lf 13624270987)) (node (lf 63225878454323) (lf 1080981565829988396) (lf 63225878454323) (lf 63225878454323)) (node (lf 136903762043081) (lf 860278798225293332) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023615) (lf 972892974139195400) (lf 2023615) (lf 2023615))) (node (node (lf 1237139) (lf 8043483056850111528976) (lf 8117477222917199183932) (lf 1237139)) (node (lf 94905178124558541550600218) (lf 1008926169741606964) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 1004421475300212774) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309867) (lf 1062952873400696844) (lf 3309867) (lf 3309867))) (node (node (lf 778267) (lf 9150512881256066826256) (lf 778267) (lf 778267)) (node (lf 1630279) (lf 113263120121934) (lf 1630279) (lf 1630279)) (node (lf 1639370194860933164) (lf 1062972120223285308) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3375457) (lf 7969876226739257507860) (lf 3375457) (lf 3375457))) (node (node (lf 15503515783) (lf 1116978477548601372) (lf 15503515783) (lf 15503515783)) (node (lf 7584096335) (lf 122606686879752) (lf 7584096335) (lf 7584096335)) (node (lf 113643749955258445145505848) (lf 134156258107500) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 1080953530431176720) (lf 1098993768805842980) (lf 1080953530431176720) (lf 1080953530431176720))))) (node (node (node (node (lf 1204363) (lf 102259078152236) (lf 7969822193439333613606) (lf 1204363)) (node (lf 1053937981793255562) (lf 123151745187884) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1089990970954113218) (lf 12818645000) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315707) (lf 765702099425329160) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956871) (lf 13423370324) (lf 1098981675117281330) (lf 9731956871)) (node (lf 33538930286613) (lf 8265006131814288850990) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029675210) (lf 860278799299035172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162371) (lf 846766893925957644) (lf 3162371) (lf 3162371))) (node (node (lf 118759605141654) (lf 783705505637187600) (lf 134153572778052) (lf 118759605141654)) (node (lf 33539064438813) (lf 1116992771199762486) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315693637) (lf 1062972119015325738) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 6272631656766815633428) (lf 3350935) (lf 3350935))) (node (node (lf 6509830173) (lf 927827290380140572) (lf 6509830173) (lf 6509830173)) (node (lf 14497161414) (lf 963883575726997582) (lf 14497161414) (lf 14497161414)) (node (lf 16040714415) (lf 1004423676470984774) (lf 16040714415) (lf 16040714415)) (node (lf 3482023) (lf 1098969579549671460) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 864786796906020910) (lf 8707836071577133973542) (lf 4630814725)) (node (lf 1433647) (lf 1116994970222805036) (lf 1433647) (lf 1433647)) (node (lf 12544200349672429617172) (lf 105015306240012) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16443613373) (lf 882803388063301640) (lf 16443613373) (lf 16443613373))) (node (node (lf 1204243) (lf 1008919579315667022) (lf 7748479288848530505784) (lf 1204243)) (node (lf 135801968320663) (lf 1008906378532012084) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101304989) (lf 1004413778584485924) (lf 15101304989) (lf 15101304989)) (node (lf 3178765) (lf 990883183660941324) (lf 3178765) (lf 3178765))) (node (node (lf 8043618171440365453450) (lf 900819990696345616) (lf 134155183390812) (lf 8043618171440365453450)) (node (lf 1564847) (lf 9150512904345811009594) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 105015306682418) (lf 16040911047) (lf 16040911047)) (node (lf 3227975) (lf 1098969578475929620) (lf 3227975) (lf 3227975))) (node (node (lf 319523) (lf 1008892084880834588) (lf 319523) (lf 319523)) (node (lf 129207314800843) (lf 1080983764853276756) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880243) (lf 1062960569982378058) (lf 16577880243) (lf 16577880243)) (node (lf 3539327) (lf 1098976176619536420) (lf 3539327) (lf 3539327)))) (node (node (node (lf 891803995751956615) (lf 113260637044788) (lf 7231970447087142141994) (lf 891803995751956615)) (node (lf 1581231) (lf 113255335444524) (lf 1581231) (lf 1581231)) (node (lf 9076798002144061571270) (lf 120959097602060) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457138689183988937637950) (lf 945859281344233480) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 46731190509573) (lf 1080987063388209219) (lf 8117540271112959230008) (lf 46731190509573)) (node (lf 16711622839) (lf 131954818023476) (lf 16711622839) (lf 16711622839)) (node (lf 141302345474265) (lf 1004400584578973734) (lf 141302345474265) (lf 141302345474265)) (node (lf 3440927) (lf 134152364376076) (lf 3440927) (lf 3440927))) (node (node (lf 121508719730837) (lf 927851484065415184) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630403) (lf 981890277923520576) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 1004410481660166204) (lf 15906726091) (lf 15906726091)) (node (lf 3424597) (lf 7453313349478921994260) (lf 3424597) (lf 3424597))) (node (node (lf 125355399856260) (lf 981894680399265820) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731143) (lf 105015977697340) (lf 7449731143) (lf 7449731143)) (node (lf 16577880279) (lf 1062972122102333528) (lf 16577880279) (lf 16577880279)) (node (lf 109964250185744) (lf 8117450188125295378468) (lf 109964250185744) (lf 109964250185744)))) (node (node (node (lf 909820593553129611) (lf 102265520816186) (lf 1098999266766716970) (lf 909820593553129611)) (node (lf 92487031319405306755432466) (lf 1117012562409111596) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16711950553) (lf 860290892853379092) (lf 16711950553) (lf 16711950553)) (node (lf 2105473) (lf 129749620686856) (lf 2105473) (lf 2105473))) (node (node (lf 12282159251) (lf 783705503087034384) (lf 8707809062073997606972) (lf 12282159251)) (node (lf 138001394393267) (lf 1117024657037197364) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876163) (lf 122606687420454) (lf 1876163) (lf 1876163)) (node (lf 3506477) (lf 1062957271447273484) (lf 3506477) (lf 3506477))) (node (node (lf 1319063) (lf 1080943082922999824) (lf 1319063) (lf 1319063)) (node (lf 127007486189767) (lf 1080977173689270350) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941739) (lf 909834889686761540) (lf 1941739) (lf 1941739)) (node (lf 3514795) (lf 7969903248337021779988) (lf 3514795) (lf 3514795))) (node (node (lf 1515687) (lf 8855419025868775440412) (lf 1515687) (lf 1515687)) (node (lf 184725470445646) (lf 122607492284424) (lf 184725470445646) (lf 184725470445646)) (node (lf 141303956283609) (lf 97859890413576) (lf 141303956283609) (lf 141303956283609)) (node (lf 89620667072540) (lf 1098997067340775460) (lf 89620667072540) (lf 89620667072540)))))))
set_option maxRecDepth 524288 in
private def p31324 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd7c1c7438b86be0e2a1c6c35f071910961b1842488bf134422f446189a211821a9c33906a5138e26684e2894f133c25344a3899e128a250c4cf0941129626784a489c3133427044e5899a139292dc35f24b549661709258a49f11e4927522586c64892904c1c9241145f6268917ca357072c8d55185867a4612937ceb3204208bc805526d82ae0662935c03d06d949a606191eaa4cf1c4c3b4c77f0ed11c463d48710a4cb01540cc5263818247aa930c24d00ea087a92fc5450c0d49762bd85810a29496e02e85470725029605480a500510db61aa836ca4b30cf42ee80fb0589495e262868b09b9495654283f714cd108e1b18422a4a70c94928c4b12465493e07e923882df1a0c264924b080e1dac3b687b70f661ddc3b2816f23cd493609384c92496101c3b5876d0f6e1ecc3698765029e05be0b7844c8db71a0c23884b12482067c3c0814f0e5a1b6a919c1a52465492e0958613080e12427efc1af022d3f6e30d830a9e533ca47ed8f2708623f7a924c4d1099a120a923c5910b1e1452922c33d01f60b02921c77b0f4f1ea43d35241898a067c25884dca47f092c10e523d9f1a446c219912ea477198c3358644a3d70d5401e80e723d60db2211c5c5084548e626885e30706119281ecf3f207a10cc81b5237993a374c2198d96a2033dd4880843321e5108e06b8422a46b12bc2588bd2a467131434584dd236e0d22918c129080e123a917c4cd08fa06cc34884e2861b0cec186522d82fa061c08b522b830a064c08b5229a43e069c0c38164a44f03342125225899e134420f52238a8a150433e427d838609f2910c42d086639aa90fc1a7022d48761b180cd08453fd630d830c9e533fd4794842f1e593fd621d84331fe946be34791aea4371a4c1a9521986c6108a90bc53900a2153490ac06524271e3c35dc7750d7548460498248a41f06a419584c124150c3e19d830ea41b0cec30d830ea41704c40b352098ad601f411041df838a14b40ef51fba3f6480a903c51b0a9948162ce85990a290da61aa8368a4070704036821489cf1a6c27352019322020c50151ff8a360db28fec557038201b48ed821523f71bd435f51f98cd6198430551f781fa118a37bc3590ab21bdc8f8436f80720dba8fac17d030e04628f9c33b0b6e16ec18551f1838201cc10a436f8a3e0dba39bc7750e6d47be0be8187023d47b637480e68d9f1dd436751eb8e721b4638f86d0a3d303840a751e788e213728f2c3390d3a06e41a951e38d3a13928f0c6930c95477e2c583370126091a8eec3550a3e0daa8edc06d233947668dd868d0cf9475e1af84d309a20e4a8eac69d23a91c2e3d7870aa3ab13340dc84e6a3a706bc8e8c0a3017904867f285212241047608e817f0241473e06b842685670cd415951cd80660dac03091cb8d6e1cc28dac33123694726019836aa38f0d7c02b80ad07250a160149165050a0b128e2c19f034a27428e1c7210e031edc38051c18306065405e51bf8ef21b563d986d4a37b03f408f51bb8c2e185428a51b98ac616821f8c4d3015a0fc28dbc7290efb1dfc3be51b5834a0d2a8d9c0fb03620b6408f51b18c2604ac17a51af8b1e19f28d6c4cf0676188c33e51ab8b8a035c145416b8b6a14542ec85cc82d305a40be816aa35314740ec51a7a2a2469603191a38dca1ade3d886b68c1b014403246098c1a198c304517fa2fe43928d0c68f0c89467e3cb86e68d531b9c35486c3233b00b48cdc0b7011146660de8037046a076a8cbc5550ae546562ab822f0ae5464e1808198a3231ccc3cbc7a30f2d463e2d3854aa31b069c0d8832ea31706bc08f5189845245428bfc52d1f8614ac866803f06aa145c1b5852d1f861494871917f0a56433401f85170d5f1cdc35791878dd645428c2c5e7020e0b123a2c7450f5e1cba8c1c7330d521e5c8c0c5a70ae545fe11a8ee483af00e40e082270a46075a8bec5e7020e118a8bdc19f02f6137436e87b70eed1e7607486e98dd21b363ce86cca2f318642514579899a139a2bac57909d615d28b9c10f021206628aec4ed0a95031e06480c70331117622e85e88ddf45cc37743f18b3e0fc2327c4d30b3e0fd2326c64d0cc2193a3a5c1cb22b9001e00380030e9545de26983f0a2eb1bcc3a0c7750e811cee3d787448d431a8439d51738f5e1e2a37ac7af0de91d6639e8746800b0014001855704251c5607e81988d671acc38a46ab8d561d628b8c00700021e3629c83788d4b1a943c6473d8d4a1cf23a5c555075d0dd61ae83748def0ebc3a586f68de31ec4378516f819603ba3a5c6af0e9545b63d786eea2d707140ef5169819a03ba8b3c101020a00a28b2c10301fe00a28b1c0f901ee00a28b0c6190266128a598c4cf07660fc21a4c33106912cbe065828a9477071c12b821a94732cbc1908315147228ec2558a36965f2cbc598831b149212ac5254b31966612ac5984b2f948a0c6c597515f930225f42378978a2bb032c2dd828aa2b705fc0c38166a2b3069c07d811ea2af19a4333815902ba06628aac1810312059a8a9c42f21b945460de81d6a29f071c282828303f145368a6914f1fb20a4c84f514da29a0a4414e8fbea29f43248a6cfc9052e424a8a5d0c50b4e431a8a4c05500b206628a3c2dd01f60472706d1471c1a00b40188e849c1b451c70680371bf1451e0178035007637ea8a2c1a5068d) (ReplayFast.packedGroup 6 0x1c0439382470caa0d229a5cb9b12d60fe45c0534982623fd29a3c2cd12894c7e2dd85cc85f3477c98f82f8a68b044c1015343825212bc8f452a1877604f4950830ea6830624930830ea67f2d245418ab3265b184c9965321824e184c25682f72642054299ec0f50baa05ec38982b2a66f4cdc09b8286a677013c0f55337a3564cdc14453398ad2088299bc5c309454cd613891b0a667032c1435331820e1192997c0fd08c94cb610391df263e0bda995c20723bd4ca62ea82b287770eec09d84a4a64f0ecc3308665264b1294991c18922ed4c8636c871ca63f1c64381531d81fa472298dc12909214c660c484a4a62f02243638738a62b1534989c6a50e613c3605b8f0ca62306dc95b530f864a4bba986c56b22ed4a3e30c928ea6171a3c959469b8d3648fa984c38107dd4c1e2c185aea60b11f48ea530381f6046a980c4fb0a161732950c21f043615ac95052ff8a5245aa97ec7670ef54bee0d3920aa5f30df41cb52f78c964bd633685aea5e712f427252f185c60d4a977c34902a24bb636c8728a5d74abc1b652e981fa119a973c12d025e00a2972c5b924394b8e17191e4a5c304c490652df840e1c0496752dd8a56173296dc6630cd6192a96cc08d25af15dc96ac6c70f354b4e2ef867ca5a316fc33e52cf8b1a091a966c04122d54b2e2a692c98d4a1b92963c56904454b1630c84b50c954b0e34f86e303b54b06339825ca57f158410e52bd8a560dd238ac4d10e2906b634d81aca53703b494d52bb840e0bda95cc47523794ade34884e4a56b1a440d652718c3204cc947522f8352474257ec4bd245d24ee49d8afd15ff1a4425e8ae9836613923cac6a50f2924ee9388aff04d21a3c49d83f915d24ace2c191cca5131a4425e9288a5630764957c6ed0e714ab60c78116a557188c25352a98baa03d422752a781f60b12952c3a307a54a8e27e828aa54304f4252529f8256184c17b529d9d9e08d483c52798e021c5c93c8246a53703ac014428185020b0294cc181031e046294bc0fb058d1b2636c87128b2b16542d744bf8d920d220d6c1ad097e139294ac13309494a4e2a38390a523062405e528f87661292938c3fd127606bc938528d846a4664945d19f0aed4a260db84e4a50f0ecc1f85285827a188c252528386fa0fcc940c67308c949fe0ce927d8d120d2293dc33f09a60fc433e83b50b6a145293cc65b05ed49de2c382468d931b2439452758d160d228dfd1bf02a149ce06d8118a4e30fdc8e88ae8a49b049c0a8524b8c3212923d0c72b0f4148fe0d9847d0af148c634f872ea423101c24846ab8d561cd28ffc767089947f60c7811ea3cf1e143bb51e380ea01f48bb51db82f61e1a8e6c5930b5d47261be8464a35f035c2e2828ca353003c00d80eea2f712bc9264285867a0a128a2c4c522f505be2e8816e8f7f0d548e647bd8062469a3ddc4c724611ee634191e68f6f131c92547b3845e47f23d8c03323fd1ebe30b91ae8def01cc37b47a9838e48fa3d1c33724211e7e26691e28f1b0d548e4477f845e476a3bac3570f191dce0de91a883a706f40e9434b86620d2a123c337048d08560e0821484270704109437b86ae0dea15ac335056907ae0df81ea83d306fc0f44249866e0922122c33704890ebe1ac83ae85e70ccc17941d9837a07620eac1bd03a9076e0de81da84ff070c13f472d866245121a3c331068d0d16198834486870cc41a1436b86aa0daa1b3c35506cd104e1ad841286f30d5c1bc448f898e123a395c72d0e5505ee3bf817a8ec31dfc3b046d98efe1b623a7c77f0e9d1c7e3bf87728d931dfc364400d8e3e0032376c71f0dd91b1e38f86c68d7b1c7c35e46ad8eea1ab2362c7750d891c1e3cf87068dfb1e7c37e475f8f521d7a386c7a90e191d9e3d487668edb1ecc3b6475d8f661d7238cc7b30e311bee3d986fa8f0b1edc3c246b18f6e1ac23b5c7b70ed51d8e3db87628e2f1edc38b470f8f6e1c3a3a9c7a30ea51d263d187488d871e8c36147518f621d423c1c7af0f051a7e3d7869e8eaf1ebc3ab465f8f76197a3dac7bf0cbd1e263dc865e8f0f1ef432f47858f6a197a27bc78509ed1e0e3c184f68dc31e2427b46df8f0e13da0bdc6e102f51b7636f817a8d631b740bd400d8d620032356c6ad00191a9e353800c8d471a8c006469f8d3e003217cc33305f10bc619982f085eb0ccc17a42f786660bda248c4c7092111262648448889b1324226444b8992112a227c4c9089d0f8e26583e2875b0d641d643b186b20ec21d5c359075510561ad841489bb131426e52618392498292bc1a524ad3f6e19d8fdaa2f3133c8bc44e7899a139a90dc339243547de26891f69feb0cec7fa522786c6489a8dac68b236947c62ac91f0a39f17148e751998a4246628d8c3332361458625d916084bb0cfc12e43f589a60fd210dc1c90435087e0e4821e843b072410e449f899e127a1e1c36107852cbe0e58b2e87df134c1f743ed89a60fb21f9c4d307e50b0e19e82c2858f0cf416342c9867a0b2220fc363083d0c4619d831086170cec185430986760c220fcc1c703f108860e48220947701d451d428783960a1a145c1cb0515109e1b1842688430d8c210439186be0e42233c4d108cd1196268846488c7134423142c1867a0b02162c33d05890a3e0e5828e8513072c144428d83960a32111c1c904450e4e1af8392871f)) (q (ReplayFast.packedGroup 6 0x337602081de98ef01b40464c358d861b9a5facce726ae337463b8d05052e338c5fa8031186a1bac8a885210c7e3402673d35719ba31dc682829719c618fc99f4c358d762fd40188cf9186931de67e851d18ee339c01f877319e31bac39b836a99d7499c5ea4c7797ea33c46808c7719fa147433d8669030600c43b986eb0dca1aec352937b00ca0144675839519ea15e42d785a715f611c4578537b8b4e154267cc0b700d133c65fa86710cd2060c0c583cb078e33e461a91c109ca129405b8937126a12ac49846e981ce1ba43b94c7799fa4dec1748bf500621dcc37586cf1a0a14ac2e683750b72010c6788c77186a030c0718145028e338c3208cf8a6fb14e4028837aa6f7073410153798dd207629bbc539240d4dce2d79367867e0ce4136536588a248729afc5b3018a104a9abc33b067a0a242dd8d04a67f340411a8c34a64316e49134b7f96fe4c845be83fb12cd4c861fe83f712bd2dfe4b48b7f07f22e621b3c03f0d5e0d9a986c505071e4bce20d8466a5a3170c96852df830e129a93dc0fd023149d60d48166a4ab01948d181d8a41f013c019806523960da28dfc13d0c46128a87fc09d013e00a287dc69125e51e7e0dc879e9e1b06dc2bc4bd58baa03d415a4bb58a460db25d3cb9d07ee2e0259fc3f713c52ab60cf8129095a46fc26e498d833e4c824a6c10708cd03562e885f281a303540688198928b059c905812f04410ee619d813103310be609983b909490bc65d383f9130108ee95a92df04760bc49b7935512ee49c455682f9167e0ff44c68bb5128a0cb449d8bd512b925165568b3f07fa0bc411d92b525be4dbc9aa897705f22ed44a69271131a130449d831b17aa25740d5921b23c2097c16b86150c2e4d5c4a28289043a081c9b24bd5929a0c6c34381a506924d7c39089250e2e167c1f89335241225145e7c1ed04b92ed6938898d0ff2130430d832b02623fd432591e10cca25741f9837d130e473c49d8981064212ac20390fa967f0be455692b525be0bc44bb927109824d549b7823b11ca2f4c59f861b065604c47fa864b23c219945b983f306fa2f348e7893b178a0c8420390ff0b4e43f259fd2b525be0bc4556899112ee49c45e982f9169204ac59f8313065a4cfc5b9893b0b3e0fc40d0927d24121c8412e871703da4cd45944b3fa56a2d2496f82f126aa2ab417c897704762cfc2cf83f12412097c12e8b7303fe07b418b8b2922960b3449d4b3fa56a4b7c178897724e22f4c5a4812b26aa2ab44c88b3f267d0be655692b525be0bc44bb927126aa060405693570b162ed41fe8bd3179e4dcc5a4832d2436081c309812b05ae0be4594827112752f3e2608bce976b0244260898d176a25345e7c32b22a92ed610386130256091c381871905ee2cfe18d893a955b4ad496f82f112ee49c4260935517ae264c5ea81a3155a02b455a915506560cb45a5935f16e92ab696f92b505e225dc9388bd513262f5c260935526de08ec1eb83d3076e2f1c55684ab26ea0df41ca8bcf08d63c3473d4aada56a2f5c0d18ab511c64b845a5935f16ea06ac196921b23c20b5c30a893b05124d9a178d22f05e1238e10f859726190bc60d4823b256a2ab447288e315062ecc5cd84c1241e0f5c1308b49017a0dcc55982070122062404e809f04ca00a4967816316e6033438191790e324dc45e9423ba5be4ad42b7927b12ee06a45da8aad15062ecc260920f04c22d2405e8ab3040e02448aa8265259e0c4c5b987030e0224ec34486fb0e321c8411d927d068a05b414982f0955b2ed495a92df12ee06a492a83f70982483c05e8261167e02448aa8265155a081c1898b5d0b1649d41234bb5a56a4b7c4bb81a917ae2a145da84c1241e09845a580bd156a081c048915504ca4b3c1898b7524eb1c040d2872124e925de4bb8bd713260fe45da497792ee0ff41fd8bb292ef26441fb8976a6eb167c05683f2a6ab4d54542536f92d64dbc5ce537387fa2dcc5a48bd3062e04ac99f532981ea4ca29b8c31726db081c94f527ba6da0fc41e4927b25f70cac97d536f87fa2e6a93dc58507e20edc2af83c9078e0d84056859f067e134c904825d038e07fc0f881ef03da07ec8dd851524f64dbc31c867d0b7e16f49b8812d26e6058c0bf80d8a6e7056c0635371805203b4023536f82d224ec999914ca4f716141f883612376167c318927aa6db4b7c917936b84da4da60d5832d05c6486a9b3ca85156a2d2c595820706364d96138904ca6c70bdc9acd35906914d860d2935f840e0c5c309812b24ea4d7617b93598e321c8a9abcab307fa24929aaca8307fa245298ad31506d54d4e2b0821e8df3162c18b8207047a1be437e87010e4e091c0b8927ca5bf09a496f5351a386091a970c32b25c14d3e0d29274a5bf1a3c1318267269e4d444ae8915124a069498589770136160c26085af0cda192c189832b24ea253496f8720a6a3160c9a783f904ce098c347935326aa4d649a893570c360cac9adc4c10c954d668e68b5ca6af473459f5355a39a2ab29a9d1cd14cd4d46049934f03461a3c18b820724ea1c8438082470b0e16ba938c4b724e14d3e95a826704c61a3c4c88b7315062acc0d0809326162ecc2c184c10b5e19cc336864b06260cac5a4893b040e4b3c38187010e321c841a483430ca20b2c16682f3165209bc953534d840e0c5c11e86f90dfa) (ReplayFast.packedGroup 6 0x2a1a8f6c523007e4ac2543c523007e0d540df81e3271926ce0ec80c123d9079606281e48dc3148c01f915086cf148c1b3427ba5d6076a0f2c5b30829050e6238c310416060c0c58c4b187e30b40b0803f0a460a5c9ea81db0dc61bac37686cf01820d540eb89b305520abc62193d902860bb40f28c3882870cec19c8ac3158e10e40a141e583ae06fc19d833f067209ec18c8a8703ca078c370869f0aa6088e0358222a7b3030407153d786760ce450a8a17063226529eac225046630e464f8c668aef155c2bb53d38c0617320a1c2e901c624ec0a193cca7a31cac3d653cf82260e829e6c6850be61eb4395834aa7971a141a553c5890a2bb29e0c7390da2039255bc141065d26ce19d833d06722adc55c83191365082e1058c3106760cf49dfc2870512004c9cfc4fd22d5082e0e68d2f041637446f853838aae15ca8d3c6ab0825374619d833d19cd2a5e19e833b2665082e19d833d2666082a147c04f00c9082e19d833d0416339c64d420d83c2080a105cc4b007e0d540eb853b051e06fc19d833d067e0a1c144801f0b62142c2dd82231a42374421992eb22a20db439787830416083454b519f846a45426d0c03122a21b8c37586e50d421aec35293a09a930cfc19c91c104d92fd68cf85728eb301446d046a98ae64e943cd41d79a92075c9e087590d5214748a886e50d4a2fd46d2c539231d2fd60eb875927821aa428e8bf522a21bac36286bb27063034627919d016e00240314d49a34e075c9e087590d5214745fa938318ce36946a48c229a0b1bac35d8d04a34f0cfc19c93be9a93014405b91a683af075c3ac8bf5067e0ce46a4939f044e08d468e93bfa3824ee62c1826ca73f2fd46a486a90eb24e0c6278c39277208a463383c718a60f6c03993bea2e3018c689d2130a95075e68981d717ce2fd46a48759044e2fe20ebc7591a262fd46a48d7b0d5214740eb91709af7312c1138d0e9a274f043ac86a90a3a2fd49c18d1322a21bac35d873722e218346bd4d13a7821d64354851d22a24f043ac86a90a3a1bac39b836b1811329e2f7854c83af1ce43768bf51a924f043ac86a90a3a07349c1939f0ee6344c653822903ad4f063ac8031006e2f9a957c39f06e936861ed83788d53307c63186a91bda4abc2758da0a55f318c9e586a91bda1d6460f8031039a2fd49e093c51a3215646dc83c7194e36240ed92af22e14f2e3ac8bf5044e352468c4da197ea4e0c6d080510eb207342748d2f078e36e41ed806f277a0de29e0c6a91bda318c3ac8c1f006245445fa93831b421b8c375873b0e6e45c46c483c71b720f6c03783aea2e31d64018836a8d53318c3ac8c1f046a45c46dc806f0d521d6411a8521006245428b8c75918c608d42908c1f00624e6c68c915100da1aa265bc6c523391d6665b93c117e200b4618400787b6001c3ac9170a7934f24019802d18954f26604803917cd4dce33d866926e532de5fa81fb196d4f1e61c939b18a532ee29c854a996f32ec6188cd3199a2fd49c18cb7278a328c9e1c22f0aae4f0a9e2cd4917e94f0e28c85390b4e152c3ca857299772fd465d93c11a92328a9e0c1fb17e932ee5fa81fb19754ee65f38051189d32ee9dc8bf52706333465b8cb318620f1c0368cbb07b615641d787470e7a1dd40288bf0a77f15643ba93bd8eb20eba9ddc00f06e94ee65fa93b903f633329dcc51b17ea4e0c1b587310d4a1ce435e872f0d4207ec65b8bf12743014429c93a0a76f00ec9c78beaa76716e490c537b99e20762693c03f1a4d36a62dc85149adb01b40378d0f273635fa6b0c033272d352619d833d067e34d610e937b043534be697851d0a3632ca697cd890a463332693c03317e1330601d92549957014492a4ca7a766329c6598d2b052e365431f8d5c994f349c66b8d272766329c69a8cab198231cc14c8d2e99834e0c65b8bf100a200cc6668539032219dc0898465198a18f4664843506da1cbc350837b08864b946604d358522335c697c63f195d349e693829705360a4c697803f270618fc31e8d711ac2352463f8d6d022635a421a836d273e3012697c03f270636a461380512745349e9d993831a8a34bc69f8d27007e34d48a84d27993e3424112863f1a4d34d629286eb0dca1cdc352836d26ee17ac2e685b90c7a34d42178d3aa76b4bac0ec51eb886647aa9d9c33b067a0cfc9d8c289050e14149d7c01b03f14eb619d833d1b2a339c6954d2f86760cf46978ce71b514eae9c59150a75301b404453a78d4a152a9d2c6ed22a14e8e9cb836aa73b00cc9ce53a18eea018c1fd854aa73f00c429c8051067e0ce439c87310d7a1a94031854b0162168c136539d80a24e2a0ebc1d718cd4e6e19d833f273315ac03e8222a72f1ce435e8064a72b4b242a553938aae1e0a9c8c559075d4e3e018802f18e54e3634f86e303b14b2e28e92cb0ee54e2e8d18064a713468c8a853878996026c0bd53858d5a1baa9c1c33d067e4e062a3805d03f14dfe01d82a10dd14dee281801903f107562b9879b0dda07529abc6e30dd61b9c39d86c50f2e0ebc04483fb0ae54cfe03792678dd61b140464d05816e018a680c06f233933f601d80e6851f0cec19e80d70b8a0a3a67cc6d90e1133d60e98c35986a0222671c1910306045a64fc33b067e4afa5facce317ea327c0c881830402045a673c5bb0511338e6828bf5193e))) (q (q (ReplayFast.packedGroup 6 0x372e26684d1080e12ac4c14d57832e061405e852b00860dd41ca940509a6355c6e48c1d18ca367a6abc197030a02f4295804306ea0e54a0284cd09a626942428c151b3602dc1ed896d095625ca4d2c185031a133c6e58d570c7e059c4d24d57899e29ac26684cf1aad372e0cb8185017a13342678dcb01062624258897a9b97065c0c280bd099a063426784d31b7a18fc0b389e707f227f26dec185031a133c47b8da38c7e059a6c6d405032e06140c684cf192232240b18c8b090a36345f780bd016e23da6c6cc910296320431f83d29aaf12c453d4d41806e45420f2c48503c9346e065828c99a308d466e8cbe992b13342688b8f07ee2e42632c0b707b60dbc4b64c21816e25f25f2c44307b62e7a4b7c0530a7a0de236ec4d1099e1084912801b0a0a475a1d2c74927890dbe26884cf09a625bc203897080e31d9c36e40619a3615bc33c86670b5e2f9403883a5282a50742078c211a3601846c6851f06de36f42aa835909a2134c019878d0e5e1cec1d783db1b46496c67f81bf009e1a7a1d2cbe51a3601846c6851f06de36f426684d300120e945d18ba507fa1efc6104be59a3601846c6851f06de36f42aa941d282e3254a038dcb080e3084019878d0e5e1ce439d86bd07620024032474d97462f0c1fd80bd12f902d61fc80bd12fd01c626984cf174213345de86790cce16bc6f340619be6504c68d856f06de36f41ac941d17ca19e433384cd0986134ca168dd91842334464a922b018600bc165860324920e542d78da3088e11141ed805118ca1d343a386bd0e7a01841bc80b1017202d42798977001a17d403887a70db93196a168dd919a248ac301924906de36f41ca8da307b6346c9e28c6499a314ac6108d1b0086044c1ba8d5709020e5498f8da31a8233442908031052632aaa16d41d032613440c284d308d2110c6d1925b19fe308408c804f285a00c4668ccdd19a150b668d80650d6e1b9466e8cd10a42454411a8c649bdf141417485cc9a37346c6324de787ee2efa68dcdef06de37cc31e83cf0c7a379c292836f1b7a065c0c284cf09a650146e5848513e2325402183751a3610a46ec8395184202f46d192d7816e0f6c4b849f1830a063426780db028e058c242843113e1346e6de8485099a133c2698bbd1742135c1ed8dd9072a368a366c04522d50dbe26884cf06de372c26986cd0786007c21046cd86de372c285922486df31941b78c950d9a33746f946cd99a20dbc64a86cd1bde08d429094311a36155c96b942ca863133c269942f80fa15ac1e1542d806e0dbc64a86cd1bde08d49d480b7184135ce06587358b760a32366c4cf09a6157c1e383c9078636346f3807d007210bc68d83690e721bb436693f919a2148c8a846cd844e4fe4668436f818600d41b78def078e0f246c68de70866051c07286cd0e6a0da21b7cd7306de363406d8197030a063461083c51bce058c05e8431278302dc47a436f806a030c1ad843327820dbaa15c0db2853064ca13c185023135ce0a381451bce35cc3208df2a84b13442679400a84700641e1542185f60cbaa0fc01107852eae2d78baaa59f026c967541d975619e43339306a8371adc030541989a2134c5cf83f912f14d4604d858d26a1505e21994159be6504ea028dcaa8230184043940f8d861ae25d5c19709a20614269940f28222eac1fc80bd130950460cb84d1030a134c1fb83fd017a25baa07c197099a13440c284d317522f2c1fd80bd1305503602787bea7134e24034540b8e721af43065409853631029fdd3fb18c9501e26884cf280550162dc9224a8070334210540186c6473a9fdd3fb0a360dac39c86bd27fd4ff69fe8c50a7ff13442698be90c1a0194628804f27fb496c61b53fb807e00f46198c2f27f314a496653f78c4604f4187529380ba4a4a59fcb3f13b54fd634a860aa7e70b7416353f1a626152a948c17d25214fbe02981e89c77089c71d53eda2a24d5e037855526ad1e76118879ca7d7142c11051878d8a461a9f4c6730b5d4f9e11a93dea7cb186424f53e384964d4a9f0c51d22a11e7615181450f3a076a9efc5191b4a4b248a853dd80de02229edc115021a06629ecc55523014f5629d804f03d14f1603793c4a78f14e40288378a78b15541d747598a721d62901c557045e480a9c6c61b0c8d4d9629d933aa5df14e42a651898de21a8a678c0fd08c1313e03d807d061d25362f3894c988700dc0188e048d57031414b827f25de076a107c523007e19c40c58c3f041e0a5c1498c47188619040898c5f18b610d43558c57264212941d193c725d6148c01f863f22a208a463346ab886a148c01f8c4f19e20794355836c99e30a5c623863f18ce148c01f848523124f1a627c43525d5083e6788c470c82317c291803f03ae4e349e393c518ae16e4107843518b6044c9b28c43189e0aa429e805303b207ac37886e4841f0cec19e8abd158e09e410753c5885e0314107538d98be19c40c583a3094a4c8462b842f278933c6291803f27aa33c40ed53798926489a958c523007e07624d9c685068e4f442f94143828626cc9588c82a5df1c2c37152b1841634ac0608c31053600ec19d8339065e05040718d2f26f126ce0a18c31185a082c61f829b256226ca107c1d706760cf419f8abd158e083c54552b18876317c3208c6c950f067497749b38a4600fc4d9420f841e) (ReplayFast.packedGroup 6 0x134c00386c70f2a157c1e383c300221e646de8c8927f22fca644c0b719113416115814b0119322626983c700c2134464493f9196a0dac39787390e621a8435e86a52742018c65c804f24b632823ccd2ff18e91e563cc8c9d00c21e543cc8679032e199c0c29405191616bc5f780bd0b4e261605b89848f331e5436380071a0a0184a188ca50aae08bc28c91810f321b143bf8bf29a0b1e5468280069a234c4c9034d05a5ae018466e8d972862348c2ab822f0072326628c8c7ba3060daa3cac6c727463262363c00700c21b1c63d9431131600dc61287951a0a4f82643c04f0f7931ee00386c7190e01842ab9431131614748c080370a3a31ea643c0070d8e50c401b898b1a3e018428e85a70aea31ee3cd86ed233d2fee13681ff04b9262e11a82271a3d1b1e01b80610a3a001ca1884cf09a6157c1e383c300d6262c1138c7b1a220dac39c86c7190e050404380b717f5321e26784d30abe0f0c601c01f002203ba4c5c03700c21474601873906d6262a601c037190e01824c5c4cf000e134c2af83c300d60f1c01b80610a3a461c6ab80370a3a02244c5939522a1262e26684d307f60ff4531498589a2133c4c2497987b625ba207c519231d0f7e37286a5231d001e207897907be001c6e5940700c219e40cb866709a2061426785af017a0ec46018daf0b4e02dc4c2c97f1316101c4c24c0380de14649ec92d523390ec628c84cd09a2304c60a806f0aaa169c9ec87930f321cec36293c507624f741fc8bc3080e2f2a003c02d182600dc01680391b962fcc605802b00c219e40cb8667099a061433a84d30a5e08041ba85af180602f40038c0f072a306430585ef12ed372e6e5802d1849372e61287951b8201bc1ac80611b961cbc39c86c70dda4f8466a8041274a02fc065869f0386350a6e5cc251b8201843ca806f06b2064c33a8dcb22da492466a8041040207ec6ac82c71a0606fc9b2869f055202fc6a1939f051549263ca806f06b206f428e869f22a202fc37586c5274a010c1b58d929b971b8c9248795008208040fd8d591a0606fca0980bf01961ab46a186f31b95504e35f93a581de05040465249a7c233523cac4d109a601440278da724b6340a1efc97907be103c3ca92491aee08c49d1ccd50082077c6fb52498c8237da668c04f1ac11e56207879519a2370a3cac2350f2926064fb808313011e562aa8979081e018492483d100c2169c28c84d109a64b5c65c925b194214ec2b887950a954b5e0218da2a49314641ed93c50e8e37ce3528da49b4714bc8b54979881e0f7c4bc93f91b45372e15493649b47368c31e8dca9bb314ec2a54dcb8462190c6bc4c898a3a146c6444dbd807200b4605497987be25e42074da38c7a33626c6c5610441322665a8cdd1b2d321e28e93a48d5f1abc1b54c858a7614e463ccca124b632e24bcc63d12f24fe466c49798c7a0f2c030851d006e4544375873706d6365a208c1a50d160d2c8db9256881f0f7c0308c89081e1044642851b00720dac39786a107b64f1c5f7441180c20f6c1e58c990a3215542d393c50e761e4c2b8440f99120f7c0308c87081e25e46428411079632625f2c3950231104626984d124b631e45f7804f005a1b7464581bf00de0d644b885190aaa10443c5918e88231a7c208878297c702dca06440f881e32144bcc06117de00e428d84d309a2321c92d8c79009e4e8a207cbef00c219e40cb8667030a133c1e580bd193216bc05b85a713150f7e1ef840f193925c626884d30a7614e463c925b190d12265f18bc5095a27da207c3df032e13340c284cf09a612241e794071b8625e46c6840f072a02f45f28d9b182a0f6c05b896d12e612ac4b84be587be12241e78dc312f236342078da317c9103e3338675081e49226d1c197030a0e546d580bd18560dbe1ed80b706dd2f961ef84891b8612144bc8be51b1b501c3338675099e18146f18dd3090a10a45e0497989120f7c1e78dc3280e363426684d1099e378c6e9842912f136362f59407032e13342688185099e134c2418395017a374c6158dab090a4b5a6abc4d109a614ec29c8c2199d2496c6be4be58cce19d42078be3899e2f024d2c4d109a633dc92d8d9c92f312145de846f176d136e26884d31a0e496c6d5448987be37aa207c1130c0d0f8667d925b1b3d0f7e6c683cf280a0f4c1ef83e10912375c6e4840f09b6065c26684d1030a133c05e8c1d016e2624203898289b7375c0cb819309a206142358471017a307405b898705d2047a26cc377073d103e037835909a2134c26c840f17ca367a207c19709a2061426784d324b633ec05e8c1d037e013ca0c802d016e018c4bd86b5081e1a7a26cc197099a061405e8c2118391226a028197099a061426c8dc709ae122405e8c2118291226037819709a2061426984db07b6366c92d8cf3017a3054027802d016e018c24486b9095e1b0c04344db899a06140c684cf09a62ebc2578da313d1136624284870852136405b8c1889b3065c0c280bd091313342678dbd09622622243c485032e13340c284cf09a62e845de844787f202f44bd444585d2182a1f0c197099a06146d78db31b6e10a426b80bd1842304a1efc3d30a56010c1ba9405032e133426881850986134c1ca80bd1aae2f8c6d78db7182636644d280b70912121c6e5897d12da25e426c84db07be0f84222844723b5)) (q (ReplayFast.packedGroup 6 0x2c542ea80f519d611321d3c193030a11a49398007186d0dee26884cf01860304679940119bd0dbe01e803f1a3e328206ec0dd06de0dec1d382a30762501421d84331b9219046b343b1a80a360c6af84310c82361a1d3c37b06de00ec28e80dd00e20e9c6558c0a874f501401d851d086632ac60a437b86de00ec06e80db00e2012c26884cf09a648dc1b191cf084248946a380bf003e16c4285829b0786370c615851d037a0d5c02881d90dc61a8434f8783074e4f1a1b7c36f09e233621b7c37b280a330c1b78cf286f703742198cb519d20dbe0fe93a481cf14b49e940dd86ca036c0388197030a134c07384db078a38341b7940507964ff405e8c2b01ba30cc65f86cb19a90dbe06d8e0d078a19e4333836f17e62fa41e585af184a08d41d8436f81b638341e28365032e061406e8c33197e0dbc66140dd80a212a41ab804b037a147430692170d6a1af435b86a10f221b949e3837b0a96076423685d10d020a8c15080dd0be61a7c3d58761087a10243c183a71b8619046b244db8e82136c2188cc3182a1474018805100ca1ad435e86a10f224f1c6d283db1b9e0f1c6d744db999614744ba86bd0f22369426d474186ba134426784d3239e50142109225003e142c1e18cd91856351c6e1851d00620a6c1ed81d9278e1d0437540e780e213c4073856f27fa50140cb818503f62fdc67985a7017a261461b4975983a25c6017860c8dd316bc365c0b707b6169c4ba44f181b6341c0fe922a81cf065c0c2940501ce136c1e283cb18d630946e7836f1b81136e0cb8185183a37246f483c718c236dc1b7c0bd06dd039ea0280db032e06140c684d3095210c460a8dcf078e02f462c81631b5e0f6c05b814711e501c60738ced00e207ec36540e780e21b2c68f8c0f0dba4ed41ad84db0a5a13c4374800f008a475c07385050f621cc435289710b991ba603886cb1a3e136c29684f10dba4ed41ad8c0f005e1ba407387b10e721cc435e86a512e21734282939492e3012c2f592068dd3036c0c9818517ca0dd2278c6dd276a13c421989a501ce01146e546cb89a2134c63c407180e24e7a1efc32b0c91039e26884d3184101c660780310a3a13442698415134a01c407393b5086610c426d83df24b633a41ca852b0a6f4eec1c643df9afa367c1e283cb272636646d3823527d9039ea0284da80e301c41ef853680e3030c06080e7276a17140384537981e00c437443df85460a8426d8ce10a6e18fc0ff8d0307be303c018851d233e4e4a1efc51d00960f7a29bc4d109a6358a279c51d05424dfc0058cc089e310b467e441581b6104e0c2819308d20462073c4d1099e02fc06184272769012e29d8539181e039c29c853b0a66012c038841319da475c0078d310536136c0ef8c84882714ec29c804b00e2104c67080e703fa321414d939e8827039c1498295255d012e02584690326061408f85390a76136c0258d310a7614e4a1293b501864fec07385330b76104c1518c85005e4e4c0a280e503fa1b2c67686b72729104e29d8539284a4ed469880c3005e13c4279853309a2134c6a8925b23ae4e54672804900361ad49c9869f051a01b417d8cda809714e429d804b09b501c626884d327b1012e29c853b134a4e8c089897117c2355c0198bd90a6e13a427784c3280a4ed421980c306da1cbc39c87570da21af4209841501ca04a40348065033601340258071089d2f8607385390a762f8467084db0a5634c415086cd190934c629c853b273d2f86989853324d2039c29c853b09b6180c29585cd0b7634c414d92631909039e29c853b0a66039c4d28be11aae49a467681ff274549a626884d3072a0e2a931c1fd19d92f8629c853b282a2f842198cfd99fa136a5f0d4150a7214ec27484d109a62f8492d926319be509493493b497c3505401e84e9274614e429d836d0e721bb467681d903fa32125ecc4d109a62f8492d8bd8a82b14e429d80e7134a4e8c989c1130d8d4abe68f8c8481cf14e429d84db0a7214ec0738cfda80a4ed2073d31327f64e8c29c853b0a66303c67e8c851a3e07f4061802f19da039c9ca86b70d9533f629d8539181e14ac9fd846909d214cc01881d90dd61b3c35d8065272a002c67e86c700864aba6b1cd6324b633929fec6790cce16ba989cd5727f613a49fe8d1f26263212a09c73327ff1e5c2b853fd89d249a29fdc5390a76136c29c853b280a4ed4216939ea7b334c492d8cdea76b13442698cf324b6366a9d2c0db24554e8e915853b0a72036c9cfc00727254e568eb804900c9303e26884d3181e496c5fb4d5183fe33b2670c4d109a6354492d8ce0a727134426993fca71700c49c5537ba2da1ad2989c03f27694b5e68f92a3800e30ca6dec04f0a9a1bbc0f44c8589a2134c64244879a3e001c6198487000e36f46304487800e121c8c147758eea0a4c14e8d288eeb352c14b8d24890f1b1ca038525000e018402183c706ea315462c8487072a2fa4628803100a20f6c3ba93ff24ab1af43a1448798ba10a424352498062013c92a518f807e4dea8c1d3fb1899325633c866709a2134c5bc85af1929460661e943118a9372e1ca8374975719e43338baa9b7b4fec1e58c4c9ac3070428c93929a3f1b1c0038d1e9a47032c95192cc9a3f4b3428b852f03f6313461b8be91913013c3cccd610f191e566e084851b9d1b1e6178007899e) (ReplayFast.packedGroup 6 0x46dc3964d63a426018a6acc61323cd109e0688426811f07b4163408b83da33da001c08f0006022a532c3f914c9355e39b8cde84b309642d04d53a7e20daa0eac52103a91aae2d986aa992b132499e42858a220a12107c5df1929082e105820e9aa300dc9f34d0580da34126a7c623254105be237816e915f067c457427b8a4609ea1b7c4ad06dd34c601b919e881300ec2044d078a3649aa1b6c03906d9340e28c8da499ff0cdc9c347bb895e1eea3dcc4c50f7133862918ce0998308bc6604cfd864a49fa67dc03127c133de07d93f2988700fc6214cf38bbe4bca677c1cd276d0be625c82f899db12dc9474ceb83664ae23d8c3550f611cb6345872c99d3036c68f4ce5899e4582006c00d19fd338601f836a99bf146c3c64cdb8a4610ec13d4cc180da155c1094cab808232860af80ee992b144c288916700520e142324c85818e03ba63cc3b7014e0fba61ec5e726612dee5ca896507f22dea61bc133094530860c3817f02c5303e00d810126192fde2b183c297cb14fc1c74be18cf619cc268810508ca0f8e02b81988137026c2c683e297b32f647a882971e552f6615182991f712eae29d81e8974f42a414d8f7c93e342d414d8f90841f083c62549a5a5a20a324c2c4d3014606624bac1c706be151c8dd48af895a1372072c46f01c91e767148e43052e39823c5cab3012626423a0c271054913962cb8514896712cc1d9932709ca05f40c084a50cda45da39ec19f0d164c3a13dc03f04f513c6332866d0c89110e346860486df04a40fe42b7833e053a0fec19f02a1039634180d4816b01c40c2818d016a0394a0281fd18ba371c00380db01ba0adc0b180071bae051c33c8667099a134c4f889f313ca36cc1e385af07ee27d215bc6790cce134c1e283cb1b660dbc6ef41fd81ca501403886790cce134c0fe82b718b2372400383c5079603746d78dcf06df16bc1ed85a717490ade0388443056e036c2438baa856f01c405a844306ee134436380dd073e2e0a0fec07103fa10a422184cd09a2135c5dc41fda80a02d462c942b000d039605a81fd000e317415b81fd0d8e501c05a8071090e03941bb839d1a3e01c41ab84f11952330c1b784430b66031421591a689e3146c01f836b0e5e1ce439887570d7a1a949bb84f10c1a30545ff844326bd13c62368c9486df2fcc661842b0f610ade0388377016a03940fe8d1f0d8e121ca03800d0e960adc1ce86750cce182c28d84f1198e377c01f836f23b913c633c8667099a134c2d784f10bde13ce5d38b9a89e319e433385af09a235546ac84430b4e2e421d4c4ad12f507f606d80b52851039607294051b0503960728071016a361422180dd09a22e0c0388377072d039605a8d8500e2347c3638cb5280e360c221851d1b0a01c41bb84cd09a2302c1ce8031171e2e0c2389216816b039405a83a91b26121c05a80e50752364c0fe8cb50a3a50146c180dd018600ec626879d0c7e357a1d4c0e5016a0ea40038c4c875303940fe80b5196a14740388da50f221bb4006803b081207fc6a740b580e219e433384cd09a602d402884f101ba00bc1d4856f0a3216bc6d285a70f1e2e945e186bb07f2018a1d4c4f1016a07f406e80db00e200340cb8185031a02f439e83db09e60f140b183c718d60ea46f444f3997e13cc0ff8d528e7b012c26684d3278e2e8c4b686a1016e0ff43c58c330a3a152a278c007090e31ac00380b503fa13c2368c4810b9913c628c80711b4a1e2c3c886a10dda4f1c1ed8c3318aa00c48a89431045230f205ac0b5081b001c5f440b5a80a305406e840d184a4ff42d380b4881b0f2c1e38be9183a27c460940b5832e13340c284d3174a02d45e141fd83f60032072c0e503fa103428d87411a3e037401e80c30e7a0db439c86d1180e13c45f4474181ca07f420680710e82146c06e803d01860db439c86d10dda10246588c3309e30a7c2784741800e121c6198c4918d600fc11993de81cb07f4072874100e2146c019873d000e1b1c2438c3318d64e740ec9151052608a46208c3d0e870bec6b9473d806601c428d873c8e83146c5f48bf3000e00d420480dd25d5039620680710a36347c06e803d01860db439c86d10d7a18345f4864112ea051c07241fd881a146c0fe803f0e82311400380dd01860db43ce87391a961bb48cf863f1ab11d060fe803f0a36044c36380dd06da1ce437681d905461d045f4919f180e18fc612474183fa00fc28d807102261b1c39ec0dd0d9507f6038851b03fa30cc68f80dd007a2fa4365d40b06d907f60fe84da89e3051407444dba74a001a0fec0710a36001c01a80dd06da1ce435e81fd0c1a2fca0fec1fd00191036a028c59000e00d4038851b01ba0db439c86bd006a183460a4409854207621d8c68315590e9e1d38ca9054634a21d3c29b053232c21bdcba517860fe44bf436f9be61cc2006c3a719ee00343638d1f2689003603880dd001a33a428d836f06da1ce435e860d17ed00361d88cf306f6037403884cf09a62fdc017840919de0f6c0068ba10a32121468183cb19f510265fb80db032e06140c683c519f6058c61b80bd0753051c9e0400d80a20d5c02584d1099e134c1ed88af173e2e849e3840d0e861cf400683a909ed0ec606e80db074e01c40c984d10cea133c2698363080a473c1649225084248ac285801f05960f0c67783db173e)))) (q (q (q (ReplayFast.packedGroup 6 0x162c0b6824702e205d49b1416d8e061c0438c872105ee05b493e40b5816a0182a3dc1b308fe1a5c2bc5385a70a074aa33c35f28f5275625884ab13a9515625884ab13fd05be255816e84b3159412c53fd8a46519a9a4c56f28a9498e34093fc981f177c607477380621dca698c5211a61391e30c926299e7179c7234b93820233ca17cc62105f12e2e195934897072e0c5c58b9b08d62e4aa45d39f25d151ee29f8514a0d708d47d14fa78d06137267ac03719e92e3e74c906a97172e0c2388b8e97072e1c5c5846f17053b2e7658235045e3e9a765cecb04523a8274cce9928f5516680294591e313a6611b822d04663a62a3dd47b1d3e08a4764547b846a51eaa44c5a728a1521e1fb88a8a46b48d45014b5f96c2274c2568b5ea90b48241e75483a9063ecc1158eaca90708c41128ed6a31f148c8c754799d2e08ac7ca5131a26210cc7c85461a8c23cca94ed29d28f109662a08258a903296c52c83f714a151fe28e8051234951f67e38ee9044e416aa3dc22f046e3e92a2dd47b28b54a7694e8fab045e3a92a3dc22f046a387aa3cd0791e22089c7fe539180e64e42a3bc42d086e44baa3ac231044a3abaa39cef11fa2089c8324dfd844a37f2a38c22b1c3d51be0368147010d22c646688b107ee2322a36ca6f14da0fdc52f546b88563fda8f5c0c323d551a628e9142a8cf147c28d9004a8cb147429085232239116e22d84a6a8c7435421990dc9cf3387473884331cf151862198ff6a8bf0fdc5ab4b8f88da2e3a974d2e90905517601281cb1fb604fa2d4c19d0b51516e6fe82291bf5516611390809c77382471d8e2ca53b08a494e51a5806246940ec528b87ca46e289dd163023d36963c680331b4944ce890913b085644ca75cc051009e3ae281cc051009e40e22e2c2352515035e2e280d699eb01b41138cf4a8ab147c0904b2da8aa273c520831f1659515e23c91bca8ab51541928319146951564ce83171391514e08b811d01fa120aa28cef5046a3f52835cef720d6089c7eb544f8cf619e4068c0d1084128ae2e88a2aa89b081c96742b7825212b415b544596a251145a9540d8a465032a25c51d1bad5126344834aa77717449dd46af8a461abaa23c1c7038a080aa22c3f716991e869488cec8b531a242d487a124f9375e1138dd682733f6c09c8ff4a88705fc0c780bca8831744224543f94b60c944f1439986be0d741cc543d88ea15e28b0c53f22c150ee3868740a873061c0c7807f22c50bd60b982f4a86f12f41eb543587f22d3291cd1af1299014e02981eaa40f48e428a4ba7a40e2e9aa19d35f19fe17329e8d3d101a94fce7ac908705363f029a3c4b11ea1499633d867927e649940fc531d88f24c7206bc0d7084924f625a8644924f249c49e895c924f4d1c16982d1124d4d1e9a3893aa85b0e2402f45f7833a17daa15c5d1128117de19185f6a8530e0402f526b8cda19cc935541d8a12143c2d054198b9a1912a0bc53f072550562dd828aa817028c1f753fd8d061a145b845f78d0a17da9fdc031234a074a9f9c059270d2c8e2e885d316454fbe060869ea7cf12b42588b84a78312bc5b6438b8a7e0e2a67fc4f927811c4e67f8712a7bf0a6484953d9a65209c45994b1385a62c4a9d2c0cb27494f0627d85a0a777174c59053a5a74a43fa9dbc51f0f7d4ed60ce832326ee4bb40a653a58a220a2a9c3c67b0cda19e43329386a32719ec33c937f251e464a9d1c00f002202ba17ec0d305fa0a1a9cfc057071d4e762b2821ea72b09c4994539387360e8423c8392a71301e40cc532f88f24cba9c3d22303f147fe3bd840523fd451623780f522890b2607882c89ab313146ac88aea28b12b40949144a6ff159410e46d7824e03843a086d702991cb69e8872ca6fb0c8c9a1474f8e9e1ca28c5c0fb05ba462a9bbc19d06460d1a20bc4170b8d3d461698f50a6bf141428585a0a67b13042c184f0933326644ca8319142926661918315133104e609c821ea663057c32251e9824e0c748f45243838e072c16145f5a48617d23c4c76d0f114c4e01891a519f513962cd84e4a61f1724322530d83de017a979c2e90cca19cc240860a948f11bc52352eb86c60d7c22f52b983960d8c2e28514906320bc41885148bf316e42e645f58bf2194c2fa52af8266058a950c19f11dd4a5625b84a4a39f11948e7845ea51f01d410f526b894e061c233526389764a5292ac2fb0439041e08382c8837306e487d524d81ea1132912c6430f3d24261fe83f7121127c64f89006a40f01449be91e7a4aa018a0aac1551c5d473e0808424a36f018c351c6b70d45469e0cf831f24993fb6252849f026e48625d3cba71fd9467e92d839a856b1c4415a4d63864e276265dc0511ac632ea8c3c031271145861be85a09ea30c8c6b24135827a04d42124e47820e0b1a2f8c7a70be1386e01880371c111abe01f86ae800b1e4c3cd86f50dda00148a84df38a7a4fba6ccc0d31b31375e01b91872751000e01b91870005373e70d829b1c8d055670e829b1c91054e0a9816d02a91b6e09380e10db52b9e57389391b970fe457d493d927a0b3c4954dc1896e19126d7c13d062136968e580688ddf14ec9ea86ef0a952d6e5ad83f916e117de1a393d10bed367e5b18d651785366617e828c8daf1c3436b4d7d8d6a018a518cd7d14620b345274d7d859e0b4c5124d65a4ae) (ReplayFast.packedGroup 6 0xe0c310865d0e891d4623c91f68cbb19742bc84c9098a132c1d58ba908a20eb41b983a08cbb132c26283ab0966131c5d788bf117613245d48579075a0e0c31083850cba1d4422883a08ea30eac26584c7098a2ebc2648ba9117622fc2598579075a0e0c3108745896e128a32ec65d09460f14253465d883200a425b83ba827704eca784579899613141d58b7d098a0eac26584c9175210042bc85b5265d15e626283ab099612cc2648ba9080215e407e80690b9915e626484c5099611e45d442f98756132c26384c5175e12e420083ab0996131c2628baf09922ea4259857902660be41ba804309c10be645d8bed117e0be492785148af310041d584cb098e13145d784b3117e22ec2648ba909860f5c2bc8b3d0c460cec5f682f90a2a178c31f86310cfa48146a745798992131426583ab175222ec20084c7175e2fb425988bf05f214542f181330cba130c31f8167030606ac5ac86310c32160c33e8bb114c648140b68aaa89c3069c0b144b38802149429583d70756132c26384c5096e2eba1d6c3ab099613145be43ab87560eb42008633264d0eb61d58691098a131c1d58b95098e13142648bc90cc64c720dbc1b709c10eae20084c5075612cc2bc83ad0b721d145c294e08e8b12cc1d584c7098a2ef420083ad0b722e342bc84b307561d4407e87448ea316d42dd84c3098a4f448d6939b17b62f745a082ed0c822f7a1d6c57909660eac2628c6f192e1d4446483ad09ca0ecca6c43ad875a31ba3a8c57909660eac20084c50ea214ac97c8b868ea315e46378c9709660eac26184c511921d4264bc36306c20d7c935475189ca53d4a7786210a2a0efc8bb81950ea219f2637c4b3075653725c6c4b30756131c2628bbd0af212cc1d584c507664c645c2c37d170d15e625983ab29b512ce2bc83ab098e13242598bb68af311d42bc817f03024a0c1d584c709662e12250c4b515d10eae25084b309420eac91f84c709922e325f6c5b70b7230da32bc3b307a1128626384c509920eac5e48401096e131c26284c9179218641d98fed0b7212820bbc1770cae0b2c9da80b717d931a609e8623061930a617381b106a50ffe2ed847723910eae26284c708020eac1ff8c29172a0df40c0847929d64c8493d4c2987560604a1e47518cd61164a7643ff8756062467643ab87fe2cc41d583ff0ea211441f284b709411d461d983ee8e8f14ac1ba80150a290ffe1d58479075611d41ff47338b360e1c1f943ff898e13145ca43ab88020ffc3a386730756116e2dc91f6875719cc97585970802473c1be83e5075614ac1ba801528cd0eae2c98401098e1ccc272852d0a4a116c1d58c6f172d1d1e1ff84c7098a0fcc1be94e317291cce26384c529c6235222dcd911bba10e42158c97244e37321ffcb3107fe0eb61d983ac87ff100496f85b90ce64bac2cb859b08b614521d6c4010a5614b41d683ab1b020ffc6c543ab8e8e0eac6dd8cbd0b4e1cca3a3c73b0e5e1d1c3a88c2919c2333a1d6c4010a4a14ac28b8dbf1b220eb463452df8ce64b7ca75445b8cda53dc0c383b308b60fbaa7bc673098a472425988a4a9eb1414284838729dd53ce1be931d0ce60fb2a78c137005153be27283ed07e60efc0c784650a294b7e33683e525be118aa76c18907ce129aa75c46108be063c33983f2a9d306cc27354e78d22538aa72c37f0b360fcaa71c1b30af153861f683ef0ce6063c23353238cd61984303531987da0fbc33693188943127c250866d2645537e9ab9198a55704f495554dd898e13145de54db899213145dc54d987da45dc228838703121884253526ba4d60fb2310c61d0c421452a6bc59322ed028e05183f2a9ab010c1ba47458ce60f9423343ff8b4e0ffa1d6c039075a1d141b554d38b5619f2786c6911e190ffe26584c507560ffca68c7510e8d533e34a85aea99b1a542ed8604a9931bac35d800098df169c6c54c2989961314a6443ad8996131c1d64755816e5312200cc2908021d5435e8c6f00010eae26584c70aaa0eaa200c4cb098a31bc20054cb805e0a3a1d6c06f075953262d383fea40f0d741b8920698df02dc63747338996131439954c78bde154213dc42f04f5531601680629b4701146d151e38b26478c9a954c387fa0fec57254c1a6fe4e648bb54bf8b92172c27254bd867a177433e54b780ba52daa5dc1b309c152e62ed8606a29345240fc54b78a8e0e3a232c5e308c94ce61819338a96b4b4414454b38b8216f433e47538bbe19f42e084668e6733841ff87530e654f462db85b50cf90d2e0d0868527a20d2aa58c61b062152be36a8723068552b62ec85d70a29497634a925d0bae172430354ab85c24a5aa54c5dd011511ce239837d073d529e1369491815a167ca4854a58d1a1912a51c37d26e91076321816280d3176c2324067883a129a000c0690002019aa50c55f0785527e2a1867ca83313ec2859418a93b47d40b1549b87a60f3ca4cc52706e914be29783748d2f339430c92e50c89138e34b847f09c5525e07680eb067e02940cc812f2535506630b9418a92b071c12e549395be24b41fd8ad8a9230fc4904825ca91f015c1c6548d85ba45629b1c1a1069144c607d8116897f22741fd87de8177068425f80ba85670acc1f64823a262447a17ac823104a00a2159c39100ae45da0b8c7250e421c4438b82f5056505b618b82070d12)) (q (ReplayFast.packedGroup 6 0xee2673c1a7255d197627a8f3305323efa24dc67d0936197266dc6370c5619f2667c2d9248901ee03d83c298130d7c1c18da91811332e2ad855d0cf933161fe88f6997b0a748834cb38d1a182a532c91314ca2a02653cfdd1fe610cc7954c978b721092648c6730cca182a1e0c0a707813236a3293fd1fc614647f04c838b92172c28a4c6f8dca13b49d342db8d320b6a630c6932719316e3a28f12989715a41864c2980720daa60ec0090425305e66e86089813176c2314bf59e5e0a647dd441b86be0e0c0808463083614525f6c03917bf146c29d8d5287830f048bb4bdd8b26505a5edc0fd0bb611ec2314bc987ee2b3a5c6c4c107ad041e2f38106970b344466f4817902e3f9259ec1b1226128268768a091dd52ade29d8ca68f07151c0ff918503f11aae03e856b043d1976a59842489eb13d414d82a3213d13d67ba82971ead124e240811c883b10c422642ed836603ec16e811e84f71774a554277863249fa10ac6991851079e91c918483b71a4c196935a837f086c05394c0811b316c0df8ddb011a33140f38037046a076c68a806d24ce023466281bf1a62376a0edc1bf1bb602346628235006e14840ed81e706760cfc9cc8db100de4b620dfc1bf042a35a20f3c1bf1ad20cec19c8ab683b70cec19f85570aaa34549cc8db0837f060c0c58313037e32340b081db028a316a0edc1db06760ce44da89b7062e4f5a0edcde1037e323414c8dd11a7102360468da304e506fe0468273037e368c66241bf86760cf49998d39011a09cc0df8dd507960f146ed8c5b1b6214845c641bf89520cec19e93331a720a5c1898183031606fc0b393d6837f08cc11281e71bb5023604681bf1a7102360468ddb03b609ec6b48c9f1a2a0bb413b427b8676060c0c58339083a0cba13bc1db191a316c19d8183031635a40b0865c83b702346ed93f9011a376c0ed82158c7e37820edcde1198a06fc69c803f0a4602346ed8d6918b609dc0f382970462076c371870b0dea01b417682150d5647c427a8dc51b6209fc2dc8493017e109213bcdd5198a06fc69c82971bc200fc2918671031608c40ed827b19b61bac6e28c8d0d8a4c8468284a5273634520f3cc9f1a2906fe6e88de0811b0cec19e8de1011a339c69c408d811a345462d8191198a01b411780390aae147c1aa81d7167a1bd49018cc1251a06fc13b82750f06079c34f4b3d8f2615da0c8c1910306080408f408d967a2e146b4833f06764e646d88de10a3e023462d8b8d19ba33125c6c555052e4a32046cb851ad20cfc19d93991b623234060835503ae06fc62d823700de051404686bf0d3e013c60b4b85867e0cec9cc8de10ade0d9432083d496fb142c2124b3d8066305a555c271210d2a5e26892d29527031c077810b24d91d7626e843f0eba1de2548c31924fe049c9ae4a238d06451250ac61b23c12826117905c940f04cc25d816692e7086c03a938885b70b6c2ee860a8e37148438d420b841630c2433ceab044a3b5240fc3cf29420f5a40dd2eb08c6066406690fe902f429414d8f7a8edb147c28d91428ecb146c803474588563c2a38dc037046a537a329c1c9292915e676590711fc6089c77f42738af232cc1398653189635b401b876519064eb40eb833d05361c6c3a28a128ecb15e46598c4b006e35b4329827303ae06fc19d833d266634ac38d87451036284c13a8d891812013c8c493648e8b06fc13c827103c6205c9c2471b867a0cfc503827114111a9e0c88183023d09ce2bc827302861c6c6418cb30676285414d93ac84e71a9c2bc8cb303ae06fc19d833d067e194c505881f03c6312c6b680372666285469582730d3e1b8c69791508e3715e465982351af6327c6c746a7867a0cec51186538ca635742bc8cb31b2a312c31f82351b1d194e2bc8cb3046608946c78c9f1a1d15e60eb8d890a76194c69582011a9a0aa4604804f03d61bcc2bc81bf067a312c9e48d6d0e361a9c3568359103635fc103939b1a1d1a9e32986a71a551c6e6258d6d2792075c6c4853b0ca634ac1008d4d0552302402781eb0de606fc19d833d10ce1ab4353c0c1190633746ca465d853205144da45798402075c338833b0cd20cf419f83391a9a15e43298d2b05522a4c50483171aba338c9fc8cdd26620cba329cdd11b2915e66a681d703220cec0c1833d067e2a441548d2b152e045a297c52117ea34c2061c0c31996132e6748201245507060e0806d0d3d1326022852e818730740618dea896702dc6eb43e1a62e1e32061c0c309a2134c027805107c1030e630866f031a12cc6db94311a2e01b42658d87280a37241ad84c9017e030c0628579192112ce630835900de132406184b28af334f40218d7301de0cac18744c9806e13240de86a70d86466a265c6af099313246f4823518c113266f58c61046218fc6b744b3800e3182061c0c3018234f4a128dc8883350ec38d4401895e4c6a1d6c6530ca2101c226849107571db43b242f9867e167433e417795fe132c26283ab075a13245d4840108ee176c2638baf05f247dc20c81770742010c0774177898a132c1d584011746132426284cb07562ea407e83ad08ee0be44f48119023a2b940d881af01c22d640bb89728803132426284cb07562ea41d684b3080215e40c385cd0b7216d423c84628af3132c26283ab0966131c5d788bf117613245d48579075a) (ReplayFast.packedGroup 6 0x11ac429884901ca533244fc5830d1e227c99e85ae90874ad4425884f10ea210c136486d90ea20fc0d2819d10964ad43fe483b90ea20ec9dc81cb0a1e04e443a883f10da22ac95a884b04d222ac427884387ee48bc42148ab907621d49dc48a3844e38da41dc8390392204c0e28b8e9073204c43a883f064220e2072c839038a071c44f80e510a61d06174820281cb21d441f81cb038e0b4c1a387250e1a1e9c0728849020e49ec41d80db0e81227e28985010da121d60e581c710ea333c41d48759072227c10a8875107a09c40e581c50392204c4518fbf1f4218fc7de88a7845e3a6a451c8130396072445388a30c7e41441138ede914f204c0e581c9045208d476248a38396072482782271db9227e44f8875107a072c0e281c910a60b8c41c8271059e424c843904b1f6a18fc84882291025227e43a883d10720c6c4094875839607241948309061605f433092f08a0f04f4283486d907a1ff418c83412512212c438884f0b0621b4409487187ee474c421486d838a07241978b8e90a3166412e484d802e06bc07690ff0179211619691e0906b114494948258bf617fc33e481189da504a406c43b0866436a404c32b02c9201629d851d0a991fe657783fd12611fd62ec85488fdb10d421491128b1b067c0ce819b12b1141e0e581c90c460c421ccc20704e2412a1afc5d50a0d0d7625891e8802f0d742c6835f0732005c23f88a704d222fc455458d86ba16323f4d35923611f9ea2d8e3a8fc719b432447df8bba0b1a3edc6d302991e26169834a8f0306c416c87808f0f06c43c0c69306520d4a1afc35d0f0e1634402835f04d222aa1afc82507321fe462d88a706be228c45787810e5633f46c047878b1a35ec6bf458d98b61f7c45345118ba60b442f9450d8cd6192227fc051236d0d7e3ed835e88171a8c03243638ba21e243db435f98b60d7a1b0d47528f10d7e6b687f906be0d841b18d4d09fe233c47088d902de12ac469894d10ea1434288840b10a21634a7088c28a230e641688d65062e20d2286c35f06c605bc469894d10ea174c199839906c2356440894e11afd13fe27f88d707ee22dc6bd83fd0fd913fe6a683330ff20d7c1b184c70c261f8c45a88cb113e1e1c32f871f0e0e13fc2888871129a2344203850c8a23131c6a6889f0ff222d43c3876911960e6428388d11a7a229a286c4011afe2032283c407249913fe28884ff0a1a141c6978d7b109a1fd48ef820710611f8e3fc839907fa1f8c6bd87e70b12162c459884502de12ac205886d05a210423f3cd4d07fa1f8c1fb87e686bb0d741af839a8fcf35ec19987f9073222cc0b7886d0ba635646bf88088fc71fe41af836106c61f9c0b787e907ee53843f147f998b623946b688e707fa1fe41fb8d7b1189316e25e835d06c20f3a44ed16b04051f7e3ef83f907fa227469588aa915f1a0c457472d8e5a035245ac35f06c617442e98d5c90db0d7c1b1886d129a22d245fc35f06c20fdca05889c915b435421590dc90f70ba42494399873211a41ae835f10f60e5c453487b90f611ac62d489f8b12162c45f8d2f10990e662348399113d22861948214913f21ec44f846d28f622b243dc46910f611a41cc88a098b7227c234839897b33f2482e82271dd5222e0ce8129029d0db6291836c90f70d7c1b18cf090d3020c543485d846a3f42354cc5b1df514f62ee82c2897f06f401b806f25850bd61518f88804f00c4011c5210d5100766688cde802f0e64013801d00460d7400b835f10ba14f425f91111cd63f74018886905ea074416e90cd11160b4c90b911490d30d7442e8511004e21a414590a1053609c47bb8d9510f512fe1cc853d10ba1444013835d06c20d8c25f8fef1fe63384434828b1f7209c4451887b090a3fe45ec8fd11b0e329c44f4d87804e005c6504bd99b2a2f62670c3990a7a0d7c25f8fe71b22363c42e8ce111160b4c6c38ffa91170e64205888b04ce09946d487de99c314f416e8fc2897f0e6425f82690fbe34ac44e83f929d2229a25fc399115633846978261097d33861cc853d1b1e36446708da923161f7a6d4c0b1236609b2670c511004e0d7c1458da9214e183435e873919c136a6434885d06c20d8c14b829b04e2228c6d48f891efe3dbc7c184850c823e1a6d4c86910ba09c443d8511004e0a2c6cac027002e2e2c0774d9187322174288802706c20d8c73b8e731b2221a4145879d1c8609c473e88a3090a190473d4d919c52364416e8e509b230d8c73b839910ba1444013835f0526390c145828d129a0bac45088a3080e227a6c7c033007e38a229ec4ff002e45aa029c53d00a5362e3038d898cd6191a6c3c51b242d3606132888a9aff1f6c011835d0982207a6b7c4ab0f71222e00e888b1ade35ec1ae850727251f6e25b87da9af70d7c1b0940a9adf102c1368d6d86ba0d842c183d09a570d7c1b08d2a881709842054d69865a0852451c36106c621ec95588a29abb21c44a688d09a9f400c14d90b09a9b3534472868711cd3536340868311c122660d5832d2435102e12f840a911f380c6fe8dfa8fb70d841b193e48817098c3ed8d2f111e0fec44c40f381e6102c2264d3d86be0d8c69cc0fd08f21182271c1b309c534be2cf835f06c202b41fa4d2b8b260fb2327c0ad0c9d345e131821e9a2b1cd48d780d322f134462e0841e9a1f0b849814d05834e))) (q (q (ReplayFast.packedGroup 6 0x1ffc0e48fdb100205b40a781bb036a03920ddc1cb038a072482686ad1f4906d610387fa829f009400a80ee812f06d40e581c91fb6039411f81c5029e025c3e78319113d025e9448096829f0d0413281b5039607247ed80e50f9e053c3eb41b5812e4b8c0b681cb03923f6c0e281bb036a22bc40e41b5837609040da816d012e090c09484c701ca066c04981cb03923f6c19b826b0d6205ec10887210e121c7440c9363068646c432a82a90f4509ae0e581c701e209ac40c82c105960d0c39486d910524df440a426b81ea20ac0d9847509cd09060da80970d22090412184a11059090e0cd80e5012607140e480831d324d32120c691039607247ed84a1110108460728093066e072c0e386b102f61c8438493630686195434282cb048e14f41a9888684131a4496241bb81ca02c417b41b58162072c0e48fdb10ee0394410814f840e1f62083c2971e6902669a791c30491025e0b681bb105e13143fd819f039607247ed881d024e025c0728337038a071c04c8f971f6e090c120810710661a1c156881905ae0822083c1cb03923f6c40e81c51f6e0bbc07281c71f2e09041218107103209e426280e5066e072c0e3868b269e1ca4390817b05921e12083c0e50482090c2628337056d02660dd882f0ff6067c0e581c91fb62074093809701ca00840e3810704224054177809904d606d4419858b108640ac0a787090492024425b945d105a075c2898025038e20a42129027080e1c54415414f8e3e1b643be8687033e072c0e48fdb103a049c0e3902b029e137425b8829105a10b420040998ff62084072934f0e421c0439486d90162067c0e581c91fb620740e382691066162c12480991c661fdc9fd4211816213140e581c91fb62074072833704860904108881903c60994410868b055a38f4989909a8423039412082650413072c0e384c501ca0cdc410934f0e5205ec07882dd0581041e0dd882f0ff6067c0e581c91fb62074093809701ca084413b85a30412041c76c85830a5e4272083c0e504861f3c04984c5066e0bbc0838819056f0ab4345827984ce2082083c4c501ca0cdc0e581c7020e20ac13388210d164d3c4298721109e20da104c5a3038e3ad42c1852f205d06ee04b81cb03923f6c07281c5040e220c0b681bb044e08243eb8b8f0b060ff4442420984d2072c0e48fdb1002072c0e48fdb04f2072c0e48fdb110a4d3c39483f70db221f41b787a1110106ee0b680e5040e08240dd427984ca21da0ddc1cb038a3edc0e38f9703923f6c40087c503762e3c74f8849010602142c1888504ca21dc9a7872907ee1b6443e92911c4a33b402794c511021ad49f782b682db072c0e48fdb1075025e0b6809704ca099c13bc7cf105e0ff4419416d812e20bc0b68097039607247ed80e509ee09a441087c30ff620cc3fe8a910b1609e413b44f7839607247ed80e510421fec3e787fd024e024c9a792790e410bde11f826c82db025c0e581c91fb6207204bc1cb03923f6c0728513004a07140dd81c702da1f1444182f710ee1ff4455934f201a41347d280b10e421c04967887d04d222142c582470132025c43c8e370062018c35a86a10d3e25bc062906120c60df490c42f7839607247ed82650fae0ff4133888482db22cc13284f7063e22cc072826905ee22543e588dd19fa162c0b682798e4218443078701048e026404b827885ef072418f8269038a2e3c17b88970dbe224c3d083f711191b7e0e484ad20ce18f483642f783920c7c7648081024e03949a793610e421c0438b82f70cb61844307824701321b7c3d087c904f11b7e072934f0e421c041238099259e1f1c13c46ad85363d0a27bc8b3039607247ed880b107607240728269101e071c806858b0f8209944018e37269e05b402787210c22183c13c8701012e091a13cc1c9038a3e940e5904d038e40340dd90691c6e14ec28e80310dbe13dc35686f104f24cea459c1cb03923f6c45587d910161f341fe880f107607140e488af8b062e3a3ecc1cb03920c7c8268ec901061f6416b87d504e21f4a455c1cb03923f6c072823f038a0d043fe889fa7722e3a43ac8950fb20fe444648719fa6089c779486d862a21b2158c2b102f521b61668aaa90a7072c0e382df0a791d263a493908593173c164484f8ba21e12425c03918ed0d4e103883685af072c0e382d705860b04331817f06a5212640080830fad211e0d8921a907720ec423881d064e2002423c31b063a1fea41dc81510ae0c7c3ff47f786ba20a21ffcf31052a3ef2157c1c5038e1d02072c0e5055e098441d83ff07f2098c3fb43ff87fe098c46042af95fe039413188dd04c220ea156c2ef055a0abc8ed4843896220a2420d4b1065d20fe3479306907b09c40b8483b95fe03941ff883b1027204c3f8483b95fe03941ff883987fa0fec45d43198fb21f5c18c87cc90270fdc3f047fd8ffa1fec18c881c8ffb0c5c19288008ca70684a2443ff815a167c32943ab87561eda072c84101ca1ff44098875107e0ffc57e884b24a6211a1ffc3ff15fe212c427887510e209b21ffc4690d36212c1ff884708e211ac42994cd10910ffe34d884b0b061a3c072883b10ea008432083d3108e11c42358853109216bc07e83ff065e141c5fb40e590da20e44098875107e072c0e281c9171620f40d392b510961a2c42185831082211c44f929d08e2) (ReplayFast.packedGroup 6 0x1f844f987e998aa051c00347e18b061f843f2c4ad0ba91f862c1817109a61f3e4fa83f713c912160b884cd099e2bbc57684ad137905c62548185031a05c40b1444795de2b841fc8930868f13342688b8282e305c46748347280e036c3e78485099e134c5d08197030a111a3e7d40701b6001c62c842918ba31c43cac0b5022608321a3c4cd068e036ca0384cf177a05c4242c485000e1f8425480070f9e0f1c62a4347a80e0d1c06d8171099a133c1958ce9000e31642148c5d18e218fc0898485188a2bdc06d8ce9000e30cc63882931ae63102396c007188905c60b884a9030a06340b1417182e2036ca038795000e31620b8c171068e133c2558a1d0fca1cb41968a488fcb13442678a728e5b05c4235868b09560d1c18984cf0fca29fc169872c8fcb133c2698a610cf20fdc53e8583299d05c62678a6b068e0c4c1968a4509a229a450d84cd14da1a2c1958a370c2606940b88a29032619d43f282c504de1fa23f2c4d114d2286c3458613034a05c416e8a288faf09ec5e24795899a13442678a7514f6101c53645d5899e134c6f38ba0868f0634254818502cd05c62ea82cd04e205c41a34485890a1e54a18898b19aa08bc65247958f2a08d43eb448598d630cc62c8229090a46023f0c48518b11f766199409185d1f5e65f848519851f566d984851b8d1f4e02780708f9f06140c681632306036c00347cd993a351c14d8cd88f6b013c02880708e3b11c4920436186c2403475a82271f2d141e2ea924c88c316b4a6942f39e3a089c84242ab8afe16143d041bb87f20fec5e141018faa0404230417b827a188c9fb830d0d5646ac95540f187f6372a00ac0150fa6005417980e5066e025c0e581c70392024c40a850710b20ca419681bb10ae1ffc093819b01061c747628c3b069a05ec76380f105560b0442a45078a0e1a2498588648a0f0d0440a80970626072c0e493630e521c8436c87170f6a1ffc19780830a0e52c4430812302fa0dbc434886309524ada3dac81501ca025c195885726e249c4430471d81ca081c04b83130e121c743cfc2470cb64aea00ac0150d1e4acc17942b185621ed234ec6191b8119461179008802b00541659446802b039411f809707c6005227bd38b19f5005600a84f701ca08fc0e5909304da072c0e39245012e20641388329103913de00a80e5047e025c0e281c904da0d345ec43e3869a09b200ac0970ca2039411f84f70c8209b404b8025002a0cb43cf80ef10f60f8a328c4f705e6025c34a863f239913de28985010b990f8e45487dd07fa2292179c7cd05e60f8c27b865104ce21d2328c69b0372222227bc8c11152225c1fc930511b90bce3e683e305e6230445483f915fa2372179c7cf035a1f340728093012e0c4c19582f3104e22ec43e934f040e1c843809277107d0bce3e780970f9a1a7419581ad01ca068418985130a02143c28483f91062220c1038809259e1944342870304761c6442982f304e213da3e7c3410d3a1f3404b81cb03920cbca58817d0f9e201c1fc90fb10151f3e0e481cb0682025c19794b102fa048c010850f0a0e0f0c012801521f6160c1e984a90c8203bc3e7882f1192020c0708e948f9f025c18983f90d1621a4413469d8f9a0f8c04b81cb03921a74432885f07f2218c0d6832f21f605f4a58469d8f9a0f8c34e826711811a761fc869d04ce237234ec2670d3a48fc45447cd8fca1f8404b80e515fe1fc43f58329065a1f3c3e987d70f9a081c1ae8cf9259d1fae3f08aff0fe221d43f5880f10061f5a407c1a50d161f3c404c0970626039410393510691200e04b81cb004a072400a832b296205f40c380ef02311fae57f88750fe21f7404b83130a260094234847924321fac25592328fd7025c18987eb19ca49443e643e395fe20e4409405b80b60f8a400c7c302c51ff633092f48ff704c440441a98352058a3fbc1a7245a058220cc41926691f6605580288fab117c61e85df05151f2e0f394b719e51f2633986650c0d1546075884c8a9f1544274854e8f8f14fca4f4223a2da2eac34f823f04451f168ba8df287570eac1af4017802e320a3a3c0170e8d188600b86208277005c09d47c3802e4b9a3e0c01724b91e8600b94ac8f07005ca4b4765802e52fa39ec01722751bc600b943889cb005c27246df802e43fa36bc01725351ac600b92048d5b005c923465d802e47620b5c01702d5195600b91ba8c23005c8b2460f802e458a2fbc01722cd00a600b80288a2b005c28a435586aa30a401c92308b2f226ca4388a48a7b08a411a8eae89ef21bc3ea83f910d5139e74b822f1f291376256873c898b40441138ec0894321bc43583f710e51096251881e86d300e41b4416d82da21fa1aec19f06b91006189865c878301743c140a981524c3215bc24f056d0016114800484ef144c13b42ed88fa0bb21a9c61925290c66291876485ef0b6459e42ef8a3a1022033c13700cd0b5e2cb83c0814b005c11f80e501490b2616786d6856f15948c942ad85a617da142c1cb27490016290800484f30cd464a42778bc20a12135c54124c9090e2c19436848302aca144211833a4df20ddc0e510ae081c40a41b589820f4a0b6c0e5118e22444649361105104ae095932c812f039411f816d036a09b49b48096836b1a3c2c1809709824bda0b6c09709824a4493a414f84d220ca04bc0970396)) (q (ReplayFast.packedGroup 6 0x4b2c3c8803f0dda302c2658bf3000e01c406183cb17d2466461244458b6609fa158c2b1081b001c49d840d000e1334268841588e211b4579440d800e133426883a795de11bc57543479b8631c438d8df6856317ac0038193030a0184025828f24e64b5a147c0312595088e0c981850e5a036c08b40f1816e51fa073c00700c202d4073877281bb14142e6400d80d6087a003c0dd040203741588113082a001c03880c304460f146e18c71001a03c40cb818509a60e9c05e8c648447001c64e803b001a088c1a392370a461b2c1d3400d8562088c00384d109a61054206925b001a0e9c2098347246e0a3a209c4d109a6104a20ac00719b1104e934839509f214da206c0071b550e9e0038c2a868f001c6cb42b18326061408c80db000e122a147c031051e2ed2003c4c3000d0a3e8e5828e831b08d435740e7a3460a3a003c18d000e301c5f982a30819001e1588347016a018406e841301ce001c363811318b9039e1a3818d0446037407382a31ace35ac30184850a560a3c1d38d5e882701841a387b5031a088c06e80e71952330c96b8cc7005e180c98f852b00ca32d41d3c6bd08661ce43d842b18562105496b42b180c20d1c20980db0562121c3da80dd01ce0b743a584f70466350a1a3c18d19b20d1c6bc435b88560d9a1a3c2a309150a3e018828e84471014a02940701e1063610080dd81ba06346ad41c3819632820c6c0dd01ce349403880c3032619d405a81e1058e1d2c0c68641068d063606e80e71a4a16ec33a8193016a0784163828b0026077a073c0e705320a5c96b40e784de070c06e866f032606140c6844501b603042468d4b074e0c346bc94051ace301c2d9802f00c202d408c8c07009e012c03880c3280a359c1ad80e70c7a142c6bb80650d6a35841118d0c891b123406e8d5b098701c432080c2891b111406d826f00e2030c10086410f991116158800700e2030c3208c708563001c62440dd8562018468f848d016a03746d18d971a0e1ce435e8445185512361588d1f052a33a426884cf091a351ca008da3246e365c9078c2a891b0ac468f8295053e14b403081e1059612142f5848d0096368c6968b8517fd1236296867503260b1c2dd828b002645aa242c071018619042e685bb1a510ac62428cd9090a123415880cb053a35e403880c302be190c0778df718e2010c11a86af1b2d0ac61588d46890b02d424282cb068e01c40618641091b33641508c9c890b0b2c33a819303c20b1c24280db0917001c638448981b64a8a242c2cb00e2030c3a586410eea32a41488cb0888b00bc03289710fa50f761148576868f0d1c1ee8c7d053a32021eec2a10546352a1a3ccad18ea0a7c65842b1852633620b8cd7302c503c626784d10f9a50046e94071856201c41ee860309120b2c23480f102e2133426782e305ba2d7c1a384850d0a14443d6872b26ee46d44f943dd80e202d40f083dd24550d1e0788171099a133c4e18b19095a2c6a158c071016a0ac407883471b0a483c60c4347888a0ac41d08346888b199c33a8444891303c40b884cd09110ac624581930562509a0ddc1bb1745122e02182b100e214ac078940502e2064c26684d1030a133c269811f01de007c24582e90b9a142c1e187d5091a27cc4f7846f13ed12361588071280a122c26984cf02e2010c0c98185023e03bc00f852b05d2173428583c30faa03c426684ad02522f1407884850596036c0b884cd099e018400385ed276a0b8c5af448b82e2010c03882b10326061408f80ef0036007c29580f105d2133c2698ba109a22edc2668bbd0b9a2f04282850b08de475c1e18d9d07b636ca158c071016a0784158811307bb33a410142b1832e01c40c281930a560ac408b931f017a19e441f820101e212143638171099a1f740a3833193e627d41fe88f4856301c4240852b03261334268818506ea120c0218603022d03c603880f1085210c400386c71a3e1e5462e40f180e250140788d83182a018400e80b481e301c4a02817106620ac4645852b00860dd407780cb1a6e03c400d819309a20614269811f09b2366c6f7839281e3322c33c84cd02260e5460a8061107e347c6aa8d9b19860a4c078947e856301c40b89405182a31640cb84cd030a133c0a380b7017a23e425588f680e312a4337866709a2133c269864500e252841e3801f08420ac46e9842f1b2d0ac6333866f095219142c184cd099e0ac42ea8bbc856305c4333866f095219142c184d30562065c2668185095a1d32158c4cd09a60ac2038c171099a133c038848b1b860cc41ed83dd091a130c258858317a1130e26789de891b12ac257858314010cc619884af099a133c26989e709622eba245c071099a133c269848b095e12c45d78b950fd20f6c1eec3dd085210bc6d58de3072a365a245c07102e2133426884cf06620fdc4fc89fd080e0f741ed8dc287bb374c36e8daa8663133426784d313d212ac4f3407182e2133426985830fc201c4158c7cf13e501c62c187e5099a134c5d183db0ade05c433786670952192426685831786133c2698ba30b120c4c03885a916be09940dd897c80e313342c18bc314da133c5de848b091a01c41988b61033a0ac2198c4d3099a2e8c1fd826512f90ac60f084d3099a2e8c2c484d11772130c1988cfd0d121ca4390872b07ba1e1415885d10fae2c6a3f0c171099a) (q (ReplayFast.packedGroup 6 0x3eb24f2c231044a3b424efd0c11f8608c47724611830e01fc30849a5993e26924e1c31f136d26d618b8325136921c67708fc1044e414a105c87120cd050e1058142937b51cc4de8ecf044a3a924dec22b04623eaa4d2ccaf188e089c68548b3a52247048e888b293170e6c26d93928913478c9a980190725119624484650a2925e601e8e84918f0cec0c9467b8a3214ec46346698cd219ec2d749738a3a2012262c4c51f3925b633193e891ef08a411a8ed291cb147447248e791ce387c1168e2491cf08a41198e3691cb00c465d4867971e219c11582311f611cae752872b1de1238e763822d1dc112661e1849907ad01ce2ac807307b64ef44bc435581020d52470d0d31dc608bc82a48dd87b6100e9e294d108051ba688286e91ff9236611a8ffa91af3aa41178fae91a7234c11b822b20b5234e863822f20a52346a3e88d1045e41aa468ce9d04523b1a467c0fd0bd1232e3478646919315ec2c086551109231e6898000918b179416248c38bca4a9a20dc0432931083e107841b172523062919349201122de33588b6906720cc24646058f42181245fd25f0c0e17740fc48ab8ad222aa45bc56d0bc922d63118dae9167001c1c948afa702461494948ab86060872452c1150226058a44fc3b722ed226e10d821d002213ec8b5489781062702449c0070721224600f80ae911b104c2e684f90bd12226158840c910f4ebc14548658c5e2192442c5e5032d220633582ff05890e36003838c90933f1c4248f6490ff1a341dc487d974e0552080d1ab020110ee21d90028c3f10ec2d9455d8aba187c28a45e3952e178c28a47e98fd22dca36fc6df1ffd21e69bd806490ef005c3e4487583620eba439c33f09b6471a421c2210a06210a437c96d07ee25f220bc621082d21ae2198f0a90cb18ec0cb4861a6ea50ba42fc4db071d215619786390f5a52c22f2c5e50bc21452429c23f01ca0cfc10b83010c1e064a427c621109b04ec25245678ace065a424c29b2121210e28585e88c0317f430081969077158428a4279825209e241cc19706220e942f4483786020cba41ac30100f23632419c301032520c611f80e5067e18e42bf8585084e1452417c62d0c72065a416cb03059e2d52415c075015d20a6864910d0bde441a0b0c1a702c1209e5c393e713b920963d086069043042c0888192903b21ec2408c1682cb06240c08164903712042f448198ff22bc2409c1a70e29203e31884129017104c28a48098a36354a403c51b27e230a2402c04f0a7645c232cd3f50c1214943d044918f86064a225c0cb005111263bd87770ece1dac224844b0cb205cc248480388d61ee497e94408fff1ffc75585191d511ffe28e85211e311fc68fd93a88fd7195432247e9859e2c1a3f2ca311426285c3f0c2d112751f76482890305a224523e7c7cf120d1f5e310849e8fab499c0e947cf8f9e29423e9c67109491f3e1fc8a588f9b158492a47c7806e4f723dac2350aaa14ba3d7cb4d07f62d4a35fd3a903821afa3d6c3a505151e5657c8af707ee2b8a36ec6dd0f2a3c0c11390748f2b08a411a8ecc8f0b159c1e14783834223e23bac947166a0fe459c4753927e0fe4585474da86a253a396c62109491cae11986e984623c4236fcf89053642ba36ecea31fd608bc7d446cb9f5a3a9c11790008d8f2b7c56c83f715b919f636f80bc8cf306049564675867a03ec0c9466f81fa069c242811689eb13d47ec4667872a20d232ec0a504b917b612586aa80b3016402a81928bab180c27c85cc8b673e347c2842f1ef516a630d83290c910b7e9c082df2309162603c81928a6f0ba408e405b95aa0ca45644007800e016a26dc0070f8d1186003846089b3001c41244d3800e52d2268c0071995126e003849a899f001c68244cd800e336a265c0071525130e00393da891b001c4b9448b800e206a17cc00705f1034600380d08913001c3a94487800e2692242c0070f05109e00394b28827001c9e8440d800e45221dcc00729790ebe0038c84874b001c968436d800e0ee21a3c0070f5d0ac600392228447001c32e4199800e45ca063c007018d065e003867c8327001c0cc4185833a0c8ca5782108237069c610811a81e3001ca59842681cf0fc447140c3800e016c1c740b5800e071c31286310afe488c28a402f805e02dca3740718d564a12030c4ed075d012e4bc83db074a1cfa003c00700960b2c26d8be8800f0184003918f01e202d4030800700e2030c1e583c5068d02d6073806180960b2c0c98185022e132c244404b899601c40618679032e199c0c284d3016a012c5f98c33044632d420983c500c232e465f848519aa02f437442238996012c05a822300c2044c63a83650819012e003918f016a0db4025848501e3313405b80610a3a0ac2025c00700963134635841300c231443b992c91a05012e003804b1b26104c03080f11b4d012e00391990dca1a94030804b081d0db6003807101862fa41b68c0b078a304c242871b1849121603883cb01850db62438be9000e12148f6836c890f02d4111811317dd12162198c2b280a3052206c007196a146c8f58cc3280a3362158c4cb000e302c65a87b5234902d605a82b11b0a132c66380710186317420683c51b651036003807101861c6c1e58dde8563132c6638007231d02d61588c2b081a132c5f980070bd6018405a804b100a) (ReplayFast.packedGroup 6 0x32fe144935f09a532f68ba8052997332e465f8cbc99730a8c65c4cbf85361abc84a4cbd9e4a1abc7b44cb9852e1abc7a64cb5a0060a5c8584cb1a20e32b685782971ffd27a647d88f907f627a2655c66b0ce619dc2f14ca9971225841fe8b86994f136c28a4c599fa63c940a38e9e98ab1b5c90f4bad98b215ca121c269002a090c34a8c75175a1f042c0857b0fea209462a8ce317db33741014bad848631d4a674b9b8bae17644344b6593e6020c4be4b1f8c42129a582c481074127de0af923a9127224c55e82d3059a2c7a4edd22d02c521ae4358e9491272af458282cf16c921ae4358f00832b06240ca889288a7114c0cb466995ba2e6c1698b508487090c13386690b0625b494b882c91c727841fc89da8cd3160c34791cd07ae1ff433484b7131600644fb424384ce080c13182429013013c29d8bac8487168c40482430b061a3c1eb83d10ffa2fb425484b70d5627dc471801f19ba32ac3234bdd8bde3c6a471c2690b460474471846917ba24423f4c7e912762b541688abe95a324dc4ac82d313212af649d8ad105a22af2652cf75052a427a650c075104100f601e80331c252dae32a8646964b2c941668b6a8fd31fa416682d3165132762f29296992b12c4208482d905a32522c4c0750b11325649d8abb05a22b32645d28f106532160658486990711546104c81803602bc0674c7d8c52136263ac269002a163c2c8887698e31aac1e74c6b934e23a41fc899e98cb0414055942c8f8b1f144b7480990123b9a62ec74d16a1316e114802698b346441b54611831e18425f6cc59101202dc7268bed1c6120267008ee3006620247594c599ca602dc77348098a763b9c4048ee298ab203c31284db10d1314630d832e89e3057c2784c4f84c61aaa471cc51045e238a24cc3d1189e126418748e3a0b24154471900a98a343a4869902111c7238c5ef481186d6204440449ed91fa0fe44f64bada42a152a456c8ad21c9261e8af8987130611b44c84b9f9c920a4c7174b7792c22e1c1fc8b76882b0fe420a847108d62eb24c3c47108d6261a20ac2f107f211bc5cf43a7927610541d34c19a1721abc7e044658036306222dc0fd0bc61194339845b28cd313602183ae981f303c8724c4990a60cba622c629111b22340cb4c4183621cf261dc5570a5d30ce1a888ab032d0e161c2805e874f0e9c49d4a679506299c48a46f3a7aa355c3794c2f846a3bea615c59f185508b61168c2f20f208ac8824c2f846e08bc832422d9d9e3c441168ef0985702b412e4c25a9aa0f42610c19709b617a260cc019027e016260bc5e50585194675686511f65238e019803d1c21234e46988e31dd128ee1a8834f115634d49bf8a3b032e0afc4194b8587462e12533c3f914cd3056127939c982709a4496436f81060dba607ccbd1ffd302e067828c981313941f64c07a4c62f5a395c72b170d2c565cf932916292ffe1188f1891b33c3c46c91368f0b51448854495892a127624e83ce892f0f5c1e884970f092e8677e8fe1046a447242ecba11f951cae2088b4e8dd31ba442e872a97e744142d3910297df3cf414d901a97d312bc25589be97bb10444824bd9a8c23f925e0c6b104b9217611b885c90cf3a644334bb797ba16ba5dad143046a3c6a27acfe5052e4292200c40109e92e9e5118fd49743417c67a8eec971f18c4312888493ef27dc1e84b858252123a5bec37f076a1452521c3f914852d561f8925a952704cc03d48b78ce622da30fc28d26be121a067c0cf152516ce91e861f0b652d367b18fc50536423a463d4150b76034c06788c705112cfe34686068acf4d7c20945638ac6159a59ecb7d07852cd63c28bf707712b9e577841115a124be57394c3125e0fdc49b4ae195c22bbc1fb8af09633172c1114a6d94da242a232d28108c900ee01f803a96271a344124885867a2212302c68d0c0925e601c8978807700dc01d8e8e94db29b41fe8a6e961719cc33685c709c92c0e9cc83d095d7240c1fe8a2c94d710bc89640038a3a000a534cb3f13c127ae3468a6a91f727ac47d83f91401297e27283f29447288c15182971ea5288e84d829b1ee126d6536890b07f2297a05ac58501691e262368788933306048fe4485834e121238ec71d133111762a1845c8e3b0c844da43dd8a420f72288c6850a210a062e18a6881ff03fc14045a98d2616a230ec6830e3902a607c80a880cf187403348698b0215ec13480150a290ac60f082b080d3302403443e180660f8225fc359097d0b2618e82c88d2f0c944344335866a288a297c2350a5d12ee25d869695c7069ca4e4ac985463d9a555cf3b0536405a24cc49907a1231604b86d702c10b0646281c70581187e218861f22252a5e90e84a6905b20b41668b129527034c0c94a918b760c323ebc287181e0a22213c4270fad17de2fb846294ff176c6594a798d5a065a2f1c5e3032d29ce347864a94e316e406c4a6b8f421814312819694d30bfc1444a6185fe121a2fac6830bea1c72528ca5314b211c452e48cb8c36232a524c66d0c9528a63428344943b28745148a8308da29d2514ca2908d629e250eca71143a29b2522d443022d28de8df842311690ac60eb82b0945311c450ec46f14d1284e52789ab14e2061453f489389b6224a4fbc5af239a2fda188d29107a61aac188438387060e1442747d383161f4a4f7cea70456)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f863f08ac0963f2cbc27e92cd14c9127e316849e95cf288c5fa8ba6946728cc18e899a87174a4c12e8c2b07150e3694891c107192af684087f11e312a5e0c58189019e50524e3c9c713852a4e1e884970d560c3a532c5051a7929869498202944b147428c9008815f02bc66748f7846e3aa246bd45911ae23dca2c49bb8ce2191a4a0c5d32855240e355886690eb08a476b4853849a214a439c543072512765128411145910ee48188e8820330f408040d585d20e8423e847908d210ec2c1863f0c7a149416582e305ba044c2e6931f0b7208049b3826d101e093c2cf91f303763ca424e892f197208ec4a8926306420d1439287a70a2217cc06a8b2316420ff44a0449d925e288c65c89c710ea21cc479443b874211f41d0858303fe4d9c171808b04da0e6c31c862d0c86136c23c8115021a044c8e38193106a30ac0dd85b3093a0342217d18f087610bc90e8f3292a325445ad83fd16b11eb658f87ac922b1344653490d942e104450f49039206243c488890d066a2452476c9bb137e0fe44764a439486292a47dc431219501fe8f7899900fd233626887d885f3005c3d082f891930ac40fc482b8bba0b1212bc257105522a67b888759e4a3d0c7098e8d0a3a12ca439c87318b2051c14d8ed890e73f4c14d909890df46a495393868abf0a7486a433d867a157a198c661066102ae05593088acb0ca4630425b8aca096a225c1cb089520ee0e4883a9073005413488a89033005413488cc829f053c00a462b867620e22fac621152d083e27e820e8abf1a3c464406988ee01a2198c66d14c1090623885f482930ce443a408b81160e541e383cb0fc60fb423e8149022605a44f281bb11e624bc19380e11ee905260458395078e0f2c293837308fa45ac3f183ed002a080c0a480a9049607c4437884f13ca06ec479820b096212bc47d4149908e09b2045ccdb08f211f4136833f0c560f3c0458113022a0b7410081ff008e0c640a48819125e2b9c1d980ad01a1052619f8015080246ac2d981bb0b3e02b40678380811718ac1e7855f01160054136824108fa21cc0fd85850fc64b34916867904ba48247fa91ab0b66224c198814921cd022e136850d011509060d3915b10de059c0f78241152521ce1368203049621cca41837a90e71f946a1486fa452456c242462b84da0cfc1e483f110de14a431b862b1316003c8b5486f88f209b41e483f1233e12a419f847d08d213044378113022a0b7418c839b0c6e18ac25b898b10e6006400d800701a204fc55e8401060a299255ecae7157929964f28d63037521be23c826d07922d521bdc9e91df106ee1bd81bb10dd298e9c0839e93df16a495f43818702227a1ddd2850c320eec6c649e9a0da089c7ec4381870234424f2ca651213242448883fb14c523ee5e8898907f62eba105c9e513de082a2f2c5e5058923ce47d89e907fa23ca0a4cd590296052474548f391f623cc4f44cc5a8aa12c42558cc49ad7227c1c941bb87fa06ea6b3d4711c491f5601b87d49ac7520c8804d618f86059a6afc1f104b9271e193871d0636271a047c08f031e2f3a6aec1ff185609b26adcc15032d35667ac90c3028e3b826abcd57064e0c8c5254d57934e0c844eb4d559ac629326a9d15321a918461f8826c858b18441624d4f814e45da5aacb550405320e2b08139257d133631b862b1906133266dc2e3108d2b9e5ec8cdb1cf1034e145828901a64832561c1ed04d9270e38e8ac31386285a12dc25b251d095612a826c957b2af45734d4d85ba44c24f2c9e50415352e0f68cf29a873f2435790d495932b246a18fd9053e3cca564d0c915923f22655c66319552c962358b24820707cc08182409a8f068c9504d4385420a747ba4d3d83f2080a652cca5219134de378811e8d4f26643538d2f80820eba696c39b2702080a695c0cf050d0bd688382f51ffd34a605b93fa9a4b397c05b8eee9a3f471c92d825c885b3fdc2168f32832b06040ca459ba1ea43dc833807320550dfe1bf859b07d91f4e097807e884f14143e984269a2745dc1f7859b072124b64968ade85fb353c7c6428185020bf44444cc989ca45da08cc1b308fa0462535c5df23ed0c6653583191fc931ce664814718e5344605383f2963f0cec143495b82762c7a44fc029014e227a4a8c95112b526167bc829b21450e364c2838c92a325444ac40af850e170c187405780ae02ba686c9bf11da0ff44e046838d0617ca685c0b71b4922468d483af112203ba5aacb550735341e2b081c90a8e4e042ae888499d318c433bc5670b99118e8fb867708c525461fb83fd12a12d661fd8b588fb333a40cb40a7814e1f62682c05507e51f8e33287e28a1b198c28648f387ee23ca67ec5d3279924b649683fd15b933e6084819282bb05740ac819299e30a8c7bd4ce985621682671c0b717e1336e924903c89eb336c27a8cb499b7336c8844ce18caa1922183c193060e302a656c6191a2129ae18c851d223d10be801842f1fc91fb605b8e9e86170c2c3f68a6b223113d6656843509e9336e883843521e5332e0d38cca99ab20648e98ae088c703f423185c18cc6335209ad3f701ae04d2185d135223610ac897413586160c242e0813499b30ff45b04cd58cd619cc2f14ccf965e0a2c07b8118999705a49058d1a998f0f3c1f2881e996b32d48844cc3a7ee4cda217c42f1fed) (ReplayFast.packedGroup 6 0x3f7c8e891c12522099413b8da3259a13e49c942778406467c021844b1082114c43382ad229a0374206827725b90ab64e18a1b143e26549288a1684f309940d79443055a02f404f809d02323f7c94880b104f2132466e804108964b3442085171642399c6d290f284f306bca21847b071a02f4050809f013a3f7c8e891c1252209a41018441092e0f4413c85fb0bfe158c3ec42798bd609a405882792901110602194d5089613e492c840c855b120c0d780bd0142027c04e811928863f7c8e891c1252209a4132844119ba0ab406e820309fa14ac061840d07ae0f449bc894c8883110426492cd07ae0f4427d84b707851106241820308821f2c3eb832f08cf45343634441a96e120c2208453163e453c4a6869d244d114e42083088883198c330866525d20c3c8b48865085f010c1eb4425a19e20347b043ab8eda146488f4361846e38921aac1e103ae134431c862d105e094c3ec433599e609ec24140dd89f2037200bccdd0a4a46a43188625055a080c15885fb03c2005c0eb84d0855b120c98f85cd230a299213cc8d70fce1b745128b2325dd082634688be83c7209c39541c184d214948e98ce882f701e418293eb181504660868113035e0b7417182e9040209840ff80bd238202740e0817b023211d40f19353251e096c35585030a1615a42f4819709be0f4a0f1c475252211a498884a909be078c31e920d0412219c51a8a53144e29541d58a5683c7025c0d780bd013e02748e891c1252209a419a856f0796011c01480bf055a0c64184840104f22c845628acd13722b7c42d8abb15120d8410386f903c60d5482f4335835e47448e0929104d2219c13c82ada41a32fa13cc401143105ee0d780bd013a47448e09291021a05ec13c93531526123213cc097035e02f404e809f022605ec023802923a24704948810d059609a413c82ad066a100406c86330c4e16e44c585cd090633fc2294335a356034c28285bf2726522a156c4a908d21b1c486847907364e4c43394170a0a133213cc097035e02f404e809f022605ec02380292522043413c82ad263e29c42e642ad8a4a0f5a13cc1af017a02748e882791986207a13cc1af017a027c8e8929104d202c4184840113861b1c570847927261414217885c82f706bc05e809d012247448e09291021a0b2c234826906ca0ab42548441084a4d4c947848d09f6142c2b4817b061a09bc145801306ea11e413c893b0f2a1c4c20889b715a60cd455c427984f2119c279849c88cf119c6ab8327064227441fb8d5488cf443ca448a6884f351b413c887d08220c9c4e9442588820d9408982cb08d210949068cbf0c6e219ca3684a908d2243424e826f241a12dc27984790fad110629586330ced10962548401121a0f2c43342ad835e02f404e82ad26a61aac1e942ad835e02f404891d1252209a415684250a564c7a212c2cb198609bc1b28469241a19341438013293211e4212844113ce2b82220ca39138a2afa212c20b0f650ab60899291035e02f404e91d1238209a4156852b19d2173428585b70b72128c1e183d2855b4a4418481af23a209a43268401078e270c92586c7072a2b843ca8be90b35070657f81c105c60cbc30d81af017a027c8e891c12522044c1008e0d04c2043417482dd05961094320863b1316110417d82ac88834704197861b252209a442091ab088110960e082e3035e02f404e826105ba10949a983d6884b0cbc30d81af017a02748e89291108246ac21241c185c60cbc30d8313035e02f404f809d012247448e0929104c2080417482dd04d2159c57f81c10a4e190c31c9353078e210492581cb04de46ac0868113059611a4134857f08ce11e455e8abf138a279e3ca84ab0e25271650989c5096212ac1fb89e6938b48d493189c515cb4f044eb49c5868a1c9438687a7054a144407089c4942751545094abf96be09e434583450e4a1c4455f83f716292afe5dd932916392af6134887d1e2e2af43ca8b1b0e2635945e4471395e62b9455f89bf151a2b5499480f5033a04a43894b1b95ae48cc57d4abd81623e34801913f157a03840014abda00641fc0e88dd694d3284c6b28b0916ea2da45b7833513b1284e5008b71030a2f4243ecd9f04f23594a2f427996c227cc5de8bb91636067413c44678906217c188ccab08cd07061b282e3065e186c0d780bd013e02748e891c12522044c1008e0d03fe098408682e905ba0b2c234826901620c4425486410c7612dc15681cb04de46aca108441072a11e41b98029017e07043d9d46d093a2434279ca130ba6498c2f987ab0f4a1d84387843f265203844d1444188d2120c534885f288a13cc233819d0b9e4f32156c46904d202c4420928f04b6140c28588650b9e17a4220847908aa29a4a2284f30d8e21f41564311865e0bac30d81af017a02748e89291022609a405883d306221aac8d591790786154c27d850b263e0a2c00980bf06ea0e540e0946d1c1a09a40588b5916b62e9c8418e81157a1ecc78d4ba7944a169c74190390f7a40225add45515012d6678b9141200644fc6a89122838338343f388d70dba0004512835700a232ec35a85a7210a070478e4b558b76034a2b3c6350ace4b72596c76d223e14648904b2b9c5e0a5c72449cf939e26741918a409647484c0004b219fea2cb24e7c321064e273a560c2cd05a62caa33dc5a70cf5)) (q (ReplayFast.packedGroup 6 0x1d8605b81a884870804121474f83f6407400e90b48e8b02dc724472b816e1f7238ec51f17591c4e61490a48aef1e5c2bb47098bc60d5237cc0391d291aa60cb84d9260205aa2fbd3010b9a05ac2dc85f68d474f7c7b3415d8c9a05748ab89ba8cff1a3c2d7467d834e034233dc3ed22ee0e5494c46778cc63622330ccf121e5193e5298a55120e29043c48a5c8c8f0374296880a8c770e2c32746218a0613ec98087ea8c1f07bc136460b84da181e12882028bff071413681fb17811716358826c8b7b286c4988a8b15da2bc40958ac68b6f4b5442543dd806e4cfc6a04005800a0f722cdcd6904d90546301931e816705d405981508833106435445979f9217bc80345699dd62f747894501a912169c28088f68aa304a4908447383c2075c0e38b1885db1ebc4a742d18aa2269c17689a10aa2269c00188e9133a4c144cd81a105a102e64d08551134e000c47480b905a20bb64d4869b13390b462a889a728f626ac00188e907f626744cf930508e6266c4d185d108da4f3416882ed132d154626a85508acf176c23d860a8ac7181c5cd85ae8aa3269c2a889a907fa000c474455184d24c2c635453f87660f3c992837f06e21882287cb9908222d4a284d0ad052e440a280c233291113fe1438289003e4faa279d3391ab5008628780210785137e7448e9304523a12267c03b12f113360a387d489471994524449d80624eaa0e4c1c90c1e1272250c0ed01d6072401487c319411276110821f014a133a24dc7991e01125e6d183d6848707ec121448b898205a2233c3cb0fc511669c08d0503f1110652d8907087f0ff452c44198e8a3c021c6c88f1ace08c44514357898219321a2c4fb25990ae670682b91f2608d479943099646153a15cc7ff1e3a3c6c76181a91c150a165a8832513c1091631c862d0afe178a0e0c9d515c906de59b8aa3289a2de20d7c53f251506a62d3880482db0ae40bd819280e301c445a40bd8e3a271c51989c2815f0d5c27f409f88b2150c2de85e880074704001409d82ae33e200bc7e911260e9c2388b248007005c0d780bd2886027404f8003288e3152001c017035e02f404e9291013e23148e8800304d202bc089855102be06dc2cb409b8cca19b432340038006005c240853701d603b40d782af0cf9000e00b8003288e15440d78a4480070b2c17182dd04c208040578113279e0e7c00b80eb01da036c0d7826901624744948867d039214242808513012e507445985cd0626057c95a8003065605b411d84a10352026c23888d50832220a04dc09b1ffd06a60728795102a215c42c936110c5026e789907b289644e2001c5010a2617340e48377002e050413480b122f2492c22c83a3078e126c33f823b1162026c23880028137025c18980e5112a22ec1a2874f0135000e789929d2272000c7ff40af802e4a4426081a8802f470400b4025871a3ffa00bc017004a06bca21811e8143032c0648840804b02840d78017017a4a448c58261015e510c24b83090402474417482e3004a09a459082450382219c7869480848b3c342208ef913d22942050c017035e02f494c929104c20b8c8c580250142010ca6a82850489028600b82e3035e02f494c809d252209848e8918b004a09a4050832f08a6333c06585bf26be219442a83d6804b005c7868017073e0ba41d081af017a4a640218371004a0984171843f08cd009600b81af017a4a640778025013a03742e688b30a1616d41074467835e02f404e809f002e4a641d0804308964a44a21849708a603bc0128da308ce0f2c220849d0a1a122a24eca1d138e0dea220c9bd0881119e0d780bd28864a4404e809f002e4a641d080430896368c2334497a51e312c246446781de009400b81af1fea12344338441143a493c245866316d5110665882ac887f005c0d780bd25320e8402180ef017e027404f844b04c207fc94891d11b460ba417182691082159c94786ab26a6154c058843f0882119c7058f1b0cf63b0a233c5210b8a34c2220c1bd1d06386c89490491e3a00041ac806f009e1a8a21fc0b120123e7c717867b200d0e36a358fe486ab136c1c84245848a2102057d299199e032c285928f015d09e627c94d484ef155c60e424589f64a3a104d0b720120a6c7c941219182048209ac1c700ba00a208cc52b29a9028694786ab26a613ec612401795fe0464a218fdf01b606bc05e80a1013e027404891d123824a442348269002e0724102928f04b6086c35593530a0613ec2858569259a30942408479272617342fa83650086112c1e9830d09520c4c2b288650b9e080c0f081352466082412292630eba067c8e283f713b109165ae83f716e908265ab83f716c504d609a820915aa2c6c57b89bf24fe4bb4445420984122f4c5598bd716e6162c12487090db208445014209a4c610fc3ad87610e021eac12285f305a62a7a09acb6117462f0c4f98aaf26a249fa00bc277035e02f4050809f013a0464a218fdf23a24704948846904ca4fe41018017090211e40e0919f0086112c4208453229a270c1bd82ac802f04640d794431fbe02f404f827727f2080c0508135038e005c104413584ca09dc0d780bd0142027c08c94431fbe47448e0929104d2120c9fc81c1040652dc13c8b1f057a25343e581350c720d5213cc84108cd09de08c846904f2120423c81af017a028404f809d2886) (ReplayFast.packedGroup 6 0x1682058c0b10aef090c6a440b1816215dc4bc893d19a525e611b8235195d15de6188c470466319a058c0b10287050c63640b184e600e4058857719a64f84375873712df146c614457784e60cec19f85770aa6155c10e818d194515de1398039193202c6139833b067e35c46f6851f0162333401f823322a21b9c2bb8b031a3102c613981d70486307c9b3804f01624eda4a6c301199924f60e68231134a35d232cc5250cb21ab426c490d8d2a1652481c0a707dd23a62378fa690c308fc5d54489891251dc218912c8e0b48243558c6910c10ad615a870491ab4dfc45943619bf60d84716488f8b160922030c05100c1203e28a865509a2192a107c50b041d18ee31f880e89df06242774551895e1542289c0ad0c750c1e3388306882f144c20b46918d22223a15dc673057523161948a14899f0d9426743ab8ade0eaa460c17d152d095e02a8256866319c419848bf8ac2498245dc269002a07840eb868f14f122d60d280031a8d204628c8810858b490c162441581621052459c3391865083e289820e877712dc1dd43078b860c1a20bc505082d2076174881c916314945c748a3997a25ba44ac31b253d223e30c893c91170b3449f46c795ba2b6436383f91825220e2c4821e90fb025c0d38d6090f30ba43044865808645a2431d14f0a2a07d4145485d94ca0a2a42dd2ff0405203e64f880f0b76093c6414857a44a4792400c68d05f22c4a3ccc207063e26322d0c867134a30c41158ca28ab7156c2d0472b92060f42389c1a71001175628285d48df32d441fe8b528adb0ecc1e94489a8ee44d20f4d1f9192215b2005c00b1ef612247c981e91d2a08d47998e1d0e561c4a0f4c4891f2607a47c0855500163dec37c851f18f63e4237cc00b0df23dea0f4cf9109123e4c0058f7b1c3a07a439587131e651cae027851f0f3107a62448f9300163dec0f486af045217b47a443e18a360f82244c00b1ef6122470e81fb1f22007479f471383f63cfa244c00b1ef63ccc2918e1d09123d9c8c78ac90526084c74a80b70602375c79f8f4904961f32244ce1d10ae3e42005ce1d09123e4c00583c71f01002e7c8885b1e66002c67d86eb0d8a1c4c74a400b9f22216c79981e909123e4c74a800b1936089c1188f491eea092c395485b89123e4c42cc5270d990186037802d016e01846be473b85960472244cf910912215c7b344899f22146474a802d00160b2c05b85a7197604744028f7d1e7e0e54244873a90af08040ff81e91e650f863df800907c1215696a91948017002c7c988551ef6090c799818d1d29215674a88551e92002c7c985a304c61aac7c085550a5e368c799485580163e4c2ab8e1d0b4621540fd8c5b1e65215670e8da31e6607a47c8400b9d2a002c7998f910b46215479f853b100e368c7bd48558e76002e7c88e1d0b4607a405b88e51efa151c00544898b4e08d452d400b9f2221540e6822704623d247ba81ff04963e447b387cd1c3a084c1e082930912002a42ac51d1a821bac362873718523dec1e38f810e271f1c05b8e1c857314742d3915d0a5d07a60188f3f0a7614740e6804f1d2a02dc402944b2626018c2d18f49057208c435a85611eea45b40f4823f24aa1c4a425c29304251cee0fd8f3281ab000c06a44178bbe105a1bcc16905a1018639d86a100a20f6c030837887174a4c615948f071520ce3368c3717ed0b0e92d82c2902b354c873480ba5b6128c11147ff8cc619ac33986a88fd70cec0be8189026234ba3ecc5150faf07d464e47b3a3ea05823b9c003002a1cf212dc3ed04b60fba3a7c24b04051d169ba8b7e8b8311fc240856980062dfa299c003121513be0c3818b1065135e26b823504663ad226bd02f04623b02263c037044e4ea222fcc9113d511662d38fc486c700dc11a8c351a610cce19983628577198c15d87ac889311ac20384ab0892495a1b1c613098e0d8a1bdd29326ea1162147c5c108bd09fe26b8b8680cb0f04949400b8ee61b8c37586bb00621c2c10985690e260a3c29984ef00ca002c024827d04fe0a9c17581f9257e404c1138ec2851f15a4147837a8ad30c4c118822519063b5a147c773051e1bac35d80010ee61b8c35086eb0d76147401886e50d4a4e8405880b70a9a07fc2b48f05231e0f04780839525251cae95f8561000609b43f5854c8e271c4c1bdcc8306f51c4e0f086c180061536136834d0405084e3a78fbf0426407485a851d00063924018804f1dbe02dca6283012626201435a90a5044e08d42d1916d20a242dc9ea83cb047e13b64f7826c860302dca064261a8361b02109d0b50602092c828823f0e9e3efc28e8e4903fe424c12f826103da3b7c3d982271a821b8c37286f50d4a084c276854d0bd61caa181c51d1b410c0685a874f1f7e3b7c1808f5703fe424c724811d05de1bac35d873712e21c4c85443019a8a3b7c3ec87d70e9e3efc118909f044e414411a90b70ac24f8c3f58e4903fe1d1403a83030602424c85a8003104209b430485a308c2478c49388e50bce496c85447eb86060c041a78351191603ec44447d99c921f643a78fbf216a532467d47d98e8a3b7a389c74f1f7e42d428e83c125260e5438947d78e9e3efc11a8227216e4afc82847d58bba2cfa3d9c06f00da42ac2f690508e9f39246d1874f21491ebe027887927a91e56001826c8edb02dc3bf940f2989))) (q (q (ReplayFast.packedGroup 6 0x12c279424580960912140c04b05010d56025835482db012c0b6471580962332250c04b09410276025809c8d9f012c446417b809605ea366c04b189919c60258d2e8c3f012c695461780962452300c04b1121178e0258c848b83012c63e445b8096116a2dbc04b184111960258464819f012c06745a1809620ba2cbc04b0bc515de025898a8abb012c410454f8096217a28fc04b11111376025860089b7012c409405980960162078c04b01e1030e02580c2816b012c05a40078096001a26cc04b09b51186025846089a7012c26c44d18096134a265c04b09a1131e02584ca8987012c261448d80961232068c04b01a1121e02584868827012c209440d809610321d7c04b075d12fe0258714874b012c1d2434780960d1a111c04b0445031e02580c6832f012c0cb41938096064a252c86713c9124609484dc88632584529808313b90f7685c90c11f820d6c85f433f852a084a19dc29305423d4a19cc04b0c3e007c64042e185c2296a183ca3501062722000c32701c20002170c08313c509ee48e80831359088611082e9167d0886174822084eb034c7ed42218096172c3468003002a32cc240847b04ea09ec0cb822318fa186c30b87f5042a09b41c582210022227215cc21504d909ee6598003002a1d942e04275996611fc2408003002a09d43b28b7e84eb012c659847318fa08540f8879482e305c410a827500960b842ee8b3f0b9649642dd8003002a0d1c3ec417182e218fc15c4171a4b205c413d82f71ae60ae213dc78102e303ec13d925905c2177400181710506220443f82b90a82005432085cb0eca22ec35891b907a505c607d925905c20cbc26081a7060e06240b88629264505c634681710c890c1e025868d18160c1c98742b985c21f5213ac27b04b7000c561422b8096069c248422586ee51020f2c2dd0f950766953889283af2df466441d3a70245f492d41a9999645ba0c8d3750d56096a024cf710003000479280491ee63a340c5c2b9259234c2000cf7100923dcc0c18f691c26062c00083951ed60144681878f0d761d54746400180923dcc2d382011eb2384c28c8f6f298e1e3c35d8001016e3a320c5c18309923da20c1ce13006601247b991dd03063c940fd8cd11e71060e0248f73031a3a32024ce131d1a3dc40248f2503063da40fd801d1e71060e0248da31e49012600580490a4e073445481831ed601841e38f6c8307012c312863b0c62136c41d41638ac2025c9f185470f5201e428a855d152101267b8851d039a025c7b480b706021efc79c88a9231e012412593e30ac2007c0ff92bf1eb22b24149852510c63d2a0a5c9cf14322b3419289b881d303a40a58fd9046a443a0a5c231046e4022074cead1e3a08cc77c40e38096220a05cc29d05220a7c79040b180062582046c5971ffd022696e839a809702340c880890162012c08c8183031630c405c8cd3079631cc0b191c119c623c205ccc310162012c08c8bf1271e333428c8bf103ae338c0d44089817206446e880b1009604642958375183e33bc5f58bfd00222f9c28e829b03b21bac362808917ce02c4025811917d60cec19f821b01d208ac5fc408980220cec19f80890436038a05cc0b1032214ac025833b067e0dd400880b90112086c0718c67187218fc11289a481c7089c49e863f1a3902e602580b10322374408c833b0306062c19c80e902c6038c05c8c2d191e052c1978c7e81d302c41e585a081c7038c67d86eb0d8a1474018833b067e03a469d8c3f028e31dc1ee8d09273234ca074ccfb0dca1a94371875703ae14ec05880e903a60f1c2078c6683a702c4295804b18be0dd400986710316314c2528c9718ae10c40f240e981820a6c67d86eb0d9e1474058804b0a560dd4009803103ae013c338818b097e074c6da84a5028e325c07484311b59074e67d86e50d4a02c41e382b904e9038e01880b1009604646498d3f18c60a6c06081d30dd61b3c2638de5028e038a263c0b107960f146f6871b1b71064666b84c7184e06446fa823518d9131e6138191098e37d20c8c191193e34842598c6c898f37c467d86e50d4a075c29d840e845731dc0a38c1a832314746f8408980220cec19f82350452086c61c404b83ae012c8e080890b42327c61c93670b46318c0468c310a3a37643c886ed19f60894623863f18d902362d08859016102268e093672382075c05881e126e6149c046804b016e00b40eb804f00c61ae436191c126e6168c1008c9f016e00b40eb808912e6131c68c4089993e02dc0168ca300da335c044863f04562692046c6cd0405012e8e093730162012c5f391c1072a023460f8c9f17f24d9c2d1851f0f221bb42a7819117e1153e28e82271a81147e0eb8dd90a9e14742f78bf104023002025cbe706760cfc28f9399193e075c6068c110096308a28fcc0d17f2075c0398c11183e147c9e18c228a3f0f1c058427583ae013c6338d2919a509ce28f822f0b6e4e0a0a1c7f104ea1afa058c143016209cc611863f184d09ce0a1857717e225340c68272929b050c5f345a180064dca1f0c51b2629050e2bb8143000609cc05883e10b42075c0f0833f0a9916860eb80330b462f7a1f0c94d03ad02c6058856f0aee327c4bc814304e6075c18085a1016e0f8466649798162327c60f857704e6349c6028bf117f208949f086eb0e6e25bc5f345a1927a) (ReplayFast.packedGroup 6 0xb0c1cd880d90ae2dfa39fc6250e7d1ea65858d4e867b16ac19e463787961ea41d086430c7a18dc2bf80970b0a20942c183530f511f3647989e5064a25423d4c0030c860f2425e8583108e0a7a3c7c3c707350d4e001808a858322d42c689d6853f18445bf420d9096400a0bfc29f001501e603c8e50810f51ec5bf4079a1c201e48718087203e07ec772818b1f8501e6043901f1dca02dc106800307420e7c03c9057289607ec7e14079878e01742a3879f038e45fc03c891106e60f2c48590df109e235203cc54722fe20ec2b0805d038e07ec12593e3117e1ea44ef938100f2453c16182c1230a45dc0bf83530c7e513c585420d9dca02dc0168087203e07ec7e1851d041a415c2f6874f00064364483885f13be435c3e688ae841b12cc7724087841a20343c790e3009e3b9401680b700de018c35c86bd0d861ce4043896f219a203c1e590de901f051c9fc8162901b4364027880d1dca00b405b80630d7a1ce44b783c7219920363c790e28ec300b428c87608f1f0784101853b081e1e3c39b8cdf1b464332212c425101a23ea402c3b329e5137e0948696845f08bc26f8f31044e3d1a17fc19705fe121a3ebc2a30015002611a80088f831894318841311511ef626c839c8f3f0e841e594ba8eb33d1479682291f151d2623d92188a7b14f426241639d1638447b180b70e923d6c3ac8f650a4e1e7c79182030a3a1ef44728f5d0966058c7a082630b5616b468392be8f7b168c0b1c79f1e46147410187491eb61d647b2852709663d04001874f257e09b41e383cb065216a40b1880e8f3f1d247ad875910b23d923acc0b7005a169c0c585191e4620143ac47498e923a2a3acc1fb1e6d1d267b18e110a36342a39fc631032d1ac623c881a8bfb000c00a84f90a061f5a1edc75907b61d2439f403f8bfa16242e485cb0d6100ce01c8033007e37ea004c0b70a4235043de86eb001232da161d1850726150c16142439b46090a1ded2db077a1432356c6270c66065a32dc127040e1e7a32cc65b048d18864178f9d046e3e5a2c0c00310fe47bc8fc851e8af71f042bd85810a0a19645894439884633cc8d5442b8856488473484391ced10ae70a8e190856385a08dc0410a5a046c07745c5808613048b745b79192080a1aac66b0bb60d520c7ce091bf608cc7014187830e05fc0c794d7018509c613882128b5f069ca2944cb95d2120a15fc2a100150a9615f8192851b07bc242428990fa121c00f812d019d04c631f80030261082e22a85b6826304c40e5c64107ad04c632085bb039614ac105828d0512345400f85cd02620f4a105c52b0b76072c10586ad0a56533c2e6420b8b76082c065852b0c6a18a40e582a50b12173435484618bfa0472152c5bb065214ac0e585c4841716ec29586410c6a072c1e9820b0d5a16ba105c5bb065214ac0e585c50c8216ec145852b0c6a18a40e583b90c4222120b4c92f12ee0b4c4a8416191c623c2098c6350c520ee43b28b34825b093410d401b825a0cac6b985bb0c820a34009801b03961c4a096c5bb02620a340968d7302c1059e19082a4826304c4970816709f6069c9308675118d059e010931e80bf189431883bd032e118425d859f04a618fc00181a7140e18f4265809700424ad40b4915b22aa482c4a2932119ba08ac0b381190ea2017c1ca89e5037625dc49789bd041611b4238898708522d1418d8d2482cf069c0b3812f103d12ee001936a877b16d4292811b8b9a00862e580210c4a18fc04b811b0af61e84230411b8d1a0084312811b0c7e025c157c2ab032d046e2e485cb01ca046a010c2e9004107de13480150d5900860108673127a32ca08dc0030b3500860fb864107a607dc314893d0b12046c2e5815b0d1a176c25d84dd055e00843d080ed077a1dca16bc00f00321dca157c15b055e03b43b982d70f41028e0518882823707dc31484dd127a190408d40e5847e0394358493d83ee18a426985fb0c0631d4110487d849e4dfa0fbc2e90fee337417480970b92172c346893d000603b40fb8627032e1ac4356859a83ef025c3ab887d03ee080a49ec4c125b5197e084848482ef05dc32f45898c6a18a40cb41c9834e16240e4491f834e276a1efc61b07bd24560279396921f27dc33b422b81da08aa46ac4ab121d233e2c18b7e8b5f0f1c2d748cd8006244232cc6250cb122ee1ca92bc91531494318857f09b2145226dc4db01da029a0d4cd730b7645bc19581a88f4700e48ee42b5856a1e8a246c21d11aa1234281850b01f6233a448c5250c621aa225fc39107ce12fa446c7fd23412226240860891074dd4136485f87b6217a440c2e30f29210e42184f288ff11fca74487f84da0b9c40e820290c7218c43f8aaf0d362a8243fc8630006247c1fc930b1551218e3ca8aa1260a2ac4557800307fa247a408c5a7102108e60e6823890bf4f1c02891e6905f135c74b42f185e22f12410ca4312091526382886680974b6c2a4804a9027094c136480f9eba01847af480b8c9a3144322422f89be08bc11a8f1e8f7f1efc13647ff801e344a3facfc90fb3002c14d82128f7f16746af44898912002a025c04b101d196602586588f03012c3ff41998096066222fc04b08bd1d5e025880a8b13012c2c446478096191a3aac04b18891aa602586a88cfb012c33e470980961c22147c04b051d1c6e0258a3a89e7)) (q (ReplayFast.packedGroup 6 0x261c20a880f17510de6328823510e90cf6290946880d301a419e436d84a64e021a2c373041e481a19ec4770c110cd604b8ce08623119497f42d792fa0ea447a4229870a1b42113c0cb002e03ba0a7c14f15fe2a020a7c00309aa2794220814f04520b441138a7d096e0ecc67680ab02760a361b983ce844f29bc258800309aa279448983f9044e29dc23581a302520a345428171145e03d41af83ad0ec61ddc920428d8252089c53b8407096211ac30e85d102de200c3bd877706ee1d9c380876b26ea11342478551142205e437b86588453000c26a89e50882089c53b8a6f08d6244c0d181a7045249c425d84c114fa4dd4056840706ee0344401912b09022a120ebc1d714bd08ae34c81b104be1602113c227150211d4a73422794de08ac16884b1051a293411382d7150a0b4c51042d782e228bc1668a20851b0a3416b822115090b5e51084b10006244c0d1861d0ef21b548f48a3d058f0ca466d428d8b9e179c2ed8a2f150a1874238877b0f4e288416786828457000c26a8379097508a6255927114f9089e208822714ee11ac53742278822089c542847114dd089e26a85db14b6000c98e89e483930d3c136417f8736057e29383c707e20fb40af837307c600541f784bb0cf2219440d415f88ce0e6a0aec17f1949056600b887a82af00844464133802e247a076ca25101103ae3e48562814f43bc81284f71cb102964258650813b1b2c1138229046a3b4200bc4c1002e160c00b809d0ffa29ca00bc0171102029c00b82e3021203ac07681a700060054052865f051a06641b6801902660f4ca538bf7285e2fea053c09d002e0b8c08480eb01da000c2bf805f09761f8c0e480a517f5027600b80eb01da069c001801502be055c04e80a5014e001c36b807707a6160c25d40a78006005400b809d02b201dc36b80eb01da029c052815702be044c0d384bb0b0619fc4468be1276620ca0acc0ed002e057c089839f2935005e9b48016825f1784163411f8006279200bc0eb002e04bc08f8879034e000c0768c91237a0b5c66e874f002a196c95a826302b235ac1cf415987161d12097c003002e008459f857b121d047e07580ed0216120423d828d08420e2c1018345039102268f7840c802f000c00a801701f6047c0f980890455047e076885b248a4a5c00d890e8113000c00a80eb01da029c05281a7002e456408f94570bfa496c12b826d25c21a3c19e812f070a0222097c0eb121e4a9c24384f10135047e07580ed256a000c00a8335090607cc3e184a109b64b843e5401781d603b40d38003002e047c085812f0406216c121815c825f4ad4241810b051a4e04188818902b2055c09983bd25d24c84097864c86234e0408581a7000600542ae8059081a1b5c27c85030a0a01dc1888e47244d047e00b92b5034e46f45c1882d00f1005e08f84690de2047c23492b5034e515c00b82030d4611a40d39457256a000c50e826d0e9e23444cc81a701da1dcc24287d2823f069c001811f02161c6c101828d04da160c136873d06ae057c446473d81ba10340ab873c851b000c00a828c8e7b0374136840d0d1e056497b471b823e042c0d380eb01da000c12181fb10b605761368cdd014a131c0ae411f823e1bc66d183a0823f080c3518079023e1f92351c26314c5047e0d3811f01da000c136874f0006005494e86f1090b0f1c1d044218006005405484848573000c15c412f834e000c00a80ed025e1cf40998157083603ac2108451079e2cf43f183f28c8f1aac78343db9c9642f482990c507b642ea191c32306420b4217cc68d05f1156e42590e489fb156ca28438589fa22ba05ac6310169041608283848bbf03e408b44cf84961c6a0bfc17f0d45083e2ef820e86570cac43e4035899e00d2096c075025917e629585f889df05f4277417b831205ea20bc4fd082d17f616e85fc89ef013c27b456d8ce621ba25cc4b90ad907160e286468f5b0c4c59042ff90964352059c19b016509162c28244813b043c04e417b82fa05ea15ec7ad057a0bfa3fac00b04260a543fa48af8a1616ec461488b88b23f1a441ceeb10963ab243ecb8b0036232a42fc1b128a521668d98ac286c3097c0fc418f831e0d8411a82311cc90546295815090af4f6456a418385420a740c1484f961a2d3c1668ada8fd3222c4a747e18fd20ff43f045e1a48a178468d47e18fc22c2456b82cf16e91f8656087e090770d2493e8c06844f3c54113907c85f3172c17c481fa74618022cdd40b002a240a019c0331886389c0168ea0855f1a34157457b802a15ec2cd465b8bb232ca2b1c6950ac500ee29585bb03ed00d601d8ea1006a3c9a239c7010e2e196a106c20d21cd0de622094a313c90d56346929306aa11cca5c414781b612a40a3837890370fb448180cb16151716564892c835317140d442c5916e0b12407c3fb179520361da8c088f1f01249f982a1052a3eda3c2c7850ab62ffc802455b846623da232c0410239109e0018440823703342dc811a85870b0c9ba8880858718fc4238882838f099412f81c70a82156a0e3c25f03fe07ec16181c70a4e34b440640b5882602d20e3c1c703fe20320e3c25f05864e040ff8899038e1a4c40783290c8618b41a782b1119211942bf85150f1e109a407c1ff108d0b0e0ff81f303ea15fc2ad82c30c5a211a161c1c70d26065c44282bd0a4e) (q (ReplayFast.packedGroup 6 0x21a42a2820282b7000c05cc30b011b02a404687f5017218fc3c7408d8b06149c05480430792023408c83c700060054312863f00be2bfc2bf80ef02d6088442388c3003e03243a8838b061a02f46c683db11761112046c3c90796160c29380a9229a083404694d5072a0f1c001815f1106127c57f89e50376005c4798cc508810236054914d0792010c2c185270836000c00a83c7011a080c0ad828f07e21ea4136801f18810a3e2a380150726074c1228a6b01c902361e4858308360f1c0548003002a1e7c30480430a4e206c4bb81bb011a15fc2ad828f05f907a63c780b98172058c15182991f6903ae4cc9176810f021c087811101d6046430440eb810e044408781a70302000c07583c917b646a42958015073e196c1c985c903ad03ae0438111021e1822043c2e9010e21ec0758043010e05641d74151888a0e7a075c08709022662043c0870086011408e867901d611ec08d8a6107e503ae3398220810f03ac92c837509924af427c860908f61f24001808706f6080a08dc003010d03ae24382e90cf2033c08d80690006005407582ab0441046e08d847b09021324001801502a214ac2dd8679010e298452f411b9a1e21e42dd8cce81d7193419894a480d30ba407584810c12324429582b3002e06a41e583c5073e26648bb80690236196c8d48bdb072501a62408003002a080c92d82df049603f40f480688567124c075c0eb0c12046408e40eb88f603ac159867909b60f1413c44db8f924af41e287fe8567535408c84f9078a1f2415940eb879613240018015010e1a5448694cf0ffa03ac01d858f257a14ac461800f0b6d09e68bb82b304f219e2216c42d1ffd131610b84f2897f081411e4025a266106411a8024894f131429e84e68353010c0d440238a32457401144458406056c2a3925b07e207e2091c26502450316062844489431fac186416d84a207e20adc05d073d04b61a680cb28420bec0ad812d02da0a1a0e1c0430385121e021822687c7000c1f1448594521c943d3851088ef52dc1f8806487ff0ffc7e3446f85420a4c7aa446d80064dba212c56b10a10efe060840a84471d9411143b5802e21021cbc1a1034a24421c5c7e1124d0e0e212816285f3385414d8e3e851b0144205422b806e4fb20fed1a90bbd048ea3d812304562e1a091c0d707fa08ac4b040d781ae51ec09140d782460ba4001897f178607f44fa814f0106035c5b183f9174a12445df861902461a3440c83f5051a1d942e485cb09a6065c3d08b8923de196c1df85f510f50a360918b89090221e2091c123171109fe00b87b282472bf45e181fd13ea048c5e3800315fa06ec5e181fd13ea035c5b1897f033609fc394877d24ae23a414694f3177509fe5e380d716c62bf45e191b505a62bc206bc0d713ea07f626082f881af2bfc5e180d7024712b413f8bbe81af053c0918aff17862e241158bc70706035a091c32715e1035e001897f01062f0c8d38b430376066c0fe836f02e6048c5df862301ae0ecc5dd84a70ba223a423791fe87071b543bc86d30ed6000c4bf819b09aa06ec5c4822b178e3e9c474846917760df4a7580d729e610145c28bbe84570b9c24081710455035e00180d703750be60d380170ff62d0c95a8bc3000625fc2458ce706260cb45df8af1123e0b745b1861305960ba458e868b26c62f1c2e9883c851b0ed41db881908d211bc5dd80fd06fa0d141cb427f800625fc13f83b307f22e9213fc4b70c32000c4bf881907f22e245d280ab051a21320cec37d07664c6206bc805171102a62c180a881ab05ac39f40a9815209fc06a80030a4e00542bf80d705ca181417c826c81af000c13f80a901ae080400a8aff033a27940dd897705fa07fc1cf83831e2641047ff91391cfa00b405b804f0462018c88386b507c645b443043838c4a22a431f863b13790bf6236838a853f0b0c0af419d84fe0354001829e815309fc06a839500062bfc0ce817f125e0f2c1b981bb002a044c00580e111e612ec0548712833b09fc06a839508d2035c0018aff0596180c1e5805f05860b8c16e897713ca06ec479895124a6067206bc27f08f2035c13f80d50006149c00a91f70afe32aa06bc2e904fe03540018aff0bf20ef449781bb07960dcc23c827f01aa0f24005800304020f1c2938015073e0e0c06b86df086e0bf21e4c01710c90ef61be817e84ff0f24001827f15fe18f41e783bd16fd09fe100827f15fe000c1718b7f079207fc1368d5d294e02b441a82fb033224b40198319102e05543c689151a163b0a1e4caff00062dfc14fc2e3078e184213fc2e300062bfc13f83c7053d09fe57f800316fe0b74171800304da0fc46ae827f06172bfc496427f917e000c57f827f02f646ac26183c9061632a213fc20115fe10041e48113196a32c427a827e88eb044ca5d43e18a760f82233c47d0f3d119620993d2888312bc041898888431d4c58744158c3602f217cc62505f10f7e00b87f686ab1a346c541ef9ad24ad4010868d082a2dfc26083df04da529c2cf937503e207bc0ff8354882b13040abc58302ad0fd6174847b14fd0fbe0d9847524f501d603a807d07e9001e00384be833b498c9dd85f30f561e943b4870f033a2c1c5b3850706be215c20291bf16d906769e6819d0f050ef600a82c307ca1f021d6c1b11a6d0ea667992970cc61774265438b8006) (ReplayFast.packedGroup 6 0x7be2d1852e834b05941a0814b01660aac2c185a31dc23f0486387b52179068e0d281a283a307ac2d1814703fe00cc7e58bdf1f2d06ae2c181eb0b4607fc7328809205d06962c1832a8347160c355821d043613ec008837507a105961338aff04d21a3c1368b50816711fc05940fd8b0625b2059c6952566099c1348c5d04d207bc34a92b302c2099c13481ef01661a54959858316f62ddca678c750d8e0b2c0c240b38b06098c34a869d0c3212dc539813100e20cba04cc1a528f6069406b8b990132000c0598b5303de278c64a846b07ea2e42059cb9901ae03f44f184b102ca06940598b91000625a404c88a11676296c0b882e115be2c448d386c9272902660d2800303de026207ec27f034902665cc809915be035c4f180e1034a085418980d713c612c4001896904be296c1708aa702a6024c369847311422cea059c6990acd02665cc80d713c612c40018969034606940b28b530d162dfc0d59233069211a4235872917221b6407e80b313322b7c166934316222e5c3ef94a9166207845538587013106aea1f8b52834b035c5ce81a513c606ac5a981d1173211c4929814e83a32b7c0d58b53000625a45ce816501ae1e246758b90835706944f18b9d02ca035c0dc8b990c3a1de436a884706522b7c1ae8b3a834b4ad40f8816581ae0b2c0b28b9903562d4c8da81a50e521df40e889e305b22e743dc84ab172e49c42b442d983a2278c13fc00303dd07461658165173206ac5a991b50e521df406b861d05d22e720b2d2b513c605940e8834d16a602a416580d710722b7c1978185172e12d4348813d250a04c401f82658d5621020e8d2b513c62b7c16580d703562d4c0c28b97096a11d40e8931112d107465ce8b5301ae2b7c3c483ef172106ae1a6816581520b2c06b81d113c609fc23481ab00064ad400b8b990a1e12a42558b7f094605945988b96835709944b481d113c606ac13f84690596035c95a821505b22e645ce8b110346174c34187ab140e1df46b78b9684ff074413f89e283a32b7c0e88327029d07460a0800312d20b8456f80a914b63bdc701820111023a6474f824b03a2073c75a880903d508c611982311dfd0f6e22a887286d3169c5ef42c38152211c161433191e20ff44f14147866207ac28c81471fa238943f685a706d23f0459194c686d307ac74f8e250ec207fc7cb41479d3e051c198c3cb1fad051e0f58e250ade1d847cb833100920da47e783c51fa617b40a3436983d638943b08f970b4e1fb446e8fcd072a52dc1ec840286630cc47e6839506d10cc60f58e250b4e14643f6833086d304647ec414790ce051a198c02d197507ae1b4910b03d60cc47ea436983d615bc1bd41eb9b4607ec73190ef04023bd4816804f218a02dc5f194c509d21ad435e910d22da1ce466e81eb06d201241548433213610e487e40b98b0602e21e5c583000602e21bdcfd52216148477a837b20d212cc731437ba2163bd47ea878506f640b42908e63016e321a1bdcfd52216148477a80371a621e149ab85ed21f10cc677a8583000602e487785231a16398a186cfbb1db608d4859430b9d2208d47c742fd83621232144c2fb231a0bec14442b58b061ff207ac0f505690bb6161817a838b4c040e241b3849634d20bdc669059620b46a581b3256a07f417e81ed248a000c155830b02f60bb41698b8105a625ac1fd8b9c82f702b4615817b0ce90c2e00182ab26ea524a161c2ab00060b0c26a86f9129d0aae57f858304d20b0c5a882ab0e990bf694983910a864a5a161c00315fe0b0c9b782d312590b0e2c1800315fe0b0c155934a8587160c57f82d30d8e0aae2c9867e84db160c8e6874c84ab022c1558583015218fc2bf8003012e1894423826d100215fc31f80970c7a18c42658cab0c4a165c2c180a915fe211c9748255102609b412785b90bfe080a045c39b0b06000c04542ab873e160c31e94bb0ad2160c14fc003058509e600b8ce684a714140fa8b2e83e3005c2d740eb88f2496a05cc08b15fe233c1e383f10afe005429380a90992106c05c8279162617140e494528117022c14f839501520bf4045829f04060f1c1be88590889022e17e808b016b19b433286730152080c129871481170dcc045852722d5022e05480b501d6022c1b98226811715fc1e583c715fe005429380a905560c2c0f88b13011507c605480b5816a080a045c01522ee06ec186857f0152022c31686390b42071c44283a50e9e09740f886b0861b15fc054839f04061f042a392b909110c2e054867884f316ec3a384e518120e1c13c42fd8a4e0dcc8b542df93da280a0a8c3c124b503ae16f846701720f2416f8003002a010c046852701d60e541e3881b0b0624ba075c2df017202a41e48003002a023429383c702a224bc58580ea82a30f1c05c80a90792000c00a85270afa230c231815085bf106c05cc0030556160c05c42b39272225c0a742ab8006160c15580d5072a057c05480150a4e15fc589808b038e0f2c916891f04be1d3c42041c784da071c2a642ab8b060f1c00180150152035404685270f3e24bc1e5857f06e605fc1de83f1088a13b42f2429981520472147c00310fd0356147815b0b060f1c00180150a4e02a41f8863f19060dcc2bf82c3117603542f2916108890a3e2c18003011a2bfc497420d8152080a0adc15b0b5a16ac20980a90e7e))))) (q (q (q (ReplayFast.packedGroup 6 0x794235821b030a09b2038c4b70c32099c34785831016192c197813104c601c232fc1471f95196e13183ee8c230474043839c8183030430840d981b200a232cc3e707a103b62c185a30fce235c07684a68cab37e474388091d2106864538fa082c306c417191bc80a7068410d404b8946012a00ac01500a5000e00181608663000c198465180061efa0e3c003038d193e0018a668c9b000ca4942b380060aca16fc00305bd18ee00a88c2844700541114623800633121c5c0030715015e0018056877b000c1de43ad802a0eb21c2c0150709185e0018ad0868b00541a242d780060b5a218c0030861072600181c882ff000c0bf415f8006057a114c015045105a60018168894b000c25242c5802a0b12308c0030fd10abe00a82ae8c1f000c40f460b802a206a302c01510190b0600182c08c03000c3e645ff800620822fec003130117de00a87c0807f005401f45f58006204a2f9c00316c9012e00a804a8bcf005445445bd800616f22f2c01511210bc600182f084f7000c13d433980060ce20ebc01503ad178600a87808bbf0054389445f802a117a2eec0150ead176e00a86a88ba7000c30545c5802a17da2dbc0150e1116c600a8b128b5f000c307453f802a14fa2d6c0030c9d091600a82448b5700545854597800635722c9c0150c2d163e00188ec888f000c223458d8006250221dc0030875160600189b48afb000c4a84381802a0e022bdc015182d15ce00a882a8adf000c53642578006095a2b5c0031211159e0018d0c8ac7000c4964551802a227a2a6c01512b5118e00a84628a97000c3004543802a32aa29ec0030fb9116e00a845a8a6b000c9004529800624ba293c0151109148e00188f28377000c0dd451b80062baa28ac01510ed143e00a85968a0f00543964503802a209227ac0150cdd13ce001858c89e3000c3fc413b802a04ea276c0150f4113a600a876489cf000ca5344e5802a139226dc0030f15132e001935482d700540b544b5802a195224fc0031231124e00187f2891b000c3f7448980061f42242c003126111fe001892888eb000c495446f800624ca235c003126d00a600a802888cf000c480444580062412220c003129510e600189488867000c4a34421802a145220dc0031241100e00188ea87ff000c47f43f58006245a1f9c00312350fbe001892287c3000c4c843978006253a1c6c003127d0de6001890686eb000c4b2435d8006257a18ac00312390bce001896685c3000c4c142d98006258a166c00311e90aae001897a8553000c4a9427d8006263a139c003127109be001894284db000c4be42698006249211dc00311dd087600188fc8437000c47c4211800623c20f8c003132507be001895483cb000c4ac41d1800625720dbc003126906b600189888357000c4ab4015800600520d2c84908de0ffa0c1c74f0d55030604c86f907fa0b3458740b98082089a029c6250c7622a201ec1ab1cb207ac02981831c4a07ec7198e6717be337401e409781660262029c1eb0b4e39941e580b91c7a07ac2d38e650152392c0c18e2503f638cc15481a500920a5406080971cb2146c01e8e6706d61894397916d0e16014c13e8e5b0b6222a20d2c1831c4a337473340b98306389405c8041034a07ac2d392ff1cc906960c18e2503d607ec719853b034a39644038e02834b121c05cc1eb017239940d58e59007a060c7128369034906ae0c18da31c4902e600180b91cb200f40f581ab017239640c18e2507c206920d5c1831c4a14a42f5931f1ccd060e7018037035a060c1e581cd031e06dc73281eb0a3a06ac9ab82630d5639720dbc1eb03060f2c73285a7039a063c0a74183835a025c72c81b71cca02a42b08e4b231e0a4c0c18e671c7a1d2c292863d0b7622c40728c70836f07342b7818f0d5e39620d6c1ad1cb207341c686ae835b06b41e58e64835b38dc0e688e70aae07ac28e85a70ae61e6c37681ab8a3a33ec6a08e02834714643d187310d4a06340d18e4b1cc2389455b81a583f638ca0d1c5191a150596328837905e5058641083971366121451540b38486098c0d181610b0609a4059816506820aac18981a50e421c040d681ab123a241c347832b239a1dd4a26895e835705940d5826901660d041558313034a1c8438087250f4e07440d6858302ca09a4347832b239a1f3c3638b770f1214440db81e50841074600b846909822b8a0d5c0b3047505860b081a282cf3aec7cc82352075058613480b302ca0d041558313034a1ca436c877d0e4a1c342c1832f0d1e4734059816506820aac1348aff02c24d2c3638b770422038430e8a59172a059c25b826f00e106965148343034225aa0d1c0b302ca0d0415585830b46068c43381a503563b847e090c71876414a0d5ca190682160c0e8814a834b160c0d18867143205940d281ab03a30c541958a34835706940a0816504d2160c0d18867120e06840598341055629749e587210e02283404985a303d606ac28e81f11a821b94352854b1bb214d412441ab8b06168c7d28fd7028e3a7c1398fca834b160c0d1886702ca0d042d1814b034a3e947eb81470aae00cc38e8fca834b05941a0814b03d6168c28e81f11a8200dc37281ab0d4a45740f741a382ca0d042d186ab0346052c0f581a503a214740f88037035634c463781ee83e307ac28e85a303fe380c75a80311011) (ReplayFast.packedGroup 6 0x8864ba8202841b065c06082870c0617ec10685d30ca1065e29b8021850e008433582208043030401082e90406004c2718001235217242e5868d0c9604c492c88c901ca097c3a784d302f5046e0438b048183172c8b58041018217ec23040c1850e088204cc86703d20ab2034c5fb0441004e2e485cb04aa004c0348b048027004c313863d0c821a3408d83b909ba0854a3d8563013203048a5411b8b92172c272811a802719042e485cb002603940fb82b88027190410a85cb0c4e1a340cb84ed0bb2134c26e83b90c82172401080bd04ea086400991ef1fe9004e14588870026227214cc08707410a1e2e485cb04ab07dc41f412384ce048a111c1810c1d087e2c18bb6841b172c111420b82622d520f3c15d1719058623c816081ab13ec06a41db8b0629ca0ebc15d06ad071e2c185948327160c8d0417f82ba21120afc1db02bb4ad400041578416065a07cc31f08e5030e5cf8e56800f001c06140f1860e10ca06ac50b0c09033e00b85de811f111c9858cd4811751ec0004015802e0472008c9e101060bca000c0150b0a000406a8387096a007c228858300221e542cf85f707e20f1c04582af0152352c31b808f105a2052047c0150022160c3ca8001015203541c4801f09ea022c6a5928708d2078a008c0110c7e336a008c015000215fc045858501aa0e1c25a83890d2616dc00f8451015218dc1f293e507d6226421084570a86023c32485c7069e033c0c9813f0022526a06ac0150b0a02a431b80010b064dd414f87950d26035419a865b0e65035605480150b0600049ba8795053e023c0f38693113231e42bf85850a86007c31685a1069e13945c98287082e04fc28f847b002a160c3ca808b0b0a02a410692cd10bd022e000858306fa03541de405f87fa053a00ac015003e03e408893f9000218fc04581570c5a18e42c2857f015218dc02f858302ba1e542d880ad0b3e075c0788527074a0c640af817f102a33520bfc5830715057e2c180a911060e2c86a8d0b1cad057612f80010116005431f801f02ae02a431b80f911320f3c1db85a90222017c0ae83e9018e04fc2ae415d8afe00542c2862d0c72149c054808b002a18fc000801f02ae03e49fc8d2c81f3000400a863f003e022c0ab83130b0a02a431b805f0b0619e40ae834f0b520bdc08b80d10c3e03dc07c85b30b56154402381fb04be034c2de415d8002005404585850152007c33c81d729ca18dc31f891f245a12040ab862d0c7215fc2c18795065e167c4188527074a16cc31580d70496034c27841578b060e540af408b8152022c00a40d38016084c14a90d52046483c72b40158002034c00a801e81a716142bf80a902ae16c200ac4830002196c2c2857f0b0602a41a9825503ae035400a84130b7647cc31d836d108e139a029c4f300a502d6342868b17ad017e25b805f016a186400f800104aa0ecc676864927ca04dc9d940b580be18fc25b8583003e00041d9817f19da4f941ca849480bf02a402f88470152022e31f857f0b0a16c4241801e80bf160c3ca805f0766000202fc3bb0a260002029c8b500a60b02000c01f0b060004294847d0c99000657f8583023e022c31f805f0a460c9c0f580b519ba00040dd40b58116189400f8583016a1792045c21f0b0615a42c280d302ba007c045862d0b0615a412a857f0b0a02a426c80b5038e080c287824b1a3d034e1e5801f07364bfc007801101a50576054815d27f2453212ac5830c6218e414c421f8b0615a400f821f04aa18c414cc68d06a5095610f857f0b0a160c2b4801f0152022c12a850306a509562dd86250bcd087e05486370b0a15fc31f86390c5a087c045c583011615a210fc5830796136421092b9074a02d49fc85b30375056e6a687e481ab149412a40d387b6160c0548b3f06a6190c31686390b42164ca0b8417198d007e256801f02b6160c3ca91d50ac5007e069815b01aa02a400f8583229a1e5410181c906a2087a122c55b1ffd087e05491ef236618b428f415b895a02a4069874f04be02a406a801f02b645343fa817ba3de0ed20adc609127647bc08e80170f5a210441440d58c7e0354054884681ab007c0ad8da301a9056e1d080a9062218fc29280a90afe117c0ad85830f2a0b0c0bd415b815218fc02f801f043e02f40ad863d18325214054863f10e1087e2bf80a91fb61d3c09c415b9b46056a00fc01f01a702a4188408f8152087a00fc0d3011e505400f421f8c6e16a2047c0cb0531007e0548609011e0c3c00f825f0489007e2b080a9043e006400f885c848b02a42c18244861f023c0548583236609163a78794811f023ca46808f0152226404785830152080c2fa92e12666134431c848a811f02a42c1808f0c2a16fc31b820301a609142fa85a123de04741879332848b097c2d493b081a702a42c182032366096a047c0a9048a211c12285830f2a02a42c2863701a60394286808e848b02a42c18d99040619a42e9832f04b617d4328861b0c7209143154669869e0d4412f91b30501196e2c180a9030202b490d879488b7116c5c144ad87960e820d5c7bb03550cae1fe84ad06e909e61798aa5172a2ce40958a5883c7213c0f141ad8df20e5a0abc5830b9218942f3829e80e3160c235826703ca0c84038832b0872130413c81ad02ae0f8451487210e2e4dc432d40718cd201c40d6466984ce)) (q (ReplayFast.packedGroup 6 0x1a3c959858304c6026c1978003041a003408e8479233e0dc40fb8051003207cc60a81650fca00da028c1f9229e4a9a006d1a90ada070c9c94003898203f41a3868f0006044c8d48c0302124f3c1cf8345043d000e34792b315fe20fc97984a9096e1304165803703fe160c0068a250136168c70680ed0512000c178893b05be03840aa8655016e0c22001c83f0b06026c3478e0d03fe4acc57f92f3095212dc26082cb006e03b4144800307420f1402980510b1e038c04793cb0d0a1ca43be87b900e2137c57b40519c1a160c0068a250b460554104880902ce3b0c3da8f9e806f014c32782d10bfe16049e587290efa1ee450f818514f5000e16e81ff059620fc2c1809b06264bcc57f868f256611a40868479022a0adc07680030c9d009e132832f027a01ea006c243004e38ac0068fe900a200dc7f880611d5100de0138583048640146278faf0eda3aa2006c0b3001a0834131930b0a8e01740a8925b272611e41b982270239009e2d1809700da160c0138f1900de0a0c0068263041a018c840855903ea00dc9858373096602dc030833d0fe2449445d82eb02a246bc0e9406f8d1e4acc03680270b0639fc0068263041a3c6403180fd056a20fc0378061068e0ac460a937f06e244942108019229e0542037c00d041a160c0138e7f1e32018c03091250a8e01b41d194b708ee061ca6b8181090e045a036c58300c60e8c1e840278b46018c2aa800d0f6a148477380271d2210249ff86e6804f168c031855500da07540e68583001a009c0f581f50f6a099c037830d0a42005c2b8832f0f261e6c175870b0dda03149588f0907922e82037c017284101b62d1800d00c61ed4290806d05420a4c03791970f361bb43708f1b1d223b6c0d48efc80df168c006806300da0a4c150802703d61ed42c181f506163c6c3a18eda80db1ed477340278aaa08cc01381d500d70a7401c4063801a160c03190e9224e313c840806b078a44f40fa8f1900da01bc7c780bf1bae33d419e8293035242ca05fc583016e39fa037c2a1099901ae0318583223a449c62781f50d5d018e0318c4f0b4607d403585571da601bc698406b84c607342d1852f0455018e03182351e0d018e2d18f071a6214bc37585530aae1b1483b8d1700d6467473a400d801a160c952806301d6060c006858307a603ac031858304c61aac0ff8283016e122405f85210966321c80740bf806e42048228dd719ea013c275833d02861afc3f890b3017e0bac39a41838b0607d411a8c4f224d03ae03181cd01d63c1c131822b0d5607d2075c00d0b064a92031c0eb00c6368c754406380c6090c7154063848600342c1900504c60f4c0ff86ab1f363ebc027876c801b00342c180eb04863aa471583c51fe207fc7cd80630f0a19048034063809e02dc01682611a01003603180eb04860f140068e070442060c73a400d80c6003411a8f1b0c8206f2006c0630a4203ac1218263078a168c13a8027030602dc259855306c6003483b41bd80c6148412185a309fa09d46a0806f8dce1e5c2ba40638b46025c2c180eb078a449c73f8f1903fe4114027806f06b2090c80281bd016e386c07e826306e6092403181410d6a1ae434f86c3017e1f1c07781f50f0a0c2c12a83bf061903ae2c180eb07a10a0e2c185a31cfe30ec71c40eb8b0607fc1008263191a1aac0fa8275050602cc35783a1073638ac0758f9a8507160c2d1911d20de30ec7f0427584c608aa12ac34724a9092601694108457160c2d18f191c0e3aa401385570aaa191c76942219c5608d4703420d8486080a0fac5830486235a0eed0d11f8a43a40c68ee682370e8423c919e81d70e545f18fe080ef03ac021852b0236005c2b481f5073e01dc0878c030a9603741d785c5238d01de2b481f5073e03ac66e820324b601dc0ee41f582260444075804319ba005c1d786070a9503ae66e8569279e0e841cd80eb0405046e08d856883bb021c295930108c501de1e483a080af01dc02b41838a4208aa01cc1dd1c4600e472683cb1caa394c2d3820d007239341e581dd03ea39542aa81831c9d08362978e0083eb38040ee8e23007239341e58e551c6a155c72985a70a5d077601c8da31c9900e601c8e55038f2bfc000403980720d940e3403983f60d947188e531c02393401c8368838f388c700818d1c99065e95487c517a9040e14c887a81ff004c44440e581c62b5c23a83fd15fe2b52014c1030b3e02b40f68bcf07e25394273842500fa03fc01480e503ba1d3a072c421050615ea071c0e30d362b32071cad508ea0fe41fe8acf26162b5a060c23b13ae0fe41fe89d126162762045c587049101d6088854a80d346a406e8cdd00d2098c10181f9070a173429583a1016501a666e91a90d1e037498085830222042c0e380fd056a4acc10180e303f24a9c0988d730352126202fc0130c11012e34684810ac64acc363403f943e017c233402185d2004c04583548027004c1728021023a0a1c03440138026138c025800100261a3401f864b05d247e201fc04b00420a1c08e803f0f29012e14385c90b9617ec025858901ca1e52025c6030002030400985cb0d1a192c110801300021a34325861b0b961774251828700ea180c01080c10b92012c0fa84d103d214a203ac0010182004c2e485cb0d1a13a40cb86030b82134c30d820d0442012c03a824b258d) (ReplayFast.packedGroup 6 0xfa039c4b715fe000499380aa807f2bfc01f405b83620b9c08b403f807e053c03981db01ca00fc02d8213041a4a1c9ba94a301660ddc0a1844901ad01ce0398cda811701ec7234073807e08340458141050e016c039835104be064c109813701661e6419481bc826f0004055c3b319da1a7425b93e5026e06749d9408b807e01cc1a6889903a901f6009869c80e70c4c039805b01ca4d3c39486d903b600fc106821f02a24a1c1b780b280e701f40ac827e80cf33dc10186630ce6071433b405b827200fe02d8213007e24ec240810280b700fca3d893a807f2bfc02d868100ce06dc03983650bd601f41068485043e11ac30e87770ed602ac1d183f107ea1c5c2558471007e076c045813b26da0b1c23f413b833e05143ae408b87620c4c66d407d841a084c000815f00f601f2039c21300e601ec039800109820f32039c05b090a11ac03381b7095611c41068213043e18740cf877b0eee1d9c380876b01560e8c1f883f50b1653cc23785d1080e200c226837702f20fb40458073048d02ae094846b0956083410987bb091e11bc202837d1a71019e02d8485041a00041d98067096e0f32033c213041a0ecc055837f08d611c4000836506e60dc409d84b90a0e153410f84a9080a18743bd875f0879016e2f583fd15fe084c106805b07660dfc0558aef054a0d941b983710276141c2a684a9080a0f24a79867b15e60e9c272843d00ce1d6c2cd876304490a9600086570419016e57f805b054a03940b08212854b2bfc106821300b6528c0ebc34103b5016e57f83fd15ee083410983fb0bd62bcc02d8341074e2bbc0eb81db07e20e8c3dd807b043d075e20385d10ede1dc43b38707089a0d7ca20817906ee4dd4451888f1519016e57f85eb01ca084c000805b02bf0cb40af84c103ae185403d92dd0799016e57f83fd15de17ac1d38af30ba22bdc340821f095e016c3db83330ede16942f8405b87fa2bfc072805b19b5057681e801d02b90a7e10086a68533491494b8131247508ce367825f04650a3e119813284e7191465685b2845b02fc04180fc83cf2bfc0dd417f91a20a84117415d9046169c8904157a7020922099c6350ea9028e00b84e080f701ec19681d700f60cb400c817f0c2a008496e81e680f713040a580a3256a05740998013045a079c0ab8867013a06ec0018635045e50642fc8169086e3394468929d00f622920abc14b0146055a116cda303cd04ce1168201026508b60a580a302ba05940abd2b5023d052e26092fb2411028e0ed859f014608ac00a839503cd04060f683a880fb0fc40ed4077847e076a036c14f07fe0ff4507405980320fc432080768033004c98080dd09820f1425b84bd0c66190431e806d00b201f435681c500320e4422a8097045a2944433818f0a0217b466d814b1fae3bdc8788301205d00663198627096e004c980806d00b2006403e81c5097a190431e805d18ca120c5c1822c80330f0c00c854e80fb0f94a118be480b3190403b86410c6612dc03683c5097a189c31e8013260201f4296805922d60f94a0f407d8742004c080807d182a1d3c20982dd02ad040600982730b3e0f9c2098bcf02ad021e21f837880db0f1426084b7097a189c31986410c7a004c254839b010e0404234806d10ce0b4452c8a5d14323d4466d8a4082030e6c1168a51170604042a4422d8dd20962043c09700264c0429685cd02d616ec2dc92e90e0a116c043822d17e628d4168831d143101de66d81da8007000c03b403f800600fa0d6c003035902d600180b48517000c3084029800600a2081c00302050a260018330850f000c1594283800611b213ec0030c45035e00180d68393000c0e4427580060f8a0a7c003029d05a6001816884e7000c2524267800620ea132c0030c01098e001888084c3000c25d40a38006028a12dc003051d0966001842684af000c19c42558006096a124c0030d81090e00185ae8467000ca19422b8006165a114c0030af90886001856e843f000c2b342138006158a0d7c003035d083600185288413000c29141bb800606ea08fc003023d07e600184e683ef000c12c41f5800651520f9c0030ad107c600184ca83b7000c3ca41d5800627020e9c003088106f60018aca8367000c4e641a980062d2a0c9c003151d061e0018bb0830b000c5e54183800628020c0c003164d059e001827c82a3000c139414380062bd209ec00316e904e60018afa821b000c5b8410980062ad207ec00303e103b60018a9a81d7000c4d840e38006237a067c00311b503360018bd6818b000c4fd40bf80062812059c00315f1026600189fe811f0c8c1688a4f063a159451f4087804214b48f985cc80eb166c066860a80e3005c03a406f852e084a036c191285d01a6001808680c70afc80440618222010c2a5405980420712028cb2b007900ee1188ea08007099c001403784ae016415288c8804f3ac414d8e86801b21543bf40038486168c04b883f25e61a3c95980fd068e0ad42c1826300060f4c1eb819303b60dcc01d85f9004e033c00c8832800720fc97980fd15fe1a3c95983470b06098c25484b70982000c320800d059600dc3958867007604e49bf400d80061904260883f25e603f457f868f25660d1c2c18263040601a408e846908f2467c1b8803b045204e40d980988007130425b84a9107e4bcc07e859115fe))) (q (q (ReplayFast.packedGroup 6 0x12a4288818101bf33dc14c92da815f03cc34b815302e6049406f828d089d021602681db002211a492984b1015e120409e80851f4d02be23492530d0e4904042c7790df60204114404d81ae01340dd808183b6000c615820504721d3a026c6fd0e4e49f466c82a88053076c00884690252020c240847d009a17cc154813903ce0b2c0148892809b076c0088129010611f40298481024611e4042808108d204d409d80af009a0fc430e925307461ddc3b59287035504ee0f7925305c104d609481c70402044c01f80e1045e028402440af80a6020c0428081009a494c114404d8ba2059c0f28493091a49f4392876701e6013430b8038809b102c057804d089d04a60ed8011025204d409d85f313ae120423c812313f21e2401f413b83b611f4008413588fa086a094c1db002211a426a81290476082416692330b3e04d2094c4d503b611a409480c109aa0ff49198209250e07d209cc4d50106076c64a841103764a1c16b4135895214fc13e412987fa035a091c469045a14d42fe812307fa494c10e412387fa0742022c24d00820444624402d847e071c00181eb007a048c01680450f5e40ba022c03d03d6048c016823f0f5e01140f5803d024600b40018811204901160f5803d024600b411f87af008a000c0ef9030824708fc0e380031dee3ad428c85a70ddd046e3d78ec281cf2bfc2ce82010b321454073859f02d1039e073824f0402071c46986411411039e6d181c707ad02c60e38bb5200d004612f80e70022046c18b80b115fe025c1fe8b3909824bea058caff012e0ff414240118236039c058801d0bd60bb404b80030ca61c8c37d8aff03e630ac00884be81cf039c57f82f281cf0e5c04b800307ee0d7461580ad02460c9418b82110866052c10b80e68247000c04b80b1072e00742f582ed236a0fdc1ae8c2b040a1c8c37d8011047902c608d8123046e004600e85eb05da28a4394877d15fe000c094801125f607e40f94011838e00742f582ed14521ca43be812907a62bfc02980110162025c09d832b051102c604b801d07fa1ee4058412995fe007425484c100a600443dc843082472bfc0f9811b15fe000c61583f1250e052c09182f306ea12441084123812e2bfc0a5801d0d020ff45ca828513c204a454384af104d046e57f81ac82032b9c07bc1c70006063c70687af09ae188206ec1c7222e30bc7ee40db85fe3f9201dc1c7046200ec11b8fe2814b000c5f640a183b6093441b84c280ff2bfc31a92bd0a5617e42f085d5001e1194974859f071d01560e3865f1dda08d4878401d95fe007201bc84b21d90076141827f003900861508048800f001c33c861e803b0a0c0e3805500260074010825f0aca226a010c28300aa00740e382010026368c5968b3f0bae1a34a5c805f08d200843ea800303b620dc126869d0aba078c20f903d104600dc73c401d800600740ed8c2b03e5007610081c70026368c5968b3f0b9e1a34a5c805f08d200841899323012e000c2b2801d01b601040a48123032a016c00880f107fa1a741ba821122f60b6202dce0b1d72126a00ec25f0402368c00981c70aca2cfc2eb805f0006048c02d80f70e9240f443588231cf20074078827b040e41ca031c0a511a1017603190ec80ab0a0c0018740806f076c11f853b1b7900ae101800395fe000c02e8037000200fc0ff81fb028608bc14a802b02620592015c17f03420692012c5410a8a1622001c037000200941a0805503f6050c94e80030056010c2bc825f27fa235c050836b0bde4e0439c82a70d660b52001c05500ba009401b8003069a0eb202ac05d004a0d3c1a8834d006e000c02a807f01ba089c2b98361056218a492f40dd80fe000401b80410086120423d9293014101fe02e80250002000c1a6803701ba01fc0008227230a0b14241837103f60f54320853080ab003c02a84c681bb0174012834f03f6037409c8361001e131a06ec025006e00042a080dd0289009602e80010006076c12880250222131c03fc04307a100960ff805f006e00040fd814304aa090c0ff805d000601fc0bd844b23561d2c44980430049017601b805c807700ec7764037849607fc01b809d908e076a01bc24b03b6133c17d81c906a222ac15884ef081a000400183d1006e11dc1ca91b280bb00040fd8866806f092c0c888ab09de076c0e481f706a200dc459402f83d200fa003c7f5007d000e0fd81c7000617b40a182cb0fce08bc4338135245a235c01786dd000e046c1eb40078a8e017416583c5072a199c1c8800717b606c40e48101105900be4b885390d721af435b86c30e721e443728cdf081e0bbc2bc8fb11d560f14017809c826b17b4001873b028502862bc88d70fce337c39c86bd0066183436e4003802e17b457f800110ce02841a78003018e03bc08d842e80072bfc00085ed0006235c43380a106a20f641f383e90dba1f9c9e386a10e5e337c2bc81650a56046431485db073d02862f68aff0002219c00b80a100060edc57f80010bda076c9ba8135085e0004433811b8c820592001c00315fe07ca001c003023505164338351028600fc0a280cb0149000e00185ed078e0dcc0a18227014a00fa001caff000505461f48674828b050c433803f057a02920a1c1ff11a104ee1d981f2827301540b6405787360f9c02b413797b21f5c88040e59cf2057441140b39592) (ReplayFast.packedGroup 6 0x1d603a8108812301c40ed407587fa01d2038c071007d020603c801902c501c603a808104c201c2040c07505c6211c3c3831310c61b6c1fe80ec80eb09a4431803f08e201d41f982d30102100c20883150956022c20d408188e24d1a03ac3ff007e0b1c24f831b0db60254201407187fa03aa030c2f7003246ca02dc03f181e00640594057807e10048d58136808b0cf48a84041807200f414e82911c41006601f80170226044400c80450082368c96693f919ba02e433881fb09f2145c27d92450312498402b805b00e2004412f8a271482114c420886d1469016e05681db0372025c92283d107661e1c90d831304f2016c0788271012e0ff41c640578cb24e7a022d3450032000c0a7837907fa2bfc52c40198032015c23e84810222044c01f8029029e047c0f88045015a167c16780410a361d3c5e7401980c2015c23e800100520444089807507ae047c02280190082350a03ac05708fa00a40888043008a047a030c05708fa00a41f8811e80af11f40008029029e120423c8113002e00fc02b83d307ae0dc41ca84871b460204030820301aa02441d9806d03e2078431d843b0b160ff451693bb14ea0b3c07a40578126005c320805700860dc41ca8061078a01d202bc0930c82076c1a88017180611f400080290222044c01f83d10f0e1a7408f80a10156015c33840ab8242030c4418d0b01b5028600b80cb0bc64ccc09f81508127076c08881132435020600b81110d9901f600881da809b076c008825880971f5c8034045815a167c06383808053012c0ed8093012a00a405c8041022201f40268045098e0624420407d812600a405c809500960c4c4e38415094100a60258481012600a403e852d040248b40408085a63e3fd2040c04b01260254240802900fa01340ed847d010a099203ec1db01ce18d40e2404d805a076a014c04b01260254100847d00a611e401f8da301020284014804d1dd621ac211807c814300fc19080c08127012c0ed8093010a11f404a803f01020822049c00304060254049409991ae1f9c3d784a68127012c01f809308fa0204104803f0226076c0018c2b015a02842618305080102061938080812711f4025800304060254049831301420204115820881271204025800304064c0401f861b05ba045408981db047e4d0446381008097336c194804a80fb02d401f4073847e03da027c1c702c9012e171804b038e02ac423404b890206c4349847905c6211c03e847900960b8c02781b1012a368c0398671038e19641cd4073838e368c01f81b100060bdc33c93bf00e6034c06880e4809f12040d8869308f2211c027807d80fa0bdc003407d807e02540018c03021604bc999884300f9013e0d88095009e097c049404f81760bdc9df81c71b462cb401f80b5015d012e3498479012a071c02581b10902035c01f804f19b60d3412f81fd04ae0bf403e8da3012609cc31785768127088c338407d838e018a027ccdb0d26071c001834d0c8218a414c82328097013c042804b08d2120466d80d7007e0c4c25880e1012601f408486db01d9024e07e86db03a501f60cf80830126054c36986d501f21de47d381a8809f012c23c80950366031424080d7017e05bc0398098809711f412f800304b6012c03e8127063e097c04a803f009e2acc26d80cd0a6a2f1407c80e10fb5013e12f869305c6211c06782c705fa00fc025807d063e071c001869d01be0384005810b025e00fc0e38a0902ca0b3c6d1804f010609ba027c1c700063b0c78e8e0b0756013c24d40df81ae218c136812b1779033e0e380ab8006190424b820280fb0b1c0258479000610e45a4808305c6211c5a0803f01c201f409880a5248a058c1678b0080fb2d043498b45038e1a740058b472806101c785404b812a012c16389ca8097097c13180950306086c12f89af26561c0c38c82070d26071c055804b00fa22544fe40ab812a060c23c89f904be26bc10d932b0e0e162c19b8693038e000c50186810ba2211c0bb861313fa12dc34e80ab05320a3a066c19b09020f8205dc25f113502d619f800a815f071c001926f00723224470409584c200440e3807a810b000ca48407b80f606d2040c02903b6004423480810596021404a848108f22f141368b6106962ee204ac0d708d21a1c55681db07fa0aac94381ba810b02040ed8469000602149298113007e038402480a1185608a2042c0810402014c01481db0022071c042848108f2044c16e8b73007e2c1c07082c900160124599864101421d6451b81c0810b076c0088053010a0b2c11f846906861c943b38711012a120423c82dd019a2f3459483fb032d02560ed8011059611a423c82dd27764f32042c2cb08d20794240847905ba0f842c693cc8103014c01481db002211a4042808103ca120423c83e105c2174430b89b2810300a40298085009a076c008809508f22d9c11483f101020e8c37f871f0f764a1c5b64095812a00a40298085009a076c008846907f61a241a487250e521c8c3b386d90df60204240847917662ea42e880af02ea05e434b841d029902be2e888b9117a014c1a487290db21c943d38767038e000c05d80af0952144406f8b16812b00a40298085009a076c0088469038e000c0718167021a033c240847904ce02d406681850e4a1ca439185d10ece1e9c36c86fb0102061c04a80bb015e)) (q (ReplayFast.packedGroup 6 0x1abc04c80092239003e0ff8013002e006402481ff0026003c00b80190c8202a400d8c43039a32348a884f70dd61cdc01087b1086a3afc0c69042804302a400981ff09ee02640049034803702a40e6801b11b21abc88a401b988602a40e6801b01ba337c39c89150dda40fc6988ebc80371abc27b9032802f02a401f800b002e014400d818d00a9006e00582f8802f02a40e6803f0016005c010801b061a0a6c18540218016009c11a8bee8037076c11f8c430f5d005e01f800b002e13dc3578984802f002c3578aaa8027003c0ff80a9007e002c0e680130042006c022879d031e005a022c00f03fe004c010801b015207340188045002e076c3c2809f09ad005e021811905d2005c96e8c0315fe083c50e4045815200fc00581cd0dd2011427b8508808b002c81482972031006e01f800b039a288c00d804509ee01cc0ed4045801601141518106808b002c02340218042011202acdf9053637fa028c00b1b9d0116009800f23ea1904051803583b602ac197401383fe00fc00580190026288c01a803b805201f201ac03f0032006c28e800b09ee461c05b80268037002c01e82a3052e383a009c00f15fe004c2da80830b12006c014800f002616d457f858903b6053c2cf856a8037190430180a900fe4ba40d783d2801f07fc054803f0016073401a800f069a00ea007c03f0036003c00c804500930e8403e4045803607fc35780ae803700fc01a80a903fe002c0e6801b00770dec028903101d213da01ac00b00dd006e00d802183b60064021800b021e005c1978853012652c200dc03f001f1f64005c01b001e07340058021001600fc00780a9090e00d2005c00b04be07341a7835104920184140400b8016006e2dd800f0027004c96e400b8016003c00d81ff090e02a401f87d71df200f40f5910f046a13dc81840358fae3be40f5818b221d002e00d80a9001e07fc0ed800b0086032c0e1812d0cba199400b880a8017006c0ff81db047e0b740e68e0d015200d40b2814f008a1bac35d800b039a38340548165008a1b8c8b685a71d064f54824403585f613fa005c00b1d02532c8234021890e02ca00dc03f001e0f2c24381cd00ba0afc775818b21d5003e03a823f001e00840ff801b0152073401d8785031e1bcc26b401b812246ac01f81cd004202a464681ff059601d412f800f0136015c3a588c1006a4544375873705d22bfc00d820b05a2093407084c3009210ac1918d57149e090466f805480af02a40e68057003244cc05884188137024401f802103fe003c04d874b06ce029c15180548137024401f8021015207fc03a800f016a4ccc597850b0b864d040cc830501360972048c2dd004301d412f800f039a080c00181ed007e00848d580190e96303c304809106b61f9486e40b586ce1982058c18d015f447c73884f7206d01d6131807480ab3cec7bc84f71c2900ee01d805480eb003c0ed91e5039a080c00180748123157c8794075829e01d40434021807e00840b182a3039a3062011c5a70045003e04880cb015e0aec0ff80b50e962cbc99991ab0a0a0bec0588c2b044e003c1a68019007e110c8fb8393073a01f42d640b585ba02ba058c275015f024400c83a1026202440e6820304a60064113800f015e46cc1b040af812200640e68203000602bc05891ab105a22b452940b1839a095410140af812200640e682030c121d2c16d8254812304c404840999dfa381427b8eb6812302441d08091013202ba048c091069a01f435780af81220d3473881cd006a447c0ff9037015b076c04fc23f0f5d026601486ae8123073401f82bf038e017486a818d1dd5020e00985f880430a74010404f839a0cec5a6404780920a6c80a402b809e00a437880470056020c70580b11d5a00fc0ed823f0006073c08d4047809e00ce12f80068057013c014802b0402337408e402b8026013c0148003000205040488635026218a4015834d04ea08fc19782dd01560e743de803301320d3441b84c5042e09342da845d013e17a40cc8105008e0362055c1310c6a14ac04994b1098a08640b5409382fa062436691f48123013c041800101220c9c01f4091800620bc3c28e9f00ea08fc0c780310f5d016612f806c809f007403e8093000201f40f98091002206fc02c804e812708042f5814119b60d3ca298019053d01660f9805903e600041eb801100fa02440df8003099209244334091918a01642b24075800e076a031c063149501c622288cd0a7a32542994063950633f45164007a60a000434981b104c20b8c0b0807119b61e1c03082fd00c62874003807500321a9a03ac2e30f0e018434981b104c205840388cdb260a000417e8063143a001c9df81fb00ea0b4401f81cb01a603840054007812248b4003875504d6080a048c03f00324ccc12287550ada080a03ac26103fa00fc6d18203270e4ec409982450032001a031c03f00c20b8c0d88029023a266405293330ce2018a038c075042901b657f81db00e2024c036407585ca05c4240881d02ae0a2a038c09100e201d2048c1d7153e336c0eb8a9f0652024203ac075156502460488aff00d9024617181b10122028600180fb025e045a048caff0122024c05083ef15664da44d78083033600fc54a82c910c5028603880748127000c2f580928123028454e8aff01222a62050c5eb1416000c049c25b0039) (q (ReplayFast.packedGroup 5 0x11f4240805305ba053c168806307fa01c2005c2e30742002c02182270402003c0058005028e043c36681891fea02f2007c00b001e121c1d0400f8742002c021810f01de0ebc0648841049a076a005c3a1000a080429b91f5001614ac01a8147010a02f2005c263000a080429b914703fe00fc11f800b028e100417a8323009646ac07b8aff0cee47dc0478a471495002e0028e0d047e003ca10800a801f00148fa8841185646ac21681e6801727c40aa87af1f3d00263a7806c800b00fc00580090026010401f80090026009c00c801f000a097c0e6834f001e00dc00b8202801f001401f80090026009c12f8031001d004e002825f001202740e680090406001412f803f069e006c009801f006e005e01280610111004e01f80190042005c001800b000e0c0c03280128037000c0a7803f0046047400d8031800e0462011c03f039a002c04680190089001601f80090046009c00c801f000a073401b8203014a095402f87e503b9009e005804e80470014004803f0016073428e82030006008c0178019003e00c467d80270dc608fc3a786f5007a0a74149849d213a09dc826403d839a00f414b8c18807b002c3579088806301ac01e4027804e0734005914d005e080c001803119f61bac35d860d008e0a5c14990bb07ba0f04972404780620734101800319f61bac35d860d0e6e002c8a6802f008e0a7484a91dd2139011e001800b211642241e0835b25ca4232011c1cd0012002c0118046806f002c0e68883006e063406d4047839a0024101803f0016000c0a781cd0fea18fc022c5a70349008600b800b00720a847074005801200fc0058005004201060f5829d052e423a010c03f00160024002804f00320734010400f8016212c8754005839a00241018003007e002c046800f008233ec37186f503b6095411f874f000a0a5c14990c71dc233048294005801607340178069007e0734005808d0fca4244002904a804f002c03c829d0526425a007c009007e002c0e6800f00722e7c14982a10a56020c7208e0f0032390c0348641260239140b5842903b1003e0e680090016003c011c0190043076c3a7817a80370734005808d1106062c01b401785260a6c0b1401380163d3c150908a801f07340048203039a002c01f808d034a000c67d86e50d4a00c4011400985c6004c0ff80a9007e002c0e68009001e00f40c782970d5e38fa007c0a9007e002c00781eb052e3b6c851818d2165003e62180a9001e02b426b400f89ee1abc01f800b014e0a5c80b4009802607fc00b800900361abc0078e6c80370064024400f81521abc04c818b1cdd00260ff8013002e006400780490152) (ReplayFast.packedGroup 4 0x38e002c0038001000600742f58011000a00240d888470f0e005c050838d0866081c00693bf002500360018399007d00260008003003a001401f82cf03621e1c050838c800b0014003c0330001001657f8097000600ac04a83fd13c1000e57f800100b2053c003808680032bfc000800b003201dc01f804d001a47bc00a811d000607ec6d18cdd103a19dc67b8d231fea02f4007801b1461000e005801523de003403b803f040600240018255020628c4002920d01790066010803b08d2000401f801f001a00640fd80671462020401183df05a1008e01d803f01c2088200cc01908d201dc101800900b600bc12a820a804300ec2408258803f00ec12c4011802201b2003c23f000d006e016806c802f08fc17e4005800a3f02009c0051f45003e77081eb218e068c85c400d801600340fd800f005200646d1801303b603fc33c815b0fca069c922929728424b02009c019007e11a4040802915fe11e433c822101c20b44045867d28c619041c1400f8de2003600581db0406000c0f6814f001a00fc00784811461003e002800b1115003600582030006076c0f6805f0fca1d3c00280391f8a3f1c7d18e9d08b21464006400b85c62bfc026807b05c6002c01484690596)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31324 : (runProg 6 (evenMask 217) (s31324,get4 s31324 0) p31324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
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
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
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
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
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
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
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
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h58 h68 h70 h76 h84 h86 h88 h90 h102 h104 h106 h116 h126
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31324 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4142,Z7288,(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z5187,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R Z5982 u68 68),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨Z3110,(R (R Z6719 u68 68) u70 70),Z3110,Z3110⟩⟩,⟨⟨Z255,Z4494,(R Z7486 u116 116),Z255⟩,⟨Z1273,(R Z5412 u86 86),Z1273,Z1273⟩,⟨(R u76 Z2288 76),Z6128,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u63 Z3269 63),(R (R (R Z6882 u58 58) u68 68) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4785 u86 86) u90 90),(R Z7722 u58 58),(R u79 Z551 79)⟩,⟨Z1481,Z5594,Z1481,Z1481⟩,⟨(R u113 Z2529 113),Z6286,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3536,(R (R Z7000 u58 58) u70 70),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z744 79),(R Z4887 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1798,(R Z5766 u36 36),Z1798,Z1798⟩,⟨(R u126 Z2790 126),Z6539,(R u126 Z2790 126),(R u126 Z2790 126)⟩,⟨Z3764,(R Z7151 u58 58),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4270 u86 86),Z7341,(R u65 Z29 65)⟩,⟨(R Z1074 u86 86),(R (R Z5337 u86 86) u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2131 u106 106),(R (R Z6020 u68 68) u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3164 127),(R Z6751 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4568 u36 36),Z7592,(R u79 Z334 79)⟩,⟨Z1302,(R (R Z5466 u36 36) u106 106),Z1302,Z1302⟩,⟨Z2343,Z6172,Z2343,Z2343⟩,⟨Z3318,(R Z6907 u70 70),Z3318,Z3318⟩⟩,⟨⟨(R u76 (R Z617 u68 68) 76),Z4808,(R Z7768 u58 58),(R u76 (R Z617 u68 68) 76)⟩,⟨Z1511,Z5639,Z1511,Z1511⟩,⟨(R u49 Z2548 49),(R Z6346 u58 58),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3614,Z7040,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5081 u86 86) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z5818 u106 106),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨Z2855,(R Z6590 u116 116),Z2855,Z2855⟩,⟨Z3832,Z7189,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4330 u36 36),(R Z7391 u58 58),(R u65 Z69 65)⟩,⟨Z1141,(R (R Z5363 u36 36) u86 86),Z1141,Z1141⟩,⟨Z2189,(R Z6052 u70 70),Z2189,Z2189⟩,⟨(R u126 Z3222 126),(R Z6812 u68 68),(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4638,Z7638,(R u1 Z414 1)⟩,⟨Z1388,(R Z5518 u90 90),Z1388,Z1388⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6210,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3373,(R Z6930 u70 70),Z3373,Z3373⟩⟩,⟨⟨Z671,Z4832,(R Z7851 u58 58),Z671⟩,⟨Z1606,(R Z5689 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2633 113),(R Z6440 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3649,Z7070,Z3649,Z3649⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5112 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1913,(R Z5845 u106 106),Z1913,Z1913⟩,⟨(R u113 Z2955 113),Z6624,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3903,Z7227,Z3903,Z3903⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4402 u90 90),Z7435,(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5392 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2237,(R Z6088 u70 70),Z2237,Z2237⟩,⟨(R u127 Z3248 127),(R Z6834 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z478,Z4712,(R Z7679 u116 116),Z478⟩,⟨(R u76 Z1430 76),(R (R Z5559 u90 90) u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2502 u104 104),Z6248,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3465,(R Z6971 u70 70),Z3465,Z3465⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z4861 u36 36) u106 106),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5734 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2733 113),Z6498,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3713,Z7114,Z3713,Z3713⟩⟩,⟨⟨Z917,(R Z5153 u36 36),Z917,Z917⟩,⟨(R u40 Z1984 40),Z5918,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u127 Z3057 127),(R Z6686 u58 58),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z4018,(R Z7254 u116 116),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4160,(R Z7292 u58 58),(R u1 Z8 1)⟩,⟨Z1026,(R Z5314 u86 86),Z1026,Z1026⟩,⟨Z2086,(R Z5990 u68 68),Z2086,Z2086⟩,⟨(R Z3121 u116 116),(R (R Z6729 u68 68) u70 70),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4514 u36 36),Z7568,(R Z270 u38 38)⟩,⟨(R Z1283 u90 90),(R (R Z5421 u36 36) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2302,Z6140,Z2302,Z2302⟩,⟨(R u63 Z3273 63),(R Z6886 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4791 u86 86),(R Z7729 u58 58),(R u76 Z594 76)⟩,⟨Z1494,Z5605,Z1494,Z1494⟩,⟨(R u113 Z2533 113),Z6298,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3542,(R (R Z7024 u70 70) u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z748 79),Z4894,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1809,(R (R Z5771 u36 36) u106 106),Z1809,Z1809⟩,⟨(R u63 Z2814 63),(R Z6558 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3774,(R Z7166 u58 58),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4286 u86 86) u106 106),Z7348,(R u65 Z34 65)⟩,⟨Z1083,(R (R Z5345 u86 86) u106 106),Z1083,Z1083⟩,⟨Z2137,(R (R Z6027 u58 58) u68 68),Z2137,Z2137⟩,⟨(R u126 Z3210 126),(R Z6759 u68 68),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4578 u36 36),(R Z7604 u58 58),(R u79 Z343 79)⟩,⟨Z1343,(R Z5481 u106 106),Z1343,Z1343⟩,⟨Z2348,Z6184,Z2348,Z2348⟩,⟨Z3322,(R (R Z6914 u70 70) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z622 15),(R Z4814 u90 90),(R Z7817 u58 58),(R u15 Z622 15)⟩,⟨(R u126 Z1530 126),Z5648,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u113 Z2574 113),Z6408,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3618,Z7047,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z786 79),(R Z5085 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1891,Z5824,Z1891,Z1891⟩,⟨(R Z2881 u24 24),(R Z6598 u58 58),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3861,Z7193,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z88,Z4346,(R Z7397 u58 58),Z88⟩,⟨(R Z1154 u24 24),(R Z5368 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2210,(R Z6060 u70 70),Z2210,Z2210⟩,⟨(R u126 Z3226 126),(R (R Z6817 u58 58) u68 68),(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4658 u106 106),(R Z7642 u58 58),(R u65 Z437 65)⟩,⟨Z1393,(R Z5528 u90 90),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6218,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3397,(R Z6935 u70 70),Z3397,Z3397⟩⟩,⟨⟨Z690,Z4845,Z690,Z690⟩,⟨(R Z1630 u24 24),Z5703,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2645 u116 116),Z6450,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3665,(R Z7081 u58 58),Z3665,Z3665⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5128 u36 36),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1958 102),Z5853,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u126 Z2992 126),Z6660,(R u126 Z2992 126),(R u126 Z2992 126)⟩,⟨Z3955,(R Z7237 u58 58),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),(R Z4432 u36 36),(R Z7441 u116 116),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5397 u86 86) u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2242,(R Z6095 u70 70),Z2242,Z2242⟩,⟨(R u127 Z3252 127),(R Z6842 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z484,(R Z4752 u86 86),(R Z7685 u116 116),Z484⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5564 u90 90),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u49 Z2509 49),Z6256,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3493,(R Z6980 u70 70),Z3493,Z3493⟩⟩,⟨⟨(R Z722 u70 70),(R Z4865 u36 36),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5740,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2744 113),Z6514,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3722,Z7118,Z3722,Z3722⟩⟩,⟨⟨(R Z940 u20 20),Z5168,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2019,(R (R Z5956 u68 68) u70 70),Z2019,Z2019⟩,⟨Z3068,Z6696,Z3068,Z3068⟩,⟨Z4028,(R Z7262 u116 116),Z4028,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4180,Z7305,(R u65 Z20 65)⟩,⟨Z1038,(R Z5324 u86 86),Z1038,Z1038⟩,⟨Z2102,(R Z5998 u68 68),Z2102,Z2102⟩,⟨(R u63 Z3139 63),(R Z6736 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z300,(R Z4526 u106 106),Z7576,Z300⟩,⟨Z1289,Z5431,Z1289,Z1289⟩,⟨Z2318,Z6156,Z2318,Z2318⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z6898 u70 70) u116 116),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4795 u86 86),Z7736,(R u76 Z604 76)⟩,⟨Z1499,(R Z5614 u36 36),Z1499,Z1499⟩,⟨(R u113 Z2537 113),Z6312,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3575,(R Z7029 u70 70),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z752 79),Z4899,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1815,(R Z5776 u36 36),Z1815,Z1815⟩,⟨(R u127 Z2837 127),Z6563,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3800,(R (R Z7171 u58 58) u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4300 u86 86),(R Z7352 u58 58),(R u1 Z38 1)⟩,⟨Z1093,(R Z5350 u86 86),Z1093,Z1093⟩,⟨Z2143,(R Z6034 u70 70),Z2143,Z2143⟩,⟨(R u126 Z3214 126),(R Z6767 u68 68),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨Z353,(R Z4622 u106 106),(R Z7629 u58 58),Z353⟩,⟨Z1361,(R Z5491 u106 106),Z1361,Z1361⟩,⟨Z2361,Z6192,Z2361,Z2361⟩,⟨Z3327,(R Z6919 u70 70),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4819 u90 90) u106 106),(R (R Z7841 u58 58) u116 116),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5658,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2593 u116 116),Z6416,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3633,Z7051,Z3633,Z3633⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5099,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1896 u38 38),Z5832,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2912,Z6610,Z2912,Z2912⟩,⟨Z3868,Z7200,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4360,(R Z7422 u58 58),(R u1 Z92 1)⟩,⟨(R u88 Z1161 88),(R (R Z5374 u36 36) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2217,(R Z6068 u70 70),Z2217,Z2217⟩,⟨(R u63 Z3232 63),(R Z6824 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4680,(R Z7649 u116 116),(R u65 Z447 65)⟩,⟨Z1401,(R (R Z5535 u90 90) u106 106),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6224 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3420,(R Z6942 u70 70),Z3420,Z3420⟩⟩,⟨⟨Z695,Z4851,Z695,Z695⟩,⟨(R u88 Z1647 88),(R Z5713 u36 36),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6460,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3690,Z7102,Z3690,Z3690⟩⟩,⟨⟨Z882,Z5140,Z882,Z882⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),Z5863,(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,⟨(R u63 Z3024 63),(R Z6670 u58 58),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R Z3987 u86 86),Z7243,(R Z3987 u86 86),(R Z3987 u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4456,Z7451,(R u1 Z212 1)⟩,⟨Z1236,(R (R Z5401 u86 86) u106 106),Z1236,Z1236⟩,⟨Z2254,(R (R Z6100 u58 58) u70 70),Z2254,Z2254⟩,⟨(R u127 Z3256 127),(R (R Z6847 u58 58) u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z512,(R Z4758 u36 36),Z7695,Z512⟩,⟨Z1468,(R (R Z5569 u90 90) u106 106),Z1468,Z1468⟩,⟨(R u49 Z2516 49),Z6270,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3500,(R Z6987 u70 70),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z728 15),Z4878,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1750 102),Z5747,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2774 u38 38) u62 62),(R Z6522 u116 116),(R (R Z2774 u38 38) u62 62),(R (R Z2774 u38 38) u62 62)⟩,⟨Z3738,(R Z7125 u116 116),Z3738,Z3738⟩⟩,⟨⟨(R u84 Z950 84),(R Z5173 u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2027 u104 104),(R Z5962 u68 68),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3092 u58 58),(R (R Z6706 u58 58) u116 116),(R Z3092 u58 58),(R Z3092 u58 58)⟩,⟨Z4034,(R Z7269 u116 116),Z4034,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4262 u86 86),Z7327,(R u65 Z24 65)⟩,⟨Z1064,(R (R (R Z5330 u36 36) u86 86) u90 90),Z1064,Z1064⟩,⟨Z2122,(R Z6012 u68 68),Z2122,Z2122⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z6743 u68 68),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4544,Z7584,(R u15 Z317 15)⟩,⟨Z1294,Z5450,Z1294,Z1294⟩,⟨Z2330,Z6164,Z2330,Z2330⟩,⟨(R u127 Z3297 127),(R Z6902 u70 70),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z4801,(R Z7762 u58 58),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1503,(R Z5633 u106 106),Z1503,Z1503⟩,⟨(R u49 Z2542 49),(R Z6338 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3591,(R (R Z7034 u70 70) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z757 79),(R Z5076 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5783 u36 36),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u127 Z2847 127),Z6572,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3816,Z7180,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4314 u90 90),Z7368,(R u1 Z42 1)⟩,⟨(R Z1097 u24 24),(R Z5358 u86 86),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2151,(R Z6042 u70 70),Z2151,Z2151⟩,⟨(R u126 Z3218 126),(R (R Z6790 u68 68) u116 116),(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨(R u40 Z371 40),Z4633,Z7633,(R u40 Z371 40)⟩,⟨Z1370,(R Z5510 u90 90),Z1370,Z1370⟩,⟨(R u102 Z2383 102),Z6200,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3353,(R Z6923 u70 70),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z658 79),(R Z4823 u90 90),(R (R Z7847 u58 58) u116 116),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5668 u36 36),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2597 49),Z6430,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3641,Z7057,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5105 u36 36) u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1905 102),(R Z5839 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2946 113),(R Z6618 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3882,Z7222,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4378 u90 90),(R Z7431 u116 116),(R u65 Z128 65)⟩,⟨Z1168,(R (R Z5378 u36 36) u86 86),Z1168,Z1168⟩,⟨Z2229,(R Z6080 u70 70),Z2229,Z2229⟩,⟨(R u63 Z3237 63),(R Z6829 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z455,Z4700,Z7662,Z455⟩,⟨(R u76 Z1426 76),(R (R Z5543 u36 36) u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u40 Z2468 40),(R Z6232 u58 58),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨Z3456,(R Z6960 u70 70),Z3456,Z3456⟩⟩,⟨⟨Z704,Z4855,Z704,Z704⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5728,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),Z6488,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3703,Z7107,Z3703,Z3703⟩⟩,⟨⟨(R Z888 u20 20),Z5145,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1977,Z5890,Z1977,Z1977⟩,⟨(R u127 Z3049 127),(R Z6680 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z4006,(R Z7247 u58 58),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4474 u36 36),Z7481,(R u65 Z237 65)⟩,⟨Z1247,(R Z5406 u86 86),Z1247,Z1247⟩,⟨(R u76 Z2277 76),Z6108,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u127 Z3260 127),(R (R Z6873 u58 58) u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4764,(R Z7709 u116 116),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1473,(R Z5578 u90 90),Z1473,Z1473⟩,⟨(R u113 Z2525 113),Z6278,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3527,(R (R Z6991 u58 58) u70 70),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z735 15),(R Z4883 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1788 u36 36),(R Z5762 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2779 u38 38) u62 62),(R Z6532 u58 58),(R (R Z2779 u38 38) u62 62),(R (R Z2779 u38 38) u62 62)⟩,⟨Z3759,(R Z7134 u116 116),Z3759,Z3759⟩⟩,⟨⟨Z969,Z5179,Z969,Z969⟩,⟨(R u40 Z2039 40),(R Z5970 u68 68),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z3097 u58 58),(R (R Z6713 u68 68) u70 70),(R Z3097 u58 58),(R Z3097 u58 58)⟩,⟨Z4044,Z7283,Z4044,Z4044⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4146,(R Z7289 u58 58),(R u1 Z4 1)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5188,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5984 u68 68),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z3113,(R (R Z6720 u68 68) u70 70),Z3113,Z3113⟩⟩,⟨⟨Z261,Z4498,(R (R Z7487 u58 58) u116 116),Z261⟩,⟨Z1274,(R Z5413 u86 86),Z1274,Z1274⟩,⟨(R Z2289 u106 106),Z6130,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3270 63),(R (R Z6883 u58 58) u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4786 u86 86),(R Z7724 u116 116),(R u79 Z555 79)⟩,⟨Z1482,(R Z5598 u36 36),Z1482,Z1482⟩,⟨(R u113 Z2530 113),Z6288,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3538,(R Z7007 u70 70),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z745 79),Z4890,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1799,(R (R Z5768 u36 36) u106 106),Z1799,Z1799⟩,⟨(R u126 (R u102 Z2793 102) 126),Z6548,(R u126 (R u102 Z2793 102) 126),(R u126 (R u102 Z2793 102) 126)⟩,⟨Z3765,Z7158,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4274 u36 36) u86 86),(R Z7342 u58 58),(R u65 Z30 65)⟩,⟨Z1075,(R Z5340 u86 86),Z1075,Z1075⟩,⟨(R Z2133 u106 106),(R Z6022 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3166 127),(R Z6752 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4572 u36 36),(R Z7594 u116 116),(R u79 Z335 79)⟩,⟨Z1305,(R Z5467 u36 36),Z1305,Z1305⟩,⟨Z2344,Z6174,Z2344,Z2344⟩,⟨Z3319,(R Z6908 u70 70),Z3319,Z3319⟩⟩,⟨⟨Z618,Z4809,(R Z7793 u58 58),Z618⟩,⟨Z1512,Z5640,Z1512,Z1512⟩,⟨(R u49 Z2551 49),(R Z6348 u58 58),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3615,Z7041,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z767 15),(R Z5082 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,(R Z5819 u106 106),Z1871,Z1871⟩,⟨Z2859,(R Z6592 u116 116),Z2859,Z2859⟩,⟨Z3854,Z7190,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4338,Z7393,(R u65 Z70 65)⟩,⟨Z1142,(R Z5365 u86 86),Z1142,Z1142⟩,⟨Z2191,(R Z6054 u70 70),Z2191,Z2191⟩,⟨(R u126 Z3223 126),(R Z6813 u68 68),(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨(R u1 Z415 1),Z4640,Z7639,(R u1 Z415 1)⟩,⟨Z1389,(R Z5521 u90 90),Z1389,Z1389⟩,⟨Z2401,Z6212,Z2401,Z2401⟩,⟨Z3375,(R (R Z6931 u58 58) u70 70),Z3375,Z3375⟩⟩,⟨⟨Z683,Z4834,(R (R Z7852 u58 58) u116 116),Z683⟩,⟨(R Z1627 u24 24),(R Z5690 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2634 113),Z6444,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3651,Z7071,Z3651,Z3651⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5120 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,(R Z5847 u106 106),Z1923,Z1923⟩,⟨(R u113 Z2956 113),(R Z6628 u58 58),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R Z3911 u86 86),Z7233,(R Z3911 u86 86),(R Z3911 u86 86)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4406 u90 90),Z7438,(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5393 u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2238,(R (R Z6090 u70 70) u116 116),Z2238,Z2238⟩,⟨(R u127 Z3249 127),(R (R Z6836 u68 68) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z480 u12 12),Z4714,Z7680,(R Z480 u12 12)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5561 u90 90),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2503,Z6250,Z2503,Z2503⟩,⟨Z3488,(R Z6972 u70 70),Z3488,Z3488⟩⟩,⟨⟨(R Z719 u70 70),(R Z4862 u36 36),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5735 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),Z6500,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3716,(R Z7115 u116 116),Z3716,Z3716⟩⟩,⟨⟨Z934,(R Z5154 u36 36),Z934,Z934⟩,⟨Z2003,Z5922,Z2003,Z2003⟩,⟨(R u127 Z3061 127),(R Z6688 u58 58),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z4020,Z7255,Z4020,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4174,Z7295,(R u1 Z9 1)⟩,⟨Z1027,(R Z5315 u86 86),Z1027,Z1027⟩,⟨Z2087,(R Z5992 u68 68),Z2087,Z2087⟩,⟨(R Z3122 u116 116),(R (R (R Z6730 u58 58) u68 68) u70 70),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4516 u36 36),Z7569,(R Z271 u38 38)⟩,⟨(R Z1285 u90 90),(R (R Z5424 u90 90) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2303,Z6148,Z2303,Z2303⟩,⟨(R u63 Z3274 63),(R Z6889 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4792 u86 86) u106 106),(R Z7730 u116 116),(R u76 Z595 76)⟩,⟨Z1495,(R Z5609 u36 36),Z1495,Z1495⟩,⟨(R u113 Z2534 113),Z6306,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3553,(R (R Z7026 u58 58) u70 70),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z749 79),Z4895,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1812,(R (R Z5772 u36 36) u106 106),Z1812,Z1812⟩,⟨(R u63 Z2815 63),(R Z6559 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3793,Z7168,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z35,(R Z4290 u86 86),Z7349,Z35⟩,⟨Z1084,(R Z5346 u86 86),Z1084,Z1084⟩,⟨Z2138,(R (R Z6028 u58 58) u68 68),Z2138,Z2138⟩,⟨(R u126 Z3211 126),(R (R Z6761 u68 68) u116 116),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4580 u36 36),(R Z7611 u58 58),(R u79 Z344 79)⟩,⟨Z1344,Z5484,Z1344,Z1344⟩,⟨Z2349,Z6186,Z2349,Z2349⟩,⟨Z3324,(R Z6915 u70 70),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z634 15),(R Z4815 u90 90),Z7833,(R u15 Z634 15)⟩,⟨(R u126 Z1536 126),Z5650,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u113 Z2575 113),Z6410,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3619,Z7048,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z787 79),(R Z5086 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1892 u38 38),Z5825,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u88 Z2889 88),(R Z6600 u58 58),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3863,Z7197,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4354,Z7411,(R u1 Z89 1)⟩,⟨(R u88 Z1156 88),(R Z5369 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2211,(R Z6062 u70 70),Z2211,Z2211⟩,⟨(R u126 Z3227 126),(R Z6818 u68 68),(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4660 u106 106),Z7646,(R u65 Z440 65)⟩,⟨Z1394,(R Z5529 u90 90),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6220,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3413,(R Z6936 u70 70),Z3413,Z3413⟩⟩,⟨⟨Z691,Z4846,Z691,Z691⟩,⟨(R Z1631 u24 24),Z5705,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6452,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3668,Z7096,Z3668,Z3668⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5134,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1967 102),Z5857,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u126 Z3002 126),(R Z6664 u116 116),(R u126 Z3002 126),(R u126 Z3002 126)⟩,⟨Z3959,Z7238,Z3959,Z3959⟩⟩⟩,⟨⟨⟨Z194,Z4438,Z7442,Z194⟩,⟨(R u88 Z1228 88),(R (R Z5398 u86 86) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2243,(R Z6096 u70 70),Z2243,Z2243⟩,⟨(R u127 Z3253 127),(R Z6843 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4753,(R (R Z7686 u58 58) u116 116),(R u76 Z486 76)⟩,⟨Z1447,(R (R Z5566 u90 90) u106 106),Z1447,Z1447⟩,⟨(R u49 Z2510 49),Z6258,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3495,(R (R Z6981 u58 58) u70 70),Z3495,Z3495⟩⟩,⟨⟨(R Z723 u70 70),(R Z4866 u36 36),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5741,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2745 113),Z6516,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3733,Z7119,Z3733,Z3733⟩⟩,⟨⟨(R Z941 u20 20),Z5169,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2022,(R Z5958 u68 68),Z2022,Z2022⟩,⟨Z3071,(R Z6700 u58 58),Z3071,Z3071⟩,⟨Z4030,Z7263,Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4254 u86 86),(R Z7306 u58 58),(R u65 Z21 65)⟩,⟨Z1046,(R (R Z5327 u86 86) u90 90),Z1046,Z1046⟩,⟨Z2107,(R Z6000 u68 68),Z2107,Z2107⟩,⟨(R u63 Z3140 63),(R Z6737 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4534,(R Z7577 u58 58),(R u15 Z308 15)⟩,⟨Z1290,Z5432,Z1290,Z1290⟩,⟨Z2326,(R Z6158 u116 116),Z2326,Z2326⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z6899 u70 70),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4796 u86 86),(R Z7758 u58 58),(R u76 Z607 76)⟩,⟨Z1500,(R Z5615 u36 36),Z1500,Z1500⟩,⟨(R u113 Z2538 113),Z6314,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3578,(R (R Z7030 u58 58) u70 70),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z753 79),Z4901,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1817,(R Z5777 u36 36),Z1817,Z1817⟩,⟨(R u127 Z2840 127),Z6564,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3810,(R Z7172 u58 58),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4302 u86 86),Z7357,(R u1 Z39 1)⟩,⟨Z1094,(R Z5352 u86 86),Z1094,Z1094⟩,⟨Z2145,(R Z6036 u70 70),Z2145,Z2145⟩,⟨(R u126 Z3215 126),(R Z6768 u68 68),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4624 u106 106),(R Z7630 u116 116),(R u40 Z357 40)⟩,⟨Z1364,Z5504,Z1364,Z1364⟩,⟨(R u102 Z2376 102),Z6194,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3328,(R Z6920 u70 70),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z648 79),(R Z4820 u90 90),(R Z7842 u58 58),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5659,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,Z6418,Z2594,Z2594⟩,⟨Z3635,(R Z7052 u58 58),Z3635,Z3635⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5102 u90 90),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u102 Z1899 102),Z5833,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2932 49),Z6612,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3875,(R Z7201 u58 58),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4362,Z7423,(R u1 Z104 1)⟩,⟨(R u88 Z1162 88),(R (R (R Z5375 u36 36) u86 86) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2218,(R Z6070 u70 70),Z2218,Z2218⟩,⟨(R u63 Z3233 63),(R (R Z6826 u68 68) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4684,Z7650,(R u65 Z449 65)⟩,⟨Z1407,(R Z5536 u90 90),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6226,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3451,(R (R Z6943 u70 70) u116 116),Z3451,Z3451⟩⟩,⟨⟨Z696,(R Z4852 u106 106),Z696,Z696⟩,⟨Z1655,(R Z5714 u36 36),Z1655,Z1655⟩,⟨Z2700,Z6464,Z2700,Z2700⟩,⟨Z3691,(R Z7104 u116 116),Z3691,Z3691⟩⟩,⟨⟨(R Z885 u20 20),(R Z5141 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u104 104),Z5864,(R (R u102 (R Z1974 u70 70) 102) u104 104),(R (R u102 (R Z1974 u70 70) 102) u104 104)⟩,⟨(R u63 Z3025 63),(R Z6672 u58 58),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R Z3994 u90 90),Z7244,(R Z3994 u90 90),(R Z3994 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4458,(R Z7452 u58 58),(R u1 Z213 1)⟩,⟨Z1238,(R Z5403 u86 86),Z1238,Z1238⟩,⟨Z2273,Z6102,Z2273,Z2273⟩,⟨(R u127 Z3257 127),(R Z6858 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4760,(R Z7696 u58 58),(R u15 Z525 15)⟩,⟨Z1469,(R Z5573 u90 90),Z1469,Z1469⟩,⟨(R u49 Z2517 49),Z6272,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3505,(R Z6988 u70 70),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z731 15),Z4879,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1751 102),Z5748,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2776 u38 38),(R Z6524 u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3739,Z7126,Z3739,Z3739⟩⟩,⟨⟨(R u84 Z951 84),(R Z5174 u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2028 u104 104),(R Z5964 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3094 u58 58),(R (R Z6708 u58 58) u116 116),(R Z3094 u58 58),(R Z3094 u58 58)⟩,⟨Z4035,Z7278,Z4035,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4263 u86 86),Z7330,(R u65 Z25 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z5333 u86 86) u90 90) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2125,(R Z6014 u68 68),Z2125,Z2125⟩,⟨(R u127 (R u126 Z3154 126) 127),(R Z6746 u68 68),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4558 u36 36),(R Z7585 u116 116),(R u15 Z320 15)⟩,⟨Z1296,Z5451,Z1296,Z1296⟩,⟨Z2338,(R Z6166 u58 58),Z2338,Z2338⟩,⟨(R u127 Z3298 127),(R Z6904 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u76 Z614 76),Z4802,(R Z7765 u58 58),(R u76 Z614 76)⟩,⟨Z1505,(R Z5634 u106 106),Z1505,Z1505⟩,⟨(R u49 Z2544 49),(R Z6340 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3593,(R (R (R Z7035 u58 58) u70 70) u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z760 15),(R Z5077 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5784 u36 36),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2849 127),Z6580,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3817,(R Z7185 u116 116),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4318,Z7375,(R u1 Z43 1)⟩,⟨(R Z1098 u24 24),(R Z5359 u86 86),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2154,(R Z6043 u70 70),Z2154,Z2154⟩,⟨(R u126 Z3219 126),(R Z6791 u68 68),(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨(R Z374 u24 24),Z4634,Z7634,(R Z374 u24 24)⟩,⟨Z1371,(R (R Z5511 u36 36) u90 90),Z1371,Z1371⟩,⟨(R u126 Z2384 126),Z6202,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3357,(R Z6924 u70 70),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z659 79),(R Z4824 u90 90),(R Z7848 u58 58),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5669 u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),Z6434,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3642,Z7058,Z3642,Z3642⟩⟩,⟨⟨Z811,(R Z5107 u90 90),Z811,Z811⟩,⟨(R u102 Z1906 102),(R Z5840 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2947 113),(R Z6619 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3884,(R Z7224 u116 116),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4381 u36 36) u90 90),Z7432,(R u65 Z129 65)⟩,⟨Z1171,(R (R Z5379 u36 36) u86 86),Z1171,Z1171⟩,⟨Z2230,(R Z6082 u70 70),Z2230,Z2230⟩,⟨(R u63 Z3238 63),(R Z6830 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z459,Z4709,Z7674,Z459⟩,⟨Z1427,(R (R (R Z5544 u36 36) u90 90) u106 106),Z1427,Z1427⟩,⟨(R u40 Z2469 40),Z6236,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3458,(R (R Z6968 u70 70) u116 116),Z3458,Z3458⟩⟩,⟨⟨Z709,Z4856,Z709,Z709⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5729,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),(R Z6492 u58 58),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3707,Z7108,Z3707,Z3707⟩⟩,⟨⟨Z889,(R Z5149 u36 36),Z889,Z889⟩,⟨(R u40 Z1978 40),Z5895,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3050 127),Z6682,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z4008,Z7251,Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4476 u36 36),(R Z7482 u58 58),(R u65 Z238 65)⟩,⟨Z1248,(R Z5408 u86 86),Z1248,Z1248⟩,⟨(R u76 Z2278 76),Z6112,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3261 127),(R Z6874 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4765,Z7719,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1478,(R Z5581 u90 90),Z1478,Z1478⟩,⟨(R u113 Z2526 113),Z6280,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3528,(R Z6996 u70 70),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z741 15),(R Z4884 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1789 u36 36),(R Z5763 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u126 Z2781 126),Z6534,(R u126 Z2781 126),(R u126 Z2781 126)⟩,⟨Z3760,(R Z7136 u58 58),Z3760,Z3760⟩⟩,⟨⟨(R u88 (R u84 Z997 84) 88),Z5180,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u40 Z2040 40),(R Z5972 u68 68),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3100,(R (R Z6714 u68 68) u70 70),Z3100,Z3100⟩,⟨(R Z4126 u86 86),(R Z7284 u116 116),(R Z4126 u86 86),(R Z4126 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4152 u36 36),(R Z7290 u116 116),(R u1 Z6 1)⟩,⟨Z1023,Z5190,Z1023,Z1023⟩,⟨Z2083,(R Z5986 u68 68),Z2083,Z2083⟩,⟨(R Z3118 u116 116),(R (R Z6721 u68 68) u70 70),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z264,Z4502,(R Z7488 u58 58),Z264⟩,⟨Z1277,(R Z5415 u86 86),Z1277,Z1277⟩,⟨Z2300,Z6132,Z2300,Z2300⟩,⟨(R u63 Z3271 63),(R Z6884 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4788 u86 86),Z7725,(R u79 Z556 79)⟩,⟨Z1490,(R Z5601 u106 106),Z1490,Z1490⟩,⟨(R u113 Z2531 113),(R Z6290 u58 58),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3539,(R (R Z7008 u58 58) u70 70),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z746 79),Z4891,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1800,(R (R Z5769 u36 36) u106 106),Z1800,Z1800⟩,⟨(R u126 (R u102 Z2796 102) 126),Z6552,(R u126 (R u102 Z2796 102) 126),(R u126 (R u102 Z2796 102) 126)⟩,⟨Z3767,(R Z7162 u58 58),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4276 u36 36) u86 86),Z7343,(R u65 Z31 65)⟩,⟨Z1081,(R Z5341 u86 86),Z1081,Z1081⟩,⟨(R Z2134 u106 106),(R Z6024 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u126 Z3208 126),(R Z6753 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4574 u36 36),(R Z7596 u58 58),(R u79 Z340 79)⟩,⟨(R Z1311 u58 58),(R Z5469 u36 36),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2345,Z6176,Z2345,Z2345⟩,⟨Z3320,(R Z6912 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z620 15),Z4811,(R Z7794 u116 116),(R u15 Z620 15)⟩,⟨Z1514,Z5641,Z1514,Z1514⟩,⟨(R u113 Z2572 113),Z6404,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3616,Z7042,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z768 15),(R Z5083 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1886,(R Z5820 u106 106),Z1886,Z1886⟩,⟨(R u40 Z2865 40),Z6594,(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3858,Z7191,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4340,(R Z7395 u116 116),(R u65 Z71 65)⟩,⟨(R Z1150 u24 24),(R (R Z5366 u86 86) u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2203,(R Z6056 u70 70),Z2203,Z2203⟩,⟨(R u126 Z3224 126),(R Z6814 u68 68),(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨(R u1 Z426 1),Z4644,(R Z7640 u116 116),(R u1 Z426 1)⟩,⟨Z1390,(R (R Z5522 u36 36) u90 90),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6214,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3378,(R Z6933 u70 70),Z3378,Z3378⟩⟩,⟨⟨Z688,Z4836,Z688,Z688⟩,⟨(R Z1628 u24 24),Z5694,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2635 113),(R Z6446 u58 58),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3661,Z7078,Z3661,Z3661⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5123,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1955 102),(R Z5848 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2958 113),Z6654,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3927,(R Z7235 u116 116),Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z4410 u90 90),Z7439,(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5394 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2240,(R (R Z6092 u70 70) u116 116),Z2240,Z2240⟩,⟨(R u127 Z3250 127),(R Z6837 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4716,(R Z7681 u58 58),(R Z481 u12 12)⟩,⟨(R u84 Z1438 84),(R Z5562 u90 90),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2504 u104 104),Z6252,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3489,(R Z6977 u70 70),Z3489,Z3489⟩⟩,⟨⟨Z720,(R Z4863 u36 36),Z720,Z720⟩,⟨Z1712,(R Z5736 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2739 113),Z6504,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3718,Z7116,Z3718,Z3718⟩⟩,⟨⟨Z935,(R Z5165 u106 106),Z935,Z935⟩,⟨Z2015,(R Z5942 u116 116),Z2015,Z2015⟩,⟨(R u127 Z3062 127),(R Z6690 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z4022 u106 106),(R Z7256 u58 58),(R Z4022 u106 106),(R Z4022 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4176,Z7296,(R u1 Z18 1)⟩,⟨Z1032,(R (R Z5317 u36 36) u86 86),Z1032,Z1032⟩,⟨Z2095,(R Z5994 u68 68),Z2095,Z2095⟩,⟨(R Z3123 u116 116),(R Z6731 u68 68),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R Z272 u38 38),Z4522,Z7572,(R Z272 u38 38)⟩,⟨(R Z1286 u90 90),(R Z5427 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2304,Z6150,Z2304,Z2304⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6890 u70 70),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4793 u86 86),(R (R Z7731 u58 58) u116 116),(R u76 Z601 76)⟩,⟨Z1496,(R (R Z5610 u36 36) u106 106),Z1496,Z1496⟩,⟨(R u113 Z2535 113),Z6308,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3566,(R Z7027 u70 70),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z750 79),Z4896,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1813,(R Z5774 u36 36),Z1813,Z1813⟩,⟨(R u63 Z2826 63),(R Z6560 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3794,(R Z7169 u58 58),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4294 u86 86),(R Z7350 u116 116),(R u1 Z36 1)⟩,⟨Z1085,(R Z5348 u86 86),Z1085,Z1085⟩,⟨Z2140,(R Z6030 u70 70),Z2140,Z2140⟩,⟨(R u126 Z3212 126),(R Z6762 u68 68),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4584 u36 36),(R Z7624 u116 116),(R u79 Z346 79)⟩,⟨Z1355,Z5486,Z1355,Z1355⟩,⟨Z2352,Z6188,Z2352,Z2352⟩,⟨Z3325,(R (R Z6916 u58 58) u70 70),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4816 u36 36) u90 90),(R Z7836 u58 58),(R u79 Z645 79)⟩,⟨(R u126 Z1542 126),(R Z5653 u36 36),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u113 Z2576 113),Z6412,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3620,Z7049,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z788 79),(R Z5092 u36 36),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1893 u38 38),Z5826,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u88 Z2900 88),Z6606,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3864,Z7198,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4356,Z7412,(R u1 Z90 1)⟩,⟨(R u88 Z1158 88),(R Z5370 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2212,(R Z6064 u70 70),Z2212,Z2212⟩,⟨(R u126 Z3228 126),(R Z6819 u68 68),(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4662 u106 106),Z7647,(R u65 Z441 65)⟩,⟨Z1395,(R (R Z5532 u36 36) u90 90),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6222 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3417,(R Z6937 u70 70),Z3417,Z3417⟩⟩,⟨⟨Z692,Z4847,Z692,Z692⟩,⟨(R u88 Z1643 88),(R Z5709 u36 36),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6454,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3670,Z7097,Z3670,Z3670⟩⟩,⟨⟨Z864,Z5135,Z864,Z864⟩,⟨(R (R u102 Z1971 102) u104 104),Z5858,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6667,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z3978,Z7239,Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4440,(R Z7443 u58 58),(R u1 Z200 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5399 u86 86) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2245,(R (R Z6098 u58 58) u70 70),Z2245,Z2245⟩,⟨(R u127 Z3254 127),(R (R Z6845 u68 68) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4754 u90 90),(R Z7687 u58 58),(R u76 Z496 76)⟩,⟨Z1452,(R (R Z5567 u90 90) u106 106),Z1452,Z1452⟩,⟨(R u49 Z2514 49),Z6260,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3496,(R Z6982 u70 70),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z726 15),(R Z4876 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1736 u36 36),Z5743,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2750,Z6518,Z2750,Z2750⟩,⟨Z3735,Z7120,Z3735,Z3735⟩⟩,⟨⟨(R u84 Z948 84),Z5170,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2024 u104 104),(R Z5959 u68 68),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3088,(R Z6702 u116 116),Z3088,Z3088⟩,⟨Z4032,(R Z7264 u58 58),Z4032,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4258 u86 86) u90 90),Z7321,(R u65 Z22 65)⟩,⟨Z1048,(R (R Z5328 u86 86) u90 90),Z1048,Z1048⟩,⟨Z2108,(R Z6008 u68 68),Z2108,Z2108⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z6738 u68 68),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4538,Z7578,(R u15 Z309 15)⟩,⟨Z1291,Z5439,Z1291,Z1291⟩,⟨Z2328,(R Z6160 u116 116),Z2328,Z2328⟩,⟨(R u127 Z3295 127),(R (R Z6900 u58 58) u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u76 Z610 76),(R Z4797 u86 86),(R Z7760 u116 116),(R u76 Z610 76)⟩,⟨Z1501,(R Z5625 u106 106),Z1501,Z1501⟩,⟨(R u113 Z2540 113),Z6330,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3587,(R Z7032 u70 70),Z3587,Z3587⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5074 u86 86) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1846,(R Z5779 u36 36),Z1846,Z1846⟩,⟨(R u127 Z2841 127),(R Z6566 u58 58),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3811,Z7173,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4304 u86 86),Z7360,(R u1 Z40 1)⟩,⟨Z1095,(R (R Z5353 u36 36) u86 86),Z1095,Z1095⟩,⟨Z2147,(R Z6038 u70 70),Z2147,Z2147⟩,⟨(R u126 Z3216 126),(R Z6781 u68 68),(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R u40 Z360 40),Z4628,(R (R Z7631 u58 58) u116 116),(R u40 Z360 40)⟩,⟨Z1366,Z5506,Z1366,Z1366⟩,⟨(R u126 Z2377 126),Z6196,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3351,(R Z6921 u70 70),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z656 79),(R Z4821 u90 90),(R Z7845 u58 58),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5664 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2595 49),Z6426,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3637,Z7055,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z792 79),(R Z5103 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1900 102),Z5835,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2940 113),Z6614,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3880,Z7215,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4370 u90 90),Z7424,(R u65 Z126 65)⟩,⟨(R u88 Z1165 88),(R (R Z5376 u36 36) u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2223,(R Z6072 u70 70),Z2223,Z2223⟩,⟨(R u63 Z3234 63),(R Z6827 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4694,(R Z7651 u58 58),(R u65 Z450 65)⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5538 u90 90),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2454,Z6228,Z2454,Z2454⟩,⟨Z3452,(R Z6944 u70 70),Z3452,Z3452⟩⟩,⟨⟨Z697,Z4853,Z697,Z697⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5715 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),Z6472,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3696,Z7105,Z3696,Z3696⟩⟩,⟨⟨(R Z886 u20 20),Z5143,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u102 (R Z1975 u70 70) 102),Z5866,(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,⟨(R u63 Z3037 63),Z6674,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3998,(R Z7245 u116 116),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4460,Z7459,(R u65 Z232 65)⟩,⟨Z1241,(R Z5404 u86 86),Z1241,Z1241⟩,⟨(R u76 Z2275 76),Z6104,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3258 127),(R (R Z6860 u68 68) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4761 u106 106),Z7701,(R u15 Z531 15)⟩,⟨Z1470,(R Z5574 u90 90),Z1470,Z1470⟩,⟨(R u49 Z2518 49),Z6274,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3517,(R (R Z6989 u70 70) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z732 15),Z4880,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1762 u106 106),Z5750,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2777 u38 38) u62 62),Z6526,(R (R Z2777 u38 38) u62 62),(R (R Z2777 u38 38) u62 62)⟩,⟨Z3756,(R Z7127 u58 58),Z3756,Z3756⟩⟩,⟨⟨(R u84 Z952 84),(R Z5175 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2029,(R Z5966 u68 68),Z2029,Z2029⟩,⟨(R Z3095 u58 58),(R Z6710 u58 58),(R Z3095 u58 58),(R Z3095 u58 58)⟩,⟨Z4036,Z7279,Z4036,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4266 u86 86),(R Z7331 u58 58),(R u65 Z27 65)⟩,⟨(R Z1071 u86 86),(R (R Z5335 u86 86) u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2128,(R Z6016 u68 68),Z2128,Z2128⟩,⟨(R u127 Z3162 127),(R (R Z6747 u58 58) u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4560 u36 36),Z7586,(R u79 Z328 79)⟩,⟨Z1299,Z5452,Z1299,Z1299⟩,⟨Z2339,(R Z6168 u58 58),Z2339,Z2339⟩,⟨(R u127 Z3300 127),(R Z6905 u70 70),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),(R Z4803 u36 36),(R Z7766 u116 116),(R u76 (R Z615 u68 68) 76)⟩,⟨Z1506,(R Z5635 u106 106),Z1506,Z1506⟩,⟨(R u49 Z2545 49),Z6342,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3595,(R (R Z7036 u58 58) u70 70),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5078 u36 36) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5786 u36 36),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u127 Z2850 127),Z6584,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3823,Z7186,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4322,(R Z7387 u58 58),(R u1 Z44 1)⟩,⟨(R Z1100 u24 24),(R Z5360 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2157 u58 58),(R Z6044 u70 70),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 Z3220 126),(R Z6807 u68 68),(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),Z4635,Z7635,(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨Z1382,(R (R Z5514 u90 90) u106 106),Z1382,Z1382⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6203,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3359,(R Z6927 u70 70),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z660 79),Z4827,(R Z7849 u116 116),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5683,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),Z6436,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3644,Z7066,Z3644,Z3644⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5108 u90 90) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1907 102),(R Z5843 u106 106),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2952 113),(R Z6620 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3885,Z7225,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4384 u36 36) u90 90),(R Z7433 u58 58),(R u65 Z130 65)⟩,⟨Z1181,(R (R Z5380 u36 36) u86 86),Z1181,Z1181⟩,⟨Z2235,(R Z6084 u70 70),Z2235,Z2235⟩,⟨(R u63 Z3239 63),(R Z6831 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z469,Z4710,(R Z7677 u58 58),Z469⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5547 u36 36) u90 90),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2477,Z6242,Z2477,Z2477⟩,⟨Z3460,(R Z6969 u70 70),Z3460,Z3460⟩⟩,⟨⟨Z710,Z4857,Z710,Z710⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5730,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2731 113),Z6494,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3708,Z7109,Z3708,Z3708⟩⟩,⟨⟨(R u84 Z906 84),(R (R Z5150 u36 36) u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u40 Z1981 40),Z5903,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u127 Z3051 127),Z6683,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨(R Z4010 u36 36),Z7252,(R Z4010 u36 36),(R Z4010 u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4482,Z7484,(R u65 Z239 65)⟩,⟨Z1259,(R Z5409 u86 86),Z1259,Z1259⟩,⟨(R u76 Z2286 76),Z6124,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u127 Z3263 127),(R (R Z6877 u58 58) u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4766,(R Z7720 u116 116),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1479,(R Z5582 u90 90),Z1479,Z1479⟩,⟨(R u113 Z2527 113),(R Z6282 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3531,(R (R Z6998 u70 70) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z742 79),(R Z4885 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1796,(R Z5764 u36 36),Z1796,Z1796⟩,⟨(R u102 Z2782 102),Z6536,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3762,(R Z7144 u58 58),Z3762,Z3762⟩⟩,⟨⟨(R u84 Z998 84),Z5183,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u40 Z2050 40),(R Z5978 u68 68),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3101,(R (R Z6716 u68 68) u70 70),Z3101,Z3101⟩,⟨Z4130,Z7285,Z4130,Z4130⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4158,(R (R Z7291 u58 58) u116 116),(R u1 Z7 1)⟩,⟨Z1025,(R (R Z5313 u86 86) u90 90),Z1025,Z1025⟩,⟨Z2084,(R Z5988 u68 68),Z2084,Z2084⟩,⟨(R Z3119 u116 116),(R (R (R Z6728 u68 68) u70 70) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z269 u38 38),Z4506,Z7567,(R Z269 u38 38)⟩,⟨(R Z1282 u90 90),(R Z5420 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2301,Z6136,Z2301,Z2301⟩,⟨(R u63 Z3272 63),(R Z6885 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4789 u36 36) u86 86),(R Z7726 u58 58),(R u79 Z557 79)⟩,⟨Z1492,Z5604,Z1492,Z1492⟩,⟨(R u113 Z2532 113),(R Z6292 u58 58),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3540,(R (R Z7013 u70 70) u116 116),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z747 79),Z4892,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,(R (R Z5770 u36 36) u106 106),Z1808,Z1808⟩,⟨Z2806,Z6556,Z2806,Z2806⟩,⟨Z3773,Z7163,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4282 u86 86),Z7347,(R u65 Z32 65)⟩,⟨Z1082,(R (R Z5342 u36 36) u86 86),Z1082,Z1082⟩,⟨Z2135,(R (R Z6026 u58 58) u68 68),Z2135,Z2135⟩,⟨(R u126 Z3209 126),(R Z6754 u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4576 u36 36),Z7600,(R u79 Z341 79)⟩,⟨Z1341,(R Z5470 u36 36),Z1341,Z1341⟩,⟨Z2347,Z6182,Z2347,Z2347⟩,⟨Z3321,(R Z6913 u70 70),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z621 15),(R Z4813 u90 90),(R Z7815 u116 116),(R u15 Z621 15)⟩,⟨Z1517,Z5647,Z1517,Z1517⟩,⟨(R u113 Z2573 113),Z6406,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3617,Z7043,Z3617,Z3617⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5084 u86 86),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1887,(R Z5821 u106 106),Z1887,Z1887⟩,⟨(R u40 Z2871 40),Z6596,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3860,Z7192,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R Z4342 u106 106),(R (R Z7396 u58 58) u116 116),(R (R Z87 u68 68) u70 70)⟩,⟨(R Z1153 u24 24),(R Z5367 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2204,(R Z6058 u70 70),Z2204,Z2204⟩,⟨(R u126 Z3225 126),(R Z6816 u68 68),(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4654 u106 106),Z7641,(R u65 Z434 65)⟩,⟨Z1392,(R (R Z5525 u90 90) u106 106),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6216,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3380,(R Z6934 u70 70),Z3380,Z3380⟩⟩,⟨⟨Z689,(R Z4839 u36 36),Z689,Z689⟩,⟨Z1629,Z5698,Z1629,Z1629⟩,⟨(R u113 Z2636 113),(R Z6448 u58 58),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3663,Z7080,Z3663,Z3663⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5127,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1956 102),(R Z5850 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2961,Z6656,Z2961,Z2961⟩,⟨Z3943,Z7236,Z3943,Z3943⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4423,Z7440,(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5395 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2241,(R Z6094 u70 70),Z2241,Z2241⟩,⟨(R u127 Z3251 127),(R (R Z6838 u58 58) u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4724,(R Z7684 u58 58),(R Z483 u12 12)⟩,⟨(R u76 Z1439 76),(R Z5563 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2505 u104 104),Z6254,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3491,(R (R Z6979 u70 70) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R Z721 u70 70),(R Z4864 u36 36),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5739,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2743 113),Z6512,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3719,(R Z7117 u58 58),Z3719,Z3719⟩⟩,⟨⟨Z936,Z5167,Z936,Z936⟩,⟨Z2016,(R (R Z5954 u68 68) u70 70),Z2016,Z2016⟩,⟨(R u127 Z3063 127),(R Z6692 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R Z4024 u106 106),Z7260,(R Z4024 u106 106),(R Z4024 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4178,(R Z7304 u116 116),(R u65 Z19 65)⟩,⟨Z1037,(R Z5323 u86 86),Z1037,Z1037⟩,⟨Z2096,(R Z5996 u68 68),Z2096,Z2096⟩,⟨(R u63 Z3137 63),(R Z6735 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z273 u38 38),Z4524,(R Z7575 u116 116),(R Z273 u38 38)⟩,⟨Z1287,(R Z5428 u90 90),Z1287,Z1287⟩,⟨Z2317,Z6154,Z2317,Z2317⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z6891 u70 70),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4794 u86 86),(R Z7732 u58 58),(R u76 Z603 76)⟩,⟨Z1497,(R Z5613 u36 36),Z1497,Z1497⟩,⟨(R u113 Z2536 113),Z6310,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3572,(R (R Z7028 u70 70) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z751 79),Z4898,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1814,(R Z5775 u36 36),Z1814,Z1814⟩,⟨(R u127 Z2834 127),Z6562,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3799,(R Z7170 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4298 u86 86),Z7351,(R u1 Z37 1)⟩,⟨Z1086,(R Z5349 u86 86),Z1086,Z1086⟩,⟨Z2141,(R Z6032 u70 70),Z2141,Z2141⟩,⟨(R u126 Z3213 126),(R (R Z6763 u58 58) u68 68),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨Z349,(R Z4621 u106 106),(R Z7626 u58 58),Z349⟩,⟨Z1356,(R Z5490 u106 106),Z1356,Z1356⟩,⟨Z2355,Z6190,Z2355,Z2355⟩,⟨Z3326,(R Z6917 u70 70),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z646 79),(R Z4818 u90 90),(R Z7839 u58 58),(R u79 Z646 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5656 u106 106),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2577 113),Z6414,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3632,(R Z7050 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5098,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1894 u38 38),Z5828,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6608,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3866,(R Z7199 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4358,Z7421,(R u1 Z91 1)⟩,⟨(R u88 Z1159 88),(R Z5371 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2214,(R Z6066 u70 70),Z2214,Z2214⟩,⟨(R u126 Z3229 126),(R Z6821 u68 68),(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4664 u106 106),Z7648,(R u65 Z446 65)⟩,⟨Z1398,(R Z5534 u90 90),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6223 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3418,(R Z6941 u70 70),Z3418,Z3418⟩⟩,⟨⟨Z694,(R Z4849 u36 36),Z694,Z694⟩,⟨(R u88 Z1646 88),(R (R Z5710 u36 36) u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6456,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3686,Z7098,Z3686,Z3686⟩⟩,⟨⟨Z881,(R Z5138 u36 36),Z881,Z881⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u104 104),Z5860,(R (R u102 (R Z1972 u70 70) 102) u104 104),(R (R u102 (R Z1972 u70 70) 102) u104 104)⟩,⟨Z3018,Z6668,Z3018,Z3018⟩,⟨(R Z3986 u86 86),Z7240,(R Z3986 u86 86),(R Z3986 u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4454,(R Z7450 u116 116),(R u1 Z201 1)⟩,⟨Z1235,(R (R Z5400 u86 86) u106 106),Z1235,Z1235⟩,⟨Z2248,(R (R Z6099 u58 58) u70 70),Z2248,Z2248⟩,⟨(R u127 Z3255 127),(R Z6846 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4757,(R Z7694 u116 116),(R (R Z510 u90 90) u106 106)⟩,⟨Z1465,(R (R Z5568 u90 90) u106 106),Z1465,Z1465⟩,⟨(R u49 Z2515 49),Z6264,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3498,(R Z6986 u70 70),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z727 15),Z4877,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1737 u38 38),Z5744,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2753,Z6520,Z2753,Z2753⟩,⟨Z3737,Z7123,Z3737,Z3737⟩⟩,⟨⟨(R u84 Z949 84),(R Z5172 u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z2025 u104 104),(R Z5960 u68 68),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3091,(R Z6704 u116 116),Z3091,Z3091⟩,⟨Z4033,Z7267,Z4033,Z4033⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4259 u86 86) u90 90),Z7322,(R u65 Z23 65)⟩,⟨Z1063,(R (R Z5329 u86 86) u90 90),Z1063,Z1063⟩,⟨Z2121,(R Z6010 u68 68),Z2121,Z2121⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z6742 u68 68),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4542,Z7583,(R u15 Z314 15)⟩,⟨Z1293,(R Z5447 u106 106),Z1293,Z1293⟩,⟨Z2329,Z6163,Z2329,Z2329⟩,⟨(R u127 Z3296 127),(R Z6901 u70 70),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z4799 u90 90),Z7761,(R u76 (R Z612 u68 68) 76)⟩,⟨Z1502,Z5628,Z1502,Z1502⟩,⟨Z2541,Z6336,Z2541,Z2541⟩,⟨Z3589,(R (R Z7033 u58 58) u70 70),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z755 79),(R Z5075 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5780 u36 36),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u127 Z2846 127),(R Z6568 u58 58),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3813,Z7177,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4306 u86 86),(R Z7361 u58 58),(R u1 Z41 1)⟩,⟨Z1096,(R (R Z5356 u86 86) u106 106),Z1096,Z1096⟩,⟨Z2149,(R Z6040 u70 70),Z2149,Z2149⟩,⟨(R u126 Z3217 126),(R Z6782 u68 68),(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R u40 Z366 40),Z4632,(R Z7632 u58 58),(R u40 Z366 40)⟩,⟨Z1369,(R Z5509 u90 90),Z1369,Z1369⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6198,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3352,(R Z6922 u70 70),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z657 79),(R Z4822 u90 90),(R Z7846 u116 116),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5666 u36 36),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2596 49),Z6428,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3639,Z7056,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z793 79),(R Z5104 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1901 102),(R Z5838 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2943 113),Z6616,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3881,Z7216,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4374 u90 90),Z7429,(R u65 Z127 65)⟩,⟨Z1167,(R (R Z5377 u36 36) u86 86),Z1167,Z1167⟩,⟨Z2224,(R Z6078 u70 70),Z2224,Z2224⟩,⟨(R u63 Z3235 63),(R (R Z6828 u58 58) u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4696,Z7655,(R u65 Z452 65)⟩,⟨(R u84 Z1425 84),(R Z5539 u90 90),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u40 Z2465 40),(R Z6230 u58 58),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3454,(R (R Z6945 u58 58) u70 70),Z3454,Z3454⟩⟩,⟨⟨Z703,Z4854,Z703,Z703⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5725 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),(R Z6484 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3697,(R Z7106 u58 58),Z3697,Z3697⟩⟩,⟨⟨(R Z887 u20 20),Z5144,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u104 104),Z5869,(R (R u102 (R Z1976 u70 70) 102) u104 104),(R (R u102 (R Z1976 u70 70) 102) u104 104)⟩,⟨(R u127 Z3045 127),Z6676,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z4002,Z7246,Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4470,(R Z7465 u116 116),(R u65 Z233 65)⟩,⟨Z1242,(R Z5405 u86 86),Z1242,Z1242⟩,⟨Z2276,Z6106,Z2276,Z2276⟩,⟨(R u127 Z3259 127),(R Z6869 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4763,Z7708,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1471,(R Z5577 u90 90),Z1471,Z1471⟩,⟨(R u49 Z2524 49),Z6276,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3524,(R Z6990 u70 70),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z734 15),Z4881,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1765,(R (R Z5761 u36 36) u106 106),Z1765,Z1765⟩,⟨(R (R Z2778 u38 38) u62 62),Z6528,(R (R Z2778 u38 38) u62 62),(R (R Z2778 u38 38) u62 62)⟩,⟨Z3758,Z7132,Z3758,Z3758⟩⟩,⟨⟨(R u84 Z953 84),(R Z5176 u106 106),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u40 Z2038 40),(R Z5968 u68 68),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3096,(R Z6712 u58 58),Z3096,Z3096⟩,⟨Z4038,(R Z7282 u58 58),Z4038,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4267 u86 86),Z7338,(R u65 Z28 65)⟩,⟨(R Z1072 u86 86),(R (R Z5336 u86 86) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2130 u106 106),(R (R Z6018 u68 68) u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3163 127),(R Z6749 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4564 u36 36) u106 106),(R Z7587 u58 58),(R u79 Z331 79)⟩,⟨Z1300,Z5460,Z1300,Z1300⟩,⟨Z2342,Z6170,Z2342,Z2342⟩,⟨Z3317,(R Z6906 u70 70),Z3317,Z3317⟩⟩,⟨⟨(R u76 (R Z616 u68 68) 76),(R Z4806 u106 106),(R (R Z7767 u58 58) u116 116),(R u76 (R Z616 u68 68) 76)⟩,⟨Z1508,(R Z5636 u106 106),Z1508,Z1508⟩,⟨(R u49 Z2547 49),Z6344,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3613,Z7038,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z762 15),(R Z5080 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z5817 u106 106),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2852 127),Z6588,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3830,(R Z7187 u58 58),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4326,Z7390,(R u1 Z45 1)⟩,⟨Z1129,(R Z5361 u86 86),Z1129,Z1129⟩,⟨(R Z2162 u58 58),(R Z6050 u70 70),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 Z3221 126),(R Z6808 u68 68),(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨Z406,Z4636,Z7637,Z406⟩,⟨Z1387,(R Z5517 u90 90),Z1387,Z1387⟩,⟨(R u102 Z2389 102),Z6204,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3372,(R Z6928 u70 70),Z3372,Z3372⟩⟩,⟨⟨Z669,(R Z4828 u36 36),(R (R Z7850 u58 58) u116 116),Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5685,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),(R Z6438 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3645,(R Z7067 u58 58),Z3645,Z3645⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5111 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,(R Z5844 u106 106),Z1911,Z1911⟩,⟨(R u113 Z2953 113),Z6623,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3886,(R Z7226 u58 58),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4390 u90 90),Z7434,(R Z139 u68 68)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5390 u86 86) u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2236,(R Z6086 u70 70),Z2236,Z2236⟩,⟨(R u63 Z3247 63),(R Z6833 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z477,Z4711,Z7678,Z477⟩,⟨(R u84 Z1429 84),(R (R Z5548 u36 36) u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2492,Z6244,Z2492,Z2492⟩,⟨Z3463,(R (R Z6970 u58 58) u70 70),Z3463,Z3463⟩⟩,⟨⟨Z716,(R Z4860 u36 36),Z716,Z716⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5733 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),Z6496,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3710,Z7110,Z3710,Z3710⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5152 u36 36),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u40 Z1983 40),Z5911,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z3056 127),Z6684,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z4012 u36 36),Z7253,(R Z4012 u36 36),(R Z4012 u36 36)⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),(R Z4486 u106 106),(R Z7485 u58 58),(R Z244 u70 70)⟩,⟨Z1260,(R Z5410 u86 86),Z1260,Z1260⟩,⟨(R u76 Z2287 76),Z6126,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3264,(R (R Z6881 u68 68) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z550 79),(R Z4784 u86 86),Z7721,(R u79 Z550 79)⟩,⟨Z1480,(R Z5584 u90 90),Z1480,Z1480⟩,⟨(R u113 Z2528 113),(R Z6284 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3533,(R Z6999 u70 70),Z3533,Z3533⟩⟩,⟨⟨(R u79 Z743 79),(R Z4886 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1797,(R Z5765 u36 36),Z1797,Z1797⟩,⟨(R u126 (R u102 Z2787 102) 126),Z6538,(R u126 (R u102 Z2787 102) 126),(R u126 (R u102 Z2787 102) 126)⟩,⟨Z3763,Z7147,Z3763,Z3763⟩⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),Z5184,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z5980 u68 68),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨Z3109,(R (R Z6718 u68 68) u70 70),Z3109,Z3109⟩,⟨(R Z4134 u90 90),(R Z7286 u58 58),(R Z4134 u90 90),(R Z4134 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31324 ok31324)
