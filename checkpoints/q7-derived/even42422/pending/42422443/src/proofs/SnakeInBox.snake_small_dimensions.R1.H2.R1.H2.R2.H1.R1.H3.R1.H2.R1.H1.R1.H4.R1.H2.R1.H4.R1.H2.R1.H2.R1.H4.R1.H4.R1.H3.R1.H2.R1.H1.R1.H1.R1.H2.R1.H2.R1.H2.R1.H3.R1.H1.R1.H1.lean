import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s30313 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 846758100785922068) (lf 57349)) (node (lf 127005875364007) (lf 963849490866470928) (lf 936859780147445834) (lf 127005875364007)) (node (lf 59929625469003) (lf 119861129461846) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129454243881) (lf 122608700686404) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11476770955) (lf 3375457) (lf 990899676335603748) (lf 11476770955)) (node (lf 25841409253391) (lf 138546787221528) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618214931) (lf 8855446079352376918102) (lf 50033618214931) (lf 50033618214931)) (node (lf 141303419347153) (lf 801722100888010760) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14161436819) (lf 117658683621400) (lf 1062950674377408560) (lf 14161436819)) (node (lf 35737953443865) (lf 1135024762163740700) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510272597) (lf 1098955282677751820) (lf 6510272597) (lf 6510272597)) (node (lf 16980599019) (lf 101162049536008) (lf 16980599019) (lf 16980599019))) (node (node (lf 270351) (lf 116553870311459) (lf 8707709980683172020280) (lf 270351)) (node (lf 1630403) (lf 105564793733166) (lf 1630403) (lf 1630403)) (node (lf 778331) (lf 860285396771553322) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 990868890009862156) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1204363) (lf 3326259) (lf 936830093333495828) (lf 1204363)) (node (lf 57727112241161) (lf 8855446040869469945872) (lf 9003002015344788996178) (lf 57727112241161)) (node (lf 100344827939109294114897932) (lf 963875879145537600) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846250155) (lf 1004418179181199434) (lf 16846250155) (lf 16846250155))) (node (node (lf 79174300680324) (lf 3342701) (lf 765703199339659302) (lf 79174300680324)) (node (lf 35737416622097) (lf 11274616860) (lf 35737416622097) (lf 35737416622097)) (node (lf 1744981) (lf 107758515421192) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 101158828146696) (lf 16846332147) (lf 16846332147))) (node (node (lf 14228299908) (lf 138549404860444) (lf 1098986069003108400) (lf 14228299908)) (node (lf 138001394393259) (lf 102265856147496) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733439179) (lf 909832138022010900) (lf 121510733439179) (lf 121510733439179)) (node (lf 68726792364093) (lf 1062957271447273480) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564823) (lf 79166716444688) (lf 8117450201319434911804) (lf 1564823)) (node (lf 47834057990151) (lf 8855364992568851546158) (lf 47834057990151) (lf 47834057990151)) (node (lf 843877) (lf 108858027065392) (lf 843877) (lf 843877)) (node (lf 17248952513) (lf 7305793435686459179020) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 936839987327189028) (lf 10000375941)) (node (lf 12349415590) (lf 963862685005709336) (lf 12349415590) (lf 12349415590)) (node (lf 5436465229) (lf 9298239982621621616704) (lf 5436465229) (lf 5436465229)) (node (lf 16175177957) (lf 1098992666073096272) (lf 16175177957) (lf 16175177957))) (node (node (lf 7600842263877932630150) (lf 3375485) (lf 1062940778773151782) (lf 7600842263877932630150)) (node (lf 102816619585683) (lf 12885426204) (lf 102816619585683) (lf 102816619585683)) (node (lf 7852433429) (lf 134148203733000) (lf 7852433429) (lf 7852433429)) (node (lf 16443662549) (lf 936839987327189000) (lf 16443662549) (lf 16443662549))) (node (node (lf 2214797333) (lf 12214255651) (lf 120953259130928) (lf 2214797333)) (node (lf 12953559227) (lf 864783492532666408) (lf 12953559227) (lf 12953559227)) (node (lf 53332555817037) (lf 105014769303588) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304224653501) (lf 1062963868517138440) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15100813457) (lf 756683907336044560) (lf 7674737355146901635140) (lf 15100813457)) (node (lf 581641) (lf 105565599039546) (lf 581641) (lf 581641)) (node (lf 1990891) (lf 1004413779524010034) (lf 1990891) (lf 1990891)) (node (lf 3260685) (lf 81367081975828) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13356032135) (lf 3539279) (lf 129749620228132) (lf 13356032135)) (node (lf 129204361715851) (lf 14362001432) (lf 129204361715851) (lf 129204361715851)) (node (lf 7584096337) (lf 1135026961187029068) (lf 7584096337) (lf 7584096337)) (node (lf 16040911023) (lf 1099008059235991647) (lf 16040911023) (lf 16040911023))) (node (node (lf 114359947894926) (lf 89619861962768) (lf 945849387216158762) (lf 114359947894926)) (node (lf 101717107957927) (lf 1135012667535654940) (lf 101717107957927) (lf 101717107957927)) (node (lf 990909030104334484) (lf 1004410478438940684) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781975) (lf 111055640854536) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698373275) (lf 100066497495094) (lf 8117477217419641045042) (lf 14698373275)) (node (lf 96716463925156082222497824) (lf 9298086847040151207976) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 51132995575837) (lf 122609640030244) (lf 51132995575837) (lf 51132995575837)) (node (lf 1007727) (lf 666609717644263436) (lf 1007727) (lf 1007727))) (node (node (lf 1368103) (lf 105562780467216) (lf 9002956971651933814852) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 13825065036) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 6778560549) (lf 1004411581708681284) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 1062930883168043028) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155655) (lf 3244331) (lf 7748515297854340235284) (lf 155655)) (node (lf 8486285992611741450374) (lf 7822347307946563190800) (lf 990902975675990090) (lf 8486285992611741450374)) (node (lf 59928820162629) (lf 131956025983066) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 1098986069003329604) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 3490145) (lf 990902974870536228) (lf 13624500363)) (node (lf 91277957943850287122137102) (lf 1135020364117164056) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102158438020455122562727954) (lf 105012755791880) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153054011731837136) (lf 891794094777597960) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 15944596496389) (lf 131952334995480) (lf 909830483788398640) (lf 15944596496389)) (node (lf 12416639145) (lf 1135030259721961500) (lf 12416639145) (lf 12416639145)) (node (lf 6510272537) (lf 860280997248581652) (lf 6510272537) (lf 6510272537)) (node (lf 16846315707) (lf 936852081955274760) (lf 16846315707) (lf 16846315707))) (node (node (lf 778255) (lf 138549404860492) (lf 7748515317645549535288) (lf 778255)) (node (lf 5704884293) (lf 123156980039726) (lf 5704884293) (lf 5704884293)) (node (lf 1827035) (lf 936842187357421610) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 801717706465624076) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597587) (lf 3391803) (lf 945837292588253204) (lf 1597587)) (node (lf 31338833158153) (lf 5100503064) (lf 1098999263142936668) (lf 31338833158153)) (node (lf 114912858300615) (lf 1135012667535753280) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930667) (lf 111057654505546) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5301739535) (lf 3457393) (lf 936839987327270950) (lf 5301739535)) (node (lf 62126769446953) (lf 954855485616750620) (lf 62126769446953) (lf 62126769446953)) (node (lf 5704933397) (lf 122608834625544) (lf 5704933397) (lf 5704933397)) (node (lf 16577880243) (lf 111055640756232) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691192343) (lf 11274838056) (lf 1062958370958917680) (lf 3691192343)) (node (lf 138001260109979) (lf 116559507521576) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733373595) (lf 945860935041040404) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672121417788) (lf 945864778902454280) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1318945) (lf 864770297587499024) (lf 891816087292264508) (lf 1318945)) (node (lf 963883583311200390) (lf 8265123225404600696878) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 942183) (lf 115455096930352) (lf 942183) (lf 942183)) (node (lf 3260675) (lf 8707745985290935238668) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1105927) (lf 3162443) (lf 93461709930532) (lf 1105927)) (node (lf 58827831894059) (lf 1134999473395925016) (lf 58827831894059) (lf 58827831894059)) (node (lf 6510223439) (lf 1008919572671742028) (lf 6510223439) (lf 6510223439)) (node (lf 1957999) (lf 115455701016658) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398541) (lf 3506557) (lf 936842186350526506) (lf 44533509398541)) (node (lf 1089973376620322978) (lf 14362001436) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327135043605) (lf 666609717040283660) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547861) (lf 1098969576328445960) (lf 16443547861) (lf 16443547861))) (node (node (lf 3825410057) (lf 12886237248) (lf 134148204068912) (lf 3825410057)) (node (lf 138551351550138) (lf 8265006128515753967656) (lf 138551351550138) (lf 138551351550138)) (node (lf 68725718605909) (lf 105015977410596) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664395965) (lf 1062970465587003400) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 303139) (lf 8264898028930557345808) (lf 9002902928456405270596) (lf 303139)) (node (lf 5436383241) (lf 117660227125306) (lf 5436383241) (lf 5436383241)) (node (lf 1597603) (lf 936849883938816056) (lf 1597603) (lf 1597603)) (node (lf 3457297) (lf 81370840072212) (lf 3457297) (lf 3457297)))) (node (node (node (lf 22541666230281) (lf 3293523) (lf 909824986230177828) (lf 22541666230281)) (node (lf 15906201741) (lf 16912449560) (lf 15906201741) (lf 15906201741)) (node (lf 132506252353743) (lf 8265096221399022469198) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946225) (lf 846753699786227720) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1812111379) (lf 1134996725959720976) (lf 846774590507466800) (lf 1812111379)) (node (lf 135802102669479) (lf 123151745384476) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653250196) (lf 1004413776973873164) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17248985273) (lf 6979715080) (lf 17248985273) (lf 17248985273))) (node (node (lf 18143888187405) (lf 1080963977066709046) (lf 8117504239017405317170) (lf 18143888187405)) (node (lf 96718788228421268019740704) (lf 8855392010868080934952) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 105181121531399715726983196) (lf 6980100132) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2105591) (lf 882782497342259212) (lf 2105591) (lf 2105591))) (node (node (lf 56628003266567) (lf 117657408552976) (lf 1062957271447568452) (lf 56628003266567)) (node (lf 129207314800843) (lf 15033172044) (lf 129207314800843) (lf 129207314800843)) (node (lf 134156258156740) (lf 936856487451033668) (lf 134156258156740) (lf 134156258156740)) (node (lf 3490079) (lf 7674647256766074994708) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3359023) (lf 9002893894868871446548) (lf 1138821)) (node (lf 26940786663461) (lf 8265096187314162008080) (lf 8117513262709334491216) (lf 26940786663461)) (node (lf 59928820162573) (lf 7896161326730020814902) (lf 59928820162573) (lf 59928820162573)) (node (lf 7181262891) (lf 990900776048754758) (lf 7181262891) (lf 7181262891))) (node (node (lf 15944059559941) (lf 3228003) (lf 114356189265956) (lf 15944059559941)) (node (lf 855780147877691534) (lf 1135023662652096536) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605361361107) (lf 12818087944) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986913395) (lf 990873288056143880) (lf 7986913395) (lf 7986913395))) (node (node (lf 10182981046451145187346) (lf 1335324) (lf 1062952873400696880) (lf 10182981046451145187346)) (node (lf 33539064487979) (lf 783718699239850024) (lf 33539064487979) (lf 33539064487979)) (node (lf 696345) (lf 860285395295158292) (lf 696345) (lf 696345)) (node (lf 9298289549712696230074) (lf 1062952873400696840) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319055) (lf 1135020366734786638) (lf 891813888269008952) (lf 1319055)) (node (lf 116561454579844) (lf 864786791067549742) (lf 116561454579844) (lf 116561454579844)) (node (lf 106390194929471084095471648) (lf 1098971775352168490) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105597) (lf 7674674273965792755724) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 8707854076080038838292) (lf 1409359877)) (node (lf 57728186064937) (lf 123151744991256) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912858267791) (lf 8855392024062220468288) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429734148749317144652) (lf 1099000918181838922) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9731956875) (lf 3178869) (lf 828753597881057318) (lf 9731956875)) (node (lf 11216124835161333678120) (lf 1134999473395925020) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 64327135158341) (lf 115455096930312) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 6979616776) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 963862690173468712) (lf 1062960569982206000) (lf 5838921751)) (node (lf 9224227824150620029082) (lf 131952670539816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407790235) (lf 990873288258060308) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245789) (lf 1098987168514752520) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6509830173) (lf 783705503086903312) (lf 8117504244514963456060) (lf 6509830173)) (node (lf 5436399685) (lf 105565330604086) (lf 5436399685) (lf 5436399685)) (node (lf 1925349) (lf 6980100144) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 909804097522712588) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617368583) (lf 3342667) (lf 101158828245028) (lf 2617368583)) (node (lf 10994736881380117200906) (lf 1008901980485435416) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53331750412305) (lf 1008922871206674508) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449731119) (lf 120953259155548) (lf 7449731119) (lf 7449731119))) (node (node (lf 82209907429036952849072140) (lf 3506559) (lf 7231925411090868355114) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 16912449564) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 765688908842614796) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986798647) (lf 945849385739436040) (lf 7986798647) (lf 7986798647))) (node (node (lf 3959660571) (lf 14227767363) (lf 7453367409167124955186) (lf 3959660571)) (node (lf 516151) (lf 954855485617045544) (lf 516151) (lf 516151)) (node (lf 68725718605853) (lf 122608700391460) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345000124) (lf 1099008059235991560) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1368227) (lf 7084333429808762830864) (lf 8707773037675025088580) (lf 1368227)) (node (lf 860241) (lf 12885524544) (lf 860241) (lf 860241)) (node (lf 7852597349) (lf 936852082962071612) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 828743699055116308) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79790579942186610048679940) (lf 3490139) (lf 846777889042399268) (lf 79790579942186610048679940)) (node (lf 15839084684) (lf 1080969471201902616) (lf 15839084684) (lf 15839084684)) (node (lf 131956429430990) (lf 9298122896727891165262) (lf 131956429430990) (lf 131956429430990)) (node (lf 70926084153393) (lf 936825693675814920) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10134659219) (lf 286744) (lf 97863514603568) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 963883575726948380) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 945832893937762316) (lf 135804116164807) (lf 135804116164807)) (node (lf 16510779576) (lf 945853783786012680) (lf 16510779576) (lf 16510779576))) (node (node (lf 51131384569877) (lf 1008908582051905594) (lf 9002956961756329164850) (lf 51131384569877)) (node (lf 1153027620231151800) (lf 9298122875837170237480) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 139103322218709) (lf 134148203995172) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056439) (lf 1098955282677268492) (lf 2056439) (lf 2056439))) (node (node (lf 88859811084653856798556166) (lf 138548129792016) (lf 8707773038774536716358) (lf 88859811084653856798556166)) (node (lf 1053955576127045770) (lf 117661569302606) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986798663) (lf 945863680263340100) (lf 7986798663) (lf 7986798663)) (node (lf 3227941) (lf 7305739396888977145876) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3162419) (lf 909808495569223700) (lf 1138823)) (node (lf 26940786663433) (lf 8265105194513416765456) (lf 8707854109065387671632) (lf 26940786663433)) (node (lf 59929625468941) (lf 7896134307331279798330) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906726059) (lf 1098987168514957382) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887797112474035109892) (lf 3211625) (lf 1062970465587003428) (lf 9887797112474035109892)) (node (lf 8781505959233624260750) (lf 1135026961187029016) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8043744303020015894674) (lf 12818186248) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8255332435) (lf 91262015537160) (lf 8255332435) (lf 8255332435))) (node (node (lf 10000416900) (lf 10939367452) (lf 936856480001851440) (lf 10000416900)) (node (lf 94905178124558541550600218) (lf 8264925063722461151272) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 67626206978123) (lf 882786897200971796) (lf 67626206978123) (lf 67626206978123)) (node (lf 70926889558125) (lf 936856480001851400) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1269903) (lf 1080981569252753494) (lf 990893080071340088) (lf 1269903)) (node (lf 1630279) (lf 8855301942174068244526) (lf 1630279) (lf 1630279)) (node (lf 1013431976714698912) (lf 105015977410608) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2105585) (lf 7231970430594467725324) (lf 2105585) (lf 2105585)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 9003074038853966594068) (lf 4630618117)) (node (lf 12349415590) (lf 864783491727163416) (lf 12349415590) (lf 12349415590)) (node (lf 8781650092566125297806) (lf 8265123235300205346880) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091627) (lf 114356189388880) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745222795) (lf 3252619) (lf 891803992664358950) (lf 11745222795)) (node (lf 63225878470707) (lf 1008901980485435420) (lf 63225878470707) (lf 63225878470707)) (node (lf 7852499029) (lf 12818645000) (lf 7852499029) (lf 7852499029)) (node (lf 1675403390463279188) (lf 828753594659684360) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 14429642887) (lf 11678277678) (lf 114356189265968) (lf 14429642887)) (node (lf 35738222026781) (lf 7084387486198430908456) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224371956933029609626) (lf 122605479460884) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719085) (lf 1098989367538040840) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 4362346513) (lf 1080943082922541072) (lf 8707854098070271393852) (lf 4362346513)) (node (lf 663623) (lf 119858981978166) (lf 663623) (lf 663623)) (node (lf 1925351) (lf 860290894866645042) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 990868890815528972) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3490125) (lf 111055640854564) (lf 11208351879)) (node (lf 15772016811) (lf 12885426200) (lf 15772016811) (lf 15772016811)) (node (lf 5436448785) (lf 1080981565829988428) (lf 5436448785) (lf 5436448785)) (node (lf 16175194287) (lf 129749620686943) (lf 16175194287) (lf 16175194287))) (node (node (lf 114909770817677) (lf 9663963152) (lf 7305793452179133595690) (lf 114909770817677)) (node (lf 65424633159703) (lf 963875879145439260) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330671253) (lf 860290892316508172) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023639) (lf 101158828245000) (lf 2023639) (lf 2023639))) (node (node (lf 12550627475) (lf 15033720928) (lf 8117459203021131530290) (lf 12550627475)) (node (lf 1564855) (lf 1134999473396219944) (lf 1564855) (lf 1564855)) (node (lf 68725987057741) (lf 122609103093796) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056891) (lf 6789068428839538032652) (lf 1056891) (lf 1056891))) (node (node (lf 1315106069458231330) (lf 8855220860888101011472) (lf 9002947964452679057476) (lf 1315106069458231330)) (node (lf 1663051) (lf 119859653066816) (lf 1663051) (lf 1663051)) (node (lf 7315693637) (lf 1062954528037240892) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 909808493555744788) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2885902347) (lf 3277149) (lf 990895278289027108) (lf 2885902347)) (node (lf 26941189349415) (lf 117653516156952) (lf 26941189349415) (lf 26941189349415)) (node (lf 1080987069898670224) (lf 9298140914424935563348) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 111225898279995991998988336) (lf 1098955282677071880) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12013723795) (lf 10939367448) (lf 909828284765110320) (lf 12013723795)) (node (lf 1515577) (lf 1135023662652096540) (lf 1515577) (lf 1515577)) (node (lf 999917328870719638) (lf 76972794044428) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615707) (lf 846777889042399240) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280076) (lf 927847087293972544) (lf 7231970454783723536440) (lf 85837127663781805736280076)) (node (lf 581699) (lf 8855446054063609479208) (lf 581699) (lf 581699)) (node (lf 138553499295962) (lf 1004410480183771174) (lf 138553499295962) (lf 138553499295962)) (node (lf 2023663) (lf 882782497342357516) (lf 2023663) (lf 2023663))) (node (node (lf 127005338443943) (lf 8265006115321614434320) (lf 990900776652734534) (lf 127005338443943)) (node (lf 59928820162635) (lf 119860995244116) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577781959) (lf 1004423676336767044) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 8117396136133673811988) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3424553) (lf 7305793440084505690132) (lf 155653)) (node (lf 127005875298439) (lf 981863889644388368) (lf 8707800062571324244042) (lf 127005875298439)) (node (lf 51132458688525) (lf 123159664394326) (lf 51132458688525) (lf 51132458688525)) (node (lf 7047274537) (lf 1062957277017636932) (lf 7047274537) (lf 7047274537))) (node (node (lf 13624254603) (lf 3408225) (lf 107759119400996) (lf 13624254603)) (node (lf 61026049810471) (lf 954876376337989656) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020456222141603906) (lf 9298167937122211463254) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1153054011731837136) (lf 828743699054886920) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 7748434236364146507923) (lf 117660831105048) (lf 1098979471933243440) (lf 7748434236364146507923)) (node (lf 11511056563710617518104) (lf 1008926169741606940) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 712789) (lf 105013292859412) (lf 712789) (lf 712789)) (node (lf 16980599003) (lf 882808885621522440) (lf 16980599003) (lf 16980599003))) (node (node (lf 778273) (lf 117653516156963) (lf 7305793459875714990136) (lf 778273)) (node (lf 1663171) (lf 11677564974) (lf 1663171) (lf 1663171)) (node (lf 778327) (lf 860290894329774122) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 76972793659404) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335435) (lf 3424567) (lf 8707800032884510294036) (lf 1335435)) (node (lf 31339370061861) (lf 92361661317144) (lf 1062964968028962898) (lf 31339370061861)) (node (lf 1695823) (lf 981890277923455040) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 990902975072010314) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 3285391) (lf 801731996492890150) (lf 1171471)) (node (lf 62126769446959) (lf 864783491727163420) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241820755) (lf 122608700391432) (lf 6241820755) (lf 6241820755)) (node (lf 16443662547) (lf 103358119837704) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 783718705078321192) (lf 936857579513495600) (lf 1237015)) (node (lf 138001394393243) (lf 105564391079976) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003542139091) (lf 909808494965243924) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419804) (lf 1098986069003108360) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1564815) (lf 756683904919994384) (lf 882808888037507132) (lf 1564815)) (node (lf 56630687883271) (lf 8043735274921919152174) (lf 56630687883271) (lf 56630687883271)) (node (lf 876645) (lf 111057050353712) (lf 876645) (lf 876645)) (node (lf 17248821441) (lf 7453367388276404027404) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221601413) (lf 3260741) (lf 990883183660941348) (lf 13221601413)) (node (lf 1507497) (lf 981877083783626776) (lf 1507497) (lf 1507497)) (node (lf 53331750412365) (lf 954876376337989708) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980517101) (lf 990907373118521426) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187857) (lf 3391869) (lf 9003074048749571244070) (lf 1187857)) (node (lf 133603213631667) (lf 622620) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045637) (lf 134153237331976) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664576213) (lf 945847186716147720) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 31337759285257) (lf 12215148598) (lf 1062970465587003440) (lf 31337759285257)) (node (lf 139101174472891) (lf 7822284270745919422504) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725987057755) (lf 93464864047140) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224522429) (lf 1098992666072973320) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15101075617) (lf 7600815242275805528080) (lf 8117459212916736180292) (lf 15101075617)) (node (lf 7047012361) (lf 12482871354) (lf 7047012361) (lf 7047012361)) (node (lf 1925315) (lf 936846585403932722) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 828743699055018004) (lf 3293453) (lf 3293453)))) (node (node (node (lf 891803995751956615) (lf 3162451) (lf 134148203610148) (lf 891803995751956615)) (node (lf 8633913991695749628042) (lf 14630469656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6510223377) (lf 1080987063388209228) (lf 6510223377) (lf 6510223377)) (node (lf 16040714415) (lf 666609712007053320) (lf 16040714415) (lf 16040714415))) (node (node (lf 114359947894924) (lf 927831143100301328) (lf 990885383489945642) (lf 114359947894924)) (node (lf 101717107957911) (lf 113254932774940) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653364884) (lf 891817738975625228) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781943) (lf 114354578391048) (lf 16577781943) (lf 16577781943))) (node (node (lf 981886983751221386) (lf 927841589735833654) (lf 909824988243640370) (lf 981886983751221386)) (node (lf 96718788228421268288241712) (lf 7896161319033439420456) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 68725718556701) (lf 120952655151140) (lf 68725718556701) (lf 68725718556701)) (node (lf 909407) (lf 8707529812508821061644) (lf 909407) (lf 909407))) (node (node (lf 30239724216359) (lf 9664299024) (lf 990899677141106756) (lf 30239724216359)) (node (lf 99740291179273090748661770) (lf 14227767372) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443613413) (lf 909834889686761540) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 1098959680723877908) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155659) (lf 3260715) (lf 8117450179329202356244) (lf 155659)) (node (lf 8486322021408760414342) (lf 8043708236831480463376) (lf 8707854105766852788298) (lf 8486322021408760414342)) (node (lf 44535388872717) (lf 131956428636256) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742795) (lf 1099000917779185732) (lf 7315742795) (lf 7315742795))) (node (node (lf 1155085) (lf 3514795) (lf 111057654333476) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 963886874261880856) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 120410953392339) (lf 76972189384712) (lf 120410953392339) (lf 120410953392339)) (node (lf 140753663541456) (lf 909808493555515400) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 46731190542357) (lf 131954482479128) (lf 936852081955274800) (lf 46731190542357)) (node (lf 12953526441) (lf 95668786282536) (lf 12953526441) (lf 12953526441)) (node (lf 712729) (lf 1004396185324437524) (lf 712729) (lf 712729)) (node (lf 16846250203) (lf 945859281344233480) (lf 16846250203) (lf 16846250203))) (node (node (lf 86441664369572614215221262) (lf 981897979403911246) (lf 8117450199120411656248) (lf 86441664369572614215221262)) (node (lf 97926681115943859833552900) (lf 131953073193006) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827031) (lf 990896932791222314) (lf 1827031) (lf 1827031)) (node (lf 8657969249) (lf 9002812825677532119052) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 8707809040083765051412) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 116553869918232) (lf 1099008059235991656) (lf 57728185999397)) (node (lf 131405666967755) (lf 8855365002464456196160) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930661) (lf 122609103339594) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3154239499) (lf 3482023) (lf 91266444820518) (lf 3154239499)) (node (lf 62125695639569) (lf 963862685005709340) (lf 62125695639569) (lf 62125695639569)) (node (lf 51132995625029) (lf 111057050353672) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315731) (lf 114354578292744) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838675991) (lf 837761900606865448) (lf 936859778536783920) (lf 5838675991)) (node (lf 138001260044443) (lf 117659019165736) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003542139035) (lf 945837291984273428) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852565098911132447113276) (lf 990900775847247880) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2214830105) (lf 79169937670160) (lf 8117477222917199183932) (lf 2214830105)) (node (lf 1035941177349128326) (lf 8855446057362144362542) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 942187) (lf 122609640030256) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 7453376395475658784780) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543577607) (lf 3244363) (lf 801734195516096548) (lf 1543577607)) (node (lf 10994520702000933650442) (lf 11677319192) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7583965263) (lf 1080977167783411788) (lf 7583965263) (lf 7583965263)) (node (lf 7584211047) (lf 1098993765584724050) (lf 7584211047) (lf 7584211047))) (node (node (lf 26940249612297) (lf 3539325) (lf 990885382684278826) (lf 26940249612297)) (node (lf 1089971177395601554) (lf 14630469660) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510330785989) (lf 105012755988492) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135041812513980628) (lf 93461709930504) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 84626873552489231146975240) (lf 1335372) (lf 1099008059235991600) (lf 84626873552489231146975240)) (node (lf 1564735) (lf 8855301938875533361192) (lf 1564735) (lf 1564735)) (node (lf 51133398294557) (lf 103360468844580) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104127525053) (lf 1098999263142838280) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 319523) (lf 8855193839290336739344) (lf 7674755369545411149892) (lf 319523)) (node (lf 860229) (lf 123157785346106) (lf 860229) (lf 860229)) (node (lf 8929278100447367282850) (lf 882810542942093372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 1098959680723779604) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1677860873) (lf 3342675) (lf 936846584397053988) (lf 1677860873)) (node (lf 15906349197) (lf 105558217064472) (lf 15906349197) (lf 15906349197)) (node (lf 123709085573265) (lf 9298113889528636407886) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129722695761) (lf 882782497342062600) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3422724115) (lf 13086457880) (lf 882803388063301680) (lf 3422724115)) (node (lf 100617327796375) (lf 131948912148508) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 936825694683004940) (lf 1761367) (lf 1761367)) (node (lf 17181884660) (lf 129749620228104) (lf 17181884660) (lf 17181884660))) (node (node (lf 51129505521685) (lf 864793393975787578) (lf 8707800049377184710706) (lf 51129505521685)) (node (lf 106115557171361) (lf 9298113868637915480104) (lf 106115557171361) (lf 106115557171361)) (node (lf 123709890978005) (lf 129755190755364) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105583) (lf 909804095509135372) (lf 2105583) (lf 2105583))) (node (node (lf 56628540137479) (lf 119856431841296) (lf 1098986069003403332) (lf 56628540137479)) (node (lf 120410416439435) (lf 16107044940) (lf 120410416439435) (lf 120410416439435)) (node (lf 1892455) (lf 936856481008582724) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 801722104512135188) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3506479) (lf 891794097059708948) (lf 1204357)) (node (lf 31338833174565) (lf 8855391997673941401616) (lf 945870277937086544) (lf 31338833174565)) (node (lf 59929625468997) (lf 864793388137316410) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040960235) (lf 1004423676470984774) (lf 16040960235) (lf 16040960235))) (node (node (lf 42333143965709) (lf 3260771) (lf 115455700910116) (lf 42333143965709)) (node (lf 1071961176664260774) (lf 1080981565829988376) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120410819158163) (lf 6375637000) (lf 120410819158163) (lf 120410819158163)) (node (lf 7852679251) (lf 81370839941128) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981044251920580612) (lf 100066497314844) (lf 1098981670956531760) (lf 10182981044251920580612)) (node (lf 32439015923739) (lf 7600842277067709333544) (lf 32439015923739) (lf 32439015923739)) (node (lf 794649) (lf 860290892853379092) (lf 794649) (lf 794649)) (node (lf 2072701) (lf 1098981670956531720) (lf 2072701) (lf 2072701))) (node (node (lf 1564833) (lf 963886881576763476) (lf 8117477220718175928376) (lf 1564833)) (node (lf 125357547602052) (lf 7822284274044454305838) (lf 125357547602052) (lf 125357547602052)) (node (lf 141302345474257) (lf 105015306240048) (lf 141302345474257) (lf 141302345474257)) (node (lf 17249050865) (lf 8117396131735627300876) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 9003001981259928535060) (lf 2483101701)) (node (lf 57727649128457) (lf 138546786828312) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405666967695) (lf 8265105220901695832128) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429788193594314408012) (lf 945870277333106768) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 9731956871) (lf 3277173) (lf 846767996390572070) (lf 9731956871)) (node (lf 11216124826914795094032) (lf 11677319196) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 46734814781461) (lf 120959097602056) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936101522781798484) (lf 129749620129800) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282159251) (lf 1008898686447255592) (lf 1098989367538040880) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 138549740404776) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675210) (lf 1004423673115541524) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245757) (lf 945866977925742600) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 2214797329) (lf 9663905808) (lf 936852083566051388) (lf 2214797329)) (node (lf 581701) (lf 12214435894) (lf 581701) (lf 581701)) (node (lf 1990885) (lf 129757338239024) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 8707773006888699510796) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3375437) (lf 103358119936036) (lf 2617434119)) (node (lf 90068884532267569981440010) (lf 1080959575597105176) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62127843434513) (lf 1135023662652096588) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194347) (lf 122610311299164) (lf 16175194347) (lf 16175194347))) (node (node (lf 82209907429036952849072136) (lf 92369916026920) (lf 7231970447087142141994) (lf 82209907429036952849072136)) (node (lf 31339772796967) (lf 864791188308672540) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112149942421) (lf 105012756086796) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 93465468026888) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107144219) (lf 14362632278) (lf 7674728338052042227762) (lf 6107144219)) (node (lf 516143) (lf 981877083783921704) (lf 516143) (lf 516143)) (node (lf 53332555767885) (lf 108864469516324) (lf 53332555767885) (lf 53332555767885)) (node (lf 9445872513899808129212) (lf 666609713080860684) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1400995) (lf 7822203192758487072784) (lf 8117504248913009967172) (lf 1400995)) (node (lf 663561) (lf 113262583201856) (lf 663561) (lf 663561)) (node (lf 7047258181) (lf 945860937725395004) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 846758097833033748) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1138699) (lf 3539291) (lf 936849882931986468) (lf 1138699)) (node (lf 129754989936780) (lf 1135012667535654936) (lf 129754989936780) (lf 129754989936780)) (node (lf 123159329751184) (lf 8855446074954330406990) (lf 123159329751184) (lf 123159329751184)) (node (lf 62129454063665) (lf 990868890009567240) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403094675) (lf 1335320) (lf 846777889042399280) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 981901273039798300) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 990868890211549196) (lf 118211661586583) (lf 118211661586583)) (node (lf 17181884600) (lf 990889780730806280) (lf 17181884600) (lf 17181884600))) (node (node (lf 51131384569869) (lf 1080966176089964602) (lf 990889781536456754) (lf 51131384569869)) (node (lf 1153027620231151776) (lf 8265123222106065813544) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1135030266232520916) (lf 105014500917286) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2056431) (lf 9002758782482003574796) (lf 2056431) (lf 2056431))) (node (node (lf 88859811120682653817520134) (lf 7084387473004291375120) (lf 8117504250012521594950) (lf 88859811120682653817520134)) (node (lf 1053962173196812426) (lf 123159127523406) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7986798631) (lf 1004418178778546244) (lf 7986798631) (lf 7986798631)) (node (lf 3260709) (lf 7453313349478921994260) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3195187) (lf 8707773011286746021908) (lf 1204359)) (node (lf 57727649128487) (lf 8855401004873196158992) (lf 9003002014245277368400) (lf 57727649128487)) (node (lf 100344827939109294114947140) (lf 8265105217603160948794) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 936859779543466058) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887797112474236461060) (lf 3178861) (lf 129749620686884) (lf 9887797112474236461060)) (node (lf 35737416622121) (lf 1080987063388209176) (lf 35737416622121) (lf 35737416622121)) (node (lf 8929188018558074372242) (lf 6375735304) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8255332403) (lf 93461307228168) (lf 8255332403) (lf 8255332403))) (node (node (lf 14228299922) (lf 113260637044764) (lf 990899676335603760) (lf 14228299922)) (node (lf 103916399648939) (lf 8855220874082240544808) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398212635) (lf 1004410478975811604) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329366109) (lf 945863679390810120) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564827) (lf 1008926174237950042) (lf 8707854095871248138296) (lf 1564827)) (node (lf 5839118407) (lf 9298023799943902789678) (lf 5839118407) (lf 5839118407)) (node (lf 1153045214564941984) (lf 107764957872176) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105569) (lf 7453331359479384997900) (lf 2105569) (lf 2105569)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 91262686642212) (lf 2483200005)) (node (lf 12349415590) (lf 92364077334552) (lf 12349415590) (lf 12349415590)) (node (lf 8781650092566125265038) (lf 9298140903429819285568) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175177963) (lf 122609505992784) (lf 16175177963) (lf 16175177963))) (node (node (lf 13892706443) (lf 3449251) (lf 936839988938145830) (lf 13892706443)) (node (lf 11289668611578869858322) (lf 1080959575597105180) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6241820693) (lf 6980100104) (lf 6241820693) (lf 6241820693)) (node (lf 13724936101522781798484) (lf 846767993437601800) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14429905047) (lf 11677491246) (lf 1098992666072973360) (lf 14429905047)) (node (lf 68723839311931) (lf 837761894768394280) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956382669815962) (lf 1062954525352886292) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719069) (lf 945870276460675080) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6509830161) (lf 6420223621556246741008) (lf 9003002003250161090620) (lf 6509830161)) (node (lf 7047094343) (lf 123157516910646) (lf 7047094343) (lf 7047094343)) (node (lf 1990887) (lf 882810542271004722) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 8707854071681992327180) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 114354578391076) (lf 13355835527)) (node (lf 12550758539) (lf 622616) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192781) (lf 1135024762163740748) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943823) (lf 129757338239080) (lf 16040943823) (lf 16040943823))) (node (node (lf 87970662170764) (lf 10939924496) (lf 882798992432857130) (lf 87970662170764)) (node (lf 93694038668630720082395158) (lf 981890277923356700) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007206549) (lf 846753702135431180) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023607) (lf 103358119936008) (lf 2023607) (lf 2023607))) (node (node (lf 14698111123) (lf 16107462768) (lf 9002902918560800620594) (lf 14698111123)) (node (lf 1564847) (lf 8043708250025619996712) (lf 1564847) (lf 1564847)) (node (lf 53332555702301) (lf 114355585286180) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056879) (lf 7231790286609372577804) (lf 1056879) (lf 1056879))) (node (node (lf 10773348921001831055364) (lf 9297942718657935556624) (lf 8117513256112264724548) (lf 10773348921001831055364)) (node (lf 50033081294923) (lf 123158187999296) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315693605) (lf 1098983325056270396) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 936830091722620948) (lf 3391773) (lf 3391773)))) (node (node (node (lf 5033517067) (lf 3293533) (lf 103361072824356) (lf 5033517067)) (node (lf 26941189349391) (lf 119852807847960) (lf 26941189349391) (lf 26941189349391)) (node (lf 131956429430928) (lf 8855446078252865290324) (lf 131956429430928) (lf 131956429430928)) (node (lf 111225898279995991730552880) (lf 81366276538376) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14161207443) (lf 13086851096) (lf 945857082320945200) (lf 14161207443)) (node (lf 35737953558569) (lf 981902372551442460) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553951382) (lf 122604942589964) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615675) (lf 891813885987192840) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663780156267462668) (lf 1008911880586788928) (lf 7453331383668640809016) (lf 85837127663780156267462668)) (node (lf 614467) (lf 9298167911833444024360) (lf 614467) (lf 614467)) (node (lf 138553297944788) (lf 1004413778718703654) (lf 138553297944788) (lf 138553297944788)) (node (lf 2023647) (lf 891789696731316236) (lf 2023647) (lf 2023647))) (node (node (lf 100616656707719) (lf 8855301925681393827856) (lf 1062958370959196230) (lf 100616656707719)) (node (lf 51132458688581) (lf 123159530176596) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577781927) (lf 107759119401023) (lf 16577781927) (lf 16577781927)) (node (lf 3211559) (lf 828743702276407316) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 7453367392674450538516) (lf 286725)) (node (lf 6715398561535624495238) (lf 1008885487811264528) (lf 945866979402203210) (lf 6715398561535624495238)) (node (lf 59928551710733) (lf 131955757547606) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584161833) (lf 1062972120760156228) (lf 7584161833) (lf 7584161833))) (node (node (lf 11476885643) (lf 3440993) (lf 1062957271447273508) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 1008919572671741976) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102157552558725185994768402) (lf 9298167939321234718810) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140753663541484) (lf 846758097832804360) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1220629) (lf 119859854393368) (lf 882808885621522480) (lf 1220629)) (node (lf 106115288719529) (lf 1135026961187029020) (lf 106115288719529) (lf 106115288719529)) (node (lf 5839167513) (lf 81370236092436) (lf 5839167513) (lf 5839167513)) (node (lf 16980598971) (lf 891816085010481160) (lf 16980598971) (lf 16980598971))) (node (node (lf 221199) (lf 123156241842252) (lf 7453367412465659838520) (lf 221199)) (node (lf 1728707) (lf 116559910174766) (lf 1728707) (lf 1728707)) (node (lf 778319) (lf 882810541734133802) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 1062926485121531916) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597579) (lf 3277113) (lf 9002947938064399990804) (lf 1597579)) (node (lf 26940786647049) (lf 229400) (lf 1098993765584797778) (lf 26940786647049)) (node (lf 100949364644900102929465358) (lf 1008911876090331200) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224444023324234301610) (lf 1004423676739420234) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140973575) (lf 3375473) (lf 828753594659766310) (lf 1140973575)) (node (lf 62125695688721) (lf 92364077334556) (lf 62125695688721) (lf 62125695688721)) (node (lf 5704933445) (lf 108864469516296) (lf 5704933445) (lf 5704933445)) (node (lf 16443662515) (lf 107756703219720) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910035) (lf 11274616867) (lf 990900775847247920) (lf 1677910035)) (node (lf 102816351084699) (lf 11274911784) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733439131) (lf 1004413777510744084) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658419772) (lf 909835981346619400) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1826959) (lf 783705503086870544) (lf 8707746011679214305340) (lf 1826959)) (node (lf 127008023109831) (lf 8855392014166615818286) (lf 127008023109831) (lf 127008023109831)) (node (lf 942181) (lf 122609103093808) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 8117450174931155845132) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 91266444738596) (lf 13221666949)) (node (lf 1400875) (lf 1008898681950502936) (lf 1400875) (lf 1400875)) (node (lf 62127843434573) (lf 963883575726948428) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484325) (lf 1004423677276291154) (lf 16980484325) (lf 16980484325))) (node (node (lf 26939175837705) (lf 3416479) (lf 846770192460939306) (lf 26939175837705)) (node (lf 133603213598867) (lf 13825064988) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995510293) (lf 134148203995144) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549861) (lf 91266444738568) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677893641) (lf 12214362166) (lf 1098999263142838320) (lf 1677893641)) (node (lf 16980091067) (lf 7896071247040891846696) (lf 16980091067) (lf 16980091067)) (node (lf 53332555816989) (lf 12818186276) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664527069) (lf 115455700910088) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 123158188531856) (lf 7822176171160722800656) (lf 891820485338775620) (lf 123158188531856)) (node (lf 663621) (lf 113262180548666) (lf 663621) (lf 663621)) (node (lf 1925283) (lf 1004423675128807474) (lf 1925283) (lf 1925283)) (node (lf 3326221) (lf 936830091722522644) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1677795335) (lf 3227987) (lf 882803388063301668) (lf 1677795335)) (node (lf 12684976269) (lf 15033171992) (lf 12684976269) (lf 12684976269)) (node (lf 7583965201) (lf 1135030259721961548) (lf 7583965201) (lf 7583965201)) (node (lf 8855513644349823500462) (lf 76968229961736) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1204243) (lf 1008895936393117712) (lf 9003074050948594499626) (lf 1204243)) (node (lf 135802102669491) (lf 116553870311452) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098995421161226388) (lf 891789698409218060) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577650871) (lf 115454224236552) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944730714125) (lf 963870386754863158) (lf 9002920932959310135346) (lf 15944730714125)) (node (lf 96718788228421268288241696) (lf 8043735271623384268840) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68725718491165) (lf 122610311200804) (lf 68725718491165) (lf 68725718491165)) (node (lf 115457138689183988937637950) (lf 9002677717688710758412) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 30239724199943) (lf 113259361976336) (lf 8707854102468317904964) (lf 30239724199943)) (node (lf 99740291233316286277107722) (lf 14362001484) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906676933) (lf 909834883244310596) (lf 15906676933) (lf 15906676933)) (node (lf 3408159) (lf 7305712375291212873748) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309867) (lf 882786897804951572) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 8265069165716397735952) (lf 1062960569982451786) (lf 8486322024707295297670)) (node (lf 59929625501773) (lf 138553498501216) (lf 59929625501773) (lf 59929625501773)) (node (lf 7315742763) (lf 1004413780866187334) (lf 7315742763) (lf 7315742763))) (node (node (lf 15944059559947) (lf 3539297) (lf 1062960569982205988) (lf 15944059559947)) (node (lf 96218744414351) (lf 1008922871206674456) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605092925651) (lf 105013292728328) (lf 133605092925651) (lf 133605092925651)) (node (lf 140753663525072) (lf 936830091722391560) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 10182728842672787832836) (lf 138551552344088) (lf 990895278289027120) (lf 10182728842672787832836)) (node (lf 105565532897448) (lf 6862972514117985091624) (lf 105565532897448) (lf 105565532897448)) (node (lf 794709) (lf 81370236190740) (lf 794709) (lf 794709)) (node (lf 16846250171) (lf 990895278289027080) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319067) (lf 1008919577168183374) (lf 882806689014251576) (lf 1319067)) (node (lf 125908377182341) (lf 138550143057966) (lf 125908377182341) (lf 125908377182341)) (node (lf 1827023) (lf 1062954526829281322) (lf 1827023) (lf 1827023)) (node (lf 8657969217) (lf 7231952416195958210572) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1089541) (lf 3522875) (lf 9002956945263654748180) (lf 1089541)) (node (lf 57727112224777) (lf 117653515763736) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858300559) (lf 7896161332227578953792) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930637) (lf 1062972121162809418) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3154239495) (lf 3506545) (lf 6936777503711955402790) (lf 3154239495)) (node (lf 62126769446929) (lf 981877083783626780) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327672045651) (lf 122609103093768) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315699) (lf 115454224138248) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691175955) (lf 864783498371137576) (lf 990902974870536240) (lf 3691175955)) (node (lf 7010609527555859234970) (lf 119858042454056) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003407855819) (lf 1004418175557320724) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792886373586534460) (lf 108858631045128) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2214830097) (lf 954842291477086224) (lf 909830485801779260) (lf 2214830097)) (node (lf 1035945575395639430) (lf 9298167915131978907694) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 106994141370981130044981282) (lf 120952655151152) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 891789699013197836) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3260747) (lf 909820588183601188) (lf 2617319431)) (node (lf 10994736881380318601250) (lf 864786790262095896) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 5436465169) (lf 963886874261880908) (lf 5436465169) (lf 5436465169)) (node (lf 7584211023) (lf 120953259130943) (lf 7584211023) (lf 7584211023))) (node (node (lf 82208726765350394861289480) (lf 3359103) (lf 1098971775351783466) (lf 82208726765350394861289480)) (node (lf 1089973376418857106) (lf 15033171996) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134705007206611) (lf 76972189581324) (lf 134705007206611) (lf 134705007206611)) (node (lf 2023543) (lf 882798990016725000) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 13825761358) (lf 8117396152626348228658) (lf 1269787)) (node (lf 532543) (lf 9298023796645367906344) (lf 532543) (lf 532543)) (node (lf 68725718605901) (lf 107764957872164) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445872513900345131228) (lf 129749620686856) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 352291) (lf 9297915697060171284496) (lf 8117477227315245695044) (lf 352291)) (node (lf 565257) (lf 131953878499386) (lf 565257) (lf 565257)) (node (lf 1876069) (lf 1004410481660166204) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 747678908983590932) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2751602697) (lf 3359067) (lf 945853783786012708) (lf 2751602697)) (node (lf 12617859212) (lf 963875879145439256) (lf 12617859212) (lf 12617859212)) (node (lf 132505178595473) (lf 8043744299713359953998) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722695729) (lf 891789696731021320) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5570207763) (lf 92369915805720) (lf 936846584397054000) (lf 5570207763)) (node (lf 135801968418983) (lf 138546787221532) (lf 135801968418983) (lf 135801968418983)) (node (lf 5839151175) (lf 1004417075508805644) (lf 5839151175) (lf 5839151175)) (node (lf 140753999134904) (lf 134148203610120) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 33537050976269) (lf 102265520750650) (lf 9002947954557074407474) (lf 33537050976269)) (node (lf 141300197728441) (lf 8043744278822639026216) (lf 141300197728441) (lf 141300197728441)) (node (lf 139103322218715) (lf 129757338239012) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105567) (lf 990868890009763852) (lf 2105567) (lf 2105567))) (node (node (lf 88858040197222780681601030) (lf 123154966773776) (lf 8117477228414757322822) (lf 88858040197222780681601030)) (node (lf 1053962173398212802) (lf 16912449612) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7047274567) (lf 1004417079266902084) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 6936804515414115024916) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 9002902902068126203924) (lf 1335429)) (node (lf 22542605918217) (lf 9298113855443775946768) (lf 9002956978249003581520) (lf 22542605918217)) (node (lf 51132458639373) (lf 8265006138411358617658) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846266603) (lf 108864469794886) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887580933094851559428) (lf 3309923) (lf 1098993765584617508) (lf 9887580933094851559428)) (node (lf 1071961176664260750) (lf 1135024762163740696) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410953375891) (lf 14965571592) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679219) (lf 1062930883167813640) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981046450943836164) (lf 102265520603164) (lf 891820483057057840) (lf 10182981046450943836164)) (node (lf 67623924949035) (lf 7822203205952626606120) (lf 67623924949035) (lf 67623924949035)) (node (lf 1794139) (lf 1004406080929234964) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 891820483057057800) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1826977) (lf 1008922875703066708) (lf 8707773031077955321912) (lf 1826977)) (node (lf 1026937276495052932) (lf 7896071250339426730030) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 123709890896033) (lf 105015708942384) (lf 123709890896033) (lf 123709890896033)) (node (lf 17249050849) (lf 8707691942095406694412) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 1062930883168501780) (lf 1409392645)) (node (lf 57728185999369) (lf 783718697226534936) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532717255) (lf 8855401031261475225664) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788191944845590604) (lf 990906273606893648) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11745239183) (lf 3309941) (lf 7305793449980110340134) (lf 11745239183)) (node (lf 1466419) (lf 864786790262095900) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 120952655151112) (lf 64327135158293) (lf 64327135158293)) (node (lf 1675407238955417700) (lf 134148203511816) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 14429642899) (lf 1080956280485314600) (lf 945870276460675120) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 8043600163634562908200) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8191345281055680184474) (lf 105013293416468) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067180221) (lf 111057654333448) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 4362346521) (lf 837748699420655632) (lf 8707800054874742849596) (lf 4362346521)) (node (lf 7047012421) (lf 113261912113206) (lf 7047012421) (lf 7047012421)) (node (lf 1876163) (lf 134148203995184) (lf 1876163) (lf 1876163)) (node (lf 3408135) (lf 936825695286984716) (lf 3408135) (lf 3408135)))) (node (node (node (lf 4765048839) (lf 3391821) (lf 107756703318052) (lf 4765048839)) (node (lf 12550791339) (lf 12214255640) (lf 12550791339) (lf 12550791339)) (node (lf 6510223437) (lf 981902372551442508) (lf 6510223437) (lf 6510223437)) (node (lf 16175194343) (lf 1098999263142862940) (lf 16175194343) (lf 16175194343))) (node (node (lf 82209907429036952849055752) (lf 107212047581200) (lf 8117414162626811232298) (lf 82209907429036952849055752)) (node (lf 30239992635415) (lf 105558217064476) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319253) (lf 76972189679628) (lf 134704470319253) (lf 134704470319253)) (node (lf 2023667) (lf 1098971775351734280) (lf 2023667) (lf 2023667))) (node (node (lf 3959644179) (lf 14362894422) (lf 882803390479368242) (lf 3959644179)) (node (lf 1581247) (lf 1008898681950797864) (lf 1581247) (lf 1581247)) (node (lf 68725987057749) (lf 111063492804644) (lf 68725987057749) (lf 68725987057749)) (node (lf 9335178535360133824700) (lf 666609713886167052) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1466531) (lf 7895990169053459496976) (lf 936856481612562500) (lf 1466531)) (node (lf 7047094281) (lf 116561118134336) (lf 7047094281) (lf 7047094281)) (node (lf 7047258149) (lf 990896933999181884) (lf 7047258149) (lf 7047258149)) (node (lf 3326229) (lf 882786895388868628) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2885787659) (lf 3178845) (lf 990893079265738788) (lf 2885787659)) (node (lf 15839232140) (lf 113254932774936) (lf 15839232140) (lf 15839232140)) (node (lf 131955422773392) (lf 8855401042256591503444) (lf 131955422773392) (lf 131955422773392)) (node (lf 111225898279995991999184976) (lf 76972793364488) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12013707411) (lf 548888) (lf 882806686598234160) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 1008922871206674460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 1004423672578670604) (lf 135804116066455) (lf 135804116066455)) (node (lf 17181868216) (lf 97863514603528) (lf 17181868216) (lf 17181868216))) (node (node (lf 85837127537679366701088780) (lf 105564055633984) (lf 9003001997752602951730) (lf 85837127537679366701088780)) (node (lf 1153027620231119008) (lf 8855419032465845207080) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123160135155924) (lf 91265840840742) (lf 123160135155924) (lf 123160135155924)) (node (lf 2056415) (lf 828739301008605196) (lf 2056415) (lf 2056415))) (node (node (lf 100617059377319) (lf 7822284257551779889168) (lf 936857581124190278) (lf 100617059377319)) (node (lf 8634058124478159274122) (lf 131955220676686) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911047) (lf 990899682979577924) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 7674674278363839266836) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3227955) (lf 9002920916466635718676) (lf 1335431)) (node (lf 31338833174537) (lf 9298122862643030704144) (lf 1098992666073170000) (lf 31338833174537)) (node (lf 100344237589254090412032012) (lf 8855446063959214129210) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 1004417079669555274) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731940491) (lf 3244397) (lf 134148204068900) (lf 9731940491)) (node (lf 26941189333009) (lf 1135030259721961496) (lf 26941189333009) (lf 26941189333009)) (node (lf 8929206032956583854226) (lf 105015306240008) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7718199347) (lf 3221520392) (lf 7718199347) (lf 7718199347))) (node (node (lf 116558232961156) (lf 123156241842204) (lf 107759119401008) (lf 116558232961156)) (node (lf 103916399648923) (lf 9297942731852075089960) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357961242) (lf 891817739512496148) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366077) (lf 990899676335603720) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1826971) (lf 1080983768276009050) (lf 7453367414664683094076) (lf 1826971)) (node (lf 6912925767) (lf 981880382318805038) (lf 6912925767) (lf 6912925767)) (node (lf 9445746397716005126304) (lf 107758515421232) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2105537) (lf 846753702739410956) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 828753594659684388) (lf 4630683653)) (node (lf 1384614) (lf 927833887449874456) (lf 1384614) (lf 1384614)) (node (lf 8781650092016033906830) (lf 8855446067257749012544) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484331) (lf 1062963868517261392) (lf 16980484331) (lf 16980484331))) (node (node (lf 11745222791) (lf 3187075) (lf 945847188192903206) (lf 11745222791)) (node (lf 11289920813158002606098) (lf 12214255644) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7852433477) (lf 14966128648) (lf 7852433477) (lf 7852433477)) (node (lf 1675407238955302996) (lf 882796790993436680) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 963870385950048390) (lf 864786796906020910) (lf 115455700910128) (lf 963870385950048390)) (node (lf 68723570860061) (lf 7600896320263237877800) (lf 68723570860061) (lf 68723570860061)) (node (lf 1810525) (lf 1062972117538930708) (lf 1810525) (lf 1810525)) (node (lf 141304224719037) (lf 990906273405468680) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6510092321) (lf 92368640737296) (lf 1062952873401057340) (lf 6510092321)) (node (lf 5436399625) (lf 131953610063926) (lf 5436399625) (lf 5436399625)) (node (lf 1892547) (lf 1004410480989077554) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 1062926485121990668) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208417415) (lf 3408207) (lf 120952453464100) (lf 11208417415)) (node (lf 15772115115) (lf 13825064984) (lf 15772115115) (lf 15772115115)) (node (lf 53331750395921) (lf 1008926169741606988) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040943791) (lf 134153237332072) (lf 16040943791) (lf 16040943791))) (node (node (lf 114358941237388) (lf 9664225296) (lf 891806191687614506) (lf 114358941237388)) (node (lf 93696104730989123407855638) (lf 1008911876090232860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 882810539720867852) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880279) (lf 107756703318024) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627467) (lf 16912769148) (lf 7674755359649806499890) (lf 12550627467)) (node (lf 1581121) (lf 8265069178910537269288) (lf 1581121) (lf 1581121)) (node (lf 68725987057693) (lf 115461539381284) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056863) (lf 7453151215494289850380) (lf 1056863) (lf 1056863))) (node (node (lf 10773348921001831055364) (lf 100065222246416) (lf 945863680867319876) (lf 10773348921001831055364)) (node (lf 58829979639883) (lf 131954281152576) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852564549) (lf 1098981670956818492) (lf 7852564549) (lf 7852564549)) (node (lf 3440925) (lf 990873288056373268) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9597722763) (lf 3342685) (lf 891820483057057828) (lf 9597722763)) (node (lf 26941189316623) (lf 123151745384472) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 9298167936022699835476) (lf 1728595) (lf 1728595)) (node (lf 111225898279994892218925104) (lf 765693303332175880) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 12013756563) (lf 113262784528408) (lf 990893079265738800) (lf 12013756563)) (node (lf 35737953558553) (lf 1008923970718318620) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553853078) (lf 1062972117002059788) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255135803) (lf 936849882931986440) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736230924) (lf 1080969474624847936) (lf 8117414170323392626744) (lf 85837127663781805736230924)) (node (lf 680003) (lf 100067235512366) (lf 680003) (lf 680003)) (node (lf 138553499295956) (lf 1004423674323501094) (lf 138553499295956) (lf 138553499295956)) (node (lf 2023615) (lf 909804095509233676) (lf 2023615) (lf 2023615))) (node (node (lf 127004935774343) (lf 9298023783451228373008) (lf 1098987168515031110) (lf 127004935774343)) (node (lf 59928551710789) (lf 131955623329876) (lf 59928551710789) (lf 59928551710789)) (node (lf 15503777959) (lf 107764958167108) (lf 15503777959) (lf 15503777959)) (node (lf 3227943) (lf 8707691946493453205524) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90119) (lf 3195179) (lf 7674728321559367811092) (lf 90119)) (node (lf 8486322024707362447522) (lf 1080943082922934288) (lf 8707809069770579001418) (lf 8486322024707362447522)) (node (lf 51132727140421) (lf 123159932829786) (lf 51132727140421) (lf 51132727140421)) (node (lf 13282160193960349040680) (lf 1098986074036666436) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624369291) (lf 3473761) (lf 108858631045156) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 1080977167783411736) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102158438002440724053245970) (lf 107764958093380) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507124990160) (lf 882786895388639240) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 15944596496403) (lf 123158389325848) (lf 891816085010481200) (lf 15944596496403)) (node (lf 12953526455) (lf 1080987063388209180) (lf 12953526455) (lf 12953526455)) (node (lf 794711) (lf 122605478903828) (lf 794711) (lf 794711)) (node (lf 16846315739) (lf 909830483788398600) (lf 16846315739) (lf 16846315739))) (node (node (lf 188431) (lf 131952334995532) (lf 7674728341350577111096) (lf 188431)) (node (lf 1613893) (lf 119858445107246) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 1004410480452206634) (lf 1843423) (lf 1843423)) (node (lf 8658067553) (lf 7674647252368028483596) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335443) (lf 3359035) (lf 8117513229723985657876) (lf 1335443)) (node (lf 57727649128485) (lf 105557411463192) (lf 1062970465587101788) (lf 57727649128485)) (node (lf 100949364644900102929432590) (lf 1080969471202000960) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 111063493050442) (lf 1941613) (lf 1941613))) (node (node (lf 3154255887) (lf 3408241) (lf 846767993437683750) (lf 3154255887)) (node (lf 35737416572945) (lf 927833887449874460) (lf 35737416572945) (lf 35737416572945)) (node (lf 7852433491) (lf 108858027065352) (lf 7852433491) (lf 7852433491)) (node (lf 16577880275) (lf 108856349065224) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910023) (lf 11275624488) (lf 108858631045168) (lf 1677910023)) (node (lf 138001260109995) (lf 113260972589096) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003542139083) (lf 936830092729516052) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658288700) (lf 936857579513495560) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627507527822) (lf 9663873040) (lf 7674737350748855124028) (lf 8191210140627507527822)) (node (lf 1035945575865442498) (lf 8855401021365870575662) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 876647) (lf 114355585286192) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 882782499758440460) (lf 3219847) (lf 3219847)))) (node (node (node (lf 107762072780933) (lf 3342661) (lf 1062940778772611108) (lf 107762072780933)) (node (lf 32438747488267) (lf 1080956277062172696) (lf 32438747488267) (lf 32438747488267)) (node (lf 44535523155985) (lf 981897974504865868) (lf 44535523155985) (lf 44535523155985)) (node (lf 1135039063399416036) (lf 115461539561554) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 44531361882121) (lf 3473789) (lf 909820588183650346) (lf 44531361882121)) (node (lf 837769598262853778) (lf 14227767324) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327672045589) (lf 860268902083624972) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980549845) (lf 1062940778772611080) (lf 16980549845) (lf 16980549845))) (node (node (lf 3825410069) (lf 12483584058) (lf 129749620686896) (lf 3825410069)) (node (lf 16980123837) (lf 8043645199630836695080) (lf 16980123837) (lf 16980123837)) (node (lf 51133398294605) (lf 6375735332) (lf 51133398294605) (lf 51133398294605)) (node (lf 139104664527037) (lf 120953259130888) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1335331) (lf 8043537100045640073232) (lf 8707755023276515573828) (lf 1335331)) (node (lf 7047094341) (lf 116560715481146) (lf 7047094341) (lf 7047094341)) (node (lf 1990851) (lf 1004413779926663224) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 945837291111481364) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13745036271621) (lf 3277139) (lf 891810587452260388) (lf 13745036271621)) (node (lf 15906349227) (lf 16107044888) (lf 15906349227) (lf 15906349227)) (node (lf 62128917192721) (lf 1135039055815114828) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 76969035268104) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 1080953530431176720) (lf 828760191729549360) (lf 1543675923)) (node (lf 101717107859607) (lf 119852807847964) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 909804096918732812) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896633) (lf 120952453464072) (lf 16577896633) (lf 16577896633))) (node (node (lf 51129237069845) (lf 1008906383028650038) (lf 7748569357542543196210) (lf 51129237069845)) (node (lf 96718788228421268288176160) (lf 8265096200508301541416) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 105181121531399715726983244) (lf 12818645028) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2105595) (lf 76969035464716) (lf 2105595) (lf 2105595))) (node (node (lf 56628540203047) (lf 116557896908816) (lf 9003002007648207601732) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 14630469708) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443547845) (lf 1004413780731969604) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 7453286327881157722132) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 8707745989688981749780) (lf 1106053)) (node (lf 1384489) (lf 7896161305839299887120) (lf 1098989367538286666) (lf 1384489)) (node (lf 51132727140365) (lf 138554572243056) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449960491) (lf 945864779774967878) (lf 7449960491) (lf 7449960491))) (node (node (lf 42333143932939) (lf 3162467) (lf 990906273405468708) (lf 42333143932939)) (node (lf 131403384971431) (lf 1080980466318344216) (lf 131403384971431) (lf 131403384971431)) (node (lf 118211795902611) (lf 81370235961352) (lf 118211795902611) (lf 118211795902611)) (node (lf 1990771) (lf 945837291111350280) (lf 1990771) (lf 1990771))) (node (node (lf 83418980732527781374738436) (lf 92369915805724) (lf 103361072824368) (lf 83418980732527781374738436)) (node (lf 1531963) (lf 7084333443002902364200) (lf 1531963) (lf 1531963)) (node (lf 6510256153) (lf 122605479002132) (lf 6510256153) (lf 6510256153)) (node (lf 16846119099) (lf 103361072824328) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319063) (lf 1080977171206242382) (lf 8707746009480191049784) (lf 1319063)) (node (lf 125358554259650) (lf 837765193303277614) (lf 125358554259650) (lf 125358554259650)) (node (lf 1843297) (lf 1098983323848310826) (lf 1843297) (lf 1843297)) (node (lf 8657838145) (lf 7453313345080875483148) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 872488965) (lf 3350935) (lf 990873288862040084) (lf 872488965)) (node (lf 31339370061833) (lf 119852807454744) (lf 31339370061833) (lf 31339370061833)) (node (lf 131405666967751) (lf 8265096213702441074752) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788193594314408036) (lf 1098989367538212938) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301985295) (lf 3539313) (lf 7231925408891845099558) (lf 5301985295)) (node (lf 11215908654132681310224) (lf 1008898681950502940) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51132995624981) (lf 114355585286152) (lf 51132995624981) (lf 51132995624981)) (node (lf 16309182643) (lf 120952453365768) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838659591) (lf 92369916100648) (lf 111057654333488) (lf 5838659591)) (node (lf 9224227824150620029098) (lf 123156577386536) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 120410684874907) (lf 990896931314827284) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245805) (lf 1062958370958917640) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 4362346525) (lf 1080943082922508304) (lf 8707773033276978577468) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 102266795671606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892581) (lf 122610311200816) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 8117477196528920117260) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3293515) (lf 97859890708516) (lf 4764803079)) (node (lf 10994736874783047434250) (lf 963865983540641816) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62128917192783) (lf 981901273039798348) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584210991) (lf 120959097700444) (lf 7584210991) (lf 7584210991))) (node (node (lf 82209907429028706310520840) (lf 3383707) (lf 6936777505910978658346) (lf 82209907429028706310520840)) (node (lf 8929061901273685835922) (lf 16107044892) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330785941) (lf 860280996711710732) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986896951) (lf 891806189405683720) (lf 7986896951) (lf 7986896951))) (node (node (lf 1946378259) (lf 14227767331) (lf 7305793456577180106802) (lf 1946378259)) (node (lf 516155) (lf 927833887450169384) (lf 516155) (lf 516155)) (node (lf 51133398229021) (lf 107758515421220) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445872513900345131196) (lf 134148204068872) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 417827) (lf 95667175669776) (lf 909834883848290372) (lf 417827)) (node (lf 7046995977) (lf 138550948364346) (lf 7046995977) (lf 7046995977)) (node (lf 7315726437) (lf 909832140706365500) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 765693303735009300) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2751668233) (lf 3391835) (lf 97863514603556) (lf 2751668233)) (node (lf 15839232170) (lf 1008911876090232856) (lf 15839232170) (lf 15839232170)) (node (lf 132506252353681) (lf 8265105228598277226574) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722499121) (lf 909804095508938760) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5570453523) (lf 107214061027352) (lf 990889780730806320) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 954876376337989660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7986667591) (lf 945860934504169484) (lf 7986667591) (lf 7986667591)) (node (lf 140753999134904) (lf 909824986230177800) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 51129237020685) (lf 927843788759089210) (lf 945853785262669874) (lf 51129237020685)) (node (lf 869299194305118368) (lf 8265105207707556298792) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 139103053766869) (lf 134153237332004) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105535) (lf 76972793561100) (lf 2105535) (lf 2105535))) (node (node (lf 88859811120685952419553314) (lf 131951059927056) (lf 909835983359918150) (lf 88859811120685952419553314)) (node (lf 981897982089117834) (lf 116562057658446) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7047274535) (lf 945863686705791044) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 7231952420594004721684) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 8117477200926966628372) (lf 1597573)) (node (lf 57727112241189) (lf 8043744265628499492880) (lf 990906274210873424) (lf 57727112241189)) (node (lf 59928551661581) (lf 8855301948771138011194) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 108858631249990) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887797105876965343236) (lf 3342691) (lf 120953259130916) (lf 9887797105876965343236)) (node (lf 1071961176664227982) (lf 1008926169741606936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929206034056162730178) (lf 122606686879752) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986896947) (lf 1098959680723648520) (lf 7986896947) (lf 7986896947))) (node (node (lf 10182981046451145187332) (lf 105564055535644) (lf 909834881834975280) (lf 10182981046451145187332)) (node (lf 94905178124558541550665754) (lf 7895990182247599030312) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398278219) (lf 882810540257738772) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732019261) (lf 909834881834975240) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1269911) (lf 1080980469741125716) (lf 8707800052675719594040) (lf 1269911)) (node (lf 1026937276495052932) (lf 8265006131814288850990) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1153045214564942032) (lf 101161445556272) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17249050817) (lf 9002839847275296391180) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 1098959680724336660) (lf 2483134469)) (node (lf 89464347826477860678582280) (lf 11274616856) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8781650092566125297862) (lf 9298122889031309770816) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788193594314358860) (lf 1004423677142073424) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13892722831) (lf 3342709) (lf 882796793409601574) (lf 13892722831)) (node (lf 32439284424723) (lf 95662612267036) (lf 32439284424723) (lf 32439284424723)) (node (lf 6241820741) (lf 122610311200776) (lf 6241820741) (lf 6241820741)) (node (lf 1675407238955417684) (lf 91262686642184) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 12282159239) (lf 11677319203) (lf 990906273405468720) (lf 12282159239)) (node (lf 1548349) (lf 8855256902879259574312) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675162) (lf 81370840555540) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067049149) (lf 1062960569982205960) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6509830169) (lf 864770297587531792) (lf 990895279094595644) (lf 6509830169)) (node (lf 4765294601) (lf 116560447045686) (lf 4765294601) (lf 4765294601)) (node (lf 1876131) (lf 134155384815664) (lf 1876131) (lf 1876131)) (node (lf 3424519) (lf 945832894541742092) (lf 3424519) (lf 3424519)))) (node (node (node (lf 79187223900077411688054791) (lf 3457357) (lf 108856349163556) (lf 79187223900077411688054791)) (node (lf 11745452171) (lf 12482723864) (lf 11745452171) (lf 11745452171)) (node (lf 7583965261) (lf 1008923970718318668) (lf 7583965261) (lf 7583965261)) (node (lf 16175194319) (lf 1099000919389798492) (lf 16175194319) (lf 16175194319))) (node (node (lf 114908697059469) (lf 89619861569552) (lf 9002857878166480322602) (lf 114908697059469)) (node (lf 65424633258023) (lf 954868679756480540) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206597) (lf 860285394758287372) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023655) (lf 97859890708488) (lf 2023655) (lf 2023655))) (node (node (lf 6107389979) (lf 14631067738) (lf 7748524321546269409330) (lf 6107389979)) (node (lf 1564859) (lf 1080956277062467624) (lf 1564859) (lf 1564859)) (node (lf 53332555767837) (lf 111057050353700) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872510601273245884) (lf 6567707499954620760076) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1315073083908046852) (lf 8264925050528321617936) (lf 8707800059272789360708) (lf 1315073083908046852)) (node (lf 860169) (lf 117660629778496) (lf 860169) (lf 860169)) (node (lf 7852630117) (lf 990895278490615868) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 891794094777827348) (lf 3424537) (lf 3424537)))) (node (node (node (lf 5033271307) (lf 3244381) (lf 101162049536036) (lf 5033271307)) (node (lf 1433647) (lf 116553870311448) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670224) (lf 8265123246295321624660) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 111225344864161882050265136) (lf 1062926485121237000) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14161191059) (lf 105564055535640) (lf 891813885987192880) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1080980466318344220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951430) (lf 105012756545548) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056315) (lf 1098976173398310920) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280084) (lf 107215269232704) (lf 1098976173398753330) (lf 85837127663781805736280084)) (node (lf 565315) (lf 9298140890235679752232) (lf 565315) (lf 565315)) (node (lf 1135030266232520916) (lf 860288695038050342) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2056383) (lf 846753699786522636) (lf 2056383) (lf 2056383))) (node (node (lf 96218610196615) (lf 7896071233846752313360) (lf 945864780378947654) (lf 96218610196615)) (node (lf 51132727140427) (lf 117661971955796) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040911015) (lf 990899676537126980) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 7748461254658811691028) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597575) (lf 3277107) (lf 8117504222524730900500) (lf 1597575)) (node (lf 57728185999399) (lf 8265123208911926280208) (lf 9003074071839315427408) (lf 57728185999399)) (node (lf 100344827939109294114947084) (lf 954868679756578880) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846250187) (lf 945866978798223434) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731940485) (lf 3260781) (lf 1099008059235991588) (lf 9731940485)) (node (lf 62125695688745) (lf 783718697226534940) (lf 62125695688745) (lf 62125695688745)) (node (lf 8929206034056095482002) (lf 107764957872136) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 97859890610184) (lf 16577896691) (lf 16577896691))) (node (node (lf 116558232961156) (lf 131952334995484) (lf 1062957271447273520) (lf 116558232961156)) (node (lf 138001394393267) (lf 100066832859176) (lf 138001394393267) (lf 138001394393267)) (node (lf 104576584825608357357895706) (lf 891794096455729172) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329235005) (lf 107759119400968) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237135) (lf 1080987066810892384) (lf 7674728343549600366652) (lf 1237135)) (node (lf 5839052807) (lf 1008901980485681198) (lf 5839052807) (lf 5839052807)) (node (lf 1153045214564843680) (lf 122608700391472) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 17248952545) (lf 8707709956493916209164) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 846767993437601828) (lf 4630814725)) (node (lf 12349415590) (lf 954855485616750616) (lf 12349415590) (lf 12349415590)) (node (lf 1712209) (lf 9298167925027583557696) (lf 1712209) (lf 1712209)) (node (lf 139104396091621) (lf 1062972121565462608) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892968591) (lf 3219847) (lf 990883184466690086) (lf 13892968591)) (node (lf 11289920815357025861650) (lf 12482723868) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 5704818709) (lf 129749620613128) (lf 5704818709) (lf 5704818709)) (node (lf 16980549875) (lf 891803990382395400) (lf 16980549875) (lf 16980549875))) (node (node (lf 1677910037) (lf 864786790463569966) (lf 1098993765584617520) (lf 1677910037)) (node (lf 68723839311901) (lf 8264979106917989695528) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555817045) (lf 1098983322371915796) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224653533) (lf 114356189265928) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12953329809) (lf 7084306408210998558736) (lf 7453376426261984362564) (lf 12953329809)) (node (lf 860231) (lf 138550679928886) (lf 860231) (lf 860231)) (node (lf 1892515) (lf 891817741525762098) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 1098955282677825548) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355901063) (lf 3490127) (lf 6979715108) (lf 13355901063)) (node (lf 15771984011) (lf 14227767320) (lf 15771984011) (lf 15771984011)) (node (lf 62127843418129) (lf 1080983764853276748) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911055) (lf 134148204068959) (lf 16040911055) (lf 16040911055))) (node (node (lf 936836693155233932) (lf 864780748316999696) (lf 909820590197129258) (lf 936836693155233932)) (node (lf 93696104730989123407757334) (lf 1080969471201902620) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653364932) (lf 882782499154460684) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880247) (lf 108856349163528) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111115) (lf 864791194952532022) (lf 7748542335944778924082) (lf 14698111115)) (node (lf 35738222010417) (lf 8855364989270316662824) (lf 35738222010417) (lf 35738222010417)) (node (lf 68725718556749) (lf 115455096930340) (lf 68725718556749) (lf 68725718556749)) (node (lf 1007735) (lf 8117234002149041668108) (lf 1007735) (lf 1007735))) (node (node (lf 1315106069256880132) (lf 102264245534736) (lf 8707809066472044118084) (lf 1315106069256880132)) (node (lf 99740291233317385855918146) (lf 138551351017536) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7852564517) (lf 891820491177246788) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 81370840170516) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10403029131) (lf 3318163) (lf 909834881834975268) (lf 10403029131)) (node (lf 61026184060967) (lf 131948912148504) (lf 61026184060967) (lf 61026184060967)) (node (lf 63228026216531) (lf 8265123247394833252438) (lf 63228026216531) (lf 63228026216531)) (node (lf 132507192107217) (lf 81367081844744) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161240211) (lf 116561319460888) (lf 101162049536048) (lf 14161240211)) (node (lf 31339772715033) (lf 1080981565829988380) (lf 31339772715033) (lf 31339772715033)) (node (lf 9076798001593970114710) (lf 1098983321835044876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 990893079265738760) (lf 16980599027) (lf 16980599027))) (node (node (lf 270363) (lf 1135012670153392192) (lf 846777891995222072) (lf 270363)) (node (lf 1614019) (lf 102266258800686) (lf 1614019) (lf 1614019)) (node (lf 794719) (lf 93464864096298) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 936825693676109836) (lf 1958111) (lf 1958111))) (node (node (lf 100617059360903) (lf 927820693310636048) (lf 8117504252211544850506) (lf 100617059360903)) (node (lf 42336231399437) (lf 138552693194836) (lf 42336231399437) (lf 42336231399437)) (node (lf 1108016365720617126) (lf 107759119622212) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3309863) (lf 8117414150532183326740) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p30313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x162c27c437186aa0dc21b7c35506dd166e2c3859a8a77162429d45378b1214da29ac5890a6914e62c485388b33161c2cc45978b0e165a2cec5870b394c5e1c09332a6270e1498945c98b924c5a93ec58b24f94ab60ea92aca5170d649454395808a0e529a0c6590d151f5e45d87d6a67f03dc08f47e58fca062a401c8bb1005208e45d8822a67b01640d35265a4ca0af299cd3390d714cee32c8684a673211445a53378fa622d299ac5e5072d4cce03085fd075d4cc605e80b900554cbe2b8859aa65b3f74886816d1f014cae25384c1097a402224dc38509354ca61ad80b524dd4c9e0d7833902ef05440bb5325896a476a991c1b1111a05dc3f0c83d0fc14c86382832ea63f195432985caa63b4c7498f817102e6398a98fce9102da39ca98ece851cd205bc786531ba02212a48f05221a066479c2599220a6331da43b8874c89371abc24d513fa2423f8c259913e8937040424d53178b7a007c105433186ae0cc2407c82f101d4c5607b849ca62716242c58496a62317ec2fb8782a61f095419742bd839e0af2986c70506614c2e1c2849a8f7721fc3dd47b3814e0a222f9c5f30d2e0b5c2d681f30f66225a199c35706653ece1ab870506650a5e1ad82968497073403a824a9f5f0a4c7d4c6610cba172a7d2c1cd00ea09421bac7a306e93e8e7d18fa91f4a0ff47dd4fa99f463ebc1fd8fa89f5f10047d1cfb31f5e104c7d153099fa2051476c53078ee21d9c37953058f0a1c9a981c3570d421a9419a51e588060ffc8f2530180724bea97fc3570d421a9419752fd839a01ec12852fb8bb20e2a422c87f10894a96076803b096a49fc923c7d102251f4e43f87d290230ddc20a816f250a4a9442387d5905e1f52404c5b90b761c423fec5fd248d1f263cb8752825b119c0dd878b0afe193c1a980a7061e220444388cf11561f8c40888cd0f9222a497b828901a2034c33c867b048a17bc0268075005e18342e78251101a202443f88b90f5a22443fe800d0b5a07cc09686cf03161d940a686f706654be63d181c306e54bde3278353054a029c14352f58f2e0dca979c78906c94bc62bf878b08ce1642977c1bf06e54bb62eb871d0c694bae2ed860d039a01d40ef824f25d320143f652e78e021e443c152e5870216342c583aea5c70704967459f8f46167a970c1450982044a96fc07b049d206612b825907e5038e45e881881bb038c0c880dc93a30a7c15489d08b3f161c0e1859ea5bb040424f42dd86a20b7296dc5010a1229da96cc38100b602fc1d752d781060fba96ac8cf10214b4e44187db918a1f6a380c7010dfe172a968c1bf259f02d407052cda0b642a410a8ee2a597186c332420983a20822964c08307e1491e0e89246a58f0d543ce830706e94b161aa8374a587054c28f52c18c9e0a7c33d52bf8c9e078c14444398b1a02fc21c52bd81060fca95dc707092214da95bc57f037a4adc2c892b9907222264458888a56f06f41b452b58dfa055c18b52b386ae1c343298782a56316241ab870f0f050e4e0228392a55f1b1c3a852ad8d5e040416552ab816a4aa60df80daa54f1a7c36b85caa54b1324075811483bb17540ee47b98fde22fc3dc46f580820462378c6f50ed21bc2951c89d0fe14a86116923ca53f1c6c20c8634a53b00bc20880c7012d4a6e113923ca53316d42d783aaa52f1c6c26386ba83bf072401b81dea52b182c31852938392077a948c60d0c614a3e420889d91722272946c71d0d754a2e372813b05e5212642488bd107d4a263338474a50f0094008839283b700e40e685e103b54a162ee803d09920e2a941c6ad0e1e0b32940c4b501da045293fc5df03bd49f6372813b09f549ee1be869301da122293cc1150fa31fcc45187d0a4ef026493ac849117a1ef2939c0430725026e0b7841901351a2632b8688a4e306440c782970ef20bd2937c659052d0486381853682370484009811aa4d7161c2cf4637870649aa319c6370b4618ca346d26702311a1e343876b0d1949b630584010c6949ae311808907e149a6386832ea4cf03cc07881a6a4cb206445e88b0a4c70dfc2f283928873198c21c526186fe10a41c985b107e10a561ad82948eaf1634331843c8eab1d543b38756a487075492148018b1a10e23d9c7b31001497e3b2867b119a233c452504d917a2122002c005000217bc0f848579156215a1cac37f07292266306860b2099201645e880490cf183492f481f8802446a3d5c7ab10cd1e9e3d3889890371eac40f47fb8ff622fc40d525f913618d292ec7af1019496e45f87fa872b179c26e839485230d6c148484f86fe0e4a3d7c7af109d49663fd88bf100d1fe645e87f8a4af22e4404525581aa494e443925191561f22927c135027200aa926c137026600aa925c589016e02cc01584930a6e14d430f83f086e70d541b95249814e0a84069524780c2082a460c827119e23021b3c34d06cd49163b7876b04ae0a52921c0f50d4a0b2a920d241232a105c8c25241880a0ffc8c7523f882e467291ec1c903b50b0e0e885bb05860832335d23d0cde19ac887523da22219cc8de5239a47248ee22b84610896312291cd23718c6118c503523788aa11642208a0ca46b016402e81a6a467010c1cb52318082047a917c4a5096e409a7a9d22f246200bc0198f52a46348bc73d80371cc548be018803500763992916c1bd06c9) (ReplayFast.packedGroup 6 0xb0401553e78f424bba3d4c127024a0af440d87a8a7cb09149dbc151067a4eda9f1c1bf25e90bae17582caa7c321bc42e52e18c0a01b497053df8f8a22829eed3bd25e14f6e12a826ca7b30ffc88f53d78dba1e0a9eac3db27a7194421253d18d521e0a9e7c7a106e54f363288286a7971e9c3f753c98c42098a9e3c7030ada1d4a9e2c0a70c9e4bca9e1c33f0f120d9a9e0c55d0f0e16429dfc2550ece1dac199819926fd4ef6443889724a2220496a82ab014e193c96087b30442034a096c2a502594eee9bf93b98ee60cca9dbc6fb06314ed62f38396a7671e249d753b18f421a2a9d7c367275b1ca49d5c89510654ea60fa82f5033e49a29d3c04307214df63c6937ca74b06149c253a38fee211a9d0d2d50f8d4e7e2b6859aa73b1bf41ed851ea737027c06e5399815e109a9cbc70f0a754e5613580dca72719042e55391813e0274015538f8a7614e4245857c8da3119c15693568c97038c3f582bd0da2192c448538d8da20af29aac64d26a94e2e0548427078619ea9c4c2a1014e4e129c3c04101414e161b3935f01a10b163848159058a0cd29c1c64f05464df29c0c0b526ff095414a537da6c64dee4578678a6d318b43c2856502a61be41ed872926d2147a3f2c7db0fc9232e39487e18fc2232a9bcc1570dfa0c629bbc1570a3d4dd61228270a66b4cd42c853738bca0e3a9b8d35f06cd4dbe2fe83aca6db054c2a8936b8df2147a9b4c82f11914d9e456867a8eb7058438785388cfb1de427e46778cfa1d6c33b5365836216429b1c1af26c31e341b3535f8f9620e29aec0b505294d6e3c78366a6b305bc7ef5349816a4d229abc78f06ce4ae695c8590a6ab02a42125353912e19ea457c83b115d4d460e0859aa69f0704935534d8b224d2e44488aca693196414a53478cc60a529a2c651051144fe995913ea5c3034c970867aa6871eac42153358e522254441532fa5e2494c069531b8442417a1bac35506e94c3e40787e8a6031eb43f3525588ce495497852fb83161d92979c0d10cf24b863e688aea5bf195c21d52c38152034a95fc6570d154ade44b8678a55f1964149482d905a2232952c1010d5e0b3294fc00f0036047a94dc7270bae1ca2096c3570259492e058924a8be7072c2f94faf86b63eba94bd32b263549fe01892e0813700d404d52718bae4a5a924c5df251948b62eb929ea3cb0a7c95f49d1869a4ada468c587265d233e20291e4919b105c98047b386a61eca462c35b261d230e15589d0917f0d3497948bd83924a9245dc37725f5204601e88109173184496f481987062062459c581258522ae0c99270915300ec93f48a38bbe4a4a0eec1c903b9222e3c892ae90ff175494d42bb839e0aea0ebc1c903ad0da61a68368850f0d4c143424d839a0932128c1cd04a1094e0e68252849f073412743e786f60f9a438c1b9249116462bf859085bf0d4416f41f3839607ca0f7c1cb03dd07c60e581f083db072c0f6428986a60a221f1c37b07c50b6e1a882da85170d4c145428586a60a120ecc1c903b10afe0e782be907b0d349164365869a0d921b1c34d06c50d861a6836087170ddc1c5448786fa121a241c37d090512161be84848a3f160428f44258b0a10923f1c83d0fc520ee41e883a905b20f441647cd907a1f320c5c88b03151f7e44587de90b3222c42c485f9116217a417c88b10e11f2e44587ca801b20bc00647f7905e1fda3e2c82f0f89208641788208f5b21fc3d6487b90fe21ea3e1c87f0f8521a643f8868912f22ac45447b191761ec244ac8c5118521be462886e90ab231442a4829918a20a2448c8cf11211ed646787b490db233c436485b919e216a413c8cf104d224e45188b290f3228c43c48259146209243bc8b910ed212e45c884a902f22e440b47bf91721efa40ac8bf10291fae45e87ea8f4b22f43d24863917a218a3b2c8d10ec9224646687648b5b224c2d6488f912216b23f5c88f0b591fa644b85ac8fcf22542d6418b8fd2062a3f1c7eb03151ede3f3818a8f6b1f8c0c540578f6a015a3d8c7b700ad00363d8800c8f5b1eb400647a98f5200323d2c7a500194cce02284d9072d0c5e1a7831686330d3c18c451d8b021472213c585084d0f861bd83e087cb0dec1f243df86f60f7a244c37d091148be25f922ea6430dfc99a531586ae4c82090c58902410dd60e18374a4670dfc919530d86ae4c3297ec38526294bc60dd92f0a5bb184497e52d787064b5a964c6af25b94af61c192bca50b0ddc94241df8bb6077a941c1d525054ad61a792b4a5770e0c964439386fe0e4a939c37f24e549be2c492baa4d30d6c937524586ae49a2149c35b05250a661ad8298887b163421e45338b1214ca1c8c37f07210e5e1bf8396871f0dfc1c743f587060fd21f7c38307dd0fb61c183ec886f163421b443b8b1a10ea178c35905e10bd61ac82f485ef0d6417b4497870a125a19ac35706690cbe1ab832e865b0d5c196420b83a2082a103c1d1040d08360e8820c858f075416342cb83aa0b2a24fc385093d12661c28498840b074410243ad87020eb227fc58b09fd13f62c584fc89f7162c27d42ef86b20bba179c35905e502e605c9244859f075416742c983aa0b22166c1d50599098e0e98262875f0e041d743ab87020eaa1d3c381074d0ea61c083a887e30e0c1f843f387060fca24ec385093913de2c584f689f3)) (q (ReplayFast.packedGroup 6 0x36545be803f0186084c91e87f50f76543464e86a5198536562648c9d0d1e1ae2646d50b2a1254146ca8c8c99ff36fc67f4c8d991a00fca588dbf1c8e3974a89d50f247932361e68c8c9b2b2df4108820f06b20d541868d94aa175424a588b7d1bde345c01d950b2a1e48f4a88c2111b35543e34984b51ae55436026814300e14a3625a86932519542e15a94daaa130d5c1ac941caa0f079c12487eaa9930d5c1ad94c8a5e718b49795505879652c46f7837d19ba2df42f78217056a072c1ab835906b60b1ca0e82c929b603940108d170d1e170401d84b504c607746c287ed10c61fac244860d0c22145470194c51bc5540e2148474aa033614a7fc2791b3553f61ab835b0c325322a7dc60d245953e628b83e4a9ef0764a7ad2a30c6149b604c855124d953ce0a38112a9e320343e194a4a9df0a941568a4ca9db1a8c98554eb86ae0d6c98754e980ea01dc6c294d91bc54c3e13a826d0c32098a70ac611261e4b72047c08f0f49322664485d50ba63532644cdfd0bc2359a5becc891c2a2df2a73c5b90c8d539630b92baa9c7148424b5485a90a2c7aa70c2c9058e16eca6fc01b0419536e1ab83591c0e529c6dd4e15a9b638546fe54c98102098a70ad4c907663852a6ec075012d536ea6483cb077e377aa6cc35706b65246311808904c53226a488c88a9af18441f154d58f4a534e3f6923ca9a316e41f854cf801e213a644cb7d071e32244274dbf86ae0d64a534d538ba2533a68ec33926ad32962c280af031532761ab83590591322625094c906ae0d641ad800f002600b40228043040a083410785bb059e322464e8e15194a34746a98dbf25131754075923d0fea1f4c0a28112993b327469a83c3191932ce21180c3251132761ab8359059e12841e08c91197232742ea80eb03ae1fd43f987d3112604540b78cb309ae330ca67c695296d33de26b86ea99c71fb43fa87a50fa6023c08a4c8999ee338c1e18c88a99b21a43fa54cb8f5a1fd2a64c35906b6531e2fe80610419525e01d8143292d531630b92bca987176c94992a324d9530600c80a0a97f1fb43fa87f1209a1f0c44e83e3012e114c31854bd885218daa5dc521257952e603d861107c952de26086b8a967179ca5954b58fe6224c35a54b389ae48caa58c35706b252be08086af059d52b630b8646a6eb022c9ba47bf8f7e025aa55c66d0c6152a65ee82a11715529e35282c8979f0ce45e754a580ea0262a51c0210239528638986caa93f18347d247bf8f7e1fc2a4ecd732479526e35187450d9552665608abf06762b425bec23d16f9525e08987d103b9525644986b8a927169c30354918ede1df42f386eaa91f00ec08987d1247952363b7877d0de5522e34e80ef090d52263b7877d0ddd35de9498d738d72224c3f94b7d86b235dc1aa8bb1163e0d6c6b98b7c9aef0d641aa830d1aed521e34a86b89aef0d546bb9485a90a0bec17f8a58a90b28dc17e8b22a9070d641aa830ca9031dbc3be86eaa8ff1b1c1a44d73853635caa10c64f28414efe23493bea5bf11b496f547d869e1bec44853858f1a06e41569384a7474e8c91e547b83a6074414954798f321a129e8c6ad27a151de37d8728a81f00ac998940ea8eb00ec0eb5473812606b40bc54718bce49caa37c295052e09640fc85ca88df070423793bea8db186432353d3815e4f4aa35c7690ef21a123dcc7b9247951a60b0870f0a6d519e3c886c70ddd51963cd86eea8c74d7c1b4546182a21bec18b545f868a3ecaa2ec6e305ed516e3c385430b2151663cd945788ea49aaa2ac6d302620b7aa29c1bf28a30c2ca23544f835651362b288caa897451c7a6822521355126114905ea88f1e7496248cb867a232aa22d445288e41dc11290fea88f08cc1169050a88b3b6478082271d41510e92784fca82306c4a085441827613fa519c5431465482e7d188cf239a105c90540fb81fe03ec0d3543f8ab2156c2a08b04a87b122c27b543ba87615642ae8a28a8772a042ad8a32a87310f423854378ab2156c2a98af885d70b0c175543583ea0a62a19c663017e10ea9bbc319105220ca9adc1bd26b51bf637e9376a86306e497b878d25aa20c41b4541182a21bf42a28319282205e295bc5650c5a1e140d8845b27824adc99a53c5835a1e1404993c488bb024c0d6845d28614f760d684670f16155c9ee5431a782494e92980d09033198c9a380bf052e20640fb81f9075a10f29f7c78b03764fbaa17c48b09f5507ea0f815b058d50b602681f2a82f198ca0b542b84ce4d1c23a54298522509e0cf82f6a83f4ab4a0f82c8a84b1e8c2cd54238df21ca2a10c2a50cf1507e3568536a83b03d4163541b827613f299ac787266950669988296a82f02fc14b541580360462a09c7e310c1503618292c50ed21daca0647e18fc205e2a08c7df1055232e0a886fb119605e295bc8870ec24adaa07c2570529502e0fa829305221de4a05540d83ea0a5ca05c19f05e94eee1a093baa81309549a3c0bf268d501e3e28846a80b094402694038f5a2032990c043264150060cc80e0a7ff17e41d65357837a4d5a9fec1c10f2a49aa9fdc7890c5a4e0a760cf3f1d56085c76053f990de220a9fbc36727eb05e49f9c7df10714fc605480d0a7df193405492f2a78b18b49e253bf8f3e49aa9ddd3bf04aa0dcc0c6819127754fb63b9937ea7d71bf445953e983fe) (ReplayFast.packedGroup 6 0x39cc44986bb0e2615ea665c1c9199535560e48ccb1aa935763fb88a89aab355434980ed090e13ac1d684ed1e5d355634981df0fe6224ca5b4d498b9a338e3498ce3116a52da671c0ed19c53506946816d116a1f4c9404d3f8d2652da671c7d324fd07ce2f7942c80cb16cc2e6802d002601947b88e79045a07cc9448f8a83e703b47b8822d292e07cc7cb42d388d60eaa0f9c22d05960b441708f730bde01340f982d32479019607685cd005a0df4671909f1ea208b484f81c91ea2019491e4ce381da16cc2d885cd005a004c00883d71d6a077c3f687f50fe2218c3e9889d022a05bc7a58ce31dee323428a83f30af63ce4389860b080a18d2671c0ed1d6a077c3fa87d3022a05bc7a5816d1e262f8c16684050822024c1a28f391e86279c2be846b07e10f8e20283e299a70b8416540658fea1f4c0898be300ca338a667c5b30b5e00b4009800f199e40d481b8fc91d263d8466984eb075a13b48094cd399a60eb4697c3c12025334e349847d24fa077c3f68863090e03bc1658fea999f334c1d684eb1a7e333c7a68d2f245534fe7df8e751a5f05146974ccf81da34fc0a28cce9a7f03b4697909d1a77491c0ef4d2f81da1a4c2438d2990d61f540894cd399a6421c8fe8f2d19af051445e4cd381da13b41e08ccf9e9e3ac434981c9090e332ea6688a8998f12a4253903699731b94a204b918b6216bc21483ab127f00641f8481d807e4a4a40dc037006639aa3fdc25b02ba0cb238cc0ef057e1fec949464b80760c4407582511016201440d87ed057e169494944b38bc200fc91e42d3a4b61fba158c52125f9091e123827f87960f3465c427d8a262f6a126c78f0b21091e12384a104fe1acc5be835706aa36ec66e8d1709660b5416b824d103a09ac701827d28fe381a13ec03b0d6636ec0758cdd04ca361494987f50fa6045408981ab0fe2205c3f988930fda038c3068337190e2df40e5834b06b60d5434a82bf0d7649c418983150e320b4c0bc8d9b04fa24fc3ec82110c960ac240ec5db04d6380a126cdbb16fa345c25980eb0076372c5c892930b4616942ed8e0329fa36141889475057e078c40e925704992e466e58dbb1a2e03ac01d84a10fda1fd43f988630fa6224c08a811302e237d45c88e070bbe521a5c8c0eb094213346f7869d1b2912ce5be951101d600ec5c88e070966372c0eb80eb09421fb43fa80e30fa60af408a869d02e237bc2668df4896700ec0758b7d199607ba123c4b3048e331a5c8c5df0d2a48f415e87fb81c61fb20f7cb910fda48f42d285a1057a1fec0f74b918ff2038c5c84ccb84ca5402663ccdd06b6331c5c282651b0a53fc5be4cc79a2e130425d8e07199637d2123c4b304fe1acc6698cc7097e1acc66b8247199e03ac2f0803f06ee2df41ab835906b62edc5e38b850572078c91e87ed0fee079a123c0eb097e091a690c7b51061091e5be835706b20d6c5db8bc7048e2e12669ccd3096e334c25f8d2f199612f469f4d13835e4fda669ccd304ca36042f0803f04d64a4c6c687f50fe62114449838b0826362ca438ccb1b1d334e6698d9316fa0d6c13c8b8485a70af415f82d3062605e49f988be848f091c2f0803f06ee072c0f181e529a933fe1c5884719b31fdc9494cd38bc200fc1bb8cd2991b03bc6464cd3a526334c3f64ccb86ae0d543a48348991b1a7424444b384fe1acc6468dcb19b200fc2f08ccb0fea21142598dd919fe22ec1fe8d291b9d33fe25f8d12896700fc2f08db91a26332c3f6837729fa360c66984b3098a13246e98dd519fe376a688c5e30d95334e5be81cb06ae0d641ad8bb7178e2e1415c950699972df491e82111b31323613f86b31996337466b8cc7007e178494987ed0fee32320f3cb7d03960d5c1ad81e6991b03ac1bb8c8d19a634441888d09199d34461bb8b7d03960d5c1ad8b7f03ca1e9403994ea9a132df40e5835706b60d5415c83391702079e0f381e50fd21e94304807304c5334e25f8ac6999709fc3598ccb1a2e1acc6dd8b7d06ae0d6c6698d85062253fc5bf4cd381d600eca6c94fd2992378c70186090b6217046cd837b0bb64a4c3f687f10fee038c44e8cd30e2618bc681c66d1bf9334e5be81cb06b61b2c70386950e3a1fa415e81e71719332e665835706aa2f1c5ea8339158d332e66584bf1a21332e66584bf19a533fe2f1949a99a7178401f8d0929b253f4a648d211a7618242d885c107fa4a4c3f8889d25da18d4a508d3e99970c441ab8389178509fe6a683cb1acd09f65be834b04fa09fc97d4c8d86ae0d641aa8baf17620ce455e4b9183de16a415e46b3991a334c3598cca971f0d5c1ad835517220cec5c746b3a9620d5c1ac8355058e507416480e500421a3c2e086a519fe0d246b78d5d1a9a340c38984b304d635ac6a088b50d6535062598869108a1224942851507fa4af46aa4cff86ae17041ad82631a822df46a48cff04f2351267fc35706b60d545bf8b8106722aca677c7f903e1334e6468cd30bba3532669cc8d06ae0d64a538d6e991b0ad464685e10bbe536a646cc8d1b7e33fca859509191a36fc66394b119de00fca898b7d0422334a6dfc35706b2330c1634d958a16121a694d4d904dd330e0098021014132761c5928f0c613236a85803f2a1252c45be8c8d042632746948dbf1a7e12c4349949c993b2df464682132a1600fc91e87f31126))) (q (q (ReplayFast.packedGroup 6 0x28be51783fd1c551a0e3bf876d0b0e10fc3418a75150a29f42228a9a950b110c2278a7e94eb161c2c68a8514ea116c5434a898b1216343f38e2b1b2a2a6454483db1501365666087451b071db46bbc77b0dd535ce9d58724901b162c2c4880c9abb00fc9d1838a9a8310541c54cfb8d8e046a54bd3370d7505960b28cfb152e157454c4cfb8a8a154454e4cc19ca6161c2c48a6514c6150452d4cb3815e4f3264ec5870b1215d2519ca33032b06940ca85e524e6036a519c77f0eda1a12517c5890b1a4b5c3f38cfb082e396a4c1c88f06d122de3c5846725e24d2c33d48b5a80e331a447d353106d21ce9d5872690d3003c2d7884e9043162c2c4882090531a8c989482181ee1262406c38525911f9e2c4858d0f63185c1f647af8aca117c04981ad0f0a0cfc15693a527ed1a663878161066518263c486f9275d0e8e30585d919390b0e0e8823a82d301849b74165945e28cc518412f8f321bca02bc12f02ca363c02b816884a70b8416182ca82d3011473d80ed0d261284008800f02d23acc12988690f5e1224243851509d60fcc75483e309da108c6cc425382d23acc2eb8693094222d435c416982d222d40228e7b0d263ac40f4c5d1296d05a60228e7b01da1a4c250839f005a003c3e988691b1a4a0424484871d4605bc28a84eb1d5e1d2c323857902d213b43cf86551d4e0ea4234868a825f05944068d8e80af05943498d8f09420114016805701da39ec056c5df1aed015e6c78165025e1a4c2508045005a003c02b8e7b1d1607242ef8077015a1fb494940ad8b7218241be88630fd61e9424384eb0746365202bcd8f02ca16e43498057015a05a443188b11aa63ac2056c1650bbe363c02b81cf0d2612846b9405780ae02b40f48d5d03d2177c34984a1116e1ae20f4c057015a04bc2dc86090d261284016801306fa3acc7548e9f0c3201dc74d816910d621a43ea880f001a1a643f381e929e63a820f4c5c10c120b34165830f05c2094c0f48e988d331744758439d80ee100ca7c41698942003c0b48486815b07240e68eb30c323a6a02bc12f0b8216e40168013001e11f42eb8d4100ae02b40e48ea91d363a7c751840506360b3c93e8169130502b62eb86090d260df41ce80ad0fd50e7602b802d0bae35042e080130fda22a474d8e9f1a7e3a8a056c02d025e16e434984a1001e0df4431848709d60eb405687a507463a9c2858d3a815b01dc1ce8f2480af00b42eb8d410c121a4c250837d039a02b402b87ea815b01d40e6802d0bae170430486930942004c00787ed115202b474f405780ea07344028fa500ae093a097c5c10c121a4c2508045005a004c00786170c461ec44068e7b1d663a6c07685d7039a01d4056c6991b9d015e1be88630f4a1224243812f015a07a41d192b51052015a3d8c7b1101b12842ef802d0d2635da3d8c00f005a011425086230c2e16e4304869306fa39ec7598e9b1d3e03b42eb81cd00ea1a64127827702d2121c43587ab104200342d682bd03d20b441068e9882d313ac27681688d3316e4304837d101a495c43487ad111e121c27583a302d30eb47534165805a3ad46598863100a00b40228e9701da3ad46c784a11b063d442ed8d6f0f623ce40e48cc1198a00441be8dbf1a7605a40b2816f027e374c1f986231daa01d4a4f92eb0f4a02b40c587e3105621cc34c93eb0911374e25085150a1612126c1c7b11e723ad40228e9701da363c250802d0026004430b83f30a2a360c4028863091232342d585a50d1e3bdc6b78f1304ce3b546e7cfa5061e0b326c1ceb5005a32ce3f68dd48f63011474b8eb51b1e12840168cb31ea21ec47a747b78b5612223d8c0ed0baa35bc789807703923304662837d04ce360c76a87ed0fea184440287a50fa63e9445c8115022602b40b48165024e062c3db882b0d321fac6e785ed0f611a6634c869d062d32ce75a802d0bb637646ea84050fda1fc46e9904d113a32cc7a14dd98f861fd46eacd831e9d374e03b860b297d36e66dc81149b9f184440287a50fd607a445c4dbfa4f2077a6dcc48910c61f3a6ccc3a91d4d36561d68e889b27184403a83e510a2203c3e287f7049e025c14e923c9b1711f429e8d8a9b1f0e7c1c74d8d82da4a026c5c5330a2e100c6274d739ae622a26c1c5d5252536062dd820a9adf05b493c92929ad7185c1f84d678c460fca6aad3cb24790e7e0218045005a00442f385e5071a0194254839e9a9308cc8314cb38c1610141f18cc7196618c2663c077080a025a1cfc39f198d333e1128fde873f0e7c2538e96873f16c42e6839f199e129c80e83f10786405421483d52049333e66784a72071333e66784a71f95333e202860b00ee08b491e87ed0fea1fc482687c3113a0f8c1f2929d012e18c431a84230a2a152406186670e2611d42bd901e873f129c7b240658026333c03283d7073d34fe18d82cc999749f416543e380ee182c1f1439f8b66173474a8e7b1d2e398c34981df0fda1fcc402886311261aec92487130e363a14748839f1d02323428a857a873f0b34187831b293e39f2032c5b10b9a16bc0168011001e03b403286931a92332c7598e65073e218c4588d3e873f0df4243848909d614541d683f31d4e3aa42f680770c1610144c0839f2601332e34980ed06fa07246aa8e771996121c24484eb0a2a0eb41f98e6d1cde17b430585170b5a) (ReplayFast.packedGroup 6 0x36926a9c1bb1aa533fe2f08cfe9a4b15146924e5d806e48f2544c0391511363601a8d8c9a8300e46a04ca586a6329272dc2ad2861394e05793d482af055c9ce46d183761b4271dc35323c92606019898087cb15841f241f3844207ca40dc03f103538c619e94609c5706bc9e148d183624f02466c79511a10dde1bb88cc9173073445c48a9839222a241ec78f1079388605b92de8463511411182311d61383603a860d049d382e29083f29c0f1b94a0d4e0184aa1a626f9c05f075137b62fa83aa9bc31e043bc858b027213f46edc05b034d281691b8ddb140a11346244ddb88c611244ff4dd99bb2118c2308455140d37666ec8a2108ae28126ecc46508b2318a6eac22f046a51226e9c50d0a262a0a6e0cdbd18fa144454e4dbd8a1a144c5484db79ba636dc6e083c31b7936de6e98db71e320eec78f4dd39baa37046e98dbc9bab36dc78a4dd39b820f548e04dbd9b7a47526e0c3c91b81371e2f781f09b830f3c1db91f49b7b0f541de91c49b6f36dc79f83b51e4d36de1e383b11e5936ce1e783b7217136ae10a87b98f7201c264ccb7d042a084464c4da5833a066c6c9d3d10599362e2c680b7034d240e0e883810bfa1c02480c9011206172a4d0c1af037206d44d04d8390ee21926becd7d08260ff48d54d7da34210048ce4d7b95822f540858a589af30ce45664ac986722b226b6c64d015220e441b87cb10be225c9c580d29ac30d1c9f14d598cb6172a6a9c2a5014e119c92992f093a31e3c4e84d3f8152114c32684269a7b070ca124d39810e14a41f94cff807e33fa699c7910dd534b632688b69a4b054c68dc1b102f1345634a82bc9a1f1a8c24f47b78556034a28bc6a519a50e7628b87b70739342e1df85769a0f179c26b8396995303ac34a92651aa5325e0e488a925d222e25aec25528bd29d62228b5c9053179c91947d18fa22082301cb7908922d7a2d4c5a10b52180ca4e457787ae15da410c03b022515de2c5858d19524c5c64b457385c20b2223fc5e524e50e8e0dd925483b7076c3f381db14ea022c13841db8d06161c2c481db10520e8c0e485d5006e15cc2bb8c950aea13641e58de708fe38122bbc1db10520e8c2b980370d0617540e48da51b66077c23fc4050c1620842bb84a109b2136c23f4cf781ea046264ac03710fd1dee2388dec874732541d145738eda1dec2b986ea992b00bc64a43a3874635b40ed8829153236646a844dd88e238721d1c82903b61a0c26e811b0942136426d8e311b6e382c202866d074511fe1bd87ed0fea21145448df31c1611fc34987ea993b41341f145778b0e16243f8889d0c6a1c4c2bb4c8d8bde013411081f0930317549504821899e2082426c4d7193920a641481da9083162c2c694cf075120fe2d783a690531db42c3877b0b12366468d8cf70ae913763b6877b0d621baa240d413084911fe2c5858d0bde17b46bc93171bc10f7628d851925f5076e0ed8d82874335f498b8e1283b7076c26e8395191a21046fc83ff00721a0c2e988291c8a01dc1bd858b0b1216346838c4d189e310c4c0838b08fe12041ee883f0f4a1fac02483a11099341e41484a51c8921066468d07096e21021f2c5870b12152c1f2484188062102683c40310521dd42c385891be6145c6c58c5d0aae2b9a646c8291c4238946f384ab082a21062c38589189e31442a28ae489bb20a42c48d331a4a34b428b84dd09462bca26ecd251a6620a4696851708061dd46c585870b120f962ab8c5c83b71a0c25081db1a6634941f28d3d09ba134468d85d30072350442387f71a1e21fc68344dd9a66100c2c48d2d0a2e341c2ea84dd1a2a05cc57344dd806e099c6858d931a1d0f9603b840309421a0c2e7860b09ba34b42688d1b00720e2c41f8847108241343e2889d07c9137630584030d060e74826889b0c16173ca558d0e83b71a0c25084dd09aa34fc6bd8075039a076c7228e251bf20df430885d300720ffc1c5883f108e20144318dc71b9e3714077869d090e00343f584ed009221362f592e51c25076e34184a109ba135469f8d7b00ea07343b6877b109a38846f385d3007210541c5883f108e218c3fb8c8d0b5635846ac86f303b60be410b8d389ac31354710837d0942162c2c680ef090e0034276804907523832646c863100a0df403a81cd1b8e373c6e080ef0d3a121c00687eb09da01242f592e51c1921363088d611be6145c1ce8851109a203c3d58c8d1b7a371c6e74d618c22100c2e98039071620fc423904d0fee0e746b0887f1b55373e3528dcd81ea0b326e3c30f1f4935ee1e58d869a7f135426e85870b16162469f8d991be6379c6fc8517119e35ea6ccc3cb0d050f961f2807724d935ee62a8c5d0a1229ea69fc68304ce137426a8589079637cc6f38df91b9a145c0b98aca9a7335ec6e38dc105c2490a40ec5e1103932f63528d3e945f004401081188d07360c5178e010d060e5469c46838d06051465e4d219a420d9254bc693152e4a026cad27707c933065f48ac30a8a2f9a2b9c7450b0e162426d8572953317949994a8987fe0e2a543c5c1093d2a16187834894eb16242c680890c460fd2519c6a5059928be1e68cbc8d07162466085870d061c4c2bc46838b0e16345448e5b0d0638ec53a8a2f1c0211c4519847294eb29d454487750eda2a0454286c70e9d2a166608a810e92360a53acc9d1981)) (q (ReplayFast.packedGroup 6 0xf2c76e43b1a24654f488e83b1224d448e88c9123076a44e2a4ed537293954e6a9c845708c23092447c78d111e4d8aaa5c545189d55260a88d12a93b533ca4e55478f021dfcaa2c0fb0931550e3bc85f527825282813d0270962402aaa0c78d06d154fe3c68678aa7b0eec1e39114aa7739d47d383b71f5954e6613845518793fb60a28fec8ebf1d7c18c5537a99e06d40d78a30aa6b09541a2826eaa67022c136451d8df2054c2a8851ca4831dcc0ac9241066954c61c2801706fe00a4a97c11909c154b642a8882905b234441693b6aa5750bc2bc54eb82b653aa905c7450b35474630d842b07d93e8e2b7874c919f3e8c90588cf083210548e853e58a222f528c0c1d304d927ce41393e4936b26d44db833d13e545ee3169476918323049db5179a2f246041fe917aaa532f6c1508b8898f315942a7856118f1549e12182e704795496040826e936b0cec19f89b4aa4715c43a95521836a06ac4db551f8c26191aa8ed4b704dd546e32285ca8e472254391533d8f021dfca6a933d041953be66186f493630a8c4d854a98202127261ac56d0e992e9e1528ab4972b0d1c3e44a2193e20cfc4d949f793ee273a4fcd4a9055a0a945c049f793de0a8c4f049d784f2325a4eac9f913ee27524d7c9af13ad27e651082a5054230d24d7c9af055a27e2510cb95055a2e9a4ebc9d7144127de4fb82a3143526be61e82a1175526964d794ef13520a8c4d249f9854a2e5a4d7ca71135e0a8452949d793ae0a8c4fc551981ee137aa8bc01500460282a8ad2c5031e0bd2a60c00f2981544e66182cc851702bc145551187f610547d8550d8bc6191a920c7810efe03e4920550b866e09d2a84c1c1016e11ac06f55078f1a0d92a82c62d1705305656e8c15067a30faa80c54518450b6e09482daa9ff17d41d751b5a36a19b48d954fd87fe403aa75d4eb0a7553e631693348ce753e4339866d1e8153e679f866f1e9953de35282ca979b2f345ee54f395aa18b457054eb8a72124c2be54db8ee6099419894b6a9ab0174a144c17979a305aa67c1bd036206dc51354c9a97e0f2c1eb8f02a97f468c1e68f0ea96f187413154b19b1611c2a55d35108e152862fa83a6a04b063c8124063816604dc03154978b5e525a60bcc4115be0cf460b4a51953629bc1518a50a8874ebca2153d5831e4f526bccd791795527653781ab15b95076352941ca937074c138525583624952a4bc5b10cc951fe2b2855118b951be559833f17192f365678339179950a63c087730efe1daca145461866a0d22a2fc61b07e1512605b8470a8830a8c5c4543180fe01f40d3542d81fa0c74163405b80b60eaaa14d311041950060c69400a84b03dc08c541da7461392a0dc199066923064609476a82715642a18be6a81f15c469e540d9542042c594540785f208e29fbc1d303a20754a1453ef8e8e1b2a85cc5f521714fae00e83aaa7d316ec2e08664a7c30bcc178813704114f560cf80e0a79b06341b953cb83a2075417853c5a54a49f26acc65f1ab13dce8d78f73234940ae81584a5201d4f0e0e19450891b12349e0c4fb09ee04e41d553af870a0e0427b53a582760bdc93e93a383aa0e1435785ca860b0c14a0688ab83ea22aa9ced27d06194e2e23e84e6a713074c0e88f98846308c41179444a707003c106536f8a1a28fa972c4fd25ca13da0abc15727c2394a9a9c10b15654d2e2f186eaa66f36cc85b5333844e08447624815902a1fba991c2330432089482251c78ed61de48e35313821605ea060c02100360302980c13b05ed4bf61128fc8a5db2b3c0858bfca5d74c8c2c852e9831a14da972c13509394b7e84182251e3d4ae695c8233044e3aaa964c00f07554ae684882251e7d4ad63c792b910794a861c485610216402a94ec56d0a7131d62848c74a51f00fc1c5528d8a163202944c46b269d490607e81a69f1f49047ca8f8d07fa3e3a942c16102b21272940c3c1238949e61eb9277878247ea938cf2f077e3d32936c13b05e933be67787eca3eb0f048fa5265a41a3ef41ff91e8a3cb03f48f25259835e0cfc45f51c181b6470406e51c78d921baa3f0c0fb093905fe0a987e1284505f60be8f2f07663c820bec3cd0782471a0bdc17b02fe05f292bc03b247949562ae88d125a605f2929d31725b20a42925c3ab017a0a42924d23700c2198c6f6524380ba082a84ccb790a26291a846c161066922d645a908d210a0fec84c523780c20822919ce9904363ac2791cf311e9e0ed479151e5863a0b32811d0230ce619bc81a5023a04619b481051c1838211c28d5c76b0ef21bca753c3bf1d4d4676466811a83e349640f8507da0fa3a941d98ea6a0fb0f041e6907ca17310bc03083aaa07300c47525025833e036a80ec5710e9940560df92c49f4b1dac3bc86ea9f3f07d417a4f9b885618da663c7c3198d22d645a9081080241fa45ac3fd082642221bbc039116a0dda7ccc0b505213e5e14786649f173e6c1fe8f989ee70ffc7cf4f71831a066406d4f6588564aea7a5c1150133002c04c4f3981d6345277bc199249536ae0198daa9adb11946b64a97896a2a5a74dc5db29ed1c6634e87189b7f00dc6df4d3b806e34ea70ac37b1c293a2ea3d940e9d033ea4a374e7d83aa4fa22d4c03f0b5135be01b8d6e85d701741754e7988a64fba739c45f278939963c693829cc706e49c44da581fa) (q (ReplayFast.packedGroup 6 0x1e54aba534f8f364d3a9cbc161272d1c1e383870b0b9556fe05b843aa9470044a5155bd8086020c05055bb897237daadcc79b0b2d56de2608c8eab6b130469855b38c2e172aa66d4cd090518462c2858100f618441f355b187a20f4c65d55af8f2a165a43ac3df10ea360aad6c7992ae54d0e3cd957287c316142c083e08563133c1584d838b0215fcad644838b02160c34984828acf16042c18693095a159c6c184828acf16042bf871b095a159a45dc5810b0612c43499343117556b638d8566a6874d0c24143df8b0a160430583de87c301dc1f055ab89420e42ad4c5810b0603b42424875a09a21d2ad3c5e50725055626c955280f3201403c825102aa1e9215ec69d057956963cb8370ab47006c0fd82c6ab43157419f86d0ab3f1e2c2c852b5837a4ad2acec6bf0d8a3562acdc3590db61e0a9c9c63b2725566632c81109acf02246b3559788da02d4934959180c25642acac6d90dd9560605b876b087516763cf86570b3a064421d5235a46a083286cd0d921b60f0c76645c986ea0c2c3d0865906ea4be499d82670526190431d958128f61722ac9c9bd00d628daac8c5fd0755172618385c92af61baaac7c3b31e595636037806d134d562e37084fcab134f44164500fa062403c1fd901aab0f15942a68acaab0b450c89684051f011a9e35586a70f05560e36e87830d5613faac0c3550f42161c32c869f25f20dd499d87470bc61b2c3738d3d0f0615ac30a93bb0e2155fe26593728d4306ac0d689aa8d3f1a8434f8782aafb0d1c97c5345815e4d12abdc6d70daa172aabcc6592aef190ca3c551b8c7a546aa31c1b928c555d62b88596aae71b643755571837201a41539463a8c6034aaa0c2ad2a8155be23486570f3e1a2aab6c79d202955ae3638d3287d70fac21e55698f221d32ab3c6bf1a65559636c84fcaac716bc2d993c125ca127400d83aaa94326ec58d89cb05422d2a4fcc3a7294227de2fc8782937f27e44fb49bb937e0ab415189ba937f2c3c15289beaac305a414b86632941557e3cd859a8533074414c555d83724c8a687c4e91a1e13829b8c1b906cd35b60dc878d1ada0d9a066c1b926e20332aadc6a3092d4fae2df93eaaab316ec02d553daa7a446c8a284c91fb9555e2299384aaab446c1e78ee6aaa701141c855518c3e0fb2aa7c2a90c9a112c33d554d9dce100477053c58ee61d9c342528ba78a4a2aaa4c7670ee21baa885c66b221554863b887311a65342e6858682a6f71e6c93541178f1a4dec1b141118f321a2a001c11700060442a65c1c9042a0134a6581d6a7330894924467587b619343c2862d0a9a1be433a88ad105e217c28f9359830a10927e9c16f02e63f4a995d3591f053e462f2864698830e047c84b3995462d3419e8b38982b35e460a4b978f161e1c62043c9972e0f2233bc6050ced0bae07c82ea9ce70a947394f978c3a3e5a2ecc5e10bb14b860d99520a53b1c0c94e526d8ca24e62924c5db1cb948ee372926ca46f17f491b4f658c363d921eec58107b912062c28480a32f119497047a982521ea28c3c5f7249144062178deca167440487a84171ee93e462fa85ca8817102c7c8840908223e327c8cf91082e461a205d197231e102c7ca4c7383821672631c52502c5200e85984bd097e3f8a11bc237100620d2224cc63247631cc2248c4aa52f4a5c99584bf094a40b25d5cbab18f5318e91d8c7318c531de22b8b7898e748ec22a844118e52d3e0cb853694eb153c2ad8c768a5f021c29781628c07180c5a7845b14e954f6a9e8fe309863f52a9ec4c7098a44825d2c29b05522e925d0c29b17414d3633f80dca17f02d406d5043a08608b410a90be98eb17dc1034bab97562a3c549c50115252eae2878c74972f2e5c14d82a9175541163c5934d0cf13aee8228ebaa96303747b8902529610f261e48b48a9af291c51c82a3146922be4579540a67f14145b74f978bee3e5a860ceeb045a4182763cb4113a22d525a7cb55089e2d3a750cea12182426c10a8f4c9d433a8475982171d8d3a861168ea0a66717d42178664a64722bc9b05233a1fe43d41e78ed8a1630f3c1db91fc915f22bca9f507780f6535a821d0970442410a823c1d304dd41169919333246540f658a8b4305462da275cc5dd213924f614f82a9127924c647689310a1224ca750d0470442426a74cc5df2295087e2ea922a843b087475c8eb11d32087c7504eb99d7208ac1098ec49d733ae4780421da07a08d410e8229208940f6858903d044241da858c22d042a42c22ecc5d90ba6426a98dc5d50bb617848f451198bee082275cc2171d7142ee34a86baa16744842608fd4a157010481dc4cf267d3aee81d8ee91d763a7281dd0ab263640ea855c22d042a42aa81fcee904563a7275dc22d042e3ada61ecc3d1e1e3a8c10b8eba987b30f483d8221207d30f610a822d2165293614f8a4c972f30f414f8b9687932de41518b18878f0f1c7719139079e44621e3c3c9078e0f5476e43c99dd20f2488e4dab809a36aa820c3392a913b068208ec09bc30e9c6f695432a7a14946f05041a17608841169040a177424410a90baa33f467c7878f03078e3c228cfd54d07aa0f3c8cf554da3460f248d952cb886a4b2aa9ecded2a86006c24e54a98d5e52a2a9bc5db2479445688a91270766447288ac3bf07964452891d1231dd20f3488e512387ae) (ReplayFast.packedGroup 6 0x41a42409066811f104420285e7011e45948b691771722366a047c0650822101420c808f1a9a12242659173077e0e32244d15f22de2e446c2438da2c22e448ac408f86fe01941c685b7091200ac02484a108221014047906920d62e446cc408f81da0df401a81c9115236fc04787ec891301942f385af094200d420284191ade12248af8da5a0d245942d0c6930159122600d80e5020a0fcc28a85a1026a0eb46cc848922ee366e1df915a9b3341bc1df9066891322a43f68863091245bc6c2c3bf22ad35be265849307e64582032c06500260e42032cd851ade01926a2c5e70d9501966a281050c4e022c1c795c7072201941eb916e9adf36646b78d45080a35041eb91629b33351420c83d722e536166b78405083213042548d851b323504ae391649b33571c8ba4d85ab8e45c26b7c5b3071d35368b4915d1c16459a6a2c40508320e7a6a0c52109390e7e1c783910b623bcc7778011073e382c7784d21a37613248d049f3a6be033a465c5651196342431387d913e609ba68bc33926c5345617e82a3115d34260a8833d02f105fe2a8817e9a0716c4ae649fd855a279a4e6c9fd139a0ab45a649fd85520aac4fe4cdd84f23832646c4c31a8107ae13c8c8c8397038c0e5869501d61fac3d281eb1a29331e2c593d6996f128408d953c993f1e149794c918b66191a644c2ad08a64c8a643c4e91c161392609c15b092614d20c0c01124c503560768d6f0b4a36e2067c0cf030203525c7c35102521f8a587cc2f186614145374b0d897612e47f1421996fa324410c8d4495a71e240a985511a2526ee054955692ef15041ed859127f2147a40fc3fd103d23ee19c936302a24dda3e4c7050f9123e61a395a4900f564470347e18f0a45ea359c1bf258d19c663a868a8c1f02fc35387e08ba70aac0f180a70c9e1ecc9d080d28b4f0c1c36d86f2869725dc4ba802a857b23ec47c802a856f17540ec42998c2e0fca125c29b196d091e3b884fe842307bca4d41f18ba63ae20f7c5c50b6e191a0f3c5c30b6a191a0f2c1d3053103be93e87fc812b1e6418486f280ab1b6c1794051a63e1a12002cd9b00a236640028e030f021dbc1ad8dfd0d0a19b45c540519a9a366c0288cdd012a0d6c1ab94911bc6001470184050c16340c02a40959b362df41088d4c80ab176ca7a924880a7331c3fa4051800a380c1ad83572922378c305837b1b362df404582650d66372c6a682471b7608442ed81d90fda1fdc071805100a610046fa8c9f006642ac6f7869d0129014e6cd8b7d0422001470185db03b21fc444e835706aa3a6c31a82a30e2653cc19e8c1280a3366c5be8d4d042209946e580051c06176c0ec87f1113a0d6c1ab94911bc6182c0288b8f0c6901466cd8b7d1a9a08441328dcb01161acc6dd80051c06176c0ec87ed0ff21fdc123835b06ae52446f1837b080237d464f804d006607b48558def01de1c646848ab2800b00146cd835706b601446cc861904d2098c66e8d4d006e00845be821103ae1fb43fa87c300aa36ec5178052812b03bc0f382bc80a70d6c1ab8d992922378c03b837b16fa072c1ac83551a2e05b407580950f4a0a840f28ad280a33534002835706b601446c294910c3209a46f1826319ba0dec03b8cdd006e00846cd8b7d042201546dd805303ae07bc3f680090ff207b202ac35706b20b1a029ccdd06ae0d6c5bf8b7d006e0adca658c9e80a30cdc1ab835b048a09b404586b31b760c445bf40059b36372c1338d991b0a2df40f08c87069637f410d800504d633746a6823b29d200dc64a82f903e21fb43fa87f100aa014c02888050f86205c6ef88b90496378c2d386430c1e0abc15980950ce206bc0a88d208c1f030c06495031bd1169e1ab83550691120621483f0800b372c6d28d9b16fa37f410d8dcb04ce36646c284811bc622e4403880524b61fb46a6800510fd1206a74808b1b362df46fe821b0bde0d5c0d1834b03260d6c1aa83d929b236146cc8b0d161e3534644803710fe169c3f687f50fde01540298051100a1f0c3d38ddf049e183c4dd80c301be025421f8429035e05442408b12937726ec30341f19b0a2df46cc821103e136961358cdc9b332df413c8d849acb40ac25f84a923bd33d61948da4996f0bec0f190a49083183431a480d9fa63d540b88f7687432b94629855d18a1076e6b285870b1a076c1d0868307aa32da1d0c4711c6d076e0ed8d991bf2010caf341db996e076c7128dc50b1216341f683ef0b624a1a0edc8411cae177c67a81db044a36ba0edc07706f60e8401b81c9247a1fb43d2880d03b521064208e1307861a0a420c8411b8b37146fc48418bce21021d0c58b0b1a013402783a09b8b0f3c341480d81da03ac6e2880d1c89579e3bf876d24c61a12acfc45b2b3d12263498488abcb1794a5655e388e6172423a55e1808602822d3c07503e116860ad810283e3169c2d185a103e2093a2d3d23d19de1fb42d38805049d33be677923cabbf48dc05f9590abb357645a855dd831e4b12aedc6d909ed57662888a3aabaf1b2436085caabab0d6c3308782aba74c7c34555d189ae571aae7c7950ada165aae6c5c10d950dbe0df836eab971c1c2e583e90a71491ea3a803b01d6491aae4c1610e1e0cc2ae3c5e7071d56ce1c185e32b6557162608d36ab6b12e4ada53ada75a0d92ae1d3f306c9570636c84faaaeb))))) (q (q (q (ReplayFast.packedGroup 6 0x5a014d22f201612a48ed40258552274200fc64d1911005e00f802906fe005c1c2952f004a16d221bc4a32011009600f95310a05007e8b489550a0e007c8b4890712a9007e012846f22ea007a012d169004a25521c1c47108f60e0605b843c803f0e042e1801f120d0e0628385c2857b09d4138834104c5079e3c682a30cf5007e2e183810706009421b846f0a0615ac00f850b11d6241447e88d507360f6c0498faa804b1e6c28185710ad6079c00f850b121623ac48689050c5a13b41ed88fd22da4a244778e7311a9007e014801f004a005c28582bc8b8745a44aa45bda72e15e22dac9930b8e16d42e185bd0a222402281c50b0a0623fa276c38107060e1490384ed23e1241e2858906a637193c151845b20894c060498d52833b06743c152f38db60bc26aec5e11ab9455e3ce92ee979f455c5e7412d825a119c9de52618cce108c23c43718f3a0dc2729c4e50e92138204ac6db01291bbe3b887670ddd21563b8874e82af15040ab441f9ca60f6c42e8855083d10de1c083830cae11a421b525b84ca4d723dbc1b300d21eda8ffc2e90415477e1fe91fea3770644a2851b5868e09d28d0c30b11f145ee3cb8343279a4c328bbc0931a1145d60128017014145ce122882ca2e30cf4a3b43a381260e8a8b6c66307020e0c05f843ca2d31b649d75165a3320f3c77f4757817e1d5a8b0c3070db60bcc0c792c6a2bf16bc2dd8050a2bb116c3169044a2b71ff4a0b5159abbe0a528abc33f29312f3e5e79498a2a71e64acb9340a2a31c0cab5849ca29f2cbc868c513146d37b6a0b8ded052d42be12a8e02a1571e0c296906ea14b54ac2be4e9b8bc63a6a460c33d118142162148d6aa0df1a9c24e4fe59fca2de2836c46d0d0d154e2a0855b0aa62bca835d38f0af141a61908270a0cf15740d89334a0cb1e6c379504b8a260f22190c6210642098a815c52d09cd3f9e7f38b229fd324d449182a312593f9e59882a316153f964e482a516313f8e28789c88c27184c30a87829fa72c8c4de82a116153d5651a82a513452e665cc83729ddf16bca7346e58dca4e92618ceef18613bce2f18ef18d461b2a618cbdd186227ba777ceef13c20aac5914eef85520ab44de49f5855227d275cc34904d93a6e7d485cb0c320a5261fd2ed14cd30de61f8a7394e6142461b4e578db6519a722c7910de538de309861926b92aeea0b945f1c6d0986130865d26b926e64dc82a1157538de31b8292977b2ef453382fd17b938962878c80891f123c709c1352b81380e1a482749bfb1bcc3c886ca9bf31a8c24e45d9a636176484285cf210537d635f86c50b95169e3ce85a681bf070406f4c31854e2cc25b4c7fd052d284e5098b69054e30c26f7c2ab055a2d0a335c66b236937a680884b92015371e2fc86d9075d001e13c860d1b8e001c1274de388120fe48e74ddf8db60bda5d2cba517260a7c6184dcb8f32574a4e9c9d3053a0a6c4fa49d397260a9c4e94dc58a4213924fdd4eb0af1276626d811a812f01dc04b43798b820de2461c8c313f627625ccc191052d27ee14e829b13f527664ec82a7173136fe05b80b107e136eea9282749b731da43bc868a9b5f190c137413f827e039c4104da58e8a54326cdc79b0db21bca6ccc7910e9e1dc46994d8f816a0a5a6c2cd8f072135be22d855b208935365ec8bd30ceb111433a4cdda7ca296266bc51314b11eae3c9933a8b5b1b9498045a1a9e2527a244c25d09031c3419a437984b23eba077c0ef262d0036006841721d61224857837909023254832448186f2105c208800d22a610148a887ed100a337486894bd090112261bc8405082e00348a8841122a60e34240c3bf229d0e7e30f852707e50e36214959086f3105c0069154811f149caa8400d883210140068379071a0f04047438d873e3fac26c917286f30efc047c00d0822101420c808f06f201948b481551fd10de67f2815522b1023e8b081551fcd01965c88429109e003c00894d10755003620c8405082201940068011011e0de42508035109e179c1c68481172245b42d0906a890312846a685a120cd0e3601a8da486f3213c1bc84cb22ae459c5c8915e86f30e348b4408f86f21204032808f0996128401a83bf0b4245ba1bcc4810bae019404784cb06f20034250840520da41a4076869309da0224243904b0f56073430685ad0bda41ba240c065011e135c1df917686fb179c427408f88320efc8b9400d80ca10442028419011e16e466b800d099645848b484890901003604785b9080a0df4006915f1ade455c244c48924c135be1e08cd6801b335c04785b10b7201942028419001a213c00783c11a9a0eac214916109ae45926a6d15909ae456a006ccd7028a03b40478065094200d420286931a76353483490670c46412c0e68075001935362d885b9109e41a4244c00f08520eaa1beccd700ca1284208916701da1222006c37d009e13b4006886b090d335e0328419011e16c477984cb09ae3bc402b884e811f019420c808f19ae3bcc2658ef099af023c0328cd70996106420284111a9a457c1f884290782455a66bc419080a10440478d4d22c20fc42148480811f10442028419011e45848b483f108523bcc240c3c122b1023e03284d701da023c2508411109e015c2408489a0d6051469d448180ca135c047884f00ae0f04202848919ae4594240915a8913) (ReplayFast.packedGroup 6 0x3b141a881d503a64c540e8823d12560ce449642d582620a6c14f897c85031e549e342139f56252448881d503a60d4498a82130672251a109c1d306a20c641a6821312263eac6d7895f026225a415190b512c1084e1a681d503a60d4498a8213122a0a047d5896a850307540e98351262a04c42db8973054642d44b6421383aa074414090ad04260c4c1a681d305aa09bc36983510c86260c8c080c31d8a022c21389170c9225f40bc92d32b3d109e4ba8ec511c10b561408f2b02620a8c2db895a8503084c1a686d3084e04c414082830afe0d441a981d306260b546d784508da706f40dd81b1122e3b1446b44518f16256a1a6c319042607540e98351262a04c41a981d112e224744b38151084e260c1378ec50b6e189c4bd899f1cca06bc3c6864f054656c4853828105a90c660e9813105e20c644bd891d0b6e267c151878d2a6626140ea81d306a24c544b890410a7a15842a7899522ea266a18cc2f1069a084c18c8313084d0c660ea81d306a24c5418c434d842604c40e8834d04f60a048534319863224521a6c4510699192648b855b12e90d36178834d0afe0bc40ea81d102620d4c2db90470c4e192414d81bd26b620e40c581231bbd1926098891712fa25d40d8864f053e35ba1a6c13104ee24b42db8fe9069916de7fb835084270d4410993e313050d364878935216a24ba109c6d306a204c413b81d304de189c3218213122e24b44bd897d12ea06c449e864f1add084e1a881d304de190c313918101161b4c324813103a223942db81bd0672247c48c834d121e193c22d90492142084c45748e58da61924098827703a624741e4833921891b4e32483510262074c369897b123a0ce413790c50c860a8c4cf46d38c920d440e9918104de190c4a48627011604c40e881bd0b6e0ce448f89190c9e0a8c22d9407115d16de1a881310b6e074c00a90c50546247c4c394110ab6267486a87450ade435c4cb8397097a434a324c1d503a60d4498a891512e207540e98351262a0c664b581b103aa074c1a89315026209bc313864312da25cc2ad931a84930c5c12483188be700cca65435186a225743c49181011617cc48881af234a255c4c989471196252a2f9c33f122111460ea81d106124bca213c13103aa07440e990cf21d209e485643ddab6237421a8cfab12910d36098829b121d0c561858370849309242f943118116465a098c93903a2074c7cc813085af074475d4131826224e48f891db265a11da098c939062a04c49c4897f11ca114499688e6826324e4098938911b504c69668131124d079627e8964826324e418a813103ca144c47b41e583a607448dd829082630c542bf893923e207440e981e502620c441a8947b05221de432480a327ee0b5c4b1431192720c540f28131055a07540e990ed06224322098c8e5265a04c419c891e826302a40dd81d103a651ec14887790c921dcc0cc819f27ee25a409882fd121104c63c7834d107a4ad441c853d10be109c212839907b213f429c8999133a1b4c09883dc83cb24e418a81e503aa07440e9947b255e0a443b9941b12e523968f881d103a64abc4c741e5a3e20ab40f2935706a225bc4c9898b0a8a246a1a8c2ad1ad907968f881d3066e07944b7918104de022c3138e78862b476c49c91f1131a4b34499932d133e19342c281d503a2074c9c4947b052223944bf87790ee6028c0cc819127ee0cd44b3897105ae51444bd42d786a207540e881d3055a1e340dc90ed219242a418982d5862a0b5416b92faa65b07440e992aea59b24e40e881d3255e24e48f89389265a4b344bf88e708a2263a966c93903a24e24966895b0556236a996c9392712476c0e8899f11ca0aac4bf92cc993f02a4a31497fa3b624e48f88c9f12fe239264fd1db127247c42338453131926ee368935712ff113c47149218aba4d5a0f2c1d503a60cb419781990ee6079200fc97f1236248448b862d0372007a4bfc093035a4cb432680a91376327c4bf532d93221ebc4bc528986764dc2903c3012ae147c605f866303c9476e49c938928f60744a0b81d3255e0a440c8876b28ad46be22f8c9ea34b074c137826d0c4e022c0bf51978c4e526a8c4c6432a2e526a8bac703111545b63818750a2d3022ca4d50b588b6156c9ab4ff783a636ba7d5c1d31d8a545c1364f2b83a2429a178c30703aa074417882ef0ed25772762c1d31ac24f9c0f7826e932705844c94ebf83822332491c92d124624d4495890f067239923acc759094a12a47f747599fee12fc8c4472d8db60c32395c72d0eb21caa6f7c10b158536ce33f86810d3d35f65868fdc90e71b5c2ff43638f1221cc1b149899312261448c89750aba27421dcc3b907820f4c8f943b99e7a0ee47954c89901a4cb2509c657022127d619e8bde932707540e9870f0669260ea8b91809187230ca5049558a7614d4381857c921b2ffc19f8ac681ab05b406a490b9efa445c20b9130920f284c6f789f513890d864d08360920b1e344c14901802e1b043648e8091ff0c2c11d48fd8f324cea477cebf1d8a0ed475e48eba66e36cc1e190b491ab21c49d087b28e470f3c86e45c78db60bd22e1d143103e44b22dad1e31f4e100c8e744439afa46bc8d283fb2371055e22181568a07195c34244ed8556465a1c2c85f105e11141ed935926d505de19e817686ff1c8c4414017a2d2)) (q (ReplayFast.packedGroup 6 0xc4e2ac89d085e3198c2c6835b0c1d0a26293902a850715b4639424b8a1a144453e41238ab24ad2069d2371c0d01e636e813509f1008ea098be90a9a301a00ec079003a0bc44a1401d91b6084c03c89110682251c011895d003a1f64069894a803b084c03c8341128e00740e8813111b60a740f18d75122205440d680a706a61ed409488f280f3008c4ae801d0262236c14e820f04260cdc0e8894903721e249b88839106201e44a3812305a20c3412541238046257400e813111b60a74053835303aa07444a185ad12a6160c144834b050651f436682f70246062c479831300d23b5a1a5c01d0262236c14e81d3084e4122144c1d103aa250c2d689530b0604c4053835303a6428485183130f6a048c4b840799326255c03c89108047008c00a88db05121a444ad401d91b600744ae918912b60a26109834712922444144894a803b249c00e813111b60a843698948803b007446d4211906e225c3c2864f08ce23fc33d401d9296116400e88f300d63b8a00ec01d11b608442348131014e25644a5845d122108463898210862324cc28988ec85b3106488f42898f1a084c19b813108be024c73142498df215441b140d1837603420f2c3f3087900be31688ae803b236c017801c81a706b42b2917680f31544109833712d60c44304402f929a111c4a5401d84260cdc09885f1003a09241528079069600ba03cc1bb014e0a943c5864f10c2216c3e688a501a60f5c33d402f8be200bc12485a1003a4d5469f80790262029c15281e51b4e0f0c69641e58a32146c0dd8131014e0a941cc878b0afe04c4327835303aa07441df867b24be22b445286cd09de329496a812305120b6417b81e480f309242f8802f0b424d5400e8131054a1e2c3278079102622b497b94210cf6173c0e38401080a354a33cc55b260116862d0821280f304c410980790b4326441a3897880f306ec05382a50f9601e40694249805e084c4748249068e237a124c02f11c6007409885f10c9e084c19b82a313764d6c0de9323107220c441b885f25aa225c9e98cb303ce10042e788d70a8a071ea5c904d10cd00be46d801d0be206ec3c58131005e029c152864f0cf222b43e580d310be41142ae891b00f30f0469f402f805e189c098855d22d2354a017c131054a193c0dd8ceb014e1e2c48d8d9526ce04c415280a70c9e06ec6758d9510260a2497b86290c561e2c2bf81d100f221843e680d301a20884026802f047a234a03cc3bf1a7d00be4158213066e04c41a981c7005e08842d094a50df61ef43b280790491365631481bb11121f2c42f945b01a60344017935500ee365247fc2a50376029c41c87cb07ae034a1a5d35b107220dc3e5889710e20f5c0f34211aa2e084200ec8db042600741a385f1129204c405382a50c9e084c19b88fe803b007400f93c312b1007e16b8926803b04c42f882a504260cdc013801d0046005400f834b042617c419b8131054a029c32788ffaaba0c449c246d383a223fa2f8c95b004600542f886918c860284a4d45f1826207444a688db0be20bc447f8943124e078c14e806d1d6d17c609886510b0a24440d6895d04260cdc1a9834912920c3c4c982a10f1238ac4ab8839106220cc37c85510c1220bc42f92d51122225439385d726da49b465985f10d221b4a482c64f1209376e2f193ee9ba3017c6ed4dcb8f164d926e4c0bf2ac1342e0f08d0b2621370e3a486a3250a4c326d7d237087256426d3c46703764cba029c0c50066014c9cc46dd89ee381c36e82ca8003000400481129b130c8c1a44d6f8e061d3a6b6c56318c90a2e328828a9ab74aec9cb43858a9a19341c24d598f0a18b4a114d278ef21dac3764d138ad6166c0c7942e99d715648ae411d808a03dc269811c93ef17d44fb4017802e372a657c0171d35326600b8df4991b005ca8d4bcf802e457a5cbc01728310de600b837895a7005caeb4a75802e572a383c0170e0d014600b8050933f005cae9499d802e55ea4cdc0172b39266600b9392932f005c6ac4995802e3a2a4c7c0171d01263600b8fa89317005c73e4985802e4e424c1c017263d25fe00b8fae92fb005c973497b802e4a9a380c0170e01228600b924c8f83005c77b46bb802e493a015c0170055172e00b85ca8c670cfc92c93ab0e5516ae38d86328137026c38d87c10f8a224c45086bb0b5648b24bac03b12e71a54056412182420d220cec7730d15066e0cd819c92e307540e88dde8f5316cc3d4496f8f124a220f3c64f03cd25b61ae8bce85ab0b547f4496b867e2b4a4b4c7031f45259e04094da891b1b742464219993208624b2c0371145258e2ee8c8c83e317840f84961837255022cec4690b39257e36a9566927b1e3c5cb4939ab62349a49ad5b11b4d24bead88dea925b56c4657492bab6238e2491d5b11c69247ead88dc2923b56c46e44919ab62362248bd5b11ab52456ad88cea922756c471e490fab62386a484d5b11c6523dead88e4091cf005c13b8131266123962fa8de091c306c497547a98b7650720e7c1cf0f5112362dd848c8da7073470a46498ac229d22dbc5f7267911469a39252884f08547654351816e200218cc6d92ad5084e488898306320b5c2db8ec506a2084c3ca81d503a64c540988277230209bc0458627069a24ac7f4892d126a248c0a8878d087e344c29e8c72869b074411e431985ae) (ReplayFast.packedGroup 6 0x32647d24e998bb63a62778c147029239fa767c6e305e53b16a1392689d6f1b8c17b4e9b91420c32745c1bf06aa52c2740d353149533a619a870919d139f663990328107020c21e4e798cf61a0c2724e638f364d42696c28f047116361ab85890b1a34b20d0c77d034213f2720ce411e420f147a04e41879a0f4c8eb4e3f933a1baa536c50714d938f60cb906a9c731c3c8464e358bc61db43654e3382b2069c07c83349c5b3f8c4d14e2ba70608f20d1c6832615064e0c981a301b506763b3819c9c3b214c1024e1b9bea1a340b14e159a161822702d4df05951d0e39b87429beb036406b81a69bd71b8c2c44de786b60a4c14a80591aed378602c820a9bbf1d9c19a4dd5889e31426e8c30d235536ce3c885f09b3f196413b813106b61e646cac99d0b11364e552882d1675361e524851316f535de685820a80f34ab403c44c5898a12aa6bac4ab099248821a5c54f0695354630a8d2d8e12172a663ccc70dc2172a67ec55d158533b64f089a705fa27722a1c543185a30bc2848a5e8a87150c28785051865048e5ea8bff17f6048c5f14ce98e1a172a162c2c5066a1c3c24b4ce186b61dd496c4cb381f64c2a3a1c7430b1132b6a7e901a99473d6c7b183fd1eb931ce25f84c10976479a624c77507552e765ce900d1d260edc8094b9d973a0f3c1da8e88973b3a1c1e190028dc71b8c36f85ca973709dc09886610cba2b4c7d24ae38c3e162256ad4710de12ade27193a694831b9c37485888f0354ec3b7c3d7077e39b23a0c7350e82162227ac1491481017e02f84f48e471dbc3c0868487ab1aec6f943bda1b20ef43918ece877b0ed41db8ed287770ef478783bb1e110ef61ea91a9077a46ca1eacab707770eec1ea8f04956f0f0c8d34a618bf647fa520c1471d0928fe7f68ef893f325542ba49f783c22df40d388a10c1126ee3c8874e9323089c1128f0e92fb50cc3014979933a16824b5c7971731257639c867a92b716bc106495985c2531a4abcd0b0419254e09786f10bc6267207ac0f500551c8638d8721222525362f384d11de1252e4f389a7021626ca4a4c3bf1ef51f463e89474928705bc4a187f4928f1c1c2994943806a1f4c3e18f4a924f03e409e491b8e421c7c90f4911853a0a9c5c048ff8bbe495a2d5d2a30b55025e01b809691e71b649e048ed85520a7c5cd48e98bba0b2a1fac53107e91f3e2858c8287eb187c1fa439d8e0e14e2195c32b04c50456076816f006a0e743e78114880f01dc203415d82ba056401548e38a0e2f5a27ac4f527fd237e26895c691b70374135919e91af1a1c469c47f01b92296236868882bf00840af92830a751efe3df8225044e3d3a43fc795273d219e27885230a4a1624011910090a7017402c81a68d5f04043578cd2909b0c940d347e7a30e456491b44ad89b648c2255c7e7095640b42619008895712ac25690108fcf409c81947bfa0c645241168eec8f070fc41f7861f0a6d1dfe14794b68ef713547794023804637423bac02313ed1db60118db28ecb008cac446138046184a36ec02321551b4e011906e8d9b008caea46a78046551234fc0232b051a460118d928d1b008ca18468380461a9a33dc0230d3d183e01189f88c13008c91a45f18046566a2eec02327a103ee01180fa8b43008c4be458d80464aca2c5c02324cd16260118782834f008c0d3458785f23754118903e8aef06bc19c95c3264d150e537850114d914fe29f854316ce14245b145438a1e4cfa29fca3f14821404522451f80461a32213d43f084d13be19f92b480471db40118d76880f077c01b87be83b7141c2898a608047008c0ed41138952044a1cdcbd707362f4a0edc6830796101a011c023109a076a26ec00f28290e7682688630739117613a827104ba0d22203c3d719450f962a18aac83d7177c85d41a5875217fa0cac5dd26724a3a011c53d032a13740d280230eea162c445844e834b0cdc26e81950a7a1dfc3ba81a50eda16240f583e500460d1c363845d0e9a06f4313864304ce101c14a84ef0a8a2bac55b864d0a370a8c99144ef98be2b9c7328b9c89bb161c0ca8be888bb540456a444fa5b629e42878c4c804706542c385890045109e2078aed0a862b9a207c5450aba3182011c02317d9101e2278aeb0a8a317a1f2c1950b120f941fbc3f70aae552a1fbcae70a7e2b920f5c1950b0e16242c68c47189215145714195880e06542c3858d03d60fdc1fd877b081e101c0f581950b0e1634238840307ee146a207c407032a161c2c6847109dd101e2c4858d0fce109c1f641eb832a161c2c681eb1bce101c26e41eb832a161c2c6847109de387423f840f19d106563bf876d0d0a1dfc3b6868b03d616342c4845d07da161c28f81951bcd147e0f5858d0b1211741f68683079e32b20f5c3fb08060fdc3bf876d0d0a1a0c28f8ce11aa2367c65181eb04d2361a0f5c03310fe0f0c3f681eb0aed147e2c3858d08fe0654676451b88fe33b222ec45d0b7217142e08998832b065423941eb8ff207aa22ec76d08b913be277840d08023872277ce2d07ee38fa22ec5b10b8a170402844278b6216242c692d707de4a1c2138e0508323382213c413082a33f21f2c5870b120f9457a8ae90a8e2c0a1f2c5870b120f943248c50883b1b5c36a8779133251e21b1c391071e003c94c434b82a60f6c20e885310b621b421287610a3d))) (q (q (ReplayFast.packedGroup 6 0x6040b287990426107437594790ca62f3c5699471013e02749f3846f047a3d2ca2187252991059600f81b704964f9c0c087990426107437586b1013e027423782f90c4e09a411e8f4b288611fca648c150d3205920c0c24b04ea092c9f38799036e084c20e86eb204a064c06e85b70d6211bc00f82f90c7619049a6876d1332189c109826d047a56440fc869f117e30541318181299116de2368a12849706dc237801f0496022c04e809f04ca09ac9a4906d28d61a1c391823d01b2035c0e895912886147c11e959103a21c8c9e2946b066e083c17c86670f320c2ca3c8bcf0dd638541a486530c3e2b4c358814d02c21764a4e85b71b8241f41de8165173a1e3c01d923d24b21fc441c889d0fbe4a4463c817884970374236846f003e1e64486946b293651e45e786eb0ca6187c569857d04e218dc125490d836e0c2c3cc902508de007c17c86270c7619049a6823d03a23d2c20e8e3f2aca1ac446dc349117f4ac40b247178f1235cc45f41658f1e0b5c0b2850b19061c5c62b4165953a059431948d78eaa35bc2ba41b79e6e06da3c7ca6f0a1630ca16bca310a162bf20dbc2d70f3211bc00f878f28d64cec34286eb0ca6195463a81b728e22b4c75d811b0afa2d545228aaf25422d9a3c7d0a905ad1c966e085b7067e2c3a16bc79905ae526c5e7846f003e51ac3428dd10dd6194c30f8ad30afa4aa46df824b919e092c62842d785ae236a38bc5650c6516de518851115e90b5e133934908de007c06e81931ee240949a6846d1bb606de16b8932803f007c0db834d8c860d34862458f8c86526c862455393ea2f02091c123051724345ea41fd8d7613ea0dbc1b70426007c2c78799083a1bac3c7809d03fa1a1ca3c933b179e194c7b28ad30afa54743ad823d05163d2ca6a956485171e644528723278a183c109841d0dd651e43298bcf15a61a1c7b280d9087e51c499d93e7299e09bc11e824503c216dc0a685550b1e15f453c8dbd1ba6110c3c3859111024b54145817d0e2e25dc2868ba283fb1e3c04f809d003e1e640db8213083a1bac2c7864104d208f40f08f4b16fa510c0fe92ff0d32154c365857901ae0364931851f09c107f63c7863b003e0be40db823d1e96388495d8213083a027c04e944303c22df431393e7299e1e6437586b1107a10fc33f876d1482266437b81fd0e4a39dc4c2483d91ae36da3c7c1b704ea007c3cc81b704261074375863b0c8203740c99025269a10fc2368a410dee1e3c34f959104791e3e0db93e7299e189c3cc8213083a1bac358878e8e4b0dfc3928a728f1f429c1bf90aa8e4b25b495a41b7836e09949a4801f04d60cdc17c830b0d0e51e411e843f0ca61954a6a8fa503a23d2c56995650aaa4ad485d4407880a101a0dbc01f069a007c18582f9083a1e643758725036e51e45e7865321a906de06e843f204a064c3cc83370b1e189c9a68589047a1bdc7a5956514e629b40db93350ab229e2392c799083a1bac06e843f066e1e3c95a883d106622543929479179e194c56985548e4b1ac481281930f320cdc313934d0b1208f437b8f4b2aca1c94855c5132155435656990d38a26143452f50cf8c86431200fcf37003d43163c98bcf0d0a194c7794f379ac20c3273bc53d084e304c2aa4e6f9e6e39bc1fe8e769e6f105c1ff8f369aeb48846ba9325095515562c794370aa9343e193826c89c3138407d8d0ea177141c2868c2c96730d24a5b82728ce325b459c401f803e1e64338933b0d0a31d4329946b179e1bac5698ebb0a264dba85ac0fb0da537463cc8dd08ce319c49a480b504d24aa418645558aaa0e82338c67111b515562aa855715d942b611290968ce319c433f846d04d6064c7b890251bb70c3495481bf068202cc70e81a58c7619044ce87990b121bac33d8ddb13321c44a1781a4a157141c54a502d8a2629a26e8cdd10d090dfe3c3837f0b2119c681687990ce142a613588dba7ce0c32338c0dd11ae50049a08687033a19c4134826b1d764f9c1998b3911b529e6283851314f1429e289943aa1471b6472250a1a2ca462a663ccc70b11205640a81d8a11b1e645e7507983c22df4a00885283af0acc40a81d6a0e32674ab5506f933a34ca835c99d1c7e1cbc2c45053863e0b22823c08707dd41064298208a07f414c67f9104a0670c7c348502d86ba0c32815c7030b11409e3b98752846b409c11a907b04523c3a11ac22b046a3a8a813d17f20e208b477c501b9e1e0efc782501183c2081c685cb7d1a151b766f9923728ba0e9a30fcad32b8d0a262c486dd0d060a2430f40d381a616b2804d57309a25702801d0791e1a08b48db4115895e04527fbc5410ab62ab2370c5590dc123a6199815911d20cba536ca6d14dd1cb639686ea9b731e646dc80170bc61bb22a9c7990aa53fb61eb8ede9fd32dc4524850916f5154e6dc934b002d152e1fb8c5d18a2152c57443f78aa60fda7f1cb730a9e2aba2c3c58728891b862b28aae8d3f1a7cac585ca8bff1b842ff4faf86ae069a7d5c21319321d3a3dcc0330f713ea62c580fb09c93e2e1fc8fb08c3f187c3884f639ec63e2a7aec7990dd61df47ae4fa3803208127bdc6ef2b2a183a7aec7990dd656b47ae4f63880a48fa7aec7710c1d201e40385ac90d3081c43482049eb7443c76d83cf22093d2e8a994c69e57443c76d83c3220d3bdea35812e9de7) (ReplayFast.packedGroup 6 0x2a1a7d7c48f17c93e16a7b86a51ef303f407c8faf0591127e292849e9217186c1f942d992163de416c911a9217242c20984151f09242e8a184171f011c2e385890aa15717dc6be50a9896e12fc7ee50a793363e92844c94b055630fa7f4cfe905520a7c5c046ed8f221bb27aacf55148d42065ea8a5f06022ca2815c797205537166e284e8a0ff1b1ca8650738d962b8e9f4867a8c37186c571506d96ae11845aa506ba0d654f224ac4952b81026e263809aa0d7148489f5053964a2e0c14f8beaa07b2b4c6934fe997ba0a6c5c54f6d9a0654327b5cdb306193da6a36826c9e971cccaa44f378b6e0d22795c6c70de13bf64af898d1af925ce4b990ec96173bf459889bd054a2c2a77ecefd053a0aac5c54efd93de0a7c4e749018f3a1b6c4804ef78b6e0b32767c6210c3a29025cfc5b714650d661ac86db0c251a7e3748b9e8cfb19f434f4e7d9cfa46341d991909cfb0efc1e591829cef1d849d94e538f361baa6f5c3591bd51c2e38593d91f093896ae4917b0af138864af8c8c9bab19146be470b87fa37521f8d45f07e20fbc3858a409bd3456ca194ddba6164a5a6eac4051ef1356612c8d58952737545498a9a9bab14147124dd38b12363c1904ba5974a40f26e8cfdb20b644ec87684c112e906567ed84c7227505960ca83cb02c9370e238843d1b83359cae49490963b2c745a64dbf8aba28aa58ec2a3163936be30c950c85ab25dc16a4d7d8f2241aa586cb0d1afa13048a24195a0be44748a490f10d2a06526c9c98d052d33d61008cf49ab308042e54115a1f63dd487c90fd022a3f4268ad27d2952034a648c5c11921342e27484e50ad6127a67ac28d172d114691b85fd08a1113e6ea844f18ae141453e4caf95862f0c5f6833d195d22e645c925d297132be5618be920ce2fb2639cc73195e42042018f68995f0fec1ff8f6c98e73dac83f8415211130de5f28be90a12296a5cfc6e70c262b4a480c3072a290846156821091ab25dc48046ff8dfe23525cbc977195d1c8e0da872287ab4fac1ea4b438bb62102207c55b081d2ce62668dc2962b15346ac4a6fa8f62e5a1bcc5b106f114ee3c6853a8f5317043d4498f92ee263a4bfc97712fd29b6356905285071e5414149d388a64d524bbd3890039259e29084cb0b620fcc01085b30939236e0f08d0a91ab1dc48a8483da8d634ca391c64f1a291ace00b91c08b1f0a8446a40d58076035229dc6052a9d14e62aa872315e911be1339346862312dc188446d98e637a2188c4bd1cf9057e4e9815f1685059689090eb20aa25d47ea415f938a0a8458a401f94de2d5200bc46f02be190c00f86db002e14ec0b2809f013a0c440e890c486230bdc75d8311114105962c7815f82ca007c3598359107a19fc236809f013a09ac23f8213114237d40af94c912da335c60a415f803e1b6c00b809d013e09ac10988a105ee190431d815902be25da236c01f0db6005c81282f70a72080441e846d2b22015417c879902ca19fc2f886f7087e1acc29d86eb2aca1ac453688db12ce2cba46dc01f0db61e6437586b102ca189c3598017204a015417c853b107a10fc236867f0be21bdc17b95910a720804ab288db14db527431390a706fe30dc7f4851313a20a6c52549679b2622966068bdb067e2b3229cc83d003e1b6c81289710f3214e40b2483d82ca18ec00f86db002e1e6429d868b01ba4f5432b92bb05ee36bc41e453986b226643b686ea830336f45ed4165803e1acc00b87990a76229434393c526761a1432a865302ca065c09b8133204a259c67a898482cb1b6c9f082f9087e1acc1ac897105ee564488c80190a7237d40a686eb2aca51c456981812992059428681228303022c19b853f21a62e7c5ed8181222914e6a2f82f916723dc419883370dd6187c569857d0a72233c5e88a6d173d36f65328301165d364e7958d7993223a8c119907a9ae70bcc9e588a099eb518410942ef9d9e07441774c7d899615f220dc41b2a5a164200bccf51ae6005c3cc801f06b2035c04e81d5013e228406c81a718fa03f436d8a330dd52e7e5cf8b549ae7005c00f81d50d6609d42db90c5069135be13885b704c533d600b8686973f30945cf829b224531f618e84c5864a09ba257c4af098a4782619cefd044a41ca3d8c019041116de138831b04e9080e31b827082bf080c4c24017803e0d6431d879902be02740ea809f1142190437180170cfe37d467a858882bf16dc0ea863b02be254a0d2c20124d1057e0d2801f0f320b84994863b0c860d649a685dd0be21ec4687815e82cb448c6068bdb067e05920afd2a50e22057c98741a5803e1e6417182e10c8607541ac934d0be20c7c819801b0349005e3cc864103aa005c34586a51f492f3e2be85790a4a13925d6c06313091ec66b587b100424a0a29dc095003d0e7629d84cb0739055e5c08bc117b22f6c0ab8bd2917f0d149528e52803f007c45f8ba385862c3e20e812e9573299417e8bba94f30ff48c94a7381fa069a537cd9316b129b621392b4946305646fa49f58f321bb24bbc799133a1632498c63b12a522fe00f88bf1ded2436a3586f2917f18ec00f812f12a61b640e8821d12611c966bc8bda8e4715842b28c7c830306040b29259035e15949fa434d82b22612125c30b069106de3c493ac83030a6c5d6416595720a6c557401f836e0d3412581b7003e)) (q (ReplayFast.packedGroup 6 0x152c47590bf234d23ae2a5826d017e205ca6491c9061208f47b88eef192211c410680b70036154c16583310ee6370a40bc0bf1ee225743a842af903648f43f88817055e09e447588eea49b02d49a386b2a47f00cc03851ed8d56531a8e6d1cd24120ed48f64f258e020f5c642c3cd239d25769c082552771206653389a7054a292a05fc3c5017e206405f9123061626fa40ccb0b22451c067928f35076a3c5a36ec5ad0db902fea158c85017e4be491f46aba68e1aaa05fc3c5190a1c0497c8819003a0d6c60b90d0817b558405e80bf075120661ad801d0c8a18f477e4701990a1c0423a92f9268e09543a8c55329911c061ad801d0c8a18f43ca8475282e198c05f81f9131e1c044ae8751198e15b440c524baaaa4502355c6ab2b2216bc925523f937e448a642c47b078908661ab82190ce13196632854f190948d615590d6a463035ca1c521faa3213a26a4c7bf213a352475a417382de05cc80048e791ce0a42801d21f1fb905b6801931d191208cc0b64eaf8466089c757522f8d5648da588c9e317d60a945c14a9f953e024c588522d982e0d5c1a452218466089c752521f9d2203147af51ff8c3209b28d3c1c103c22df48d351f18f3638fa8d3cf71234d42fe0e090bea3cf4d1c9ae829508ea06449bd51e1a68e359c3ab454b8426152c11e51db83a607e41478978a39308f418494c6a3872f6c1568c0aa383415488e822d1db927f65fe89fd17a942ae6488eef0bc656cca8f843c9c430b84a704c179dde1a7c7b646f58dea2736a7780f101e637d22a5c1e116fa18f432290ab1c4114e60b4927d298d0fde1fb85390a9526d68e183c31e3925fe60b8671139a0aac4da46aba68e56444bf9559052112ae14585530d5612aa8ddc20d061208228d7c1e116f9182611e83090c110c760cb831d05ed469e7778608a34b552419a5197a572416c89c822d1dc546565cd88e7052934fe82e9141045a3b9a3fdc6990ff60fca1e2c3c51a7e0f2c78cc3d71e3134fe1e291d5079a3cfa516c2e305ca0ca40cd81a692db0e6469f42d785ae144c2838a2c80b348dc1028c7500b210f22a9c96d0aa65262332c6650b113fde22d8bcc9fc73fdc7f14fffa95611d22ffc3a50bfd2c4e327864d16253e5646d8c8c84ff09fc0024d399a723e5208bc64f022d33be3be84fa878b0f4c1e283d11e3d199646d86649397115c22c89ca8bdf17bc6774329834e0ca421b4b0591420bda324cac717c6153c5fc416da05e05b47dc41f183e2177c2ea91ea8ac719242b1856116b11926558855f1549151e2af85610a8e2c122a5c3f70c92152a19dca5714d20cec52c467d83c21ff45be84fd0ed219f2355c69929520cbc19686ab250934866908ffea327193c457518fa3c63ee41ff92088a73152c2a3856116050e8629c83a08a5f03fc297518b8c263692067c093019d462632691aea30f2fb4561833d178546168c282c927d21d928c2c33311d206649f49150a3071b9c83f477d8ee21de43be8cc69ef33de416551818eea172a8bdcc030a0a2992858c3ff082e4832791cb2115420ce45914473802e11cc34341a38036068a281cf23216247241e191ea88e7140c2394463938227242318b54a2cb005c00e8b0ea2a7454c73a83cb1cd5454e1e683d71f4d444ea4882728d7b1b5c35e4f95885a069a193c32722a53e4e88991110e3644327c6c61b2579020e03e8082944328844f049c988b211544e449279f1a249c20a84172335249e7ca84131f252136493884c94f345ec8b2841314f145ee8c7919b07f646521f2c55d07c91e3e471878e9573076c55c4b4196aa2d045528b530a8a27428b2d18b08024612346c68d01413e368c7918b08323e324d1d165134545de2e382faa2b723348ad51758bb653d494944978d06125a8b4cb2f16662a844168b20a2cb28e41508a34a2bf088c1178eaa92ab38e42bc45ab8bb616ac91e42fb85f652120d1c575034625528aed5d126a1058e00d8162a2b715ac40451218bca44828acc5e7224234f2778cef1261143fe87f83d71db144c61fd9130a2a7188438845f9ab2217e28a8c4c705953c561eb8f149be7017c21e4c63802e11ca5d8c6ef2ad117e691d83a71be617e417a42bb81d60aea35ec6d907591ade00c801b18c6008a0b1c01902c6214a2c5c58b2461169635e85a50d6d0bee5d88a5905f629525d8c30105fe2ec289fc46126ad448626b838ea20f01bc76c50fba4fa1ff427b84f90bf6490a87cc513169110de26382cc805348bc01484bb086d43a6374867b21d111b6a34834886230c4423650ed82e23d827e3c4a709823f1a608c453193d2bd60948c108c93192457a50eb97a22b0c19f8beca1d31c4452050d985c60c740d34dd58c7a3752836c66329fd31de836845518ed35d622a8c0a94e7412c526449f89d2127c2724a718de21b64aed8e451299294e3838536949b535c5268a53053629c2263c0f914e512be5cd8d8e895735d425584c7095d0a7e14f8bfca1a30c343cd86db0dd529361548a4c8ceb2b2c5688ac5159e19d45614fe9a1a22dbc2858a44995b3fa47f34ca39d9e2b4a5d5cca3195a101420b900495272a4c5d5450993da269c28489e8a1af302c5338509180943561008872a15f42bc138507f8c2641fa869c61b07d9419636d90649a83382c2e08d40a177296c1808bd0950f13942748c870a42) (q (ReplayFast.packedGroup 6 0x1bc286ac775075941a61e683cb1d6139be05890689cd739bc73550c99efe470284acb8305462f422dad18f2a2216d2310cd6700b1021e2158086833710f4043c087212a066a195c70513750216042819b0c420caa4adc38f12b608f20f2cbd503ca2ff2858c01708e134a6694927a80570744030802aa15b19349be50958a620fca80dc0bd23c1353687590330cea0cfc6a68bdc864b0c944774e2da12a38b480d509597da33f45f4508d84fe37d41e250478a52411a7e9d0b1080a473a7b9c5531ec53a9675283d721053c9602d8270880f454c83e817d080e3c927b1cf631ee53abe00b8fd301b90486a3481209cf73abc73d505b844a422a819cb8d181e0a8c5ef502b97920d14207501b95a2156c60650179dd20f048934f9f97b630345c493fb15992cfe2bb8b3e86b30d647cf48e393a2238a7edc3551ee24aac70e4e8b802e3a2a7e9d44901b524160d7833f181e24145c64fcb930a409204dc5d701353a9e1eb8ea69cdb0efc1eb8f2900ae39b2162d54905893f1e80d83d71f570f048d44f9f959a301c2a78be896f32de45aa862d16f505ce2a8855d16e505b60b9816c9b7309741374911922236e27c8d035082e3d827bfd22125bd3c5e20983fd202d39ae7908f17080a39aa03cce0700f13dee0fa94169ed34d143d989fe8f071e0c29a4efd8c264602670cce1052d3b8e0498a24934326845134d939b26278a4aac955069131be2bf85830b0a31ba619d15f18652a7e1508a9e918f190c4634eada6060d22081c57d020627ea73dd0ad1e8d386e14e8b82918f0d1c3a3819490af065c986480d91b60832370d32104d9109e3708e1b1561103e207842715d22c242a68b0282e705cc406472988421ca442b88c69c5b15642b28acc9c572f4495a8be89c37156c5bd491192223f4a6dcc9bd13c20a6c4e74d9397a20a845c14cc1971a0a845ef4c65844e08cc73d455f8aaa2fec606855f17d123ae31e89788d871b0c39787391f29086e8f98f3d0786485a003c21b000d103e20788ea9877198486a4c1792ee364a5cbc767172d03fe24d80fe8bff197c2ff4bd786aa40aa24ac135092916fe2df908c86f325dc1bc43f5810e0fd207ac1d501e9261e00e8017130d04b63c5812c9793036470d439d8e0e0e725dcd4891ef52e9e6dc868693ef07444fb4b978ee640ca162c7911f5503fe07f82c4970f38b44e24173a63a08cc0b990ed1f392df67cf819f28692b6e3ca856d22d92b2e0fa923a8dbf16ec36f93e09593263414a477d8ed21df254bc56307410e8e2ad83a294632fac4f182ad17a123be26382c6842f015c7a28ead042e3b0a475d47f18c91c8e52d8bb317a22e0c3918bea8e6b23bc4758ae08a833f1c84a84a91f9512261e883d31e1d0d6666085410ab62b2a0cac05b032a1cd4244879b0bca3e44777884f06b2003c186820d04791cd602d819509121cd4473c47b1bb2124a39ac8c3061217947778e2b109d1226518819504ce016c2f2951f0c8e32444278293052a004c0cc8cd30911065600e805b0bca18f48f881948d1f30245ec8bb914c61c8c5c34195946209ac3478f530e960d14389847b1bb21cd44df81948e6b016c2f2884f0022007431e899d071e28c439a879104ce1a3c13b93470d9a35ac2e588e7268e12343c78509055a435a2dec5bd069106560ca8fdb22763dfc89b905b254a177c0b78a97226929ce23f91ff1f2129b6184823d051e50a2518c05b08fe016c2f28f690bca007431e906e92e70ab45d34195a0b644ec0ca8972892744e41eb8ee282070084081849307e501663fe875700b106560ca9136932b26cc2ad89ec92bb29b4a168e1491df153c2b28c3a91d7153456d48e788ee48e48648fdb2276416c64b912a891312241a4481b97922b245eb4817a6e6016a3fdc6b522811d060fb89948d6b3b9c1e191248d1f569c02d45e18e823bba2a5c25711cd0abe2be83110245086634a94b503b1016e02d912283e30d5c518405b80b60f120f2c2a3170902fe3ca935080b702fc06181e506aa0d746b081bf22ae0c2c183826b04ce40947b892ab2552362c70e8ebb1dde016c83e83bd0bc20aba0f2c0bf043209ac0c98f7103e207940e090bf03de3bbc916860921a107960f88219017e152c0f2826704d6493453941e583ca08f22f0d07d0bc217549408f1e83cb0c241358f7104ce49347778c9108e2083405b801900360b2c12583351c7212243b981e48a97099c35591c914e507c605f821904d6064c13387130c8a18f43c887470e6a49342a581c108d62334477860f023641f42818f5303e232b22a5c4710a9641f4281881b14e607c60f8820f047a48f40e888db0fe6172c449868f0d69152e8e4842f05aa37ac1864219817e205c13480d901ae152c7778c910ff623aca64821912ba084c5268511174a1a7c868495da6ba2e5c7d248ef8f361b6413f859b23161baa475cc91042608f418481e116fa53248a88c170aa6552419747fb902e152c64880bf04d211c49a38cad08e24d1c06b80d9047a0c248e481e129922df42a99151248a1fec19787732461152e05f881701b2084c322863d0a961e449058e3e8a9718f4322881704d2084c23893470a960f2428690711749205e05f88eb12ba23bc475881714e523be475826d017e084c477895da17e32b2477c0bf032629cc32286191df923ae05f823d0612) (ReplayFast.packedGroup 6 0x177c0ec87f311261ae4a43869322cd096e1388dbb04b60d22394d0f51aba4142391d0f520a243f488184c31ab91b7617e8bb28dab475c8e5840123a51ace20991de8d5f1dac81343e5868e25aa0b9c3e5155e2dec5b7848b02e50f961f2855d0a8a2dc42458b7687cb2aac558848b07c91a3e2b5848b1a26166c3b892e88ceb162417287648c4b02f43ab46098c86016a2fdc3cb079a563a123c757087a06640c8819f048e38522fad0f11dae08b482745e1a3c23e8c1f943af8bfe1c1a162cf671cce08b47c14175835a024c0ba420d841a0efc1eb8f3081373a9c04d8eb0841b47f41e08f4e820748dc36e40b3841a1204081820d01661bd400b805b069609b430c83af0c8d02ce081820d0dea0c241338f71047a0b14059420d841a0f1410680dd041a040c08d934f09b25524ab48045023203cc2478cf728a6178419885530be9178613285e088375524ab443d98916103a106c1030dea09d42fd81030dea08f4a2990250206137408d83090836531c10695650b5e0e4c00b83d9224517ee08186f51ee2070485f879b0dd61b5c30442e98b120ba44ab43bba51a2a6a157c1af035629620ebc785289d068e0e080b708d603820abc54d18f22bca091c12308ae35d2091cbe908c22faa081c06101ba040c11e81d1024655243c8895f1f2a26ea091c23d02060d14091895f0ae5048e081834504ca09ac19b823d1ac201849cd820f05f2005c06193fd061255247d287912ad24d7429e94c72b7e048c22492730722374471582af0b9a16c44b4815705464aec0d14123a3da36da081d453020608f435782e100c24e6c17c8017269e3e940eb8959077656fc427844909ca4a5c09141d7847a040c030934f1f4a1abc9ea95c103ae4e049ae855304d217d6335801721ad0eee2d785b31c09075e0818061273608f435781d706924d3c7d2938112b256fc1e2884f072216c42718d5b0af1075e17081bf25a2075a081c5f500c24e6c04e823d28024f54a29934f2a920f1419885531c5a213c2d883bb226e040c01545f580c2500413294530bc346941a44529864a1d6a240c01711a6016a1a5c5e500b50c962fa92ca80c30c94030801700b60d2c1d7c63d0bca084c837434b802e29cc02d432580c2099c11e826b1ee20b1418480b383a2005c02d85e504ce09ac192801b01664aa47d28dd50c8e32441a48cd309010c96a14820d0bf61782162cfa526b90ace1708f7880c3514c03041d786da25720d1c1a324e20b14753881503ad068e15992790066068c1e090dd23de404c64b91fc858b3b4c7588f351d26325c7a742b39d4e026e1e0908680c308f4030846b2b22026c06b879b2a923e9437588db0daa0acc4c7935d270216c413282c50a050ace04d80d706120364030879b047a4d4429e954908d6564404581d1087e0be400b89571c2a006c823862513761a3c1c393a70ad60acc19283af1f8e43ac294862d0cea24145ef4325802e0acc1a583251a991a3eaa489bb0f361bac36c86d50bd2127c71f8cb31b724a5c2a990b11eb5189618480d90f364d4429e8fa52a9208f423595910116074421f8017066e099431291f10bd20e1c9d388cd0ad60acc1a585b7a02e14a61df8fec875f451c77583c322510d2e00b90330f0a0d2c31690948697005c391868f0df21ca2192c3bf0cda0f5c79742b397162fac5fa8acf181202bc1a540618566026c06c80d7047a027c04e8309064a01842fe802b239203ec7098dc9075d0c96aa489bb1f4a09bc11e8017064a370c12a85038aa63f1a192c32511de01e4429884c889f1dcc92d42b38136036406b823d002e027c04e826508e24d1c159802b01f614e2159c09b04ca005c2389347013a036406b823d03a20c24aa48fa52462113c1a482b31c66261402e88532aca05841f9902b0b621fec9398a87062242c2227c3450f2255a44ab8e150a52058a159c34904ca15e44aa816105d637d204dc09b04e9075e33682b283473a9c33681d68137026c11e82710b6e0d24ad185730f2229b42ee409b9ee208f40d183090836026c0e0879b2a92385204dc1a30836472417c809b204a55941388337087e005c757847103223e9421e90d7186e52441a28e2d11c63e7a20dc271016a09541a4879112d255cc80d86b2813709c417c91c901350f663c790d703b6510204dd49d066e10fc00b809b070e11c47d2838107b252441a28e2d206638ac157862d0f0a106c7cf42af97ba4ad4605409b8942030c83e878102fa2e7428189750136003471541a384e20abc22781a3217e09541a4833712f202f48a2c6d91a6525e681282f9087e5524ab295690a7a150c95a895ba2f62fea227ca6d001e0e420d1d1c906120abc7b8823d03460704429895a834709c419b90251ee210fc17c801703460d14ab2844f0a862a4c71692b51f3d068e1a494910f225524ab295690346255a157c5e904e208f40e88309055e07e412c8255051e25e41a442af9f4a0aba858c01703c90abe2f4827103a210fc17c90b1068a09748f882aea163531c1388f71069252443c883812162070406d8e6f1c2944ee3368f468e431c7c390914aa273450c38e9144a26f46dc1eb8f0c864f17741938588a26b39ac0a28baaa2572ff45ff91278c5a2f8a892d35717a11d3e3b587730e9d128e25184b92429442e2f48e3e8cd719ac88550ed8e0a1e543a74dfd9bfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42f2072c8a90fda1fd440287d324fe0394075916f01420b3c040830f25ba4382065c5db117901c613f85db001201c408f9273274e16cc25084cb20523a4c0c584eb24fa032c34987ed10c6522c2438feb01ca0b2a0c5ce9324e616bc69a8043296605a41d683a71f9a006410a80a11b92068c7f4411f801201c4749800900e234ba065c033199e48f2038c043023d0026056840107f2485c2028fb91c9e1bd405683fd0802478c2028fb9274e02b420084051f720ff48f1800928e248a2004c4a1015a100481780ad080209fc7a380090196176c01d87d12479002613f80ad080a10047dc871d0e2a22a43fa87d3027e30d4005800901d203ac64280711e8d032e112914080e322a43fa87bb0fda20148db803b1c9a394413290e3192e18748a0827b062e089441580710196062a642c1451e8d30d693f8f4684ff09fc0568401212d09fe05683fd04fe420a4b5c197031e067c26382e31f660b1a13fc0ad07f2424475880ad080a3dbc021896b023f136413f89cd023d25ae0568fc9080a3dbc4b585cd274e132c84994b319c64272543ce13199525ae20292731edd02b60568fb1083248243138fd302aa189c0568fb11fa6106490490192116176c4b5920509963cd40a295d1241e130452f496b9b0a135c90788bdaa1e22a2128c5930e7615f2056cf35015a3212000c0010f7102b6056920104a2406471386f48fa31fcc44985a484a3422c79a85db274e12840a28251018644bc11287778f7200243e84251828a51c49078043014201cc04088a9117a437c3f687f5240a183440287d304a249fc18780eb254a458a056cde3087e1ddc9d383f91bc6103490494b3241e132c902869309b24064250908b007602b23bbc77708223e2a3bbcf2f1f691ace0e98a8686d306d41b4435786ae38ca204c4090d651b0e0e886c286531ddc19447c98f2a30d2203c79f080d0fae3bc896a86870d0c3e440bb81760faa5cbc777172d0d2e320834a8327005c0c94ac9841616ec0e885af15920812255c337095504b60dd812c94db29b4121467d83a219f21adc35b23b507be0f790aa91d3472412146ad86ae23a210cc5df04310ca635683289f4309fc37a4e25a5f238926acc1d31ab13e7e64c95689f271b1cab44f75838236be2b5955e986b1c0c61a48b3802e09d40c9826c8fb3070400b805b12b21e6c890859a884b195c23841758152054c1ed81750fb2216c43684250ec222ca502c01714092c8e00b8267268e578a162ce75058a08947b749a9835606b40d789a88c33046c02340b381660c320c9c1930c322c8c323834b0de12c8e32281930c32074c837497b96462cca445c34b0c8d064e2f1861903a609a406e81931116090c2c38f751b5e1cbc39c838f12f6046c2c48f93173a3e56a068a369f2710bc99990bf08e13dd62f186190d8e191a7b3c0b5182d222e13385e30c32016c6d2950d071e1cbc4454355837e0d5475d92ab1ee241021a8c99706a1371e05a898e89f313ec6e384f881eb28bc07a4c6788fe016a614c03300763a321e8c3d307a23ba2613cc270f1a1e246334c27984e1e146144ddb8942376a6e1d07724ea370a74bce9707ae40da7adc42929c93cc646681c303291cfe32a88728da7185c2908e0b23a2008424e86d30b661cfc34094ac9e5f10149004f17874a576a1d7c3af198d330666089f09daf44847d281109da71c6c5a147219f261c8489c4adf882644c24dbcadf12e626da13fc27f290139bea41948c95732ae43c7427f872a09fa715c1e10475385658282f7013e4092702c911002e3f9a6f9cc0b002e27b203cc0790935374e8928be89a8b135c6a24dd181e604626e4c0b30485238e7fb8d128bbb17744714dc3806e53726c5d1ab1af935d62b287e09ab7005c4de8093154123169f688c4846f01bc0da878d0c0a08dc1b44d4d8f22235a689cbd115860ce45e1441f8a9e107a631c017003a190431d91f122420f123f2c7e528e51b96372830c98ab12ec0b880028607050c1af8302982314846b34b2395420cfc5914b7b8df60cf48334b6f921600843694af3885239f24f9c2ad13e62582376c8550dd91bf65e086fd17b12a1e4c694b68f571d5c3d5847690ab1da442a4a7380d62702516d00f1e2e402c20090048e9b160c2c08c548ddf1bbc3a649d3806e00cc7334979a94a4f7c420496b833e37ca4aed45908f125660598957a35e08f2482c35504be147a396d48101661cb2477c1611c720bac0d348e3945a3de2408d2ad28d2507a3e0d0fd1fa23dd487a90e71022440a0d0c4f703421f042c4484daba24d0a40ac17d1cd60f041e691bf080a3e823e0c52321691e0636c95210b1116662cc859b0f3e11d2238cc6308e11a261ed87c710b6274a326c1e1282d11161ed89d286d30aa41808368880f11a434443ab8f1a304215ec44f1fb500be3268445005d009e8ab8017004e016c12f81bf06aa0db428f8199033e42341aa81bf0a3e28bc26e80b7016a0d540618e6f04e20af46248623080d009e08d825f037e0d5426c8d3d0a3e3abc08c8027016e137426c86f507262c943e085af1fc60eac1dc425f837e1e741b9945300820c1c7ed878106aa3dc48128d8b25560114008800f04e20af41a0825f2922371c06184068f03005c022805a8ecb42ec592461d8c1a094212fc61d04be374a35cc017089113262648d5c83b3) (ReplayFast.packedGroup 6 0x20941868201133219ec34e482591fa18ec4bb89528fcb1eac47e865902224eec591918713223a8a330c6612aee19843f28b251043278c1558bea8fcb2c943d58d611b1e4d742c387e50d7e1b146ac830c8fcb161c6b087910e5919863d5865d0cc225dc77947d18cce261c3f247ab8f561f4400b89e31c362c923d5c7d10cce261c3d587e586162c3a3e8cb1120a6514c3d547bf94b61eee0858be28f571eac00b8d928f73195ca3c47ab97062f441518bea8eff144460f4719857e41ca38ad375276d1bd632c94b68d3b005c320863b0f32007471f464b882633fa162d0c90c960ffc162468d857e07446ca464ba0b63cd2317d2fd1d2517cea378b8087572f445f58be10756278a279c4bd097e3a5a204c40924060fec90c44f1857e43a2247c169091e00aa25ac4b52001139640287f9000d12de64e87ec896b0f5c74244ad832609b224dd1d1085615b4238434d816a0954148898b013e3dc2199c255052a0a440fb877327b60d341994487868a43b2196c255065a066446244518002426a212c2bf00861a321fcc40f21d646c2181c5db0baa451a068c2a5014e0342167c42508f50afe4ab8e6e84ff26a497089a084f712dc6ae4251842634cc4af86d7191a215210acf4907ae489a0f6c8e30e49072638487051a89043e5128aa100d226ca04cc099021d062e036806f135504fe87d84508257005c523411f880a4a52089c0ed1a5104360958af481d314848e88b6e81cb40bc1198e90815b30a47e280311d5502067ef83d71cfd013e0248419009e0204ae891f8810300140248411009e106403295d1242d013e0248005083210440568081009e03940aa91f881cb01940aa92168103104400280811e7e019479640818102106400284c1028a03a403291f923ee148426580e5210d03a62088419000a485c909852109964244072d4a91a7603ac00640ada43a01948fe4081896a03b42088005028a34ec8488065210d013e8108065202501267b78005009e3ed42068fb900923edc03dc96709960e5c00880131a8101260278fb5081a3ee4024807b01963d8203dc04f1f6a10340aa8fb880e3176c66c886a809f001403280099f5a0f0473a4005815a0ff420280011f4e002413f85db0c1600140aa8f60800b0014024d5d11f7d0016454950f0fda1fd47db904d0fa6132c73a927f001603ac7c494a90a2a0f9c21183c106c63eb2000c049005a09fc05683fd00e20104806800523d600048d185db25261c740c54001809200b413f85db015a0ff40388041201a4a4c3fa87d3000a47ac78f8dff1bf6100419b8265223a432486d8c9704f6130493f8145000604fc0748001035a1f92002c049013e02b41fe827f001201c41fc91d50092004c0168041201a3c7c008800f0bb60724305837b25261fb440280e30102455407580e5000a436c03d824f0c9617cc3d28277234642dc0278749238a0d242d394c6800b3c7c2ed92930fea1f4c8aa80eb021a0994002811e821b12840a28820800b468c8aa80eb1e3e189c00291dd028a044a002c25121923c7c0028df90a4a53b42918145021a28dc19e8339047a090c5348a590efe0ba494e8bd709e21eaa08fcabf0e3247742668bc70216295a072d155061e0afc96e869d21b647742668df904ca5722040c049005a09fc2ed80ad07fa01c40098041201a4a4c3f988250fda201478f86a5146653dc18782d125ba436c18d91a30102463411483032239020603880ad07fa0124016827f0bb6004c94987ed05a21fe478f8cd3216e085402681ed04ee447411e83071c09012605683fd00e202048f583f923aa00140048049201a2734256404984fe176c05683fd00e23c7c01992930fe222743fa87bb0fda02048f583f923aa002402485db1e3e00cc94987f1113a1fd43e987ed209a051441080ed23ba133407280c321920002024d04d015a0ff40388f1f010247ac1fc91d5000a002413f85db0942051425491dd01ca030c06c80d71b56432407d90b7247e0744024898481cb00140508cc300e653b408f85950d1a13cc9404081815a0ff413f807101ca40342608f1f0bb622a43fa87d30102030c86481450001020605683fd00e20394806827f00120fe48ea84c1201a3c7c24388a90fda201405080730102436c30e830f192e01f403f87f1113a1fd43e9904d0d6200142ed860b0c4e13940a2813f24fe000c07480eb22aa1ea4a5782cf0936069c0d4862f07ce14542bc88bf04dd18be2118ca508ee20ac3338e310c5d126e17186f0859f139466185951a160b3c346448791521fb440280a100e6020486d861d061e1fc444e87f50fa6413400285db023e1654346950f24fe47740759155093652bc167c4f31c0d047e305857d0aea1c4c28a862f24c20f9a072c0ad07fa0fe403891d5000a1bd2038c0ad07f20024a598071243a09fc2ed93a709b2132c81088bd242501c6004827f0bb601c4a598155274e3a5c265922529663d3c0a284a901da523ca5987be80e301c413f800901ca047c260848712ea0b3a243c3c1274e132c8fb42cf9e8a3bd4265807883171fcc44984c10b49047e065827e81cb01c413f80430012176c93993a70b5e132c0728169075a012400c88bd1e8a42f40a282150142030c3dc40e580124e9c26592730b6601c402194b304fe176c056927d0196391c7a2814501ca030c6e487fd1b56)) (q (ReplayFast.packedGroup 6 0x43602e835d0516086c00b81f703ae0aa49b08837112e043428983a0821b2a34086913e87430c0415482370a760784a0b8c68843703fc59441f7951e144c63d41d7837a06d454641a1945642b454141599e9244ec77340ff970a017407f833706662b1c19c8bc681ff08f45c2805d06ba04c44ba844b01fe3dc4459834904aa4c0c688827081ff25d422582431a061b9c0fb8017013e2614a8693b506ba03fc13294c881ff027c04e80b5268e0a54355826f2576510c1a4924102b203fc0e080d913f20e8416d821a8297233c00f410d9b7e2a42074c5770e061f9206dc6270b1901765c280e9037e297c00b80b528a61e74ab692c7259e0dcc17c80db066e022c9dd8d6104d609949a38f9915921ff402e810d187e2b1c5ff8bc72256075c5f141398f0a5132086c08b002e11c4ab293a7021a557c29e8139035605ec3ee87d7029601bc2858b6282732bdc57c8ae50c5a05f2074c1311726297c0748513185d04d62898a5e81d34d3c60f879b038202d452f801708d6142c7ff8c2d0db2213408d8d7b026a0684074865d1b4a3e9209ac0b52b221aac6c78ded04aa1adcaa140e98db25594aed8135027203a44c28baa857f0f5c81a40e9857e03a2059c2bf016525ae15f896a8da70afc36943af857e0eba4bac2bf1b91259e15f8d8a8f030afc3c048ef857e23ba030c2bf00c119d615f867492af0afc86a45dd857e1772485c2bf21b1091e15f824685d30afc1744327857e0c9a476c2bf194523ae15f8efc91c70afc4754665857e1992462c2bf2309230615f8d38917f0afc6ea48b9857e460a24bc2bf092d219e15f8f8c886f0afc21b4163857e058a35bc2bf0d6d215615f890a90a70afc7d444c7857e131a41ac2bf1d9d209615f8cb28c370afc30d4821857e41fa3f2c2bf21a51f4615f8ae287e30afc1f844e1857e138234fc2bf0d3d1eee15f8e348f570afc6634775857e35f2144c2bf05111d0e15f87428edb0afc73c475f857e2f223a0c2bf1be91c5615f8c488e030afc6bb46dd857e290235dc2bf1c391a9e15f88668d230afc4294023857e008a341c2bf0ee919ee15f876c8c270afc309466f857e1a9a330c2bf0d21183e15f86828bdf0afc33d45a1857e183a07dc2bf01f5162615f85a08a3f0afc28f4577857e16220d3c2bf034d15561eb91f48a9350bc2458b4e89df15740d888d125a634221fccfd71fbe0f0c73f43bd931a4d721b2c8ed16390cd6a948df28633355430342db940a1122072c0110042039215ac01107790abe2ea85ee83eb0954137401f83ea007c52d40f391aa55ca00fc4ef17a20c642aa801709de0abc61387ab003e06d417e8365106a20c44118827056a03cc1228ac317864edc5f640f38f56007c2aa82fd002e13bc1578c27036a0c641b2883510460ad475c82fd0aaa005c27782af184e06d418c8365106a208c3d58f99003e07dc15a8977013e02744c280f30f564d1c9ae865d25760bf400b8c27036a0d9441a88231f320784a2a8773016a25dc1a482db03820364a7589fb08920fe216dc2bf034e1aec5f240f385fa155400b84ef055e309c0da831906ca20d441187ab1f320784a2a801f056a03cc1a484b515863ebc3df42b592ee09549c08f990ee607840fb82db056a0cd40ac89851ee10c662aa84ef003e1eac19b83331a250b7e41a88311046209c3af82de855f07d416884ef0f56007c2aa85491a26005c5618beb14b62f445e182af0f1a1b741b28835104619840f0945517ca112c18c87bf02362f8c74b84b90aed19862778bd105a2296c36e82af002e2fac3c683651062209c3d5801f0a922f0c7cc8d8f048a064c3b5877326f22f9c00f87ab089655a44b4853d0f7e15da0fac1f51765155627785551461163644187db1102209c38a8d088b1718ec320865912ee09549bf92af033207e42e5858d0d5233a22aac2bf003e1eac27785551a2625dc20e86590f32162437b88fd0c7619043139599087e55e413f8bd117da1f946574555857e23f43208977083a19643cc858904aa35440fc92ae8a9753bc13a4549868a0cca225c6c50d7e371a0fac01f0f560c2436d93a903ea112a277c01f28a6007c18587d108950cce05a8977066507d6a0581f51a5a363a257c6dd17a1112e52d8a3106ea144c5f443bd8042152a147c465089627fa072c74114dd01b62ae84ee803f1984036801f051e20841de811b0afa12bc5748ae50aaa37bc07244af8afa1eec07283a10aaa35b21dec0170f5629fc5408a2914fa0aa453592d125564eec21f87bf230e022c92a428f857e1984036801f1d761eac05a81c1034612bc85f95910b164e9c04e866f28be0a3c1de8a290f7e2e721dec0170f5609dc0378b9d077a1c0445c85150af61eec5758aed15ca18142a48f46904301b400f87ab016a2e6c9ae819326fe19bc03687ab016a4aa4701466f8f5602d49bf935d04ca455c6898d78895f198400f8ebb00da1eac05a81c10f363dd45cd935d04620afc9bf825902c643a453086ea803f01b43d580b516b22a9400f90bf034657645cd84af26ba4dfcac8826516760cf47e3401f80da28ec5aa801f1042143c5a8401f96b21eac05a8aa516aa157400b8b570f0a4d749bf82451676007c33788c090432e6c3d5406d80da2c923f2c99d23e21bcc35882f90e2d01b641089e3057e1eac47e806d0fca25dc32c87991d76) (ReplayFast.packedGroup 6 0x413443187d30c22120c6688cf104ce132c66d8cf3028a315203bc0830016014c9b984a12b4e01dc6558d23075e355a03bc0830016014c9b99263003e100c03b80571962132c65a4077818a007c20195a726e6128403b83dd099634c419a8d6287bb34ac19a8d5e80ef01dc2c28581090621ac43287d50fee212c30883e70b460f7468282251cb90f766c688a91a96099c6a143b5922a17949b98393094224e44968917075f031419ac5df044a091e0a2877684570ffc1f088491511020e04186f083bb1df4a1e40838106014c01f800b0696016c00f863b04560cd433f868103ba091c66f41dd802e007433383af1bfe17446a78037044e07743f687ef10c61e9c2418df10c1e172c2f58606875f007c20a83cb1ca10cd648a8923082a24ba115c22b125e0f2c495422b807e08ac66f803f048f0f2c67c422b80a6020c1a5805b0c7619fc340822b003e024c12342b7879638a2123c5810b0615fc12382b72ae631fa15bc017003a47c2123c585048e55bc2b58aee848f160c2bf957315f908ae00b801d0b0a160c2bf822b056e284450c8a0d09161eac1d785270e0e17f412342b7802e55bc2b58a088457005c2c285810afe287cab78a0a8107002c01f8053097a1bc40418d4f097a24bc02d8dff0ba2005c3338cdf0b0a160411582270fda1fbc15b904d0f4e379403b949307cd0a262538df08107002c25e95ba80a7014c01f808300150a0e2ef950e8457259440e8cde83d71fdc43e408399aa24d46a381eb045636b420184151b46020c6ce422b926a0a0c6ce8cd503d60ffc6d18289066a36c433387ef0f4e177c15b8d970456181c1c485a8866b24d423a84290766368215bc617003a16142c1857f0696016c33f8681056e1eac601846917e10ade2c0857f011e149cab78c0685130a0c40e8d9c83d7177c01b81eb1b5a0a0c6ce881d126a1fb43fa904d108a0f841c58da3094212c43698da88507177c2f283932afe020445e8da883d707ac6ce85e526e60e4c2508d0d128622a20f5c4c319fd014e01f800b0326005c0618cd5126a35fc2568d4700a6368c0f58d9d103a1fd442289631b5a1d2ca568db1076a2e446d041eb926a020e0328c9b1b420f0c6d840538b0a370c30883ff080621446ce8dad0fee2a644548080807f014c005893504d200fa029c26b00a609a42c1857f010611fc02d81eb1232245c497891d103a088c3f6904d0c22243ca729347050626bc18a8fe4850711fc02d826b25f2090c46141eb88fe016c135847b08ea4be49a389d50f365652041c05304d215fc041897503d609ac23f847100b64d1c1b783c883d7020c4ba801f04d6014c134808b0b0a16040c1875d08d611fc02d823116b62a9c34c8adb167a232c5b040839256245c005826b07ba09a448c80530afe089c15b87ed0fea1fcc826886310f6224c308890f0c2e531434c80830dc2016c1b787250506154a041c5810afe1284241890929761244491871f0ad207ac0b8891f1b9a24e2029c2690016014c041803f9afe36c423f8d471b3a00fc45187ed209a18446d18f5b076a3682041c26900a60cd4238934708fe007c340867f0116060c3ae85830afe09ac320863b0c860f7c34c80831836320c4658afc8107005c00e87ab0efa0ebc38385fd01063054a6440838106005c9e7818f0322330c9c384ff051210f21efc0170b0215fc50f8ba905420a7461c831516e50cd602985850b02160c2348335268631b219ac64304d6014c234801f04d2022c2c281830eba160c34c934315e230644658c7080a7014c3cf847f125e09a448c800b122e00fc45187ed209a184448792bf29c9014e49a847f125e09a448c8667001615fc48b803f11461fb48268611121e539432b934727620cd2005c00b1cc2014c68082691b2235c447b800b1cc2014c6808db508fe38246628225076e12cc70c87ed1eb641343088e2e80a7014c1ef84991c5d0f7e0058e610b02121470495a726e63a5c2508d710a76100c72a957f1c9656a406a88651bba212c13383de890b0ffc29d43df8c223642005cd710016014e70483cd1989002e66280330bb6014c6808e5f045a534c47b8e5f0b0a16042c1904d10c60f0c70c80651c5e4e9c30583df07ce1284200800b1caa12142658e4a80a7331402983c11c31014e66288f700ca38bc0298db48a77007c6da449991ee397c03283bf1c31091e65c824688fb15fc6128583184216046118a6b0f361a3c3bf443980aa0bea219c5130a0e2a2a1d0c66f092e10cc23a8659074110b629a842d0f050e86aa380c109310a2e3cf8684846f007c891421b8bf6086c1e083bf1e3d086e78a91c483ef008c1d4402f974a241c13b802e83431eec71f417b88fa1472086c05b04e903fe31f86390ee901765c2802f805e03fc10d805d002e04c408686630346505c9a381e102f6297c18081a118f6075e1548236834302d452f830104b2064c9bf8017034214f41fb87030f22236c7cf41a186ba274495a82a9179905ee3319347087e10e46f48d670e0636ca086c21b00ba043452f878d06d220dc44b853b17dd02fe29e80be821b005c5fe402f8436017400b810d25c6068c85f843f01162ff41ae828b055200bc5488a770c5a0682017c2a90f1a0d74145830106d220e441b87df112e05ec017853b18d61594621417b8a762bba017c1b502f61efc5ff802f17dd))) (q (q (ReplayFast.packedGroup 6 0xd14a5341e99db20f0487b41df868a1a94a8941dd91b608220c4c017003a260a098c27702622632005c00b171d060e005947c8243002c3da411380161f8a06ac00b1121032e39e87330aed031636e8242812f3f547ec83fd1fc1025698b8ce0811f4f142f8408389f20ea201bc03700a711fc1e2403788fe1a74029867f0dba1cbc135803701063aec047897b2991023e0418ebb0d3a014c2f187990dce184c135867b002e00742e5803725f211c42ff8fe881071a7400b80530bc61e6437386130cf600742e580778bfa086a029c017003a24c201bc09508fe09a411e91ed0435002e00580371975002e1e5800a806f0f34005c0770016179c9398053006d01c6347876900e100e6823808f0b2a164c0118714806f01dc00585e7109e0054008838f09ae237c01c85810afe020c00b80970dce00dc06580c518ba2c0c0498a1e8197005c01c85830afe286462b809315f9025e3cc800b0bce0e3c4278015001e135c46f85850b064c1c09786d9133a255c04b859d17e1025e2c085830afe31fc63783e90a65020e03b8039010601dc00585e7071e1b1c42780150022135c46f80390b0215fc37386e9117200dc04b8c07018b57040cb85490e0e3c5c3c140978b0615fc62b8c83190218b472c83d7197d00de00585e7071e1b1c26b88df2b724564aaf81c1031a063c27d80370a6a51a409080650a05020e00585e7071e1b04427801509ae237c98380830b72025cadc8d9b2abe07043cd8fff031a29d401b40978b72025c4a383e911e631ba04bc5810afe301a041c00b0bce0e3c363884f002a135c46f83950b0215fc4ce86f30f361e7460384a10b0615fca34854908da305457e808302de12d2041c5811ac634c46eb80d51c8501c63b38548807f02ec98740378b02160c57d874d0126285a005c037001600e667c83d71915002e04180432b56020c0218391010601c426580c507ae020c03884cb018a0efc653808300e2132c01c803f0016019465a8cab012e32fa062c039010600fc0058e591ca2025c71480651c2e0f0465d407180e2002c2c080c507ae34dc7248031028a044a062ccb10016120c43188b100161a4c0388cbb03d2323a04bc40110e9020e029807799420f5c6ff40719f4200e2029c3cd079632ea01cc92b07ae24b201bc037001600fc48980391246245c25c8070807300dc005803f1226245c029892f097a00e42eb841707160f74423405380a6242403d890f122e16141f188510fee014c48488a9023a24e2029c053125e01dc491808309b224e406589168107129c241886b0fee245c454811b127101de20c856680a700e41da40378016031401b8039082e22ec1d781dd006e002c062841700a6020c03b85d704560ada03bc5810a4201dc6278429099e0ecc68f40838072175c20b838b108621e404188470fee077c6b14053801603140ee80370072175c20b838b108621e404188470fee22a46b1800b018a077401b80530e3a175c20b822b012e007c6d140978ec616040c181890eba15fc290807718ba1654234846b15ce317c50184ed16a60f2c00f95b10ec6223ca28847c80a700e42eb84170716211c3fb88a9108621e404185810afe014c6b18521189e31842b88c5c80a700e42eb84170716211c3fb88a90456355a01bc203006e025c0ee80c500160a2408e80531a0a34c4038c08310fa1fdc4b24053801603140ee8097006e080c144811d03d6014c03282b080a70774062803f0016160c2bf871b0832020c43e88790fee227c45494fb1a86359c03887c900a507ae6ab8e231a46020c0f588a8851301ec71483d71955080e01b809703ba031400582031c3e120c43588650fee21dc0418e2302aa348c4548d56840700dc06285830afe019414c83350406576c62b841905120ac61ef8e108513160c2bf856f0511080e03282b104050cd66c28e49066a32c2158d43d0ed21a3a101c03f0f920774062808b00160ac410143df877e3942158c58308d211ac1588a01143a18b450d42b18ec6060c0c4875d0b060ac462d8c4d18b21c6c2b584ed1c86358ca6692488563024c580862d15fd0a662c285810b0615fc14c874d18fe31b42358a1701262bea14cc0652bb50a266418afd0c5a024c6408017143101c6629848b18b5014e1448c50806f002c6a780c503ba025c6f28053006e37c420c8df70116304401f8270806f00dc0388482812f002c04b80c4851316042c1857f18ae122c62e40978b0a0f8c826889b10a21fdc3e284050c16175c3b1818303121d741448097249213b431842899ad20f5c64941dd801612840ee8289097a56d4aa98df685131284062800b051212f414c815507be379415885c12946382a1efc5851a9e0f8c42883dd8fee077a14cc4bd0982161468c807b1a0a571469195b7096e2602144c299097a0a221dac41711750a66250815509820a621d7c01f1b510cd61e18e0e8533361469541dd8972002a062c03f197e00fc1eb8e58810710646c140778b0a16042c18c45188e122c6214053803e367201fc00b007e014c04183b500ee185c0329263002235ac14c801526e60cd42f28583075e077406284690ad652b469e8adb08de2752062c5830afe28640628ca7077e32ea1d7c617002e41bca564335876a322c0328ce5078633e203bc083001600fcad39373094201dc6648ccd1916339c45487ed0fea) (ReplayFast.packedGroup 6 0x296c00c862d0cee229c44a8a571aea289224cc01f0b6d1186309888a81b7455c1a08d61002e144c5338a69144a295c23088d10aba2dec0d880da891710fc9a786b8890b007c8874483803e124a23ed1ab10e511cea8788fe88df051ca47446da63a2b0a114c22304523b6a227c11b1af6066a21eccd717b510ee5d5801e881709c400f8f8f081652f473e4415929635ec1568c3e881304c414a4001800240d201ec03d007640e21ffd109220a0ff488843fb89ca1fb2124c01f14d62a041248a7a80e315ac038418b831629cc51d43f594ce2b2c2858c04864f0c9c3878660876f1e444b44373952a141c54e4355a04a13ea191d58d2b250bc64a48f82810710c404142af83ba3aea13cc01f168105fe0bf8b24834b0014913416f95a2042c534404d9d423d4484f922b229643948618033009a09e4157413382663f2a095c26b1ee103fe00b812b1492288c5268a3b256e2912050c043014211fc6dd409989464844253921a810f1f0c3e9816f0832026202cc7990cb24cec1628017003a1e6499d893100b21e6499d8017003a1a7c34e40598cb204443cc933b002e00742d785b90dae1b3471f8953010e016417884710b2a456c2c58255061a080495740598cb2044400b801d01fe169c2e495e3061615e4a0b852700b1021e3cc8017003a16e42d7933b12a6196408881a50b4e1724af1830b16464f3ca0b818f0bfa19f42db80871fd106963cc933b002e00742dc85af1c7e254c32c811105e211c42cc819111aa069418642f18b760bc218cc2270baa0c62178d417268e33d40fc830c858b18ec0d0c017003a03fc08887990c82068215eca670c5a29a214fce0724fa1a9ca5480d305e2201a13dc33f1241066e378829f1fde57440cd8f591ff23f0c7e88ffb044e0af47f7841504f50af60cd8f591fa23fec7fc801f08063fcc74182bd1fea01941e18ff083372b547f78ff9057a3fd40cd8e831fa2007c1fd8ff31eb60edc7f8419b9ff22b547f78ffd0826066a15ec3d31d050a7e1e58ffa84131ac4378419b803e3f420b6c093003d03fe07f90c481771b9c06586bf0d8a263202ec199033500660b68ebb0032083c3ce80590176236c104834706822024298858706d61aec15e8019041e3aec02c80bb010e08241a3879d11b60d04404852d0a4e1ff42c3836b2bb6557c02e4209803202ec32f8ebb041e1ff43ce808725f20dcc977819108f610ea05dc087041e3aec00c82071bd21e7405d92f925de11ea05dc79d041e006475d8207268e161c12c8de92776198c10584dd248637843fe8059010e0dac13288c10d220d540b1819b0a5e422437384e2810f3aec0e880190f3a083c32b86850c8218ec4ce816d00b21ff4204808701760b020b6c3070461021e00c86570f3a1a1431d8ebb03a219044ce8577041e01642fe868b081214b4aed80bb0a4e1c3c04383af2ade161c16b8209164605b4ad3821a84131aec1b5930e80bb48d42844019858a1e74107805d0b7e3aec34286872676081c1048653075e458400c8d6e80bb0174191416398ca18ba02ecebb07fe0c1c3ce820f22ae06fc7ed8341003e0fd483c816308e23dd49d38f7f07120a7c02e43f58e02113c102432387fe0fd43ce832308f20daca2c43ff8f3a40541ba843d08d90c8e97c8373037e11e2162c323058a1e741ff901506ea11b691c8c3287ff016c23f80dd07eb167c91c92b886470b1410786410c764ec432c8ebb18ea0c1c1ff42c5803e083c3ce847103864be4963846d0b9200dc75d86bb10d20814808832307ea0b140b182270a5631ca236c20f08e24be423a957d04d63bbc1aa443da02a0dd423c44098bc201621ffc6db13ea005c00e819d174e367c35286de87d3486438e921a87cf1cc439d857687c7447c40f911687c3064c9ae43df87be12a425f8f1a87bf3a1c2528e8e87bb2b2475d43b592b208e21d7c0370f321a14329946b0b7e0ebc00b801d0dd62b4c9d3821a876742a425d8fd487631e6423943af8f320ebc88080370d090ebe00b94c087170e2c1e683cb1e990e2e8f483d71e410cd68348ea485db1dc436c895680131dbc00442cd87ae39aa160c5770e0e215215bc145248d0ace7a1871b1e810ac687a9051220613247e8429988121b52144c927003e1ca2134c6c50d7e26346d9422ba9522ce20d5c973136105fe51b817f1a7a15ac115417f84d24be419b801716622ccc3168785146e2a840d58b2d02fe4da40459509164d09a651b81c3119a08ae2888b2884070cdc0f58f23179a0aac15489e083d707d446141d584aa26fa014c6c5005207ac0ea86a50e0a15cc7b382cd00424f2413741d58f2207ac014875303aa0374a5983c483ab07540c6818f0e82080a0f5c1d5031e0634014829883ab00a400b86a503aa09a411587390e5e064c0f588c512d60b94475828905330a6402980dc85331d04459428985c2075407e8bad1ee108ae01486a5045610dc7c282e3098a069a115c22b0406035c1e242699ece02d4159422ba8e2080e01488b283d707544cb80b70bb9077e3ca952282030084160826280f30b94176823880531a948f287490e7a1d1c39981d51f261b140f585f11306265c4c6820300f249f4aa18345068e373c166801301f20e5c014827103be1d049a8805d1526150c15183b080f3040495280790a521272101c6a5063632f401086b283d7)) (q (ReplayFast.packedGroup 6 0x1c45b842878f66501414343dd841e0f7225ec56524b20cfc9fa44b9a18208cc1138eb2896f00dc1d78686895f1b1c4dd44798ae2137c27195a7083508ae266822a88db190c40b40d188ce03421dec977077905d6223817483af0c040eb4463804e55b2197c70d065d0ede36383b686d31e341b440c1802e0302205c7910f010f4600f8dd2879f010c73643ad803e3b1a1d2c01f131105ce0b98a96873b0a9c54f41758a9e05d208bc2a3022d0e3632288e283a7074c4764363803a0a4c9a38201133211d21aac7e71d750c9e4e4846285db4d1c310941685a739dc99142498ab253e207ac4dd011e03d20abc54702ae2be2118d12306c616da114c2291d45085e3d18027202907a698c86ea8257007c7b441158de20e54ae384d7022a07a43ce812a83d31bc436386b1260e04ac3b481e904861d920f4c19b186e15242078ac321d63bfc0a2824882571bcc36c8c36822b1bc42f3884f001e4c1c00f879b1b3641948ac8957046207a2030c01f0bca0184939838f0726213c00a879b02561bc437990652ba2237c36091590dae08c4ad98114825701843cd85e5109e003c939812b004e0c2c8ac8d3d03161bac1b8957f14c2002410b8b24825701842f2838f0f36213c00a800f05a6007c09584690c76016434e899d11be04341d485b68257007c45c83710b6d018616985e524e6213c007806111be04ac3b4876b0e721a0477795e508f60e0c1aa83ac8257018446f82d30bca213c0078471071e0bb4095847b00b223a4aed8c3685db007c2db82d30bca49cc1c78393109e003c03088df071a11ec02c95d1064e19ec3588015087e189c29c82ed11d63aec37b89c116aa2d640dd8cfd06fd0e36238812b802e02dc363882105da07ba030cc372ae60b4c2388499186e0e942f2884f001e4404032838d08f600541c9838f087e007c378879d05f201841f09237079e04ac75d839d16810f3e169838d08f61794427800f093244043b483e107261bc4030923705f21e743c88767186e01941c79273087e0f3cabf8e3d09f50f3e00f854908da2d042079042871b007c2db85e505a6213c007868106e30bb43754327803e1d1c193435b803e0c9e6448ac285a7007c1e88492807310a401c8470827318b409c428d90aa233a125c2fd177d08c62578a5a825f11e491c8492821b13dc93e80db91d20c32047c045005a448a020d0551d3a0f3c82f402d81b600b40228015002604bc08680410c120d2c33f863b0d021b8c04782310aee3b1419392ae84630434047823d002e08c4488408f81b600b40228309051a01640864041821a036c00780410b7e01648dd4041811e010413a8231005a3cdc85785ad008209d4138801106420434022800f0f32255c10d408f808209c413a810d005a00443c983450dea023a086c23101b60114020805b021a092c01686db008242bc06d8015017634ca146d2370435092e06d802d002200540208231008a016c009828d049604bc08d82c1043649f41c684cf02950b060b4821a8497092c36d8e14851b3bdc2e08d6e84970c24461423181b60c1c01640db846200b448080da8463036c121802d051a48dc0b493bb2515036e06d812f808a0f1206dc0db023600b436d804104ea0114097814b13b2133ca328e570b7904be06d804104e20114a5e821a81b700b4832802d0db604bc06d819308f5036e12180db08f24d1c46140db805a1b6c1218045008240942e38e450de21dec09f821a805b08c40168045047a036c02d80590521036e016823d0462092c3cd93c3008a010400a827504e2046c14881f9215e036c7a5901c8523531c10d424b805a092c11e91ed051b011410d424b805a0114125825f91d2086a125c02d001e29b411e8231008a010412a81f9051a046c46a825f00b604342f4835b0495097e00a8011083a51e432081110f3211c4ab982c10c4908c6121802d80820b4c0168375046223e412f827504e20d0412291652ada37648b4425f801e0b4c016823106ea0dc4ab6944704ce0644564916505223d542898fe4805b0b4c022825f00b6046c00f863b0f42199c1a58041005a0054008800f00b238fc10284db15a61b042f5873f133e42142da831918e5097e020827505a6046c1b6827104be011400a8011001e086c1e282ed22021bac2bb868511da135419084751e2e02f2169c30d05f60114169804108150b4e1869165008a0b4c3fe821a85a70b4c4618045096e1aac10d44b785a6230c022805b043a09541338f2329910b4e169830d05f6011425b87fd1cf912de05a8045001e37b473e42d3861a0bec02280410816011473e8a4d0236010406e800f0a260f2416981c10b5e16e4466864689670e3410d435b84b20d6a258cbd917be1474560432f84ba0cba256cfa50cb6197c56944a58b5e16ec36b8dfc8947196432a86570f62517a226c74f27010a3e3cf8c630b2d05fe1478c4b089a281a060c6590cae0302070c4a1276a2c3206dc835193101be51a926d1479009e013843f037e038405b859f05b5009ea2980270946036c0bf806f165d05fea298027094605fc037c0190c0a01bc77440278946036c00b80c328a61e745988df3003201bc0d180271cfe2fac5fa92ed1eea302428583db180a3b8436c87e4804f514c18381bf04be24146e88027016a1aec75d44a3802e299c6b0945322ae0cdc1a08a3714d2) (q (ReplayFast.packedGroup 6 0x3d4c0d08cc10e2e561c1cd91f882ff16dc7e3817f1441068618c809a82ff17cc0bf82a101262f4c20f8bd8832b0164023417f8be60a84560416d83f2505a08bc047022e19fc1624117a6e60f1202dc26728c1011e023805b2b8e011c37488b8808f011c0ca80ff861600fa023c047007e064c2408471016e4d1c07f805b2b8e237c11e86c30a7207ba07fc959007d015e22c817e808f0d2c01f804718ce016c459937325f209b411e81950d8651b2023c03f00b6213c00a80470fb2016c01f823d109e003c1338475118e4d1c77791ba808f016c9b9859f11a6065446382ce807f03fc01f804700ae11b4798805708da011c01f87951171015e01f879b01fe011c1a58c6700b6045c4458461109e22e430a86d9001e06544ab8d3d2afe00241e7832300ae3d1208bc047102d040e7e0822d1fbd011e01f80471a7a045c33f8643008e00fc0e193cf068218ec34e81a10ad613c2023c16d007e1e7c07f801d05f20d2c31d8267008e19fc1d98103245e0c3437b8771008e19fc13582670c76190c19b879f0c4e0d24958870906c60a6c1478e530392086a147c01d23e21ac4147429b803e0184891428f84fe0a3c26287350b6e002414d839d0e2e276a147c4271c0a1fea081c16d04ce4abc07f801d0696011c33f803f0f3e18ec1d9956f0c860c340d090d10d3e0d2439f831f020505b6147803f0c86011c234959102da25ec7e3416d808e03fc01f8469051e016401b86432b220d4451085b700120a741ce816d15690d46147803f008e11a4ac88fc6851f011c75d864312f600fc86894c90cf601846a28427226d045e147803f81fe045c01f805b18ce0d2c00e9373109e003c5308351032a0db41368d3328d90db6463836d08c10d4636182cf9dde1a7a08bc03f01fe11ec01f81171d8203fc249801f18ce2a8419189bd012639c201fc0470d0203fc167863b0696007401f847f109e004c1a8830d1bd60f4c246805901a63fa2246c0ff069600fc023868106a20c341c78ebb05ce40240b48059122216da1a8c03f06a20c1c02c886886a33aec8a7403f81fe011c3408471059e18ec1a5801d229e3aec3468771091a0c3401b84c9098a133c958870706a208042fe803e899f190c2bc44c98c86103c07f8047059e0d2c340863b229e3aec346801d00ee1c1a246c48d229d131673d8d3e891b0064891435181fe0074023834b059e18ec34083b30a46149c32185bc822f0b6c07f8dd9087e284a07fc34b002e016c4278015091a319c07f80dd26e6005c23884ad070222fcaf240ff8696005c02d884f002a003c9b9848d18ce009c0c982f90c4e1aac91b86bd2ad60d4421f826d066e3aec59880ff0a262d2408b8b18897f4094ae0448d8382557c013801700b644848684327864e005c63b44219e7217d21f1c9dd05fe269a1dcc11b1296066a159c1e11d7507761598f3c808f011c34386410c7606740ee8d9f246d077675d91650d0e190431d8643033a005c00e86670f32284c4cf86830b421c54246929f053e1b92023c1dd0d0e190431d819d1b3e011a0eec0370d0d011e0ee86870c820f8c0238061084e0ee476b8686808f023c02341dd8d0e190475d9237033a1e640ee800f07c7213c6db43d38ece2e5c6878660876726742bb43a79e120f5c8d941398f3a04e21ccd0a90766446a10fd239043d0dbe1b785c2801b3e1c006916a86df2b7c1f1429f9f2a2cc414f836f152e15f480f83d31d210dbe54b8017075e15f48018b86853f2cc41b7829f16490dbe2cf83af03864efc8a9800922b23d7214fcd5b16610936969824c85330a7c186424d835e151412641ab936e06ac4dc421f89260a6400f41bf8bb6087a0dec017195902be27a8a3e80df01bc10b836f037e09ac757406f887e005c0c986ab073201bc5238b4b163606d40de846b038217e45af8b37015e49b4430800b029a366c0fb41bd802e4264037c1930d560e64313806f037a0e9c87c41bd8c4e0e640c986ab00de10fc0da84210a2606f419b932302822c4c2358b188843189c1cc81930d5601bc00b904b074f005c2358d9b0f360e9c5dc85a10e5e3bba0dec39906de01bc0da843f037a11ac58985f905f622ba0dec43f00de144c0da8b190c9e36f4457406f887e005c51a8a4d1472193ca9f88ad1112217c037846b14b6291421381bd2b3d0d4600b8c911dde1794af2884f06a24b220abcc7902ad05be00b8bdc8283193c28d404980923ef209cc99d0de5043e0e19451187e4be41a083370f4655f469e926b0a7a10fc10b894b021e297c0a08138821f130425f84a902de18b439588c910b210840498aa1021e0aac7728edd129a3bb209ccac7178e04e45ff44c3835a04e6049813889233a045c24479800a488a213c4c3017e109c23c8ab10a9a12445564479898602fc2b2854f08f22dda261c0bf0ac62aa42b28b6a88f302fc21384790923288c28a850b098911e605f84270aca292428a850b098502fe26484cf0ac202fc7f18b6712660edc322863d20e102fe05f84cf0ac22ca426785610a9e135400e86c7076e11e4ab584910dae323226acb65138e11640499575138e13542348b7509b6503c5a344db948601ac4f982f905fa395c59a44d5948611d42858b6d0d8e56b2267c4cf1446144455444cf89922abc3638a230a164d0c55544c98ab6144c51144c5955601c455644c396ee) (ReplayFast.packedGroup 6 0x25a0e0c3b70f221cdc2748fa1145e0a320d4c06f002a1d544dd84b51f4228bc1cf8f62832f0d1419540bf80de118c4ac8085002e0f2405f8345089902fe2318085002e02fa0c9c46300de021400b8193030225643c888d7068a065c05fcbdb18161e341548aaf017e2cfa0cbc06f010a046c00a8bfb196e06042ba906b012d064e08d819b030307145fd41738072086a037c06f04d6064c0428471268e00dc121858722ae0054702912280df05cc01b8015204a0a6c037818105f645dc8918971032e06f41f08e37187640f20cbc1930fcd06060428e8a80df0a6c0c98037002a39f41aa8037002a01bc73e4173806e005c0b982c303021bc4252838d1ed9060601b91aa82e700dcab681930c4e021421f801708e24d1c08d949d02e6066c086844f092206f48c94173810a06042869080820337bc52d40fb8cc64e02058c62d158501ee042847080ab409413a8f3700a9011e81282711ece3adc0808ef6807f027405892a904b5009e8cc90fd0cda466a00ac08508e203ec17c8037004e01eca3888df0bce571c4278015095a1b7437b86c70d62021475790252a1606a4ae08085007e011a03dc0fb004e00dc17c808512b23e94aa4830d1ed61b6c03d8ebb032a0b9c0b9803f986e1e3c01f81f705ad05ce93e90a5032e131203dc08508e203ec0138959061a3fa4703842924fa04ec275801716621b6caa48fa51ed600dc03d90a502e6007c10a866d0349065e1ec855e80f703ec17c8027010a256421f8fe9228a1b642758017166255247d2803708e2085c0cb84f7070201ec0e04197832e11c421f8429271e361c2bc8279081e18b410a42178db213acae090a5038305cc10a81c1075907de042843f002e18b403683ba83832cc43168b7913a22d320cac4b9289503ee12180852ada045437895d111be0e54ae386c10942161c7f4842724fa2a1c17d914d033641d415b8efe810b03ec042824281f703ec042821708d6065410d85f905f50656042879b22ba1bc207dc08501f6085c00b81f7166207040ca8a4d0546142c6cd8b1683ef0214235823107ae0f040fb919084633c041df8efb03ef564410e41c19472142c6cd8b44832b43fc042c23112b202140e0846b032a398cae881f704350656118895901f602140e0846b002e1e6c373955f053215dc0ca84cd2a86576a0cad4970fa223940ca87188533256400b879b0382557c3739521097e133429195630e3108c60e0955f04621e6c10b9343273a133414c42318382557c10b82312ba24342118c21b010a070423581f79ee207da08ece6b07ae001493240fba17e0216042811d06da085ca3890d0810b0db4118809f013a005c10b82d5023a0dcc7d080d7038203ec1ad80850f364d0c3b68853093d021607d835b06da047475f80d70382085c04243299ab2363a042c197006e1e6c37386c10d921b746c48329061a09bc17b8d5901090d6e0e0846b1f4a557c2669543043503ee04e811d08d60d6c2e0839b07e203ea1cdc0170462085c1b6802f01ae070494b934310490d6e23592bb073603ee00b8231042e0db4017801f023a00dc06b81c106b603ec6fc85252abd0d6e6b283df06b600121cdc21706da434408e43739d361d02118c5b708d6027c04e83d50f3608c48919273201220fa118c46b04610476235879b1b364c1c37885a102390d6e119835a86db0db411e4157803e05f40ab8005239a0ff44da436d88d6090cac88959023b51c410d4099872a1bc408e80990479047608e8037072a55244dd955309b20e9c6c3891b07d104760aa95b881330264aa984d92b72134c1b6409983b200dc1ca89590a9501161a59197008a0e540ec8155023a02621b6d0fb1fd10266adc8dd1006e5524ab4853719ee103c90d8099211d0d8e2498687047a0d6e3368b3083b30e543784099813207621a8c2250925077626581dd0b4901d603a94031c190d2e78c91d4863f111c9f842ff99121c8456842cf814e0a946d342c5919e0d6a150c01714a10a764338f5e853700dc121428f84aa38e213fc4f323b21304803426d995a005c4884267806e09d210fc0a104e907e615e8a5a83df266c2c441c98a1a256a0e2ca6502162b320d3ca5b164a0bfc5d941a18d7e04c42c4419d811e147a0cac87f25c905fe31b813d88ee087a09ad2a32525045ea04812e821f03dc09a8bfa81ef03dc0878be281ef0dd4185811b2afa2ff408b8a15138a03dc09e41178616046c52f8117165104f601b91271fc1045e07b80691cfd0446a398be2821b046c61f819a81ff024c25e40f7803200ba078c0cb069103063b98435127e1c5202ec0370de1011e3c78717007f0dcc28987ce806f011c1a58017006e0e4c047803f01fe071408c851f018204442388431043500fe023834b0c7600dc047956f0f3e005c1c9801d09ba046407880f719de0ea410d4037808e0d2c01f8037033a0174427823d001e56643cc8309101901761e28037832a00dc12f803e806f011c00b801d0d3a1ac401f830b061210740ca867f0d0218ec32182f90c4e498c890894d11d2003c0088013021a04f401b956f00ba07140d3842d081e1fec3c782d70c66330201bc0470d3a00fc9318017003a107418581950c862534086801111d2448403081170d3e17ac33f86810aee1bdc358827f006e10fc33382f90c4e11c46b58599031a14d40bf83370b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee215866480c7008c812801505e60c442318015002e07945ea8a5f176e0bf43e0405f804a118c037801506920b12015c40f07a100a6011802508c601bc22e4023804a118c04280d701b200a41a4826500f616c42e085c50e1a10241ab89850046025c207802b00be018c17d81bd21f9018e121805f8056009423180290692099406b80d900f617042d884090b8a1c341ab898500460cdc0ce805f01661ba430d402b804a118c014834904ca035c06c807b0b8a1c341ab809d013e00544508741063a00ac10d402388c600941a480850af225540b088ef1ef2008c031407b8052099423180250692035c06c819d002a021403d85790afa25540b089930e8204cc3d48f7880f700a41328463004a0d2419b80d701b206740378015010a10fc00b8097257a01ec17c805f121602bc0e883a505ee0dbca9382d480bf0be4012846300de0054042843f01660c3411e9123003e0a4451688d500bd02be012846300520d24132809701ae03640ce809d013e01bc00a88a112161d040f88b0502ba00ac0ff81fb01a613840ab80da812f05844c98e390e8204cc408407ba57a035c06c819d00de005403d836f016d01ee0378015003e28b445a8a790446051c1218a36805300a403d8085004a025c2bc8463081e154c05784c512f502be00a833304bd025e23180250aa6036406b80bf02c257243a082e31f0901ee00a94c8805300a406b80d9033a0274012846300de0054042843f00f6025c25a80cb020a02bc02f8c8722f102be09b80af021904de1178228821b00942318085087e005c51b8a6514b229a40fc8a2514ce0a8c5bd8a4b0666295a082c4b5004a01bc00b8edb222243cc0a182bc8197007c52d8edb028643ca04bc07b01ae03640ce802508c601bc00a8085087e005c45290eb127a02fc2bc92bd012e28b205fc463004a154c0b08e012b921d041758239043a25ea04bd0eb114a52742bc840f257a164453c836f11020d7c4368d7b271612c203dc213013a027c012846300de00540428959016622843a0807b21d6154c0b08579257a0dbc0de834d065901ee01280851c5a035c06c819d013e084c04e8463016622843a0814d12b20be4042949d011600940378015087e005c03d816f17b624f42c888830fb6346c5618ae10c5a2f3c8dc407b88c60214a4e808b004a01bc21f8017256a2fa4605950710721f7c0bc8b09155e18b4154911080bf157c086402981ae03640ce802508c6005404280170b621704014857d0abe1b2c03d910d1a42017c4ac802e80f716c42e086cb095609742a9405f802a12d47868d2122fa050c52f402981ae03640ce802508c601bc014805f00f609bc12e88350aa630f40578a3680f700942e080d708c6036400a807b06123de4197875080f700a4120405f894217042d880d70052305c02f802508c601bc00a826f0c4609742a981bd07fe40fa02fc3b5005316e406b80d9033a027404f802508c601bc00a8085087e00a41378db904b2188c2a989f71c5a0f445e78442805317042dc809d013e036406b806f04de36e441a8259086e090c6b98206804b017c01284630d8a1afc03d80250d8e046c05f80290e92036c014802500be1b9c0658015002e0c9410d402980be0094373879100de00a404b87530e061c144339112812f126c1f34029804a1b1c08d805f017e00a417c8463010a10fc082853d026e025c25a85752b92344a09bc18113a235ea082c0250d8e046c05f80db80de00541cc836f17c502fe02f8463002a02fc10d810501b504360c092b51af50416231805f004a005405f821b0dce00a400b830905aa48dc09982f6817f009435f86c500be118c03dc44b077a04c4194830c80bf0094363824308c6005404280171c8a1b6c36c82fb021a113c29f82a92465009601282f900f6395c02f407b804a118c17c87912b2a021455c405f80de04dc02f8737004a0be423180851a4e36cc3a186d91571017e3c8802505f201bc377402588c601bc00a8085087e017c03d8025023605f419b810501661b6c3c881932ad21c0c1fb92b5017e35ec818900b145a105c14e4193866e046c2318015087e14f43a192b5085e35ec5ce417d804a01bc09bc0851a990096012846319ae017a012c13700de009419b86ec804b01bc19b87550a7a017c231843f002e25640cb8024826f017c00a843f256a14f4274921f011e0462082c44f256a14f45d840259e4600945e640bf88c6021421f83d0816f3bc452d405f80be02145f4405f88c601bc00a8085002e064c05f81051816066c02f8959032e1c9405b8471085e05f40028605165d04ce09b8132816f118c4ac8f6b0f2202cc00a80b70e6e13a205bc08508e202dc00b83830db601bc00a82131ec6036404f809d0bba123c582405f8336064c231806f002a021400b8a791f1e11c40e0838300be45e40cb872480bf036406b856f002a0d143a1805f10a61d7a0e0c015085e39f20d4c08508c60514150419b817e04140c980151b8a02fc082819308c601bc00a8d6723a2066c4ac8f6b09d21cdc137419b802a066c57992d68337005c0428c0b08c601bc00a819b07da0fbc13090b328822f6a0cdc01515e502fe0c9806f002a02fc0cd8a2f1f423e3c493856f15e60fba05fc19308c601bc00a808501661b6c3c883b7017e065c39281a9038217c48e880971f421c2a04bc06f002a) (ReplayFast.packedGroup 6 0x41475d8463004e005491b810d2b02014a012c05f00490456012811500bf51c402f4115804a099400a940100aa118c1868105022a0d2475d810d05c2377a08ac4630f2204363968054820b005c0138c7700450406481857681f7122401140558202005c01180fb08ae009c22a8a9b00aa090c88383268203005c011956d01f6115c0138455153654e4180824318ed03ee08a805e81eb04045f140f396622c9459989bd1542130c59040ed80ee2432028c79900a1030e15682ab154625cc33380c3144e03b456e850b15b203cc2888ad681e71e6ca2c819101e503b61568513144d039e03b828a81bf01dca3c40af87e60b12043c061015e3c0c0438f11006e17949b98ef9046a3a8c1c984a10baa12d4378846f09a203b4785408780c2173c0578f0301be39a40738edb0cda3a8c64a87f1113a047c0438f0681bf3a8c03080f5006e3c4407383af002a3b6c113866d166236ec137823d01be4e1c25a803b063217b4782816908f62134a6440df80c203d401b8f1101ce0ebc3368f0d01f63c4c06f84b5007612ec18c8bfd0bd6074a07dcf0d00c23c4433686b10e361d5460740f58de251c4a6440e789123c2206fc3952991037633380d902360a7a06dc3e701d2233a06cc4b700ee46d206bc077278a0aba06ac30706e9032e03b883c817f01dca3540b7802a11ea05ac1290d9e035434d82dc8167051452d408780ca3f1a030c061016652fc78780651f550186030917f006e46f4002848480c352fc03091bd016a12d4787814300620be483d82350de2179cae8953724e646dc3fa8f9d0976021a030c2f900c21bc4ae891b6816b0be40ec94be816712248d9406180c211fc7ce406180ee00dc11a8061084e100c11f91ad2bca4dcc36186f0815f0e1ca6440ad85f64c1c2f8409f92b60724219409d88e2025a04cc0770761012e02580e70f49025e03b8686811f3ed41eb8e708113024c18f4085835e0ce41b340578186015a03dc5551e4e0efc79f4077802e007401b893080df177c0df405580aa008c00a806f016a037c00b812280df01540118015002e007c22b845500de4d1c07d826522ae4b8ca9c8b07183a0ce4244406f8916008a02ac01500aa0372031c125024e1eb202ac0170046007c22b80551662090c00a895928e20f1202ac017041e008c00f84550882115c23183c903462e84615405385b6008a015c19111a900a625484a71d2d008e00a80dd002a008c01483d72121008e014801506a200a400a80230056014a011c017166200a400a802309264e5404f80c300aa017e00a83c480ab0e1c9398391008a0152011c0170046017c59880150cd611fc8cf405f80460054015919e8047008c014802b002a014e1e6834a805751c44ba402380460054014809f002e030c5988053005649cc1c8809900ab173481184a1048d00ae137801522ae00ac00b8b3100aa19c412a83650c5a390202ac01722ae00ac00a834b071200bc8ab8f230e0a12ba029c01500a500a6012801500520d2c8cb804508fe4e9c93994710942173474680ad1d563d0c91e84730fe63cec44981dc808f56446db402b802a120a014c015070e0f12013c015269d009600a80dc8047124c00ac0150ef21dc401180c512e9008e00a808500461b9c2c386d91fd1008e00a84630db602cc3784015804e00540b98029004a00ac00a802300de10ea01fc3490aa612d2012c02b0052008c0378015004a00fc023801714cd00962318023010a009c8128025214a1e3a023d135003d00fe0158047007e00a4011902500de00541518055285e007c73591350352141c5274055804a009c0428578808f01bc011802508c642ba01fc027004a02142be402b810a00940119025004e01bc00a870b214a30da014c027005200540b94029804e023c81d8463010a01bc0118025002a00a42bc85bd003e4e5c7b94029811e009c08d84a12076008c012846300de005404280c30e1643ac2de910522223ddc1bb9108804f008c012806f002a02140618027029600a4047811b02321284609840f225a446c8a183771f0100a600a806f119e009423190eb010a10fc02f875b0055009e023802700de00542f440278052008c012846300de005c4598271215e00fc1a483211ace009c121823d0dd201ec9584027804601bc1388463004a22cc79b803f215e0c84a4d8017004e0c3436e8e1508563e5a013c06f004a118c4598f37215e409400a8085002e161c21c8b31124e009c54b81bd09421ca2023c0290046009423180630b76025c0448d6700ee1b2c04e804700aa0bec250806f002a161c1444055804a008c231806f00a9011e2dd8d67011201bc011949b08c61ba418680470bee08049588262813b16ec0148dc704c61c3c121823d0bee1b7203bc97500c6005403b806f08c6018c04b8089013a02cc2dd80290046526c023409d8b76008c231806f002a027417d8927015e3d9c2c3826d0e4502be00a806f08c60bec4938025215e0bec10284dd0b0e09b4158409d8052008c812802508c601bc17782f501ea0804131831b04da0bfa04bc02300de09c2031c02900de008ca4d8f71004a118c2e580630d46294c6b38ead04e5018e014806f0046526c2e58f71004a118c00a806324de359c139834919d24e8c07a84e680c7008c012846300de005400b811b11663cdc857806312b20c4401782d902c9)) (q (ReplayFast.packedGroup 6 0x55ca9a826f007a08f401883311b82066402082e90e761e5401c817e808308f4a9a86af28522ce493e403d806e008c00b95350e0a12dc01e81eb061a00dc123828103be345201ec037004654d40b2803d2232005c35781571c4a2404a7b403d82ae008c00b8037007a0d0c71283e705ca53da01ec7051ed5008e00b8037004636ec13793c9296e1b72011c03d096e00dc020830d0f221b1c37386c50d7e20a40d0898f026205b40c8840b03da03a4011404182ae005c3cb92f5031e1b64ae086ff0d8a13f434181a0807b055c09d95c10dfe084a01cc0b71001005e1328001002e16dc35588e88063094c710401780620d1c25b801704ca00e46db86ab02d100e6029934702d100c6015830b000100be22c845701f500ae00b800100560b0411e402b802e00040e28265069200ac11e84b706120a449a38027008d00ae11e801f02ae00dc25b83090f364d0c1488517268e38e496b802f145a166c0158214805f1b642bd84cd11aa067c27d401780020c2c0ab80010482005c05c80e504ca1de4021919510521baa00bc4b702d1000601b802f003e00c400b81c50002086c0c080431a0e4e9c939820d099617340038ea707ae0efc74484731e51001e00292771e99000601b802f003e00c40288017038a001c01e80010072408201ec265038a00bc3559237000e00dc00f803100a20f5c01e8e94800f099401b802f0062001c00b403d806e19b41b183af1661001e3559237003e01042ec803d066a0f141c5923d007200143f683d7079620143fc8ecd000e3af2020c01f0302010c68393a724e6132c2e68041009611441eb8eb30cda0562025d2570506012c1eb847880973b4479989d71d850106026800507ae3b5475a8ec907f6495a018c02f002e07141328ebb02c61f9c04d821b044a089c0218d071e9e3aec01b8195003e05940c08241000a01f4119822707ba0b441708ca91d3d00be891803700620c0c0178017038a010c68393a70996020492b803b1dda0a0c772403b87ae4524141913c80633a741eb905e805f005c018803b005e418a01dc1c500623f04132816500760904020403ba0be3aec03e83dd05a20b84654904e8063005c0e2826502ca00bc01882411a9200ec0818e7e807701f445487ed01c63aec1ee82d105c21082018c1c5002e00bc01b880300623bac76e8cff078e44541fe80391dc100c61e690c8805f52cc8914017838a09940ab8165066e00dc017801700fe0604120804300e601f40708031009620a42688ebb06060f7409f851705a20b9c1fc81fb0bea00ec1b592930fda038c3638a850575012e01b804b016608b4002819481675534775404b806e3a6456180b31dce3bac73f803b009502ce01b80331d320654262804ba5261fb4826804b0e36154486694b92265012e94987f1113a530c42090c6806300dc830905d1d3a41247e0905911320734018837b08022b0c5f1816b02ce02cc83185d70e36071c31a851911362014826804b0c3a093c83b8423194a1944409882b0256072c18b40b389a23aec82f813f0786415a03fc0412192492c1cc8037079a192c7754017805e005c92584271649005e01781c504ca00dc0c08241008601fc07080f3084e2b0c5a8801709a214d45a985510d8e2d6200bc0171d3a02cc7e040179d3204547768eeb1d9639fc38d803b002d045674c8033247a1fc444e80b31fc23a5c7698fce81e70714017804301c20904039826502ae00dc7ee905d2196450c77385db056e495c87787ed100a18741878a33254a2ada017c037003e03cc0178181098a069408a8159896e2cc208ac3d702b100be08a81c509d20c440ec8019005d07662748311165100be0af8059005d04560799471022a0f5c1e691e2822b3d1c1e58f1c81e7007c01b8427032a104c2008f7f0302001411982271d5101460ff81d9088211642038114802b0054079401d803a0142123c01511cd068600e81a0843f005410f41ef803a07ba120c0152bc108d600e90a681ef005407b4139803a04e208bc015022d08c600a83e282ff00540bf422f802a0ee2087c015021d04be00a812e825700540954229803a442a111c01512b9028600a80a0842f00541914215802a105205dc01d0175080e00a820283d700540f541d5802a0752109c01d04d1080600a83a083ff00544e441fd802a0eaa0fdc015084907de00e90ce835700540d541f1803a259a0f6c0150b31079600a899483bb005440c41d9802a272a0e8c01513f9072600a897e838b0054a7741c1802a268a0dfc0151441062e00a818a837b005458541af803a07f20afc01502bd06a600e861e83470054676419d802a0d820cdc01d1931065e00a8c30832700745694181802a56f20bec01d133905ce00a86a082df00746204169802a26fa0b2c0152981058600a89a482bb00744cb4157802a330a0a6c01528b1052e00a88dc828f005446c4143802a26b209ec01513cd04de00a89de826b00544f84133802a2782094c01513b9049e00a89e8824b00544f64123802a269a08fc0151379046600a89ce822b00544e1410d802a283a082c01513c903ee00a89ee80bf00544f14055802a26ca029c01508e9009e00a8476804b00544f54023802a04f200ec01d002b015400a802512b1005e09a8b42802b0454012805508c60c3408280270046005c75d82e1002a0cb40f680fa802b) (q (ReplayFast.packedGroup 6 0x1ce3e491452035016e56e81f7055a2c1a026c3b717c5009e128801d80f6009c00e801b8e06006a00ec07b004e0074983801a803b1b1c35f804d276a004c24e807b0616000437380271a7a0074363812f00b63c5c04f404d80f6009c67d804d00fa0c2c039407d80f6009c69e86c72146027a03dccfb003a009c02686bf0d8a1b1c3c8838f0732000403d821b048608f409886e7020101ee288816080e700041cc4027804e1d24ae894c8804f013428886c50d7e01cc0ae8189004e112409887490a7a0134512812311e223d40ee8a6714ca292c97893dd025a28dc03d91a114b1009e35f86c500e60624098815d0ada009c512812303ba299c52e8a5b0106298a013c74925f21afc3628073031204c40ae816900fa01545678ac508a6009a03ec04d0a0a01f435f86c500e6062409881690ada1de43a486c702160ce4042808700fe049c0408136810f1b1435f815d0ef21d243638bf101022f12042c56d00e61de43a486bf0d8a1b1c5f28d1301034b94115816f150e0cba03fc05d02ea1f1c6008c0910b625b4972407d8ada1b1435f807302ba1b1c6bd8bd900fa2f4c5608175026501f603987790e921afc6898c21045613ec543885680e71d2439886dd2b4a1cc43c8874900e61b1404040738e621e442bb86d9009a206c03985010e4901ce39887910aee1b6467d87450e920134363856d2ab61b74039821f0eb101ce36e80c50159013602686c700fe1afc3628791158e04f45ea8073066e0ce45e3808102ba062400c8bef17fa07443a9853d00fa0a045f18bf901071a2402e40818be215dc356825d02f901f65fd8951129e04f40ae8131031211245c28bfd025a372a00ec6bf0d8a0072039c6c700fe01cc0fb81d080e71b1c563807f00e62f8c5ea8bfd26c620e43e58a5f027a117c03580ce80e7013435f86c503121b748b2404d8d8e01fc3828703158e04f45e38bd5009a2fec03e8bfd03a21e3403988390fbe192419c815102210136363807f17aa2b1c3828bc706721c0c5fc813d0a8a1b440268bfc80fb1b14363879100f901fe06c810e80fb12dc39787730ee255bc5f1838f01b501ee2878a2514ae155c68e4073958e02145e34061a386049200ec077003901760d6808880b71b140f740598ed6030200dc01b1729013603b93c4809701dc2df4047803e07f201ec45b049100e600b8060805b023c9d3834a804f014c249402180a636da00cc05d0032006e01080148033006431e85e3006e07c200cc037048601dc00a85e32a3e51b47b691e70f3620843238615295a3bbc0138019006e081c0008ebb12f6006c0c6818f00b645dc879401b80ee00dc0a683eb22ee43fa00cc02700320b2c35494f7006e519400a4019803203f400d802700ee0a6c01e820b040a2d7477740198032005401392ad005a00e40099263002a03e400d80371cfa020c11f821d098e109c2ca90a080730084013803704720bea016c01324c60f1200cc027005a00640d3402d806e007c87f4027806e419400a4021806e0dd200ac0770536005200cc037047100561238001804206f40008015009a00640138039005a1b9c01b895f01761b1409882730dba0f9c12b82590e0602ba01cc015009a00dcaa48fa500721e446d98de704b208a201cc02700020134016c037215d009e000804d006e0084101804d002e00e200cc019009a005410d8027005a17f409f81d3023500b60108001009a00dc01382030dce005410d802d056a06bc0238b9b253e41b2023c29304aa03c401c4027802a086c00080211f4a009c02c80ef0f22011c14940279f4a552400a821b00020084a0b93470ffa09546d9804a803300b4a124001809a0c1c3ce93bb002a086c3fe8379282e01643738073000215dc2f7829705262e641f28711033e099424a942f0c3229ba000c04d002a086c18387fd282e008400c8b31006e2e6c7ca811b2046009c08d803704361ff415a92f91576007c51b8001226901ce00a80bd0435016637595491f4a1b6404a404784aa012a022c01701410056010804d002a0c1c0cb401580b2008400c93bb008a013401b8047087e005403993470eae09140c091b522d101ce010801900e6011a00ac02100324eecabe801480e7008401340478b3e011c03d4045809a0e1c01b80210ffa505c75d8b3100b2014c2cf86730c0601cc022902280e7051451b4059861a0132028c021032d01360108197009a1e7496281912356169c5b4404d8de2086c2f391ab009a008453880511e56135c02c825904aa04e40254059a68e0a540c882232abe112403d40518b0e179c1cb84a5001e082c832853e809b1bc41bc8ebb235611f414b8193033e559402685e7043501360be86f30f3614fa025c1c9069200e2023c43f12f900f616382c900363602010c79900ee1a147d2879900ee1a1432985bf0326046c010807711fa1e6434286530b7e064c02380dd0381008603b8097075e23f43cc86850ca600f46b78021173d00f63cc80ed00ee16fc3cc86850ca6066c0c98047007a23f4333829f061a057c06985051689011e04b83af0f3201dc00f88fd0d0a3aec06b84a32172003c40a8391238e213a01ec0590079010603b87b8807b0d74702403980c20f5c043403186a6029c08940238072008c0184039802e3662018c73b0e6205944ab94b30435008e0118705096e005c01b80a102ca) (ReplayFast.packedGroup 6 0x1060ed8016805b143400b4029802e144c03a4023862a000200fc345003d00860498058803f020c1374017802e0be400f802111f23032010c01f159a2fa403781251ce6130c5c493bb1795007e0308048803b0aac327887103ce08843d94017802e00740378b2f0c0a04941558ee8803b007400f830b00c1007e00b801d00de0044092801f00561e344b089f3193e518c0458bf3030a061c0538b89011e505c0208f7b17960784133824517760cdc16f401f861600760318017824a01ac5324013866e009a008c4650006017a007c123026a06d43168140801b00340d980a7054a193c024800700561e34035846509da518c2c782f903c2366c11d850b1655003615280098092001400c809b0075001e0e187a3258a0c2c003800100860082003c0d50386062c003807b1b5e167c176843f158605cc592805900be2ecc2e98b82800f03d40254005801a00142ca919d000a00642b680170f2a0024033801d071e0e44ae385b10b66003c008801307e612741b883cf000d0076004800500ce006402b8023003a006408e401d800a15b46b380808013007c002800d0032015c011856d0b2a005c3ca801d2686080400490291f2236148064009800a00342ca8795002e15b400e934304020f5c00480291d1d002600b8099001204342858142803f003400280530ada165400b843f0f2a2f8c00e82352686257c100802d1b0a3a3c1eb9028800b00640024017803215c4002400daaea0f14ae39575023656bc2cf800d1586007c0158be300ce296c02f802709260cdc29e8e7f018e052498993f30339003602b83c5008655d408d859f010e3a5c000820f0142005cad780270e6e573c00c87950e2645147d29023092e150424382190cea011400680c91ead0286aba811b0b3e006404a80a1010e408a050c0430789005e013801700ad027e32782a50aba22da04ec09b0c5a092a033c57101e901069a3804080bb3dec020402f8b9e019c02e4003800600ba016c0030059026e00181f88133000c07b40978006043a04ac00317f9023e00181168113000c598408780060852042c00307e9020e00181d48103000c79240478006011a030c00300c101fe0018bbc80fb000c0b4407b8006053203cc003159d01de0018b8a80eb000c533407380063012037c003181501960018c0e80a7000c029405980062faa027c0031811011600180fa80870164021804500ca013c02283d71ccd01960218045009e0f5c2088493080a01bc77080651dbd01be0218045077e013a022d4b30089013e02783c11dd1010e037804306fa0112037c06f1f02103424984011efa0194178406f8c4e01ba022c0450de101be01d8419082256148a0849300ca1ad202cc0190075012600182468083000c097403b9dd60f5c8a34039826a049402a882d026d001600e841a8007010401c84b7000601dc01d80bf01321e7c07386550ca60012020c01f00ee000c0c58eeb00723b8430584b70cce3a744e99174807700043854039808218dc25b807704e100ce534813500d22cca001c097075e037c32b809d017e039c3cf86550ca6000c002c1a90dd5000e0738653000601dc891801f043601641664003800a007c774804920be00cc00186671746083c561803b228200e41ca85ab229100ee0248005003e417c774823d012e083c0aa95d11fbe452447f84992b2242e4ab7957718fa00ea002c049012e000c03b8005030209c47cd80de80733f7c0b880392655012611b8003000a025c259823c800701dc001801f228d000e03b8f4d00060e2c03b83c1012e01948fd400380ee3d345d1838b00de000c15f8155008a0122037d5d128e20122001c14500ee426c5d1820f245601bc26088ff0eee1fd43e98003012601147de40638486000476c405d883225e202dc347004d012e00f811b1cfd01260028049034a100c906400b801604840f980630ffd00de0538151029e0a1a015ccdd006e108c025802b087a15ac02e402b82662b040d68037084600640258bdd08a62f4402e809300b62f7c2b28e730c5a130c0398b8124323eec5e081971c020a3c3ad946904aa00ac95680791eca2df201bcbd3026600245ef804b17ba2b0401b8bd08097296413e8a5927ca1e7c05f80e700961bac3298192806f39cc261803680bb04cc5ec8bdd17a22f4c22288610f9a217443787db07b6006456081ad0126153c0a9805d02f21bf40b4833703e901ce054918880b700240994037978250245c040318aba4bc444188950fb62204413888d08ce1e1c1a791711c62054468486fb105a02343938695039e00c403981208043000489140098042296c22c802700ae005c004801d228a01d4047809305ad002602b8037004200743c8805b004e007403d839114b6005c699800f0d7a3b8c004407b8236009c00e807b14b6005c22c808f04fe024c515407b823600dc00e87c90f22297c18892970b2a4d0c100407583ee02da039c0a500e9015e00e86f0805b00743c892971bb609fca71849702b64a7405b4021803200743c881e9004207dc1238571005a142c288805717ed00b6016851117c5016e2b881e880af02dc00e9342805b11642498021803a032c0b4805b0a2601cc030801d268602f40108387003e015c02980932aea00b2039c019003a01cc030405b8a26016c0fb81ab0a1601ec00e914501862bfa03dc019003a)))) (q (q (ReplayFast.packedGroup 5 0x4b0482285cf0c0218a42d38129046202d40f18e3b0fd20a14055880f0c39009e00580290022005c1ae827b00da014403e801b81060be4a0581a28027002c02a802d027a00a40088017002a016c01383b700560cdc012824d1a49002e0098031001600ac0148017002a009c1db833706b21b42009c013001600ac00b8029005e568400d8b8c805f00cc01b8029001600ac4b08837112e20e43e5801300fa004400b89d10f16396c10880d110e250840f3802f14d100de009800b00fa00ac0148011002e2e341898b828067004c00b81bb0052004417c80330ec2193c5c68037170618b4104837e806f004c02080168067004c005807d002e06ec0148033171a33ac5c14033801a00a2018c013001601f400b81bb005a00a45c2864f00622ffc6758be28063002c015802d0052005c0138337158e00cc368401b8cf22fb2005c00b002e006c1a3902c803700c40148017002a09bc12292f70036204a018c00b0026016c5c6400b8062000400b81bb00521e2c0088015007618a402583530c9e029c021855d11a2027c6a982cf110222349de8091011a4b544948925006e1ecc0058a36808700a4025864f00620004550804310260acc3d9404b8052005400980310002541401d40318026005c014878b00220c5419b8341009624dc49d8a4b15662dfc2ae81510062041c470404b861600a402182a50c9e204c71587b2808700a400b801b9112006c97840418ab22e0a009c0130082006e29e8e2d00360d62020c02b00520ab40244033805a00a400b80152b42156c2a28bff009a2fe2009c015002e00a4019802b0da20cdc978888d1076010400981f5005600a43388369067500ce2d380328027016c01480170056004c3684041806600a4182802b055a0172019c03300822efc02d8033002e00a4978888d10762af400a802b055a1b4468b833703ea2eba020c03314aa00cc55e801700524bc40198041128a250444187db0376568401593bb062a2ebc19b8177020e00c2020c88d1076221c9288017037600a40088b1f0556295403487b706d24b0c051802b176a4eec3318baf052a45cc55e4033802e00a4978888d10760044019802b055a1b444e882fd008225bc19b8029002a00ec137862d04aa2f0a020c337004e29a2019c0410086016c0148b3305562b4400b8bed00660e8a021c041005200540218aa1055602c401d404380824eec00b802904ee00b4008801500862c84155803b0c5a2f0a021d2f1110622543ed8881104e06ec3c586fb1a1245c44168e31067a4a6c9828e0d057252544054041805a025c185945103221e7446a9595008100c697888830fb606ec018810902ed) (ReplayFast.packedGroup 4 0x4a004c30100020a9c00440018016001c0158123008a003c08f8369106e225c0008011000a04d402f80138c5a19da007c00f0016001c0158123036a01140088005026a006402f862d00aa06fc2b28e6505a6005408c8013004a36bc2b588ab0346466a00ac00b000e01f40228005026a017c316802b024606d437c8b15036e23240d183851ef60412009c00b000e01f40078005010e046c117801b007d003e17c800b000e00ac0918005026a005402a9259107220bc007830d0a16004a007c2f90016001c0158005026a005402a9259106622540df804500220c2402f8565001e2c543f08119004a04dc2b58811051d005609185110279004e093800b000a04d4038927d02f60092005c0490016005409a8017005601540138012802b005417c8056802b005400bc05b00260d040114013801604d40148011002e01544688881104e15740d880130296051c3c581370df600e40a8833d16f61834470803d0c5619a40c180351c621a5ca6e80eb0f7a038c9c687ea802b002c0148011002e00ac00a813500da015200ac02b001600a40088017002a007c02a813706724ad40f2805e8027005c00580550362052c0a380290f16004400981350aba234427788851102221c09b882325aa225c091802700564eec1a083150046046408f83530c9e)) (q (ReplayFast.packedGroup 3 0x45c187af1565004e00c800100120ab4008803b092618b40298ac328124d1c5e182450df623ea007c00d00010026005800500ca000c044835d000201d403c833f001e0024009807f24b220e428587df00e601c4027855102a651cc02c401386120212007c00b000a019403c833f000201d4035878906ba01dc03e80a700420332004c5110129000e00081b900160014004806500b21e2400180750602481c0c280ff00f10026008820f0002002c002800912c220dc44b821713e6004c049800f15a1004e1078217000200244b088390f96004441892d5106e225c00e835d1706296c023864d03ad003e0088001054e) (q (ReplayFast.packedGroup 1 0x4003802a8003003400580050012003c5c6800114d201ac5f6800316660ab4008801915a2024c4f9803b092602747bd8052801b0024000800d0026) (ReplayFast.packedGroup 0 0x16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30313 : (runProg 6 (evenMask 217) (s30313,get4 s30313 0) p30313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6239 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 51] [30] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h44 h68 h76 h78 h82 h86 h88 h90 h100 h102 h108 h116 h124
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30313 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,(R Z7125 u116 116),(R u1 Z3 1)⟩,⟨Z961,(R Z4870 u102 102),(R Z7800 u116 116),Z961⟩,⟨Z1932,(R (R Z5572 u26 26) u90 90),Z1932,Z1932⟩,⟨Z2654,(R Z6560 u116 116),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z226 65),Z3758,(R Z7253 u82 82),(R u65 Z226 65)⟩,⟨Z1141,(R (R Z5028 u76 76) u102 102),Z1141,Z1141⟩,⟨Z2096,Z5857,Z2096,Z2096⟩,⟨Z2899,(R Z6735 u68 68),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z452 65),(R Z4098 u76 76),(R Z7510 u88 88),(R u65 Z452 65)⟩,⟨Z1411,(R Z5182 u78 78),Z1411,Z1411⟩,⟨(R u44 Z2243 44),Z6099,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3152 127),(R (R Z6826 u68 68) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4593 u102 102),Z7641,(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5420 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6298,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),(R Z6955 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3561,(R Z7155 u116 116),(R u65 Z28 65)⟩,⟨Z980,Z4898,Z7839,Z980⟩,⟨Z1950,(R Z5719 u102 102),Z1950,Z1950⟩,⟨(R u113 Z2744 113),Z6608,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3817,(R Z7293 u88 88),(R (R Z295 u78 78) u102 102)⟩,⟨Z1190,(R (R (R Z5059 u26 26) u78 78) u90 90),Z1190,Z1190⟩,⟨Z2136,(R Z5991 u68 68),Z2136,Z2136⟩,⟨(R u113 Z2943 113),(R (R Z6752 u68 68) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z4186 u78 78),(R Z7530 u88 88),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1482,(R (R Z5223 u26 26) u90 90),Z1482,Z1482⟩,⟨Z2326,Z6138,Z2326,Z2326⟩,⟨Z3197,(R Z6846 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4733 u76 76) u78 78),Z7693,(R u79 Z752 79)⟩,⟨Z1783,Z5485,Z1783,Z1783⟩,⟨(R u49 Z2509 49),(R Z6367 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3299 127),Z6992,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R Z7181 u82 82),(R u65 Z66 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z4931 u76 76),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R u36 Z2031 36),Z5751,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u86 Z2792 86),Z6651,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z349,Z3873,(R Z7395 u116 116),Z349⟩,⟨Z1273,(R (R (R Z5104 u26 26) u78 78) u90 90),Z1273,Z1273⟩,⟨(R u44 Z2152 44),(R Z6025 u68 68),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z2994 124),(R Z6772 u68 68),(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z4369 u26 26) u90 90),(R (R Z7561 u88 88) u116 116),(R u44 Z578 44)⟩,⟨(R u86 Z1528 86),(R Z5259 u102 102),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2350,(R Z6174 u82 82),Z2350,Z2350⟩,⟨Z3218,(R Z6867 u68 68),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z793 79),(R Z4775 u102 102),Z7734,(R u79 Z793 79)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R Z5521 u26 26) u90 90),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2534 113),Z6420,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3376,(R (R Z7039 u82 82) u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3688,(R (R Z7213 u82 82) u88 88),(R u65 Z130 65)⟩,⟨Z1065,(R (R (R Z4973 u26 26) u76 76) u90 90),Z1065,Z1065⟩,⟨(R u36 Z2047 36),(R Z5810 u102 102),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z2850 127),Z6711,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R Z4014 u102 102),(R Z7476 u116 116),(R (R Z404 u68 68) u88 88)⟩,⟨Z1369,(R Z5147 u78 78),Z1369,Z1369⟩,⟨(R Z2184 u108 108),Z6064,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3061 127),(R (R Z6798 u68 68) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4434 u102 102),Z7608,(R u79 Z660 79)⟩,⟨Z1627,Z5291,Z1627,Z1627⟩,⟨Z2366,(R Z6212 u82 82),Z2366,Z2366⟩,⟨(R u63 Z3238 63),(R Z6898 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z917,(R (R Z4815 u26 26) u90 90),Z7758,Z917⟩,⟨Z1893,(R (R (R Z5551 u26 26) u90 90) u102 102),Z1893,Z1893⟩,⟨(R u49 Z2551 49),Z6536,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3458,(R Z7093 u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3521,Z7131,(R u1 Z9 1)⟩,⟨Z966,Z4876,(R Z7812 u116 116),Z966⟩,⟨Z1936,(R (R Z5578 u26 26) u90 90),Z1936,Z1936⟩,⟨Z2700,Z6567,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z239 65),Z3762,(R Z7268 u82 82),(R u65 Z239 65)⟩,⟨Z1154,(R Z5035 u76 76),Z1154,Z1154⟩,⟨Z2108,(R Z5954 u68 68),Z2108,Z2108⟩,⟨(R Z2909 u88 88),(R Z6739 u68 68),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z470,(R Z4110 u76 76),(R Z7514 u88 88),Z470⟩,⟨(R u124 Z1429 124),(R Z5189 u78 78),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u44 Z2249 44),Z6110,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3163 127),(R Z6832 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4618 u102 102),Z7646,(R u15 Z739 15)⟩,⟨(R u36 Z1723 36),(R (R Z5427 u26 26) u90 90),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6323,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),(R Z6968 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R Z7160 u116 116),(R u65 Z32 65)⟩,⟨Z984,(R (R (R Z4912 u76 76) u78 78) u102 102),(R Z7850 u116 116),Z984⟩,⟨Z2004,(R Z5724 u102 102),Z2004,Z2004⟩,⟨Z2755,(R Z6619 u116 116),Z2755,Z2755⟩⟩,⟨⟨(R u15 Z309 15),Z3829,(R Z7313 u88 88),(R u15 Z309 15)⟩,⟨Z1200,(R Z5066 u78 78),Z1200,Z1200⟩,⟨(R u44 Z2140 44),(R Z5996 u68 68),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2953 113),(R (R Z6756 u68 68) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4199 u26 26) u90 90),(R Z7537 u88 88),(R u15 Z518 15)⟩,⟨Z1492,(R (R Z5228 u26 26) u90 90),Z1492,Z1492⟩,⟨Z2330,Z6146,Z2330,Z2330⟩,⟨Z3201,(R Z6850 u68 68),Z3201,Z3201⟩⟩,⟨⟨Z758,(R Z4740 u76 76),(R Z7702 u116 116),Z758⟩,⟨(R Z1813 u100 100),Z5499,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2515 49),(R Z6379 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3323,Z6999,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z88,Z3661,(R (R Z7188 u82 82) u88 88),Z88⟩,⟨Z1038,(R Z4936 u76 76),Z1038,Z1038⟩,⟨(R u36 Z2035 36),(R Z5792 u102 102),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2806,(R Z6663 u116 116),Z2806,Z2806⟩⟩,⟨⟨Z369,Z3878,(R Z7404 u88 88),Z369⟩,⟨(R Z1283 u90 90),(R (R (R Z5109 u26 26) u78 78) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2156,Z6031,Z2156,Z2156⟩,⟨(R u124 Z3005 124),(R Z6778 u68 68),(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4378 u26 26) u90 90),(R (R Z7565 u88 88) u116 116),(R u44 Z585 44)⟩,⟨(R (R Z1549 u78 78) u90 90),Z5264,(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨Z2354,(R Z6190 u82 82),Z2354,Z2354⟩,⟨Z3222,(R Z6879 u68 68),Z3222,Z3222⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4780,Z7740,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1831 36),(R (R Z5526 u26 26) u90 90),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2539 113),Z6467,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3395,(R (R Z7050 u82 82) u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z158,Z3704,(R Z7219 u82 82),Z158⟩,⟨(R u86 Z1112 86),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2064,Z5819,Z2064,Z2064⟩,⟨Z2863,(R Z6720 u68 68),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z411 1),Z4046,(R Z7490 u88 88),(R u1 Z411 1)⟩,⟨Z1376,(R (R Z5161 u78 78) u102 102),Z1376,Z1376⟩,⟨(R Z2188 u108 108),Z6072,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3110 124),(R (R (R Z6803 u68 68) u88 88) u116 116),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z682,Z4458,Z7614,Z682⟩,⟨Z1631,Z5295,Z1631,Z1631⟩,⟨Z2371,(R (R Z6223 u82 82) u116 116),Z2371,Z2371⟩,⟨(R u127 Z3249 127),(R Z6907 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z936,(R (R Z4820 u26 26) u90 90),(R Z7766 u116 116),Z936⟩,⟨Z1911,(R (R (R Z5555 u26 26) u90 90) u102 102),Z1911,Z1911⟩,⟨(R (R Z2593 u82 82) u116 116),Z6542,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3465,Z7100,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3536,Z7136,(R u65 Z20 65)⟩,⟨Z971,Z4885,Z7819,Z971⟩,⟨Z1940,Z5632,Z1940,Z1940⟩,⟨(R u49 Z2719 49),Z6587,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z258,Z3769,(R (R Z7275 u82 82) u116 116),Z258⟩,⟨(R Z1176 u88 88),(R Z5041 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2115,(R (R Z5962 u68 68) u82 82),Z2115,Z2115⟩,⟨(R u49 Z2914 49),(R Z6744 u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z482 u26 26),(R (R (R Z4134 u26 26) u78 78) u90 90),(R Z7520 u88 88),(R Z482 u26 26)⟩,⟨Z1452,(R Z5213 u102 102),Z1452,Z1452⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6118,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3175,(R Z6837 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z744 79),Z4646,(R Z7657 u116 116),(R u79 Z744 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5455 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2478,Z6347,Z2478,Z2478⟩,⟨(R u127 (R u124 Z3291 124) 127),Z6975,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,Z7168,(R u1 Z37 1)⟩,⟨Z988,(R (R Z4917 u76 76) u78 78),Z988,Z988⟩,⟨Z2010,Z5735,Z2010,Z2010⟩,⟨(R Z2776 u22 22),Z6628,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z328 79),Z3842,(R Z7340 u116 116),(R u79 Z328 79)⟩,⟨(R Z1204 u22 22),(R Z5072 u78 78),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2144,(R Z6007 u68 68),Z2144,Z2144⟩,⟨Z2965,(R (R (R Z6761 u68 68) u82 82) u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),Z4230,(R Z7544 u88 88),(R u15 Z531 15)⟩,⟨Z1496,(R (R Z5232 u26 26) u90 90),Z1496,Z1496⟩,⟨Z2341,Z6155,Z2341,Z2341⟩,⟨Z3209,(R Z6855 u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z762 15),(R Z4753 u78 78),Z7714,(R u15 Z762 15)⟩,⟨(R u36 Z1819 36),(R (R Z5510 u26 26) u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2526 113),(R (R Z6391 u88 88) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3327,(R Z7013 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3670,(R (R Z7203 u82 82) u88 88),(R u1 Z100 1)⟩,⟨(R Z1048 u22 22),(R Z4962 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2039,(R Z5798 u102 102),Z2039,Z2039⟩,⟨(R u63 Z2826 63),(R Z6691 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z377,Z3885,Z7413,Z377⟩,⟨Z1341,(R (R (R Z5114 u26 26) u78 78) u90 90),Z1341,Z1341⟩,⟨Z2170,Z6043,Z2170,Z2170⟩,⟨(R u63 Z3036 63),(R Z6787 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4395 u26 26) u90 90),Z7589,(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5278 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2358,(R Z6196 u82 82),Z2358,Z2358⟩,⟨Z3226,(R Z6883 u68 68),Z3226,Z3226⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4802,Z7746,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 (R u36 Z1835 36) 44),(R (R (R Z5533 u26 26) u90 90) u102 102),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u49 Z2543 49),Z6507,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3417,(R Z7083 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z162,Z3739,(R Z7227 u82 82),Z162⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5009 u76 76),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5827,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2877,(R Z6724 u68 68),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4065 u26 26) u76 76) u90 90),(R (R Z7498 u88 88) u116 116),(R u65 Z434 65)⟩,⟨Z1389,(R Z5166 u78 78),Z1389,Z1389⟩,⟨Z2229,Z6079,Z2229,Z2229⟩,⟨(R u124 (R (R Z3121 u108 108) u116 116) 124),(R Z6812 u68 68),(R u124 (R (R Z3121 u108 108) u116 116) 124),(R u124 (R (R Z3121 u108 108) u116 116) 124)⟩⟩,⟨⟨Z690,Z4498,Z7622,Z690⟩,⟨(R Z1654 u88 88),Z5302,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2386,(R Z6231 u82 82),Z2386,Z2386⟩,⟨(R u127 Z3253 127),(R Z6916 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z940,(R (R Z4825 u26 26) u90 90),Z7774,Z940⟩,⟨(R Z1920 u102 102),(R (R Z5560 u26 26) u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2608 49),Z6547,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3491,Z7109,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3553,(R Z7149 u116 116),(R u65 Z24 65)⟩,⟨Z976,Z4890,Z7828,Z976⟩,⟨Z1944,Z5681,Z1944,Z1944⟩,⟨(R u113 Z2733 113),Z6599,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3794,(R Z7288 u82 82),(R Z272 u22 22)⟩,⟨Z1181,(R Z5050 u76 76),Z1181,Z1181⟩,⟨Z2131,(R (R Z5974 u68 68) u88 88),Z2131,Z2131⟩,⟨(R u49 Z2929 49),(R (R Z6748 u68 68) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z4154 u78 78) u102 102),(R Z7524 u88 88),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1471,Z5218,Z1471,Z1471⟩,⟨Z2303,Z6131,Z2303,Z2303⟩,⟨Z3188,(R Z6841 u68 68),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z748 79),Z4682,(R Z7682 u116 116),(R u79 Z748 79)⟩,⟨Z1765,Z5461,Z1765,Z1765⟩,⟨(R Z2502 u108 108),(R Z6358 u88 88),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 (R u124 Z3295 124) 127),Z6982,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,Z7172,(R u1 Z42 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z4926 u76 76),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2027,Z5743,Z2027,Z2027⟩,⟨Z2781,(R Z6643 u116 116),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z340 79),Z3854,(R Z7367 u116 116),(R u79 Z340 79)⟩,⟨Z1248,(R Z5098 u78 78),Z1248,Z1248⟩,⟨(R u44 Z2148 44),(R (R Z6018 u68 68) u116 116),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R (R Z2989 u26 26) u60 60),(R Z6767 u68 68),(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4314 u26 26) u90 90),(R (R Z7549 u88 88) u116 116),(R u79 Z556 79)⟩,⟨Z1503,Z5247,Z1503,Z1503⟩,⟨Z2345,(R Z6160 u116 116),Z2345,Z2345⟩,⟨Z3214,(R Z6862 u68 68),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z766 15),(R Z4765 u78 78),Z7728,(R u15 Z766 15)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R Z5516 u26 26) u90 90),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2530 113),Z6406,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,(R Z7031 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3677,(R (R Z7207 u82 82) u88 88),(R u65 Z126 65)⟩,⟨(R u86 Z1053 86),(R (R (R Z4968 u26 26) u76 76) u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u36 Z2043 36),(R Z5804 u102 102),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u127 Z2841 127),(R Z6703 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z394,(R (R Z3993 u26 26) u90 90),Z7444,Z394⟩,⟨Z1361,(R Z5142 u78 78),Z1361,Z1361⟩,⟨Z2180,Z6058,Z2180,Z2180⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z6794 u68 68) u88 88),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4406 u26 26) u90 90),Z7601,(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5284 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2362,(R Z6204 u82 82),Z2362,Z2362⟩,⟨(R u63 Z3232 63),Z6889,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z4810,Z7753,(R (R Z886 u22 22) u26 26)⟩,⟨Z1871,(R (R Z5537 u26 26) u90 90),Z1871,Z1871⟩,⟨(R u49 Z2547 49),Z6526,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3451,(R Z7087 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3746,(R Z7244 u82 82),(R u1 Z211 1)⟩,⟨Z1130,(R (R Z5023 u76 76) u102 102),Z1130,Z1130⟩,⟨(R Z2081 u100 100),Z5846,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2883,(R Z6730 u68 68),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4086 u76 76) u102 102),(R Z7504 u88 88),(R u65 Z446 65)⟩,⟨Z1394,(R Z5177 u78 78),Z1394,Z1394⟩,⟨(R Z2237 u108 108),(R Z6091 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3127 63),(R Z6818 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z695,Z4522,Z7633,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5307,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2398 u78 78) u102 102),Z6256,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u127 Z3257 127),(R Z6949 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z950,Z4855,(R Z7791 u116 116),Z950⟩,⟨Z1927,(R (R Z5567 u26 26) u90 90),Z1927,Z1927⟩,⟨(R u113 Z2634 113),Z6556,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,Z7114,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3510,Z7128,(R u1 Z5 1)⟩,⟨Z963,(R Z4871 u102 102),Z7801,Z963⟩,⟨Z1933,(R (R Z5573 u26 26) u90 90),Z1933,Z1933⟩,⟨(R u36 Z2657 36),Z6562,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3759,(R (R Z7254 u82 82) u116 116),(R u65 Z227 65)⟩,⟨Z1142,(R Z5029 u76 76),Z1142,Z1142⟩,⟨Z2104,Z5859,Z2104,Z2104⟩,⟨(R Z2906 u116 116),(R Z6736 u68 68),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z455,(R Z4100 u76 76),(R Z7511 u88 88),Z455⟩,⟨(R Z1415 u26 26),(R Z5183 u78 78),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6102 u82 82),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 Z3153 127),(R Z6829 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4597 u102 102),Z7643,(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5422 u26 26) u90 90) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6306,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),(R (R Z6956 u88 88) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,Z7156,(R u65 Z29 65)⟩,⟨Z981,(R (R Z4904 u76 76) u78 78),(R Z7840 u116 116),Z981⟩,⟨Z1977,(R Z5720 u102 102),Z1977,Z1977⟩,⟨(R u113 Z2745 113),Z6615,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z300,Z3823,(R Z7307 u88 88),Z300⟩,⟨Z1191,(R Z5062 u78 78),Z1191,Z1191⟩,⟨(R u44 Z2137 44),(R Z5992 u68 68),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2946 113),(R (R Z6753 u68 68) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z512,Z4194,(R Z7532 u88 88),Z512⟩,⟨Z1483,(R (R Z5224 u26 26) u90 90),Z1483,Z1483⟩,⟨Z2327,Z6139,Z2327,Z2327⟩,⟨Z3198,(R Z6847 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z754 79),(R Z4734 u76 76),(R Z7694 u116 116),(R u79 Z754 79)⟩,⟨Z1785,Z5489,Z1785,Z1785⟩,⟨(R u49 Z2510 49),(R Z6371 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3300 127),Z6993,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,(R Z7184 u82 82),(R u65 Z68 65)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R Z4932 u76 76),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2032,(R Z5789 u102 102),Z2032,Z2032⟩,⟨(R u86 Z2794 86),Z6659,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z353,Z3874,Z7397,Z353⟩,⟨Z1274,(R (R (R (R Z5106 u26 26) u78 78) u90 90) u102 102),Z1274,Z1274⟩,⟨Z2153,(R Z6026 u68 68),Z2153,Z2153⟩,⟨Z2997,(R Z6773 u68 68),Z2997,Z2997⟩⟩,⟨⟨Z579,(R (R Z4370 u26 26) u90 90),(R Z7562 u88 88),Z579⟩,⟨Z1530,Z5261,Z1530,Z1530⟩,⟨Z2351,(R Z6175 u82 82),Z2351,Z2351⟩,⟨Z3219,(R Z6868 u68 68),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z794 79),Z4776,Z7737,(R u79 Z794 79)⟩,⟨(R u36 Z1828 36),(R (R (R Z5523 u26 26) u90 90) u102 102),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2535 113),Z6423,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3378,(R Z7041 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3697,(R (R Z7214 u82 82) u88 88),(R Z139 u68 68)⟩,⟨Z1075,(R (R (R Z4974 u26 26) u76 76) u90 90),Z1075,Z1075⟩,⟨(R u36 Z2048 36),(R Z5811 u102 102),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z2852 127),(R Z6713 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z4018,(R Z7483 u116 116),(R (R Z405 u68 68) u88 88)⟩,⟨Z1370,(R (R Z5157 u78 78) u102 102),Z1370,Z1370⟩,⟨(R Z2185 u108 108),Z6066,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3062 127),(R (R Z6799 u68 68) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z669 u78 78),Z4438,(R Z7609 u116 116),(R Z669 u78 78)⟩,⟨Z1628,Z5292,Z1628,Z1628⟩,⟨Z2367,(R Z6219 u82 82),Z2367,Z2367⟩,⟨(R u63 Z3244 63),Z6899,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z922,(R (R (R Z4817 u26 26) u90 90) u102 102),(R Z7763 u116 116),Z922⟩,⟨Z1894,(R (R (R Z5552 u26 26) u90 90) u102 102),Z1894,Z1894⟩,⟨(R u113 Z2572 113),Z6538,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3460,(R Z7094 u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3522,Z7133,(R u1 Z12 1)⟩,⟨Z967,Z4878,Z7813,Z967⟩,⟨Z1937,(R (R Z5581 u26 26) u90 90),Z1937,Z1937⟩,⟨(R u49 Z2706 49),Z6568,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z247,Z3763,(R (R Z7269 u82 82) u116 116),Z247⟩,⟨Z1155,(R Z5036 u76 76),Z1155,Z1155⟩,⟨Z2110,(R Z5955 u68 68),Z2110,Z2110⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6740 u68 68),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z472,(R Z4112 u76 76),(R Z7515 u88 88),Z472⟩,⟨(R u124 Z1438 124),(R (R Z5208 u26 26) u90 90),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6112,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 Z3164 127),(R Z6833 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4630,Z7648,(R u15 Z741 15)⟩,⟨Z1737,(R (R Z5428 u26 26) u90 90),Z1737,Z1737⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6334,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3272 63),Z6970,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,Z7161,(R u65 Z34 65)⟩,⟨Z985,(R (R Z4914 u76 76) u78 78),(R Z7852 u116 116),Z985⟩,⟨Z2006,Z5729,Z2006,Z2006⟩,⟨Z2764,(R Z6620 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u15 Z314 15),Z3830,(R (R Z7317 u88 88) u116 116),(R u15 Z314 15)⟩,⟨Z1201,(R Z5067 u78 78),Z1201,Z1201⟩,⟨Z2141,(R Z5999 u68 68),Z2141,Z2141⟩,⟨(R u113 Z2955 113),(R (R Z6757 u68 68) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4206,(R Z7539 u88 88),(R u15 Z519 15)⟩,⟨Z1493,(R (R Z5229 u26 26) u90 90),Z1493,Z1493⟩,⟨Z2331,Z6147,Z2331,Z2331⟩,⟨Z3202,(R Z6852 u68 68),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4742 u76 76) u102 102),Z7708,(R u15 Z759 15)⟩,⟨(R Z1814 u100 100),Z5503,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2518 49),(R Z6380 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,Z7001,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3665,(R Z7189 u82 82),(R u1 Z90 1)⟩,⟨(R Z1044 u22 22),(R (R (R Z4952 u26 26) u76 76) u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u36 Z2036 36),(R Z5793 u102 102),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u63 Z2811 63),Z6671,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z370,Z3879,(R Z7407 u88 88),Z370⟩,⟨(R Z1285 u90 90),(R (R (R Z5110 u26 26) u78 78) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2167,(R Z6034 u82 82),Z2167,Z2167⟩,⟨(R Z3016 u90 90),(R (R Z6779 u68 68) u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z586,(R (R (R Z4386 u26 26) u90 90) u102 102),(R Z7566 u88 88),Z586⟩,⟨Z1553,Z5265,Z1553,Z1553⟩,⟨Z2355,(R Z6191 u82 82),Z2355,Z2355⟩,⟨Z3223,(R Z6880 u68 68),Z3223,Z3223⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4781,Z7741,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 (R u36 Z1832 36) 44),(R (R Z5528 u26 26) u90 90),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2540 113),Z6494,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,(R Z7052 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3706,(R Z7220 u82 82),(R u36 Z159 36)⟩,⟨(R u86 Z1122 86),(R (R Z5003 u76 76) u102 102),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2065,Z5822,Z2065,Z2065⟩,⟨Z2871,(R Z6721 u68 68),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4052 u76 76) u78 78),(R Z7491 u88 88),(R u1 Z414 1)⟩,⟨Z1381,(R (R Z5162 u78 78) u102 102),Z1381,Z1381⟩,⟨Z2189,Z6075,Z2189,Z2189⟩,⟨(R u124 (R (R Z3118 u108 108) u116 116) 124),(R (R Z6804 u68 68) u88 88),(R u124 (R (R Z3118 u108 108) u116 116) 124),(R u124 (R (R Z3118 u108 108) u116 116) 124)⟩⟩,⟨⟨Z684,Z4470,Z7616,Z684⟩,⟨Z1644,Z5297,Z1644,Z1644⟩,⟨Z2375,(R Z6226 u82 82),Z2375,Z2375⟩,⟨(R u127 Z3250 127),(R Z6909 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z937,(R (R Z4821 u26 26) u90 90),(R Z7767 u116 116),Z937⟩,⟨Z1912,(R (R (R Z5556 u26 26) u90 90) u102 102),Z1912,Z1912⟩,⟨Z2594,Z6543,Z2594,Z2594⟩,⟨Z3467,(R Z7104 u116 116),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3542,(R Z7142 u116 116),(R u65 Z21 65)⟩,⟨Z972,Z4886,(R Z7820 u116 116),Z972⟩,⟨Z1941,(R Z5654 u102 102),Z1941,Z1941⟩,⟨(R u113 Z2727 113),Z6588,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z262,Z3771,(R (R Z7280 u82 82) u116 116),Z262⟩,⟨(R Z1177 u88 88),(R Z5044 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2116,(R (R Z5963 u68 68) u82 82),Z2116,Z2116⟩,⟨(R u49 Z2920 49),(R (R Z6745 u68 68) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4138 u78 78),(R Z7521 u88 88),(R Z483 u26 26)⟩,⟨Z1464,Z5214,Z1464,Z1464⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6126,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3177,(R Z6838 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z745 79),Z4652,Z7663,(R u79 Z745 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5457,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2494,(R Z6350 u88 88),Z2494,Z2494⟩,⟨(R u127 Z3292 127),Z6978,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,Z7169,(R u1 Z38 1)⟩,⟨Z989,(R (R Z4920 u76 76) u78 78),Z989,Z989⟩,⟨Z2013,Z5739,Z2013,Z2013⟩,⟨(R Z2777 u22 22),Z6631,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u79 Z331 79),Z3847,(R Z7350 u116 116),(R u79 Z331 79)⟩,⟨(R Z1205 u22 22),(R (R (R Z5088 u26 26) u78 78) u90 90),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2145,(R Z6014 u68 68),Z2145,Z2145⟩,⟨(R Z2986 u60 60),(R (R Z6762 u68 68) u82 82),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u79 Z550 79),Z4238,(R Z7545 u88 88),(R u79 Z550 79)⟩,⟨Z1497,(R (R Z5234 u26 26) u90 90),Z1497,Z1497⟩,⟨Z2342,Z6156,Z2342,Z2342⟩,⟨Z3210,(R Z6857 u68 68),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4754 u26 26) u78 78) u90 90),(R Z7715 u116 116),(R u15 Z763 15)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R (R (R Z5512 u26 26) u90 90) u102 102),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2527 113),(R Z6396 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3328,Z7014,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3671,(R (R Z7204 u82 82) u88 88),(R u1 Z102 1)⟩,⟨Z1049,(R Z4963 u76 76),Z1049,Z1049⟩,⟨Z2040,(R Z5801 u102 102),Z2040,Z2040⟩,⟨(R u127 Z2834 127),(R Z6692 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z378,Z3907,Z7434,Z378⟩,⟨Z1343,(R Z5116 u78 78),Z1343,Z1343⟩,⟨Z2171,(R Z6046 u88 88),Z2171,Z2171⟩,⟨(R u63 Z3037 63),(R (R Z6790 u68 68) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4398 u26 26) u90 90),Z7590,(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5280 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2359,(R Z6198 u82 82),Z2359,Z2359⟩,⟨Z3227,(R Z6884 u82 82),Z3227,Z3227⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4806,Z7750,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R (R Z5534 u26 26) u90 90),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u49 Z2544 49),Z6510,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3418,(R Z7084 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z194,Z3741,(R Z7231 u82 82),Z194⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5011 u76 76),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5832,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2878,(R Z6727 u68 68),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4066 u26 26) u76 76) u90 90),(R Z7501 u88 88),(R u65 Z437 65)⟩,⟨Z1390,(R Z5173 u78 78),Z1390,Z1390⟩,⟨Z2230,Z6087,Z2230,Z2230⟩,⟨(R u124 (R (R Z3122 u108 108) u116 116) 124),(R Z6814 u68 68),(R u124 (R (R Z3122 u108 108) u116 116) 124),(R u124 (R (R Z3122 u108 108) u116 116) 124)⟩⟩,⟨⟨Z691,Z4502,(R Z7627 u116 116),Z691⟩,⟨(R Z1656 u88 88),Z5303,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2395 u102 102),(R Z6238 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3254 127),Z6931,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z941,Z4838,Z7778,Z941⟩,⟨(R Z1922 u102 102),(R (R Z5562 u26 26) u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2609 49),Z6548,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3493,Z7110,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3555,Z7150,(R u65 Z25 65)⟩,⟨Z977,Z4891,Z7829,Z977⟩,⟨Z1945,Z5694,Z1945,Z1945⟩,⟨(R u113 Z2738 113),Z6603,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3810,(R (R Z7290 u82 82) u116 116),(R Z273 u22 22)⟩,⟨Z1187,(R Z5051 u76 76),Z1187,Z1187⟩,⟨Z2133,(R (R Z5975 u68 68) u88 88),Z2133,Z2133⟩,⟨(R u49 Z2930 49),(R (R Z6749 u68 68) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z4158 u78 78),(R Z7527 u88 88),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1478,Z5219,Z1478,Z1478⟩,⟨Z2304,Z6132,Z2304,Z2304⟩,⟨Z3194,(R Z6842 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z749 79),Z4694,Z7683,(R u79 Z749 79)⟩,⟨(R u36 Z1770 36),Z5463,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2503 u108 108),(R Z6362 u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 (R u124 Z3296 124) 127),Z6984,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R (R Z7174 u82 82) u88 88),(R u1 Z43 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z4928 u76 76) u102 102),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2028,Z5746,Z2028,Z2028⟩,⟨(R u86 Z2783 86),(R Z6644 u116 116),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u79 Z341 79),Z3861,(R Z7380 u116 116),(R u79 Z341 79)⟩,⟨(R Z1256 u26 26),(R Z5099 u78 78),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u44 Z2149 44),(R (R Z6019 u68 68) u116 116),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z2990 u26 26),(R Z6768 u68 68),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4315 u26 26) u90 90),(R Z7551 u88 88),(R u79 Z557 79)⟩,⟨Z1504,(R Z5249 u102 102),Z1504,Z1504⟩,⟨Z2347,Z6162,Z2347,Z2347⟩,⟨Z3215,(R Z6863 u68 68),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z767 15),Z4769,Z7729,(R u15 Z767 15)⟩,⟨(R u36 Z1824 36),(R (R Z5517 u26 26) u90 90),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2531 113),Z6410,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,Z7032,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,(R (R Z7208 u82 82) u88 88),(R u65 Z127 65)⟩,⟨(R u86 Z1057 86),(R (R (R (R Z4970 u26 26) u76 76) u90 90) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2044,(R Z5806 u102 102),Z2044,Z2044⟩,⟨(R u127 Z2846 127),(R Z6704 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z3994 u26 26) u90 90),(R Z7450 u116 116),(R (R Z400 u68 68) u88 88)⟩,⟨Z1362,(R Z5143 u78 78),Z1362,Z1362⟩,⟨Z2181,Z6059,Z2181,Z2181⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z6795 u68 68) u88 88),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4410 u26 26) u90 90),Z7604,(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5287,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2363,(R Z6207 u82 82),Z2363,Z2363⟩,⟨(R u63 Z3234 63),Z6891,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z887 u22 22),Z4812,Z7755,(R Z887 u22 22)⟩,⟨Z1873,(R (R Z5538 u26 26) u90 90),Z1873,Z1873⟩,⟨(R u49 Z2548 49),Z6530,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,(R Z7088 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3747,(R (R Z7245 u82 82) u116 116),(R u1 Z213 1)⟩,⟨Z1132,(R (R Z5024 u76 76) u102 102),Z1132,Z1132⟩,⟨(R (R Z2082 u100 100) u102 102),Z5847,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2884,(R (R Z6731 u68 68) u82 82),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4088 u76 76) u102 102),(R Z7506 u88 88),(R u65 Z447 65)⟩,⟨Z1399,(R Z5178 u78 78),Z1399,Z1399⟩,⟨(R Z2238 u108 108),(R Z6092 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3128 63),(R Z6820 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z696,Z4538,Z7635,Z696⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5309,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2399 u78 78) u102 102),Z6264,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨(R u127 Z3258 127),(R Z6950 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z951,Z4856,(R Z7794 u116 116),Z951⟩,⟨Z1929,(R (R Z5568 u26 26) u90 90),Z1929,Z1929⟩,⟨(R u113 Z2635 113),(R Z6557 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3500,(R Z7115 u116 116),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,Z7129,(R u1 Z6 1)⟩,⟨Z964,(R Z4872 u102 102),(R Z7805 u116 116),Z964⟩,⟨Z1934,(R (R Z5574 u26 26) u90 90),Z1934,Z1934⟩,⟨(R u36 Z2666 36),Z6564,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3760,(R Z7255 u82 82),(R u65 Z237 65)⟩,⟨Z1151,(R Z5032 u76 76),Z1151,Z1151⟩,⟨Z2105,Z5865,Z2105,Z2105⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6737 u68 68),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z459,(R Z4104 u76 76),(R Z7512 u88 88),Z459⟩,⟨Z1425,(R Z5186 u78 78),Z1425,Z1425⟩,⟨(R u44 Z2246 44),(R Z6103 u82 82),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3154 127),(R Z6830 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4606 u102 102),Z7644,(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5424 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6310,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),(R Z6957 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,Z7157,(R u65 Z30 65)⟩,⟨Z982,(R (R (R (R Z4907 u26 26) u76 76) u78 78) u90 90),(R Z7841 u116 116),Z982⟩,⟨Z2001,(R Z5721 u102 102),Z2001,Z2001⟩,⟨Z2750,Z6616,Z2750,Z2750⟩⟩,⟨⟨(R u15 Z305 15),Z3826,(R Z7308 u88 88),(R u15 Z305 15)⟩,⟨Z1192,(R (R Z5064 u78 78) u102 102),Z1192,Z1192⟩,⟨(R u44 Z2138 44),(R Z5994 u68 68),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2947 113),(R (R Z6754 u68 68) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4197 u26 26) u90 90),(R Z7535 u88 88),(R u15 Z513 15)⟩,⟨Z1490,(R (R (R Z5226 u26 26) u90 90) u102 102),Z1490,Z1490⟩,⟨Z2328,Z6140,Z2328,Z2328⟩,⟨Z3199,(R Z6848 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z755 79),(R Z4736 u76 76),Z7695,(R u79 Z755 79)⟩,⟨Z1808,Z5491,Z1808,Z1808⟩,⟨(R u49 Z2511 49),(R Z6372 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,Z6997,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R (R Z7185 u82 82) u116 116),(R u65 Z70 65)⟩,⟨Z1023,(R Z4933 u76 76),Z1023,Z1023⟩,⟨Z2033,(R Z5790 u102 102),Z2033,Z2033⟩,⟨(R u86 Z2797 86),Z6660,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z365,Z3875,(R Z7400 u88 88),Z365⟩,⟨Z1280,(R (R (R Z5107 u26 26) u78 78) u90 90),Z1280,Z1280⟩,⟨Z2154,(R Z6027 u68 68),Z2154,Z2154⟩,⟨(R u124 Z3002 124),(R (R Z6776 u68 68) u116 116),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4371 u26 26) u90 90),(R Z7563 u88 88),(R u44 Z580 44)⟩,⟨(R u86 Z1535 86),Z5262,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2352,(R (R Z6178 u82 82) u88 88),Z2352,Z2352⟩,⟨Z3220,(R (R Z6871 u68 68) u116 116),Z3220,Z3220⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z4777,(R Z7738 u116 116),(R (R Z810 u76 76) u78 78)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R (R Z5524 u26 26) u90 90),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2536 113),Z6436,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3380,(R Z7046 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3701,(R Z7217 u82 82),(R u36 Z150 36)⟩,⟨(R u86 Z1110 86),(R (R (R Z4975 u26 26) u76 76) u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u36 Z2049 36),(R Z5813 u102 102),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2855,(R (R Z6714 u68 68) u82 82),Z2855,Z2855⟩⟩,⟨⟨Z406,Z4034,Z7488,Z406⟩,⟨Z1371,(R (R Z5158 u78 78) u102 102),Z1371,Z1371⟩,⟨(R Z2186 u108 108),Z6067,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3063 127),(R (R Z6800 u68 68) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z676,Z4446,Z7611,Z676⟩,⟨Z1629,Z5293,Z1629,Z1629⟩,⟨Z2368,(R Z6220 u82 82),Z2368,Z2368⟩,⟨(R u63 Z3247 63),Z6900,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z934,(R (R Z4818 u26 26) u90 90),Z7764,Z934⟩,⟨Z1896,(R (R (R Z5553 u26 26) u90 90) u102 102),Z1896,Z1896⟩,⟨(R u113 Z2573 113),Z6539,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3462,Z7098,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3524,(R Z7134 u116 116),(R u1 Z18 1)⟩,⟨Z969,Z4879,(R Z7815 u116 116),Z969⟩,⟨Z1938,(R (R Z5583 u26 26) u90 90),Z1938,Z1938⟩,⟨(R u49 Z2707 49),Z6572,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z249,Z3764,(R Z7270 u82 82),Z249⟩,⟨Z1167,(R Z5038 u76 76),Z1167,Z1167⟩,⟨Z2112,(R Z5958 u68 68),Z2112,Z2112⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z6741 u68 68),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4120 u76 76),(R Z7518 u88 88),(R Z480 u26 26)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5210,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z6115 u88 88),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u127 Z3165 127),(R Z6835 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4634,(R Z7649 u116 116),(R u79 Z742 79)⟩,⟨Z1758,(R (R Z5430 u26 26) u90 90),Z1758,Z1758⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6342,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3273 63),Z6972,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z35,Z3596,Z7162,Z35⟩,⟨Z986,(R (R Z4915 u76 76) u78 78),Z986,Z986⟩,⟨Z2007,Z5732,Z2007,Z2007⟩,⟨Z2767,Z6624,Z2767,Z2767⟩⟩,⟨⟨(R u15 Z317 15),Z3831,Z7321,(R u15 Z317 15)⟩,⟨Z1202,(R Z5068 u78 78),Z1202,Z1202⟩,⟨Z2142,(R Z6000 u68 68),Z2142,Z2142⟩,⟨(R u113 Z2956 113),(R (R Z6758 u68 68) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z524 15),Z4210,(R Z7542 u88 88),(R u15 Z524 15)⟩,⟨Z1494,(R (R Z5230 u26 26) u90 90),Z1494,Z1494⟩,⟨Z2338,Z6148,Z2338,Z2338⟩,⟨Z3203,(R (R Z6853 u68 68) u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z760 15),(R Z4744 u76 76),(R Z7709 u116 116),(R u15 Z760 15)⟩,⟨(R Z1815 u100 100),Z5505,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2524 49),(R Z6387 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,(R Z7006 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3666,(R Z7194 u82 82),(R u1 Z91 1)⟩,⟨(R Z1045 u22 22),(R Z4955 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u36 Z2037 36),(R Z5796 u102 102),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u63 Z2814 63),(R Z6689 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z374,Z3880,(R Z7410 u88 88),Z374⟩,⟨(R Z1286 u90 90),(R (R (R Z5111 u26 26) u78 78) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2168,(R Z6035 u82 82),Z2168,Z2168⟩,⟨Z3018,(R Z6783 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z618,(R (R Z4390 u26 26) u90 90),Z7574,Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5267,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2356,(R Z6194 u82 82),Z2356,Z2356⟩,⟨Z3224,(R (R Z6881 u68 68) u116 116),Z3224,Z3224⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4783,Z7744,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R (R Z5529 u26 26) u90 90),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2541,Z6496,Z2541,Z2541⟩,⟨Z3399,(R Z7065 u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3733,(R Z7221 u82 82),(R u36 Z160 36)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5006 u76 76),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2066,Z5823,Z2066,Z2066⟩,⟨Z2872,(R Z6722 u68 68),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z415 1),(R Z4054 u76 76),(R Z7494 u88 88),(R u1 Z415 1)⟩,⟨Z1382,(R (R Z5164 u78 78) u102 102),Z1382,Z1382⟩,⟨(R u44 Z2191 44),Z6076,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 (R Z3119 u116 116) 124),(R (R Z6805 u68 68) u88 88),(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨Z688,(R Z4478 u102 102),Z7617,Z688⟩,⟨Z1645,Z5298,Z1645,Z1645⟩,⟨Z2377,(R Z6228 u82 82),Z2377,Z2377⟩,⟨(R u127 Z3251 127),(R Z6913 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z938,(R (R Z4822 u26 26) u90 90),Z7772,Z938⟩,⟨(R Z1918 u102 102),(R (R (R Z5558 u26 26) u90 90) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2597 49),Z6544,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3488,Z7107,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,Z7144,(R u65 Z22 65)⟩,⟨Z973,Z4888,Z7822,Z973⟩,⟨Z1942,Z5659,Z1942,Z1942⟩,⟨(R u113 Z2731 113),(R Z6590 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3773,(R Z7282 u82 82),(R Z268 u22 22)⟩,⟨(R Z1179 u88 88),(R Z5046 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2122,(R (R Z5964 u68 68) u82 82),Z2122,Z2122⟩,⟨(R u49 Z2921 49),(R Z6746 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4142 u78 78),(R Z7522 u88 88),(R Z484 u26 26)⟩,⟨Z1465,Z5215,Z1465,Z1465⟩,⟨Z2295,Z6128,Z2295,Z2295⟩,⟨Z3182,(R Z6839 u68 68),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z746 79),Z4658,Z7665,(R u79 Z746 79)⟩,⟨(R Z1762 u100 100),Z5458,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2495,(R Z6354 u88 88),Z2495,Z2495⟩,⟨(R u127 Z3293 127),Z6980,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R Z7170 u116 116),(R u1 Z40 1)⟩,⟨Z990,(R Z4922 u76 76),Z990,Z990⟩,⟨Z2015,Z5740,Z2015,Z2015⟩,⟨(R Z2778 u22 22),Z6639,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u79 Z334 79),Z3848,Z7353,(R u79 Z334 79)⟩,⟨Z1235,(R Z5091 u78 78),Z1235,Z1235⟩,⟨Z2146,(R Z6015 u68 68),Z2146,Z2146⟩,⟨(R (R Z2987 u26 26) u60 60),(R (R Z6763 u68 68) u82 82),(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨(R u79 Z551 79),Z4242,(R Z7546 u88 88),(R u79 Z551 79)⟩,⟨Z1499,Z5242,Z1499,Z1499⟩,⟨Z2343,(R Z6158 u116 116),Z2343,Z2343⟩,⟨Z3212,(R (R Z6860 u68 68) u116 116),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z764 15),(R Z4756 u78 78),Z7716,(R u15 Z764 15)⟩,⟨(R u36 Z1821 36),(R (R Z5513 u26 26) u90 90),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2528 113),(R Z6399 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3342,(R Z7019 u116 116),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3672,(R (R Z7205 u82 82) u88 88),(R u1 Z104 1)⟩,⟨(R u86 Z1051 86),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u36 Z2041 36),(R Z5802 u102 102),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u127 Z2837 127),Z6699,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z379,(R Z3976 u76 76),Z7440,Z379⟩,⟨Z1355,(R (R Z5139 u78 78) u102 102),Z1355,Z1355⟩,⟨Z2172,(R Z6047 u88 88),Z2172,Z2172⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6792 u68 68),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4400 u26 26) u90 90),(R Z7594 u116 116),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5281 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2360,(R Z6202 u82 82),Z2360,Z2360⟩,⟨Z3228,(R Z6887 u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4807,(R Z7751 u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1837 36),(R (R Z5535 u26 26) u90 90),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2545 49),Z6518,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3420,(R Z7085 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3742,(R Z7234 u82 82),(R u1 Z200 1)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R Z5021 u76 76) u102 102),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5840,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2880,(R (R Z6728 u68 68) u116 116),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4067 u26 26) u76 76) u90 90),(R Z7502 u88 88),(R u65 Z440 65)⟩,⟨Z1392,(R Z5174 u78 78),Z1392,Z1392⟩,⟨Z2235,Z6088,Z2235,Z2235⟩,⟨(R u124 (R (R Z3123 u108 108) u116 116) 124),(R (R Z6815 u68 68) u116 116),(R u124 (R (R Z3123 u108 108) u116 116) 124),(R u124 (R (R Z3123 u108 108) u116 116) 124)⟩⟩,⟨⟨Z693,(R Z4518 u102 102),Z7629,Z693⟩,⟨(R Z1657 u88 88),Z5304,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z6239 u88 88),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u127 Z3255 127),(R Z6947 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z948,Z4852,(R Z7779 u116 116),Z948⟩,⟨Z1923,(R (R Z5563 u26 26) u90 90),Z1923,Z1923⟩,⟨(R u113 Z2632 113),Z6554,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3495,Z7111,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3557,Z7151,(R u65 Z26 65)⟩,⟨Z978,Z4893,(R Z7831 u116 116),Z978⟩,⟨Z1946,Z5702,Z1946,Z1946⟩,⟨(R u113 Z2739 113),Z6604,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3813,(R (R Z7291 u82 82) u116 116),(R u86 Z276 86)⟩,⟨Z1188,(R Z5053 u76 76),Z1188,Z1188⟩,⟨Z2134,(R Z5978 u68 68),Z2134,Z2134⟩,⟨(R u49 Z2932 49),(R (R (R Z6750 u68 68) u82 82) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4174 u78 78),(R (R Z7528 u88 88) u116 116),(R (R Z509 u76 76) u90 90)⟩,⟨Z1479,Z5221,Z1479,Z1479⟩,⟨Z2318,Z6134,Z2318,Z2318⟩,⟨Z3195,(R Z6844 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z750 79),Z4698,Z7689,(R u79 Z750 79)⟩,⟨(R u36 Z1773 36),(R Z5476 u102 102),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2504,(R Z6363 u88 88),Z2504,Z2504⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z6989 u116 116),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R Z7176 u82 82),(R u1 Z44 1)⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R Z4929 u76 76),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2029,Z5747,Z2029,Z2029⟩,⟨(R u86 Z2788 86),Z6647,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u79 Z343 79),Z3866,(R Z7385 u116 116),(R u79 Z343 79)⟩,⟨(R Z1259 u26 26),(R (R (R Z5102 u26 26) u78 78) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2150 44),(R (R Z6020 u68 68) u116 116),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z2991 u26 26) u60 60),(R Z6769 u68 68),(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨(R Z562 u76 76),Z4326,(R (R Z7554 u88 88) u116 116),(R Z562 u76 76)⟩,⟨Z1510,Z5250,Z1510,Z1510⟩,⟨Z2348,Z6164,Z2348,Z2348⟩,⟨Z3216,(R Z6865 u68 68),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4770 u26 26) u90 90),(R Z7730 u116 116),(R u15 Z768 15)⟩,⟨(R u36 Z1825 36),(R (R Z5518 u26 26) u90 90),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2532 113),Z6412,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3372,(R Z7034 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3682,(R (R Z7211 u82 82) u88 88),(R u65 Z128 65)⟩,⟨(R u86 Z1058 86),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2045,(R Z5807 u102 102),Z2045,Z2045⟩,⟨(R u127 Z2847 127),(R Z6706 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R (R Z3995 u26 26) u90 90),(R Z7458 u116 116),(R (R Z402 u68 68) u88 88)⟩,⟨Z1364,(R Z5144 u78 78),Z1364,Z1364⟩,⟨Z2182,Z6062,Z2182,Z2182⟩,⟨(R u127 Z3056 127),(R (R Z6796 u68 68) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4418 u26 26) u90 90),Z7605,(R u79 Z658 79)⟩,⟨Z1606,Z5288,Z1606,Z1606⟩,⟨Z2364,(R Z6210 u82 82),Z2364,Z2364⟩,⟨(R u63 Z3235 63),Z6893,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z4813 u26 26) u90 90),(R Z7756 u116 116),(R Z888 u26 26)⟩,⟨Z1885,(R (R Z5539 u26 26) u90 90),Z1885,Z1885⟩,⟨(R u49 Z2549 49),Z6531,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3454,(R Z7091 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3749,(R Z7248 u82 82),(R u65 Z221 65)⟩,⟨Z1135,(R (R Z5025 u76 76) u102 102),Z1135,Z1135⟩,⟨Z2083,Z5849,Z2083,Z2083⟩,⟨Z2885,(R Z6733 u68 68),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z449 65),(R Z4092 u76 76),(R Z7508 u88 88),(R u65 Z449 65)⟩,⟨Z1400,(R Z5179 u78 78),Z1400,Z1400⟩,⟨(R Z2240 u108 108),Z6096,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3140 63),(R Z6822 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z697,Z4542,Z7639,Z697⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5418 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2400 u78 78) u102 102),Z6280,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨(R u127 Z3259 127),(R Z6951 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z953,Z4858,(R Z7795 u116 116),Z953⟩,⟨Z1930,(R (R Z5569 u26 26) u90 90),Z1930,Z1930⟩,⟨(R u113 Z2636 113),(R Z6558 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3501,Z7116,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3519,Z7130,(R u1 Z8 1)⟩,⟨Z965,(R Z4873 u102 102),Z7806,Z965⟩,⟨Z1935,(R (R Z5577 u26 26) u90 90),Z1935,Z1935⟩,⟨(R Z2669 u60 60),Z6566,(R Z2669 u60 60),(R Z2669 u60 60)⟩⟩,⟨⟨(R u65 Z238 65),Z3761,(R (R Z7262 u82 82) u116 116),(R u65 Z238 65)⟩,⟨Z1153,(R Z5033 u76 76),Z1153,Z1153⟩,⟨Z2107,Z5915,Z2107,Z2107⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z6738 u68 68),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨Z460,(R Z4108 u76 76),(R Z7513 u88 88),Z460⟩,⟨(R u124 Z1427 124),(R Z5187 u78 78),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z6104 u82 82),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u127 Z3162 127),(R Z6831 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4610 u102 102),Z7645,(R u15 Z735 15)⟩,⟨Z1712,(R (R Z5426 u26 26) u90 90),Z1712,Z1712⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6312,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3267 63),Z6964,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,Z7159,(R u65 Z31 65)⟩,⟨Z983,(R (R Z4910 u76 76) u78 78),(R Z7849 u116 116),Z983⟩,⟨Z2002,(R Z5722 u102 102),Z2002,Z2002⟩,⟨Z2753,(R Z6618 u116 116),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z308 15),Z3827,(R Z7309 u88 88),(R u15 Z308 15)⟩,⟨Z1199,(R Z5065 u78 78),Z1199,Z1199⟩,⟨(R u44 Z2139 44),(R Z5995 u68 68),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2952 113),(R (R Z6755 u68 68) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4198 u26 26) u90 90),(R (R Z7536 u88 88) u116 116),(R u15 Z517 15)⟩,⟨Z1491,(R (R Z5227 u26 26) u90 90),Z1491,Z1491⟩,⟨Z2329,Z6143,Z2329,Z2329⟩,⟨Z3200,(R Z6849 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4737 u26 26) u76 76) u90 90),Z7698,(R u79 Z757 79)⟩,⟨(R Z1812 u100 100),Z5496,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2514 49),(R Z6375 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3320,(R Z6998 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3641,(R Z7186 u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1037,(R Z4934 u76 76),Z1037,Z1037⟩,⟨Z2034,(R Z5791 u102 102),Z2034,Z2034⟩,⟨(R Z2800 u102 102),(R Z6662 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z366,Z3877,(R Z7403 u88 88),Z366⟩,⟨(R Z1282 u90 90),(R (R (R Z5108 u26 26) u78 78) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2155,Z6030,Z2155,Z2155⟩,⟨(R u124 Z3003 124),(R Z6777 u68 68),(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4374 u26 26) u90 90),(R (R Z7564 u88 88) u116 116),(R u44 Z581 44)⟩,⟨(R u86 Z1541 86),Z5263,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2353,(R (R Z6179 u82 82) u88 88),Z2353,Z2353⟩,⟨Z3221,(R (R Z6878 u68 68) u116 116),Z3221,Z3221⟩⟩,⟨⟨Z811,Z4779,Z7739,Z811⟩,⟨(R u36 Z1830 36),(R (R Z5525 u26 26) u90 90),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2537 113),Z6464,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3392,(R Z7047 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z152,Z3703,(R Z7218 u82 82),Z152⟩,⟨(R u86 Z1111 86),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2050,(R Z5815 u102 102),Z2050,Z2050⟩,⟨Z2859,(R (R Z6717 u68 68) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z408 1),Z4038,(R Z7489 u88 88),(R u1 Z408 1)⟩,⟨Z1375,(R (R Z5160 u78 78) u102 102),Z1375,Z1375⟩,⟨Z2187,Z6071,Z2187,Z2187⟩,⟨(R u124 Z3101 124),(R (R Z6802 u68 68) u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z678,Z4454,Z7612,Z678⟩,⟨Z1630,Z5294,Z1630,Z1630⟩,⟨Z2369,(R (R Z6222 u82 82) u116 116),Z2369,Z2369⟩,⟨(R u127 Z3248 127),(R (R Z6903 u82 82) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z935,(R (R Z4819 u26 26) u90 90),Z7765,Z935⟩,⟨Z1897,(R (R (R Z5554 u26 26) u90 90) u102 102),Z1897,Z1897⟩,⟨(R u113 Z2575 113),Z6540,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3463,Z7099,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,Z7135,(R u65 Z19 65)⟩,⟨Z970,Z4883,(R Z7816 u116 116),Z970⟩,⟨Z1939,(R (R Z5585 u26 26) u90 90),Z1939,Z1939⟩,⟨(R u49 Z2713 49),Z6579,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z256,Z3765,(R Z7274 u82 82),Z256⟩,⟨Z1168,(R Z5039 u76 76),Z1168,Z1168⟩,⟨Z2113,(R Z5959 u68 68),Z2113,Z2113⟩,⟨Z2912,(R Z6742 u68 68),Z2912,Z2912⟩⟩,⟨⟨Z481,(R Z4122 u78 78),(R (R Z7519 u88 88) u116 116),Z481⟩,⟨Z1447,Z5211,Z1447,Z1447⟩,⟨(R u44 Z2255 44),(R Z6116 u88 88),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3166 127),(R (R Z6836 u68 68) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4638,Z7650,(R u79 Z743 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5445 u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2454,Z6346,Z2454,Z2454⟩,⟨(R u63 Z3274 63),Z6974,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R Z7167 u116 116),(R u1 Z36 1)⟩,⟨Z987,(R (R Z4916 u76 76) u78 78),Z987,Z987⟩,⟨Z2009,Z5734,Z2009,Z2009⟩,⟨(R Z2775 u22 22),Z6627,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u15 Z320 15),Z3832,Z7322,(R u15 Z320 15)⟩,⟨(R Z1203 u22 22),(R Z5069 u78 78),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2143,(R Z6003 u68 68),Z2143,Z2143⟩,⟨(R u113 Z2958 113),(R (R Z6760 u68 68) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4218 u102 102),(R (R Z7543 u88 88) u116 116),(R u15 Z530 15)⟩,⟨Z1495,(R (R Z5231 u26 26) u90 90),Z1495,Z1495⟩,⟨Z2339,Z6154,Z2339,Z2339⟩,⟨Z3208,(R Z6854 u68 68),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z761 15),(R Z4748 u76 76),Z7710,(R u15 Z761 15)⟩,⟨Z1817,(R (R Z5509 u26 26) u90 90),Z1817,Z1817⟩,⟨(R u113 Z2525 113),(R Z6388 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3326,Z7012,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,(R (R Z7202 u82 82) u88 88),(R u1 Z92 1)⟩,⟨(R Z1046 u22 22),(R Z4960 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2038,(R Z5797 u102 102),Z2038,Z2038⟩,⟨(R u63 Z2815 63),(R Z6690 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z376,Z3881,Z7412,Z376⟩,⟨Z1287,(R (R (R Z5112 u26 26) u78 78) u90 90),Z1287,Z1287⟩,⟨Z2169,Z6042,Z2169,Z2169⟩,⟨(R u63 Z3031 63),(R Z6784 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4393 u26 26) u90 90),Z7588,(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5277 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2357,(R Z6195 u82 82),Z2357,Z2357⟩,⟨Z3225,(R (R Z6882 u68 68) u116 116),Z3225,Z3225⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4799 u26 26) u90 90),(R Z7745 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1834 36),(R (R Z5531 u26 26) u90 90),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2542 49),Z6502,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,(R Z7068 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3735,(R (R Z7224 u82 82) u116 116),(R u36 Z161 36)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z5008 u76 76),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2076,Z5824,Z2076,Z2076⟩,⟨Z2875,(R Z6723 u68 68),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z426 1),(R Z4064 u76 76),(R Z7497 u88 88),(R u1 Z426 1)⟩,⟨Z1388,(R Z5165 u78 78),Z1388,Z1388⟩,⟨(R u44 Z2197 44),Z6078,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 (R Z3120 u108 108) 124),(R Z6810 u68 68),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨Z689,Z4482,(R Z7620 u116 116),Z689⟩,⟨(R Z1653 u88 88),Z5299,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2380,(R Z6230 u82 82),Z2380,Z2380⟩,⟨(R u127 Z3252 127),(R (R Z6914 u82 82) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z939,(R (R Z4823 u26 26) u90 90),(R Z7773 u116 116),Z939⟩,⟨(R Z1919 u102 102),(R (R Z5559 u26 26) u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2598 49),Z6546,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3489,Z7108,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,Z7148,(R u65 Z23 65)⟩,⟨Z974,Z4889,(R Z7827 u116 116),Z974⟩,⟨Z1943,Z5660,Z1943,Z1943⟩,⟨(R u113 Z2732 113),(R Z6591 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3774,(R (R Z7287 u82 82) u116 116),(R Z270 u22 22)⟩,⟨(R Z1180 u88 88),(R Z5047 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2130,(R Z5968 u68 68),Z2130,Z2130⟩,⟨(R u49 Z2927 49),(R Z6747 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4146 u78 78),(R Z7523 u88 88),(R Z485 u26 26)⟩,⟨Z1470,Z5216,Z1470,Z1470⟩,⟨Z2300,Z6130,Z2300,Z2300⟩,⟨Z3186,(R Z6840 u68 68),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z747 79),Z4662,Z7671,(R u79 Z747 79)⟩,⟨(R Z1763 u102 102),Z5460,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2501 u108 108),(R Z6355 u88 88),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3294 127),Z6981,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,(R Z7171 u116 116),(R u1 Z41 1)⟩,⟨Z995,(R (R (R Z4923 u26 26) u76 76) u90 90),Z995,Z995⟩,⟨Z2024,Z5742,Z2024,Z2024⟩,⟨(R Z2779 u22 22),Z6640,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u79 Z335 79),Z3849,(R Z7359 u116 116),(R u79 Z335 79)⟩,⟨Z1247,(R (R Z5093 u78 78) u102 102),Z1247,Z1247⟩,⟨(R u44 Z2147 44),(R Z6016 u68 68),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R (R Z2988 u26 26) u60 60),(R (R Z6765 u68 68) u88 88),(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4313 u26 26) u90 90),(R Z7548 u88 88),(R u79 Z555 79)⟩,⟨Z1500,Z5244,Z1500,Z1500⟩,⟨Z2344,(R Z6159 u116 116),Z2344,Z2344⟩,⟨Z3213,(R Z6861 u68 68),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z765 15),(R Z4757 u78 78),(R Z7727 u116 116),(R u15 Z765 15)⟩,⟨(R u36 Z1822 36),(R (R Z5514 u26 26) u90 90),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2529 113),(R Z6400 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3343,(R Z7024 u116 116),Z3343,Z3343⟩⟩⟩,⟨⟨⟨Z113,Z3675,(R (R Z7206 u82 82) u88 88),Z113⟩,⟨(R u86 Z1052 86),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u36 Z2042 36),(R Z5803 u102 102),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u127 Z2840 127),Z6700,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z383,(R Z3978 u78 78),Z7443,Z383⟩,⟨Z1356,(R Z5141 u78 78),Z1356,Z1356⟩,⟨Z2179,Z6050,Z2179,Z2179⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z6793 u68 68) u88 88),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4402 u26 26) u90 90),Z7599,(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5282 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2361,(R Z6203 u82 82),Z2361,Z2361⟩,⟨Z3229,Z6888,Z3229,Z3229⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z4809,Z7752,(R (R Z885 u22 22) u26 26)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R (R Z5536 u26 26) u90 90),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u49 Z2546 49),Z6519,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3434,(R Z7086 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3745,(R (R Z7235 u82 82) u116 116),(R u1 Z201 1)⟩,⟨Z1129,(R (R Z5022 u76 76) u102 102),Z1129,Z1129⟩,⟨(R Z2080 u102 102),Z5843,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2882,(R Z6729 u68 68),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z441 65),(R Z4078 u76 76),(R Z7503 u88 88),(R u65 Z441 65)⟩,⟨Z1393,(R Z5175 u78 78),Z1393,Z1393⟩,⟨(R Z2236 u108 108),(R Z6090 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3124,(R Z6817 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z694,(R Z4520 u102 102),(R Z7631 u116 116),Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5306,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2397 u78 78),Z6246,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨(R u127 Z3256 127),(R Z6948 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z949,Z4853,(R Z7784 u116 116),Z949⟩,⟨Z1926,(R (R Z5566 u26 26) u90 90),Z1926,Z1926⟩,⟨(R u113 Z2633 113),Z6555,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3496,Z7112,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3559,Z7154,(R u65 Z27 65)⟩,⟨Z979,Z4894,Z7832,Z979⟩,⟨Z1948,(R Z5718 u102 102),Z1948,Z1948⟩,⟨(R u113 Z2743 113),Z6607,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3814,(R Z7292 u82 82),(R u86 Z285 86)⟩,⟨Z1189,(R Z5058 u78 78),Z1189,Z1189⟩,⟨Z2135,(R Z5990 u68 68),Z2135,Z2135⟩,⟨(R u113 Z2940 113),(R (R Z6751 u68 68) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4178 u78 78),(R Z7529 u88 88),(R (R Z510 u78 78) u90 90)⟩,⟨Z1480,(R (R Z5222 u26 26) u90 90),Z1480,Z1480⟩,⟨Z2319,Z6135,Z2319,Z2319⟩,⟨Z3196,(R (R Z6845 u68 68) u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z751 79),Z4710,Z7690,(R u79 Z751 79)⟩,⟨(R u36 Z1774 36),(R Z5477 u102 102),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R Z2505 u108 108),(R Z6364 u88 88),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3298 127),Z6990,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R Z7177 u82 82),(R u1 Z45 1)⟩,⟨(R (R (R Z1020 u68 68) u82 82) u116 116),(R Z4930 u76 76),(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨Z2030,Z5749,Z2030,Z2030⟩,⟨Z2790,Z6648,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z346 79),Z3868,(R Z7392 u116 116),(R u79 Z346 79)⟩,⟨(R Z1260 u26 26),(R (R (R Z5103 u26 26) u78 78) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2151 44),(R Z6023 u68 68),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z2992 124),(R Z6770 u68 68),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u44 Z569 44),Z4327,(R Z7556 u88 88),(R u44 Z569 44)⟩,⟨Z1516,Z5254,Z1516,Z1516⟩,⟨Z2349,Z6166,Z2349,Z2349⟩,⟨Z3217,(R (R Z6866 u68 68) u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z792 79),Z4773,Z7733,(R u79 Z792 79)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R (R Z5520 u26 26) u90 90),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2533 113),Z6414,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3375,(R Z7035 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3686,(R (R (R Z7212 u82 82) u88 88) u116 116),(R u65 Z129 65)⟩,⟨(R u86 Z1059 86),(R (R (R Z4972 u26 26) u76 76) u90 90),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2046,(R Z5808 u102 102),Z2046,Z2046⟩,⟨(R u127 Z2849 127),(R Z6707 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4006,(R Z7465 u116 116),(R Z403 u88 88)⟩,⟨Z1366,(R Z5145 u78 78),Z1366,Z1366⟩,⟨(R Z2183 u108 108),Z6063,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3057 127),(R (R Z6797 u68 68) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4426,Z7606,(R u79 Z659 79)⟩,⟨Z1617,Z5289,Z1617,Z1617⟩,⟨Z2365,(R Z6211 u82 82),Z2365,Z2365⟩,⟨(R u63 Z3237 63),Z6897,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z4814 u26 26) u90 90),Z7757,(R (R Z889 u22 22) u26 26)⟩,⟨Z1892,(R (R Z5541 u26 26) u90 90),Z1892,Z1892⟩,⟨(R u49 Z2550 49),Z6534,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3456,(R (R Z7092 u88 88) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3756,(R Z7249 u82 82),(R u65 Z225 65)⟩,⟨Z1136,(R (R Z5026 u76 76) u102 102),Z1136,Z1136⟩,⟨Z2095,Z5853,Z2095,Z2095⟩,⟨Z2888,(R (R Z6734 u68 68) u88 88),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z450 65),(R Z4096 u76 76),(R (R Z7509 u88 88) u116 116),(R u65 Z450 65)⟩,⟨Z1402,(R Z5180 u78 78),Z1402,Z1402⟩,⟨Z2241,Z6098,Z2241,Z2241⟩,⟨(R u127 Z3151 127),(R Z6825 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4550,(R Z7640 u116 116),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5419 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6295 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),(R Z6952 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z960,(R Z4868 u102 102),Z7799,Z960⟩,⟨Z1931,(R (R Z5571 u26 26) u90 90),Z1931,Z1931⟩,⟨(R Z2645 u116 116),(R Z6559 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3505,Z7124,Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30313 ok30313)
