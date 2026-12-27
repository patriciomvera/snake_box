import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s26067 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131954482479156) (lf 57349) (lf 57349)) (node (lf 127554691580068) (lf 1135039055815114798) (lf 127554691580068) (lf 127554691580068)) (node (lf 133604958691475) (lf 1099000918718709842) (lf 133604958691475) (lf 133604958691475)) (node (lf 136905641320661) (lf 936846586276347954) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 2885787659) (lf 774704900767711256) (lf 2885787659) (lf 2885787659)) (node (lf 3557187605) (lf 74773166129160) (lf 3557187605) (lf 3557187605)) (node (lf 9224371956933029609626) (lf 909801898767892488) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664395965) (lf 990906274479308880) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 117108525670533) (lf 1008922871206674456) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564855) (lf 7248535564) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 1044949469739221004) (lf 1876163) (lf 1876163)) (lf 3162411)) (node (node (lf 1826959) (lf 927833887450136616) (lf 1826959) (lf 1826959)) (node (lf 7315529797) (lf 122606955888682) (lf 7315529797) (lf 7315529797)) (node (lf 7181262891) (lf 7674647265562168016932) (lf 7181262891) (lf 7181262891)) (lf 3375481))) (node (node (node (lf 1597587) (lf 9297861653864642740240) (lf 1597587) (lf 1597587)) (node (lf 3020251149) (lf 963883575726948404) (lf 3020251149) (lf 3020251149)) (node (lf 51132995510293) (lf 909801896485683208) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130803) (lf 127555966173288) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154239495) (lf 1080956277062172696) (lf 3154239495) (lf 3154239495)) (node (lf 855784546461073558) (lf 909832137216704520) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709890978005) (lf 936830091722391564) (lf 123709890978005) (lf 123709890978005)) (lf 2023663)) (node (node (lf 1677910037) (lf 9150359765465805717532) (lf 1677910037) (lf 1677910037)) (node (lf 98531217785703672605851654) (lf 1004418175557320724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 8560027921910960783380) (lf 7047258149) (lf 7047258149)) (lf 3342663)) (node (node (lf 88255274414894044227608610) (lf 1008900880973807660) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 131405666967755) (lf 108864469516356) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194343) (lf 891802893421166628) (lf 16175194343) (lf 16175194343)) (lf 774708755769425936))) (node (node (node (lf 90169886703749) (lf 8855211853688846254096) (lf 90169886703749) (lf 90169886703749)) (node (lf 3154468903) (lf 1117024657037197364) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 738665110243147784) (lf 1761367) (lf 1761367)) (node (lf 141303956283625) (lf 1044949469739221060) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 87970662170760) (lf 100059182383128) (lf 87970662170760) (lf 87970662170760)) (node (lf 991285) (lf 90166329114636) (lf 991285) (lf 991285)) (node (lf 794719) (lf 1044926379994693644) (lf 794719) (lf 794719)) (lf 3219847)) (node (node (lf 8043618171440365453450) (lf 774711499716657192) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729796874309) (lf 1004411579561197604) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 936830091722784788) (lf 16040927463) (lf 16040927463)) (lf 3424599)) (node (node (lf 88859811120682653817520134) (lf 1116987273641525292) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62127843434513) (lf 127550328922180) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541456) (lf 936839987327434790) (lf 140753663541456) (lf 140753663541456)) (lf 136352529055768))) (node (node (node (lf 7305658333200028598407) (lf 1116971880478572560) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11216124825265393434640) (lf 8043744299713359953998) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 15034138836) (lf 103363220373512) (lf 15034138836) (lf 15034138836)) (node (lf 16846250203) (lf 936857581392625734) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013756563) (lf 138546787024920) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 108858027065356) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890896033) (lf 127550328700940) (lf 123709890896033) (lf 123709890896033)) (lf 3424537)) (node (node (lf 990895282853224596) (lf 1116985074618056744) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 129207314768011) (lf 122606687125542) (lf 129207314768011) (lf 129207314768011)) (node (lf 136905372803303) (lf 990873289130475540) (lf 136905372803303) (lf 136905372803303)) (lf 3178857)) (node (node (lf 7046766631) (lf 123151745187886) (lf 7046766631) (lf 7046766631)) (node (lf 1080987069898670224) (lf 108864469827654) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16846315731) (lf 1098971775351947306) (lf 16846315731) (lf 16846315731)) (lf 1008900885470511148)))) (node (node (node (node (lf 1106053) (lf 1008926169741606947) (lf 1106053) (lf 1106053)) (node (lf 32438747488267) (lf 1008906378532012084) (lf 32438747488267) (lf 32438747488267)) (node (lf 8043744303020015894674) (lf 127556167499880) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641205973) (lf 9003056040948131495986) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11476885643) (lf 1080949679992307736) (lf 11476885643) (lf 11476885643)) (node (lf 64324987412501) (lf 860277697908342792) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725987057755) (lf 9002947931467330224136) (lf 68725987057755) (lf 68725987057755)) (node (lf 1139548161054572732) (lf 990907373990936658) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 116558232961156) (lf 981902372551442456) (lf 116558232961156) (lf 116558232961156)) (node (lf 680003) (lf 134155384815628) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 1098993765584617484) (lf 1892547) (lf 1892547)) (lf 3162419)) (node (node (lf 15100813457) (lf 8265069178910537269288) (lf 15100813457) (lf 15100813457)) (node (lf 7315529741) (lf 97862910771250) (lf 7315529741) (lf 7315529741)) (node (lf 16846250155) (lf 1098981674178215972) (lf 16846250155) (lf 16846250155)) (lf 3375485))) (node (node (node (lf 1409359877) (lf 6715371526736136437776) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964941) (lf 1117005965339246644) (lf 59926403964941) (lf 59926403964941)) (node (lf 12544308438262509764628) (lf 1044909887320064008) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577880279) (lf 990900775847247940) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956871) (lf 94561490010136) (lf 9731956871) (lf 9731956871)) (node (lf 9076653868811560468630) (lf 1004418174752014344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733455517) (lf 1098959680723648524) (lf 121510733455517) (lf 121510733455517)) (lf 1958079)) (node (node (lf 3959660571) (lf 1080949679992455196) (lf 3959660571) (lf 3959660571)) (node (lf 118211393151111) (lf 1098983322371915796) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852564549) (lf 765693305077186580) (lf 7852564549) (lf 7852564549)) (lf 3391821)) (node (node (lf 95119098552453) (lf 94562832252972) (lf 95119098552453) (lf 95119098552453)) (node (lf 131405532717255) (lf 111057050353732) (lf 131405532717255) (lf 131405532717255)) (node (lf 1080995317913796814) (lf 909817291930681380) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 107213658325016))) (node (node (node (lf 2617319431) (lf 819734300642885648) (lf 2617319431) (lf 2617319431)) (node (lf 385069) (lf 1008906378532159542) (lf 385069) (lf 385069)) (node (lf 16577650899) (lf 8560027915313891016712) (lf 16577650899) (lf 16577650899)) (node (lf 1153058410315284712) (lf 115455969345604) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 936836693155233928) (lf 119852807602200) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 991273) (lf 122606686879756) (lf 991273) (lf 991273)) (node (lf 1843423) (lf 97861098684428) (lf 1843423) (lf 1843423)) (lf 3211529)) (node (node (lf 1279072873654468620) (lf 8043555127638289121320) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12101424440460528091144) (lf 1004423674189283364) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040911047) (lf 81371108769812) (lf 16040911047) (lf 16040911047)) (lf 3318163)) (node (node (lf 1035927981128999074) (lf 8855392013067104190508) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 7584096337) (lf 14966161476) (lf 7584096337) (lf 7584096337)) (node (lf 7986913395) (lf 8117459196424061763622) (lf 7986913395) (lf 7986913395)) (lf 819747502097350696))) (node (node (node (lf 79791760605864921497911300) (lf 8855274904083629555728) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 92487031301390908245950482) (lf 8855419056655101018196) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16644833492) (lf 909801896486141960) (lf 16644833492) (lf 16644833492)) (node (lf 2072701) (lf 9003002008747719229510) (lf 2072701) (lf 2072701))) (node (node (lf 1220629) (lf 1008906378532012056) (lf 1220629) (lf 1220629)) (node (lf 9224227824150619963546) (lf 122609103093772) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843877) (lf 990900775847247884) (lf 843877) (lf 843877)) (lf 3359007)) (node (node (lf 1319063) (lf 927833887449972776) (lf 1319063) (lf 1319063)) (node (lf 1053962173196812426) (lf 1004423674323501094) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132506789388457) (lf 1098959680724369428) (lf 132506789388457) (lf 132506789388457)) (lf 3178861)) (node (node (lf 2751766537) (lf 1080963973643681838) (lf 2751766537) (lf 2751766537)) (node (lf 63227757764691) (lf 1099000917913403462) (lf 63227757764691) (lf 63227757764691)) (node (lf 2007157) (lf 1098981675117740082) (lf 2007157) (lf 2007157)) (lf 1116987276527599660)))) (node (node (node (node (lf 1597573) (lf 79167924404240) (lf 1597573) (lf 1597573)) (node (lf 129205167038635) (lf 954865381221548084) (lf 129205167038635) (lf 129205167038635)) (node (lf 1744981) (lf 134153237332076) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863572) (lf 114361826410564) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1946263563) (lf 92362466721816) (lf 1946263563) (lf 1946263563)) (node (lf 64324987297813) (lf 860285394489851912) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241869853) (lf 1044909887589253128) (lf 6241869853) (lf 6241869853)) (node (lf 2105591) (lf 9003056064037875679324) (lf 2105591) (lf 2105591))) (node (node (lf 3691192343) (lf 1117015860944044056) (lf 3691192343) (lf 3691192343)) (node (lf 5704851525) (lf 122608164175892) (lf 5704851525) (lf 5704851525)) (node (lf 1925283) (lf 1099005860212703244) (lf 1925283) (lf 1925283)) (lf 3547567)) (node (node (lf 352291) (lf 8855446054063609479208) (lf 352291) (lf 352291)) (node (lf 7315628045) (lf 1044940128856637490) (lf 7315628045) (lf 7315628045)) (node (lf 8389501035) (lf 945846087204765732) (lf 8389501035) (lf 8389501035)) (lf 3539325))) (node (node (node (lf 2483134469) (lf 8855193839290336739344) (lf 2483134469) (lf 2483134469)) (node (lf 59926403915789) (lf 1117010363385823284) (lf 59926403915789) (lf 59926403915789)) (node (lf 134705007206611) (lf 666607516205088776) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577650871) (lf 936859778536783940) (lf 16577650871) (lf 16577650871))) (node (node (lf 927820697673220230) (lf 954857684640038936) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8120623157) (lf 74774039224328) (lf 8120623157) (lf 8120623157)) (node (lf 139103322218653) (lf 90164517175308) (lf 139103322218653) (lf 139103322218653)) (lf 17249050865)) (node (node (lf 10537361547) (lf 1116978477548339228) (lf 10537361547) (lf 10537361547)) (node (lf 1035945575395639430) (lf 860285396368900132) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241445) (lf 7674647256766074994708) (lf 15638241445) (lf 15638241445)) (lf 3539279)) (node (node (lf 8412490009117514285188) (lf 1116987273641361452) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8781650092016033906830) (lf 122609505796164) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194641) (lf 8117513238520078680100) (lf 7584194641) (lf 7584194641)) (lf 13086654488))) (node (node (node (lf 10134560903) (lf 981863889644142608) (lf 10134560903) (lf 10134560903)) (node (lf 385041) (lf 9150666024534118629430) (lf 385041) (lf 385041)) (node (lf 16577650839) (lf 7305658325498614562824) (lf 16577650839) (lf 16577650839)) (node (lf 8255266875) (lf 1098999263142838340) (lf 8255266875) (lf 8255266875))) (node (node (lf 5570207763) (lf 138546786975768) (lf 5570207763) (lf 5570207763)) (node (lf 67623924949035) (lf 122607492284428) (lf 67623924949035) (lf 67623924949035)) (node (lf 1843297) (lf 111063291478028) (lf 1843297) (lf 1843297)) (lf 3178765)) (node (node (lf 103914654638229) (lf 9297933724652820332584) (lf 103914654638229) (lf 103914654638229)) (node (lf 6107553867) (lf 122606553235492) (lf 6107553867) (lf 6107553867)) (node (lf 15503777959) (lf 9002902902068126203924) (lf 15503777959) (lf 15503777959)) (lf 3473761)) (node (node (lf 1384489) (lf 8855446056262632734764) (lf 1384489) (lf 1384489)) (node (lf 132506252353743) (lf 909835989198389318) (lf 132506252353743) (lf 132506252353743)) (node (lf 8255332403) (lf 1098969576329019430) (lf 8255332403) (lf 8255332403)) (lf 819749701120606252))) (node (node (node (lf 92918464454789) (lf 8265105194513416765456) (lf 92918464454789) (lf 92918464454789)) (node (lf 133602945163411) (lf 8855446079352376918102) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439179) (lf 1044909887320522760) (lf 121510733439179) (lf 121510733439179)) (node (lf 1711436586065690716) (lf 936859780415881290) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 46732801155093) (lf 981886979388424216) (lf 46732801155093) (lf 46732801155093)) (node (lf 139100906021021) (lf 122609640030220) (lf 139100906021021) (lf 139100906021021)) (node (lf 942183) (lf 936859778536783884) (lf 942183) (lf 942183)) (lf 3195173)) (node (node (lf 1269911) (lf 1008898681950601256) (lf 1269911) (lf 1269911)) (node (lf 5436432397) (lf 122606687453222) (lf 5436432397) (lf 5436432397)) (node (lf 9150666052579048063144) (lf 7674593222366639472676) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3457393)) (node (node (lf 860201) (lf 1008919572671741998) (lf 860201) (lf 860201)) (node (lf 102157552558725185994768402) (lf 122609103372362) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727329169461) (lf 945853783786160178) (lf 68727329169461) (lf 68727329169461)) (lf 107214597963828)))) (node (node (node (node (lf 1597575) (lf 1080943082922508304) (lf 1597575) (lf 1597575)) (node (lf 8633913990596238000266) (lf 119852807815220) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327135158341) (lf 738665108095467528) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 1044943977818423366) (lf 2023543) (lf 2023543))) (node (node (lf 3020136461) (lf 927833887449874456) (lf 3020136461) (lf 3020136461)) (node (lf 7986405415) (lf 74773166587912) (lf 7986405415) (lf 7986405415)) (node (lf 6510321693) (lf 103364025286668) (lf 6510321693) (lf 6510321693)) (lf 2056439)) (node (node (lf 12282159239) (lf 774704901304713244) (lf 12282159239) (lf 12282159239)) (node (lf 56630687899719) (lf 891817739512496148) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876069) (lf 738671707312914452) (lf 1876069) (lf 1876069)) (lf 3293509)) (node (node (lf 1400995) (lf 837764092583591980) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929465414) (lf 12819333188) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 1098968476817063972) (lf 1957999) (lf 1957999)) (lf 3506559))) (node (node (node (lf 4630814725) (lf 774698305577123856) (lf 4630814725) (lf 4630814725)) (node (lf 11611226276) (lf 1135026961187029044) (lf 11611226276) (lf 11611226276)) (node (lf 14832803989) (lf 666607518889443336) (lf 14832803989) (lf 14832803989)) (node (lf 1693419988264583272) (lf 111057922768964) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5435957257) (lf 1080958476085461016) (lf 5435957257) (lf 5435957257)) (node (lf 3691323417) (lf 105013292728332) (lf 3691323417) (lf 3691323417)) (node (lf 9298167940976811344028) (lf 990882084149297164) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 17248952545)) (node (node (lf 14698111123) (lf 774711497971826728) (lf 14698111123) (lf 14698111123)) (node (lf 40136939708425) (lf 105014366863396) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 103364026007572) (lf 7047274567) (lf 7047274567)) (lf 3293523)) (node (node (lf 30239724216359) (lf 8264961094718503436332) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583965263) (lf 120959097602116) (lf 7583965263) (lf 7583965263)) (node (lf 141303419314385) (lf 1098968476817391652) (lf 141303419314385) (lf 141303419314385)) (lf 117658683621400))) (node (node (node (lf 13355835527) (lf 819734300642934800) (lf 13355835527) (lf 13355835527)) (node (lf 925741) (lf 1008923970718318664) (lf 925741) (lf 925741)) (node (lf 16711868629) (lf 765686710691774472) (lf 16711868629) (lf 16711868629)) (node (lf 16980599003) (lf 7674755370644922777670) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013707411) (lf 116553870114840) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648923) (lf 12818350092) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101305041) (lf 111055641018380) (lf 15101305041) (lf 15101305041)) (lf 3178773)) (node (node (lf 846764701413228692) (lf 954855485616799784) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 99740291233317385788735498) (lf 1004400584578973734) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108807751488355205487820840) (lf 936830093601931284) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3195235)) (node (node (lf 335911) (lf 100059182432302) (lf 335911) (lf 335911)) (node (lf 131956429430990) (lf 945864786217418822) (lf 131956429430990) (lf 131956429430990)) (node (lf 16443662547) (lf 103365502402602) (lf 16443662547) (lf 16443662547)) (lf 927848737165393964))) (node (node (node (lf 92368171745412) (lf 9298140877041540218896) (lf 92368171745412) (lf 92368171745412)) (node (lf 1089971177395601554) (lf 9298239996915272777818) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003407855819) (lf 8560181037701221892104) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067049149) (lf 9003002010946742485066) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 83418980840614172431630340) (lf 136347495497752) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 138551150198940) (lf 127556167467020) (lf 138551150198940) (lf 138551150198940)) (node (lf 106994141370981130044981282) (lf 111057922768908) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326245)) (node (node (lf 1237135) (lf 8855256902879259574312) (lf 1237135) (lf 1237135)) (node (lf 7315628107) (lf 93464864260138) (lf 7315628107) (lf 7315628107)) (node (lf 1117024664621449384) (lf 765702103854563364) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3309941)) (node (node (lf 128104447402149) (lf 1008926169741606958) (lf 128104447402149) (lf 128104447402149)) (node (lf 120410953392339) (lf 115461539594322) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434528969722038816768052) (lf 1098976173398458418) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 116561319460916))))) (node (node (node (node (node (lf 155653) (lf 136347495333923) (lf 155653) (lf 155653)) (node (lf 1044928033423917192) (lf 837769590141796404) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 133605092909203) (lf 120959097733212) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664576213) (lf 9002947954557074407474) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5033271307) (lf 85764994203672) (lf 5033271307) (lf 5033271307)) (node (lf 7852171315) (lf 122604673400840) (lf 7852171315) (lf 7852171315)) (node (lf 9224371956382669815962) (lf 8117504215927661133832) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975708) (lf 1044949470007853136) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85771907383428) (lf 1080980466318344216) (lf 85771907383428) (lf 85771907383428)) (node (lf 565315) (lf 14966161420) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 114356457701388) (lf 1876131) (lf 1876131)) (lf 3195179)) (node (node (lf 8191210140627507527822) (lf 981877083783888936) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5436383245) (lf 1099000916034355242) (lf 5436383245) (lf 5436383245)) (node (lf 16040943819) (lf 8560090981101837107236) (lf 16040943819) (lf 16040943819)) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 6346436645261274316816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315234859) (lf 981897974504865844) (lf 7315234859) (lf 7315234859)) (node (lf 64327672045589) (lf 936823494652559368) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130791) (lf 134153036005484) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301723143) (lf 1116985074618007576) (lf 5301723143) (lf 5301723143)) (node (lf 1107989974220161190) (lf 936853734980976648) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 139103322218715) (lf 945837291111350284) (lf 139103322218715) (lf 139103322218715)) (lf 2023647)) (node (node (lf 1677893641) (lf 85765397004316) (lf 1677893641) (lf 1677893641)) (node (lf 98531217821732469624815622) (lf 105013293449236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852630117) (lf 846767999343181844) (lf 7852630117) (lf 7852630117)) (lf 3424585)) (node (node (lf 88255274378863047984037892) (lf 1080958476085477420) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912858300559) (lf 108858027065412) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194319) (lf 9002902910864219226148) (lf 16175194319) (lf 16175194319)) (lf 79168327147536))) (node (node (node (lf 1105927) (lf 9150359758868735950864) (lf 1105927) (lf 1105927)) (node (lf 3154468879) (lf 1135039055815114804) (lf 3154468879) (lf 3154468879)) (node (lf 12618104422856248672278) (lf 7305649318299359805448) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018101) (lf 114356457701444) (lf 17249018101) (lf 17249018101))) (node (node (lf 936836693155233928) (lf 4832215064) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 3557105689) (lf 122606552645644) (lf 3557105689) (lf 3557105689)) (node (lf 778331) (lf 103365501861900) (lf 778331) (lf 778331)) (lf 3285391)) (node (node (lf 1286173) (lf 7600833269868454576168) (lf 1286173) (lf 1286173)) (node (lf 44535120437257) (lf 945860936114782244) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 945837291111743508) (lf 16577798375) (lf 16577798375)) (lf 3490135)) (node (node (lf 100616656707719) (lf 8043708252224643252268) (lf 100616656707719) (lf 100616656707719)) (node (lf 6510223433) (lf 127558314950724) (lf 6510223433) (lf 6510223433)) (node (lf 1153054011731804368) (lf 990883183661187110) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 774711505823563816))) (node (node (node (lf 1122313) (lf 7822239221555506102288) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 8265123242996786741326) (lf 1466419) (lf 1466419)) (node (lf 136354475983060) (lf 891816089439748104) (lf 136354475983060) (lf 136354475983060)) (node (lf 16846250171) (lf 9002947965552190685254) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161240211) (lf 837769590141796376) (lf 14161240211) (lf 14161240211)) (node (lf 138001260109995) (lf 122608834625548) (lf 138001260109995) (lf 138001260109995)) (node (lf 17248821457) (lf 7248314380) (lf 17248821457) (lf 17248821457)) (lf 3375389)) (node (node (lf 221199) (lf 819747494782468136) (lf 221199) (lf 221199)) (node (lf 1053962173398212802) (lf 1004411579695415334) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132506789404841) (lf 9003001981259928535060) (lf 132506789404841) (lf 132506789404841)) (lf 3211625)) (node (node (lf 335909) (lf 131948911951918) (lf 335909) (lf 335909)) (node (lf 131956429430928) (lf 108858899685446) (lf 131956429430928) (lf 131956429430928)) (node (lf 16846315699) (lf 8117459198623085019178) (lf 16846315699) (lf 16846315699)) (lf 1008913530458210348)))) (node (node (node (node (lf 1138821) (lf 1135026965952036954) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 1080963973643681844) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8929188018558074372242) (lf 127550597431391) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 1098976173398786098) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13624369291) (lf 1116978477548142616) (lf 13624369291) (lf 13624369291)) (node (lf 3557072917) (lf 1004392885984198664) (lf 3557072917) (lf 3557072917)) (node (lf 53332555816989) (lf 945830695786921992) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609204125884) (lf 9003002015344788996178) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 954848892909928580) (lf 1117012562409111576) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1630403) (lf 860277698713649172) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 1044956066809085964) (lf 1892515) (lf 1892515)) (lf 3309875)) (node (node (lf 123156108116112) (lf 8855364989270316662824) (lf 123156108116112) (lf 123156108116112)) (node (lf 7315628101) (lf 122607492431922) (lf 7315628101) (lf 7315628101)) (node (lf 15772246187) (lf 891802890871013412) (lf 15772246187) (lf 15772246187)) (lf 3391869))) (node (node (node (lf 2483101701) (lf 756683907067609104) (lf 2483101701) (lf 2483101701)) (node (lf 3020201997) (lf 1080980466318344244) (lf 3020201997) (lf 3020201997)) (node (lf 14832804051) (lf 74774038544392) (lf 14832804051) (lf 14832804051)) (node (lf 16577880247) (lf 1044943972181000260) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892722831) (lf 819749693805658136) (lf 13892722831) (lf 13892722831)) (node (lf 450613) (lf 990896930509520904) (lf 450613) (lf 450613)) (node (lf 139103053766813) (lf 747687700647411724) (lf 139103053766813) (lf 139103053766813)) (lf 1827007)) (node (node (lf 6107144219) (lf 1116978477548290076) (lf 6107144219) (lf 6107144219)) (node (lf 1035945575865442498) (lf 1099000914557960212) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852564517) (lf 846774596413046804) (lf 7852564517) (lf 7852564517)) (lf 3359055)) (node (node (lf 125905692598437) (lf 954857684640104492) (lf 125905692598437) (lf 125905692598437)) (node (lf 8191291231262545068174) (lf 122609103093828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974385) (lf 8560226089090658467876) (lf 1974385) (lf 1974385)) (lf 94568939094040))) (node (node (node (lf 4764803079) (lf 79169669414928) (lf 4764803079) (lf 4764803079)) (node (lf 3154485265) (lf 1116992771199664182) (lf 3154485265) (lf 3154485265)) (node (lf 14430134423) (lf 738665112927502344) (lf 14430134423) (lf 14430134423)) (node (lf 8389615707) (lf 1098993765584617540) (lf 8389615707) (lf 8389615707))) (node (node (lf 114359947894920) (lf 123151745138712) (lf 114359947894920) (lf 114359947894920)) (node (lf 991257) (lf 105014769303564) (lf 991257) (lf 991257)) (node (lf 1827035) (lf 1044932977064558604) (lf 1827035) (lf 1827035)) (lf 3260681)) (node (node (lf 103914386186389) (lf 8264916056523206393896) (lf 103914386186389) (lf 103914386186389)) (node (lf 12101532530700077023240) (lf 1044940127917113380) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040911015) (lf 1098959680724041748) (lf 16040911015) (lf 16040911015)) (lf 3375457)) (node (node (lf 1035920284480454790) (lf 9150548925446248644652) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6510223377) (lf 134153237332036) (lf 6510223377) (lf 6510223377)) (node (lf 7852679251) (lf 8560199068592405823526) (lf 7852679251) (lf 7852679251)) (lf 94568939110444))) (node (node (node (lf 79791760605869319544422404) (lf 1080943082922901520) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 92487031319405306755432466) (lf 9298167936022699835476) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1794139) (lf 936823494653018120) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 1044943972449714246) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 15944596496403) (lf 1080963973643681816) (lf 15944596496403) (lf 15944596496403)) (node (lf 9224227823600260169882) (lf 114355585286156) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876645) (lf 1044943972181000204) (lf 876645) (lf 876645)) (lf 3490079)) (node (node (lf 1319055) (lf 954855485616848936) (lf 1319055) (lf 1319055)) (node (lf 8634058124478159274122) (lf 1044957720237375526) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835899561) (lf 846768000416923684) (lf 136904835899561) (lf 136904835899561)) (lf 3195245)) (node (node (lf 7046766629) (lf 119852807815214) (lf 7046766629) (lf 7046766629)) (node (lf 63228026216531) (lf 1004423676739420234) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528306159701) (lf 891810587452407858) (lf 66528306159701) (lf 66528306159701)) (lf 1116999921515298860)))) (node (node (node (node (lf 1138823) (lf 79168327057424) (lf 1138823) (lf 1138823)) (node (lf 837764100167843978) (lf 1080966172666970164) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 51132995625029) (lf 134148204101727) (lf 51132995625029) (lf 51132995625029)) (node (lf 1117027414004498644) (lf 127555966140484) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1946296333) (lf 819747494782369816) (lf 1946296333) (lf 1946296333)) (node (lf 1499191) (lf 1004400582565707784) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 9003056017858387312648) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 1098999263142969436) (lf 2105583) (lf 2105583))) (node (node (lf 5838675991) (lf 1117024657037197336) (lf 5838675991) (lf 5838675991)) (node (lf 97926681115941660810297348) (lf 105013293121556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 134148204101644) (lf 1990851) (lf 1990851)) (lf 3178821)) (node (node (lf 417827) (lf 9150666016837537234984) (lf 417827) (lf 417827)) (node (lf 12249124504285802479684) (lf 105015306715186) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 8389533805) (lf 990882084149559332) (lf 8389533805) (lf 8389533805)) (lf 3359103))) (node (node (node (lf 4630618117) (lf 774698303832293392) (lf 4630618117) (lf 4630618117)) (node (lf 103915460059301) (lf 1008926169741606964) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510330785941) (lf 7305577260705321746440) (lf 121510330785941) (lf 121510330785941)) (node (lf 9150697582724241866934) (lf 945866977925742660) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1187857) (lf 963864884028997656) (lf 1187857) (lf 1187857)) (node (lf 450601) (lf 122604674187272) (lf 450601) (lf 450601)) (node (lf 139103053717661) (lf 891802890870751244) (lf 139103053717661) (lf 139103053717661)) (lf 17249050849)) (node (node (lf 12550643867) (lf 8855392004271011168284) (lf 12550643867) (lf 12550643867)) (node (lf 8486466157489704943750) (lf 1004400584444756004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443547813) (lf 8560090972305744085012) (lf 16443547813) (lf 16443547813)) (lf 3162451)) (node (node (lf 1026913085091496068) (lf 1135001672419278892) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1712209) (lf 115461539381316) (lf 1712209) (lf 1712209)) (node (lf 7584161873) (lf 990882085223497764) (lf 7584161873) (lf 7584161873)) (lf 107214597963800))) (node (node (node (lf 11208302727) (lf 1080943082922688528) (lf 11208302727) (lf 11208302727)) (node (lf 925743) (lf 1008919572671742024) (lf 925743) (lf 925743)) (node (lf 118211661586583) (lf 7674593206973476683784) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255135803) (lf 127550597431364) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570453523) (lf 100059182432280) (lf 5570453523) (lf 5570453523)) (node (lf 1414162721943142426) (lf 12819333132) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1585320401457348688) (lf 120958896275468) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3244301)) (node (node (lf 121506840682645) (lf 92362466770984) (lf 121506840682645) (lf 121506840682645)) (node (lf 7181295691) (lf 1098983323445657636) (lf 7181295691) (lf 7181295691)) (node (lf 9076870068535266164902) (lf 8117477200926966628372) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3514795)) (node (node (lf 2751782949) (lf 9150593961442522431532) (lf 2751782949) (lf 2751782949)) (node (lf 123709085573265) (lf 1004413780866187334) (lf 123709085573265) (lf 123709085573265)) (node (lf 7718199347) (lf 846774597889441834) (lf 7718199347) (lf 7718199347)) (lf 94568939323436))) (node (node (node (lf 756683911430455428) (lf 8855401004873196158992) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 133603213598867) (lf 9298167937122211463254) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003542139083) (lf 74774039003144) (lf 138003542139083) (lf 138003542139083)) (node (lf 1711436585663037532) (lf 8117513259410799607882) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 46732801187861) (lf 113254932742168) (lf 46732801187861) (lf 46732801187861)) (node (lf 139100905906333) (lf 120959097602060) (lf 139100905906333) (lf 139100905906333)) (node (lf 843843) (lf 945866977925742604) (lf 843843) (lf 843843)) (lf 3227941)) (node (node (lf 1269903) (lf 1080956277062271016) (lf 1269903) (lf 1269903)) (node (lf 6241738821) (lf 1099000915765919782) (lf 6241738821) (lf 6241738821)) (node (lf 1080992019110461608) (lf 8560036937906308562980) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3482023)) (node (node (lf 7046766601) (lf 1080977167783411758) (lf 7046766601) (lf 7046766601)) (node (lf 102158438002440724053245970) (lf 114362027966544) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187077582389332) (lf 990889780730953778) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 13086818356)))) (node (node (node (node (lf 1204363) (lf 1116971880478343184) (lf 1204363) (lf 1204363)) (node (lf 1053944578863022218) (lf 123151745351732) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 46734814781461) (lf 747672307484426248) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 111063291756618) (lf 8121147479) (lf 8121147479))) (node (node (lf 80999653353768227677749252) (lf 963862685005709336) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 100617327796375) (lf 122604673859592) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 81368424022028) (lf 68725987057693) (lf 68725987057693)) (lf 2056431)) (node (node (lf 14429642887) (lf 774704902646890524) (lf 14429642887) (lf 14429642887)) (node (lf 47833655336967) (lf 1004411578487455764) (lf 47833655336967) (lf 47833655336967)) (node (lf 7315726437) (lf 7305649324896429572116) (lf 7315726437) (lf 7315726437)) (lf 3342661)) (node (node (lf 1466531) (lf 94562832203820) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465358) (lf 12617244740) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 7674737337554715590692) (lf 7584211023) (lf 7584211023)) (lf 107212047581200))) (node (node (node (lf 10000343173) (lf 7600833256674315042832) (lf 10000343173) (lf 10000343173)) (node (lf 12617883818) (lf 1080987063388209204) (lf 12617883818) (lf 12617883818)) (node (lf 16443416725) (lf 9002677715489687502856) (lf 16443416725) (lf 16443416725)) (node (lf 136905775554793) (lf 1098989367538040900) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10035389073414974177288) (lf 1116987273641295896) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8120623129) (lf 81370235961356) (lf 8120623129) (lf 8120623129)) (node (lf 1135030266232520860) (lf 1044925280483049484) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 1157563659344281824)) (node (node (lf 12550627467) (lf 774711498374479912) (lf 12550627467) (lf 12550627467)) (node (lf 57729796874311) (lf 90166329376804) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 1098981673104474132) (lf 7047274535) (lf 7047274535)) (lf 3342675)) (node (node (lf 30239724199943) (lf 8855256905078282829868) (lf 30239724199943) (lf 30239724199943)) (node (lf 5436465169) (lf 120952655151172) (lf 5436465169) (lf 5436465169)) (node (lf 1153054011731804368) (lf 765703200681836582) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 117660831105048))) (node (node (node (lf 11208417415) (lf 79169669464080) (lf 11208417415) (lf 11208417415)) (node (lf 335889) (lf 1008926169741606984) (lf 335889) (lf 335889)) (node (lf 16711950551) (lf 801715505026449416) (lf 16711950551) (lf 16711950551)) (node (lf 16980598971) (lf 8117477228414757322822) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161191059) (lf 123151745187864) (lf 14161191059) (lf 14161191059)) (node (lf 138001394393267) (lf 6375899148) (lf 138001394393267) (lf 138001394393267)) (node (lf 17248821469) (lf 114354578554892) (lf 17248821469) (lf 17248821469)) (lf 3277077)) (node (node (lf 990879889489084564) (lf 963862685005758504) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 129207314800843) (lf 122608164323366) (lf 129207314800843) (lf 129207314800843)) (node (lf 108807456308923179341512744) (lf 9002947938064399990804) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260771)) (node (node (lf 2751782921) (lf 4832264238) (lf 2751782921) (lf 2751782921)) (node (lf 123159329751184) (lf 1004418178912763974) (lf 123159329751184) (lf 123159329751184)) (node (lf 16443662515) (lf 936842186350690346) (lf 16443662515) (lf 16443662515)) (lf 963864889196724268))) (node (node (node (lf 92368641532038) (lf 9298167898639304491024) (lf 92368641532038) (lf 92368641532038)) (node (lf 1089973376418857106) (lf 9298240000213807661152) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003407855771) (lf 891787500258377736) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224719069) (lf 1044946171472969802) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 83418980840616371454885892) (lf 954876376337989656) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1135011022429847708) (lf 127550328922124) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892581) (lf 1098989367538040844) (lf 1892581) (lf 1892581)) (lf 3162407)) (node (node (lf 1564823) (lf 9150404808059149271080) (lf 1564823) (lf 1564823)) (node (lf 6241738765) (lf 122606955561002) (lf 6241738765) (lf 6241738765)) (node (lf 1925227) (lf 846774597486788644) (lf 1925227) (lf 1925227)) (lf 3342709)) (node (node (lf 128104447402121) (lf 1117012562409111598) (lf 128104447402121) (lf 128104447402121)) (node (lf 133605092925651) (lf 115455969452114) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434676543674628493180980) (lf 891810590002561074) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 117660831105076))))) (node (node (node (node (node (lf 155655) (lf 136347495456820) (lf 155655) (lf 155655)) (node (lf 127554691580040) (lf 100060390408244) (lf 127554691580040) (lf 127554691580040)) (node (lf 133605361344659) (lf 120953527591004) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104933028069) (lf 945853785531105330) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11476787339) (lf 85765396856856) (lf 11476787339) (lf 11476787339)) (node (lf 29140480991253) (lf 860268901815189512) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810525) (lf 8560226073697495678984) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975676) (lf 9003056057440805912656) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 954848892909928580) (lf 1117009263874179096) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 581699) (lf 134153237331980) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 1098992666072973324) (lf 1925351) (lf 1925351)) (lf 3309867)) (node (node (lf 10805813393) (lf 1008898681950765096) (lf 10805813393) (lf 10805813393)) (node (lf 7315628113) (lf 122608164421682) (lf 7315628113) (lf 7315628113)) (node (lf 16040943787) (lf 1044938478649671716) (lf 16040943787) (lf 16040943787)) (lf 3187075))) (node (node (node (lf 1089541) (lf 756683905322778640) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 1008919572671742004) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135043605) (lf 945830694041518088) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130775) (lf 936857579513495620) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301985295) (lf 1134999473395925016) (lf 5301985295) (lf 5301985295)) (node (lf 1107989974220161174) (lf 1004417075240370184) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709890977949) (lf 1044916484389896204) (lf 123709890977949) (lf 123709890977949)) (lf 2023615)) (node (node (lf 1261021641035644936) (lf 85766739181596) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 98531217821735768159698950) (lf 81371108990996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693637) (lf 747678906567671828) (lf 7315693637) (lf 7315693637)) (lf 3457353)) (node (node (lf 88255274414891845003001860) (lf 1116987273641312300) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 131405666967751) (lf 122608834625604) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943823) (lf 8117477209723059650596) (lf 16040943823) (lf 16040943823)) (lf 107212047810576))) (node (node (node (lf 1006706695) (lf 9297933711458680799248) (lf 1006706695) (lf 1006706695)) (node (lf 7449468971) (lf 1135043453861691444) (lf 7449468971) (lf 7449468971)) (node (lf 12618104422856248573974) (lf 7674584199774221926408) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114409) (lf 1098992666072973380) (lf 16712114409) (lf 16712114409))) (node (node (lf 114358941237384) (lf 113254932529176) (lf 114358941237384) (lf 114358941237384)) (node (lf 8120606745) (lf 105014500835340) (lf 8120606745) (lf 8120606745)) (node (lf 778327) (lf 93463052107788) (lf 778327) (lf 778327)) (lf 3293443)) (node (node (lf 51129237020685) (lf 7822194198753371848744) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729259970569) (lf 1004418176631062564) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 990873288056537108) (lf 15638257863) (lf 15638257863)) (lf 3359067)) (node (node (lf 127005875314855) (lf 9150512896649229615148) (lf 127005875314855) (lf 127005875314855)) (node (lf 7583965257) (lf 12818677828) (lf 7583965257) (lf 7583965257)) (node (lf 140753663492304) (lf 1044926379994939430) (lf 140753663492304) (lf 140753663492304)) (lf 92369915904040))) (node (node (node (lf 40133852274697) (lf 8855256889685120040976) (lf 40133852274697) (lf 40133852274697)) (node (lf 32439284441139) (lf 8265105231896812109908) (lf 32439284441139) (lf 32439284441139)) (node (lf 16644751572) (lf 1044938476770623496) (lf 16644751572) (lf 16644751572)) (node (lf 16846119099) (lf 945864780647383110) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161436819) (lf 100060390408216) (lf 14161436819) (lf 14161436819)) (node (lf 138001260044443) (lf 111063492804620) (lf 138001260044443) (lf 138001260044443)) (node (lf 15101206689) (lf 134148203773964) (lf 15101206689) (lf 15101206689)) (lf 3391773)) (node (node (lf 1288081172219478030) (lf 837761893560385576) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 981897982089117834) (lf 1004413778718703654) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136904835915945) (lf 1044916484659019796) (lf 136904835915945) (lf 136904835915945)) (lf 3309929)) (node (node (lf 2751766537) (lf 136347495333934) (lf 2751766537) (lf 2751766537)) (node (lf 1728595) (lf 122608834936902) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 1098971775352274986) (lf 16309182643) (lf 16309182643)) (lf 1080958476085461027)))) (node (node (node (node (lf 1204357) (lf 756683904919994384) (lf 1204357) (lf 1204357)) (node (lf 90068884532266470469812234) (lf 1116992771199516724) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206032956583854226) (lf 127558314983528) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298276040563618513108) (lf 108864268189764) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13624500363) (lf 774711497837576216) (lf 13624500363) (lf 13624500363)) (node (lf 7852171301) (lf 1004393985495842824) (lf 7852171301) (lf 7852171301)) (node (lf 6241869909) (lf 9002956938666584981512) (lf 6241869909) (lf 6241869909)) (node (lf 1720442135784570974) (lf 1098993765584830546) (lf 1720442135784570974) (lf 1720442135784570974))) (node (node (lf 116558702747780) (lf 1135026961187029016) (lf 116558702747780) (lf 116558702747780)) (node (lf 1663171) (lf 1004392886789505044) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 120953527566348) (lf 1990891) (lf 1990891)) (lf 3359035)) (node (node (lf 303139) (lf 8855392010868080934952) (lf 303139) (lf 303139)) (node (lf 6241689613) (lf 891817741525762098) (lf 6241689613) (lf 6241689613)) (node (lf 1126030764498567338) (lf 909817289648930852) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3416479))) (node (node (node (lf 4630585349) (lf 7600815242275805528080) (lf 4630585349) (lf 4630585349)) (node (lf 7315234853) (lf 1117009263874179124) (lf 7315234853) (lf 7315234853)) (node (lf 16443416787) (lf 1098953083653816328) (lf 16443416787) (lf 16443416787)) (node (lf 16577781975) (lf 108858899480644) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706443) (lf 94562832187416) (lf 13892706443) (lf 13892706443)) (node (lf 3691421737) (lf 1004423672310235144) (lf 3691421737) (lf 3691421737)) (node (lf 139103322218709) (lf 765702099425329164) (lf 139103322218709) (lf 139103322218709)) (lf 9445859000902036996286)) (node (node (lf 6107389979) (lf 819740897712701468) (lf 6107389979) (lf 6107389979)) (node (lf 963883583311200390) (lf 1004393987374891044) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 6778560549) (lf 801722102096216084) (lf 6778560549) (lf 6778560549)) (lf 3408207)) (node (node (lf 774711505958748292) (lf 1008900880973856812) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8781650092566125297806) (lf 114362027737156) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211053) (lf 936838889694953508) (lf 7584211053) (lf 7584211053)) (lf 10939121688))) (node (node (node (lf 4765048839) (lf 954842291477266448) (lf 4765048839) (lf 4765048839)) (node (lf 385065) (lf 9298113876334496874550) (lf 385065) (lf 385065)) (node (lf 16577650887) (lf 9002749773083725561864) (lf 16577650887) (lf 16577650887)) (node (lf 8389615675) (lf 1044956066809086020) (lf 8389615675) (lf 8389615675))) (node (node (lf 1204243) (lf 131948911902744) (lf 1204243) (lf 1204243)) (node (lf 8120508441) (lf 122606955347980) (lf 8120508441) (lf 8120508441)) (node (lf 1827031) (lf 1098976173398310924) (lf 1827031) (lf 1827031)) (lf 3293449)) (node (node (lf 121506572230805) (lf 8855211866882985787432) (lf 121506572230805) (lf 121506572230805)) (node (lf 12101532530700077006856) (lf 105014367191076) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16577781959) (lf 8560181044298291658772) (lf 16577781959) (lf 16577781959)) (lf 3408225)) (node (node (lf 8486322021408760414342) (lf 8265123224305089069100) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62128917192777) (lf 134148203995204) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852679219) (lf 8560226090190170095654) (lf 7852679219) (lf 7852679219)) (lf 107213926809644))) (node (node (node (lf 79791760605869320014209028) (lf 8265069165716397735952) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 102816619585683) (lf 8265123247394833252438) (lf 102816619585683) (lf 102816619585683)) (node (lf 104575551798932480008470554) (lf 945830694041976840) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727329366109) (lf 9003056051943247773766) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 29139004497941) (lf 1116992771199516696) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399599773) (lf 115461539381260) (lf 103916399599773) (lf 103916399599773)) (node (lf 942181) (lf 108858899480588) (lf 942181) (lf 942181)) (lf 3522847)) (node (node (lf 1564833) (lf 963862685005807656) (lf 1564833) (lf 1564833)) (node (lf 5436432453) (lf 105014501408806) (lf 5436432453) (lf 5436432453)) (node (lf 136905372803241) (lf 747687702660694052) (lf 136905372803241) (lf 136905372803241)) (lf 3244397)) (node (node (lf 57727112224777) (lf 123151745351726) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033618214931) (lf 111063493083210) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867061) (lf 909824986230325298) (lf 68727597867061) (lf 68727597867061)) (lf 10939170862)))) (node (node (node (node (lf 1204359) (lf 819734300642705424) (lf 1204359) (lf 1204359)) (node (lf 1053944578930204834) (lf 1116994970222805044) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 64327672045651) (lf 134155384815724) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135041812513980628) (lf 12617351236) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3020038157) (lf 837761893560287256) (lf 3020038157) (lf 3020038157)) (node (lf 3691405351) (lf 122608164077576) (lf 3691405351) (lf 3691405351)) (node (lf 53332555767837) (lf 1098953083654602760) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105567) (lf 1099005860212736104) (lf 2105567) (lf 2105567))) (node (node (lf 12282159251) (lf 756690502392545308) (lf 12282159251) (lf 12282159251)) (node (lf 1630279) (lf 81370236354580) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 6567779561946705330196) (lf 1990819) (lf 1990819)) (lf 3195205)) (node (node (lf 1351843) (lf 94561490026540) (lf 1351843) (lf 1351843)) (node (lf 12249052440094292082700) (lf 97863783407666) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 8389500973) (lf 1044925280483311652) (lf 8389500973) (lf 8389500973)) (lf 3383707))) (node (node (node (lf 2483200005) (lf 774698304234946576) (lf 2483200005) (lf 2483200005)) (node (lf 103365704237220) (lf 1080983764853276724) (lf 103365704237220) (lf 103365704237220)) (node (lf 134704470319253) (lf 7748299118475156291592) (lf 134704470319253) (lf 134704470319253)) (node (lf 2039929) (lf 990902974870536260) (lf 2039929) (lf 2039929))) (node (node (lf 1140957193) (lf 981879282806915096) (lf 1140957193) (lf 1140957193)) (node (lf 450585) (lf 1098983321566609416) (lf 450585) (lf 450585)) (node (lf 1135030266232520916) (lf 909817289648668684) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 17249018097)) (node (node (lf 14698127515) (lf 8265105201110486532124) (lf 14698127515) (lf 14698127515)) (node (lf 44535120453701) (lf 105015978262564) (lf 44535120453701) (lf 44535120453701)) (node (lf 134155989721252) (lf 801722104780570644) (lf 134155989721252) (lf 134155989721252)) (lf 3195219)) (node (node (lf 1026915284114751620) (lf 819749695013699628) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465225) (lf 115455096930372) (lf 5436465225) (lf 5436465225)) (node (lf 13577312605488510992464) (lf 1044925280752042020) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 13086818328))) (node (node (node (lf 13355786375) (lf 1116971880478523408) (lf 13355786375) (lf 13355786375)) (node (lf 368681) (lf 1008922871206674504) (lf 368681) (lf 368681)) (node (lf 9076798001593970114710) (lf 8560036922513145774088) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 1099005860212703300) (lf 16980599027) (lf 16980599027))) (node (node (lf 10134659219) (lf 102258474123288) (lf 10134659219) (lf 10134659219)) (node (lf 1414197357163397146) (lf 12617244684) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 193520556818524) (lf 12617351180) (lf 193520556818524) (lf 193520556818524)) (lf 3293453)) (node (node (lf 121508719763613) (lf 819747494782418984) (lf 121508719763613) (lf 121508719763613)) (node (lf 5302214667) (lf 1099000915631702052) (lf 5302214667) (lf 5302214667)) (node (lf 1908841) (lf 909808495837659156) (lf 1908841) (lf 1908841)) (lf 3539297)) (node (node (lf 2751782949) (lf 9150666019036560490540) (lf 2751782949) (lf 2751782949)) (node (lf 132505178595473) (lf 936857586962661446) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577896691) (lf 801734196724121642) (lf 16577896691) (lf 16577896691)) (lf 107213927022636))) (node (node (node (lf 79174032212100) (lf 8265123208911926280208) (lf 79174032212100) (lf 79174032212100)) (node (lf 837769598262853778) (lf 8855446081551400173658) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733373595) (lf 1098953083654275080) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245789) (lf 945866979670638666) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 83418980732527781374738436) (lf 123151745351704) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916332482716) (lf 120952655151116) (lf 103916332482716) (lf 103916332482716)) (node (lf 843811) (lf 990902974870536204) (lf 843811) (lf 843811)) (lf 3260709)) (node (node (lf 1564827) (lf 1116985074618105896) (lf 1564827) (lf 1564827)) (node (lf 7315480645) (lf 860285396771553322) (lf 7315480645) (lf 7315480645)) (node (lf 1117020816129425576) (lf 846770199440212004) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3178869)) (node (node (lf 7046766601) (lf 1080980466318344238) (lf 7046766601) (lf 7046766601)) (node (lf 102158438020455122562727954) (lf 114356457824336) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676557187077582389300) (lf 1044932977064706098) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 113254932578339)))) (node (node (node (node (lf 1335435) (lf 702640711539064848) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 131948912115764) (lf 1417261) (lf 1417261)) (node (lf 64327135158293) (lf 74771354189832) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 1044949475376562256) (lf 7986667575) (lf 7986667575))) (node (node (lf 1171471) (lf 981877083783626776) (lf 1171471) (lf 1171471)) (node (lf 135801968418983) (lf 891817738707189768) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369941) (lf 891794094777597964) (lf 8389369941) (lf 8389369941)) (lf 2056415)) (node (node (lf 14429905047) (lf 7822194192156302082076) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821735768226848834) (lf 1004413777510744084) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852597349) (lf 7748371182666264117268) (lf 7852597349) (lf 7852597349)) (lf 3162439)) (node (node (lf 1351717) (lf 954857684640055340) (lf 1351717) (lf 1351717)) (node (lf 100949364644900102929432590) (lf 12819333228) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449731119) (lf 7748524313849688014884) (lf 7449731119) (lf 7449731119)) (lf 756694357259911184))) (node (node (node (lf 11074084997) (lf 8043555114444149587984) (lf 11074084997) (lf 11074084997)) (node (lf 103365704237220) (lf 1117015860944044084) (lf 103365704237220) (lf 103365704237220)) (node (lf 134705007206549) (lf 6125057697579801018376) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130805) (lf 945870276460675140) (lf 16712130805) (lf 16712130805))) (node (node (lf 114908697059465) (lf 1135001672419213336) (lf 114908697059465) (lf 114908697059465)) (node (lf 434217) (lf 122605478772748) (lf 434217) (lf 434217)) (node (lf 1135028616763703452) (lf 90167201529868) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3162371)) (node (node (lf 14698111115) (lf 6715389554328785485864) (lf 14698111115) (lf 14698111115)) (node (lf 44535120453641) (lf 122606552907812) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 891794094777991188) (lf 7986798663) (lf 7986798663)) (lf 3391829)) (node (node (lf 88859811120685952419553314) (lf 9150404810258172526636) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 53331750412361) (lf 122610311200836) (lf 53331750412361) (lf 53331750412361)) (node (lf 140753663541480) (lf 801731997700866086) (lf 140753663541480) (lf 140753663541480)) (lf 123158389325848))) (node (node (node (lf 13355901063) (lf 1008885487811067920) (lf 13355901063) (lf 13355901063)) (node (lf 925737) (lf 1080987063388209224) (lf 925737) (lf 925737)) (node (lf 16711950549) (lf 801715507710803976) (lf 16711950549) (lf 16711950549)) (node (lf 16846315739) (lf 8117504250012521594950) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013723795) (lf 131948911951896) (lf 12013723795) (lf 12013723795)) (node (lf 103916399583387) (lf 14965833740) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101304993) (lf 115454224400396) (lf 15101304993) (lf 15101304993)) (lf 3293461)) (node (node (lf 990895282853224602) (lf 1008898681950552104) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 120410416439435) (lf 105014501081126) (lf 120410416439435) (lf 120410416439435)) (node (lf 108807751456828358694338600) (lf 8117513229723985657876) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309923)) (node (node (lf 7046766631) (lf 116553870114862) (lf 7046766631) (lf 7046766631)) (node (lf 131955422773392) (lf 990900782491205702) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577880275) (lf 990885382684442666) (lf 16577880275) (lf 16577880275)) (lf 963877534184423468))) (node (node (node (lf 92368641532036) (lf 9150666003643397701648) (lf 92368641532036) (lf 92368641532036)) (node (lf 8929061901273685835922) (lf 12818571332) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191345281055680184474) (lf 9002902895471056437256) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719037) (lf 1098989367538319434) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 83418980840616371656237060) (lf 1080977167783411736) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 138551150084252) (lf 127558314950668) (lf 138551150084252) (lf 138551150084252)) (node (lf 1925349) (lf 945870276460675084) (lf 1925349) (lf 1925349)) (lf 3211559)) (node (node (lf 1826967) (lf 9297978760649094119464) (lf 1826967) (lf 1826967)) (node (lf 7315480589) (lf 891817740988891178) (lf 7315480589) (lf 7315480589)) (node (lf 7315742795) (lf 801730898189238308) (lf 7315742795) (lf 7315742795)) (lf 3252619)) (node (node (lf 128104447385737) (lf 1080987063388209198) (lf 128104447385737) (lf 128104447385737)) (node (lf 118211795902611) (lf 122609640243282) (lf 118211795902611) (lf 118211795902611)) (node (lf 112434676557187076642734132) (lf 9002902918560800620594) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 119859854393396))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008922871206674467) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127554691563656) (lf 954863182198259764) (lf 127554691563656) (lf 127554691563656)) (node (lf 8929206034056162730178) (lf 122610311331932) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028053) (lf 990889781804892210) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13624270987) (lf 819740897712504856) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412517) (lf 1004384089891045384) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510321755) (lf 936823496532164616) (lf 6510321755) (lf 6510321755)) (node (lf 1153060609606779068) (lf 1098992666073202768) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 116558702747794) (lf 1135023662652096536) (lf 116558702747794) (lf 116558702747794)) (node (lf 614467) (lf 134148203995148) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 115455969345548) (lf 1990887) (lf 1990887)) (lf 3211569)) (node (node (lf 15100813469) (lf 1080956277062434856) (lf 15100813469) (lf 15100813469)) (node (lf 6241787917) (lf 105015306387506) (lf 6241787917) (lf 6241787917)) (node (lf 16846250187) (lf 103365099749412) (lf 16846250187) (lf 16846250187)) (lf 3219847))) (node (node (node (lf 872488965) (lf 756683905725431824) (lf 872488965) (lf 872488965)) (node (lf 59926403964965) (lf 1080977167783411764) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544308438262509879364) (lf 990866690986311688) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712130743) (lf 945864778902454340) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956875) (lf 94561087356952) (lf 9731956875) (lf 9731956875)) (node (lf 1107989974220062870) (lf 945860934235734024) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 139103053766869) (lf 81371108376588) (lf 139103053766869) (lf 139103053766869)) (lf 1958111)) (node (node (lf 1269787) (lf 1008892084880785436) (lf 1269787) (lf 1269787)) (node (lf 127008023109831) (lf 122605479493652) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693605) (lf 846770198366470164) (lf 7315693605) (lf 7315693605)) (lf 3162443)) (node (node (lf 88255274414894044026257412) (lf 819749693805723692) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912858267791) (lf 111063492804676) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 8560199067492894195748) (lf 16040911055) (lf 16040911055)) (lf 819734300642795536))) (node (node (node (lf 1543577607) (lf 79168327237648) (lf 1543577607) (lf 1543577607)) (node (lf 3154485289) (lf 954863182198407222) (lf 3154485289) (lf 3154485289)) (node (lf 14430134471) (lf 7748371176069194350600) (lf 14430134471) (lf 14430134471)) (node (lf 17249018089) (lf 990907372917112900) (lf 17249018089) (lf 17249018089))) (node (node (lf 114359947894926) (lf 116553870065688) (lf 114359947894926) (lf 114359947894926)) (node (lf 335897) (lf 91265840758796) (lf 335897) (lf 335897)) (node (lf 778319) (lf 93465736462348) (lf 778319) (lf 778319)) (lf 3178761)) (node (node (lf 1279072873654468628) (lf 7895981175048344272936) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 57729796874249) (lf 990896932388569124) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 1044916484390289428) (lf 15638257831) (lf 15638257831)) (lf 3391835)) (node (node (lf 819747502366670982) (lf 8265096202707324796972) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5436416017) (lf 7248535620) (lf 5436416017) (lf 5436416017)) (node (lf 1990771) (lf 1098969576328691750) (lf 1990771) (lf 1990771)) (lf 107213658423336))) (node (node (node (lf 79790579942186610048679940) (lf 9150404794865009737744) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92484965266054652776169490) (lf 8265123246295321624660) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16644833494) (lf 891787497708224520) (lf 16644833494) (lf 16644833494)) (node (lf 9298289549712696230074) (lf 990900776921169990) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7748434236364146507923) (lf 954863182198259736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 111057050353676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9445746397716005126304) (lf 945864778902454284) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3522845)) (node (node (lf 1319067) (lf 92363808997416) (lf 1319067) (lf 1319067)) (node (lf 1053955576127045770) (lf 1004418176765280294) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136905372803301) (lf 9003056024455457079316) (lf 136905372803301) (lf 136905372803301)) (lf 3342697)) (node (node (lf 7046766629) (lf 138546787024942) (lf 7046766629) (lf 7046766629)) (node (lf 50033618231379) (lf 1098987173548294214) (lf 50033618231379) (lf 50033618231379)) (node (lf 9224480056519836713138) (lf 103366038945842) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1080958479508570156)))) (node (node (node (node (lf 1335429) (lf 774698303697911824) (lf 1335429) (lf 1335429)) (node (lf 102815948431499) (lf 1135007169977434164) (lf 102815948431499) (lf 102815948431499)) (node (lf 8929206034056095482002) (lf 1099005865245966440) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863588) (lf 111063291478084) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 909820593553129611) (lf 92362064068632) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 7852171285) (lf 860280996443275272) (lf 7852171285) (lf 7852171285)) (node (lf 8389369947) (lf 990866692060708872) (lf 8389369947) (lf 8389369947)) (node (lf 2105595) (lf 1044956067077619804) (lf 2105595) (lf 2105595))) (node (node (lf 1237015) (lf 1080987063388209176) (lf 1237015) (lf 1237015)) (node (lf 1728707) (lf 1004393986301149204) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 127550597431308) (lf 1925315) (lf 1925315)) (lf 3350935)) (node (node (lf 319523) (lf 8855401018067335692328) (lf 319523) (lf 319523)) (node (lf 7315431437) (lf 1004411580500721714) (lf 7315431437) (lf 7315431437)) (node (lf 7584194667) (lf 936838887815807012) (lf 7584194667) (lf 7584194667)) (lf 3506557))) (node (node (node (lf 1409392645) (lf 8264898028930557345808) (lf 1409392645) (lf 1409392645)) (node (lf 7315234829) (lf 1008923970718318644) (lf 7315234829) (lf 7315234829)) (node (lf 14295916693) (lf 6051198663690790535176) (lf 14295916693) (lf 14295916693)) (node (lf 16577781943) (lf 1098987168514752580) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706439) (lf 927836086473162776) (lf 13892706439) (lf 13892706439)) (node (lf 3691421721) (lf 105012488142856) (lf 3691421721) (lf 3691421721)) (node (lf 123709890928797) (lf 103365099159564) (lf 123709890928797) (lf 123709890928797)) (lf 17249050873)) (node (node (lf 10537361555) (lf 1080949679992504348) (lf 10537361555) (lf 10537361555)) (node (lf 1035941177349128326) (lf 860280998322323492) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16443580645) (lf 7305712375291212873748) (lf 16443580645) (lf 16443580645)) (lf 3457359)) (node (node (lf 1026915284316102818) (lf 1080958476085526572) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8781650092566125265038) (lf 114355585286212) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584194665) (lf 9002947946860493013028) (lf 7584194665) (lf 7584194665)) (lf 13086605336))) (node (node (node (lf 9597689991) (lf 963849490866225168) (lf 9597689991) (lf 9597689991)) (node (lf 3154452497) (lf 9150593966940080570422) (lf 3154452497) (lf 3154452497)) (node (lf 14430036119) (lf 747672309497905160) (lf 14430036119) (lf 14430036119)) (node (lf 8255332411) (lf 120953527566404) (lf 8255332411) (lf 8255332411))) (node (node (lf 3422724115) (lf 136347495284760) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 105015306240012) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 12617023500) (lf 1827023) (lf 1827023)) (lf 3326217)) (node (node (lf 121508719730843) (lf 9150359772062875484200) (lf 121508719730843) (lf 121508719730843)) (node (lf 1663051) (lf 90167202013220) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 891794097328144404) (lf 16577781927) (lf 16577781927)) (lf 3440993)) (node (node (lf 1035927981061849222) (lf 9150566939844758159404) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53331750363153) (lf 134155384815684) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986896947) (lf 1044926380263669798) (lf 7986896947) (lf 7986896947)) (lf 94568939159596))) (node (node (node (lf 92918464454791) (lf 8855391997673941401616) (lf 92918464454791) (lf 92918464454791)) (node (lf 133603213631667) (lf 8855419057754612645974) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357895706) (lf 990866690986770440) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1711436586065756252) (lf 1098987168515063878) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 46731190542357) (lf 1135007169977434136) (lf 46731190542357) (lf 46731190542357)) (node (lf 139100906021037) (lf 115455096930316) (lf 139100906021037) (lf 139100906021037)) (node (lf 876647) (lf 1098987168514752524) (lf 876647) (lf 876647)) (lf 3178789)) (node (node (lf 1826977) (lf 981877083783725096) (lf 1826977) (lf 1826977)) (node (lf 7315529803) (lf 91266713640998) (lf 7315529803) (lf 7315529803)) (node (lf 1117024664621465828) (lf 7453232293481722200100) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3285391)) (node (node (lf 335881) (lf 131948912115758) (lf 335881) (lf 335881)) (node (lf 102158438020456222141603906) (lf 111057922941002) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528305913909) (lf 936846584397201458) (lf 66528305913909) (lf 66528305913909)) (lf 13086654510)))) (node (node (node (node (lf 1335431) (lf 79169669234704) (lf 1335431) (lf 1335431)) (node (lf 1053936882281627786) (lf 113254932742196) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 51132995624981) (lf 666607512983797768) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982748884) (lf 936857586761334854) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1946263557) (lf 92363808899096) (lf 1946263557) (lf 1946263557)) (node (lf 7986405427) (lf 105012487815176) (lf 7986405427) (lf 7986405427)) (node (lf 8389402717) (lf 738671705165299724) (lf 8389402717) (lf 8389402717)) (lf 2105535)) (node (node (lf 14429642899) (lf 8855193845887406506012) (lf 14429642899) (lf 14429642899)) (node (lf 47834058006599) (lf 122605479165972) (lf 47834058006599) (lf 47834058006599)) (node (lf 8929278100447367282850) (lf 846766899831537684) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260741)) (node (node (lf 1368227) (lf 819749693805674540) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 122607492759602) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630956) (lf 90167201792036) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3408255))) (node (node (node (lf 4630683653) (lf 6715389541134645952528) (lf 4630683653) (lf 4630683653)) (node (lf 103365704237220) (lf 1117012562409111604) (lf 103365704237220) (lf 103365704237220)) (node (lf 16443482325) (lf 8559955857719852957704) (lf 16443482325) (lf 16443482325)) (node (lf 8121131113) (lf 1044946171204288580) (lf 8121131113) (lf 8121131113))) (node (node (lf 5435957261) (lf 1008900880973791256) (lf 5435957261) (lf 5435957261)) (node (lf 991287) (lf 1099000913752653832) (lf 991287) (lf 991287)) (node (lf 1008927827197329564) (lf 936838887815544844) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 17249018081)) (node (node (lf 12550627475) (lf 9150666010240467468316) (lf 12550627475) (lf 12550627475)) (node (lf 57729259987013) (lf 122608164306980) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 103364025679892) (lf 1892455) (lf 1892455)) (lf 3277139)) (node (node (lf 1368103) (lf 7600878308063751618604) (lf 1368103) (lf 1368103)) (node (lf 6510223439) (lf 122609640030276) (lf 6510223439) (lf 6510223439)) (node (lf 132507192074449) (lf 9003056033251550101540) (lf 132507192074449) (lf 132507192074449)) (lf 113262784528408))) (node (node (node (lf 11208351879) (lf 1134986279256440848) (lf 11208351879) (lf 11208351879)) (node (lf 368657) (lf 981902372551442504) (lf 368657) (lf 368657)) (node (lf 15101255893) (lf 747672312182259720) (lf 15101255893) (lf 15101255893)) (node (lf 16980599019) (lf 134148204101700) (lf 16980599019) (lf 16980599019))) (node (node (lf 10403094675) (lf 4832264216) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648939) (lf 14966816780) (lf 103916399648939) (lf 103916399648939)) (node (lf 193520556818512) (lf 108856349327372) (lf 193520556818512) (lf 193520556818512)) (lf 3457297)) (node (node (lf 121508719730837) (lf 92363808948264) (lf 121508719730837) (lf 121508719730837)) (node (lf 58829979607051) (lf 1004396186532397094) (lf 58829979607051) (lf 58829979607051)) (node (lf 66528037642313) (lf 8560226080294565445652) (lf 66528037642313) (lf 66528037642313)) (lf 3162467)) (node (node (lf 22542605918217) (lf 9298276000423524368428) (lf 22542605918217) (lf 22542605918217)) (node (lf 132506252353681) (lf 1004417079401119814) (lf 132506252353681) (lf 132506252353681)) (node (lf 16846332147) (lf 909830490230964266) (lf 16846332147) (lf 16846332147)) (lf 927836092177694764))) (node (node (node (lf 756683911430455428) (lf 8855419019271705673744) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1089973376620322978) (lf 9298167939321234718810) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003542139035) (lf 7674737322161552801800) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067245757) (lf 990902975944425546) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 83418980840616371656237074) (lf 131948912115736) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 138551150198956) (lf 122610311200780) (lf 138551150198956) (lf 138551150198956)) (node (lf 942187) (lf 1044946171204288524) (lf 942187) (lf 942187)) (lf 3309861)) (node (node (lf 1826971) (lf 819747495990444072) (lf 1826971) (lf 1826971)) (node (lf 5033730061) (lf 105014769516586) (lf 5033730061) (lf 5033730061)) (node (lf 1117024664621465768) (lf 765702101170208804) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3277173)) (node (node (lf 92919941079177) (lf 1008923970718318638) (lf 92919941079177) (lf 92919941079177)) (node (lf 102158438020456222074355730) (lf 122609506025552) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434676557187077582258228) (lf 97863783186482) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 113262784528436)))) (node (node (node (node (lf 1335443) (lf 8264843985735028801552) (lf 1335443) (lf 1335443)) (node (lf 3020251173) (lf 136347495497780) (lf 3020251173) (lf 3020251173)) (node (lf 64327672045637) (lf 891787497707765768) (lf 64327672045637) (lf 64327672045637)) (node (lf 113038991888536552793096246) (lf 120958896406620) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5301723147) (lf 1008898681950502936) (lf 5301723147) (lf 5301723147)) (node (lf 135801968320663) (lf 1004411577682149384) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369885) (lf 909808493555515404) (lf 8389369885) (lf 8389369885)) (lf 2056383)) (node (node (lf 963870385950048390) (lf 8264916049926136627228) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 98530627489893313900199942) (lf 1004417076045676564) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047258181) (lf 8117306064141126238228) (lf 7047258181) (lf 7047258181)) (lf 3211591)) (node (node (lf 88253503491431971867082756) (lf 963864884029014060) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912858300615) (lf 134155385405556) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194347) (lf 8560181053094384680996) (lf 16175194347) (lf 16175194347)) (lf 774698303698001936))) (node (node (node (lf 11074183301) (lf 8264916043329066860560) (lf 11074183301) (lf 11074183301)) (node (lf 12617883812) (lf 1135030259721961524) (lf 12617883812) (lf 12617883812)) (node (lf 1098999269653364884) (lf 6567779555349635563528) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130793) (lf 990906273405468740) (lf 16712130793) (lf 16712130793))) (node (node (lf 114909770817673) (lf 3490037784) (lf 114909770817673) (lf 114909770817673)) (node (lf 434201) (lf 105014366601228) (lf 434201) (lf 434201)) (node (lf 1135030266232471708) (lf 91264028819468) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3187075)) (node (node (lf 14698373275) (lf 6862963506918730334248) (lf 14698373275) (lf 14698373275)) (node (lf 57729259986953) (lf 891817740586237988) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 909808493555908628) (lf 6912794663) (lf 6912794663)) (lf 3424597)) (node (node (lf 88859811084653856798556166) (lf 1080958476085690412) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535523123217) (lf 127556167467076) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507124957392) (lf 909830489962528806) (lf 132507124957392) (lf 132507124957392)) (lf 131954482479128))) (node (node (node (lf 13356032135) (lf 1080943082922737680) (lf 13356032135) (lf 13356032135)) (node (lf 925713) (lf 1117024657037197384) (lf 925713) (lf 925713)) (node (lf 136354475983060) (lf 9002812823478508863496) (lf 136354475983060) (lf 136354475983060)) (node (lf 16846315707) (lf 8560226107782356140102) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161207443) (lf 136347495333912) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393259) (lf 108864469516300) (lf 138001394393259) (lf 138001394393259)) (node (lf 141302345474257) (lf 120952453627916) (lf 141302345474257) (lf 141302345474257)) (lf 3326229)) (node (node (lf 990895282651873428) (lf 1080956277062221864) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 129206509461643) (lf 91265841004582) (lf 129206509461643) (lf 129206509461643)) (node (lf 108807751488355205353373736) (lf 9002956945263654748180) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3342691)) (node (node (lf 2751782921) (lf 119852807651374) (lf 2751782921) (lf 2751782921)) (node (lf 1080987069898670224) (lf 1004423676470984774) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577880243) (lf 93465736675370) (lf 16577880243) (lf 16577880243)) (lf 981879287706239020))) (node (node (node (lf 1138699) (lf 9298239956233342550032) (lf 1138699) (lf 1138699)) (node (lf 3557187621) (lf 105012487356424) (lf 3557187621) (lf 3557187621)) (node (lf 9224371956933029675162) (lf 8117477194329896861704) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224522429) (lf 945870278205522000) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 117108525670547) (lf 981901273039798296) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564859) (lf 12818677772) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 990906273405468684) (lf 1990885) (lf 1990885)) (lf 3309863)) (node (node (lf 1564815) (lf 837761894499958824) (lf 1564815) (lf 1564815)) (node (lf 6241787973) (lf 105014769844266) (lf 6241787973) (lf 6241787973)) (node (lf 7315742763) (lf 7305712384087305895972) (lf 7315742763) (lf 7315742763)) (lf 3277175)) (node (node (lf 92919873962120) (lf 1117024657037197358) (lf 92919873962120) (lf 92919873962120)) (node (lf 133605361361107) (lf 1098993770618060882) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028083) (lf 909824988512075826) (lf 139104933028083) (lf 139104933028083)) (lf 123158389325876))))))
set_option maxRecDepth 524288 in
private def p26067 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x149c7634ecb80aa3b2a75fc19b1d7d04360ca810c9dc7132c7714ea389563a8a0d9c195036506b60ca81ac835f06540d743b1899e0ec2109c1990425085e0cc8216842b066410a436b861a0daa1b2c30d06c90d8e18683628757133c1d543af899e0eba151c30105450a9e18082a685530c041544407861e101a175c2ff05d507360cb81cc8393065c0e441cf832e073a13ac19b04e909e60cd8278881f0c3c2074409861e10220e3c197038d0cc6185833088ab133422a42a186020a82152c301054909f60cd827c84ef066c13b427b833609ea10dc19904350cce1858332865f0c2c197432b86160caa196c30b06590d9e186836686d30c341b4440d861e1032241c4cb090511fe265847e88fb132c23e44818996120274dc30d1d35139e26484e69e4b0c2c7924f2b861e3caa10cc19904313d5e2998ef49db7066c76d4ec386023b0a7aac0c900ae072a370c74f0f061b827a9c03706253d46283860e8e871d4c3a14f4f826605627a6c1c70392002427d81b29e9717e418987190ef13d26067897a9e8f10e40834f458dba1de22a7c54f0a8e1922792c05f0aa20cca189c3030625135626084d490db04ec43649779e4a225c15a89769e4b0b1c792440b861e102a7a1c4fb03613d0609481469c8f10747234f3f827a3cf605381828eab1d540a386e78e221b9a68ecd1d1b22346420b8d9289af130426b4f3b8a8e15d279cc5a10b3e145a79bc2c905960adc4494cfb86ea0e3c67d4e8b9ac6394420d8e8a9df71a4434c868292f70c0c01b80f91df60c4a205c5e5081523b64bd88ec9e6b1ac4342440b81ca102a799c30d0b16145a173c2ff05cd01ce01e805300e525ee16382b512f523b647682b311453cc606d840c9e5f133426484629e5b014c0e64f2b899613342034f298a9e152c3564269832609a26d8c30f01b6102a68fc65b05cd34766d88d1d0826347a6d8c421083636c276fc6b11dbd3c9e187840a9e4b0acc4724f238a72012c2ae806b1e431d94366c7490d993c7e01d80789e3b0c2c2a2832e9e37065c2a381c885d30bfc1744f1985fe196c1744f178266057210cc58b011a086278ac185018d06d60ca85330369330e661822319a93c3e28f855c841b0644040820c99eb33d47878cdf06ea3432787ccf51e1e0dcc6714f13868a147c1894f11832a0a940e74f0f86f233d667c8cf507163362506cea11e1e0ad41658a0c9e1f3a8446f82b711a53c3601f81029e1707cc0ed8cc09e13315c0ee8c909e0f0bfc2eb85db05d53c161bd83771c9d1c663a487189e0714cc3074f0181a200d4148841d1d761cde75c80f88dbb1d2436e42cd8a56063439b87330ede1e1437a8775034a0b342fc4eff8d023bf621b86109df71c6c36fc70f0dbd3be61c5838d18553bde77286af0d591c2618584cf099a0cca065c7850e110316065816b01893bd60ca803f0365030e05580c29de73bcc29585271cad3bce6cb85231b313bc6072840e8d931b2438a427180463a9413882a49ddf04d409883649ddb133408d8023025e060a775c74d0dcb1e343724ee58cae195428b4e718b0616a20d8c1950361072e0cb81ca99e333c47218ee51c6133c6678837706ea340a678ce71071e33c2774c58706ce0d8c00e865d0a2d3b9e32c84ab0d0d3b961be837519b53b8e32e83ff08fd3a0635786ad0caa161c28b4e3f9c7e390c1c68d029c7f0e2c1c88cda99ff33fc740838f1c7d3b8617f86631dbf167c3564edd89960bfc33286ac9db71794072827882c3175428b86230c25057e0af816702c13b661448425019e03ea76bc52103493b56044850b0a12141410d813700453b4e52e80691da31bc4364c7870d9117be0c686ef0e261d840d283130bde1572767c6b10d053b3635f87129d97140427d832e9d9319b421185fa9d8f06340188231034d3b1616e81828edb1df43b64ec38c6204741524ec18b560f720d1c0330322089429681a29d7f178c332827a9d7b107406880fa9d7714ac14881a68dd3059426a86e90f2a1d2a75cc6f50db71dbc36d4eb78c7619043564eb58876041a759c5a30b813ac632c847e821b14c40d74107821a0034083407d80fa08b41158c2a80fb30641178c4a80f701f4004807a9d5f15bc74fc63f0c8e1ab2345c30d0d15171606a81028b7f16fc34985c48d17162c046836681ab035c06a81828d131a24347868a8e4f066c74f43ad899e0eb238ec7850e4d1afe35f871c8e031e1438046c38d861cda3b1c53906411b0636087628e3f1b0438f46fd8f0e1bf2756c6fd0f0e1c0a754cea919611bee3c286fa9d5706540da4ea98a62338236bc7510ee61b5a753c18502b5046e08b811b00453a9608c811500453a8e32c813508fd1e2638687950f11185e03780710045184630b84ff0c213a8616082ab057e23b2663c22d0456087c6634dd9845e08846ec4e9f81b2176c13c4e9d82d205c40ae4e9b826204d41b44e0f871e383a70fc37d06ee38526bdc16b02e60572669ccd319aa0e3470f4cd3871e0e2c6694a5d831a068a529c1970a0e09bc0e743c7878e362413f8de890db1a5c347820f05d10f1e141828d1af50ee61dc83c714ba0f2c43543c787860f1c1da886c8f830afc16087c087730f141e483b914a53a6602b805b03052156129825f10a93a5e74b8e99004e00ac64b4e999d2e30bc0188c169d2f00a401780351831) (q (ReplayFast.packedGroup 6 0x3dda2bcc1331a3d15de2bb84fb0af12916522813904e9291676d8a4504ed051e0768146948b178c23f4a41807601d2397c72f0ea104be09780ff02b528f606c82748cdf135476c866e946f103c21f4731802a040a362c1130d8a1cc2518c2710a2d28b609c81828dcf04a432686e702911e460e582a681231e4452080911ebe28f2048cf79012128a606a8108943f198c10882e893cb00ec75d802292eb3b6426a45df82e60322121c05d089e153419840eb81b20422048c0eb1f06090c0628f6b012227942ef824d12e9285627e850d0c2524c61078e308e831d043a7480381420c4a2efc23f03fa16fa1cdc6b31ed9090e4f28f831ed60f5c51e82430bbe134c3a5872b030a0f5451480a51006126c51b84a908d1090e4f28f831ed60f5c51e89310932134c3a6876f0dca1d2c39583d514521674052849b073628dc0488a1f04861ac432c8687094e28b470f8311199d090e1eb8a3d126212645228a31142a090c326837d0ce138c61368022936304bc0988616813b04a404e48df825e04c4011486183862832402c5d91b61200e0488f1702ba28540938135146e126c23787938e8e1cb2386c43b0211187e359861e8c9f036c21781088c3f196c34345df8122125c2438a45146e1ac477345c983f23d5a29ec6290d59126e1a8859d07350d2e2ef86ac85ab00fc75542d38d821bc2121c129029104863a787230695027632682d4812302447c181851ef602447c181851ed6090c169809d147a1ae4273409d81d6090c0488f83100a200c17982ed1e2a291450a809d0156125c32689e51452287c46f859d02410b4e12180911f0606144028803090a031c4f2809d014e02ac50f88df145216741698a3d049226c417982ed148a2854326812085a728a450f84a5095e28dc1b280971459048626384d70e961d34395875b0ede0e741cd853d0cde1e4c18b83530b920ad409042438122090c52282f301d5090e0758f831ed60f5c51e849709a61d343b7809105da2854326866f0f2619c42c88f831ed60f5c51e874b0e5613041ea8a29143e201440188df056a2794052859d0eb60e742e4853d062e048630f84f881230244075c9b104922792050c6f90e35024624d8f6b0d623e044308091147a06241eb84e70b82287c25684a30b3e168c7b48a2d146e0d8c514809786220d44718409189363dac3588f691262126c1778499142a04a4402880309a61d2c3a6870d0dca05247a080970122237c0758121056a2794374824301420b5416980070c9e1c2c134446f8ca60d442374f879d4a0a9a7bec0a50739126e24d82fc9e031994241449b9efa28f47bc8f7d0f2229047c182f913ca28c47808a1f093628a42d180ab018e05a45068f870d2217027c3c2a7054a0b5c06281f7047128c61d983d5143e28a424dc931148a28f424d84d30e961cac2ce80a507360e741a78351062e28dc5188665027e3e16241848107f212fa7becf6b1ebf3d7c7be8f8390c23e0612889e49efb1ae40c483d70b82167c2d18f7c9eff02a40644f7d818e029c1b38cf09ed729043c8c25313c91b9e33886e70f213d7e7af8f6b14813dee1d980c7015628a41da8a1e9ef30f0c50f4f77825a11ba7bac26d05413dce10d82389ee3014c0e54f6f8a8e072a7b6c1870962139a7b5c6b91ed30ecc50f83b51d6628a27b3c13509013d9620e8e3c9ec715441984f618256124c325846e9ebf0f1450f4f5d892e134a7adc03d03653bae77581489eb314bc2ba4f3f82923cde77584d29e4719642404f13807a3b22782c31706953c064ba82c711bd3ba636187169dbf13543388ed98ede1d32375c7190dd53b5e01f8ec98a6206ca75dc04f00a2060a740c0070dd533fe2d183ae91db14a47a547998b46170a0d6c03d03591e5e07285e504f51e56004801502151e4e33785230ce117be29485ee8f1b0c347404271860209c2374c4c10dd11e2e19f8f22859b0a3416647878a463b223c2ce3f19fd1e0e2658f3e8eff0df4782477d805a3c4a3bbc6571dbd1dce79b88ec8ec706347804753860a1d8a3a4c0351d751c460c68ed68e1f0c347744359806e3b62133c19304cd067e0c6819e841706441054307860e0d6218ec30506390c8e18283228383063c0e041bd831e06f20dfc18f037d06960c681a4834306340d041a7831a069a135c19304d50fce18483f2863f0c1418f4321860a0c82192c30506490fbe18483ee87ef0c241fb43f186120fc2236c4c308d911be261846e8737131c1cd46c58e221b120b2c75302c91be638786f88d9f1c3c36740078e92001a36ac7490da91ce63a487388ee31dcc3b8472f8ee61cba392c7730e491cfe3c1873e8e831e0c3a047238f061c8a3b7c78d0f151d1e3c687468e7b1e3439e47298f1a1ca23adc7950eb51d163ca87448e571e54395470d8f2a1c3230fc76f0c3d1d7e3b787768da71df436947078f0e1c1a3abc7850ead1af63c286bc8e671e14399468d8f2e1a323aec7990d191d6e3c9868c8c3f1dfc30f44f98eb613e23acc75909f11d5e3ab84f88ddb1d7c27c46eb8eba13e20b2c6eb02c91b163768164800f1b1400346bd8d7a001a221c4c50885111626284448733131c1cc439d898e0e721fac30907e9134e26084d29d63132c758407383ee01ca796c1971e593cce0cc8f329a3f0bfc68f4f31861e3cc2777c30d1ddd3bc62f28ef09d8f) (ReplayFast.packedGroup 6 0x69431b86f10d823eba1a9c039066e14e42e681930606012c0f686c717e61afc3ab83130642107c20c839706a6300c5fc8bed08e23f4a2c0c6ed066e17a435486970d4a16f432485af0c6e297a2afc1a30dda0c0c7ec8581167e2e345f0818d00723f042f58bd903a2172c20c81a50dde1bdc37a87190ebe1df42fd855f0b221d5a2c0c3370e223f042f581d10b022d345fc80390832163e40181a48b0317ac0e88fc1066e14e418182ff0602163c5a185cb083216040e785050a0e09f400d80d904362c2c5978037032215fc37583128b030cdc18182ff0602010c009801500a609f4544850d0efa086c3898b2f032216022f5c2ff0602071c0e480151fc1163e01c818d066e14e418181a50bde1bdc37887190d820c4c7d7855b0bd6163c3ab41a383461d6453e8bd4981f012c091806a8e233f641808b87171a2cc45c98039100a071c0e88b750e212f567ec82ff06021d745508bd116622e4c01c8bd50a0a20140e381d116ea297410e82271fb52dd60e885390ba120165ea850500720bfc009805304362a445ba81ed100a089c52e4bd580720bfc18081c9039e074400980531522201452e821d044e3f725e8c2ff060209dc13a850715f300540e7475d85fe0c043ae4aa185fe0c045504a7d85fe0c0453e8aa197962d745c34a7d9fb20bfc18083370ebb2e345ae8be68eb30bfc1808c0f16ba2e420d1c1a30ea72efc376cc09071e2be21e0c4d907c5068e18081a30782157c3768bcb152e2f147cb805303a2073c11685af04fe13ec28381a10dde1bc406586c10ab218d43098411085a10ec5d98b130ba6034c01a8eb9057609a2376cfd9060200e43768aaf18222f847cb8053066e07440e7827f09f6141c38886f70de21c6436083131f5e104431a86128ddb00e42af8fd906ea1d0c7f686ed0afe08b45478f970b5e09fc5be833703a23f9c0d346ed86ea1d0c2cd85c70ba61bb23a1c0390abe3f645508bd1045a3e5c19b81d10e851bb618086ed03a2071c0e48f9700261414553836908e20e2c55546ed8dda0e3c53f46ed8072157c7ec830100a6073c27d822d14ba1bcc378876d0d8216bc2ad85590b2e0cdc31a866917ce2f64216860c8b370dd401c83030abe064c3ac86ed0e3e1be42cd81d10eb9166e7ec8301038e07247cb80430026141454e8aa106ce0cdc1cb87528abf3f6418085370a72073c0298a9c8347068c0f683c083473f642cd81a317422cfc5f0844388860dd45e84443868a00e47ec8fed16fa089c52e86f70de61bc438c876d0d820c4c1c0838b17aa2f742d784111fb23fb45be857f02f61a942af85970c6a19a426c8463096a11c422a41a383460f0659c8b4d071e2afa0d1c539067e012c1828fd90d5205fc01581a314fa2f147f784430dde1bdc3788b770d7e1b343608fed0ea601a42ad83b1016616ac1e083dd17593fbe52e823115b12fce015871b0df21d7613f8710834700ac29c833f00960c140d1877d0e361c5436786f90d823fba0d1c02b067e1d740d1838f100a29741138aca900b14e419f85d0834710440158539067e012c5bf86c70d7e1d4c191844103461bdc37886cd0d8201a42ae83bb0c6a2fcc23184d9180610842098b23100a2fe20d1c1a315fd1b1e0158539067e012c36386ef0ec23fbe0358711058a15723aec5390eba3fb45f6837715fd3fb617f8feb8b163fa6046821a8ebb0e3c1ba875d011a2b923aec2ff042608743a1ca5d0ba31bc436085cf8b5e156a2cdcbcb18220e3c58244438a72012c0c9857f044e297437786f70de21afc3ab86cd0d821d4c19185d30ba2173c035855b0aba166c22187430eb9160629c83050d7e1d5c3a985810afe0e5c1b38bec9fcf0b4c2ad4fe58afe1d5a7f1c6bd0dde06927f0c50704f93f7e06885cb07e53b4e05a822b1da5205615b88149fbb084c5ba4fdb842a2dd275cc0cf050a3ae27ecc3011faf154402f81ce9fab00d414581231d713f4e180836306ca3f462828013039d3f3e1cf868a863b14e418e4fcd888e3f2e02a83309f9316bc2cb4fc789b211827e2c00b04353f0e37a875f0be93f0617f83011f7f03942f2827c9f7b13642344fbb8eda165a7dcc3d5019126f615a89bc8e171734067870b1f6f0adc15a8f4581f23d142fc4b6d84a2278a5aec5db04ed2b165b68b5d071e2b127dac01b02111b4e36986f29f4b3e940d24fb38a5e184a75cc0f91d721c427d8c33f0a72012c1914faf866e14e47874a1d93b6094c50e4fad81b604227d5c301140b281415a88d69f5318d45064fa7834e3e962fc8fa38ebe1bd2385c2690e16032c36e877501f20b2c2fc4fa18bb23cc27cfc2b3056a22427cec63701213e6e34b86a50c913e6601e853303653e5e1808f9580a6071a67fc3d519fd3e4e326875a8143028452e4f91880611522f1c6b50ada16f21a5c5e3069519c632686709f1f13641ed4f8d806a067a7c5c6b903120f5c2734f898d7a1b6407c4f838d221a842de4f81805607a4295828d1ef701ac76881a49ef304fc332847e9eef029c05480229e330bbc78c44438226186c2214f6d885a1152775c12b09163bac26a4f6b845e08b465d4e779b6a08ac6874e35823a1152071ccf50efe38d41c78e7681bf038c06f81829ed30fe42334f5f8016004c03c4f418ad216fa78bc2ff0266060a76cc13305d138c60a880d49c3f28f41e346538ca6))) (q (q (ReplayFast.packedGroup 6 0x1764012829503aa069437786fb01961c74134826709ee13c40de81c10412010c0268adf088e0cb4203839708d611c41838ae48377173406786ef01960a5413441b9841214b401c8303031e06e40dd8fe290d31a0417c486386ea2bfa41bc0cb04d1098e3d18b0505fe0c0413a82770a1a006c10d85c7019a1d94131802515722b645658241084a00dc14783011f6e2762402c24113cd1e9e09187a690071bec0df47a7868a25ea131c2630a52148c5e2426385fe0c04131852516ba30423d1c2ff06022d723b3c12300cd098e1318aa08ecb0bfc1808a3c8ebb18dc2fc470d873e0f722f7c23114b9156e0348f210ab50d4e5658fed15c90c8629c855a84fb0ad441b406d856a265a012cac50602009478d81f903f601b40d1827d064200e40168a8886430c042a381cf002a002478d81f906422d4c59a83530bdd0c861808547039e010c78d81d103f63f64296832104fe2f443ae8a9106723b4c56745ef8876042a2cdc2b50596292a190c52d06023c6c0e881a50dee1c641808547039e00540048f1b03f60c843868ab486430c042a381cf002a00247ec859b17ce0ce419083128b370c042a381cf002a0024386427d834601b41808547039e0054004870d1795068e03681a304f90d56322856e84fb2f2c180835483470c0478d81fb0a8e073c00a804303a23f642f781a306aa2ca20d1c0390a5a0a2c0d286f70dba1b3438c859b06261d9407c80cf01a209f40d18a908ecb048c54e8ab5066a19145518aaf07162aac364c4371f7909f617f83011f8209f42ed8bfe8b3714b414586c90622166a364c30106aa2ad22f7c3011e3607e45a983558c8a2832036c3010a8e073c0218f1b03a207ec0fc8fd906aa1d9c294806d167e2a245858339005a048c21285ef02f71b24189406d8a520a3401c81a50dee1bd438c875f00da05ec0918b1906723eaa0bdc52902f61a9454e8a85084a1d941898335154613643d18455154e119c2e586350bf11e8e5428fc10e162a42036c52900720a340d286f70d9a068c036476796722a5c589852b051a00ac09181a50dee1b3403380b515b10d561808547039e00540048f1b03a207ec0fc835516721d9c21c81088ecf2ee42958a9700560a340d286f50ebe1bdc36a801500122b6411580b50ece1e8c04d8143093e04142fd842f0b962eca3d1c08101062ddc7f68ba68ecf0054004832086ab0c042a381cf002a010c0048f1b03a207ec0fc8fd906aa0c842948765005a1d9c18985810e361be43d1828d03491e8e05a8abe8ecf0ce45ee838b17c11d96555838b155d0d561808547039e005402180091e3607440fd81f91fb20c841aa4581805a16021aac52906aa2cfc5448abf005a0ce405a858186261b24034435582fe05b4060852906020a3401c81a50dee1b3438c831300da068c0328439056a218a190c4110211068e0358067067202d456f4025958a00940d14193885a3c9a012c19706023d344018767004a01b653f838f155d00965e88fd910061d4c354817f0d2e05b40128b8d0b7a2f842d780c115be02d417f830110be21a41328864804b00945e881d110061d4c3b3806d100a05fc0b68301032603045678321016a1e9c15587a283271d9c40288030ea60744012806d03260c860168fd914be0d54189858106410d5629c83010e2a1b043b24321860210447d4804b0a7200b418183011f5e1e2c3b081230d7e2ae41908109072e033400d80150d7a073c1aa850506ce2b922c0c5391fb2297c18085810ecb3ea47874581809600b43b286cd0b011d9e3a988031fb22e8454b804b067e07d44b187670eca1b3456c80270b01258e0cb83011e9901b618080090352071a012c75310063f644b18b2f03a201b45d08a9700960cfc3b387650d9a29f4012803f00d6048c5894a7d96ee1aa434b86a5036a2f2c3248637178a16f42d7822313a91d9e7ec8ba110062a5c19f853903a220142ad85af178901b67ec880314be1d9c547806d0d2e0c0435281b514f901b60168fd91006297c59781d1007e01b405a8ab9181e2b7a036c06900da012c0918b18965f0c040e38009165d2a3e59885331d56200c4b18a8f02fe05b401f8a8514fe03045e8822115220a045a3c835168709444ca4b318d2e0c043528a7c965f0c047a181c894bf0cdc1a28a9c8ecf2cbc367876706023ea452f81d106023c3c29b81cf00123aaa597c69706021a942998a7d8c92283252fc301038e00240d8496385fe0c0410a8fd1042520164028bbf0a4a3022402c51b0a3e2f12401c1f71f2d068e0d188030a42147c59c4803977e14b45a541a383462b123acc25112711d0e02981ce8e23110423246ed88e2101a375cf9f12c51b1e2128f488bdf012c03545eb8c923e722e8c6350ab1166e01a812303d23dea2c0c0b500d1157e286860e8887176406d84351e4d0d4e0ab8b47071a2afa0f6c009002a04220d1c1a303da2f441a9844316960a1c5c8444397a2110c1418b3088872f447ec8301050e00e45c68b93066e20140e381d116ea08b452e435396720a1c5c341ed83463f641a98ba1177e2ce45e2853908862a5c19f81ed005617440d244439fb22e8429c8f9703a208b42d7863703420b4c2ac435383463f642af85cd0dda0d4c59f8be10b0207b422145819fb22f841ba859b0e8615fc7f68b7c86a71bb42c08b4d00720d4c5578f9703a2) (ReplayFast.packedGroup 6 0x15541bd88728e871b642aa828d051e1d0a58cc03d1f512a7e7d181a48e870c8c3f246d98a7614e426484cd0e862f4436c8a8d153e2b5c0688b1895af13342678b671e4a2f6a54fc55515ae2e5a36cc6950992133435185551d721d0c56b8beb17a214e46068bdb16ea2a7c068853b0a721324266846708c2181c21b8bdf0db203ec0a288728db313c436c873307ea121c2478a3e96eb106c7db4a9f806e3eda3a1c53b0a722a7c5b1817d0d460a9429b87430fca2dd40fb8f2c96eb2b5c5f585390a762a7c5c780cf099213345468b1988c213a420887a71f6d2a7e29b8a9e8e8714dc54f853b0a7207ac56b8beb02fa1a8c15284c9099a2e3c0678743151a3cc47ea47438a7614e45b185370e852a7e26684cf06552a3626684cf153e3c945464ad78992133456b8aed8876118256bc5550d2a132426686a31d7121ce26684cf1631163e01c858e8fcb13342678fd08ed709fc5c2457d8d9e1c821f5c0491ef50c8e3b5837b06462af21f4c157020d0c8e57e8b030a362cd4578830906462b240c7853b03c20fa4584863716ea2b7457687610eae29e42be8acd17e62ba21f4cbdd15ad0c8e26784cd1e4a2b8c5818afd0d4e1a5435181f10b7a16bc19181f71eae1924584863713250c8e2d785390a362cd45788309030205bc54180c100960cfc55c87610d7e0c8c1f48a7908722b344398bf304ae2ba456b857d04661f943ab43e9966a2bc426585cb16120fac1f4843d14d129e60c8851b1fc91dae1bd8afd0d3a1a542668177099e2e5c53c86690d061a1c7ab8b8d0466074410e8f19159a2c0c7cb857f0a3616bc56885970ed21dac37d86c117722b2479281f715c62a0c29c833f15712ee629d8241052a06f253ccb9706f629e457e86a702fa1a543518bb9054e2bdc5818ac90cda2c2456b8b8d0e4e08cc5688acd0b7a0a5412085af13d12ee65dc85330876185428385db007e1aac0be86a3021200547884bb996122bdc3368b0294f709e41754a7986f62bf435386950b7a29e453d8af694f3132c5dc8a7894f729ec5dcc5af160529ee264848714f52e5e1bd8abc87bf10b459c437b86f60f7c1c78b16963f10c459c43df86f63f747e4437b95fa0dec28f8bc886f72bf41bd8b2707be2d446048bfd17e62e0458f8bb90996133c1b1857b09fa2f240198b970e260c4c1c68419180e30545ee8bf8972f06445cb821d05a92ee626684cf0a7614e47ec4b9786121c043ab820d0ba6172c1678b971f2e305258fcbb917ca0cdc5e443df86f61a9c34a84c9099e16f41ef8b2707120f6458f43df87be2fdc7e4c38f07222ef25fbcc07071a2f221efc6a70d2a16f457e8439163a1bcc3b686f70daa08ac01885210992132c2678365096e12d41b1807f028619a42bd809b016602dc1ef8fc917ed2c7601885210456079c52e4873899a132c439437b86f62c747eec4391e1d21de0ab84b690e721bc43b83e710e53f6e2908a5c9fb32f947928b7097bb055c26484cb087a2f727e9c345066e0d045eb8c0d15492cd62198b349fa314ec29c8b2d1e4a2d027e0c6351f5d2c7658e837d164d2fae26684cf0a7614e45878f2516350dee5f5838d06f62eaa7dbc4cd099e14ec29c8fab96c23c945d24fa980a601e27cfc4cd099e2dcc7928be897d72fac1bb8bbc97bf1334267853b0a722da47928bde9f2f176c7b1c0d904f53d362998f49807a3aaa5e1c68109692bf657e8bc29e871a9c34a84c9099e16f41ec4f3188221182790c4111e1f1324769c4cd08c13ae632484668147050c051470980aa1c22606c4cd099e2c2a604c4cd0996133c1b28363003614342074bff85d60be25fcc23b17192fce26584cf17cf02342c5836a97bb1a0425c4bd98bb609ea5eac6810975028e33484ba813f027c05186bc97a313342658b309773133426584cf06560cb4282801306d52e4626484cd08cd2e3601f81b496fb172c7404afd95fa0e3c6064b75899a132c2e385cb15e2036c2074b53899a132c06680d1019e2bc456885e5081d2d2e31a8462966b13342658b34967f03647864b398bb23caa59ac0db08112cc61878ef0965f0a440d24b298c6a119a58ccae31e4a2b22585c05506592bb628f84cd099e3ebc5718f25159214ec2ae8345065a01545414adf8cca04fc1744acb832e06541004ac580be3d8a0c9c0df03252ae60f985ce956b01340df4aab9ef211fc09a82f88e9308c43a44aa78a0a072a551c58b06d12a86179823e953b13641ec4a9188d229fc35a86ac951f12d409a84be951312d425f8a85826a120a53fc4690c4a118253ec6af08d11c462fc86350e21297e2bf822904191c462e580d10e220fca525c18d0e761ccc37c87750e9216542fd4a1189b212d24b1c7371d8d21a63188e348e3b13f427d839f065e0d4e0098366860f00c40158c1c84cf074c52e420985fe055c43441bb88e23cc20dccad903722afc1318209159e2ae40dd8b04841314b401c8025159e2ae40678285052a07540d286ef019609a42e9842d15d906ee142852d0072009457f81bb034e089c1ba835283732b6455f8263004a00e42968acf15720a1406781b915960a540ea81a50dde1bec065826909e2171c2e981c115da010c0268adf05fe111c1988f270a0a006c10d41b9819e0a14104802505fe0c045038a1103722772104c0cf050a14b401c841b084210945768af3160a)) (q (ReplayFast.packedGroup 6 0xde46c64cff86ea0e2c6d24cd180aa3c7265ac25d12a1321612f825d10451dc66338c848b6b1d443b885b4990b38842988d8698cf319c6428cb50a662dd265acc670aaa1a8434986490b5e32be65782c1057e244a657c09105962372642c5af18f326bc15f88b8934709444d14c77858226ba633cc670a66361a633cc670aaa1a8434986491c4618dc12c824913fd319e6c386930aaa1a8429986491c4618dc04882bf1175303e6688375199d2fe65fb8d8d06fa32c25fbc38f06ea32d25f5c381071232c25e9cbd31c292f96009807497bf059c0b980c097ab395c73e83771a252f4e66a83771c352ee60c28158971f0154197426b8b9a033c1354b75995e08bc6c34ab9874a3b2a4b1c185018109a606782688f4f00c44b143df8a3e1e9a0c9c3df03251c2e147870a84e3144c138475d8a3a1d723a4c51b1571092e7b58e76848f092c123455d891615722f7c0310bdd0ae601a82b881eb147c07a449b831a1d22237c0a5093504b6096846e96cb08a45b24b5783f62d5a47fc11911fd1e2e318878a860f00e41834b6b8c523e4221ac4351f412da60558cfe8f87132c75142ad855a2daa3cec16702e6031a127c33b0682362a125c24f04961f0a123c79d048e1e825b3c2f705fa04cc1754b65810215fc1054b6388e20da2085c03f02ae042a5b0c03b02112d5e29786451e752d2e2a085430d592d260ff853104090e76269872f07392ce609a847e965b1a8434d85e71e712bb602e832c95af05c40b4815a955b160c1b54a958a920cba480c059030523fe0e182a691f706140548182868f0d1c47d8901067e23fa47dc34711f631ac19d8c70868f2a54480834711fd2a5647d8c66868f24041a38e2491ff23fc720490186862402546c3370682366a53cca79066e0cd47424a799cda0d047314a478a7606fa516ca2d050e0a146a84a2d9a5e0a446fe498b931638241488d3293170a1c1428d6692030d1419c8e5e91ff0d1c19e8e2a91f723ec642833718ed23ee1a0833518f121ce0fe8f128fcb0d2c13d47bb899e02ac0c147b9832e0c2c2a88ee48f1710b471a477d8f721eec28b47438b16023425583688e37169428b4715811611d41b447098d261a6c34146df899628b2365c18907ae031a2aec12b02910b0e15b82b5122109a62e6826881eb0cdc7a94047808e03d45e440fb8bb6183a07ac04715ba011c2ae80f5167a14841618f21006a0f7c5db822d14ba1bdc36e80d10992133414580fb028a118421b8bbc81eb15541918f210aba011c1ef82ad09ea2edc068806b15360cfc0148123181e1b2c36d80f515ba05145de84370e85157602382ad0aba01ac0f98a9a8abb011c0f38b3c808f011c2ae81eb166e07d436f82ac8abb011c15685550aba0c8c3f286df80d62a522aec047058613d419b851f1e4200dc189871b0df20ae459b42c38aaa21ca023c55510e61c240f882c309ea0cdc28f80471e4200dc06883130e361c5436f86f90d820ae42ae877d0f1521ce26484cd15da2e5a3f2c02d09ea0cdc28f8f2102f705ec607470983e20b0c27a83370a3e0ab40238555064601ac790803701a20c4c38d87150dbe1b3c3608c0f0aba2a0c31a8eff0e1205143c5c0f5058a03ea3bec4c90996050c5ea8ac3028a2d222f9c2d705490b0e1ef8af10aaa0dec01784f5066e147c79083130e361be436782ad058607ac0fa8b4500d62aa2161c02f181e2aa415c806b16890ae614581a4855b1554156837b15910ab627a8f210f162d8428f833711fe17cc5b987e50b8e0ae44bd82ad0c6a184c299828b16590ab63c58b610a3e3c8427a8337057225ec47f85550efa0c4c38a86c11f5e05f435182a7055a291a15cc8ff1e4213d45b083370aaa1df428f83130e2a1b040be86a305863cbc31a8faf054e0ae450342c391fe3c8427a8b61066e15543be851f06261c543608f2f0c6a0b0c7d747e59e4213d45b083370aaa1df428f83130e2623ec5b2837516e117ce47f8f2109ea2d8419b85550efa147c18987170ebe1f945b384c9099a172c4398669169617ca439c8ff0992132c25a887316d123fe5b887e516ce3c8427a8b61066e15543be851f06261c4c4398b69086e2dcc2e588fb06ea2d9247dc4f5060a011c5f98b5714f22dc2439cb7107222b223f2cf2109ea15545b0851f0efa0cdc5b084cd09960c3c7788b5909921f942168b73051217345948f4a8fcb2d8426684cb061e3bc45ac84c908be2ce4795863516e6171c1448f4a8f17133426580d1019e2d9c5988b588efb00dc01c832316591d0e3a1851b17911d0e54d80291e5e07d409186350f151c265568029181d13d627a851f0dd113d637483031e1e104427a8a8d0efa1c543608345008e2ae426684cf1fb11ba626684cf1f5513d660684f50a0a132c267887306c62f4c1bb8ba48db30a3c7ce44f58e122e94384887309e70e3c5f244f1883a17e204fc991077a262a023c5370a7614e40238a8d0e122dd429d8539008e2a3436c8b6305161f94035828f1f3d01ae0fb8f98808f2dd429c853b0e863e7c7db8345005a13a42788123008e104421b842d06262f7c56b87130e36034439986df07ea124407a4047824614e429d87431f3e07d47db8345005a13a427984f50992132c2678b3915ae106c0688313120223ec47f87130e36027c36f86cf01ea01ac095848b008e1ba25bac5390a76) (ReplayFast.packedGroup 6 0x389212ac2550492223a419c8cf092e134c3a6876f106622fa7f0c42b09053f6612a824912c13d9e12a824912ad1cfe7b38468884f2d0c03e842707ae3d0403e8b43084e0f5c71a873e8f073f84456442780fa109c7a084271c6a01f439fcfe50be3159c2df44279c6a2d0c03e85a30b320ecc2db8fe70f06229c45788bb116e22b4052849709a60e74454874f062a0c5c39f88b308b20aac45888ab062217c421383e510d11e0e27d86930d42389432485330c123f64100820708c2014c05e80bf0f0604740e74fe79faa0b1c49dc2bf12753f964a7899b849a26924a0c99b12813f8e1eb85be9fc30ed44574e35859638d27eccf09171e080a53cca791caa0cec717499b849a266a7aac943076a2502663ccc71ea926864a5824d13413f56446824d114d3d9e1fc88689eab36ac0e98dcc9e433dc47aa4933892e24ca663c1e703ba35c25a1c83516863c8412482bf108d20d65a18f21057e20d25a1c257168532b66638cac9687360c15f8b429b4b182c6d24f21901e0924408491b8b46246a6dbc4ab1ecd360e12888a6996b0b5c10a49ab8b460f6a48dc3db0b7d20ce2ca85ed092e19ca411c09312351d663ac882304aa093441948238eb2208c12488248eb3096c12b875892eb120c21584be926725d4339492f935624cc49749ab81da03bc515493381e224ca48ec9ab123a24624d5c0ed01de26aa3aac75509a5262e4c58cb51b0636da2bec04b1f6215f40344d8385120a446c14e1b866a36523c1c5030a0213fc35486a70d42115406f86170f0610326c6ca8d1b5535fe0c287ba9a4329e47224a8d951a363a65ac98b1a4128b65168d7e929b25347a58e1b196933561a2833f1b1526fe6c689be9693229c12988b893ab096412488cc8daf1b5c643407d9faa01f44208ea309fa13ec2d48f210be702ac0c483d3018d01f62688693108201f4751822b045a06745a484fb0d423dac7ec806f13aa08040e78cd5198e17cc08e846708c218243244fd989f607fc0628c2b19c63c2479b4fd584b23a8a7e8c0d5023d3a8e7518c789f9303840c14fbb91560aac45449a7857e0ad44d34ea384a63a8c7dbc2bf13293da67b4846898d33074639837d18d13eae21784549f43094c4d04d858a7e0c924d1c13f026e1032420cecb1b0a268c4204f9f823a0a9a7cec4fd0b513e4621c83e89e6f0ce46764d8584b236120d2c0390349200e40186ee9e4b005403a4ead9a1e338c19b8cec9cd7324472983391cd539de7dd86f28daf390c19c8e6081771b5c05d4ab58a7e2ad2710ce7b1a1e0ddc7294e1581c23c925a4cf4b169132160608e15018925367a5894c98cf3cdc2ae4b4980fa078c4a6ce2112992ae601a8a5c90cf117408347719d5a32144a6825b108117ce27e84fb0d42014c10a85f3039d01f6433807d15721dc46338b4900de39dc4eac56b13a93aa622084669cef32b427e84fb040208547b581cf05ae3b0c198824a96933b2c55c4a5188d2119c215845493af04dc30b48679e962ae242cc1f1102b07646b9407d80fa2ae215dc867102a0aec162885890cf219c04882af103501f627d8a511e962d244eb85550a6201f47848f911ed60ce47548e7693af1a4c35082070a66275a528c0c51d950ac6158809114160aec46e42b194a20b1415888ea94a3294415789129d9709647654d7992f20aac4b94cad995a35e2754c22f1d5135fe6d18d1b051235fa6d4cd97197a0ddc6d4424b9f22092c19b8db5045e32c27c8ccb3045e3682756c2591d592fae5f58d97070632f27bdcdad045e32da7b5c2591ed53d2e12c8f4a9ed709244f74f53827e0baa67fccff1b52365c1b98db29e970954124895e9b37017c0e5409f813e261a6bccd79044232f2656c22f044632b2622cc451b36363a6d2c69b0d263692649cc7d19260cdc63a4f2b80ba113c1984f2585b209ea790c24913f93c6612489e29d97095c12488529d5b095c12a88309c5b16bc7214d579aae16cc2d88d649aaf35642d78d569c570f640644e1583120f626d7c461081a115255ccab918f13606029805105512fde6d782831b012ae67158ab91c3615ac70a4ab99c363b2c7568bf71571385670a8ea3058a38b25fbc5af17ee365255ccecb040e2ae46dacf191b693ab64d482bf1159388649d82bf1c4106fe75681be9d973c842d88eca9e4336d42d98dac9e33368419b8d969e270ce46ca4f09874a017c1974ef188ae0caa765c5af1b552f960058be49d47094c4534e85989a0ce46d14d9b8672366a73bcd9703fe312c19c83431b4236b41d2805f1e392fde27e84fb0b520e845fb4e5f856e22aa716c253134938ae29885331c5638b471ac2c1115138b616286a10d26192470a4e2b8a6214cc35086930c9222ec35086930c92389615f80909c4309744464ccb9a2232941448cca9c37094c12e89389c2b024416588a89c1305e40604dfd867e0d147164da5895a1a0a6c6c2531335361e16088349b0b094c12f883298ef037c2074b7583e63c223b8c77116ea319e34986a10a6614c44ebc64913ab0964657477198ce1dc463b89d71b0a32d44a6856b13a932d615e89ae93af1a4c34d8d850a5e1a142c98cb50ad6275a63bc6930d361a8429985310d0a19246c389d598ee27526c3c5330d421a4c29886490b26275e4eb82c113652476078891c9acf0e843454d51886e11a267fccff1b26)))) (q (q (q (ReplayFast.packedGroup 6 0x218410181890d42242c2328e0908a9242e101824903521f840ca83d3118a13640c4869b17be030423f80a71eee2ab40978835012224ac15f890b0922038a430c7e104060f4c45485491e12081241ac2cb05821fa646e8253117d0fee47f8a0c840711a423387e104921a8406289eb13f608e411f8585040602ac1d283fb018214040b481850fd2294422a88350e120ff40208861121f083c17c48cb9196243a430c9eb0046218403049fb849227ac06284670fc206ac1ec83fb818a1a8405583a5018205a422a83fb061e1c6a465c253119509c647f827093f328343e088ff14611f063e0809105961ec2479c16911e527de11c823f05da086a4f8c2cb0582235a3f0c24913d603142db83d70d42119c4fb80c102d21f8412489eb0b6e168c4f88a9500be08124f8c46908ce1a841fd87e913e127de23484670b42168c350817900b20fec3f48455061e27c679c89ed835614d24f5c199032a08e2101c5a91152080a49bc23b05ce086a101c54b040524ae4958253126d22a6354869b0d4e1a4c5a58f9d1151100634d86a10a26179c2008022918b142446249398d521a6c3538693127126f62c18366935b394474883371cd1269e05583d89343176c781494787960edc416472d8d521a9c39684a31d89016602c832e9283161410b493d8112060a49ccf29039d177e2a0854b040909262688fe70bbe134412488c9858222fa2efc249119d059e0b385de906b3eac23347e99eda119a3eec43708562cb23eac4af1f151f4e0b488c88f131e2433847cd8f2e0a923e5c4991e7d1cb62c282148497092c1158eac87f70fec22a46e39bb2330a2aec4a90fd113464938ea30faa15b42d0859f00fa1a4c35084d108ba1cb42ae86e28e5b01f44938ea30faa13442b685a10b46167c34985990d42192422c86010f9a1cb43e5872f0fa5134603e89271d461f542b684d1106a3f8c45b84610b42168c2cf87dc89a301f475187d50b42168c2cf84d108c21f6c7dd859f0b46168426884610fbb269c3edc6a111fe3b0c08e8a950f2611523eacfd50faa1d6475185a10d4226841eb81891e421f6c3ee48d1856a24f23edc2a702f21b2a3eac7db1faa3a8c2d189270b32250422c8947058e24e439789428fa71f543e985168fb73f542688ea30b42167c03e86a10fb61f7615a89ac8fb724743c9846111a23e7a3e6c7dd0fb63ce23e5c7cd0f963ce24ddc5491e111cbe1de83170e5e135a4cfc5410ae51cbe3978f7c928f251c126899e936729e469049ad932e093449e4945832e06540ff49338a0e14342d449279fce38d445d4925894e3b8a48fc3b708dd06c60d8803d01890f1e30783c6923b0a941518119039523ce0bc80c891a3366c43448c982f2031a462c50f0b5122e634d86930966180c34148b1832e066c15147478d361a4c342468d8e8e1a32454c5410add20ce129899c8fd7094c4ca471b8b4e1c6a370c8b9056a26ea077c49501de134c092c6e102491fa61ff8b388fc722dc16589d28fc30c3c18584548fb30b2c4de479383360c3c2f285168edf1fa43f585168e5b1f5c3ec85168dc71f843f1851686930c441a4455d8c021922236cf131b3d0fee1fd8468884f247445488b101e622021f2c6810c21025e1248096873303640a4c4390215025e12b884a80fb01f42d1869b0d26025c0a4839907ca36943058683090a129c2598ff11066092444188c90132319a1f2c07d1686052404b83e507ae23121f2c07d0292025c12a856912660e660a48097084e09244684149812e109c03e85a30d361a4c45e88a7115e05246d2860b116e1dbc3418485094e22d4237872b0e96134a0a4c09700fa2d0c21388bd123e3f5204bc72d04921cb403e8b430f26025c2b485bf07ae0ecc2d1869b0d2616642ae89450c161a0c24284a7096623cc4f889f9124e0d4404c812b02921b8c3958745073211b418a831707ca27dc22c8869141923ce16588f3125627ec04c8eea8abb1cb403e8b430f26025c2b485bf07ae0ecc34d869313da25143058683090a129c25984d313d624943a680990dca15724a2cb4300fa1e4c04b891f8ad216fc1eb89328e5b01f45a18793012e15a42df83d70766168c34d86931f6e25143058683090a129c25989b31eaa273448f846f02561cb44d686e5028d3d5616584d311e61d2c7f789ce936723cc16589c4928b15a449948f38d261a844d944a3810a085a04bc8f3049223cc03e87931686168c27e89411fb23e2c1eb8da509460d8c04b824d1ea9025e12689451292025c4a14fd980fa3f642b38fe49fb31e4c34986a11fb2182c3248fe49fdf1cac2374fe585963f927ecc79312671a4c35089b308d123ce03e88f31266159c33949338f261a4c35089331367181432449338ce623ce16389388f27109c3c98249057e279a3c9c2bf136517c6096879308dd165607880ef1245109e2f8807d168616541eb88c5084d17c603e84270be2159c2b486728be301f45a18fe30b2b109c03e85950be223167a08254906709241db88c48edf0edc1e188f28be3165403e85f10b2a109c03e8f410ce50e761db839c8ce70b2c7ec4595884e01f41d985b712663fc441986930d42165424b84d30e9a1dbc7f786729fe309244654833884e092449983b31066109a499c07d0b6e109c7f3893304920afc4f049338d261a842ca89331fdf17a43244fe78596) (ReplayFast.packedGroup 6 0xe3c60344ef8a562a7c4c844eb81a21074274c5cb07e9082e040820a827304e4073420b89de13ac27481bf837e082a277ca5d10061bbc27787010415200e4018a5c8c0318243008516a05b06140ae502b8a8a0caa80bc13d202d40a63228468a04f14bc2b750258d6e1acc3085023886e299a7c6d0110a2e0d6c24047379f1a00d406787369213130c26282cb1211408625f8f78a03f04fc33282e6a03b2fec20d8bc6a03715147e550198a5e1832082c14d0209405e09c8022a02b08ac356501382e6120a780c13f1e01404632e86610a2d403e05583ae9dd314a4774500d81160da25b1c1fd0ae91de60558f14880f111c215847116c6143420347398e721de23aec28f0eb903f62d180fc9dd310641898ee907df130c26285cb07dd402e8058bc707122b6a805c38307022c0218ec4c7098a0c72804c1eb0571401e0fe9005807a01e23a0c04b063d099e2968266888b135c3a08444a00717fc302871aa0030c0431386ac954702345514fff80be3ffa7fec5670ac2145a74cc6250c91335674c81ce98933ff414882871a59208e04a882288db312466a846c9fff15441974c499892310419b8c429ffb34641448d7c9ff7141427e85749ff30d2c13b4fa78a563e9a7fbcd611a920dcc6aa45e18bc217743564ff58bae17543564ff38a661852310c6230c42145a7f8c3d10b461ae42e14fef8d5e1a0a7f2c3d512bf168c437c6b10b8120c6229805d0661097e12f895f04a220c2426c86f10993f6619588c510ff1534356486b969615ba42fc87d10d5209643f885e84bf097c129882488871f0c32c84430d053f56283856e80ef015403b4fbb8b0e0d8a7dbc6071f5712cc3444f9f8d361a3c2de4f9d8ad61594772422b8ace1584772419f8ac615a47724047808e2bf207ec6b50b8503de05a822b033e019a001c0fd000603da71cc5450ae5245e0f285ee8ab7012c2d7851b03e614e419f855a922b245412989169b9b03440678df09b6f15041aa49fd951e2ee425f495d93fa25726cdc1d903e237324b0c25312c130f62c28c3c895b1acc25645ef8a4e17ba2aec65d0ab933e632c8db699e318c47cf4cd98aa2366a5b5c11716d515e61788578952b1f4c153436f874a2a521b6ccf106da0e041c4836f19b10dc6006801500f1089e1138231045235da113ccc5044e32c21b6c36d06e20e0c71c436d99c60db467c4f7d801e005c03c4f7b80aa2a524f7c98704ba09344f74f6d88b23f2a7aac335068238621d4c54907522e3a79fc05319193cf634d86a108aa05c423f4f13883a33724fac24d04ba27d2362c5b7018911be05284c708de04ac36240c383120f4c0614e6d8a9607224fec24d04ba27f26b9c585047531564508253111d25e64aa825312f116d62da84d2987b152c2d4494f911a0b2c4a74c1f983e0cdc614498d868a0ce4736497b809a3a024acc95904a626320cfced1033d07d6068841b12f507560fa81d51892078461e41d583d6075462a41f583ea077c0f48d72991b152c0e54c3b805a23b261acc8d186230d420c8c3a991b3c4c212841b19193c4e63a841d18d93c462e685fa9e13115423149918b9617ea4aec99104a62572775c86908cd261e4ab8253130d12b625684e69dcf172c762c037084a23b240dc5e510351b4e369819e9d2300d46184e698a4a3bca681cf7b045a340c1158f7a9cbf32b426847d98fb2397c45d4a4f81be1022161c2c3149e0b2c4744d5d9aba10646a24e638546047a675c33919d50ff623483fd08cd293e1618a4e93b709444ed43ff87fe12fa71ac2f31dcd38962c183a106c533d635486a70b0a086c6338085030527fe12f89fe8eff129c34140e399ea038c3bf8391071a38e2704c2a514191f2e04987ca9bb306ac11f4da58332065411a49e98f2e21a20e0c04d03811e2621c8468813b1e2404e484993d221226c2c5b30b623a52690ce4509b23942500ce8709b23a4a437c25f10dd27fe1288a0090df09444fa484d90de094c42649e984be27a205dc0bb09a5080e10189ff0596094446449ff9c4a27fa101c2031025206e072840c9027204c15f82c11035204e04882cb10253226622828d16db39147318339191127e642a82c5103121960268d849093212443249e984a227a2424c2531091217e42f884690ff097c5b6485f84a6217a42bc85704a621fa43ec25f13f121ae43e886a93ff0944467487d84a6212a42ac87d10aa09444ff487d90aa21f240cc81904be094c40848199032094446649f984a227ba3edc15d087205623eac7d508c9080e41a87db07ae3d04101859f0b4201c43508a0d11621b2c05389f88fb720d450685a30b3e16843ed8da486430cdc19047db906a28342d1859f0b421f6c10180bf017a283412481ab047208fc5a186a90d4e060c16e8d209b4b3d043edc7db08cd28b619b8a2c9a431aa4353890b18ce3cf24ebc13b13ad330e0fb82a698cf02244854b43823a119a596c19b01c2185a53cc3771a9128c62ed827893f710142f34861967e0bb47b14835906a2182489c05b1271242e2c2821a918b152419548a982d23822430c091057e242c48947e1802e004c00481c31d4a0182101c0c504061f841e988a9040e080c12481a9032a21843f083d3115223140c480c102f202a47bb80e50d521a842ef892b9e220812430c7e104060f4c4548861040d242e12988ce90c3)) (q (ReplayFast.packedGroup 6 0x1061c78df5037634b428c8dbd06fa37b41c48def059a37ac14f83911be6010405b8b8b07ba014c02f80c109c21e342e48e9f0e3b161c23983688b933fec2bb83d506cd0f761c78df5037634b428c8dbd06fa37b41c48def059a37ac7b7829f805e07440fd81f918b635f4025829e859b0e7c7ff405f871e14646de81bb1a5a00bc6fa804300a6316c02f81d103f235f414fc28b024603da02fc05f071e14646de8f1b1be9017e1c785191b7a017c02d805306fa37b41c88df3071237bc6fa81bb00820c343f0829f06d226747fd429f871e0df46f683911be60e246f78df5037614646de80410a8e34b401780b7171611ac23884731b9a37c414f83a109b20f8c2dc90010aea14c47c48d7d083a172c27482cd0f4d0a7e23a84730a8e26f41ee83db0b72138466a86ad053e060a020c197061a05cc0bc8057010e0e8c2e4847101ce008c7c780570a8e02f40e581f9008114661c781bb1a5a00bc1c48def072237cc1be8ded031e146404383a30b920d9c34584710a0a37546e68df100b202041848deb009a001c3828ec08a330e3c6fa85191bd60134508871d1baa0df46f683911be6162c0468aa308e60e246f7871507420e5c29f80b717163fac10b82e7046635f40e985ef0dde1afc192844109b23a7c233471d871e146438e8dea94230e3c28c8deb06fa37b43458dd50e3b3b0412087030dfa076455a4519871e37d41c48def016e2e2c1c88df306fa37b438e839f0a8a3c74387801300ba0d944de84750306138474f8a1083770e3c6fa85190375172604383a306c906ee0dd838f071237bc1c884d91be506ee1c78dbd071237bc05b8b8b072237cc1be8ded037611cc3c68e9f0b9128461c783891bde0df46f6868b07b20f6c6ea85ab016608a41208ec10e061c1c13081d103a615d42988d7c8f1b16dc1d083d88da3141c27f856e837706ec2e4d03108d106ee1c8838f1be640c425b8157096a1abc0dd86990c761a120ddc38f06fa37b41c88df3171602dc81883891bde389425a86af037637c41848aa31baa15fc0408229096e050c0c7830d0d5a161c33a8fbb06d237e41cf8013003a148c2e58deb1eb23e7429f83e30eae02cc78f86d118b6009c04d41bb8bc206ea28cc38f1bea40c41c48def016e2e2c1c88df306fa37b40cb85470a3237c423881bb1c4a13fc2f085dd0b72137c2b7878d096914661c78df50b9214622fac4731f7514661c7837d1bda0e446f98b8b016e0e246f7902f18b6151c8188a111f7a40cc31a838f071237bc05b8b8b072237cc1be8ded0a3214c47c485671afa1364323863f153a0e840f4828d0d5a17bc23986f5096a1d7c33485f49f7b0e3c1c48def07223ef46f94a11871e0e446f983891bde40c4508856b1f7928461be838f1bda0e246f781f91afa08c481a8547032e40c418683911be63efc81b8ee52022284281bc0b717163aba81ac4d11ace08e27dfc1d1071e07e46be85ef0de61db4377870106fa37b41c88df3016e0e246f78547032e40c418685ab0b7216dc2f18de702ae3efc28b84d9097e117c0cf853c9f7f0e3c6be82310a4e0df46f6857b0b16165c6ea82390cd2297c16782fa8b930e3c6fa8547032e40c41be8ded061a02dc5c584f709da171c2e58fbf1bf2145c79985c90b06161c1138d7d1d6e15d42b7860d03a216ac3348e770bdd40ce2b985b90b6e40cc2c390011e3540ce2db85b90a8e065c18686210a2e3d64356865d0e1e0f4425a5031871e0e4421c8df2a05f00ec02981fb00f140561cf832e8f4f0a443d34fd18bb23f26238840c9f7f37d47c4c52f1bf127a64f48ec29eb31abc2db90149e8b002c01e8f729d8309045b24e6388e210d229ec4cd0a79377e28384ff0ae934361e8873d8d16099226ac5cb01a23d12214c4d508521cf43a647cb87961f2a682c8730471301e27d85070c2924f6109808512792f2e5e58d1319ca0e046824387903621a21c2c387070a338a5e5cbcb07060e3c7434bcb9cae0e247224bc5978a0e0c1c78e82978b394c1c48e40977f1a8479f82a6977b15b42df433b9c26384419d8e0c976715942b58516975b3f440c14ba78a16140c2b74ba187022ef25ccc19d189237e41428d4a970f149428f85291d292dde1c1838f1b592c4e731818295b3141427e856e952f0c0408a8fc9133b189c152499991be05624cbcf390b79089e1138ddf1b2e0894671426586da088e26c80e28433063c02481231f1102de56c82650432009411c80b703b607741118a96816f09945bb8bc5180e2d9438187070dfa086410e802502fe05b455a8ba11eb22e9c1c48bad073e02dc54b80c1016a3b0413040b784ca2ddc5e28c0716ca1c0c37e8025156a2e847ac8ba707122eb41cf870704320874354869719a22efc2de85af016e09824cac39f19a109965e282ff1fd60992111c873177d08665e282ff04460864132cd0d174d088e5e282ff06022ddc60382231332265c4ce8995147a09945c3499d97320c044cb82ff13322c4c4ce8b8704ca26524cec69f05fe1a5c1808fbf0f462ecc5e582f705ea107434184b313391c3600d800b020502de05980b70e1a2eb27acc37d178934361be8ad8980f00941208b76977b1e141c1837f1a192d863228f5895ef03545b04a9f8322020435e42af855e2122401c803177925ee0c7897a8ab702d42ad4991899a133c815480395ee) (ReplayFast.packedGroup 6 0x1fc6008801900f20afc15a830d03f600863e08513004209ec5cc87f08f4b12d4071472b8c4e330a2d4ce9908c1123629f80d112f510c624682510861123615f87ee88630afc3d2430d856a0c346be43e7891a135a186c2bf061a369c3d283e7086235e43f743e78fee0c2c18788690ff61fbc1f387ff0e5e1fca246c74b0e56247a1f3c7f706160c3c43487a50fe60f9c185830f10d21fec3fb83170f821adc264830d1e021ff428785090cb640042d48351076a0f5c72c43e78fe61fec187830d1e020c5c3e087fd06160c3422e87f906a20ed424683e71ada39626d3c2bf04a21fba6cac2b51afb0afc3f84d7984a620026b7c627054d35b6186830f09b239ca67dc65b05de3cd25eacbd519f638ec1be8ce48be30edc2f84d018d6216f2663c2030b791cbe2ce872e99831ae41eb85c099571abc303865b0d09316e1ec83e3189302ac1d84bf99e0212ea5f6c1770d59069629681a49733189c15143f7898a130c1fb420b8062082a0e6c1f903992df62968a5c838314fc0e04b138c922a9e34c86848be3121c2f8480b843608ea24ec1fd1ead123624e848d1015297e7268c6f067e38a2527cbd90f2e03847584a4789f6141c2b089969423189c151854f123925ce5fc8da89143228415f89729417190c35d49f385f208fa4cac14f01c5264e3568479131d044e089807a931f1784206497984a2255a4b0c2ed1e9d074e4c982a68227044c4bc81d3131e262462a82cb12c1263e66c898e932715343188fca931f2c2c678877293130f542df497980aa01e401e81d319b21112245c48b0ea925864b08992866702ac1ea80c683a7044c66c857719a2256c1ea85c10d222a543b9411380aa044c19981d30a8a334471c89951f960f4c27e8531129a08fc11c80e300f23d7c7a2861d05de0bb416e8f85097521660dc80b7102b0e3c1bb8bec83a7015480281d28f1b116c58541d383a60ccc62a894d06e2015403c811319b21e3467889888f1b1b5405e80bf181a01541988505047e3d1411c82ff05ba0b5c58946fd8d5e192430384608de7022c1b546d58a9a18947e5461d8b120b7c10d43cd9c6e0e3c73d41d399b2074c1e686f2888b078c42c43cd822601541cf832f0a0a0d067af836683a733640e983770df9074e1a081d30da90d0666081e719550cce02a811306de0f5435a8cd10b79044e08986b512b61702089ccd900c60c544f781130aaa18fc2a28a951f96116c4ae81210ed9044e19980550be6257403c803d13de33641a0811308b22052089cc5513de336402a831506621e342a68113152a25e430e8d79079a111240accd913de015403c803d06820ccc2f9846119e227ca1a0ccc70dfa078c1a088148667015466c8cd106662c2c03c803d131d27ce4c48c54931f116c04f8cc718aa2a544c4c2b512f1256e2d18f7a864b3124192409f92ba27bc1de83cd13e6093404f439d92e6094c4a940a5814a16741ce48eb904e09444a940a18a5a0282444c2f90469214e497888901e62372411c68f0bcd157e27e855e8f4f0d941b6476d8eda0ad43d345c9815a17222d9c5ff0c0a145a050c039014116c62d885b31c59028605083128b6339042d88e528fc3062406347a7855623723c6c98f04a6256a3b6ca0b057e23aa38ac2170426162417343338a9a18941994707978a343c5e287071a010abe15788188e0f2f141c08ce08e0711c425d43e9887a0fa237ec6fd1ada07746ca46fd83ce074c6e246f38de6079c0e98dca8de7369c0ee8d6e8dab077465d46c984ba093412d885287770eec4c445d18156029c1b345c986be0eb22c7c1e30ab714b42c7451980ea00f410044318156168c1ea83ac82430f3409084d687bb13442de43259732366217dc47110350b3e108866305d5017e06f84710856293c7e4844b0a1a017a14fc823107109862188fd084530e7c57641918e061c1c1304041871e0df46f683891bde01042e4829f011a37542bf819100fe146c1c88df309b208a42ad8c5b1ebe07442d783dd1b7a07dc6be8031163a0c9437884690d821742114c38f0a3237ac1be8ded053e02346ea857f045201fc020851b000201340258dbd18b63d7c5f281f7016635f411c85af163a1bbc37b86f30e021b543b68a5f0136165c16781430cd20bec6f34519871e0e246f783911be613641be8ded053e021c0458013016e2e2c1cf82cd07b60cb46de8519089e01240c180bf18b5172629d85391b7a0b346f5455b871e010428c81bb1bd514661c783891bde0df46f6829f011a375402082cd07ba36f2192c439085610dc6968df11bf237341848b7c853f0e3c14f8dbd06fa37b41c88df30e3a01041928b1d1afa15646ea858b0e2a14622acc1dd0b5e14ec28d8ec104821c0c37e86c1037a0adc2ac4325808207742d7853b0a360e3c1c48def072237cc1be8ded0dde1bc438086bf0d823b042ac8dd50c6a1a2c7e783971bd60134192844109b2119a28ccfeb042e08cc17343dd83ba3b0412087030dfa291a14fc0410a360df41c78ded071237bc1c88df3059a37ac2d781bb18b60f7414f8b191af90a7e58e81e7053d13865538368853f0b346f58539053d0f761668deb0a7207440fb8d7d163a0a7e37886c10ab218d431b86c91bf106ee013855a80bf1c540c14041871e0df46f683891bde14646de82cd1bd637d40dd85471a5a0a7c02080130395))) (q (q (ReplayFast.packedGroup 6 0xa9c3228ea080931dac0dd853110e606040be816f0d4613d40db82a7161e077c77a8049050605dc06082e915a20aec54942e996fa0e6440142bb89921a8c26780b5057600641f089910772217c5528bd682ef00fc351817d054e21cc0ca869d02ee0ba45c240498ed606ec0ef8b7d10062cd458784f510e630040248b9e85d3036451e82e9041e008c4c88b2c80930c2455b80490302063c266816f099608cc0608b091706305401380b501023b04120870510a2213c1f6800683bf1a8c0be84f5036e0a9c3b581bb10e616045888ab71ada077c449c2ab11252c461478b17157a0e3c593487d956e2f3c19c8be88b0305f43b581bb10e61a8c27a81b7054e132426681d11d4200644c884610822160455b8bcf1ada2fa419c82ab11c916063b581bb10e60a3c58b8a87163614a419c804910fa1602587c6a302fa13d40db82a70ed606ec439818102de04340608ea10032210227ac76b03762df44018b11051e0a0c27a8d7516b20e645ad44f58a6213d45874b118ed606ec2988b7309eb07e42a382ad836600240e541bb8ed62bf4191828f1622011c15684f5161230540dd87a1156d2c4658886a30d2a19240be81b7054e3a82588c76b06460a0429981b716fa200c26484cb086e2c443538bc317091a9e5be8803086e14cc351817d054e0654353869d02ee176c7f9827904ee1a0400682e91d5606cc1088011040a30342844b1196fa200c1f286130bb62e1243bcb7d1622200a3b5cb7d10061324265876b10ee2d423b5c76b16fa200c0238b11886e2eba3b5c76b16222df44018b511dfe19145cb828b166d2d465a88b55051e2c325a8c28b051a2caa3b5c6a302fa06dc1538b7d10061324265876b10ef10e459b828d10ee2e7a59bcb3d15860e3c5a8476b96fa200c3938bdd0ed62cda363c2890d8d35b66b68b2a9aeb14c40fc8ef49adb048c55b4d6b9ad600dc0168a869ad72c5c0148a9a96232cdc1458b10839b151c0e64d27847e08e410882f89a470af415f889699f300ec0814c658a8e15ca5fac36b17552a965fa8bb106722a92630c0311f4d2fd619a833d15352fb629582871e212dee5d58bf316f52ece2e585cd168a2f4459943e18992133c2b683e0975f19147974ba18b9617345db8bd117152df65be8bc907222b725bec38b071a2c0a5b2c6a10bc50ede7a087d10b8104b609683b70e8a1d2c7ae45198a3201ea519c0d108360fca123c497091e28ca00bc01713d6091a00bc017001e01d44a24b2d82fa060403044058cba101459c4aeb8a5e1852480c05d12011f5e3eb815a951b1ff40ad4a47811a162c10b4221836e3ca42a38046800b02bc01140018002001407c4191844206445b243f581a20fd2516c6590d0927964d885bc93af27a47ff8cf093631a8434986489333145c3bb856e81fb15b407e499785e6057a43fc54703f615ca2d9c54910fd004600885b293170044523497b80222eca300c0110c0124c60088f8c923f004480848df8022265a400c011202d1ffe00889988ffb004446f419f8022067a115c0110455188600886208ff700447c347f98022400a3fbc0111ff91fce00889308fe300444eb47ef802226c23f6c01116591c6e008871a8fbb00443ee47df80223dda3ebc01113c91f460088f388f9f004477b47c780223bb20b0c01102c11f060088ee48f7f0044752411b8022046a30bc0110c2d008e00880228a2f004428b47bd80223adc2c486008f6f3ac417c45c38d36170a3dac17517d91ece1d98ba08eff19643bf42678072099a28ac52f1b6d09c628a82708f6300e45be47a98a4240223d0c1f71631091e123879a8b9316942e4472da0162eba2bed00b15d514468058bf48803145420043c78b0a1cb2138c62b04e1093e19f857c843f093c54641938bb2064a00ec7a90f620f1c3cd801d1fca369412887a0803b06540cc8237078e087c288801d06ce33e43cd819703321f5c3ef83511bae09046df47b18f5236943f382530f351ebe6fb804119911eae0ae8e9b01c51dbe05583ac8a070f441cd421f9b4a1ebc281821f0f61140e28a85030a22142c3d582cb0ede1eb43d947af832a066411b87a9033606640ca8dd31aea007c00787cf050a040c3d743c78f5236940cd81970f560f1c5cc87b3856a1f421e3cda50f9e14540cd81950a060f1a3d8c79b032a065c0cc8d75048235aa3d7c79b032e066469382411a451eb60cd819717311ea60ca819919591e6e3d682bf0fd91df60c384af02b51b262238ac48a2702ac7dc450f8c7a190c35645098c46154a280c0110cbe198c7fe43cb8a7e25ea05dc4990796024c05d425f8d92097a23ec48308fa196425f4431823a18c4528430f861e318419f8e12861f0ce419b8c64861b14a4189430b864a28b44c54021830a1f6a008c0110f5e008400882510f35008600880210f5209343d74021804200443e085130a02143c284830b061e1ec415587af0f66094c43487bf0efa2da42b687b70e5e3f8c3de40218f6a0046218802100220b1c15f87c70fe61fbc6bc87c106160f5c2b6834680433654185830f10d210c415f87ef04a61fda00cc6b50ada1922008c431057e0ad41868019002201e43f8802104021fe43fe80190a120c2c18781cf10d21fde18587f310021ffc3fd87ef16d21cbc3fb47fd8ff21fc421882bf1fc62002010c1f700411fe615f82530fdd) (ReplayFast.packedGroup 6 0x1fc41f548778c2e1f7c047481d8d2e1aa42de433b86763d5470e83371c2d1ea67358dfd18e60cdc63d40998c42192204ac099012a2072187c30f0f523832435c5530f81217e345836c90a326c42f1484f8c4e1922425c6b10b7a01f412487d10bfe26c2401c4bb097e247c7f0447d88fa12da3facbd3045e303a3f5c1b7004a05f43df834a8fcb1abc34247d79896368419c8d968f9f1a6434786488f7b047c0be47a99c320d14631477b8c42075a3bbc37b0a2d1dae227832c8eaf0a3c6c446c781b2008a13bcbd904ee045436347518fd626ba398c08b02f91c96400847e8e0b05b40bf80c68dff1a4435085c08dd3037408f46c79ade0a9c2a1856e8d7b21cc4f942dd84720b7411f46a789a21a9c42046ad8a5600d459746ab9ef23faa353c6b90b811a8e0ec81e31ae11a76425824d10551a5611382788cc3161c1b5447b88f61ed2309c91f09010b96172821a8a030bfc28081808bf30f5475945eb822a039a2f0c01b027a3afc241435b86b6198480983b08bab0b5c3cb45c580b6015c0be45b38b9628ca134c28904d1163e01d81828827163c2098d5f083e350a209c413082a352a2c7cd5d1ac51606044817c86cb0d9c1b2858708fd156e0be87fd0305149630685250baa175c2db85b9030114967ea860c800f001c480450f800e16ca27ac0070fad13ce003899889ab001c3de44cf800e143a266c0071ff1132e00389928993001c4c7448d800e2eb2245c00714510fb60038e9e87d7001c49e405f800e017a1f0c00715ed0f7e0038a96877b001c3f243b9800e21aa1ccc0070bc10dee0038ff486af001c7ec434b800e335218dc00720010c5e00388fa85d3001c5a542ad800e2a42113c007069508860038e3083eb001c78b40df800e037a0f4c0071d750786003877683bf001c79441d7800e1f3a0d2c0071d6d063e0038ee0831b001c7574183800e171206ac00701a9060600386ac82fb001c0c1416f800e178463b40499302255c4c2897f0be2260a003c16f000e012457e8f431fa505be0b784cf000e0c0c265839910ee06040be818d17e22c0c5938c1517e600cc2948b8118120d8c040804717fa15ec5b885cb09190636003839910ee06040be838f000e1494181816f0996133c5848abd16a62ba401b8bf3159a30241b2857f008e2bc403f8ac90b960f2a0bec00706ea001c1bb8b0280932e440ef8635000e01245be88030d2a132426686a30c9211842088439085606340be8b211656172c55e803311d905f6003816f009205f4351818f1d8a25dc2c782a716322eca0c7c00702de01240be86a312ee163c1538b1916a90636003816f009207440fe855b168a2c347738b548303001c267816f19a213cc571404780a607ec7b7400782de011c4398007009206045d58bf3044e08e44d44181800e01242678a1709960d4450c4047808e3d0c5d8404797920e2456e400782de30345d28221000e2f3c5d0804916fa200c26484cd099e119c2308635082210e42158b17176e03440c08afd0a3a17e43ba873315ba0fcc023802f062e0c6c3fa86bc83032df440184c9099a118421c8b1708562edc068841108ce18d40b78c0d174a08840038bcf1742012426584cf10e6060459e8319062e0c6c0c6852b006a288c2fc87750eae1af42bd807f06ae2fd20c0c007179e063c0b78c0d174a0604156418f80921a5435185eb15f9060626784cd009228841de816f00c615541a687250ea2135a041c50709fe15ca003cadd16fa200c21b8047175e0dec0178006808f020c0408b7a800f2df44018b1f176e03440b78c0d174a2ebc023804d15fa07840c781b706121af400386ef0dfe1ea40e08b3d052a14cc5c585db0d4e184a0b7c1df16fa200c7ee8181153605bc55b852b00922df440184c9099a2a1c230846703ea10ac31a8aa90b9617e43bd86f903c606920c0c16f00922df4401869509921334351802b03d2077c0c08f0f082210ac23386350c92264443e852b1f4a2e842e5833917b506062648ed303be05bc0f4804916fa200c20884390ab62c5c5e7812302de07a402484110ab614ac7c081d700961ba20b7c16f15162e4417481230c6a012459e818115fa26443228b4116aa0ce45d98ec485d32e4431a816f1516012458682e907722bf44c8864516822d5459e8bb308320ce461d43b982de1554074837b15850e665be8fdd100507d65be8803084a106c55b8b1f155106060248b7d10062cf428f834503ea2d1458f8bd116aa0604599412b8256122a191c4ff0ae10ba65be8803168a2cd458641d78056075c1f541818a521b1a0b7c2e903de077c3518695172219244c88f0f0c6a06045be8803087235ac215816f0822012426684cf1136226444b887d062e2c6c5ed8ba50a5213520c0cf0f16fa200c21c8d6b08560ba420881df0092132426681231ada0c8c58b8b211322172c0c08b1a85d32a6c559838f1505060619c8b2911d905be0ef86a3030200640b7418196fa200c787842b0822077c024817d0d46024450682a703f22bf41918637156e2f3c60080d107bd05be0248825030213240b784cf1c55077e26484cd03be118215dc5070c250ab602484c9099a133c5128317145d088618183051749077e5be8437100506ee12085af032105de0048730809301243b581bb0a621aac34e869502ee08840fc82ac82ef01240dd817d0d46)) (q (ReplayFast.packedGroup 6 0x6dc012805302ce1712052c31501492a562e281ca94a7016452982c8952312ec0714a5395222a5c54a85b714a61ad40e885610c4e159c0cb825906023dbc00a8a9a94a72a5435a8a910bf20f5c02c8cf114a52a6e1de891c952b03140e88a910d6a17043138f3f15292a5e35a83dd80b20f72548c05911570b1c15988aa95170dec7d943e7914e22dc45783e71169294e163872f8e5e22da51ec49711791cbe45988a7115a1cbc457499b867a362a22fc63108bd0b26164899a91a323444464a1788e612d20efc02503bd2656777899493ab00740ae815f00761ff24d7c171011e1efa045c01b01161ef2448c89112df0b2c048496586021efc011817d01c20aa249ec3c702f912f625d845d097924be400900c8f7b07a43de460d86f618322f8c96512d225c44a985f112dd24ae01b8c9691f70af416480908c5318a412c44818902120c2158f2691db007400886848843108449e45bb8d2e1aa42dd44318862119a464c08b10020daa451ce611c860cdc741488386ce0db23b5c883181d001e003876b02f9220e1be8e0e8dc7224416088a28c67150c319406180c21ff22cdc59b11f20adc47246739e9a214212bc6ff0549095612a8283051e34c212acd5b0502380a116c62b0549087e6908f651a81043661a8343186a0cf47178d3d083a389a02cc21d00b204343ac405980b2087a10ac00d0779084e1bd8a1680b301642b6810d04ad06c62c68516821b04341168f4a821b095435a80590ace08b410e81b10b6e043411680590dc6087410a86731ebe23b410946738dc6087410a805915260fb20d8c0c50b8206c47af89411cbd04360868cac84ab08b4339825487ff0ffc25d459598ba37ec19c8df681e7165444180f3117d14a6294852d1cd236e2425c2eb0cbe26ba3efc52f06f6183a317c70f1ce20fb2116c22d043d14f66a783391871144e32f866312f5096617f81810493063c29e422d84b2016411680c50b7208742b6824915261b8c656821503020f5c1f5c4670c622832197c8c9119d096611680c507ae01642b6846703f20cba116c21d00b215b41248cc100b215b40fd84a280b3016412c83eb022608b47b343eb80b2096410e81ac84b3096410f8059043a0fac65685130bc6096412b451397ca25021f5c05904b2087c01e821d036a214412b42598a26087c2df825907ae119c02c821f0b7e02f405f881d043a32b40cc83eb02fa047412c8a0c8a27096402c821f03ee16fc1eb84a388ce0cbe6788a0c84b3087c10e8acb1096087410f8acb00b201bc35a82590402092c31e86e305ee0bf43f8818f030a32b425186cb036e009410a84a3147a077c0fa811d0c02118212cc21f00b201c410e81b510a1092e2a786490c4e073a10ac5890429087e4ea82bf04b104de3328f52812f087c6c68e1b1b3d01f609b817d01ba0baa02cc62f00b2005c10e85130fbe1ad44c585bd00fa168c7558009012e0cbc12547df80b2095e12b88128a27016410e82070eb10f1e00988fa842b0b7c10a41af87323c9a02cc62f043a2a2c0c2851312c62a441e381af09f6016454b43c7952206545ef862f103a2a2c45483170dc608741e3884b040a0bdc3ef869b00fa1f4452982ea8fbf1b8c548862f0b7e2f7c54581850a26258c49587df11523a9c1eb85bd0bc61a44528492b8c5e2a2c0c285131ffe08121e3c21d15222f7c317881d151622a418b8963030a1b8c49784a3078e0b5c28285bd0d2224aa548ca8b12c622a431785bf07ae061428986e3043a32b425183c70a0a16f402c86910d6a2f7c4548a90950f2a1c34a4a9188ce29442348455085e3a9a545c62f0dc6087454885bf151601f42cf81af1cbe085c009836f152f092c7b349e58d6a2792549c16d02fe0302548c62f0dc6087417e8207032a212a545c5bd0d620bf22e1c68f0b8524be1098215001613f47554853925e214c4814a8386f63c0a4ddc007066118be54883011d9603147b58f4b0dc6092c3178205158a26ec16686310cf2038a317cf6b04963b2c4548a9115160c045ef80c50dc6087417e82f712c60c5c1d3836f065e3ffc27d862f15060b540c083d909be3a9a548cf6b1e96092c7eb82049517081c7a54a87853a0812541c69905b60aa251ec1df06951f7e0ca80a7007e055c3ef80db130b0d9407146798cf2261212cc2591e3128a6315818094471a6416d82a4849728f4117ca29183e0d14675422d849608bc1168a2294f312fc25d842b1e0128f611787a894671abc18d4a2f8312119a4bec2b512f9288e5118cb09453335c670833f183924f649e8e92944b1084209462d8826109474540e781ce008a29ec65f0a2d058e29e862d0a2d02ee0b180ba944732cc19b8cba8b5316a42344a2194fe10fc50cc44908cd04b624b812c88a31194272845102f9285e1cc843e93e700444d849af8cc6145a4d4ccef19ca0ce461649999546038a4c9c41b084a34224c8c0df1e4d263e64d8ca90832328a4c2c67f0301260e53c8d5489bb326c6538375193d062e0aa84dd03152606287832e92ff25fc6a38c37067235324bfc97f068a0cdc619497f98620cfc69e462b8c5e18ac28b4977900212024abc5870301049609284d6927b10942118e4e92030cdc67748fb8036047a476c2ff07d91fd66718f3718551b8e10e86e3148e1fd244dcec308cd225e2f1884090fb33c423343eb82e2) (ReplayFast.packedGroup 6 0x85412780490d6a16f433788a90336262c081826f11be14cc4d841038c4e040c00a879082072f644d840498c9a1ad410a85bd0b3e029400c8f9f0cde17e40cd898b049e0c0411c823f07fa0d443718feb0baa0614005801300361784081898103962f640ea85f1009211b44bf829117a9085632880190c9a189c35a819b049e0c0405285b70302089c28087f70b1208e410a8ec88cdf194432686b50032189c1278301014a19bc2de859f1ebe22cc371c23907fa086a337c6b50336262c05285b70ace060411385170b123412328c5bf0ca221cc0624651814a066c00c864d0d6a17042df85670fa209bc2cf824f018a22bc11c4417882e2894725464d849e10a647d8891057e1b8a1fec23905ae08fa11acf5b06e208d417183bc87ab348c4b343cb8bca268c3cb4395871e352a1a4c46707fa21a2168c8b10ff5093e00c80a513d6093c0378071069215b435a85e3131621442cf860105a211821a4c24f00e201bc00c846705a302944f58ec319e21e84023823913121fcc4eb424f814a27ac00c88a9049e15b44ce813f0bc6081c2cf8782852f0b0415f8904849f006406283d508ce11a46788fff0f1622a43188a5110d210bc0e28441014a27ac0e880b313ae0a5c168809113e21ea44bf822f005e0e3c1c88c6f1c9a093c71442d185a20b04182c2bf11f10b463d4897f045e0a3c1c889ac852f031436285690b72096200cc0191419063e7f5888881fb08cc5ff4019831e04fc0c7856d15962d9400c80fd0d6a178c4c5859f0c020a5c1028fff1536118214bc18f014a15b45658b650032178c2cf86b5131618045de8f9f103a17a4037895b017e02f40e7846104021a343c18ff300fe006c2e385d9052e0a6614c88db055623a214cc2b5057e282214bc0710212018c1d98599052e3cf471280e2852f121425f84b513fa0bb45428233069e22344538299052e19343e283111b7a0b446dd429789ae1d2c260866f0eb61f141888dbd08520a0414b8a0e8533135c3a687290e9e1c8c14c864d0ca21f141888859069210a46e6834d072a0c14017851b0795229e45382b5057e280a453c8d50556238a14cc4d70e961304337875b0f8a0a6418888ef141e03c4214488d940a0aac15f88e490b30c441c947c5920e0ad4526461b94920ad447a418f8ee6063c30d863f0ace158405289eb0f8a1b1454981d68f8b063c30d8645014a27ac67d863f0ace158443982391fd60db44b98bd50b6e0a340eb88590dd5186e35885bd0b3e168473689f3032a11143e2446f85de086a070c0e102f9063e3b9818f08de03142dc86c5014a27ac31f850115260fb42b3861b047e08ec0d985891f89186e0c7846f0d8a2a4c06285b9014a27ac31f8501099a3c6c2b383d50ac20fb4387864505f2258c053861d04723bd45ea861b0dd60a3c14184dd008234d230dc1ef03b2306c30d8c4e88df063c052846f10e608fa237c46f0ee50d061a0836c90b30764012446f88de21cc0c747c9816e11de23b838b071a2bfa23bcc03071e2bca237c6b50bf2063c2b38561014a27ac11c868b01c60db42db863f08ee11bc0ab885888df06047af861c831f029423787c917be3e7c4f5818f047e08ec17382110ee61e0e7c186b51316192430085db1fe5063e3e48bdf014a11bc44682330ee627ac7c186b5131619240c786010f05223623780a505da1f2406283d5114d1f26052846f1312223445987728f8b1f1415587c891673e0c7cc88b28277006c09d8a7a91671ad4324488d847e08e434582ed111911be2378772915f3d7c10d446f8d6a16f42d0859f1f0619247cf85f9014a27ac30088af0a6606cc7ab8ff31eb6002c2ec8bdf08de0d9c54284b51d4d22be052823f04720be448581851ebe0d42456c97d1149229e11c868b111b29e40714477900611dc3da40fd87aa03f23eac7f10b391e0e11c8f071fe51cbe48f85e688ef11dc25d41b18fa206c2346c0710c2e046c06f84548c5b186c61083751855186e1c7837719011676044821a89433a2c3168e47082511be17c890b04750f9e4ba84ba86a302944548cf50471029602c8927014a294c02c888d027f15b456586b1103a3e0c4c5885103c20042052c72f027e016405283d71f16062435c8eb3127e1f8c45687d508ca12841f38351059626944e289cb124211bc4e74351917622f445388af1166220445a89090b3a186c32583510d1a3d821f3c3e705961e0a456c3010d7206241eb8cf10c623b0c22b8869032e151c790881b0bca15a448f87d103011f8e78e8cd11efd0f9e4e083b51389029602c813f0fc622dc49f88ad1fce229c51e88af014a0f9a45bc93f0e5e2da41ea80c50e7f011c678901a8e5f04fc02c89430b7e0ecc1ea83d71ffe24fc7f383e787ce1cfc39748ad915a0b2c4e083c313a522b645683c3116d250e09f85bf07ae21f449fc13f0ce701643ec413f94a6016435a8673032e04fc2b685471e36159c4a88cd90c4e2da44a1893b07ae16dc4a5831b04b2247c49f812d129124ee02c84d10b8104fe33981b7004a065c35a893b0b7e0f541eb8fff1f06178c4c588510b3e18042308a9b1d86047443489d70bb6206c09f8ff3040e2a9605f80bd02f92a6e489893908aa014c2ec8ff3040d19ce52980590ce615b444646739276080433982049277294c02c888d927622320b1c16303012a5e35a898a82cf))))) (q (q (q (ReplayFast.packedGroup 6 0x13f410d410986e20422023c09f02820f5c09280830aee21cc1b8804709b2191422d8f27024e2564096c4a10826108c20b4127824e078c68e4127857a049a092c1471f32050404f807b07a604b444a8124825b051c0a0809f09b2138c03d83711ebe0f4c02380bf017a044c180812d0c4e116c0c9818f17b23de442c8264831f26740b8836504c904b60968464828f050404f84d9028e01ec1e98f5f1eb613f40c741478282027c271837102260f5c0a38235085226c47cd86950d46261a11ac1470282027c27184451e5a153c214418f86ce038a0a3c09f00f60504089804709c604b442784648283011c03d8113013e0f5c230837108d205044398645010604b413c86c5073a27bc1888324825b04b47614141808e027c230807b07ae05047cc83cb028d0506023809f08d20dc47af8f7d14fe118403d811307ae25344f78141007a3d6c08d84fd09fe11543248f9b081a1abc552813513460be4405414187ae0e74023807b0226027c185812d1f2a0502096c301023a0b84434412792d6097451540478852117421483d7024e3e6430480470c8218ec4cf8f5f129a04b417f82390d9608fa023c1271f32011c1eb81479f2a13820a0c4451131049e0938429008e21cc03d83d7013e11644a683711ebe02fc05e812d05fe0b743de412d8f0621cc7b94127813e10a41b88f5f008e0f5c03d80bf017a044c3e789b108b225344f7839d031e3d6c27f8f9b0f7a049c35782a90efe1a141798140824f09e44a681270c9a08ea093c95d024e09e41ce894d076608cc0968961026e105420784d7087e1d3424286e5028e0af462a418f86160ff413a412d85f2053c09a8a36824b01643ee404787ae10a403d809f017e02f418083df008e1824092864110fe15cc4cf8b9905d22f6411a894c824b10a4023807b07ae027c09686270766018c4ae839d086e063c22282a718aa043c56b812501da10520c7c3d700f604b44a686270ee60c0479f8f710a0a063c267423585b608d20c7cf45047e0b7c11c404787ae01ec2148f5f025a063c3c1804717321b8c4a6418f87ae01ec214812d031e1386222889c831f027c1eb807b08520f6405e811313620ec43138f5f08b21bf43b98009025a13840d6894d13de0e740c783fd061506b609a889e825b0dc47af8f7d013e00f40d68f5b1f5204b2351c30b073904b63df84ff02590e76351839c913f12a475348958e7a08e226ec4dd13060df41c78d3e90b322441b143cb860204746788ec3154a0f2c66c886885c30f2c552412d817e02f41808627025a2a9470a827b05c208ea12ac89106d107c66c78b77196d027e0f88f5b0a6600f476484291362044c1eb825f201e1f4c27f84fd013e0db42e883670f423c5400d87851b3635bc7a386eb04f20952351c25d10b107c6089809f06da0f5c0f885551c7e097c4a687d3112a08e411f85d110be1f84807804712ba3fac5df85990d460bbc3b688ad0b2616d20f8c09f07ae07c444ec39d11330afc62a43c98d5e192204fc36d07ae01ec382879d013e17cc0c4868b03d201e44a6803d0471027e089807b0fa60f5c04f900f12ba2efc1e4876c813f0f5c04f48958b1608e44a648918b06255a2eac21d0ba9110e4de84428cc31984556831a881311c420441f183e2078c6d54889830a258242cc24d13c5214606d8cf88fff18140eb47fb87fa09ea3fbc3fd17b119be01c866e81331abc04c47f3860228a2221c70f03011056221825d1229087e10f8e3d082a39123f1c4ab02bd1f7645588d08f8b3b0c17d88688f07141427e85728ee73d7c7d482d08bc3178411d46cb8c3a0602362c9f512b11a76019892a8cdf00c401a8c9a8ca304cc2ce45e18bc23faa326c3d9076217e6551901f1fd517c6350869b0bce1c6a2f0d01f17cd17565238cac8a031aec76e43238a0e0c8a268c16d02b111b6283840e88872454126892887af006403d43d59f060b421dbc16902b1089635a850084170894105435b803a1ffa07bc1e501ed0d062d2835a866704547ba426780b2099a0efc1b703bd0866014821881ef00ac07b42c980323212154c2ef195509662558442849f0164268422d8592253a10acadf166106c600c80170361029612d869c80930bbc11f401980320f5c2df801919821b1400c83d7009215b40c483331982167c1a04049803233041018019198201240c483d70dfe1504790877311e60a9a024c01907ae062435c85f90fc6011c02480a4825b36044b240a580320f5c37f8cc11f161ae405286cb13d61f4c05382a90ee63d041db86170fba2dac232404990e60064660859f014a1b2c05386e28033193435a80190c4e0124127812d0b7a168448e412d842a19342b38561014a04b400c862706021b144f581d6842b19342b385610032189c180812d03c20294024824f1b023df47af90070ef6004411c8cfb121504b609680190c9a012435a824f0b7a1684313891c825b0064116811d0c9a1ad42fc81190ac2159c10a85b706361c3c1d985550c4e093c05289eb1152096448f8063200e0d4409683d5057e0af444f43d591b60b1c4b8412d87aa0afc15e889d114a2264096889487ab135c3a783d50e4625a4782896c87ab078c4b9435187aa348c16388d6845b193400c8049133908563e9864d0032189c02482a9008e03120eac2a511621efa081c22d032e0a82024c0190c9a) (q (ReplayFast.packedGroup 6 0x39542918e528a3b146c28e8e56913f32440ed8dce80cf06847688066894312844998694834f0a1c0d3476b8ed62f4a43cc87919c2343c1c58d0a90f321e4729838d1d1d21e61c8838f1c99165e71083cd8b2e0df41e6484f8032213c06247b79ef21eda43ac9e704a6290a427c9a70181211e43c8846904335941c78ca48f970e2c1ba8d528d2b213c34a46a580b22d1a123c2470d4902ee05d87ca903f3c1c17c47fd903e125c410448783be073a073c7fd01cd091e1238487147116761288954810b086c2ce8085127921b64368875091e21ea43cc25b11d5211e413824d108d1cbe44f809087ff12ec1ff872e900712ec400880290db125c2438878892309b443642d985b231121abc49909210416322835681af035c08243e5887a0f9245bc50b152d22d624280e28d8f066c36347e7802e00643f348b38d222a1a228c45114fd09de2ed8276915f0164751487780e221da3f5c1970fd514962978524900b1abc4764101900a337a07fc10101fe008a452c8a5012122ae243890c8eaf22ac3ab8d1682c71a440b148ad83be0a9a455c28b051a34ea453c1c5054d229616588be913f0b2c442489d80f209d2248c49f09212266098808e875b0eb41d585a70661224e5fc82f8911f38540ad486d90da008a43fc42f1dd521ae67a83b090b300347924857800a0eba12ec25d1b1d213e17f8274906f17341438fc3034120ae1f08158901f113c233480b910a0ad449640678056019a3fac9ff10ad1fce22b8a368923124453b47db80123b223cccc75016a33923cac4d90259036e06d832e829b05343ca43078966265a0e3c17302d60562056ccd9038e39b402b83b0800b02b400241a7860e14ac0d38fa317d905360a9814d02f91df60058fb48ed314ac7e181a68dd7282415a88da8d4b091c51f41638d321a8435281628d4f3be4639839118391a8e649898d1c5e0cfc72a4483923e120a2e1c98f13263c4c67245bb851e2f522cbccf706ea33822c0ccd3199d13b6276828f050634aa276cd3b050237a21abc43b1f650d4e19c8c9c866b1f04342432d810a160216cc2d91336310216cc3350686310a150c3b705650a7e48282c111b1029616c82a080c3018405286b9040a0cb422d8351053e0f4426c826503de0892196c061040a10a214fc5c30f3216ec1ab8346844b1ea41178391071e297a0f7c32b065a14141a94095812a0a7a030c0610c7e07bc2db822483df0294030856d08b61ae400c85c11d6623141a881ef09da0afc47542258ada0acc1808b991ade0454112406180c2165c506466780b21a9a2cbccf108c90ef60cf8ece865f11242654061814a1ae400c80170b561bac1e885b70fba087421485690ac607fc18281a9141a204c1498301076e0cbc2578187025e018407182ed05e6265438783bd0fbe1df43f9842f0af61f6c40589a90d46148c1c5866d0b2e337466487690b96034c1418836865f029437583d10fba10a40ff8a0d076e006440983050ac615a42db86b909b20994345870f0476199c7678eb5065e1f6e3fa80b5191e0e34639432f90161a8c1c58c9b183a32fc662812304820cba333ca0d06021f7c17c83331e1a1f6c3fa8093016a325461c8667051e248a3edc7db10170e3c1c88805816a31ba3edc9a90d460e2c3368c9b197e331414788048d471a8c61340619d3a1f6c6bd80608fbb016449347b380b2360a375c6eb014a1e1635c877384061702375c0a50dd6377c35c8019002e170475987d10a622252375c6b91275029605284a30dcb1ad400c8561923616f22a6c4611302115226ac677099d0eee193846084fb09f440742e385c61352052c4a3003215b42b0854d06022e646b7862719e219140b88169022a26ec112859f0b4616dc05281ef11d60eec6448ec90016220a112c6b50032005c11283bc8a9b128c2b682b283df15340f781d918a60cd462846cb888e2312362c33518f91a8e05a8ce90672337a182c9f1060a0242333cc5704823162326c179135d18ae6c388428c5318ac15f86288c8310e425f462b81220b2c46d462985822442305c019002e3fac3148f328c130ca401145fd8c06182c28b45f79ef20be22ebcb99056513b615e880c814b0294276454f8a9e0a341418c3e8a9f317c13f8c4c8a9b07640f78c4e89db25e441542bd84a2223a159c2b3057a1baa1ddc947077620ba270ce7714b90b8621e82e1034913562c48666876f3ffc1db44a180f209e2121c2430761111634084be88270664209441780320f6a209c4d5061502be0578f6e87970ba428b43c38c560a9a1dbccf106562bb42a682a6870b18ac1514371923a3c6a192c5fd09da17da15ec2bf11250ace15e82c70566234a185c6410c76075c1bd8aea85c3175c33a8aea85bf01e413d41058872041216ec437097d0b6e3c287b3070a393c1c48cde85533fbc384886a84bb39141438dee83e32fac0f8423582e20eda0a7c155029e05f20c9c3c3147503b6076839c831f200424141478c4e25920a0c0191299049e48f847e824b13ec7a8410984f624cc1de40e198aa097412688cc813f008c03cc0dd01c1011e1eb80470076027c03d80bd017e04244398f5f06e201e467c8051129a07d43c18f728213011c01d81090852027c03d80bf017a011c01d83d71ebe0dc47d4807919f201444a681f51ade10ec7cd8aa502960e7470f8f5b0476) (ReplayFast.packedGroup 6 0x60438d86fd070e1b2c1d5429783ee08fa0bac29f052e25ba082c2f302ea04141e5801d0d5e15942b5833487970bcc0828fab0347036c23441058c8a068c36883cb020a265a1e5c4b30f690c8e3488aa682eb0bcc0ba8531047d05d60ba82f31f6e068c2bb417595423b5c0d18ec9001a05d471c832282eb0bcc1e5817509a10f2e0d187510c760bcc0af86750cf600740c082e91ae60042191c2f306461abc55382f3046a1f8c0d180db010636ba191c2f3046a1f8c0d180db0ae20c8c2a1840d1e11071e33d867506f60f2a0d1c01901b6068c1ed81c70ada080c43741c7838e01844398aa0838f3dbc0048ec91541068e22882f3154223b40e382f308a2168c4cb84b31542257c0d185310aea15141d887430475068e29886b1003a178c11587e5104e3d6c0d1806088a32a844768ed6882f14bc15d85748827006479d83e180f6018211ec15f047a0e6e3be821a86c708ac7cf40db87360f8425884e501b6140c1b1815e8807149c27043ff911e057a1f0c0db09620e6c4cb83e107fd100615d85330eed0de67fb87cb1a8a0de469f43ff81b612c40af80db073613942588363932a056a158c683075a195c32a897a84b3234c0be40db8736139435984b101b61a1c32b87aa81b712c4179824f0f920ac413286b306c61f0c06d825886c7052c15882650d660e6c25883ff1df6135450a8363074611421ffc1811f7613941d182550016122a158c4b104ca10ec21787c30d661a0c15882f307363eec28183e187a621021ecc16308c90ebe1008046875b1f3c34143ab876e21a2158c4b10d11090e0bc824284e71fbc023419f8a5e06040cf860c80ef007c01e81fd00ed089e76d8f79148906de1e88eb2831b093c44b4183836e00940cb87fe828f105c1ec414391020afc48c413d808e0312090c5f30f1901fe45882a30bb6145a036c5d7085100c6337869c803f011c0fd8019031a007c1ec807f03fa17540188239074201bc05f80bd056201c403683010f5a2e640a3835f12f6191c113406d837e0eac129806c80ff00c40238019031a007c1ec81fd0aaa018c11c8cad049e236c4df8c49062a1cfc09083aa806300c405b8fed00bb20544318ae48063066402381fb0032063400f83d9017e02f4158856b0aca18d403781fd00e215541d6805d0e36171c01886690ff204f403f88b907c104f62e3804700e2060c03fc97317aa19bc02c828d0ed100c60cc801907b21c6c2d283b3008e25cc071824f047e04f400c824f00b2038c45a85c70b3218d40e880b302860bb40ab890b09ba19bc03f828b006221d41398b990bb61e4c5ea85c31f4d09ce00c876d0b2616d4375405d808e01c403782b10aca15ac00f8019031a0f641d68199017e02f4139901b0daa1cfc0eb80e310061f1c3f7801b00ba1eea1d6c8f31ace09ce0cc8c49082602342c58f331fd62a8c01186210cbe09cc4fd43ab80321b8200fc0470562007c2b5856506da0064382862e803f02ac02382b10ad615940c6806f00e21e7438280c7030a0eac00d801f0c8a0ebc38d83ff0802116413983ad0d261a8412a89250d7a093a1ffc01f0e3602ac06381850f3a11845b584030752120c2c443af808e0ac438283ab003e006c3b783af0a1a0fb432e8368875f1c143b7897b0b0e0fb21d5c0ab018e0614158804703f61f4c6b7856b0aca06340fe83af0c2e17244bd83ab07fe180425f82da87ff011c0fe82b10aca15ac0fd87d31ade02ac06383af0c2e17244bd83ab030a0ffc29f824e87ff0ac402381fd03f606342b587d31ade02ac06383af0c2e15942e4897b0756191c31081850e0a089c1ff82da8a7f08e4487823e8757011c30b85c90c4202ac382877b00221d1c127865504720bbc046827507563f342f343af8f36066411c8cad0fcd0ac60238019031a0ac41ec80bf017a14fc5d3806f03fa01c411c83af0b361cfc506459b840631221d7c08d15463fb40118a0d0f7e1b7a158c04711f602ac1588203075d0ac60c6855500c60c5439f80190b360b0c09082b091f714fc02381fd0da7217c11c45d185a2283229fc18d00b2011c0fd887d0fb106360c687dd008e07f411c85d101370f4c39e403180621b4c04d404d8a7e01320c6c0470ad615942e883d300322a740718019153a1c3c73887c90319174602385f30fc2029c2e885650ad61adc31f870508860db22e8c7e100322b642e8836c904f16dc0d28a8a901b006441382bf101923e600c89aa91e7151480a48ef855e2092476c1f903fa0182475c03114b9149626c841715390a26322852484d70a24135405d889e0172058c04f0161205e4618251102d04f634d84bb14f20f9c09e890a913f2dd444f48e99e8e038a411c691104523962e8826491c7062425648db80b23e844e847e784a61f9a46bc0c30e79064e6838e4906ee39d208fc3c50325017602e811e91ab094c4ec48d388962642171c22705c606020dfc05900322d22026c241009a06fa07ec0fd05f920ce02c883291a322442e848cd8d16038a462c6450f691d461918fb28a1f01643a843318a1e0cc23dac6d11f6518b63168c688b1312dc16d42e581121ed42c482e4917f395c64a83391cdd153e16c8c89051a153c13f83431bf10e1e1c38ec2917b00642bb48339066272245dc67b0cea1ed2294c5291de50aee27d82ba82c7058c22a44a180f2128228ecb870a3a))) (q (q (ReplayFast.packedGroup 6 0x1c4603c80228dbf192c36f4705857e0ad450346fd918e0afc4ee46718d621b6a142c2850e6d10263388e6680cf30e42048c2a804b00940334683804a1a0a203c025080d170e01285c28ae300942b846eb804a35fa156c0250559135601284d489e30094278408b804a022a196c02506591006012840082c300940b041c7804a071a0cfc025033d08f6012823c851300941444331804a0cc2250c02509410b8e01282e28dcf009444e46e1804a2a52042c02501091b7e012882a829b00940a6432f804a0cba36dc02515151536012854c8617009418541af804a06ba16fc02505bd0956012825480f3009403c414f804a053a084c0250211110e01284428d970094448468d804a1a32354c02515491a9601287bc800f00940034679804a19e2109c02504251a7e0128a828cdf00943374697804a26022e2c0250b89156e012855a8b1f00942c7416f804a05ba27ac02509e913ce01284f2899f009426744cd804a1332265c0250995132601284c8891b0094246448b804a122a02fc02500bd0ee601283b8873300941cc437b804a0dea1a5c02506951a5601287ba8c1f009436f4317804a0c5a174c02505d10886012822081bf009406f41e9804a07a20f0c02503c1075e01281d68b3b00943e341a5804a069206ac02501a90606012818082fb00940be4259804a09622cccec90012166213fc27f051634cc69683371a5d139e146832088ef0094196821a87db00941f642498d3209221f0c00d04da0752180c02505d2077c10241ef873e07ba17fcfeb10d50776215881a83b7074402381db05fe0e3c44f41db83ba07cc0ed8dc483bb31c40ee8c4e85ff3c2c17f81dd18350bfe7858c2884cf0664011820f1d55098e2ed860f0fa2178a10cc56b1419082e030825e841334e464c838f1a6d06e600f80c48267409427340b78b96107438840a582e2029202ec8f907c5009617f80251fd6017405b402583720064099855506021db450685af1f361e8c012830116fe0f8412081d993b20afc46041b983720c0447741b98266155440e4133837202dc0998ad2837308243a980b7004a0bfc354869703b206e41c784770432050442081d10b8201745a68feb04ce2dfc37782410df6082c55a804311e62f8210cc0b705fe1a7a0ecc2090ea602dc18180250d521a5c180847703b2167411986a504c61e8c1c7869510e62c8c6088aaf16fe0334147842501020862352cacf00822e4a2cec14111da21020ecc0250602076414a884911da167441442098ea611dc18082090a623bd447688ee841311dc05b82ff04121a9434fc2391fd60172104c2090eca02dc34f838f0d9630441438b4c8d971d945c9469f959e2afc1438b0488ef007c5494209816e1aa4104847687c3009414a8b9282db00641f0415989b210dc2308525074a148426c8437088e113c22683270d9611f46a8864502b235fc2678f9f07c5056621b8d5108fa0c040b682ff0d3e2a243408131100a2d742c687150efa0562365c8bb151d0dc62a383708d7b007c05380471596185a338cd4f028a33b2204c145191d101e2dc85b70fbd0276223809c82cb2f2c7e78bd4813b10ac204801b080d011609486710dce02743c78a9f008a0592017c02f005200dc60e462d8c5a048c26e469d8d4e1624637838f184d1a1e21684688d07019c25f84b708d229fc35786791459019e21b82dd0cf619d453f81808003000403342e18522148c2e5841d149613aa03ec2ff00f905fe0bf88d08413082417041b78d7206da121c6a10485153653f854c861714bc185466f8d4222ca13bc52f04ed0cbe19781ae843f1e5410f465d8a5620da1f2c1990fa90b8617083e48c971fbc5ef463b8c5e006431d82bf1439192647f80228c77230c12988f68c5f18bc15f88168c5f276c42d460d8aca081a2f8c70d0d8d11be11f846f0471146628c82048a430e7c29244838a62120a1cac39f171d0c861ca8d6885a700e4290805903ce3f6c1698320872b0e5465445e783a2011a2ebc27f07550ab62d182ac8bab1ae466344898c96122476f45cd81fe11a22e4c56d08d1171e03287b28b87176446945b58236058a2cdc69b16722ab22cccf6f00c116267278c8f0672399a2c3c5f1076115e624b88aa8ae31a4434c86a102c1142628485168a0728ec00c885c881b2004206409f83363fb4046809e89e3065c03c829b0e62008a270c681079113561e3832c89a3172c27844b1803222ba241c1f918c90d56297835481f3034436d812301f1114631383c887b707e41e5c7db1edd0eae705804119990e6e2388aa2870f00643b6414182821d6219ac6b10ee1071e2978645086e071c80c429f8b961734702423d84aa006c26441618302133c50a816082630414179823d141a1abc0988b1282670e3c5ce413185e608f450681310cae1abc343823b0e861daa098c23d141a0bcc7db81310cb619d40af839b047504c611e8a0d0d5e0bcc00e86050bfe145c0ef8105056608147db813302621df45dc8be4826708f450686af05e608ec00e86050bfe145c0ef81050566081410d857902661c9c5188bb910b108f614f823c860f229416082bf119d0a7e1798fab08760c1a11ec0db08d20414179801d0d5e189c3248605053e196c32b86750f820cd40e289971eae08f219ace9d1add0a7e08286af0c4e19242ff86051c6a0c04179801d01b6) (ReplayFast.packedGroup 6 0x9c1bb838f17dd01a60e6805d09b200cc02e806b087a0fa41cf83a11cc601a4013815509820e3c5f18bfb172a034c39a871f0ea6054c5588b6f008e0a5c0b180590622271a035c05d028e136402e406980ba00cc39380f1039201ac03440d7899e1842035c5250066398c26184c509820e7c4348a5714b21294083406980ba00cc3938f9701e2072426184c501d6002c0358f7901ae01a452b406b8066072403541dd8d960d9a0e6c02702aa0e3c3b441c9887600ca078c033087603c4019802700ba3e5c2ed872701d60024005803b0392189c0e686150cb61abc51986cb07420d9a0e6c0330a5e302c1a28ab08393176c7d982bb202a1ea2078c027071e055206bc033098e130c26284c106d6298c530845b142901ae035800b01d501ae21a85db01b21c9c6d8863100d60e8426584e30c863da2035c14706ce40943654069873e21a202ec05d02a9010e26d8d50804f05540218bc702aa01a40788b3b004e01ac1eb8a9880d7006439684c70982079405a882d07a220ba013c15501e22cec118802700d2035c00c872d0066131c26081d10bde1bbc35f81c9153201ac5e0852f0ac616dc2dc837b016a3ccc11c883f036e20ea0e4c72d0066046c5d1815316be07ec7cf843709b20ab4292411b873e015426f40f18e5a0554013806901ae006401984c101e22a6401e807316be046c5e081c90ab22de4046868b1ace0f541e885e3058507267cc8032823723b47cc40f18066006400b872d00d62f0447685b70b720dec0e3850516c101ae396833f0a422e8a034c0690a4a1cb2034c15500d2035c39683d300660e8421b8d51099e19d450b406987821cb202fc4a5026a061c0ad402782aa010c39684d9004e00cc21b8033088a2e6a013c027162a1cb426184c100be136452d84a914aa130447a80f11435009e396815500be046c013405f82aa010e5dd8391178d009e5d1806b00861c8437c8027178d010e26384c502a6017c18f8b5f1532010c0fd8f1e804f00cc0138a99093a2cec293805903c5009e01980270096017c39086cf016a245c0348b3b03a23d5a035cbc10a720c7435f8761178e01ac3a48a9880d72f0418e86bf0ec21c8437c85390a3601ac59d823103d623aa035cbc1006601ac2e7415582aa2b6a069c5d301a60fda0b1c0330986130452d878908e6133a0aac0330afa2c041c58af502b213641ba8ae702aa2aec21d84c102c63f1c3e283110c35055656d8155039210dc01941c983922bd4580838b15b5072656d81c908362bbc2be84d900661764580837515ce098423886ed003612d4224867b04a9072656d8b0106ea2b9c0b1c57d0066130c26084d90a4a299c2398d510742133a08dc1590065017e26384c50e8100ce02f811b00660556580838b15e9046e0198ada80bf00cc56d811b157600cc58080370bea10941ba8ae700be130c26c852115c20c3457d815515de13ac774873505c20ce438f8ac11502054c00f8073158d055626184c1085611c4533411b80663e4456a405f8afa00ce019805d8a220e3c396403380660e3c02f805d0bea00cc29184c3098a13045d481dd03d22ed418485cb07de1cd4361871f050e051c1cf8ba302a62d7c08d8aa3101229b45bc88690afe13e429b8539039207e45e0411b80be2ea414385f5006607a40a3839f07420e8c02e83911776077423a834106ba046c253841882370e445dd84c509820554254811b14e624d42c9809314e20064438411b97462ed41f787330eea1cd438f85cb032a21a408d816902c610e42988b150eba2f0208dc15316be065426285c502fa073408d8bc1007a3ec454c4155976a0fbc39a871f1746054c5af86c30b960c2429184c5098212fc4038a6514d621a42c88b9b09f2055429b834a850f00cc1c884d9177507a601981e907222eea0f4c05f1752017426184c108e213642158a6683bb017c5d480330bea2cec1c88bbb03d22ed4238828703ba2e22143c5f5167600cc02e805f175207a45da839117760a1c37a875f08e208c426184c509822fb42c982e914ea29a422b8a6e85d311c41cd82390eb10a1e24d8ec7162a0a1c21982fb171107a61c88bbb09860b8458a8f911735017e1be803280bb10442fa803300ba13640a381e900be2ed420e82e9162910663e1868285d300cc26c814701ae0e8434181571735017e26c80d708e20e8c25b805f02aa2e6a0f4c38f0065054e26384c510c9017602e8033071e2eea06bc37d071e2ea202ec39100672f1c0198be306ee2fbc2908768806717d420f8c0b00660ce4558801f01ae2fec20c837707de2fbc39d8be50df20e3460284d90e3a0f8c02e83ed0b720ba402c8751169e14c45b140d7883e302c01983391562007c2fa838d180a13642158765084a2c944288a410076035c0a981e88ecb130c260837714ce11c45f74033806617d41bb8ee917de2fec3b28769871a30123b2c4c309821d9220fc0330bea130c2608337061a0ddc774841f17de2fec602876589b211c452d4759898e130c26089c307a227323a8c52b03c7078c4754697888e07ba186c337061a3b3418e45f58ea2304a26fc1470bea137c34b45cf8a36076c2e74753898e13140258339063d1d46583838f17991d0e159899d08511cfe11a899c8e6f3a146cc47318d7216f238dc55503b51c5648182bf14551c1638288e70556236236fc1850dbd)) (q (ReplayFast.packedGroup 6 0xe43d886ef0e661bdc36e802b19160e3c612402b8522172c1fa84ef1d7a11ac05140298002136447681cb086e14a421c8411033e15b40158521028e0e5c01480371a3630bc025802d01f100de2b6819f11da072c000802b005213640a383970a4210dc294842b0822074401b817b01723674623804b01f30ce418987130d7e3aa418f40b989b202e407c417b806e1cdc626817b1b4503e675485b2817300dc29085290d861c5c18987d7071e32cc19c8c188053148402c84370a5210ac21c841103a200646208d191b2236646c5802901a2012c65880b501f202e439d40f99962172c1848d9709d20fcc2358aa3047235dc41c879f0afe020418c8e80817300a43678766805723b44b9400191da07c40ea81cb0872067c000802b1d2100060e58437179615b40cf81cb082210e4215843700b21dcc35c81d503a223b42948a5d0dde1ccc0e680011a8235241c48c9a800301640e88a5d0dee1b7437a829101f238f405c8123000107366188c6d039a31d20eac059039610dc21584390822067c0e881ed0f621bd40ea81f9071e07f45e58c23194200e40f741fd885633f20fcc0391cfe321c6ac8e8703df0a4407c41d580b202841c083431872322c0ea8c9483db23b40f841d583aa1d8a0f5ce451c5e0cf463a41e9836e3bc20e5c5c909b2072a0f2c019002e0bdc1248b6683bb00d40ee41af865e06bc2648613089211ea0f1ccbd194e344c74b81dd1a0d017e11c8cad108a125c24f848f107e050c02f883c836b006400b868b154606dc48f81b483bf077405a86ad0dea1d7c1488d070cda1e1c27b80590805077635686f70dba1bbc399829109de13ac2498ebc83ab1ab437a875f052214ac16584d0839b03442e58ea907e506d64368b390ffa126424f887a833f15b40fe819f036a08e40e5846908ce07340ea836d03fa06d411c806b0ad2158c799882307fa3faa0eac42b07f226620e6c56d0ee5072e2b68784836b067c0fd856d003206d4678866708cd06d62b681cb00b200640da827c8397067c0fe8d030ada1f620dac1b5056e27041df83cf138a06dc4e941b5936a0efc1e789b7036e26e20cfc19f0ada1f720cfc1fb0ada07f411c8d0d0945054614584e68297006431741338472249a049c093026615b40fd8019029611a435c81b71ffe1dcc26c81508297024c099856d03f6006421c814b158a054602c862b0b8e1a720a5c43901c6016422b82db059a21fc3ec409383f2024c0db8894812707e42b685630032005c3c4846908760ef42338017047e08e40498a0d1d860ff417c41338ada0c12049c14b02a2024c2e2832d1686073a049c14b02a217142e6406b833e01ac099843b086e0064322815f00b2050c31580930b0101ae035819f833e07f409984370c8a029611c807f8ac614bc16d80e3040616e41bd8f3280d704cc0cf8645003206d400b8b570ac6115c0db8be500d61ae4203807e80d710b421b86450a5e01ac30184f305ea18cc0528984836b19145ab887d0c8a19ca0cfc52f0c8a104a099c645082e06d40e59029036e334400c80170a5e15c435c85630032005c322852f09e607840cf85d90b6e04cc0b483d8839740a435c864509b21dca03fcb570c8a14bc2e086a10b42167c03f41b58ada18420cdc6710c21058e14e81fe81bb35146a483911935030e0da86810cfa19dc02c80e305b6030c17781cc8187072c0da85db1c2a1a040cd879704f6293c00d80dd06ca058c35480c3073e0d220e5c1d505de1a0452781cb133208e20e5c5db03aa0bbc13d800d01ba00540da867d0cee066c29981b3039607746b783b90a3107762ed867d03aa0bbc13d801b0d02293c0da829d04aa038a0eac1b50cfa19dc02c81cd849e0c6c49341cb91da237a0dac1cd0bb609e40068b5d05de06d416b8cad0396181c5ae82ef0fb1072e2ed827916ba0bbc00d82f10d02089c393867d0cee066c02c842703960de20e6c68105b5072e1b48e2509fa05820e4c88b058222120d1c1df0395058e33e867706361fe4330415d874a0caa069c06b01a50116100820700a6121a012c025008905560128f92827f00943ad40eb8cfa19dc0c0406b82620164075806b0c0e249a035c13f01d601ac35885e30db63402035c1a300d60554075815d0cee057a0aec0eb027e133a035c13101d62e3409f806b03da005c520820703fe151c185902682ab04fc0758675099e04c43ee407f80fe283209fc131049d03ae098806b1082034c09f80eb0966068a075c06b01d621020a9c6c703a903c607f846281d7034c03580170d620ef438485bc81b71abc15840d380b204c40358771066a0f74098806b0ee2093c00b822d018f0d8c1f6406b830a036c42780c701a6055c00e84b300d6011c05e86de81a70614069801d1af60574139896281a70bcc25840c7818e3a9c5ef801f008e2b2c13940c78966061406d884f003e011c038806f06b61a0433f85a8815729fc33c406b830a031c05380ab05b612ac3d340699cf239cc7ef8d5280bb14bc1bd8516806716e4479839f002640ac22681dc804f11340f7402580ba009426c81cc804b01740a381cd004e0174019806b07420092013c1cd01a603ac25484ab00d201740138155006613041bb838f17de2c941cf847117c6407452a83370512302a075c0270066130c2608a5b0622408a069c14700b901a6034806b82aa) (ReplayFast.packedGroup 6 0x5c1038be51f8e13d2057c0a31f06029447f89e500321ad42de85a31f3e034c27f85330402081c42c8a4117ca02c44a080af16ce1cfa057c0a300320a6c13d81f5030e1582052c0a30032005c069804708521ad47c18f9f116e27942de82b30b3e247430085db1fe601840d1801313ee0502051c00108520284000804700c2034c05180af0c4e00040528370815f02bc2b38001008e01842a385a30b3e323437080090ca206cc4ca8236815f159c000804700c2006400b80d302d20284051899d014a32343e88009002609bc48581b30471029631385670d6a151c0008019002e0c6c48f82e3079608e2051c001056502860008140812b35bc1594093800216fa03fc479047901a62058cf11db5013e02780510299019e2c9876c80bb017c0a3801f11522f7c37583a100ba007c00c80e31e8e2f5431684dd051e1fa2032c0091271017e0c486930d42007c060817f04c9017600c851480970e840a3403788fa038a01ac6cb06be1adc0a340338002081a018c0af076100b634c86250661001600283b111321822015c23f04720bb40ab80299fd6038a013c2f907fa0bf2001c181123e0952000c059000615b40168003005600a400088ed033e15b42b181d10032005c16d807f01c6080c2dc823900ba1b2c0138407082200c400c80d3028600cc20480670672028404a8cbc80670e2c1c78037197100b6101803480070164025856d11da00a40018033040600042b485630032005c1c5837f19fe00b46d6404b833e23b401480030066012c18a838b0fae052a025c1b70d7200a400088ed0ad2158c1c58cff00963682019c0030065012e032832a806723b40008db300520e3c65c402d8b7200ac016851714421b2a001c02903a2017c3d88003071e0284015838b06ea1bbc3998001033e15a42b68563009610fc23484650d7206dc2208069006601962268f1d0026110a025c0030052074402f838101420e2c000819f0ada012c3b98c830d720ce423384471cb9012e01481d100be000c1c780a107160dd4000819f0ad215b42b18019002e16e42db83990a2e0194025846703d200ca025c44708921b2c0254065805200040cf856d08ca111c019405f805600042b4856d0ac61044096820308d2119435c81b70892060438780e2809731fc19c8e5a806733a419c869c80070004001803300563582019c00300520e340158ca6804b0e34689400383a200a43d886f50ebe1bdc36e8001033e10840508003004a0e34689837306fe07740198dff1c02381434b859480670d6424f8bec804b1ec437a875f0dee1b7437780cb00720c0c6478e931c0e0d645f6826904d6033c14281110049000e0e880290f621bd43af86ef0e6623b429480010ad215b42b1800308d21ae402580331d263a2414880b68097006400b80e50f26167c0d74033805207440008421071a03a4476819f03c5000e0748029000215a42b181d1082210fc0508793009600cc0a88002806700a4000819f0ada119c223858906fe0dcc019404b8ad2158c000843f0f26167c2f280e511da067c2b68019002e1ae422b87f3123e06040b186328067006400b8001077a067c2b684671ed22884223886d0dae01942dc86cb1901000e01481d10822028400080e9087e1ec437b86dd0032005c1de819f000600cc22b844707f20d5c2c4403383a200a43d886f70dba104400180a10002006400b83bd033e15b42b180330b1207a42334033893e2382016c21308d100a60498029033e00bc02c80e9000223b42b4856d0ac6074400c80170b56080c07182db0b7202941de852900661a9c1c8805f1962339455c84230522077c33686f5034e1d7c016403391da029400082db01c600cc014819f1b2631bc66f8e511c520a4402580a2814b000416d85b901c615b410180930052067c017805911da158c0e88019002e16ac2aa85e900fe017411c857b0d9618640528d9319be04046ee84030bde210c0c886ef0c720914380878102aa0832052c5630ada080c00c801700020b6c2dc805d0af6024c014819f005e016447681d10b560e4465884030cd2101a049c059005203a400088ed033e15a42b685630032005c7278c7319c6080c07180b5028a0b6c2dc805f01a60ef4052814280bf006402f8f33073206d201bc019002e16ac33485fd0af6100a01ac56d033500b620184f70af617ec3c983aa8053067c014800101b900ae0cf802981260182000c8ed033e15a42b685630032072c21c80010b7216dc26c802d005230c402c84dd1936148405a84670862182c11c827c805301640e5843700562f5401681cb085610dc01581d10822000426c80290ada067c4768439006a14a452e86ef0e66073437b86cd0a4238bc02580350f321d9a015c1d103961044215843700021364014802d0ada067c4768439006a14a452e86ef0e66073437b86dd052200ac01b85211c4e012c66e80a3824603da01bc02d039610ac7248e3306fa3372016c02903a2072c21c8001005a016420880a1033e00dc290853d071e0d4c60b4037839610e426e802d839610dc0168bd5033e072c2088437000200a40e88059014200b429088bf071e26a2016c02903a2067c0e584110856000426c80590f621bdc36e86ef0e66051c01c802b005a0e7c0c98375071e33ca016c0390f621bbc39986f70dba00ac050802d067239941c78ce6805b)))) (q (q (q (ReplayFast.packedGroup 6 0x2f9404b89b30a6610dc2b882d111dd025e3838637068e01645f280910f4216fc01e8059104a215409782ae812316fc04b8059068e0db411c8be50b161b8c41289f704fe3ad405c405980b20d1c048900f0b4e16943bc8047159626c44f985f305ba0b6a048c3470962006404887d311461c1c42f82390b5e02663d08d6f070d02461e283b511fa0afc51340819c7a0e3c67e4059812202643f085f3014e01640408132813302441a387a1141a33c423288e3068e1f8435e80f906660be419d409185b610c450640818076220a029c50d04de086a027cdc71bc233942ac8e54809b34441c78e54807316bc02c8c78800f016401c80071b7200f4023804d009e01d4420818d00a23e0c66187d8809f12c4026c04f0c6a001c6dc80390f42076c6e88e950a7600f40ca80531bca09040268293025e33c46b781bd17ca19343e986fb04521d8472b8faf1cdd01360038db90f4237440298de5048200e402789e511de1db46c28e87017a02fc11d804d05da1b9c1d5829503b101360298de5000e36e40238039009e2794477876d1b0a3a1c6898081047602fc05e806f0f42374412087cf0356076c0ca858f064203cc22c806905f205ec33f8099066215ec0268e6e80d31fc403e86a480a7001c6dc82331c45013e31d80071b72011c01c8e950f4237445068cf108ce045465785571b0a024474384d9060e27e412083d3119a379201cc00710e636e2012c17d01be1032003c5e71796395c00380251d26136403d8d13007239bc1f185ab00020b4c74a403982360ddc73e40079a26395c027801f1d2a2f2c02380bd017e01c458e86f70de21c643608039066e39bc5ea8395073e141428588c9000d00e61d98d131cae00e40ce8529062610441c68bd51d26280429084691f8239ba027c5e71cae344c027832100a6374402a8e6f0a5a009415c86ef0dee1bec38c81c1052a0eac03480f507062f2c74a8a01008e00040c340698642104420d80691d19013e0278e93004a395a076c01901c203b420a41b1803220d20d7c2390281058e05c8bf682af055c146816281e703cc37e41a78cea12e20d1c64500e604942a1854101d5067e5ea84dd0db2165a0cdc6a908963f1a04ac0950851064e3558aa2832327b404c4187803e0f8a07cc18701f105762a4815c82cb10b40b241839df60aa2045c1950801007600e8490810f021c045417b8d5e0eb2026c059009905960bc85c282c70a0c1478d1482af0c8414083aa82ab05dc00785f082a70bdc06982f4829b0d1c26c822481ef0afc44540dd83c211ba01fc8cd0471003e0a988e9001e054c0a6803f047208fc005858b06d2041c7c88eb5085e03742fb400f801e10a201dc58b06d9003e01d803f040e054c0aa814d0016055c00780e90dc6226a007c14d007e08e411f803b040e07fc2a38155001e03dc2c2821102a20be207bc03b007e081c0aa814d001608e4000800f04361b8c07b815f904a0afc40c4157807e05340aa803b0016054c43381ff0c7608e410380010a8e0444074846f0dc63b0c56288d710aa20943fa85ed01721cda0aac2b3007600fc103800903fe151c0e74153829a00fc015414d82820534000884102820534000850f057e06fa0a8c6270ad6075a0a6c141007e00ec103414b803e0516000807a828715941854135820e0614245412f8c4e0b42016c6af158a00b40c18e9881ab035430b80c0822b00042ea41118a5e02da080c0611c71013e21c804e80431fbc05e80210dbd03e6257812e81ef267431383e10c2e22a2074c50509fa02da02bc05716d90376357877e8007191c31f8002819f0fb405b40cb830a2a3205cc28d0bad02de2ba80010add02c628983ec815f3b3c07186591545029646e859311c1028e2a2807386aa00045b0405783d60d0c3624005816e02c402b80a31f3e283405c800513d20bb41078ed8800b02c405c801b01463e0c052805700e6081c50688ff003206a410280b7015e005c1b783b7059a0014119876a8173034c05180a500e6081c02b80b70162283476189a1040a07147c188ff035206ac7cf80af0032005c13886c7004609b44eb89e9073e06c42cb84dd0db20592039c0a31f0602dc05780b100ae029400c8be510b201cc05c820100a60a5c52082ed141a275c4f48ec3023a111c1d384690fee053c21f40b9835207dc2e8407381463e0c0588057014a0064398859f00e502de02b80a50146175405b407387f62f9428c807313ed02de02b84668163015c3ee40af814616fa032c4d91511015e35a80a50146006400b8f83116e27942de859f0c02019402b88ff015e1df44fb81a902a502be0518f83014a015c47f8065116e279400c80170d6a16f42cf86010b4616fc7cf852502be2b5c176899d0f2e176c1ff81870a99015e03288b70146279400c80170d6a16f42cf86010b4616fc7cf80a501a601140d58ff30352176402b820512b62f942da8fc70b36038a02bc0a313ca034c45b8019002e1ad42de859f0c0202947cf80451fe617647c18fd71226115402b818708c1015e05186b50b7a167c49c8057122601942d1817d03ea11dc09a86f30476053c071406581461ad42de89e51f3e029405780450a663d247558065040902be45b80a313ca006400b86b50b7a167c30085bf014a034c0578263133a3b0c0b88169022a02c416a8eab046a002c4a081e48163) (ReplayFast.packedGroup 6 0x1e845cc82df0aba01f4039801909ae1d2c3a28247010a164c43a40859426194c51a407d803202cc039887509120322039c50304a62782033c037008e02f405f87f100fa21da032c23b006f026c0cc804700de01c405e80bf00e60234551802301aa183c08b846108ce10440d6863509622a8c023806f017e02f4038809f011a162c0cc892f00ca11cc06a802301be17ac7e7803700b6007c00c821d0bf203bc0ab863b10ea019c0038ead053e31846da4065817a0664023807100de008c05f860f022e037c23f868f00c901ce01b8199008e01bc03880730c9620045484073803201cc62d805b003e26c4023801900e6080c62d40738d5201cc0a3803700b6011c0378071017a02fc00f8f2b101e113c27d85050aa20eec0448439018e021426a8a791112085a063cb990f9e0ebc1f3835b046632d2044c43f091a2e641d782d5167e08cc4ea40738332016c023806f00e202f405f801f0032037c30b8089065a01cc225846713621f3c62d897701b900de0cc805b008e02f405f801901e63fac01b80df0c2e0224196807308961c24791816f01ba1acc62d403781e63fac06980c704ca29fc53e8feb006e319c17240c781e63fac05e80bf01a6163c02d801f087e136429280f5018e090c1e440c781e63fac023806f00e202fc3548cf51daa031a07ac05b017a02fc06980470962163c21f852509b2007c4f680f31fd6066423380f50d520cb417f87ed089a382207ac467101e0474373858681e712c40cc804700de01c405e80bf0fe204cc107871081bb20c4229846c8147006441940738856066a032c05b003e1a6475c405b814601cc06e805b00ca157c092804700e202f405f80e307ca02343f540a380e61e840514073803e0ebc032805b032a14cc03940ef85f21fc407e40dd80b6019477e40c9946a094c4ef4065808e007c565863d0c8612c4032845d086e10b40a380e303260e841cf86cb047218043d0855280cb12c4023801f159618f4321805b00de01c405e80bf0032301c24580c910021aa40b28f2b00ca033c06581270f6e3762067c047017a02fc2928fc706ba1a32032c26501c6019434d8c5a8193032413287a481932a8c712823906f63fca063c0191eda316a051c2390961016e0d886af019e1a0402d80e30c7a1b2a02dc1b1018e1e8402380cf01862e643028f4905de1a0406980710c0e17fc064819500de188407587f900b62324071405b817a02fc023806f00e20ecc03180190d5209640878725130a0f1c22d805b0532028c382849502561d54077812911e1033e05e80bf008e01c40d880c70c0a3d24064819500de08ec0678267041e1fc41088079126d033e0d88605018e3d2411d8607017a02fc069858f00323fac26e805b80b6214a064c6750cb619dc0718feb0475031e258823f04721a041778028816f006446540af8cb60bbc3f240ad801e3eb2051c80b057e0aac44340838e5e072416280f680e703ec2af8385141901ae0d1806b0032191403985410a1603a428381c70a8e150c09280830c3e09dc07a40838c8a028c0358019118a119c3c58a0c80d7068c03985410a1619140748507038e0b6c04184e500d6210432280730a82142c0748507038e151c2a188c5024a115c30f82770546021411d4083810601ac1f1408380e61504285864501d2141c0e382da80d701cc2a3806a80b7094c07940118a8e004405b4057807608e2024c1970a8e00443e08f6f00260f6c23782390b0a033a018c547002215ca00dc05d07d9004600d801106a215ac182401b8a6213fc27e805b006211bc00d87fb1d862b14298823900923fac2b580010406099462d403180ae00c202dc219056500c60188576809314c4024405789fe1abc2b58f6f1e36284400a827b0cb60bbc342401180ae3ffc562805b03f6151c0088483032e3f5c08e808305de02b40a880db0b4a03140c58477047102b61778ec30f2e18c400886d11ec6080c33c812d087e03144264083890608fa02bc011090608fc041805b03f6015c008848305b214a40cb81050cd20bbc4f480ad02d605e4063863501b626743cb828d00ae074410e81a10dea1d7c7a3832508220c44086821f08c102b6177808300b627a40fd80570022120c16c8529015e02b44128a2f019102be0e8821d0cd218d414681a1104a1bd4064875f03123cc4192408380b607ec02b801109060b640e885290a8e087433481cf002a08fc17782750a9e068441286f502ce1d7c0c4811f141a18d432e8325062237ba02dccd9002215dc35787830a8e065c31f8f6f0012005402d8747100a215c32d810906e1016e7b7805b002a00442bb808305de09ec4ce82b2815b015c14682d8802302b400085470062004405080af1bbe3c6c7b78119002a33ec13d8256815f000405680a11ede004c78d862707b60372008c019002e0044088859f015d031e23384ad08c901ae0358060815f006400b822b034900460088110806300c4056c00102d900c605080c700023cec298823f0472151c03985b701a6061c1e880af0cf200c455184a70d0500c605680310c622b120c3c73d028d031e2db8019002e031a02ac055066105f632b865512f61f3a099c2ef1a3d04be04b863a81f33b6c3cb8cf1042903d61518a0c817306140b980a7015203fc0ad40978b7e024402c88408123016400b8347012200f43d085bf05b6)) (q (ReplayFast.packedGroup 6 0x4400180190d961aec2c184cf0053009401d843e804b006440d812d0dfa094c38a4021896227ac0038bdf11520044010823b05f206144b186eb02b6029c05c80ad130900862c580e2801b13f42588011001a3bd40158d26801b13f400884b1000e008469381b3001a0be4071858b0475003600680090a1a14140038bdf115212c4167879104f100760038045040d004600e842900220094350801d0962001c00c82b3005222c406187f9115208ec61e809480530acc350891d0a9601b2012c0110c7a12c409880110c0e1abc00180eb030208ec32c865b034e00a200ec0110006001c4a2802f0c0e009400e8460804b01740a1401d800e2514012802f003a000c102802d08aa051c00886070c0a1abc3fc8c4900fe0582016cfff074a0ca4193802c805f0044035801d000e00440018205040e14cc233802f059a3ffc1d287b9030219ec071402f804a000c3438454804b001c454401d80060fac31e8011806a00940018467004a001c2588429128a00bc0698ec319e205540e281c3002227b410387c1035200c4177801d0d0900c64f4839f033d0096017862711620094519817d08a212c400388a900920252017c031082212c40038a0d05661abc057894501b605f401284cd111a10e41f6851d040a3f5c4bf87a90d4608bc017870b008100c601880d3009900c606981070962001c1778031141a05d4454804f1df61f34096404f80622834214800308be080c33c40318062000c01280aa806312c400180070032118401882b3128a036a018c17b1df622c467880db0061013600186890e8e1a0a022c05d016100ee22c8b3080730614001884e806f134439c84e8806b000c0a3402580ba26c2010c18512c605cc0ad400387a6001c01082c9128a029c012805f006a15ac2b2800304c900d6003802507a60b2407488e4804b0f4c00380210c7608147ff814c80430acc00c80210aee001c0c486b70c4e088c0bf80c0804318ec003814d07a60a8200bc0371b1e008400b828d0069005e0128021002e00e400088248073044c66c820a806f005c01080770a6200dc66c8100806f008401c8021000200da010c5bf004100de0128824804300940af4017806e005c72085bf0b6222840f981e70e3631ac3d08d8e802f009401b825f006e011c03080371ede004c37f83710042005c27e85310dc5005e03080371ede004c00486ff06e23c6c2a38025002e008401d851707b6015a01dc03700a63b240d74037825e000401b8025104a00e60358e45051e0a0c6a08e111bde03640a482da806f04bc000802500420db411c8057047e023437181a304ba209201ac06b1c890096062801f004a016431d4025804a031400f813d04022b2c0108035047e06140b48fff1fae06c44ce803713621fe40134037806a05a40d88025018a007c09e82011fae26747ff80210ede08e402b83fd1fd100d6062801f004a1e743e986950c76025c7ff83ae804b031400f85b11c82011c0fb8dc1004206ac721819519b61f4c2ac8ddb00760f0c1c340218042050400081b9108100867218e410b7e00e2003c4b1006e08e43d081b100b6007c0238071017a02fc003848b08b201bc565855b0b1e00dc07f88990452193c3e784391672034c039804500420afc2bc80b6804300dc00f863b10f2008419b8de31cce37242ac8ce8804337747278dc30ab2337a003c1b100e602f401b805b003e011c565806f00e2074405f80b30042116401287ef01961aa401a80790dd221dc278811b00aa0a3c003804d0c76013c1c7890080ab18ec02a8821066e353c1c78c9c80ab326c6928d491a5206ec6a34035836201cc022814700b600d41cf85bb09b900d60128047036200dc02d801f136201cc0ab87a1173201c4565806f111a032c24280450766006462d834f05321db426980350e9a1ebc3948283009e0e4a012c1b100b6007c010845900e602f401b89b10f9e011c56580bf004a1abc22883c90646015403486e702a606447f7858d090a0d3c02d801f036218ec03980450766018c00c82990eda135c3a7874d0e461ca401a834d0b5e0e4a01ac035199620841c7828f000d00d62d78337000e0a0c6fd402580b6007c22c80450f9e011c565803700de01c405e80bf00fa01e430b8065010e13c4012843f0f2e03e401a82fc804b10ac01284ba80cb02fc05e804700b6007c3e7807d00f22b2c01b806710ee1b9c17c81710e561d5a012c18f06ba051a010c1b100e6011402d801f008e2b2c2d486af004a12fc2308a7f006e011c0378071017a02fc3f78021029e1674047844f019e12d2012c1b100e6011402d801f0b521abc23087cf008e2b2c0378071017a02fc546807d004a04b403280a2804b112c2f2802480fb011c00f8acb00b613b4077815680cb0194023807100de007c56580bf151a06c4039804500b616a435782f9006a1c12022c0bd006e016c00f89b10f9e011c565806f00e202fc00c83d308ba1adc22d812109b212c409a831b049601a454684a1008a13b40d5818305f101ce00c87e900e600643b682b511a901ce25881b100e600d6023801f159602fc05e83df0c2e189c02d87cf136200dc3f882eb00ce1aa4137829b006a04741d7822903561422039c1b100ca011c02d801f0f9e26c418d86b7159602fc05e83df0c2e28cc01b83b301660be43f788990d520d3c08e84610472) (ReplayFast.packedGroup 5 0xc04102861900220ecc00c8627039e3f5c0bb876d0532135c3a580150d4625fc3d4828f10ea16b4335813e802b0024313888c801f003400486a10d321a4400884cf0d3d003600382070012004c214400b801a003c00584b113d6001c5ef88a90012177434c86910022189c31286231db6006c102820713da092c00a83171e4e103c07e842b12621784240401b8012004e31382b2801f002431f800d8012000c50c400b8022002421686a10d32035a004c007007200240088003000e0064006800b097e012c25d85210e061044235847303021aec31a863b07da25fc11787a9099e0e3c351851d051e02940918c6d01a200da005c0090022000c00580090022000c25f400b8856002a006cf470011002e449876a8013038c00684b113d6001c5ef88a90022000c004818512c61bac0ad902d062e029c05c836b001e008c4fb80ad080a2aac23480111fe61f3c4bd8ed6801300340038bdf11520044258800909f613fc00e8021003614c4012823b05f210a43e782eb02aa004c1b4822700160a9a009c0130f2204ea012c00315460094233846907f21aaa012c01b001214c400e87cf1546001c5ef847f003612c4119808d001214c400e8021001a22a449b8edb054e0554005ccd90015006e004801d00420044258823f047214fc29a861d003622f2010c0110962000c00c81ab13da08fc11c856b00ba0be42808aa2803b0024003852f0a66081c0048533002212c411f8027000e22a43a1400b80160d42004c0091546023400e800d000e2f7c45480110006006401088a70436177c1138665203e3b7407e860d0d750086004808d0566003400388a90206055410d82d701da0822005c00701da25fa004c4b1003a08e411d801105f2008409b8227001a001c4548007114e06cc004800b06ce0e7c1538f6f044a0d42010c01d096208e411d800d06d2002c38681b3004200940038bdf0022159401487cf01f9009600882f9000e22a400180190d760c045118a0c8043007400884b104760be400388a9000600640358a0b0042288c4564021800e0acc1028fd7044a223200ec00d096227ac0038bdf0022145c00e85d9024e2a8c40f823a803b003425889eb0a2e001c5ef8011003a3b8c551823b05f2212c3c98155087d007600680110962008411f802705f212c44f5800711520a94506801d0565008608384b113d6001c5ef80110006009411d82f90042212a012c4b113d6145c0038bdf04663fac08380110006197c17380218f264084012400d81c612c40068021042208e40d4800717be0b3c4f5802b06c23de411380e50c9100ae28684b100420844331800717be0b3c50f823910c2))) (q (q (ReplayFast.packedGroup 4 0x16fa008c0a10b7d003e43980010b31003621b8043142a022a005c0050c81001e00082048007000c3e980c50962001c11f87a10c7606e402c81d300160e1a003c4b1000e18ec1e281b100061f4c062809900060b6c258823913d618ec0d88003027a03143e981b900b20db402b86d30daa0ea40468aa3073627dc2f986790c2e1b8c3208138801712c400383c50c75002626c803e800f000c00b80070006007c097801f00160ebc562844100063ffc3bc85f30bce011c00483a9159608740f8823905b60234551839b0c2e11ac066800d08221a0a006c7b10dde1ccc1f880811cfd002e00f80030f421f4c00580a70fc23c5431d83110122074c506870506da024436a808d05b608ec27084bb08b20d74585400b832a011c30b80cd00061f4c3d0801f00321c1c16d836d0a3e1c7400581d3075218ec188809d141a1db438286350daa133c2d7845908720f245e58e7f1616355c14780370ef211ac25e400b800604ba004c00306d9001e06280038012000c31f80150011000e0018009002610a4001c00d032a002c00486990d2212c400180070352003c1028301003600440c2896311522f7c05380a90696092c073863101e1004600480110029006e00380090d321a441808205053a2be4337401580060faa008c003000e002434c8691001e) (ReplayFast.packedGroup 3 0x140038001079a08bc1668092801f0004002800f0c7621e42cb8bc50a421ea2007c001079a0e240078005000e0b341c7863b18e2053402585e3016a005a00cc14100020f7200ac01501c20afc1ce4015802a0064406401584b609341638014803309444a982bf0579000e001815e802f000c409401580062042009c003000a00f403a87a111de000c41280511ade27e2008c2cd061d001600880190026018c00280830c5202ec409401382961b94008c013003201ec0008be507a21ae42de89bd04c9003e008800f047e003c2df8093003201ac00a836d1fd60b5c0b18846802b024c0d74013803205142df400f801e)) (q (ReplayFast.packedGroup 2 0x140048007002e0062006c00d0033089431d400b80120014019820301c60034071800104063404005819e802f00041018d011f3e024c36482cd01c605645448439033d004e00480010dc9002600b80010c761cc40498ff1022a00240a6845b02b900260098008802f1ae400c400f8002003c687800f0c76) (ReplayFast.packedGroup 1 0xc00a80130002002400282031a02001c01980170016003400c801b0126003c36c8525074618ec4bf80110c8210e4110810a80371a8c31d40198002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26067 : (runProg 6 (evenMask 217) (s26067,get4 s26067 0) p26067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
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
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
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
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h28 h32 h38 h70 h76 h87 h88 h90 h96 h98 h100 h102 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u92 := (R u28 Z1394 28)
  have u30 := (R u32 (R u28 (R u24 Z1617 24) 28) 32)
  have u16 := (R u32 (R u28 (R u24 Z1623 24) 28) 32)
  have u64 := (R u32 (R u28 (R u24 Z1624 24) 28) 32)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s26067 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4412 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z5507 u87 87),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2119,Z6672,Z2119,Z2119⟩,⟨Z2994,(R Z7616 u118 118),Z2994,Z2994⟩⟩,⟨⟨(R u1 Z200 1),(R Z4905 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u28 Z1291 28),(R Z5955 u70 70),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2345,(R Z6861 u118 118),Z2345,Z2345⟩,⟨Z3222,(R Z7828 u118 118),Z3222,Z3222⟩⟩,⟨⟨Z503,(R Z5038 u76 76),Z503,Z503⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6095 u70 70) u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),(R Z7019 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3517⟩,⟨⟨(R u79 Z755 79),(R Z5269 u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1936 38),(R Z6344 u118 118),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u49 Z2719 49),Z7220,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4767,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1079 24),(R Z5560 u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2154,(R Z6723 u70 70),Z2154,Z2154⟩,⟨(R u127 Z3045 127),(R (R Z7730 u30 30) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4934 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1388 u92 92),Z5998,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2375,(R Z6894 u70 70),Z2375,Z2375⟩,(R u127 Z3257 127)⟩,⟨⟨(R u28 Z568 28),Z5086,(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1788,Z6148,Z1788,Z1788⟩,⟨(R u49 Z2545 49),Z7050,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3651⟩,⟨⟨Z886,(R Z5323 u87 87),Z886,Z886⟩,⟨Z2006,(R Z6534 u98 98),Z2006,Z2006⟩,⟨(R u127 Z2837 127),(R Z7263 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3986⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z4796,(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨(R u24 Z1130 24),(R Z5584 u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2189,(R Z6754 u98 98),Z2189,Z2189⟩,⟨Z3108,(R Z7751 u98 98),Z3108,Z3108⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z4953 u76 76) u87 87),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z6035 u70 70),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6929 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3320⟩,⟨⟨Z669,(R Z5198 u100 100),Z669,Z669⟩,⟨Z1830,Z6200,Z1830,Z1830⟩,⟨(R u113 Z2621 113),(R Z7130 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3719⟩,⟨⟨Z941,(R Z5380 u100 100),Z941,Z941⟩,⟨Z2040,(R Z6559 u98 98),Z2040,Z2040⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7355 u98 98),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨Z139,(R Z4824 u90 90),Z139,Z139⟩,⟨(R u24 Z1205 24),Z5823,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R Z6829 u30 30) u98 98),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u127 Z3164 127),(R Z7780 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4978 u76 76) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1490,(R Z6067 u70 70),Z1490,Z1490⟩,⟨Z2495,(R (R Z6998 u70 70) u98 98),Z2495,Z2495⟩,Z3434⟩,⟨⟨(R Z723 u70 70),(R Z5220 u87 87),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1917,(R Z6256 u98 98),Z1917,Z1917⟩,⟨Z2678,(R Z7168 u118 118),Z2678,Z2678⟩,Z3793⟩,⟨⟨(R u28 Z979 28),(R (R Z5427 u87 87) u90 90),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z2081 u100 100),(R Z6594 u118 118),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u113 Z2955 113),(R Z7452 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4693,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1037,(R Z5517 u90 90),Z1037,Z1037⟩,⟨Z2131,(R Z6702 u118 118),Z2131,Z2131⟩,⟨Z3005,Z7631,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z237 65),(R Z4918 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1298,Z5962,Z1298,Z1298⟩,⟨Z2351,Z6868,Z2351,Z2351⟩,⟨(R Z3228 u118 118),(R Z7838 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5042 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6100 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),(R Z7026 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3553⟩,⟨⟨(R u79 Z793 79),Z5288,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1940 38),(R Z6411 u98 98),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2744 113),(R Z7247 u30 30),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4771,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1086,(R Z5564 u90 90),Z1086,Z1086⟩,⟨(R Z2162 u44 44),(R Z6728 u70 70),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3056 127),(R Z7737 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4938 u76 76) u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1393,Z6008,Z1393,Z1393⟩,⟨Z2381,(R Z6900 u70 70),Z2381,Z2381⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z621 15),(R Z5099 u87 87),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1809,Z6166,Z1809,Z1809⟩,⟨(R u49 Z2549 49),(R Z7072 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3672⟩,⟨⟨Z902,(R (R Z5330 u90 90) u100 100),Z902,Z902⟩,⟨Z2015,(R Z6539 u98 98),Z2015,Z2015⟩,⟨(R Z2855 u87 87),(R Z7270 u118 118),(R Z2855 u87 87),(R Z2855 u87 87)⟩,(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4800 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 (R u24 Z1184 24) 32),(R Z5613 u100 100),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨(R u108 Z2218 108),Z6761,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3119 u92 92),(R (R Z7757 u98 98) u118 118),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4961 u76 76) u87 87),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z6040 u70 70),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6961 u70 70) u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3352⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5203,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1840 u44 44),Z6220,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2632 113),(R (R Z7135 u98 98) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3756⟩,⟨⟨(R Z965 u87 87),Z5400,(R Z965 u87 87),(R Z965 u87 87)⟩,⟨(R u38 Z2044 38),(R (R Z6564 u98 98) u118 118),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u49 Z2914 49),Z7366,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z4202⟩⟩,⟨⟨⟨Z164,Z4846,Z164,Z164⟩,⟨Z1259,Z5844,Z1259,Z1259⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6840 u98 98),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3177,Z7793,Z3177,Z3177⟩⟩,⟨⟨Z459,(R Z4987 u76 76),Z459,Z459⟩,⟨Z1497,(R Z6072 u70 70),Z1497,Z1497⟩,⟨(R u49 Z2509 49),(R Z7005 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3460⟩,⟨⟨(R u79 Z743 79),(R Z5227 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1922 u102 102),Z6280,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2686,(R Z7172 u118 118),Z2686,Z2686⟩,Z3810⟩,⟨⟨(R u28 Z984 28),(R Z5440 u87 87),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2086,Z6600,Z2086,Z2086⟩,⟨Z2965,(R Z7587 u30 30),Z2965,Z2965⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4736 u76 76) u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1058,(R Z5525 u90 90),Z1058,Z1058⟩,⟨Z2136,(R Z6710 u118 118),Z2136,Z2136⟩,⟨(R Z3014 u90 90),(R (R Z7690 u30 30) u98 98),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4923 u76 76) u90 90),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1308,Z5978,Z1308,Z1308⟩,⟨(R u38 Z2357 38),(R Z6881 u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3249 127),Z7850,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z5052 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u38 Z1723 38),(R Z6128 u30 30),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2536 113),(R Z7035 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5307,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1944 38),Z6438,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u38 Z2761 38),(R Z7251 u98 98),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4781,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,(R Z5575 u90 90),Z1095,Z1095⟩,⟨Z2168,(R Z6738 u98 98),Z2168,Z2168⟩,⟨(R u127 Z3063 127),(R Z7741 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4945 u76 76),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u28 Z1398 28),(R Z6023 u118 118),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2390,(R (R Z6907 u70 70) u98 98),Z2390,Z2390⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z646 79),(R Z5113 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1815 u100 100),Z6182,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2571 113),Z7100,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3688⟩,⟨⟨Z913,(R Z5338 u90 90),Z913,Z913⟩,⟨Z2029,(R Z6544 u98 98),Z2029,Z2029⟩,⟨(R u24 Z2875 24),Z7279,(R u24 Z2875 24),(R u24 Z2875 24)⟩,(R (R Z4068 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4808 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u32 (R u24 Z1190 24) 32),Z5650,(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨(R u108 Z2225 108),Z6770,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3139 63),(R Z7765 u98 98),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4965 u76 76) u87 87),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1465,(R Z6052 u70 70),Z1465,Z1465⟩,⟨Z2454,(R (R Z6984 u30 30) u70 70),Z2454,Z2454⟩,Z3372⟩,⟨⟨Z709,Z5207,Z709,Z709⟩,⟨(R u38 Z1873 38),(R Z6228 u118 118),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2636 113),Z7144,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3761⟩,⟨⟨Z970,Z5412,Z970,Z970⟩,⟨Z2064,Z6570,Z2064,Z2064⟩,⟨(R u49 Z2930 49),(R Z7397 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z4262⟩⟩,⟨⟨⟨Z179,Z4890,Z179,Z179⟩,⟨Z1277,Z5857,Z1277,Z1277⟩,⟨Z2326,(R Z6845 u98 98),Z2326,Z2326⟩,⟨(R (R Z3201 u30 30) u64 64),(R Z7801 u118 118),(R (R Z3201 u30 30) u64 64),(R (R Z3201 u30 30) u64 64)⟩⟩,⟨⟨Z475,(R Z4997 u76 76),Z475,Z475⟩,⟨Z1536,(R Z6080 u70 70),Z1536,Z1536⟩,⟨(R u49 Z2515 49),(R Z7009 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3489⟩,⟨⟨(R u79 Z747 79),(R Z5231 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1928 38),(R Z6288 u118 118),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2695,Z7181,Z2695,Z2695⟩,Z3829⟩,⟨⟨(R u28 (R u24 Z988 24) 28),(R Z5484 u87 87),(R u28 (R u24 Z988 24) 28),(R u28 (R u24 Z988 24) 28)⟩,⟨Z2105,(R Z6624 u118 118),Z2105,Z2105⟩,⟨Z2984,(R Z7591 u98 98),Z2984,Z2984⟩,(R Z4372 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4748 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1074,(R (R Z5546 u90 90) u100 100),Z1074,Z1074⟩,⟨Z2144,(R Z6714 u70 70),Z2144,Z2144⟩,⟨Z3018,(R Z7702 u30 30),Z3018,Z3018⟩⟩,⟨⟨(R u38 Z267 38),(R Z4929 u76 76),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u28 Z1350 28),(R Z5991 u98 98),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u38 Z2363 38),(R (R Z6890 u30 30) u70 70),(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z555 79),(R Z5074 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1773,Z6134,Z1773,Z1773⟩,⟨Z2541,(R Z7043 u98 98),Z2541,Z2541⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5315 u87 87),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1998,(R (R Z6494 u30 30) u98 98),Z1998,Z1998⟩,⟨Z2806,(R Z7256 u98 98),Z2806,Z2806⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4789 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),(R Z5580 u90 90),(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨(R u108 Z2175 108),(R Z6746 u118 118),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z7746 u98 98) u118 118),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4949 u76 76),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u28 Z1402 28),(R Z6030 u70 70),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2397,(R Z6913 u70 70),Z2397,Z2397⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z657 79),(R Z5193 u87 87),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1822,(R Z6194 u98 98),Z1822,Z1822⟩,⟨(R u49 Z2597 49),(R (R Z7126 u30 30) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3704⟩,⟨⟨Z922,Z5348,Z922,Z922⟩,⟨(R u38 Z2033 38),(R Z6554 u98 98),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2902,(R Z7292 u118 118),Z2902,Z2902⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4813 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z5775 u100 100),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R u108 Z2271 108),(R Z6791 u118 118),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3153 127),Z7769,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4972 u76 76) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1479,(R (R Z6062 u70 70) u98 98),Z1479,Z1479⟩,⟨(R u108 Z2491 108),(R (R Z6993 u70 70) u98 98),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3412⟩,⟨⟨(R Z718 u70 70),(R Z5215 u87 87),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1897,Z6244,Z1897,Z1897⟩,⟨Z2669,(R Z7156 u118 118),Z2669,Z2669⟩,Z3767⟩,⟨⟨(R u28 (R u24 Z975 24) 28),(R (R Z5418 u87 87) u90 90),(R u28 (R u24 Z975 24) 28),(R u28 (R u24 Z975 24) 28)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6578,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u113 Z2946 113),(R (R Z7442 u30 30) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4284⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4897,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1285 u90 90),Z5867,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2338,Z6853,Z2338,Z2338⟩,⟨Z3213,Z7814,Z3213,Z3213⟩⟩,⟨⟨Z483,(R (R Z5019 u76 76) u100 100),Z483,Z483⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6090 u70 70),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2524 49),(R (R Z7014 u70 70) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3496⟩,⟨⟨(R u79 Z751 79),Z5244,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1932 38),(R Z6311 u98 98),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2699 u100 100),(R Z7200 u118 118),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3848⟩,⟨⟨Z1000,(R Z5499 u87 87),Z1000,Z1000⟩,⟨Z2110,(R Z6666 u118 118),Z2110,Z2110⟩,⟨Z2989,(R Z7596 u98 98),Z2989,Z2989⟩,(R Z4396 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4413 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1019 u88 88),(R Z5509 u90 90),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2125,(R Z6694 u118 118),Z2125,Z2125⟩,⟨Z2997,Z7617,Z2997,Z2997⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4906 u76 76) u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u28 Z1292 28),(R Z5956 u70 70),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2347,Z6865,Z2347,Z2347⟩,⟨(R Z3224 u118 118),(R Z7830 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5039 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6096 u70 70) u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2529 113),(R (R Z7020 u70 70) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3519⟩,⟨⟨(R u79 Z757 79),(R Z5272 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1937 38),Z6348,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2738 113),Z7224,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4768,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1080 24),(R Z5561 u90 90),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2155,(R Z6724 u70 70),Z2155,Z2155⟩,⟨(R u127 Z3049 127),(R (R Z7732 u30 30) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4935 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1389 u92 92),Z6002,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2377,(R Z6895 u70 70),Z2377,Z2377⟩,(R u127 Z3258 127)⟩,⟨⟨(R u28 Z579 28),(R (R Z5088 u87 87) u90 90),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1789,(R Z6162 u118 118),Z1789,Z1789⟩,⟨(R u49 Z2546 49),(R Z7057 u30 30),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3654⟩,⟨⟨Z887,(R Z5324 u87 87),Z887,Z887⟩,⟨Z2007,(R Z6535 u98 98),Z2007,Z2007⟩,⟨(R u127 Z2840 127),Z7264,(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z3993 u90 90)⟩⟩,⟨⟨⟨Z88,Z4797,Z88,Z88⟩,⟨(R u24 Z1132 24),(R Z5585 u90 90),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R Z2212 u44 44),Z6755,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3109 108),(R (R Z7752 u98 98) u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z401 u70 70),(R (R (R Z4956 u76 76) u87 87) u100 100),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u28 Z1408 28),(R Z6036 u70 70),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6935 u30 30) u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3324⟩,⟨⟨Z671,Z5200,Z671,Z671⟩,⟨Z1831,Z6210,Z1831,Z1831⟩,⟨(R u113 Z2622 113),(R Z7131 u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3722⟩,⟨⟨Z951,Z5392,Z951,Z951⟩,⟨(R u38 Z2041 38),(R Z6560 u98 98),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R Z2910 u88 88),(R Z7358 u98 98),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z4190⟩⟩,⟨⟨⟨Z141,Z4831,Z141,Z141⟩,⟨Z1235,Z5828,Z1235,Z1235⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z6830 u30 30),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u127 Z3165 127),Z7781,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4979 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1491,(R Z6068 u70 70),Z1491,Z1491⟩,⟨(R u108 Z2497 108),(R (R (R Z6999 u70 70) u98 98) u118 118),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3451⟩,⟨⟨(R u15 Z732 15),(R Z5222 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1918 u102 102),Z6260,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2680,Z7169,Z2680,Z2680⟩,Z3794⟩,⟨⟨(R u28 (R u24 Z981 24) 28),(R (R Z5428 u87 87) u90 90),(R u28 (R u24 Z981 24) 28),(R u28 (R u24 Z981 24) 28)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6595 u118 118),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u113 Z2956 113),Z7457,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4708,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1046,(R Z5518 u90 90),Z1046,Z1046⟩,⟨Z2133,(R Z6703 u118 118),Z2133,Z2133⟩,⟨Z3008,(R Z7632 u118 118),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z238 65),(R Z4919 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u28 Z1302 28),Z5964,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2352,(R Z6872 u118 118),Z2352,Z2352⟩,⟨(R Z3229 u118 118),Z7839,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R Z510 u90 90),(R Z5049 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6102,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2533 113),(R Z7031 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3560⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5289,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u38 Z1941 38),(R Z6412 u98 98),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2745 113),(R Z7248 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4774 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1088 24),(R Z5569 u90 90),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u108 Z2163 108),(R (R Z6729 u70 70) u118 118),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3057 127),(R Z7738 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4939 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6014,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2384,(R Z6901 u70 70),Z2384,Z2384⟩,(R u127 Z3262 127)⟩,⟨⟨(R u15 Z622 15),(R Z5100 u87 87),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1812 u100 100),Z6168,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2550 49),(R Z7096 u30 30),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3680⟩,⟨⟨Z903,(R Z5333 u90 90),Z903,Z903⟩,⟨Z2025,(R Z6540 u98 98),Z2025,Z2025⟩,⟨Z2859,Z7275,Z2859,Z2859⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4803 u87 87) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1185 24),(R Z5615 u100 100),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u108 Z2219 108),(R Z6762 u118 118),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3127 63),(R Z7758 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R Z4962 u76 76) u87 87),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z6042 u70 70),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6968 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3355⟩,⟨⟨Z703,Z5204,Z703,Z703⟩,⟨(R Z1843 u44 44),Z6222,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2633 113),(R Z7136 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3758⟩,⟨⟨(R Z966 u87 87),Z5406,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u38 Z2045 38),(R Z6566 u98 98),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u49 Z2920 49),Z7374,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4254 u87 87)⟩⟩,⟨⟨⟨Z165,(R Z4865 u100 100),Z165,Z165⟩,⟨Z1260,Z5849,Z1260,Z1260⟩,⟨Z2295,(R Z6841 u98 98),Z2295,Z2295⟩,⟨Z3182,(R Z7794 u118 118),Z3182,Z3182⟩⟩,⟨⟨Z460,(R Z4988 u76 76),Z460,Z460⟩,⟨Z1499,(R Z6075 u70 70),Z1499,Z1499⟩,⟨(R u49 Z2510 49),(R Z7006 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3465⟩,⟨⟨(R u79 Z744 79),(R Z5228 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1923,Z6284,Z1923,Z1923⟩,⟨Z2688,(R Z7177 u30 30),Z2688,Z2688⟩,Z3811⟩,⟨⟨(R u28 Z985 28),(R (R Z5468 u87 87) u100 100),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2095,Z6616,Z2095,Z2095⟩,⟨Z2968,(R Z7588 u98 98),Z2968,Z2968⟩,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4737 u76 76) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1070 u87 87),(R Z5529 u90 90),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2141,(R Z6711 u118 118),Z2141,Z2141⟩,⟨(R Z3015 u90 90),(R (R Z7694 u30 30) u98 98),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4924 u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1341,Z5980,Z1341,Z1341⟩,⟨Z2358,Z6882,Z2358,Z2358⟩,⟨(R u127 Z3250 127),(R Z7851 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z5054 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1736,(R Z6130 u98 98),Z1736,Z1736⟩,⟨(R u113 Z2537 113),(R (R Z7036 u70 70) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5310,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1945 38),(R Z6442 u118 118),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u38 Z2767 38),(R Z7253 u98 98),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4784 u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1107,(R Z5577 u90 90),Z1107,Z1107⟩,⟨Z2169,Z6739,Z2169,Z2169⟩,⟨Z3068,(R Z7742 u98 98),Z3068,Z3068⟩⟩,⟨⟨Z353,(R Z4946 u76 76),Z353,Z353⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z6024 u118 118),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2393,(R Z6908 u70 70),Z2393,Z2393⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z647 79),Z5175,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1817,Z6184,Z1817,Z1817⟩,⟨(R u113 Z2576 113),Z7104,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3697⟩,⟨⟨(R Z914 u90 90),(R Z5339 u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2030,(R Z6546 u98 98),Z2030,Z2030⟩,⟨(R u24 Z2878 24),(R Z7288 u118 118),(R u24 Z2878 24),(R u24 Z2878 24)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4810 u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R Z5764 u100 100),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2230,Z6772,Z2230,Z2230⟩,⟨(R u63 Z3140 63),(R (R Z7766 u98 98) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4966 u76 76) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1468 u30 30) u31 31),(R (R Z6058 u30 30) u70 70),(R (R Z1468 u30 30) u31 31),(R (R Z1468 u30 30) u31 31)⟩,⟨(R (R Z2476 u16 16) u44 44),(R (R Z6988 u30 30) u70 70),(R (R Z2476 u16 16) u44 44),(R (R Z2476 u16 16) u44 44)⟩,Z3375⟩,⟨⟨Z710,(R (R Z5208 u87 87) u90 90),Z710,Z710⟩,⟨(R u38 Z1874 38),Z6230,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2645,Z7148,Z2645,Z2645⟩,Z3763⟩,⟨⟨(R u24 Z971 24),Z5413,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2065,Z6572,Z2065,Z2065⟩,⟨(R u49 Z2932 49),(R Z7412 u30 30),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4274 u100 100)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4891,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1280,Z5859,Z1280,Z1280⟩,⟨Z2329,(R (R Z6846 u98 98) u118 118),Z2329,Z2329⟩,⟨(R (R Z3203 u30 30) u64 64),Z7804,(R (R Z3203 u30 30) u64 64),(R (R Z3203 u30 30) u64 64)⟩⟩,⟨⟨Z478,(R (R Z5013 u76 76) u100 100),Z478,Z478⟩,⟨Z1546,(R Z6086 u70 70),Z1546,Z1546⟩,⟨(R u49 Z2516 49),(R Z7010 u70 70),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3491⟩,⟨⟨(R u79 Z748 79),(R Z5232 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1929 38),Z6292,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2696 u100 100),Z7185,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3830⟩,⟨⟨(R u24 Z989 24),(R Z5485 u87 87),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2107,(R Z6646 u118 118),Z2107,Z2107⟩,⟨Z2986,(R Z7593 u98 98),Z2986,Z2986⟩,(R (R Z4384 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4749 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1075 u87 87),(R (R Z5547 u90 90) u100 100),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2145,(R Z6715 u70 70),Z2145,Z2145⟩,⟨(R u63 Z3024 63),(R (R Z7710 u30 30) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z268,(R Z4931 u76 76),Z268,Z268⟩,⟨Z1381,(R Z5992 u98 98),Z1381,Z1381⟩,⟨Z2364,(R (R Z6891 u70 70) u98 98),Z2364,Z2364⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z556 79),(R Z5078 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1774,Z6136,Z1774,Z1774⟩,⟨(R u49 Z2542 49),Z7044,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5317 u87 87) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2001,(R (R Z6495 u30 30) u98 98),Z2001,Z2001⟩,⟨(R u63 Z2814 63),Z7258,(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4791,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R Z5581 u90 90),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨(R u108 Z2178 108),Z6747,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3099,(R Z7747 u98 98),Z3099,Z3099⟩⟩,⟨⟨(R Z375 u16 16),(R Z4950 u76 76),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u28 Z1404 28),(R Z6031 u70 70),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2398 u102 102),(R Z6914 u70 70),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R Z3316 u96 96)⟩,⟨⟨(R u79 Z658 79),(R Z5194 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1824,(R Z6195 u98 98),Z1824,Z1824⟩,⟨(R u49 Z2598 49),(R Z7127 u30 30),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3706⟩,⟨⟨Z934,Z5349,Z934,Z934⟩,⟨(R u38 Z2034 38),(R Z6555 u98 98),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z2906 u118 118),(R Z7297 u98 98),(R Z2906 u118 118),(R Z2906 u118 118)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4816 u90 90) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z5779 u100 100),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R u108 Z2274 108),(R Z6808 u98 98),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3154 127),Z7772,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4975 u76 76) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1480,(R (R Z6063 u70 70) u98 98),Z1480,Z1480⟩,⟨(R u108 Z2492 108),(R (R Z6994 u70 70) u98 98),(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3417⟩,⟨⟨(R Z719 u70 70),(R Z5216 u87 87),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1911,(R Z6252 u30 30),Z1911,Z1911⟩,⟨Z2670,Z7157,Z2670,Z2670⟩,Z3771⟩,⟨⟨(R u24 Z976 24),(R (R (R Z5421 u87 87) u90 90) u100 100),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6580,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u113 Z2947 113),(R Z7446 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4290⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4900,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1286 u90 90),Z5870,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2340,(R Z6854 u118 118),Z2340,Z2340⟩,⟨Z3215,(R Z7815 u118 118),Z3215,Z3215⟩⟩,⟨⟨Z484,(R Z5029 u76 76),Z484,Z484⟩,⟨(R Z1550 u96 96),(R Z6091 u70 70),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2525 113),(R Z7015 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3498⟩,⟨⟨(R u79 Z752 79),Z5245,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1933 38),(R Z6312 u98 98),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2700,(R Z7216 u30 30),Z2700,Z2700⟩,Z3849⟩,⟨⟨Z1006,(R Z5501 u87 87),Z1006,Z1006⟩,⟨Z2112,(R Z6667 u118 118),Z2112,Z2112⟩,⟨Z2990,(R Z7603 u118 118),Z2990,Z2990⟩,(R Z4400 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4415 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z5511 u90 90) u100 100),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2128,(R Z6695 u118 118),Z2128,Z2128⟩,⟨Z3002,(R Z7621 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4907 u76 76) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1296,Z5958,Z1296,Z1296⟩,⟨Z2348,Z6866,Z2348,Z2348⟩,⟨(R Z3225 u118 118),Z7831,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R Z507 u76 76),(R Z5040 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6098 u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),(R Z7021 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3524⟩,⟨⟨(R u79 Z786 79),(R Z5273 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1938 38),(R Z6408 u30 30),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2739 113),(R Z7245 u30 30),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3866⟩⟩,⟨⟨⟨Z35,(R Z4769 u87 87),Z35,Z35⟩,⟨Z1082,(R Z5562 u90 90),Z1082,Z1082⟩,⟨Z2156,(R Z6725 u70 70),Z2156,Z2156⟩,⟨(R u127 Z3050 127),(R Z7734 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4936 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1390 u92 92),Z6004,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2378,(R Z6898 u70 70),Z2378,Z2378⟩,(R u127 Z3259 127)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z5092 u87 87) u100 100),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1791,(R Z6163 u118 118),Z1791,Z1791⟩,⟨(R u49 Z2547 49),(R Z7058 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3656⟩,⟨⟨Z888,(R Z5325 u87 87),Z888,Z888⟩,⟨Z2009,(R Z6536 u98 98),Z2009,Z2009⟩,⟨(R u127 Z2846 127),Z7268,(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z3996 u90 90)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4798,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1133 24),(R Z5586 u90 90),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R Z2214 u44 44),Z6757,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3111 108),(R Z7753 u98 98),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z4958 u76 76) u87 87),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u28 Z1410 28),(R Z6038 u70 70),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6936 u70 70) u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3325⟩,⟨⟨Z689,Z5201,Z689,Z689⟩,⟨Z1834,Z6212,Z1834,Z1834⟩,⟨(R u113 Z2623 113),(R Z7133 u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3733⟩,⟨⟨Z952,Z5395,Z952,Z952⟩,⟨(R u38 Z2042 38),(R (R Z6562 u98 98) u118 118),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z7359 u98 98),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,(R Z4198 u90 90)⟩⟩,⟨⟨⟨Z159,Z4835,Z159,Z159⟩,⟨Z1236,Z5839,Z1236,Z1236⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6836 u30 30),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u127 Z3166 127),(R Z7785 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4981 u76 76) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1493,(R Z6070 u70 70),Z1493,Z1493⟩,⟨(R u108 Z2498 108),(R (R Z7000 u70 70) u98 98),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3452⟩,⟨⟨(R (R (R u15 Z741 15) u16 16) u31 31),(R Z5223 u90 90),(R (R (R u15 Z741 15) u16 16) u31 31),(R (R (R u15 Z741 15) u16 16) u31 31)⟩,⟨(R Z1919 u102 102),Z6264,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2682,(R Z7170 u118 118),Z2682,Z2682⟩,Z3799⟩,⟨⟨(R u24 Z982 24),(R (R Z5429 u87 87) u90 90),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2083,(R Z6596 u118 118),Z2083,Z2083⟩,⟨(R u113 Z2958 113),(R Z7488 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4734 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1048,(R Z5519 u90 90),Z1048,Z1048⟩,⟨Z2134,(R Z6704 u118 118),Z2134,Z2134⟩,⟨Z3012,(R (R Z7688 u30 30) u98 98),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z239 65),(R Z4921 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u28 Z1303 28),Z5968,(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨(R u38 Z2353 38),Z6873,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R (R u63 (R Z3247 u31 31) 63) u64 64),(R Z7842 u118 118),(R (R u63 (R Z3247 u31 31) 63) u64 64),(R (R u63 (R Z3247 u31 31) 63) u64 64)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5050 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6104,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2534 113),(R (R Z7032 u70 70) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5295,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1942 38),Z6414,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2750 u118 118),(R Z7249 u98 98),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4776,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1089 24),(R Z5570 u90 90),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u108 Z2165 108),(R Z6730 u70 70),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3061 127),(R (R Z7739 u98 98) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4942 u76 76) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u28 Z1396 28),Z6016,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2386,(R Z6902 u70 70),Z2386,Z2386⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z634 15),(R Z5102 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1813 u100 100),Z6172,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2551 49),(R Z7097 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3682⟩,⟨⟨(R Z911 u90 90),(R Z5336 u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z2027,(R Z6542 u98 98),Z2027,Z2027⟩,⟨(R u24 Z2863 24),(R Z7276 u118 118),(R u24 Z2863 24),(R u24 Z2863 24)⟩,(R (R Z4062 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4806 u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z5637,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R u108 Z2223 108),Z6763,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3128 63),(R Z7763 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z406,(R (R Z4963 u76 76) u87 87),Z406,Z406⟩,⟨(R u28 Z1414 28),(R Z6044 u70 70),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6970 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3357⟩,⟨⟨Z704,Z5205,Z704,Z704⟩,⟨(R Z1844 u44 44),(R Z6226 u118 118),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2634 113),Z7142,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3759⟩,⟨⟨Z967,Z5408,Z967,Z967⟩,⟨Z2047,(R Z6567 u98 98),Z2047,Z2047⟩,⟨(R u49 Z2921 49),Z7380,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4256 u87 87)⟩⟩,⟨⟨⟨Z167,Z4879,Z167,Z167⟩,⟨Z1273,Z5853,Z1273,Z1273⟩,⟨Z2317,(R Z6842 u98 98),Z2317,Z2317⟩,⟨Z3194,Z7795,Z3194,Z3194⟩⟩,⟨⟨Z471,(R Z4989 u76 76),Z471,Z471⟩,⟨Z1534,(R Z6078 u70 70),Z1534,Z1534⟩,⟨(R u49 Z2511 49),(R (R Z7007 u70 70) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3467⟩,⟨⟨(R u79 Z745 79),(R Z5229 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1925 38),(R Z6286 u118 118),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2691,(R Z7178 u98 98),Z2691,Z2691⟩,Z3813⟩,⟨⟨Z986,(R (R Z5469 u87 87) u100 100),Z986,Z986⟩,⟨Z2096,(R Z6622 u118 118),Z2096,Z2096⟩,⟨Z2978,(R Z7589 u98 98),Z2978,Z2978⟩,(R (R Z4314 u87 87) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4738 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1071 u87 87),(R Z5530 u90 90),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z2142,(R Z6712 u118 118),Z2142,Z2142⟩,⟨(R Z3016 u90 90),(R (R (R Z7695 u30 30) u98 98) u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4925 u76 76),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u28 Z1343 28),(R Z5988 u30 30),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2361,(R Z6883 u118 118),Z2361,Z2361⟩,⟨(R u127 Z3251 127),(R Z7852 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5058 u87 87),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1765,(R Z6131 u98 98),Z1765,Z1765⟩,⟨(R u113 Z2538 113),Z7040,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5313 u87 87) u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1946 38),(R Z6443 u118 118),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u38 Z2773 38),(R Z7254 u98 98),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4785 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1123 u70 70) u88 88),(R Z5578 u90 90),(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨Z2172,Z6742,Z2172,Z2172⟩,⟨Z3071,(R Z7744 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u24 Z365 24),(R Z4947 u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6026,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R Z2395 u102 102),(R Z6909 u70 70),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z648 79),Z5179,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1819,(R Z6190 u30 30),Z1819,Z1819⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z7105 u118 118),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3699⟩,⟨⟨(R Z915 u90 90),(R Z5342 u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z2031 38),(R Z6547 u98 98),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R Z2880 u64 64),(R Z7290 u118 118),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R (R Z4084 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4811 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z5770 u100 100),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2241,Z6776,Z2241,Z2241⟩,⟨(R u127 Z3151 127),(R Z7767 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4967 u76 76) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1471 u30 30) u31 31),(R (R Z6059 u30 30) u70 70),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z6990 u30 30) u70 70) u118 118),(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,Z3378⟩,⟨⟨Z713,(R Z5209 u87 87),Z713,Z713⟩,⟨(R u38 Z1875 38),Z6232,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2647,(R Z7150 u118 118),Z2647,Z2647⟩,Z3764⟩,⟨⟨(R u28 Z972 28),Z5415,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2066,Z6574,Z2066,Z2066⟩,⟨(R u113 Z2940 113),(R Z7413 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4276 u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4894,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1282 u90 90),Z5863,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2330,(R Z6847 u98 98),Z2330,Z2330⟩,⟨Z3209,(R Z7806 u118 118),Z3209,Z3209⟩⟩,⟨⟨Z481,(R (R Z5017 u76 76) u100 100),Z481,Z481⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6087 u70 70),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2517 49),(R Z7012 u70 70),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3493⟩,⟨⟨(R u79 Z749 79),(R Z5233 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1930 38),Z6298,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2697 u100 100),(R Z7191 u30 30),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3842⟩,⟨⟨(R u28 Z990 28),(R Z5491 u87 87),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2108,(R Z6647 u118 118),Z2108,Z2108⟩,⟨Z2987,(R Z7594 u98 98),Z2987,Z2987⟩,(R Z4389 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4758 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,(R (R Z5548 u90 90) u100 100),Z1076,Z1076⟩,⟨Z2146,(R (R Z6721 u70 70) u98 98),Z2146,Z2146⟩,⟨(R u63 Z3037 63),(R Z7715 u30 30),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z300,(R Z4932 u76 76),Z300,Z300⟩,⟨Z1382,Z5994,Z1382,Z1382⟩,⟨(R u38 Z2365 38),(R Z6892 u70 70),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z557 79),Z5081,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1786,Z6140,Z1786,Z1786⟩,⟨(R u49 Z2543 49),Z7047,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3642⟩,⟨⟨Z864,(R Z5320 u87 87),Z864,Z864⟩,⟨Z2002,(R (R Z6526 u30 30) u118 118),Z2002,Z2002⟩,⟨(R u63 Z2826 63),Z7259,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4794,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1127 u70 70) u118 118),(R Z5582 u90 90),(R (R Z1127 u70 70) u118 118),(R (R Z1127 u70 70) u118 118)⟩,⟨Z2181,Z6748,Z2181,Z2181⟩,⟨(R u108 Z3100 108),(R Z7748 u98 98),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z386,(R Z4951 u76 76),Z386,Z386⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z6032 u70 70),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R Z2399 u102 102),(R (R Z6915 u70 70) u118 118),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3317⟩,⟨⟨(R u79 Z659 79),Z5195,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1825,(R Z6196 u98 98),Z1825,Z1825⟩,⟨(R u49 Z2608 49),(R Z7128 u98 98),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3708⟩,⟨⟨Z939,Z5350,Z939,Z939⟩,⟨Z2035,(R Z6556 u98 98),Z2035,Z2035⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7322 u98 98),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4822 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5783 u100 100),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R u108 Z2280 108),(R Z6816 u118 118),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3162 127),Z7778,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4976 u76 76) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1481,(R (R Z6064 u70 70) u98 98),Z1481,Z1481⟩,⟨(R u108 Z2493 108),(R (R Z6995 u70 70) u98 98),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3418⟩,⟨⟨(R Z721 u70 70),(R Z5218 u87 87),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1912,(R Z6254 u98 98),Z1912,Z1912⟩,⟨Z2671,Z7159,Z2671,Z2671⟩,Z3773⟩,⟨⟨(R u24 Z977 24),(R (R Z5424 u87 87) u90 90),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6586,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2952 113),(R Z7449 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4292⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4901,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1287,(R Z5915 u98 98),Z1287,Z1287⟩,⟨Z2343,Z6855,Z2343,Z2343⟩,⟨Z3216,(R Z7817 u118 118),Z3216,Z3216⟩⟩,⟨⟨Z485,(R Z5033 u76 76),Z485,Z485⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6092 u70 70),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2526 113),(R Z7016 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3500⟩,⟨⟨(R u79 Z753 79),Z5246,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1934 38),Z6314,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2706 49),(R Z7217 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3854⟩,⟨⟨Z1012,(R Z5503 u87 87),Z1012,Z1012⟩,⟨Z2113,(R Z6668 u118 118),Z2113,Z2113⟩,⟨Z2991,Z7604,Z2991,Z2991⟩,(R Z4404 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4657,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z5514 u90 90),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2130,(R Z6696 u118 118),Z2130,Z2130⟩,⟨Z3003,(R Z7628 u118 118),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z233 65),(R Z4908 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1297,Z5960,Z1297,Z1297⟩,⟨(R u38 Z2350 38),(R Z6867 u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3227 u118 118),(R Z7832 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5041 u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6099 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),(R (R Z7025 u70 70) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3546⟩,⟨⟨(R u79 Z788 79),(R Z5274 u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1939 38),(R Z6410 u98 98),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2743 113),(R (R Z7246 u30 30) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4770 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1083,(R Z5563 u90 90),Z1083,Z1083⟩,⟨(R Z2157 u44 44),(R Z6727 u70 70),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3051 127),(R Z7735 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4937 u76 76) u87 87),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1392 u92 92),Z6006,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2380,(R (R Z6899 u70 70) u118 118),Z2380,Z2380⟩,(R u127 Z3260 127)⟩,⟨⟨Z618,(R Z5098 u87 87),Z618,Z618⟩,⟨Z1808,(R Z6164 u118 118),Z1808,Z1808⟩,⟨(R u49 Z2548 49),(R Z7071 u30 30),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3661⟩,⟨⟨Z889,(R Z5327 u90 90),Z889,Z889⟩,⟨Z2010,(R Z6538 u98 98),Z2010,Z2010⟩,⟨(R u127 Z2849 127),Z7269,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3997⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4799 u87 87) u90 90),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1183 24),(R Z5610 u100 100),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u108 Z2217 108),Z6758,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3114 108),(R Z7755 u98 98),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z4959 u76 76) u87 87),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z6039 u70 70),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6944 u70 70) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3351⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5202,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1837,Z6218,Z1837,Z1837⟩,⟨(R u113 Z2624 113),(R Z7134 u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3735⟩,⟨⟨(R Z964 u87 87),Z5399,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u38 Z2043 38),(R (R Z6563 u98 98) u118 118),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2912,(R Z7361 u98 98),Z2912,Z2912⟩,(R Z4200 u90 90)⟩⟩,⟨⟨⟨Z162,Z4836,Z162,Z162⟩,⟨Z1256,Z5843,Z1256,Z1256⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6839 u98 98),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3175,(R Z7792 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z455,(R Z4984 u76 76),Z455,Z455⟩,⟨Z1496,(R Z6071 u70 70),Z1496,Z1496⟩,⟨Z2504,(R Z7003 u70 70),Z2504,Z2504⟩,Z3458⟩,⟨⟨(R u79 Z742 79),(R (R Z5225 u90 90) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1920 u102 102),Z6272,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2684,Z7171,Z2684,Z2684⟩,Z3800⟩,⟨⟨(R u24 Z983 24),(R (R Z5430 u87 87) u90 90),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2084,Z6598,Z2084,Z2084⟩,⟨Z2961,(R (R Z7578 u30 30) u98 98),Z2961,Z2961⟩,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4735 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1057,(R Z5520 u90 90),Z1057,Z1057⟩,⟨Z2135,Z6706,Z2135,Z2135⟩,⟨(R Z3013 u90 90),(R (R Z7689 u30 30) u98 98),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4922 u76 76) u87 87),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u28 Z1304 28),Z5970,(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R u38 Z2356 38),(R Z6879 u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3248 127),(R Z7849 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z512,(R Z5051 u76 76),Z512,Z512⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6108,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2535 113),(R (R Z7034 u70 70) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5300,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1943 38),Z6416,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u38 Z2756 38),(R Z7250 u98 98),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4780,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1092 24),(R Z5573 u90 90),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u108 Z2166 108),Z6731,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3062 127),(R Z7740 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4944 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u28 Z1397 28),(R Z6022 u118 118),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2387,(R (R Z6906 u30 30) u70 70),Z2387,Z2387⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z645 79),(R Z5112 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1814 u100 100),Z6174,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2569 113),Z7098,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3684⟩,⟨⟨(R Z912 u90 90),(R Z5337 u90 90),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z2028,(R Z6543 u98 98),Z2028,Z2028⟩,⟨(R u24 Z2872 24),Z7277,(R u24 Z2872 24),(R u24 Z2872 24)⟩,(R (R Z4064 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4807 u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1188 24),Z5648,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u108 Z2224 108),(R Z6769 u98 98),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3137 63),(R (R Z7764 u98 98) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4964 u76 76) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,(R Z6050 u70 70),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6982 u30 30) u70 70) u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3359⟩,⟨⟨Z707,Z5206,Z707,Z707⟩,⟨Z1871,(R Z6227 u118 118),Z1871,Z1871⟩,⟨(R u113 Z2635 113),(R Z7143 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3760⟩,⟨⟨(R Z969 u87 87),Z5410,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2048,(R Z6568 u98 98),Z2048,Z2048⟩,⟨(R u49 Z2927 49),(R Z7395 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R Z4258 u90 90)⟩⟩,⟨⟨⟨Z173,Z4886,Z173,Z173⟩,⟨Z1274,Z5854,Z1274,Z1274⟩,⟨Z2319,(R Z6844 u98 98),Z2319,Z2319⟩,⟨(R (R Z3200 u30 30) u64 64),(R Z7796 u118 118),(R (R Z3200 u30 30) u64 64),(R (R Z3200 u30 30) u64 64)⟩⟩,⟨⟨Z472,(R Z4990 u76 76),Z472,Z472⟩,⟨Z1535,(R Z6079 u70 70),Z1535,Z1535⟩,⟨(R u49 Z2514 49),(R Z7008 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3488⟩,⟨⟨(R u79 Z746 79),(R Z5230 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1927 38),(R Z6287 u118 118),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2694 u100 100),Z7180,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3823⟩,⟨⟨(R u28 (R u24 Z987 24) 28),(R (R Z5470 u87 87) u100 100),(R u28 (R u24 Z987 24) 28),(R u28 (R u24 Z987 24) 28)⟩,⟨Z2104,(R Z6623 u118 118),Z2104,Z2104⟩,⟨Z2981,(R Z7590 u98 98),Z2981,Z2981⟩,(R (R Z4316 u87 87) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4741 u76 76) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1072 u87 87),(R (R Z5543 u90 90) u100 100),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2143,(R Z6713 u70 70),Z2143,Z2143⟩,⟨(R Z3017 u90 90),(R Z7698 u30 30),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u38 Z265 38),(R (R Z4927 u76 76) u100 100),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u28 Z1345 28),(R Z5990 u98 98),(R u28 Z1345 28),(R u28 Z1345 28)⟩,⟨(R u38 Z2362 38),(R Z6884 u70 70),(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z551 79),Z5070,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1770,(R Z6132 u98 98),Z1770,Z1770⟩,⟨(R u113 Z2540 113),(R Z7042 u30 30),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3637⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5314 u87 87),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1977,(R Z6444 u118 118),Z1977,Z1977⟩,⟨Z2775,(R (R Z7255 u98 98) u118 118),Z2775,Z2775⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4786,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5579 u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u108 Z2174 108),Z6745,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u28 Z3086 28),(R Z7745 u98 98),(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4948 u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6028,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R Z2396 u102 102),(R Z6910 u70 70),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z656 79),Z5190,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1821,(R Z6192 u30 30),Z1821,Z1821⟩,⟨Z2594,(R (R Z7118 u30 30) u98 98),Z2594,Z2594⟩,Z3703⟩,⟨⟨Z917,Z5344,Z917,Z917⟩,⟨(R u38 Z2032 38),(R Z6548 u98 98),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2891,Z7291,Z2891,Z2891⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4812 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R Z5774 u100 100),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨(R u108 Z2269 108),(R Z6777 u118 118),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3152 127),(R (R Z7768 u98 98) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4969 u76 76) u90 90) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1478,(R (R Z6060 u30 30) u70 70),Z1478,Z1478⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R Z6992 u70 70) u98 98),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,Z3395⟩,⟨⟨Z716,(R (R Z5212 u87 87) u100 100),Z716,Z716⟩,⟨Z1891,Z6236,Z1891,Z1891⟩,⟨Z2664,Z7155,Z2664,Z2664⟩,Z3765⟩,⟨⟨Z973,Z5417,Z973,Z973⟩,⟨Z2076,Z6576,Z2076,Z2076⟩,⟨(R u113 Z2943 113),(R Z7436 u30 30),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4282⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4895,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1283 u90 90),Z5865,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2331,Z6849,Z2331,Z2331⟩,⟨Z3210,(R Z7813 u118 118),Z3210,Z3210⟩⟩,⟨⟨Z482,(R (R Z5018 u76 76) u100 100),Z482,Z482⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6088 u70 70),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2518 49),(R Z7013 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3495⟩,⟨⟨(R u79 Z750 79),(R Z5237 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1931 38),(R Z6310 u98 98),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2698 u100 100),(R Z7192 u98 98),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3847⟩,⟨⟨Z999,(R Z5495 u87 87),Z999,Z999⟩,⟨Z2109,(R Z6648 u118 118),Z2109,Z2109⟩,⟨Z2988,(R (R Z7595 u98 98) u118 118),Z2988,Z2988⟩,(R Z4392 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4764,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1077 24),(R (R Z5549 u90 90) u100 100),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2153,(R Z6722 u70 70),Z2153,Z2153⟩,⟨Z3042,(R (R Z7728 u30 30) u118 118),Z3042,Z3042⟩⟩,⟨⟨(R u15 Z315 15),(R Z4933 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1387,Z5996,Z1387,Z1387⟩,⟨(R u38 Z2368 38),(R Z6893 u70 70),(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z562 u76 76),Z5084,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1787,Z6144,Z1787,Z1787⟩,⟨(R u49 Z2544 49),Z7049,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3644⟩,⟨⟨Z885,(R Z5321 u87 87),Z885,Z885⟩,⟨Z2004,(R Z6532 u30 30),Z2004,Z2004⟩,⟨(R u127 Z2834 127),Z7262,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3985⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4795,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),(R Z5583 u90 90),(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨(R Z2187 u98 98),Z6751,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u108 Z3105 108),(R Z7750 u98 98),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z397,(R (R (R Z4952 u76 76) u87 87) u90 90),Z397,Z397⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z6034 u70 70),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R Z2400 u102 102),(R (R Z6922 u70 70) u98 98),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3318⟩,⟨⟨(R u79 Z660 79),Z5196,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1828,Z6198,Z1828,Z1828⟩,⟨(R u49 Z2610 49),(R Z7129 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3710⟩,⟨⟨Z940,(R Z5379 u100 100),Z940,Z940⟩,⟨Z2037,(R Z6558 u98 98),Z2037,Z2037⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z7345 u30 30),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4823 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z5786 u100 100),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6817,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3163 127),Z7779,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4977 u76 76) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1482,(R Z6066 u70 70),Z1482,Z1482⟩,⟨Z2494,(R (R Z6997 u70 70) u98 98),Z2494,Z2494⟩,Z3420⟩,⟨⟨(R Z722 u70 70),(R Z5219 u87 87),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1913,(R Z6255 u98 98),Z1913,Z1913⟩,⟨Z2673,Z7162,Z2673,Z2673⟩,Z3774⟩,⟨⟨(R u28 Z978 28),(R (R Z5426 u87 87) u90 90),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2080 u102 102),Z6588,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u113 Z2953 113),(R (R Z7451 u98 98) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4294⟩⟩,⟨⟨⟨Z194,Z4902,Z194,Z194⟩,⟨(R u28 Z1290 28),(R Z5954 u70 70),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2344,Z6859,Z2344,Z2344⟩,⟨Z3219,(R Z7821 u118 118),Z3219,Z3219⟩⟩,⟨⟨Z492,(R Z5037 u76 76),Z492,Z492⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6094 u70 70) u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),(R Z7018 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3505⟩,⟨⟨(R u79 Z754 79),(R Z5248 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1935 38),(R Z6342 u118 118),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u49 Z2707 49),Z7218,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3855⟩,⟨⟨(R (R Z1017 u88 88) u92 92),(R Z5506 u87 87),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2115,Z6670,Z2115,Z2115⟩,⟨Z2992,(R Z7610 u118 118),Z2992,Z2992⟩,(R Z4408 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26067 ok26067)
