import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s40139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 891806191956049962) (lf 57349)) (node (lf 1400995) (lf 85766739230748) (lf 1400995) (lf 1400995)) (node (lf 5704851525) (lf 134153237332063) (lf 5704851525) (lf 5704851525)) (node (lf 16846250155) (lf 7305739390291907379208) (lf 16846250155) (lf 16846250155))) (node (node (lf 92918464454789) (lf 3441009) (lf 9002857882564526833714) (lf 92918464454789)) (node (lf 90068884532266470469812234) (lf 927833887450136616) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16174932113) (lf 12818546724) (lf 16174932113) (lf 16174932113)) (node (lf 112434528969722038816768052) (lf 891794094777827348) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1187977) (lf 1597492) (lf 103361341521980) (lf 1187977)) (node (lf 92487031301390908245950482) (lf 11677368366) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133398212635) (lf 1098983324787834936) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606975676) (lf 91265639432228) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 6107389979) (lf 9664266256) (lf 6107389979) (lf 6107389979)) (node (lf 11511025036863824265240) (lf 138550948364346) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1990851) (lf 134148203995228) (lf 1990851) (lf 1990851)) (node (lf 3522841) (lf 115454895603748) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335435) (lf 3227987) (lf 97863783039024) (lf 1335435)) (node (lf 100617059377319) (lf 138548935098396) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023109831) (lf 945860934235734024) (lf 127008023109831) (lf 127008023109831)) (node (lf 110620845065368920025317422) (lf 882780301003620360) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1663115) (lf 3539321) (lf 1044932977064902706) (lf 1663115)) (node (lf 26941055131685) (lf 1134999473396580392) (lf 26941055131685) (lf 26941055131685)) (node (lf 118211795902611) (lf 860288695306485802) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986896951) (lf 9002812830075578630164) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161240211) (lf 14362894422) (lf 9002956971651933814852) (lf 14161240211)) (node (lf 33538661834773) (lf 11677925422) (lf 33538661834773) (lf 33538661834773)) (node (lf 6241869909) (lf 1004413780731969604) (lf 6241869909) (lf 6241869909)) (node (lf 2105535) (lf 103358119936036) (lf 2105535) (lf 2105535))) (node (node (lf 10478164982626875818004) (lf 10469212184) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 102816351084699) (lf 131955623329876) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443547845) (lf 666607517815701512) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 9002812839971183280166) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1613957) (lf 3178845) (lf 1098981670956531760) (lf 1613957)) (node (lf 57727112241189) (lf 94569274638376) (lf 57727112241189) (lf 57727112241189)) (node (lf 6107553867) (lf 860285395295158292) (lf 6107553867) (lf 6107553867)) (node (lf 13577380161132323242032) (lf 1098953083654602760) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 94568470151306) (lf 878287698908119056) (lf 9002893914660080746552) (lf 94568470151306)) (node (lf 91277957943850287122137102) (lf 7896026213243641315372) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132995510293) (lf 107758515421232) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615723) (lf 846758101054357524) (lf 8389615723) (lf 8389615723))) (node (node (lf 954848892909928580) (lf 131952334995528) (lf 1098987168515063878) (lf 954848892909928580)) (node (lf 93091568025198314593337364) (lf 16107044916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778327) (lf 945864779774967878) (lf 778327) (lf 778327)) (node (lf 17249050865) (lf 1098976173398310948) (lf 17249050865) (lf 17249050865))) (node (node (lf 221207) (lf 1135001672419213336) (lf 221207) (lf 221207)) (node (lf 33538661785629) (lf 138554572243056) (lf 33538661785629) (lf 33538661785629)) (node (lf 16577781959) (lf 1098953083654012936) (lf 16577781959) (lf 16577781959)) (node (lf 3506479) (lf 91266713616422) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 115454895603760) (lf 7305658333200028598407)) (node (lf 89464347826477860678582280) (lf 954855485616848936) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 182525104832580) (lf 81371108990996) (lf 182525104832580) (lf 182525104832580)) (node (lf 16443662547) (lf 7231871355800711905300) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222791) (lf 11274838056) (lf 7453367414664683094076) (lf 11745222791)) (node (lf 62125695688721) (lf 1080958476085690412) (lf 62125695688721) (lf 62125695688721)) (node (lf 12618104422856248573974) (lf 105015306584114) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727732084845) (lf 909808495837659156) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13745439023113) (lf 774698304234946576) (lf 127550597431388) (lf 13745439023113)) (node (lf 135801968320663) (lf 1080983764853276724) (lf 135801968320663) (lf 135801968320663)) (node (lf 876647) (lf 1098989372571549770) (lf 876647) (lf 876647)) (node (lf 3375377) (lf 909834881834975268) (lf 3375377) (lf 3375377))) (node (node (lf 1318945) (lf 983064) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 8265105228598277226574) (lf 1564735) (lf 1564735)) (node (lf 132506789404841) (lf 846751500763267080) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359035) (lf 7231952432688632627242) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3162443) (lf 9002920928561263624234) (lf 155659)) (node (lf 88255274414894044227608610) (lf 1008892084880834588) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125357547602052) (lf 74773166325768) (lf 125357547602052) (lf 125357547602052)) (node (lf 8389501035) (lf 9002839845076273135624) (lf 8389501035) (lf 8389501035))) (node (node (lf 92368171745412) (lf 3539313) (lf 882803390747803698) (lf 92368171745412)) (node (lf 102815948431499) (lf 1134999473396187176) (lf 102815948431499) (lf 102815948431499)) (node (lf 16107815056) (lf 12818677796) (lf 16107815056) (lf 16107815056)) (node (lf 139104664461525) (lf 1044916484390125588) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1543675923) (lf 12483584058) (lf 1098981670956924988) (lf 1543675923)) (node (lf 133602945163411) (lf 1135002771930906670) (lf 133602945163411) (lf 133602945163411)) (node (lf 120410684874907) (lf 945860937725395004) (lf 120410684874907) (lf 120410684874907)) (node (lf 140754468896956) (lf 801734195516096548) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 12550643867) (lf 119856431841296) (lf 12550643867) (lf 12550643867)) (node (lf 12416630952) (lf 14630469704) (lf 12416630952) (lf 12416630952)) (node (lf 7315726437) (lf 1099005860212703327) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 7248511012) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 891813885987192880) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 8855392004271011168284) (lf 127005875314855) (lf 127005875314855)) (node (lf 963883583311200390) (lf 1044940126038065160) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194287) (lf 891787500258377736) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624369291) (lf 3391869) (lf 9003056040948131495986) (lf 13624369291)) (node (lf 59926403964965) (lf 9297942734051098345516) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929206034056162730178) (lf 891817740988891178) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577781975) (lf 7453313349478921994260) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004497941) (lf 15033983072) (lf 1044942872938086468) (lf 29139004497941)) (node (lf 64324987412501) (lf 12214255668) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510321749) (lf 107758515617860) (lf 6510321749) (lf 6510321749)) (node (lf 2023663) (lf 6174408740) (lf 2023663) (lf 2023663))) (node (node (lf 10478164998020239958036) (lf 1134992876326060056) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 7010609527555859234970) (lf 123159664394326) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7986815079) (lf 747672307484622856) (lf 7986815079) (lf 7986815079)) (node (lf 3326245) (lf 846767996659007526) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 107758314094640) (lf 2617319431)) (node (lf 31338833174537) (lf 8043555127638289121320) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291233317385788735498) (lf 882810540257738772) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17248952553) (lf 828743699055018004) (lf 17248952553) (lf 17248952553))) (node (node (lf 3154255887) (lf 107212852920344) (lf 9002902921859335503928) (lf 3154255887)) (node (lf 131403384971407) (lf 11543314476) (lf 131403384971407) (lf 131403384971407)) (node (lf 12544308438262509764628) (lf 115455096930352) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8255135803) (lf 7748515297854340235284) (lf 8255135803) (lf 8255135803))) (node (node (lf 116558702747780) (lf 954842291477086224) (lf 9002956974950468698186) (lf 116558702747780)) (node (lf 93696104730989123407855654) (lf 119852807815220) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827031) (lf 108858899480639) (lf 1827031) (lf 1827031)) (node (lf 3162371) (lf 101161244229668) (lf 3162371) (lf 3162371))) (node (node (lf 1319067) (lf 131948911951896) (lf 1319067) (lf 1319067)) (node (lf 11658900734477227950124) (lf 963886874261880904) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 62129454243913) (lf 7231871349203642138632) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195187) (lf 828755793683021866) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13745036271621) (lf 3211625) (lf 7248511024) (lf 13745036271621)) (node (lf 128105521160329) (lf 100066832859176) (lf 128105521160329) (lf 128105521160329)) (node (lf 1695823) (lf 105015306240036) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 6567806583544469602324) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187857) (lf 11543273516) (lf 882808888305942588) (lf 1187857)) (node (lf 62125695639569) (lf 7896161321232462676012) (lf 62125695639569) (lf 62125695639569)) (node (lf 16577650887) (lf 1098983324385181746) (lf 16577650887) (lf 16577650887)) (node (lf 68727329366077) (lf 9002956945263654748180) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 84626873552489231146975240) (lf 7895981161854204739600) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9076653869361651826838) (lf 12214403126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892581) (lf 1044950575089516626) (lf 1892581) (lf 1892581)) (node (lf 3490065) (lf 107759387836452) (lf 3490065) (lf 3490065))) (node (node (lf 2214797329) (lf 1008926169741606936) (lf 2214797329) (lf 2214797329)) (node (lf 1564859) (lf 9298239993616737894484) (lf 1564859) (lf 1564859)) (node (lf 1080992019110461608) (lf 74772965097480) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3277117) (lf 8560118005998136262698) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 93465736871978) (lf 1204357)) (node (lf 1368103) (lf 102265050841116) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 860285394489851912) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584194605) (lf 846751502910849032) (lf 7584194605) (lf 7584194605))) (node (node (lf 2885804043) (lf 3342709) (lf 8560181060790966075442) (lf 2885804043)) (node (lf 129205167055019) (lf 9298113868637915480104) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728595) (lf 860288695038050342) (lf 1728595) (lf 1728595)) (node (lf 134706416615636) (lf 6936777493816350752788) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 5570453523) (lf 589891) (lf 9002902928456405270596) (lf 5570453523)) (node (lf 1089971177395601554) (lf 8855274920576303972398) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 999919527894007962) (lf 105015977803836) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1007735) (lf 891806189405683748) (lf 1007735) (lf 1007735))) (node (node (lf 12550627467) (lf 138548129792016) (lf 12550627467) (lf 12550627467)) (node (lf 33539064487979) (lf 16912449608) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852630117) (lf 666607514862911496) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 134148204101668) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 1044936275599491120) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 9298140883638609985564) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259987013) (lf 1098983321566609416) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911023) (lf 909801898767892488) (lf 16040911023) (lf 16040911023))) (node (node (lf 11611119755) (lf 3506557) (lf 8560136028093227171896) (lf 11611119755)) (node (lf 59927477755949) (lf 954857684640104492) (lf 59927477755949) (lf 59927477755949)) (node (lf 1744981) (lf 1044940128319766570) (lf 1744981) (lf 1744981)) (node (lf 66528440393785) (lf 828743702544842772) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 46732801187861) (lf 16107724912) (lf 8560199086184591867974) (lf 46732801187861)) (node (lf 31339638464533) (lf 102259413696564) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725987057693) (lf 107759387836479) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445859000902036996286) (lf 828760191729549348) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10805813397) (lf 954855485616750616) (lf 10805813397) (lf 10805813397)) (node (lf 9224227823600260169882) (lf 123159932829786) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6912794663) (lf 828737101985251336) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 882796793678037030) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 108857825738800) (lf 10134560903)) (node (lf 57727649128485) (lf 9297933724652820332584) (lf 57727649128485) (lf 57727649128485)) (node (lf 981897982089117834) (lf 909808494965243924) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679251) (lf 909808493555646484) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301723143) (lf 113262784528408) (lf 945857084065988664) (lf 5301723143)) (node (lf 1071961176664260750) (lf 119858310889516) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443416773) (lf 7248535600) (lf 16443416773) (lf 16443416773)) (node (lf 16980598971) (lf 9002893894868871446548) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838675991) (lf 702640710196887568) (lf 1044946171472969802) (lf 5838675991)) (node (lf 101717107957911) (lf 1080977167783411764) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585320401457348640) (lf 1098987168514957382) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3260675) (lf 882808885621522468) (lf 3260675) (lf 3260675))) (node (node (lf 1269911) (lf 12482723864) (lf 1269911) (lf 1269911)) (node (lf 139100906021021) (lf 116556286296136) (lf 139100906021021) (lf 139100906021021)) (node (lf 66528037642281) (lf 765686706665242632) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424565) (lf 909820588183650346) (lf 3424565) (lf 3424565)))) (node (node (node (lf 40134926016521) (lf 3244397) (lf 134148204101680) (lf 40134926016521)) (node (lf 1044936279962468488) (lf 113260972589096) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16040714443) (lf 107758515421220) (lf 16040714443) (lf 16040714443)) (node (lf 66528306159701) (lf 7453250299084138692628) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1225005488064806920) (lf 963877534184423468) (lf 7748542341442337062972) (lf 1225005488064806920)) (node (lf 11216124826914795094032) (lf 9298122878036193493036) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15101255893) (lf 891817741928415288) (lf 15101255893) (lf 15101255893)) (node (lf 114852675792889672658419772) (lf 1044916484659019796) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10330428900450345598984) (lf 7895990169053459496976) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 66524279136309) (lf 12214796342) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876131) (lf 1098993770618060882) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 1044943972181000228) (lf 3277077) (lf 3277077))) (node (node (lf 15100813469) (lf 92369446043676) (lf 15100813469) (lf 15100813469)) (node (lf 581699) (lf 1008926171352268890) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 6789203534629336137736) (lf 1925227) (lf 1925227)) (node (lf 3195205) (lf 7305793452179133595690) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 846774590507466800) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 117658213859356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98530627489893313900199942) (lf 882810539452432392) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 7453367386077380771848) (lf 1957999) (lf 1957999))) (node (node (lf 5033517067) (lf 3424633) (lf 909824988512075826) (lf 5033517067)) (node (lf 8633859947400709554314) (lf 1008898683561574440) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102158438020455122562727954) (lf 1044926379995160614) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147507) (lf 7748434233061047418900) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161191059) (lf 14228414548) (lf 909834884116725828) (lf 14161191059)) (node (lf 31339638579237) (lf 117659421818926) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332555817045) (lf 891820491177246788) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105595) (lf 93465736462372) (lf 2105595) (lf 2105595))) (node (node (lf 1286173) (lf 9298113855443775946768) (lf 1286173) (lf 1286173)) (node (lf 103916399648923) (lf 131955220676686) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852564517) (lf 7231790284410349322248) (lf 7852564517) (lf 7852564517)) (node (lf 3473695) (lf 1044926379994775590) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122437) (lf 3359067) (lf 891816085010481200) (lf 1122437)) (node (lf 1384489) (lf 6420241649148895789096) (lf 1384489) (lf 1384489)) (node (lf 1477237857281687620) (lf 747678908379611156) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 62129856946281) (lf 1044909887320719368) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11611119749) (lf 3408255) (lf 7453367412465659838520) (lf 11611119749)) (node (lf 1433647) (lf 1135001672419278892) (lf 1433647) (lf 1433647)) (node (lf 64327135158341) (lf 105015708942384) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710259515448) (lf 7453331363877431509012) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 83418980840616371656237060) (lf 16913031292) (lf 1044943972181180486) (lf 83418980840616371656237060)) (node (lf 64325524299813) (lf 14227767348) (lf 64325524299813) (lf 64325524299813)) (node (lf 8389369885) (lf 1098986074036666436) (lf 8389369885) (lf 8389369885)) (node (lf 8658067553) (lf 909824986230177828) (lf 8658067553) (lf 8658067553))) (node (node (lf 846764701413228692) (lf 11543085080) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 68723570860085) (lf 131956428636256) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638257863) (lf 909801896485879816) (lf 15638257863) (lf 15638257863)) (node (lf 3195179) (lf 7748542329347709157414) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 945866977925742640) (lf 13355835527)) (node (lf 31339370061833) (lf 95668786282536) (lf 31339370061833) (lf 31339370061833)) (node (lf 6241738821) (lf 81370236551188) (lf 6241738821) (lf 6241738821)) (node (lf 8255332403) (lf 81371108507668) (lf 8255332403) (lf 8255332403))) (node (node (lf 11745239183) (lf 774711499381112872) (lf 1044936275868319800) (lf 11745239183)) (node (lf 26941189365777) (lf 138550008840236) (lf 26941189365777) (lf 26941189365777)) (node (lf 1098995421161226388) (lf 882810542271004722) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846250171) (lf 9002902902068126203924) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159239) (lf 92368640737296) (lf 115455969427538) (lf 12282159239)) (node (lf 135802102669463) (lf 1135023662652096564) (lf 135802102669463) (lf 135802102669463)) (node (lf 2105569) (lf 1044946171204460618) (lf 2105569) (lf 2105569)) (node (lf 3178761) (lf 1044938474622779428) (lf 3178761) (lf 3178761))) (node (node (lf 1237135) (lf 14362001432) (lf 1237135) (lf 1237135)) (node (lf 138551150198940) (lf 131949449314376) (lf 138551150198940) (lf 138551150198940)) (node (lf 108807456308923179341512744) (lf 765686709618032648) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3506487) (lf 6789203553321033809962) (lf 3506487) (lf 3506487)))) (node (node (node (lf 79791760605869319544422404) (lf 3211631) (lf 9002839868166017318962) (lf 79791760605869319544422404)) (node (lf 32438747504683) (lf 123156577386536) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714383) (lf 111057050353700) (lf 16040714383) (lf 16040714383)) (node (lf 68727597867061) (lf 801722100888240148) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731956873) (lf 13087653934) (lf 945859282015502396) (lf 9731956873)) (node (lf 63225610018867) (lf 1080958476622889004) (lf 63225610018867) (lf 63225610018867)) (node (lf 1835220) (lf 1044940129259290680) (lf 1835220) (lf 1835220)) (node (lf 114852675792886373586534460) (lf 828753594659684388) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3959660571) (lf 954842291477315600) (lf 3959660571) (lf 3959660571)) (node (lf 31339638497305) (lf 116560715481146) (lf 31339638497305) (lf 31339638497305)) (node (lf 1892515) (lf 7248535644) (lf 1892515) (lf 1892515)) (node (lf 3408153) (lf 111056849027108) (lf 3408153) (lf 3408153))) (node (node (lf 319523) (lf 94568469331996) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 12818571312) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 801715507710803976) (lf 7181262891) (lf 7181262891)) (node (lf 3162439) (lf 9002893906963499352106) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3375433) (lf 7748542331546732412970) (lf 155653)) (node (lf 1466531) (lf 927827290380206108) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 860268901815189512) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772246187) (lf 828737104401334280) (lf 15772246187) (lf 15772246187))) (node (node (lf 756683911430455428) (lf 3457393) (lf 7748515314347014651954) (lf 756683911430455428)) (node (lf 102816082665643) (lf 954855485617012776) (lf 102816082665643) (lf 102816082665643)) (node (lf 16175079569) (lf 6376095780) (lf 16175079569) (lf 16175079569)) (node (lf 112434676543674628493180980) (lf 909808493555744788) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1319057) (lf 12215148598) (lf 1098981670956793916) (lf 1319057)) (node (lf 92487031319405306755432466) (lf 95662343880750) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104576584825608357357961242) (lf 882810542942093372) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606975676) (lf 1044926379994693668) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 85232590957988797898440714) (lf 113259361976336) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416630952) (lf 13825065032) (lf 12416630952) (lf 12416630952)) (node (lf 1990819) (lf 127556167499880) (lf 1990819) (lf 1990819)) (node (lf 3244315) (lf 115455969345572) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3277139) (lf 1098976173398310960) (lf 1597579)) (node (lf 96218610196615) (lf 954848888547246108) (lf 96218610196615) (lf 96218610196615)) (node (lf 118211393151111) (lf 945830694914506760) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194347) (lf 9002893888271801679880) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476787339) (lf 3187075) (lf 97863783383090) (lf 11476787339)) (node (lf 33538393350187) (lf 783720896652492844) (lf 33538393350187) (lf 33538393350187)) (node (lf 133605361361107) (lf 860290894329774122) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986667575) (lf 6936804515414115024916) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 14631067738) (lf 1044942872669552708) (lf 14161436819)) (node (lf 64325524299827) (lf 138550143057966) (lf 64325524299827) (lf 64325524299827)) (node (lf 8389369947) (lf 945863686705791044) (lf 8389369947) (lf 8389369947)) (node (lf 2056439) (lf 107756703318052) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280084) (lf 85766739034136) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001260109995) (lf 14228062292) (lf 138001260109995) (lf 138001260109995)) (node (lf 134155989721284) (lf 8559955857719852957704) (lf 134155989721284) (lf 134155989721284)) (node (lf 3227941) (lf 8560118003799113007142) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 3244381) (lf 891820483057057840) (lf 13221666949)) (node (lf 31339370061863) (lf 774711499716657192) (lf 31339370061863) (lf 31339370061863)) (node (lf 7181295691) (lf 801722103908155412) (lf 7181295691) (lf 7181295691)) (node (lf 13577380161132323209264) (lf 765693303332306964) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 94568470102148) (lf 10939924496) (lf 891813887463702584) (lf 94568470102148)) (node (lf 91277957943849737030778894) (lf 8043600165833586163756) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327672045589) (lf 108858027065392) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615707) (lf 9002857866071852417044) (lf 8389615707) (lf 8389615707))) (node (node (lf 116558702747794) (lf 774698303697911824) (lf 945866978596896842) (lf 116558702747794)) (node (lf 93091568025198314593222676) (lf 983092) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 778319) (lf 108864469696582) (lf 778319) (lf 778319)) (node (lf 17249050849) (lf 846777889042399268) (lf 17249050849) (lf 17249050849))) (node (node (lf 221199) (lf 11677319192) (lf 221199) (lf 221199)) (node (lf 68723570810925) (lf 16912449656) (lf 68723570810925) (lf 68723570810925)) (node (lf 16577781927) (lf 747672308155727880) (lf 16577781927) (lf 16577781927)) (node (lf 3178801) (lf 1098969576328888358) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122313) (lf 3342691) (lf 115455969345584) (lf 1122313)) (node (lf 101716168335497) (lf 963862685005807656) (lf 101716168335497) (lf 101716168335497)) (node (lf 182526178574404) (lf 1098983322371915796) (lf 182526178574404) (lf 182526178574404)) (node (lf 16443662515) (lf 747678908178284564) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706439) (lf 13087604776) (lf 7748515319844572790844) (lf 13892706439)) (node (lf 26941055115281) (lf 94566053642284) (lf 26941055115281) (lf 26941055115281)) (node (lf 14430134471) (lf 97862910967858) (lf 14430134471) (lf 14430134471)) (node (lf 68727732019293) (lf 9002920916466635718676) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 31337759301653) (lf 94567664025616) (lf 1099005860212703324) (lf 31337759301653)) (node (lf 7010591510958326464662) (lf 1135026961187029044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942183) (lf 1098989367538212938) (lf 942183) (lf 942183)) (node (lf 3408145) (lf 945863679390810148) (lf 3408145) (lf 3408145))) (node (node (lf 2214830105) (lf 16912449560) (lf 2214830105) (lf 2214830105)) (node (lf 516155) (lf 1080977168320561230) (lf 516155) (lf 516155)) (node (lf 132506789388457) (lf 882780298319101960) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391803) (lf 7305739408983605051434) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 945849386410852394) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 1080949679992504348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276495052932) (lf 747672311309844488) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742765) (lf 7231970428395444469768) (lf 7315742765) (lf 7315742765))) (node (node (lf 92368641532038) (lf 3178869) (lf 9002893911361545863218) (lf 92368641532038)) (node (lf 129205167038635) (lf 7822347321140702724136) (lf 129205167038635) (lf 129205167038635)) (node (lf 131956429406352) (lf 7248535588) (lf 131956429406352) (lf 131956429406352)) (node (lf 1135041812513980628) (lf 81371108605972) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1812111379) (lf 13087752250) (lf 7453376426261984362564) (lf 1812111379)) (node (lf 133603213598867) (lf 100067235512366) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003407855771) (lf 103360267542588) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056891) (lf 828755793682972708) (lf 1056891) (lf 1056891))) (node (node (lf 14698127515) (lf 123154966773776) (lf 14698127515) (lf 14698127515)) (node (lf 12416630952) (lf 15033172040) (lf 12416630952) (lf 12416630952)) (node (lf 7852597349) (lf 134153237332076) (lf 7852597349) (lf 7852597349)) (node (lf 3440925) (lf 134148203970596) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3424597) (lf 909828284765110320) (lf 1089541)) (node (lf 100617059360903) (lf 8855401011470265925660) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035941177349128326) (lf 1044909887320743944) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943823) (lf 7748542312855034740744) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624500363) (lf 3416479) (lf 1098976173398786098) (lf 13624500363)) (node (lf 59927477723179) (lf 819749693805723692) (lf 59927477723179) (lf 59927477723179)) (node (lf 8929188018558074372242) (lf 909832139498405930) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781943) (lf 7748461254658811691028) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190542357) (lf 16107044899) (lf 9003056050843736145988) (lf 46731190542357)) (node (lf 33538930286629) (lf 954863182198259764) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725987057749) (lf 122608700588100) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023615) (lf 127550328537124) (lf 2023615) (lf 2023615))) (node (node (lf 10537361557) (lf 774711497837576216) (lf 10537361557) (lf 10537361557)) (node (lf 9224227824150620029098) (lf 131955757547606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274567) (lf 765686706262540296) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 7305793449980110340134) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 1044942872669356080) (lf 4764803079)) (node (lf 57727112241161) (lf 8264916056523206393896) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314800843) (lf 882786897200971796) (lf 129207314800843) (lf 129207314800843)) (node (lf 140753663541480) (lf 846758097832935444) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5301739535) (lf 107213926793240) (lf 909828285973217336) (lf 5301739535)) (node (lf 131403384938639) (lf 113261241024556) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916741) (lf 12818546736) (lf 14295916741) (lf 14295916741)) (node (lf 16980599027) (lf 882786896999645204) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237015) (lf 79172890460176) (lf 1044946171204436042) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 131948912115764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 108864469827654) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 1044936275599491108) (lf 3187075) (lf 3187075))) (node (node (lf 1319063) (lf 138546787024920) (lf 1319063) (lf 1319063)) (node (lf 11658900734476825231388) (lf 981901273039798344) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 66527500755017) (lf 7453232278088559411208) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309875) (lf 846770192460939306) (lf 3309875) (lf 3309875)))) (node (node (node (lf 40133852209157) (lf 3309929) (lf 134148203970608) (lf 40133852209157)) (node (lf 101166412513416) (lf 7896026211044618059816) (lf 101166412513416) (lf 101166412513416)) (node (lf 12322920488879339945998) (lf 105015708942372) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315699) (lf 6789167512429386874900) (lf 16846315699) (lf 16846315699))) (node (node (lf 26939175854089) (lf 13087637548) (lf 9002893916859104002108) (lf 26939175854089)) (node (lf 11215841098488869093392) (lf 8043735273822407524396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430036119) (lf 860290895269298232) (lf 14430036119) (lf 14430036119)) (node (lf 68727329235005) (lf 1044916484390486036) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10330320810210796666888) (lf 9297933711458680799248) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9076653868811560468630) (lf 116560447045686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925349) (lf 1044950569250971730) (lf 1925349) (lf 1925349)) (node (lf 3522833) (lf 1098986069003108388) (lf 3522833) (lf 3522833))) (node (node (lf 6509830169) (lf 1135026961187029016) (lf 6509830169) (lf 6509830169)) (node (lf 1564855) (lf 8265123247394833252438) (lf 1564855) (lf 1564855)) (node (lf 128108541542568) (lf 1044909887320358920) (lf 128108541542568) (lf 128108541542568)) (node (lf 3350935) (lf 828755797172748330) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 1044928579286925354) (lf 1335429)) (node (lf 30239724216359) (lf 10469572636) (lf 30239724216359) (lf 30239724216359)) (node (lf 43435608825863) (lf 860288693024784392) (lf 43435608825863) (lf 43435608825863)) (node (lf 8389501029) (lf 8560136001704948105224) (lf 8389501029) (lf 8389501029))) (node (node (lf 5033287691) (lf 3252619) (lf 891810590002561074) (lf 5033287691)) (node (lf 129205167022219) (lf 8855401018067335692328) (lf 129205167022219) (lf 129205167022219)) (node (lf 102158438020456222141603906) (lf 882796792805621798) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135041812513980628) (lf 7231925398996240449556) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10134659219) (lf 1597512) (lf 7748542345840383574084) (lf 10134659219)) (node (lf 1089973376418857106) (lf 11677532206) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1126021967331868826) (lf 103361341546556) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1007727) (lf 909820588183601188) (lf 1007727) (lf 1007727))) (node (node (lf 14698111115) (lf 954842291477479440) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550665754) (lf 116562057658446) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693637) (lf 6567707497755597504520) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 7453250308979743342630) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3424599) (lf 101162317971504) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 8855446047466539712540) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 1098953083654496264) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040714415) (lf 9002920909869565952008) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537279621) (lf 3539325) (lf 846777892263657528) (lf 10537279621)) (node (lf 59927477723173) (lf 981879282806980652) (lf 59927477723173) (lf 59927477723173)) (node (lf 51132995625029) (lf 105014769844266) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306077753) (lf 9002839851673342902292) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 83418980840616371656237074) (lf 1335416) (lf 909835983628353606) (lf 83418980840616371656237074)) (node (lf 64325255864357) (lf 954865381221548084) (lf 64325255864357) (lf 64325255864357)) (node (lf 8389369941) (lf 107764958199876) (lf 8389369941) (lf 8389369941)) (node (lf 2105473) (lf 846774590507466788) (lf 2105473) (lf 2105473))) (node (node (lf 103914654638229) (lf 1080956277062172696) (lf 103914654638229) (lf 103914654638229)) (node (lf 1548349) (lf 131956025983066) (lf 1548349) (lf 1548349)) (node (lf 108203214782563847118569510) (lf 846751500763168776) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3326247) (lf 9002893904764476096550) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 1044943972181000240) (lf 11208302727)) (node (lf 31338833158153) (lf 783718697629237288) (lf 31338833158153) (lf 31338833158153)) (node (lf 1053955576127045770) (lf 945860935041040404) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852679219) (lf 945837291111481364) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301985295) (lf 13087506460) (lf 1044936275599786040) (lf 5301985295)) (node (lf 1071961176664227982) (lf 123156845821996) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295802005) (lf 134153237332016) (lf 14295802005) (lf 14295802005)) (node (lf 16846315739) (lf 891794096254402580) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838921751) (lf 85771570872336) (lf 9003056054142271029322) (lf 5838921751)) (node (lf 135802102669491) (lf 981901273039798324) (lf 135802102669491) (lf 135802102669491)) (node (lf 12987084341976450695200) (lf 945866978798223434) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3285391) (lf 891816085010481188) (lf 3285391) (lf 3285391))) (node (node (lf 1269903) (lf 589848) (lf 1269903) (lf 1269903)) (node (lf 139100905906333) (lf 1135023662652096584) (lf 139100905906333) (lf 139100905906333)) (node (lf 62129453998121) (lf 6789167505832317108232) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506485) (lf 93464662769706) (lf 3506485) (lf 3506485)))) (node (node (node (lf 40134926082057) (lf 3260781) (lf 6936804531906789441586) (lf 40134926082057)) (node (lf 1044936279962468488) (lf 116559507521576) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13893197967) (lf 108864469516324) (lf 13893197967) (lf 13893197967)) (node (lf 66528306159669) (lf 765693306687799316) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1225005489071464462) (lf 94568939716652) (lf 909830484996472892) (lf 1225005489071464462)) (node (lf 11216124826914660876304) (lf 981879284820557868) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 15034138836) (lf 909828286174543928) (lf 15034138836) (lf 15034138836)) (node (lf 114852675792889672658288700) (lf 9003056024455457079316) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10330428900450345582600) (lf 819734300642934800) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 31339772715033) (lf 138550679928886) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925351) (lf 127556167467100) (lf 1925351) (lf 1925351)) (node (lf 3293461) (lf 108858899480612) (lf 3293461) (lf 3293461))) (node (node (lf 15100813457) (lf 8043537106642709839900) (lf 15100813457) (lf 15100813457)) (node (lf 614467) (lf 9298167939321234718810) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 7231925392399170682888) (lf 7449976939) (lf 7449976939)) (node (lf 3260741) (lf 7453367404769078444074) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335431) (lf 3490127) (lf 882803388063301680) (lf 1335431)) (node (lf 88859811120685952419553314) (lf 123155772080156) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 98531217785703672605851654) (lf 882780300131205128) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211023) (lf 7748515291257270468616) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171595) (lf 3449251) (lf 9002920932959310135346) (lf 1171595)) (node (lf 8633913990596238000266) (lf 9298167911833444024360) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102158438020456222074355730) (lf 91266713640998) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147495) (lf 801722103706828820) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 14227767363) (lf 9002920942854914785348) (lf 12013723795)) (node (lf 31339638579221) (lf 119858445107246) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510321755) (lf 891820484734795844) (lf 6510321755) (lf 6510321755)) (node (lf 2105591) (lf 1098971775351734308) (lf 2105591) (lf 2105591))) (node (node (lf 33537051025429) (lf 8265123208911926280208) (lf 33537051025429) (lf 33537051025429)) (node (lf 138001394393267) (lf 13825409102) (lf 138001394393267) (lf 138001394393267)) (node (lf 6778560549) (lf 7305577260705321746440) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 91266713255974) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 103360267518000) (lf 10000343173)) (node (lf 26940786663461) (lf 774711498374479912) (lf 26940786663461) (lf 26940786663461)) (node (lf 1477237857281687560) (lf 860280997248581652) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 62129722695729) (lf 74774039199752) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 774704907479498884) (lf 3441023) (lf 882806688208945208) (lf 774704907479498884)) (node (lf 26941189349415) (lf 100067101294636) (lf 26941189349415) (lf 26941189349415)) (node (lf 46734814781461) (lf 105015977410608) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872496543863466164280) (lf 7748479269057321205780) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 117108525670547) (lf 113262784528456) (lf 108858899660870) (lf 117108525670547)) (node (lf 64325524299797) (lf 14362001460) (lf 64325524299797) (lf 64325524299797)) (node (lf 105181121531399715726983196) (lf 1098986069003329604) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8658034801) (lf 97862709297188) (lf 8658034801) (lf 8658034801))) (node (node (lf 270363) (lf 94562832187416) (lf 270363) (lf 270363)) (node (lf 33539064438813) (lf 15033368672) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638257831) (lf 74772964999176) (lf 15638257831) (lf 15638257831)) (node (lf 3244331) (lf 9002920926362240368678) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 111056849027120) (lf 11208417415)) (node (lf 57728186064937) (lf 11274715176) (lf 57728186064937) (lf 57728186064937)) (node (lf 7315480645) (lf 1044940126843371540) (lf 7315480645) (lf 7315480645)) (node (lf 7718199347) (lf 1098959680723779604) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892722831) (lf 92369915904040) (lf 9003056044246666379320) (lf 13892722831)) (node (lf 62125695688749) (lf 927836086473392172) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 882803389875388466) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 7748542319452104507412) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642887) (lf 7822176171160722800656) (lf 1098993765584699474) (lf 14429642887)) (node (lf 100617327796375) (lf 981902372551442484) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843361) (lf 111063493083210) (lf 1843361) (lf 1843361)) (node (lf 3211529) (lf 103361341259812) (lf 3211529) (lf 3211529))) (node (node (lf 1564823) (lf 14630469656) (lf 1564823) (lf 1564823)) (node (lf 1135011022429847708) (lf 1135039055815114824) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 108807751456828358694338600) (lf 8560054936911655288840) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522871) (lf 7453286339975785627690) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760605869320014209030) (lf 3285391) (lf 7231970451485188653106) (lf 79791760605869320014209030)) (node (lf 58827831894059) (lf 131952670539816) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092016033906830) (lf 122609103093796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528305913909) (lf 828743699055116308) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1187983) (lf 426019) (lf 945859283089244220) (lf 1187983)) (node (lf 63225878470707) (lf 1135001672419835948) (lf 63225878470707) (lf 63225878470707)) (node (lf 1794139) (lf 1044936275599810616) (lf 1794139) (lf 1794139)) (node (lf 139105067245757) (lf 846767993437601828) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6107144219) (lf 100065222246416) (lf 6107144219) (lf 6107144219)) (node (lf 66524279119913) (lf 123157785346106) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990891) (lf 14966161500) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 1044946171204288548) (lf 3424537) (lf 3424537))) (node (node (lf 352291) (lf 774704905868115996) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 105015709261880) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 9002812823478508863496) (lf 16040943819) (lf 16040943819)) (node (lf 3211591) (lf 7453376411968333201450) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90119) (lf 3424585) (lf 8560199070791429079082) (lf 90119)) (node (lf 29140078370853) (lf 963856087936040988) (lf 29140078370853) (lf 29140078370853)) (node (lf 125358554259650) (lf 666607518017028104) (lf 125358554259650) (lf 125358554259650)) (node (lf 1126030764498567338) (lf 8560117987306438590472) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 79174032212100) (lf 3482023) (lf 882803389674061874) (lf 79174032212100)) (node (lf 96218878664843) (lf 1008898681950765096) (lf 96218878664843) (lf 96218878664843)) (node (lf 16107962574) (lf 127556167467044) (lf 16107962574) (lf 16107962574)) (node (lf 112434676557187076642734132) (lf 945837291111579668) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10805715081) (lf 13087719478) (lf 1044938474891575356) (lf 10805715081)) (node (lf 102816619585683) (lf 954858784151732270) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357895706) (lf 882808887433527356) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140754468946108) (lf 91266713174052) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 10537361555) (lf 116557896908816) (lf 10537361555) (lf 10537361555)) (node (lf 12416630952) (lf 14227767368) (lf 12416630952) (lf 12416630952)) (node (lf 8929278100447367282850) (lf 127550597431391) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277083) (lf 1098993765584617508) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3293523) (lf 846777889042399280) (lf 1335443)) (node (lf 127005338443943) (lf 1080949679992668188) (lf 127005338443943) (lf 127005338443943)) (node (lf 127007486173319) (lf 105012488011784) (lf 127007486173319) (lf 127007486173319)) (node (lf 16175194343) (lf 7453376393276635529224) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624270987) (lf 3219847) (lf 1098976173398655026) (lf 13624270987)) (node (lf 59926672416811) (lf 95669054717996) (lf 59926672416811) (lf 59926672416811)) (node (lf 133605361377491) (lf 882810541734133802) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880279) (lf 7231952420594004721684) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 14631329882) (lf 107759388033092) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 927837188803641390) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241869853) (lf 945863680263340100) (lf 6241869853) (lf 6241869853)) (node (lf 2056431) (lf 108856349163556) (lf 2056431) (lf 2056431))) (node (node (lf 10478164998020239958042) (lf 981870486713761816) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 138001260109979) (lf 138552693194836) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892455) (lf 666607518889443336) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 9002839861568947552294) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3293533) (lf 909834881834975280) (lf 1105927)) (node (lf 26940786663433) (lf 7600833269868454576168) (lf 26940786663433) (lf 26940786663433)) (node (lf 7181393995) (lf 860288693830090772) (lf 7181393995) (lf 7181393995)) (node (lf 13577380161132188991536) (lf 81367081975828) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 94568470151300) (lf 13087408144) (lf 8560181064089500958776) (lf 94568470151300)) (node (lf 96218744414351) (lf 8264961094718503436332) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 111063492804656) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615675) (lf 7305793440084505690132) (lf 8389615675) (lf 8389615675))) (node (node (lf 116558232961156) (lf 79168327057424) (lf 8560235117180634153034) (lf 116558232961156)) (node (lf 1499191) (lf 16912449588) (lf 1499191) (lf 1499191)) (node (lf 1843423) (lf 108858027245638) (lf 1843423) (lf 1843423)) (node (lf 17248952545) (lf 882806686598234148) (lf 17248952545) (lf 17248952545))) (node (node (lf 188431) (lf 426008) (lf 188431) (lf 188431)) (node (lf 68723570810909) (lf 954876376337989704) (lf 68723570810909) (lf 68723570810909)) (node (lf 15503777959) (lf 6789149491433807593480) (lf 15503777959) (lf 15503777959)) (node (lf 3244337) (lf 1044926380263669798) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13745036271623) (lf 3424615) (lf 1098993765584617520) (lf 13745036271623)) (node (lf 128105521160359) (lf 1008898681950601256) (lf 128105521160359) (lf 128105521160359)) (node (lf 182526178721866) (lf 105014769303588) (lf 182526178721866) (lf 182526178721866)) (node (lf 16577880275) (lf 747678909252026388) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892968591) (lf 11543085091) (lf 882808887232200764) (lf 13892968591)) (node (lf 62125695672361) (lf 1135001672419442732) (lf 62125695672361) (lf 62125695672361)) (node (lf 16577650899) (lf 1044940128856637490) (lf 16577650899) (lf 16577650899)) (node (lf 70926889558125) (lf 945837291782946836) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 18143619751945) (lf 774698305577123856) (lf 134148204101724) (lf 18143619751945)) (node (lf 9076653869361651925158) (lf 1135030259721961524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942187) (lf 115461539463250) (lf 942187) (lf 942187)) (node (lf 3440913) (lf 107758314094628) (lf 3440913) (lf 3440913))) (node (node (lf 2214830097) (lf 116553870278680) (lf 2214830097) (lf 2214830097)) (node (lf 516151) (lf 9298167936022699835476) (lf 516151) (lf 516151)) (node (lf 131957033582820) (lf 891787497708060680) (lf 131957033582820) (lf 131957033582820)) (node (lf 3440955) (lf 7453313361573549899818) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 945849387484594218) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 1134992876326256668) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 860280996443275272) (lf 1630279) (lf 1630279)) (node (lf 8389533805) (lf 7305757404690416893960) (lf 8389533805) (lf 8389533805))) (node (node (lf 92368641532036) (lf 3277173) (lf 7453376416366379712562) (lf 92368641532036)) (node (lf 129204227498123) (lf 8855392010868080934952) (lf 129204227498123) (lf 129204227498123)) (node (lf 131956429406352) (lf 134153237332004) (lf 131956429406352) (lf 131956429406352)) (node (lf 138554908754148) (lf 1098959680723877908) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 3422724115) (lf 589859) (lf 891820484533469252) (lf 3422724115)) (node (lf 837769598262853778) (lf 8855256906177794457646) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003407790235) (lf 105015977672764) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056887) (lf 846770192460890148) (lf 1056887) (lf 1056887))) (node (node (lf 12550627475) (lf 131951059927056) (lf 12550627475) (lf 12550627475)) (node (lf 1515688) (lf 16107044936) (lf 1515688) (lf 1515688)) (node (lf 7047258181) (lf 134148204101727) (lf 7047258181) (lf 7047258181)) (node (lf 3473693) (lf 127550597431332) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3490133) (lf 945857082320945200) (lf 1409359877)) (node (lf 127005875364007) (lf 8855419025868775440412) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 105012488142856) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943791) (lf 909801897694150664) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537279627) (lf 3441021) (lf 7231970454783723536440) (lf 10537279627)) (node (lf 33538393350181) (lf 11543150636) (lf 33538393350181) (lf 33538393350181)) (node (lf 8929206032956583854226) (lf 945860936517435434) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577650871) (lf 828743701471100948) (lf 16577650871) (lf 16577650871))) (node (node (lf 29138736029701) (lf 16107462768) (lf 1098986069003436100) (lf 29138736029701)) (node (lf 33538930286613) (lf 1080963973643681844) (lf 33538930286613) (lf 33538930286613)) (node (lf 8389402717) (lf 1044942878508122180) (lf 8389402717) (lf 8389402717)) (node (lf 1958111) (lf 7248150564) (lf 1958111) (lf 1958111))) (node (node (lf 103914386186389) (lf 92362466721816) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150620029082) (lf 14362280022) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274535) (lf 74770012209160) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 7453367402570055188518) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 107759387836464) (lf 4765048839)) (node (lf 31339370061861) (lf 8855211866882985787432) (lf 31339370061861) (lf 31339370061861)) (node (lf 129207314768011) (lf 891794096455729172) (lf 129207314768011) (lf 129207314768011)) (node (lf 1990771) (lf 882786895388770324) (lf 1990771) (lf 1990771))) (node (node (lf 3154239499) (lf 1335320) (lf 909828287046959160) (lf 3154239499)) (node (lf 855780147877691534) (lf 116559775957036) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443416787) (lf 127556167467056) (lf 16443416787) (lf 16443416787)) (node (lf 16980599019) (lf 8560172037099036901396) (lf 16980599019) (lf 16980599019))) (node (node (lf 1677910023) (lf 1134986279256260624) (lf 111057922916426) (lf 1677910023)) (node (lf 93696104730989123407757334) (lf 138546787188788) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843297) (lf 108858899685446) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 101162317971492) (lf 3219847) (lf 3219847))) (node (node (lf 1319055) (lf 12214255640) (lf 1319055) (lf 1319055)) (node (lf 103916399599773) (lf 1008922871206674504) (lf 103916399599773) (lf 103916399599773)) (node (lf 66527500738633) (lf 8560036922513145774088) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326259) (lf 882798990016774186) (lf 3326259) (lf 3326259)))) (node (node (node (lf 22541666230281) (lf 3342697) (lf 127550597431344) (lf 22541666230281)) (node (lf 127555698237606) (lf 102265856147496) (lf 127555698237606) (lf 127555698237606)) (node (lf 12322920488879339913230) (lf 105015977410596) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16309182643) (lf 6936741465019331723284) (lf 16309182643) (lf 16309182643))) (node (node (lf 26940249612297) (lf 94562832375852) (lf 8560181066288524214332) (lf 26940249612297)) (node (lf 11216124826914795126824) (lf 954857687056285740) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16577650839) (lf 882810542673657912) (lf 16577650839) (lf 16577650839)) (node (lf 68726792364093) (lf 81371108966420) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10330428900450345598996) (lf 95667175669776) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515577) (lf 119858981978166) (lf 1515577) (lf 1515577)) (node (lf 1990885) (lf 115461539594322) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 909835981346619428) (lf 3178773) (lf 3178773))) (node (node (lf 6509830161) (lf 1135030259721961496) (lf 6509830161) (lf 6509830161)) (node (lf 1564847) (lf 8855419057754612645974) (lf 1564847) (lf 1564847)) (node (lf 131957033582760) (lf 74774038839304) (lf 131957033582760) (lf 131957033582760)) (node (lf 3547567) (lf 9002839863767970807850) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3408207) (lf 1098971775352274986) (lf 1597573)) (node (lf 30239724199943) (lf 113260167282716) (lf 30239724199943) (lf 30239724199943)) (node (lf 56630687883271) (lf 828737104602660872) (lf 56630687883271) (lf 56630687883271)) (node (lf 8389500973) (lf 846751503984590856) (lf 8389500973) (lf 8389500973))) (node (node (lf 2885902347) (lf 3375481) (lf 9002902918560800620594) (lf 2885902347)) (node (lf 6862972516324592599178) (lf 8265123222106065813544) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102157552558725185994768402) (lf 891803992060379174) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 138554908639444) (lf 7305712375291212873748) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 10403094675) (lf 13825761358) (lf 909834883042984004) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 113261375242286) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1126021967331803290) (lf 1098983325056270396) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 974959) (lf 93464662720548) (lf 974959) (lf 974959))) (node (node (lf 14698373275) (lf 1008885487811231760) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550600218) (lf 119860592590926) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693605) (lf 6789068426640514777096) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 828753594659766310) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3473751) (lf 1098979471933243440) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 1008892086491807772) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259986953) (lf 105013292859412) (lf 57729259986953) (lf 57729259986953)) (node (lf 8855513644349823500462) (lf 945830694713180168) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11611021445) (lf 3359103) (lf 9002857885863061717048) (lf 11611021445)) (node (lf 12684992683) (lf 1008900880973856812) (lf 12684992683) (lf 12684992683)) (node (lf 64327672045651) (lf 1098983323848310826) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710259515496) (lf 7231970434992514236436) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 83418980840614172431630340) (lf 1597560) (lf 945864779573641286) (lf 83418980840614172431630340)) (node (lf 64325255864341) (lf 589876) (lf 64325255864341) (lf 64325255864341)) (node (lf 6241820701) (lf 107759388057668) (lf 6241820701) (lf 6241820701)) (node (lf 8658067577) (lf 882803388063301668) (lf 8658067577) (lf 8658067577))) (node (node (lf 12684894365) (lf 1134999473395925016) (lf 12684894365) (lf 12684894365)) (node (lf 33539064504365) (lf 14630715482) (lf 33539064504365) (lf 33539064504365)) (node (lf 16040927463) (lf 882780298319003656) (lf 16040927463) (lf 16040927463)) (node (lf 3424553) (lf 7453376409769309945894) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 108858899480624) (lf 13355786375)) (node (lf 57728185999397) (lf 6715398561528040243240) (lf 57728185999397) (lf 57728185999397)) (node (lf 1053962173196812426) (lf 945837291984273428) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7986896979) (lf 81370034765844) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731956875) (lf 107212853280796) (lf 101162318266424) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 131952938975276) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443416725) (lf 134148203995184) (lf 16443416725) (lf 16443416725)) (node (lf 16846315707) (lf 8560181044298291658772) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159251) (lf 6346436645261274316816) (lf 1098989367538319434) (lf 12282159251)) (node (lf 101717107859607) (lf 1008922871206674484) (lf 101717107859607) (lf 101717107859607)) (node (lf 12987084341976450695200) (lf 111057050501194) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293443) (lf 909830483788398628) (lf 3293443) (lf 3293443))) (node (node (lf 1564827) (lf 13825064984) (lf 1564827) (lf 1564827)) (node (lf 103916332482716) (lf 1008926169741606984) (lf 103916332482716) (lf 103916332482716)) (node (lf 66527500509225) (lf 7231889363602151653384) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359031) (lf 1044928579018031146) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79790579942186610048679940) (lf 3309933) (lf 828760194145517618) (lf 79790579942186610048679940)) (node (lf 127555698237576) (lf 117659019165736) (lf 127555698237576) (lf 127555698237576)) (node (lf 16040714439) (lf 108858027065380) (lf 16040714439) (lf 16040714439)) (node (lf 68727597867109) (lf 765693307761541140) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10035244966473436872712) (lf 107213927415852) (lf 909830486070214716) (lf 10035244966473436872712)) (node (lf 1466419) (lf 9298140892434703007788) (lf 1466419) (lf 1466419)) (node (lf 1753300) (lf 945860937456959544) (lf 1753300) (lf 1753300)) (node (lf 114852675792889672121417788) (lf 1098959680724369428) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269787) (lf 9664102416) (lf 1269787) (lf 1269787)) (node (lf 66524279136297) (lf 1080963974181027894) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990887) (lf 127550328922204) (lf 1990887) (lf 1990887)) (node (lf 3326229) (lf 1098987168514752548) (lf 3326229) (lf 3326229))) (node (node (lf 123156108116112) (lf 8264898035527627112476) (lf 123156108116112) (lf 123156108116112)) (node (lf 680003) (lf 1080983765390327898) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 801715506637062152) (lf 7315742795) (lf 7315742795)) (node (lf 3293509) (lf 882798991627550762) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597575) (lf 3162451) (lf 945853783786012720) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 131951865233436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 891817738707189768) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584210991) (lf 882780299929878536) (lf 7584210991) (lf 7584210991))) (node (node (lf 1269899) (lf 3473785) (lf 945853785531105330) (lf 1269899)) (node (lf 8633913991695749628042) (lf 1080956277599633448) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410953392339) (lf 105014769352746) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147479) (lf 8560090972305744085012) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 14228676692) (lf 945863680062013508) (lf 14161207443)) (node (lf 64325255864371) (lf 123156980039726) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725987057755) (lf 909834889686761540) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105583) (lf 97859890708516) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569877) (lf 9298140877041540218896) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399583387) (lf 138552290541646) (lf 103916399583387) (lf 103916399583387)) (node (lf 16443580645) (lf 7453151213295266594824) (lf 16443580645) (lf 16443580645)) (node (lf 3522847) (lf 1098969576328527910) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 1044938474622779440) (lf 13221568645)) (node (lf 31338833174565) (lf 6715389554328785485864) (lf 31338833174565) (lf 31338833174565)) (node (lf 1477237857281671176) (lf 105013292957716) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 13577380161132323242088) (lf 1098953083654471688) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 85771571773572) (lf 3506559) (lf 8560172056890246201400) (lf 85771571773572)) (node (lf 61026049777679) (lf 819749695013699628) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135158293) (lf 107756703440944) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259417144) (lf 846758099980615700) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 117108525670533) (lf 116559171977288) (lf 1098987168514932806) (lf 117108525670533)) (node (lf 64324987297813) (lf 14630469684) (lf 64324987297813) (lf 64324987297813)) (node (lf 794719) (lf 909835989198389318) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 1044932977064558628) (lf 8658034785) (lf 8658034785))) (node (node (lf 270359) (lf 927836086473162776) (lf 270359) (lf 270359)) (node (lf 68723570860077) (lf 138553498501216) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040911047) (lf 1044909887320260616) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 945847187387596838) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3228003) (lf 111057922768944) (lf 13355901063)) (node (lf 57727649128457) (lf 92363808997416) (lf 57727649128457) (lf 57727649128457)) (node (lf 7315628107) (lf 1044916484390510612) (lf 7315628107) (lf 7315628107)) (node (lf 16577896691) (lf 747678905225494548) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 11274616867) (lf 1098979471933669432) (lf 11745222795)) (node (lf 26941189333009) (lf 981879282807144492) (lf 26941189333009) (lf 26941189333009)) (node (lf 12617996332616565440534) (lf 891817741525762098) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9298289549712696230074) (lf 909808494763917332) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429905047) (lf 8855193839290336739344) (lf 1044950569519480914) (lf 14429905047)) (node (lf 135801968418983) (lf 1080981565829988404) (lf 135801968418983) (lf 135801968418983)) (node (lf 843877) (lf 111057922941002) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 1098981670956531748) (lf 3293449) (lf 3293449))) (node (node (lf 1564815) (lf 15033171992) (lf 1564815) (lf 1564815)) (node (lf 1135011022429847708) (lf 138546787582024) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 108807751488355205487591464) (lf 765686710691774472) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3277113) (lf 801734199408476202) (lf 3277113) (lf 3277113)))) (node (node (node (lf 79791760605869320014209028) (lf 3375473) (lf 8560136024794692288562) (lf 79791760605869320014209028)) (node (lf 90068884532267570048622626) (lf 11275272232) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 16175079631) (lf 115461539381284) (lf 16175079631) (lf 16175079631)) (node (lf 68727329169461) (lf 846758097833033748) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731956873) (lf 1335348) (lf 9002956967253887303740) (lf 9731956873)) (node (lf 63225878437907) (lf 819750793317351470) (lf 63225878437907) (lf 63225878437907)) (node (lf 51133398278219) (lf 105015709368376) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719037) (lf 882796790993436708) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3959644179) (lf 819734305072136208) (lf 3959644179) (lf 3959644179)) (node (lf 66524279119897) (lf 131953878499386) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925315) (lf 134148203970623) (lf 1925315) (lf 1925315)) (node (lf 3473689) (lf 111057922768932) (lf 3473689) (lf 3473689))) (node (node (lf 417827) (lf 95667980976156) (lf 417827) (lf 417827)) (node (lf 1728707) (lf 107764958093380) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 6936804508817045258248) (lf 16040943787) (lf 16040943787)) (node (lf 3260743) (lf 891806190882308138) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155655) (lf 3539273) (lf 909820590465564714) (lf 155655)) (node (lf 88253503491431971867082756) (lf 981870486713958428) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 116561454579844) (lf 105012487553032) (lf 116561454579844) (lf 116561454579844)) (node (lf 7584194667) (lf 828737105475076104) (lf 7584194667) (lf 7584194667))) (node (node (lf 756683911430455428) (lf 3506545) (lf 8560172053591711318066) (lf 756683911430455428)) (node (lf 129204361732267) (lf 1080956277062434856) (lf 129204361732267) (lf 129204361732267)) (node (lf 15034073232) (lf 127550328922148) (lf 15034073232) (lf 15034073232)) (node (lf 139104664576213) (lf 81370034864148) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1204243) (lf 981884785264377910) (lf 9003056046445689634876) (lf 1204243)) (node (lf 133603213631667) (lf 1080959575597154350) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003407855819) (lf 909832140706365500) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105000128700) (lf 93461709930532) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 10537361547) (lf 117657408552976) (lf 10537361547) (lf 10537361547)) (node (lf 1515702) (lf 14362001480) (lf 1515702) (lf 1515702)) (node (lf 1876069) (lf 1099005865245966440) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 127550328897572) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3342675) (lf 882806686598234160) (lf 1597587)) (node (lf 100616656707719) (lf 8855364982673246896156) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035945575865442498) (lf 74773166784520) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175194319) (lf 891787499184635912) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476885643) (lf 3375485) (lf 1044932977333436466) (lf 11476885643)) (node (lf 33538124898341) (lf 783720897994670124) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605092909203) (lf 882798991828877354) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880247) (lf 7305739396888977145876) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 15033720928) (lf 1098986069003305028) (lf 1220629)) (node (lf 64324987412517) (lf 954858786567913518) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725718605853) (lf 107764958068804) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 111055640854564) (lf 2056383) (lf 2056383))) (node (node (lf 10478164998020038606868) (lf 1008892084880637976) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 138001260044443) (lf 119861129461846) (lf 138001260044443) (lf 138001260044443)) (node (lf 7449944167) (lf 9002677715489687502856) (lf 7449944167) (lf 7449944167)) (node (lf 3309861) (lf 8560136018197622521894) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006706695) (lf 3342685) (lf 945863679390810160) (lf 1006706695)) (node (lf 57727649128487) (lf 7895981175048344272936) (lf 57727649128487) (lf 57727649128487)) (node (lf 6107521035) (lf 860290892853379092) (lf 6107521035) (lf 6107521035)) (node (lf 16175194345) (lf 801722100888141844) (lf 16175194345) (lf 16175194345))) (node (node (lf 1171471) (lf 927848735286345744) (lf 891813888537444408) (lf 1171471)) (node (lf 131403384971431) (lf 102266124582956) (lf 131403384971431) (lf 131403384971431)) (node (lf 12544308438262509879316) (lf 115461539381296) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8255332411) (lf 7453367392674450538516) (lf 8255332411) (lf 8255332411))) (node (node (lf 954848892909928580) (lf 9663873040) (lf 945866979670638666) (lf 954848892909928580)) (node (lf 31339772796967) (lf 116553870278708) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827035) (lf 1044943972181205062) (lf 1827035) (lf 1827035)) (node (lf 141304157569248) (lf 891813885987192868) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 86441664369572614215221262) (lf 4832264216) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723570745373) (lf 963883575726948424) (lf 68723570745373) (lf 68723570745373)) (node (lf 1908841) (lf 6936723444023752441864) (lf 1908841) (lf 1908841)) (node (lf 3162419) (lf 1098969576329019430) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40133852209159) (lf 3178857) (lf 127550328897584) (lf 40133852209159)) (node (lf 128104447402121) (lf 1080956277062271016) (lf 128104447402121) (lf 128104447402121)) (node (lf 182526178721860) (lf 12818186276) (lf 182526178721860) (lf 182526178721860)) (node (lf 16577880243) (lf 9002758786880050085908) (lf 16577880243) (lf 16577880243))) (node (node (lf 7600842263877932630150) (lf 11544059948) (lf 8560172059089269456956) (lf 7600842263877932630150)) (node (lf 62125695672337) (lf 9298086849239174463532) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134423) (lf 105015306715186) (lf 14430134423) (lf 14430134423)) (node (lf 68727329366109) (lf 945837292856688660) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 31337759285257) (lf 7822194185559232315408) (lf 1099005860212736104) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 1135039055815114804) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106994141370981130044981282) (lf 115455097012306) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 1044942872669356068) (lf 3457297) (lf 3457297))) (node (node (lf 6509830173) (lf 1135023662652096536) (lf 6509830173) (lf 6509830173)) (node (lf 516143) (lf 1080980466855444564) (lf 516143) (lf 516143)) (node (lf 1080992019110461608) (lf 909801896485978120) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506491) (lf 828755796099006506) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 1044928579018391594) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 100066027552796) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 47834058006599) (lf 105012487651336) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727060930605) (lf 7453331357280361742344) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1138699) (lf 3309941) (lf 891810588928819250) (lf 1138699)) (node (lf 102816082649227) (lf 954855488033030184) (lf 102816082649227) (lf 102816082649227)) (node (lf 16107962512) (lf 134148203995172) (lf 16107962512) (lf 16107962512)) (node (lf 138554908754132) (lf 6789203541226405904404) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 5570207763) (lf 1335368) (lf 891820485607211076) (lf 5570207763)) (node (lf 1089973376620322978) (lf 102266258800686) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1126021967331868874) (lf 103360469106748) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1056879) (lf 882798990016725028) (lf 1056879) (lf 1056879))) (node (node (lf 14698111123) (lf 9664659472) (lf 14698111123) (lf 14698111123)) (node (lf 1531963) (lf 983112) (lf 1531963) (lf 1531963)) (node (lf 7047258149) (lf 666607514057605128) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 1099005860212703268) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3539285) (lf 101161244229680) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 981870488727535644) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486466157489704943750) (lf 74774039224328) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911055) (lf 8560199052099731406856) (lf 16040911055) (lf 16040911055))) (node (node (lf 11611021451) (lf 3473789) (lf 846777891189915704) (lf 11611021451)) (node (lf 59926672416805) (lf 94562832252972) (lf 59926672416805) (lf 59926672416805)) (node (lf 8929206034056095482002) (lf 105014769713194) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1112522164304265398) (lf 8560117993903508357140) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 46732801155093) (lf 16107044931) (lf 909835982554611782) (lf 46732801155093)) (node (lf 64325524332597) (lf 12482723892) (lf 64325524332597) (lf 64325524332597)) (node (lf 6510321693) (lf 1044942872669577284) (lf 6510321693) (lf 6510321693)) (node (lf 1958079) (lf 134148203610148) (lf 1958079) (lf 1958079))) (node (node (lf 12684861595) (lf 11274616856) (lf 12684861595) (lf 12684861595)) (node (lf 9224227824150619963546) (lf 138552827412566) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7449927719) (lf 801715503818375176) (lf 7449927719) (lf 7449927719)) (node (lf 3227943) (lf 882796792604295206) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 1098986069003108400) (lf 9597689991)) (node (lf 26940786647049) (lf 774711502937882664) (lf 26940786647049) (lf 26940786647049)) (node (lf 1053962173398212802) (lf 909832138022010900) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255348851) (lf 891794094777729044) (lf 8255348851) (lf 8255348851))) (node (node (lf 5301723147) (lf 1597464) (lf 945857082992246840) (lf 5301723147)) (node (lf 1071961176664260774) (lf 117659287601196) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295916693) (lf 12818677808) (lf 14295916693) (lf 14295916693)) (node (lf 16980599003) (lf 882786898073387028) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691192343) (lf 6420169578360718196752) (lf 1098989367538188362) (lf 3691192343)) (node (lf 101717107957927) (lf 981897974504865844) (lf 101717107957927) (lf 101717107957927)) (node (lf 1585337444088922204) (lf 1098987173548294214) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3227907) (lf 1098979471933243428) (lf 3227907) (lf 3227907))) (node (node (lf 1564833) (lf 1080963973643681816) (lf 1564833) (lf 1564833)) (node (lf 139100906021037) (lf 1080980466318344264) (lf 139100906021037) (lf 139100906021037)) (node (lf 66528037642313) (lf 747672312182259720) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391797) (lf 891806189405732906) (lf 3391797) (lf 3391797)))) (node (node (node (lf 40133852274697) (lf 3178861) (lf 1099005860212703280) (lf 40133852274697)) (node (lf 127554691580040) (lf 11274879016) (lf 127554691580040) (lf 127554691580040)) (node (lf 13893198023) (lf 107764957872164) (lf 13893198023) (lf 13893198023)) (node (lf 2007157) (lf 7231889370199221420052) (lf 2007157) (lf 2007157))) (node (node (lf 1224996691971784712) (lf 927848737165393964) (lf 891816087560699964) (lf 1224996691971784712)) (node (lf 91882494582086001678942224) (lf 9298113870836938735660) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798001593970114710) (lf 882806688410271800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419804) (lf 1098959680724238356) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10330428896601853558792) (lf 783705504831881232) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772813337) (lf 131953610063926) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876163) (lf 115455969452114) (lf 1876163) (lf 1876163)) (node (lf 3195157) (lf 108857825738788) (lf 3195157) (lf 3195157))) (node (node (lf 10805813393) (lf 131949449314328) (lf 10805813393) (lf 10805813393)) (node (lf 565315) (lf 8855446081551400173658) (lf 565315) (lf 565315)) (node (lf 131957033566376) (lf 1098953083654111240) (lf 131957033566376) (lf 131957033566376)) (node (lf 3178821) (lf 846770195682263082) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3440975) (lf 828760191729549360) (lf 1138823)) (node (lf 56628540203047) (lf 116558702215196) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768226848834) (lf 882780298319224840) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 110016824881924623630630956) (lf 7305793433487435923464) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5033385995) (lf 3408249) (lf 8560199075189475590194) (lf 5033385995)) (node (lf 8633913991695816810658) (lf 8855446054063609479208) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102158438002440724053245970) (lf 91265841201190) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 7453286327881157722132) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 13826023502) (lf 8560199085085080240196) (lf 12013707411)) (node (lf 33538930286643) (lf 116559910174766) (lf 33538930286643) (lf 33538930286643)) (node (lf 9224371956382669815962) (lf 891820483057057855) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138689183988937637950) (lf 1044928579017981988) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8043618171440365453450) (lf 1080943082922901520) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399648939) (lf 123159127523406) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852564549) (lf 6936642379230459625480) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 882796790993518630) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3490135) (lf 882808885621522480) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 1080949680529866780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 81370236092436) (lf 57729259970569) (lf 57729259970569)) (node (lf 1974385) (lf 945830695786921992) (lf 1974385) (lf 1974385))) (node (node (lf 11611119761) (lf 3383707) (lf 7305793459875714990136) (lf 11611119761)) (node (lf 12617883818) (lf 1080958476085526572) (lf 12617883818) (lf 12617883818)) (node (lf 51132995624981) (lf 105015306240048) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955258445950943288) (lf 7305757411287486660628) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 83418980840616371454885892) (lf 16912769148) (lf 945864780647383110) (lf 83418980840616371454885892)) (node (lf 33538661720085) (lf 13825065012) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718556701) (lf 122608700719172) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067569) (lf 891810587452260388) (lf 8658067569) (lf 8658067569))) (node (node (lf 12684861589) (lf 94561490010136) (lf 12684861589) (lf 12684861589)) (node (lf 33539064504349) (lf 138553095848026) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577798375) (lf 891787497707962376) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 891803992932794406) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 1098987168514752560) (lf 11208351879)) (node (lf 57727112224777) (lf 6862972514117985091624) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634058124478159274122) (lf 105013293318164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896947) (lf 1044916484390027284) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731956871) (lf 774711497837576227) (lf 1098979471933538360) (lf 9731956871)) (node (lf 26941189365801) (lf 11543707692) (lf 26941189365801) (lf 26941189365801)) (node (lf 134704470204565) (lf 860290894866645042) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846250203) (lf 891794097328144404) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642899) (lf 756683905725431824) (lf 1044950569250947154) (lf 14429642899)) (node (lf 135802102669479) (lf 1080980466318344244) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585337444088922144) (lf 122609103241290) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3350935) (lf 103360267517988) (lf 3350935) (lf 3350935))) (node (node (lf 1826971) (lf 14227767320) (lf 1826971) (lf 1826971)) (node (lf 138551150198956) (lf 1135030259721961544) (lf 138551150198956) (lf 138551150198956)) (node (lf 108807751488355205487820840) (lf 7453250292487068925960) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424567) (lf 93465736511530) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760605864921497911300) (lf 3342701) (lf 828760195219259442) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 119858042454056) (lf 1400875) (lf 1400875)) (node (lf 13893165199) (lf 111063492804644) (lf 13893165199) (lf 13893165199)) (node (lf 68727597867093) (lf 9002776801278559600660) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1225005489071464456) (lf 11678277678) (lf 9002920938456868274236) (lf 1225005489071464456)) (node (lf 32439284441139) (lf 9298167914032467279916) (lf 32439284441139) (lf 32439284441139)) (node (lf 1835222) (lf 105015709237304) (lf 1835222) (lf 1835222)) (node (lf 114852565098911132447113276) (lf 91262686642212) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1946378259) (lf 79169669464080) (lf 1946378259) (lf 1946378259)) (node (lf 66524279136281) (lf 12482838586) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892547) (lf 12818677852) (lf 1892547) (lf 1892547)) (node (lf 3375385) (lf 945866977925742628) (lf 3375385) (lf 3375385))) (node (node (lf 303139) (lf 8855193845887406506012) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 1135039055815180400) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 8560090965708674318344) (lf 7315742763) (lf 7315742763)) (node (lf 3342661) (lf 882798992701292586) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204363) (lf 3195219) (lf 97862709297200) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 10469965852) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768159698950) (lf 909832137216704520) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449731119) (lf 8560172030501967134728) (lf 7449731119) (lf 7449731119))) (node (node (lf 1400971) (lf 3506553) (lf 9002956961756329164850) (lf 1400971)) (node (lf 1417261) (lf 9298239969427482083368) (lf 1417261) (lf 1417261)) (node (lf 133605092925651) (lf 860285396771553322) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147447) (lf 801722104780570644) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 14362632278) (lf 945863681135755332) (lf 12013756563)) (node (lf 33538661834789) (lf 131953073193006) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332555816989) (lf 909834883244310596) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105567) (lf 101158828245028) (lf 2105567) (lf 2105567))) (node (node (lf 10478020867438799962132) (lf 9298167898639304491024) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 138001394393259) (lf 123159530176596) (lf 138001394393259) (lf 138001394393259)) (node (lf 15638241477) (lf 7748299118475156291592) (lf 15638241477) (lf 15638241477)) (node (lf 3178789) (lf 6789203551122010554406) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1220741) (lf 3539291) (lf 103361341259824) (lf 1220741)) (node (lf 22542605918217) (lf 6862963506918730334248) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 81370236190740) (lf 1663051) (lf 1663051)) (node (lf 13577312605488510992432) (lf 1044909887589253128) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 94567664795780) (lf 89619861536784) (lf 882806689282687032) (lf 94567664795780)) (node (lf 91277957943850287122169870) (lf 7822239236948668891180) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327672045637) (lf 107764957872176) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710125199416) (lf 8560136008302017871892) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 85771907383428) (lf 119859854393416) (lf 1044943972449714246) (lf 85771907383428)) (node (lf 93091568025198314593337380) (lf 15033172020) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 778331) (lf 945864786217418822) (lf 778331) (lf 778331)) (node (lf 8657969249) (lf 97863783039012) (lf 8657969249) (lf 8657969249))) (node (node (lf 270351) (lf 963864884028997656) (lf 270351) (lf 270351)) (node (lf 68723570860061) (lf 16107110512) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911015) (lf 74774038741000) (lf 16040911015) (lf 16040911015)) (node (lf 3408175) (lf 945847188461338662) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13356032135) (lf 3260771) (lf 1098989367538040880) (lf 13356032135)) (node (lf 57728185999369) (lf 927833887449972776) (lf 57728185999369) (lf 57728185999369)) (node (lf 7315628101) (lf 105013293449236) (lf 7315628101) (lf 7315628101)) (node (lf 16846332147) (lf 6567788569145960087572) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706443) (lf 11275624488) (lf 7305793462074738245692) (lf 13892706443)) (node (lf 62125695688745) (lf 1008900880974020652) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104422856248672278) (lf 945860937054306354) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072701) (lf 8560199058696801173524) (lf 2072701) (lf 2072701))) (node (node (lf 963870385950048390) (lf 9297915697060171284496) (lf 1098993765584830546) (lf 963870385950048390)) (node (lf 135801968418967) (lf 1008926169741606964) (lf 135801968418967) (lf 135801968418967)) (node (lf 942181) (lf 122609103372362) (lf 942181) (lf 942181)) (node (lf 3326217) (lf 891820483057057828) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627507527822) (lf 16107044888) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 138551150084252) (lf 8043744299713359953998) (lf 138551150084252) (lf 138551150084252)) (node (lf 108807751488355205353373736) (lf 828737101985349640) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3309881) (lf 9002812842170206535722) (lf 3309881) (lf 3309881)))) (node (node (node (lf 92918464454791) (lf 3408241) (lf 846774593728774194) (lf 92918464454791)) (node (lf 90068884478223274941366282) (lf 138549740404776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101190289) (lf 115455096930340) (lf 15101190289) (lf 15101190289)) (node (lf 112434676557187077582258228) (lf 882786895388868628) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10805715081) (lf 548916) (lf 1044938474623041596) (lf 10805715081)) (node (lf 92484965266054652776169490) (lf 837765192095268910) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 67626206978123) (lf 101162318291000) (lf 67626206978123) (lf 67626206978123)) (node (lf 140754468946164) (lf 909818389160312868) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 6107127819) (lf 102264245534736) (lf 6107127819) (lf 6107127819)) (node (lf 66524279021593) (lf 12483231802) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925283) (lf 134153237332060) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 1098989367538040868) (lf 3490073) (lf 3490073))) (node (node (lf 1368227) (lf 10469408796) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 127556167467103) (lf 1613893) (lf 1613893)) (node (lf 16846250187) (lf 7231952413996934955016) (lf 16846250187) (lf 16846250187)) (node (lf 3293511) (lf 8560181056392919564330) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p40139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13be2a484ee86c70fac1b1436787d60d9a18ac20306290c3e101830e8627080c189429d84020a72217c3f9085d10ae1fc842a884f0fe4213442987f210a2229c3fb08a511561fd8454895b0ff425645178a8e145a289c5470a2514462a385108a2b151c28a518187f64602254c3fd0951497e100925ea41b080c90651d787d6475a204c041081146de0ff91b689af010c26b52b18b3a1a32957c16d255b213c3bdc89b0ef50b4611782350b7e0b42955c119028d1e563ca81c6a55300d420152a78aea1a323dac89b0f6920de42a88368faf226c3eb52a580ae077a951c6290c954a8634084030fea223a94fc10d25094a763b9888e85971cc416581dea537038406e802888070fbc2015177832245da94cc2e305ca2632255c3fd09554a5e1f680d923794a5625e911ca527079c42b81a30f231fb43c8526ba4d63d8c72684b71ec9155e29e8556881700f420552918b7617aa947c6250c461612946c84f1133226c44c49cd939a26bc1bb8a68939b0dfc1ba89cca51716ec2f352899dde449c25d915aa50f1c6c39186fea50b0fbc01a81352496100a255c66d095549ee93d89e0a5071d0438050fd9d8643f425d90eaa503413c74684bb20c912ae09184aaa4ff0fec3018584875b0fa41d6527d80a6020a93dca7d06e62dc293cc71d0e0949de02982348953151c2a484a8a4eb170c2df8730a4e70a0c1d5430183fa0c02938c2e1164149be1fe8119095549b636883aca4d749ac72984b31ca949ae26084bb1f01483e3a0920ea4d30ff4255526790d61d76424875ca4cb0fe42dc842aa4c707fc2dd8230875f0fa41d7526187d21b441d7525f8c0602ac14d525d8e6a19e437942d387da0b4a92dc58d0bb5496616792578c6218b42c25255886e16342015253a30a494c59483771685494e8c289c4a4a307ec04c82808feb21243fa524f821e00cc19e84bd239e49368e481348ee721243b9524b8fee1dd63f587748dbb15ac2b686dca31317148c452498262068a3b3c851110a1d9c07952478c3a0f9c17080c9057d491639b86c30c1a148c37a864110ff22a4455887ea48714f439f85548e1302dc058870900ae00a28fdc591005e47ea920c7b70f3d48fe3e3876ca47b026413f47c791461f1a91dc2df12d948e691c85990b2a44b291ccf690b223daa91bc123095d0d2e1f2834aa46b1d6c3f8523387f20164072842ea4630d3c8c44309805246341848366a45f0284228522d8316061c228522b8a92463c014818503bd1ef645b87bca45314f42aa81a1244f2134912c8ab0f11031636686cb0b090306060800f018908ce0ff8232a4470284229518983fe4622910c5ff08a6113c01086d30b09487e3678704a43b05ec282521b8142115290cc6d30946144a90bc3d30e0d214e42a8852a42b00fc8d78028a4271b240c08392a4230fa436c920f8c461cc2906c66d02460c42905c65d0d21482619484c5021a04da903c58f041948162d8804d0839480e11f9201841647fe03b91fd8f421d6e452875aa3f707dc19c82b3041d47e608080bca3ef07dc3cf87ef10ce0834201867b0bb547d63688730a3e71d0437f51f18d9e1bfa8f7c16d23db20c445b8776a3d7095c10551e98e961fba8f3c2510542082a8f2c56f0ad210aa8f1c6e709861a0a8f0c0bb035606c40ef51df873a077a8eed19910dd21c64498870a3b706d407f80baa3b30ce437486828ea71d4c4468682a3af1ab40ae8366a3ab18dc24451d3820202128e8c4bd021e04da8e7c599067a083a8e6c3f50ca2043c24c51cb826e47263d2877190f61dc28e3c1510d3a05c48e2c6bd23871dfc42a889ea38313540a151bf839a072c169872906d146f631482d2a3770f940a7869f069a1af48dcc7d5116e22520a4c6cf0a25050e0a480110285023604f80ba81170234006808aa3670fec8d951b78b7609941aa805b046946d68d7813ea367180c0558452a36315842ec51af822a044c0ef51a78b3e3e323d5d1a70f5546b61f682d0a2db152c319847a85570aac78a4709835606c405881df022645b2383c7070e321c228b6c1ff017a00a40d581b122d946ae8c781dea35341243d9c45d20891d5e3ab87b290131ec43ffc8490ffd1fe645188088e971d2c3fc51a79146219a26bc3f709ad1ede45187b6a34b117482451a38bee17d47f948238ea6208a434c5ab08351d363a688688ff71d343fd47c987ee134c20347ad8f5a22943e444d78b42135a204c3f70b3e102226bc4d708150b361f682cca3431eb445287b8a33f1cec35c519d89a6466e1fb840aa333228c3d5519787ee10223ddc8930f75465608c84cf028d464e4289191910a1d9a8c7c15702b600a28c6c15902aa00a28c5c6cf0316144a8c4c05f0469461e08b83108d2b01fc04080288d1f1a542b6868ea30b46141be8371139946165b8836f13c1460e0ff82c505292de61da8b78a303061c0c58454a2ff07fc00e8577046d45ee1a78386841707dc105517383fe15d41838236862f0c5c8b9917b1eba0c6484051778e421c6414483ae862f45dc197831706563d028bad175065e0cac797517d8e421c640c483aca2f70c741998f32a2f324c446282e111f145ce8b99177a2ee0c8c19c8f30a2ef3d3c18f9078a2eb3c7c19c9034a2e73d0c8398327216945c6390871f22df015c8b6c05b03bd45ae01f8146a2d30aac15882b31e0d) (q (ReplayFast.packedGroup 6 0x4aea9afc03d080d4d7608b8144a6b715ac2bd8690a69f0a249a75327a64e11aa9acc0cb01e54d5e9838402a6ab032c90353298c1a4ca2975c72525d54d4e418884b0aad4d46115934f860a00a29a6c85325754d2e059922aa63f09dc0bc931e830f06140c38028a63f0efc98f5349829e05c2403c76b100d4d1e330926e90770d6c1884793a3221e4a40ac83b10294d160c49260a687061409d81b8a55b155c9568172a6831c6c3918704a67b1d0c99e533f8232133c0a2533d8da21c1299dc741243d4ce63528730a66f110499ac61f08d54cce36a83ad0ccf199c39842bf8c3e0afa998c74d0f414cbe02a8084a65b180414e532b8db20eba994c0c90c3a481a993d2bf01e54bc61df92f0a64b1ce495d532385061c6438e83af03a64baa990c179263f1b141ca531d8b42466a98dc83309c14c6603780f4a62f1bd4458931590a6153a989c1ed00de4c462ab92ad02e14c3e0208406a61b0b34169862d05354c2e3bd8764a6130694912884d0aa14c1e3d487f6a60b01bc07b9303a326155a980c6c925ff110428252fd850e181297dd18d06d14be6069846ca5ef1b6c28b52f5816a4bce0578028a5e305e429881e7109a48940d252ef807e02f2976c0d925d70a0c8d652d98c1a1cdc29c817b0d86110437a92d90a094ba63c5877b02d94b9e37a88b38f2222ca972c1810d920e52971c05304654b8639c852d0c2a493a96fc5bb04654b760c58514a5b7171421652d98fd622c2963c19507a920fe96386408e1f065436d85148c8b1e0441f463f8c8a1c3c31f52d781b246b296ac0d925414b4e2ce85eaa5a305e40d252cf834a489e91392baa59b186c965c40f08d94b269128778a58f4b042ab52c5881e10ea961d21d010d4b064298886a407480c07a52bf90261d8295ec0d905064a8631491aca4f718cc8d652738c3e0b0292cc59f0809495641187f2a49f4aec37a923d90c6213291dc24b1e5548a63fa8796a443216c425521d809e01440ef520f80161e5a904c1c710bd481e079864124071dac4444083802e020a8fbc5972541159e4308566a3cf1b0c44251e3819603d28f0c7390a624aea8edc4b91cfd476631482cea39f048c33683128e1300fc38451bf8b2e47da165c3ed059546ee01f91e086130fac18442d183fe0b424e6c3ed24b122f60f39228917700bc90145538e7a154a45cc59123c522de2cc91d8916b0ddc8dd48ab80624952454c6cd241d22961f692729147273493d489b85d248ea449c1f7249d22362fc923c910b14fc90e4883839e46fa434c3f110d121ee01991ce90f307dc90348558072476a424c3fb244120f601a92088fdb163c8f342ff83fa0bfa103c1f7040d0afe1f382be84fb07ec13e428183f60a0213fc1fb04fd11261f98448882f0fc420b441d87e210721a6c3e50699087e0fc821e843707e410d421d83f2087210cc1f904310b061f382c086930f941a442c387ce0b0a106c1f7041908260fb8208841f07dc107430383fa0c0a24bc3f5092d10661f8841888370fc420d441f87e2107a249c3f50925126e1fa849a892b0fd424a45058a7e1412235c54308d51e263f687888fb71fb43ed47818fda1e023b5c7ed0ed5071e42a81c6905b2154416478f90aa1e3a408c8551021206e42a881a8fd7215441e476990aa1da23bfc8550efd1ea63f587a88ebf1fac3af47cd8fd61f32005c849001521164248844904b21244124865910a220a40cc885103116ce44d85b29057226c41547d191361f42419c89b1065201644d880490c722ac454483b915620ea414c8ab1051203e455880e8fc722ac3f147cf91561f3a42dc8b710b51e0e45b8782907322dc41c4831916e20c2409c8b710251f8645b87e08fab22dc3ea475590f61d52430c87b11191fa643d87e88fbb21ec3ee41839126060a421c8931085202e449880a8f8b224c3e24621914a18823cdc8a30f351d264518748903b228c40e471791721c5a42fc8bd0e2d217645d871690b722d438b462190f218822d9c8650b65159e42f856690b321742b3479d90b6159a3cdc8590acd1e6643185668f2f21842b341c78f36071a3c9c799038d1e263ce81c68f0b1e5c0e347838f26071a0c1c78303051d563c2818280171d5400547518ea2002a3a7c74f00151d263a4800a8aab079c29e8555109a22ac3c48179034622a436286f3109622dc3f0832907270f8c1c9439587c60e52281c53f0a05137e2a084de89bb150426e44e18a821382236c54308d912661fa8498a57714f42a9454f8a7a153a2a8c53d0aa1102e1fb840a8293151c0a452798e4a49e293bc1ff24ed49fe100927ea4db0fa493652b98b3e3da2918c5c524614ade0f69242a4a317e4928522d87f648b2917c3fb245d48de3369236a4370fec90d52b580aa4792909c3e32425488e1fd9222a40b0fc490252198a8e48628dec3ed23794ace0209196a33b167c8ce47c980861f22167c3ed059d0b561f682d488f7152c23d429584020a5214cc20105310a5e10082968a1f151c287440787ee101a202c3f70809115e1fd845688a30fec228444f87f6113a8c3c203230d0d961f5836486d30fac1b4436b87d60daa1d8c3e907610eae1f483aa87530fa41d4423583fe08d2118c1ff046108de0ff82368537080414d51838146460a186c20306190c461018310895f0ff4257422f83fe08ba216c3f90859) (ReplayFast.packedGroup 6 0x10d402583eb0eb21e7c433807910f2176c1be838719f951062d583f103fa0fa41f583ed2882512c04f829f053a082c2f885730af61e7c11b874b0f36006420e865b09b649a46b6545987d20fb432c544188b6027c1f483ed053a0a54301829f198b082c3d08cc50e9a300631d85d890bf0fa41f083ed1a72353c6008c8d1b160fbc01b84370cae32d422d8d610cb30284a2046578b56012c0fe85f70552082c3cf87a70f421d2c3cd875d0e9a21a420e865b0cb2195c03c85d90bb6186c26f873b106e217a9f7d477092d356e017832710f132c62d583f11ab530c6648946f2566161c2cf85a107da0fac2b48231047208dc02983e90ad6005c14e856d00320c546188045001a101c65893ef1a9651cc6a1845508ba34f2658cc851b0e360c6588ce50996134c15483271ad2516462d53ef87d20fb414e93ef18ca32d464f8cb309a600bca448327187632bc43c942711714fbe2d583f103f64fbc6468c8918d2522426985f70f3630d4640888b065222e29f7c1fb086a16ac1f8802f291633a46c584cb0bee0aa46b8820b0cb64fbaa45c1fb0b560fc4a44948b064e21e43cf8d5b8e961e6c43485f90bee11a42298d5aa91752240fd8ce709a617dc6208ce10f360cf444588b8a913194c32884cb19bd30c66188c2d183a30a46038c0d182217dc1f885ab03ee0aa43298327290f1e6c3cf8208a90b4cc42ec54838bee1e6aa40c57308a551fe2ba8314a8fb043c3288496904717c491147fd90461ff28fed1fd041551ee14a8c9ea8f30a5c64f543b821a0c94a1d51d581d24752a3bc8250f4d51d600587a6a8e71c9c0ea94718996144aa37c3eb07da51b62e2805f046d51ae019833102ce50eaa34c573002e08daa33c08528cb005c05e5463856e030aa30c46f2365105e2d58416a8bf0154216545d8b421012a2dc6610d1551663298033041e1e7c3e3810d06021e9443084bd11261a0c34094578e6a22d2a2ac3e907d6048c3368314a8a7167ca12519d80864672a28c8710c2d513e5df837716dd51364c782d91641512e1f483ed2879512609a929d0d01511e0db83d4a88b198c1875443803e0512a20c603053950fe2ce8690a87b027c14a543b826a472443c543987d60e1aa1bc4350b56012c20e5435806604d48e4820ca86710c42d5925aa4df138c937543189c650be2dc842ca85b196c0888496a8570fac929440b8b4213442054c9187d60e1c9298c90a853083c340942790c21e92a12c03d232d508e1f583ed00a608ba9d1c61d274550861f186c510b5507e59a83b916ed4c1e983820a894f15d421584a68cd708040ff82ce894f129c27746678cd6199a1a4c69f05ee0dc41a446f58d8a1bd29bbc02925364ddaa0ec033040d506e2d092b2a8331a1c3449256a82f46b41698287044a1612a0ad28d0d7d4cd60699334a8271c6c394864aa8231a740a884e0a81f214c3f592bb037614129cbc1ed01964e5c2ab540d805e094c2cc8333281701e4a04d1fd0419501e0ca86db0a254e3e39c938ea80b07ac03792ac81ab035406b8028a8070f3c93054018d560daa9ffc7390a3a4aea8b8c71d22e20b4a9fec1ed26b14fee0f68556a7f31a8c0a9834ca6430f1c13c9320a7ef14c40d244df82a21a7426f53f59eb63854127903ea7e714e497353f1a786030a9f7c7a90f31414e829843320954fb68368e3f049e3e329f5c2531e554fa62cd8402a7cf48f437c52e7877e4b9a9f2d3e504b609347c653e59e5a095483653e3a7c64f947a5824f20614f9612e82571e3d4f8e6ef8e0504a236c29f0c84f10a2226443286bd0e2a18f242bc11d00511f6e2ab93db0fb6215a9efc4cd09dd485604f820124294f760f3817b0a3e4b3a9e7c377279d4f6e1bb814f0d3e0d329ecc5cf15414f5e30786f8a7ab057427749a98a3a26a29e9c1eb02e14f4634e86b8a79f053c9e3411d824204740ef53cd8d8a4b829e5c6110c1a2bea9e4c49d09ed28c6296852f0a3628c29e3c73d262307ac98853c5801a005c06153c387d206240ef53c183120eba9a4c06f269120ee8b9883aa77f09e497253bda7220c5a9a2c3d1268949b60c4926ca777198c34852478d92491a2f7c1e50e6e4ca22f6c5ed0ad217ba8f0c1e50ece47829dcc0e104560b4a3c9c79301e54ede98180f482d305e41f181e5033e1e2c3c3877b0f0603ac0b453a1a742063c18653b58092087a9d9c06f171d4ec624493838c664e0a9d7c1d906d54eb60378170a74348349d0830ea757180414d53a98252078c0d153a783ce47829d2c6c30de94e8e1708640a5d34ba40d453a18cd6144a9cfc03b01094e760aa8362851f0b34147918ca73748740425399860a4a6a9cbc46b272b2064428539385ee484a9c8c11706194e3e95d923d0de52c9606580c916494e3625784d8a49f1ce4927538ba5360b4a9c4c3fd07f614429c1c0e505a5491e13c924727060e5298dc019027d4b26964819e902f4c6c40b5387831e077a9c2c8b303494e0e3f187bea5cf05e436292e703494e060b9937fa61603ba9bec77b0f094dee02485ad241d4de601f80ba8aab14c42aa5377850a46b29bac17b0a054dc611082cf059a1ca49b8537384420b4c9b8c1d906d14dbe0be8392a6db0a0c93dc0e524f54dae03182110b8e09ca9b4c7270e094d9e8d78144a6cb1b6414583aea6670fa49995363807648740145361a47a))) (q (ReplayFast.packedGroup 6 0x10c42228c211a7e191601c8101265d111640e810f0ca2474409a879b092e1264340868303c6054422286c30a4a2214359864502e1303601b81dd048221e43d387f50ee650cc60683e907d60fb404f829d0af60c3a606c3ef28aa0fa41f58cad196a043c25d8663026e22ac18a8199181a004400f91f8a86700dc0ee824110f207742d683e907d60c3c326866328651fb6a11803703ba16b41f483eb07da0cf4186830f003e19342bd8663053a32d4a1987ed19a550ce1f781dd03f21e7c3cd85f71b15508e17a83e907d6508c9c88cc5067a3122a11d4551a460fd40ee85ad048207e41f483eb07da0c349c8830f003e3124326857b00660a7443c8ca50f3e1e6c2fb8d32a81732949a3c2bb197d4c9e03b92670bb14a7e43385d8a46b0b6458f52298b5617628eac053273d360e17089c2992319849344c318b3a13448cd41dd992230c46c181dca37f2da41bb8b8e9b0750ac67e4d77821e0fa41f59455062a198c6b84d4b833202f26a1c031080648d403b4cfd87d60fb4931826519da0fac1f6926304ca33dc22f8cfc9a3313349344ce586ee2aea66ec3e907d60fb414b94690529077661881dd19ba163c2c68c6e99bb34b42cd8c8483bb30c40ee8c909963206441a4c7382221d22634c101273d30b60a893d1184b470c0b64c1f85c22c5a608c4db09e92ff61f5838290bf131494f479d809601e2338c03302ce094ca0546578af61a322ebc00d003205120eec1dd0bae360c3388657190a0c9c6724657a3aa360ca3783eb07da0c9c01b8cdd19ce10c432b822f0472304410582af196d19c6637832719b1175e0ee946f0ce234646968c6f1a6616ac2eb8c19086a095c01793270419175ea378d190b56508c1318239197e33b4157863b0d66082499885d68ce30774a378c1f1a86217c3388c89006e1e74616942304c608e467e820d0d661e843a694328f3b00dc2188257268e100c25f8d768ce3217c5fe865307d20fac1f686710472095c117823128461e7400b85730bee0a746064c1f83ba217c1f7946f184a31cc66e8d4b03ee00dca2a8c1f1a7e08e432884b9041a1e7c3d387a50fea21844558683288218243cd4c25886231a4a2a8c1f047230946448d6d006e12e4650d3570419309660f823928aa10c42d583ef07d20fac1f6867118fa194425c8c25046e15cc2ba8315003e045c14e8c3518ca00d40fd85f72452100a612c43107de0fa41f583ed008a005c00c8053062a301c2bd88ab053a1fbc63281fb1961307e1f483eb07da08bc118801928fd19c601b81f7086216ac1f7820d237e1e9c3d087f50e9a100ca1985d90ce2181c3cd41dd83ba307c6508c24a64f1e843a685d90c7632fa634d46f07d60fb466c8cdd18d2339c01b8657045e08e46088878984b51bc1f483eb07da30946628d8318d2339c01b93270ae6195c11782391822082c14f82a928f1304611c85ab0f421d342ec863b196d195e9938573006e0fa41f6801700a60a746088c9f04ae195c154820aa64f00dc1f483eb07da08c411b8239002e014c608865704160a7c154947a9b070fa41f583ed1a9f0c3c18685751a7b006411b4c2587d20fac6124cc587d20fac6624ca187d20fac6508cc59a72511466c4ca9853a0ada650d46f07d20fac2188c2599ba51146a74c1f87d20fac6c3944519c907760ee885f1a59307604f829c90bf360c22f8d7283bb0fac1f681dd240e510442f8d39183234cca11826300a608e465f8ced046e0abc31d83190ad215d4104879f0f421f1c3a685d70d2212c426684d51a46312432d8111006650ec1bb830090bf51bc1f583ed006e217c6168d8b1a96508c1318053086208e467e8237063215a42ba88790f4e1fd420184b10d21217e01b944128de116c60f9459183a17c42fb885f181a508c1318c9d194218ec18c8ca9086208e4a42820e983b1e74326865b1839307e01b944128de307c69e9327284610c411c8cc4983b307411c94231849307660e8c2588be309260ec037288251bc1f583ed00a608dc2b4857310be082c3d187a110e21d3460e863b08be332a60ec5d90c2e10c436f8d4f1a7e1334345479d88b600dc1f7944103fa0fa43ce87990ff61ea460e823910f2082c18c829f05524c9c92f8ca104c6303260ed46f07d60fb411782312846011400b8573183a307c229843108d221a2a20d46f07d60fb42d285ab046e014c60e53278e4e0fa439783eb07da0a7c42f85730c0a08dc00b829490bf0fa41f6829f055e0aa414b8c9c83bb077412b920683bb51bc42f81dd1a32350e6a5946f08be350a0eec1dd240f31bc8eacc8917fb117c64046578062116c99341dd8b5610d402583f128de1cbc0ee83e1005e481c5fe8d332882195c3d387a1194a1d743a6945900ee176423d91d4a8830fa443c820b064a0c7c14f8c49288e340a9a3c02f0b5610d402583eb0fee1fc43af87a90e9a01dc43c820b0bb20c6417383871971481e01785ab086a012c1f8934711561fbc3fb87f10e961d7c3d4874d10d201e403b820b0bb2176c0f480cb0e76184430d82e7240d4d1e017843500960fa42589441268e116c993887904160c9418f829f055230eca238ca2a64f16ac21a804b0f3e1e9c3d0874b0eba1d34434807900ee17640f480cb0c7618e49935347896216ac21a804b28e61d2c20e84db1aee13042598c5f268e35b2a39c02f0b56) (q (ReplayFast.packedGroup 6 0x12c448387a70ee61c9c1f487210fd61bfc1ec8199189204da0edcc530fd6241c64681db16112b0e2588137021e133466f49078b3600dca1181dc83b7043401b84b103ba1e7c3d391990f8e20743b9813705fe0d1c11e81db06010bfe25884cd19ea33dc10dc5251655076e32d8563021a077410d82ff043e0114024804d0332076c39381d507d6133409285131aca32b46108d3f0a4a09e401c947b07f22b0c48392f298bf216c62dc8950d79315e6408c41067a33a2629cc5318be0c946734c538fd60c9463e4c49821a2c2663e8ce68fd7315c22f8c5e87930bec90383e103ba0fac66c8c4907920d1c1c38cec879307743f5832500660f246818c531612081a629c10d09621e9c3b98137033a349a1e4c033064a04340ee8c5304350bee1e482fb18b6312243ac01f017d1eb62cc8653041a0c043e3879e843721d43cf820d0abe157418087ad043521d68cc87c710e9316e90383e119b20c941f68b0103ba314e646940a85f70f2490383e105f6319417d8c9f18ee32cc26084bf0966316c6318caf18a532ce17d8c9f18ee315c25d84c51afe35cc6b28caf8b3a328e330869098ef31dc0ee85ad0482166c01b9439188a0d1c18c820d0f3e4664627821a98ef0774120859b006e0fac19284c1041a1e7c8cc838703ba16b467b834718ee086a64fcc8d1876130465742fb991a0bec61d8c8d193e0c9459c4c8d856a512a642c8990f153206193832518c50bee6408c5f19ce166c01b832505f6083c1508cce85f70fbc17d4c819902117c62b4b2b82222caa640c2a90b3600dc1f78c7d064a083c17dc2fb0f3d31f622f8ce098ef0aec6654b2b8cb612621e4d20707c20f2466b8d03188e0fbc01b859b064a31b43cf8d111656116c683945905f6328a595cc470982343217dc1dd03f20fa41f583ed16562ccc58282fb287531b60ee820d047632ea10ac1dd03f20fa41f68214966307740fc83e907da0bec5808215842e08543cc87490be2023c14e43c9a40e0f8459883c918912c2614f82a7289632921e4c3e119b20c7c0ee83e907da0f246528391268e2bfa1e4c10d00660c7ca2c91d31a3a34cc2f8856b0af60fcc2ca8c690f3e1ea43e38b090dbe0f22584c1dd03f20fb43498d390ca61ba43cc8301042e2c221e4c033063e16541598c690f4a1e8c3f48871079232948e985f10ae632fc30b863b0c6e179469643c987220f22634c1dd041a083c11d829f054e512c64e4c4f857630f2598c3e9166231a4620831f16660e446274c69866e2ce2598cb3118cb31042608ce096632cc462784bb098a1304634845b1b1635b4659866118ca474a634ccaf28b2474c9ad8d6098cb15ac3484c4f987630d6a2c8c4f08b6317a598c31f07220fa42008b3090e7218443947cd86061f343cc4c2987d62ca25ffc7570fed21d610d856306011116080947a87c30f84222945518fa31bc1f483eb07da0c349c8830f020e007c61a85750c9a15ec2b68663053a32346328bff18520f5c43a8c810dce3222614c7270e421bfa43ac29f191217dc61483ef03ba07e443a87970c2e16b431b85e5190930a625d8825093213ec22d921b18ed2ffe1f4857b07da0a746328c8d186a0774636833b17fe0aec6334bff87da2c025fdd1990439111622285970b2234ca222c3e907d6511c2c994451b150f8617a83e10b36166466243e1888a51046918bfb28aa07746bb8c691ad233c41f0823b19990f8619e84bb021e2ffc01b820d07c21e9c3b98135026e059c0cc947b185133c6a378d8698d3515463484bb098a51bc6b84c69806e51541f5943923f231a419e820d0f4e1dcc678819923a2494c67a5469802e02fa678c3e907d651e41864c69a3f200dc0ee821107d20fac6789469041a1e9c3b98137033251e418a85750ada31a4a3dc03928cd51e6008801f017951a61f483eb066251fa8fcd1f903b935de1f483eb18b60c3c61e857b23a630ec2b68575006e077411d82a104161e8c3e285e50c6e0bb25fdd42b17f533c60838d7697f7348ca20844528d203a4a2a947928f650e401b81dd042233e45fd8cf5182612ec1f080491a863404219859d19e216e4634547ba8f200dca2a83e907d651ec5fd8cf507c251fea228d00a8f700dca2a946f28e62ffc6b48d8707c30cf41f0820ca8f350e4622547384d22ff2a37c3e907d65112a34c1dd047608e41f583831971348ea208d2318911fae11d8cbe87c3194425e810f07ea07740fc83e10f3e1e9c3d2881d0ee6218424b849923a204d434086830d3a0544361852702f6078c39a86bd238e227c02487eb038e1d240498504a86701240b380749a47077465f823b006651546919433053e082c3d288610f4e1dcc3cf881d021e511c19e84bd0ca2474434184990a4e349aa23c2f5198950ce0ee83ed289632941509432a8830fa41f59390a877085c13d879aa8670aec5525423841a47e611d823d19710bb615d82eca3a70fa41f68c1c98d309ac2f5444587d20fac9c88444981b01546344c038d661a02222d42328aa0fa41f5844518a6300c25c91d2980700dc1f781dd0b5a09041f58c0d1806012421b88ab0fde1fdc3f891990f521d3410f887924b60dc41c38c44a3a751146314c0d87d20fac186888580321fb601c91d2888b508c01b83ef03ba16b4120945503f21fb443c879f0f4e1e943b987f510c2303426288ab0806) (ReplayFast.packedGroup 6 0x53cc6df84371b0e53dc8cc82e7253d53de01884370092361c9608076a9eb53ac7ad54f3820253c601c80be96131c942388b0908a553be5268615153d53b62389222a9d729fc1e18a5aa9d3054498854e780aa10aa181c653021a0c0aa72cbc107862d0295ac4752569536e2b5856929b5538e53f83c713e14b8e2b585691b7e014c9718c41058e536479f8f1907230e4456354e1821a4d4aa6fc2c7246d537617085d8a9b70b1c11980170531536639283ab075a0b1ca6bc0a70531320616382968e1307fc38444a9895232029bbc66b26ed505e92b9416a55b07ac956535184064d42982c1e926090c262c083089807162c601540b896e502aa19c24928651eb619387ac8aa71cd42a94c018b123002a35c25f28d519c619886709077016c41d53d78e6e4f5a9fbc1e727ed4d260f493488aab0ee42aa549d823e52723b3c1ed0ecd524628f9490a7df163c9f754478066511aa44c58d291132361f48c8ca2e303848b8533781a64cda980c1812601532613394c8a95b0564a5653d58d5a4f526bbc02f1aed30ee1258c3aa4df133c93748ab87de22aa446c1fb111921ee0fb887aa317151c8c554d591be0b5c47354d387ae53461ef81890761358625e8d60a99f4f8c126825b1b7953369868294828f46bc0a354cb80760512a64c59d2521531e2da85b70e61531634f834aa9870a0c65954c1813e52fe04d91aca97b4aec9ca846ca9771274a5c53e78e7e18349f393a6a973062c28954b7807a0212a5ac331066a37029e9c07306e64f4aa59c5770ade1792253c05d0851055e00c8157094d52c62de842aa95f01640ef54ad844e0da29f5c25904be4faaa55c1ef01ae077aa54c2e71591529e08691caa94b16b410e4e959d2a0c9c1928ed89d2b3a5419e9094a947528c854833d1d39528e19383251de5528688791110dce4432a4fc1dd047e08ec607549d83ae0754a4dc667062552662a580db03bd4f5626693d4a1c3438422f845b21e54386872845d21c1525ea4b9499167204a44eb5499826204ac4e25497934227fc0978a16a56f18ac2c2476785c203243b392b68c83183c39b8640a92b027c14d54938e3a1c9437f53878a8e4e1aa48c17b291f079c0d2548d8e7a4f426b0c033067a3582a45c3f10e961e6c221841aa6a7194c18044df8e7a07ac9a984dea91310c49545487836e027c15a9378a90b04341929284a907198c614547f8cc61a328e5c03323960832a37d3d128b320c444a544786620832a20c73d27b950ee0fb887b24822232a01c2832805502e19d940aa39347249a35427836e4de2a11c4bd0d01502e0ce86eb1ac14fbe12b820ca72300d420187ef0f8e043418093db25094d56a13820c8edf1d6c3b75347806604d2979c27504694b6e0fb85f90542521a960d1990eb1328601b8ca0a53b06dc09f5237813e0a628fcc75f100147d61a7830ea3d707ec2c49482a3a70c441d844a9899a12a25f4c67b17d10bfe15d82fe9177012445d4daf822e04fa6c5c6b315ad361e2d68049049608726bbc58f23d535ce2c7820a9ae30a7c1ef45018b1a10dc12b85da89ff140427f92089adb4b043204d69822e0c4a1e4c59b0791359635a889910b9358632889eb23a1356e0f58d3f8e7a4aec69cd28d0d79348e1bf91c69a3322643c24d158ea61fca688c57b095d34361d883d881a3198c18940cf819e03443a44d0991321af2683c39707ad340e1b5838693db04d44f5d29d0d0526964d289ed13d214c44f549ed8a3e149c4f642bf81a60afa678d2bb19cf4b043214ce18852109c0068569232d32ee3fb875f19761e7266fc2bb043912a633084a899af0ff491b4cc5867a083265dc7f10e9a1fdc3af87ef0e9616ac20d804b0bb201dc30d82e703d24d5265ac7390df132ce36d8195075d32b629686b9251a4aea64fc1ff04d926a602f92da8aa714f429586770aa6269e94686b8934b26944d489a6991b1d048fa4c81823a3462600c25d180131f61a79173062131de026821c98db501c289818b07b131a663483270652363a634cd93067a36ba412c81d0ed91f2e41287ca8ffb1ff42494c658d9e143a62bc60308a9314e0c58516989f0d141884c4984ae194408893ef1ab5311e1cb8312883716ac21a804b08353046328810f1822125a620c34f046930ee2d693b4986b16ac21a85da98530d3c1884bcf8c1a2f3a610c1f7104e20743d4888b10f618543414b31904e1dd409a4b09815202ac1d74aff8d5a4f52561c56b0ad211bc21587eb802e114a1e4c037041d0bfe10e82ef0f8a1eba17dc01f0185076e11d820a839f481c1f082fb0792076c0e787eb05fe0c7c1928c4685ff1fac2cd803709620bfc6238c6d021a1e7c3d3881d0ee604dc25884cd1a12086c68642ff8fd6166c01b84b103ba0fac634879f0f4e20743b98c29068e2b0c0868137070e0bfa561c1dd07d20fb457f47eb8b3600dc6208cd7066e31a43d3877316122b0a0e7cc570fd6335c6208b09039e07540dc89fe9613067467047eb8b3600dc1f784b107d21fac6318d15021a31a43cf87a9165e30a41c88b3119691fae0ee83e907da1fac6238aff986a30ec1c88c4f15fd1fae329859b006e07741f5810d0fd631b43cf87c706020d1c1c38cea8fd70434329859b006e31a43cf87a70f4a1f1c3b98861060620f41df868283b70f2417d920707c250e40ed8c57006e)))) (q (q (ReplayFast.packedGroup 6 0xb32032c6790e6a032c2a181e90d72227c44a877f1036071ca10885b02da05c4235810b012e1b0c094812d00ca060c3a7559f80ba13ac216559d87320c4a9ccc40f22750a3e9cc81d9051d4e66397872d0e52077c9cc836aa46707ac9195235a46a2632919c69f029e1cf491951dfa3be10baac1ca7b05ae2c7aa8cd51925322572919c557109e1dec3eb88992b3910be319872f0e5a10bc91980172b055676a62816d06521ae28efc6330e5e1cb427594b1002e03848ef559b8c661212accc12f0cf60d0aacbc7350cf21ae2904c69f029e4822acac39706d5562639e956583d6155aaa2cad52a8a5624a939564ab270e5cac8c15506255546aa88ad6ab1f01cc52055639e8a558c6d8558b9f1a3dcc2188f68ab135624ab0826d2b1656360808274ab1754bc55689b904420dbc55d5589aa165582ac3caad06f226e2a9ac1af0175545601f9534a5734ae4a8a8dbeab0b4ae46df84331ee61cbc396863324ca005c070958380ba477e98691df059956060069578843b468410e47ff8f621ffc902557f86aa08d2abbc60d15c95516aa2859f04b655bc2b585690bda55dca99863508e2548aaa3c43308b636e2a99c2650b3a1c9438e95330166551aabbc26504d208e42ce80e90ad6161c2b492b91b7e3e4478280492aee10cc7b9847524ca18d40069532aaef2abc571867b1a855516aa281012add55d63e282eaaa8b15a4aba863b1b7a55dc137957b1ee22b2421995451ecd55f67bd845d1f0d55162d09544aaf711d402f842aaaf302740d780c2aaef55d431d8dbd2ab226e2abad5752af211d4abb557984de15ac2b48635044652c4abbd557159155d67c68dbf04ba290c2e78ad6aae70034203557189e2109aab7d52f2adb18cc24455579f1a555c6df556ba9522592a7dc00f29f53db67af845b1ed955a66e084331ee955962ce9564aacf103c96284e11062200aab2cf4d1e9e3d24a4986e715b1558e2198f46aac33d3431d8f4aaabf00b46da555d873a029c986555b873a0a6aaacca4100e62b22aabc4351ee5555639e9528aaa70dfc520555186e22aeaaa7c72f0e5a0c4418783990236077aaa6c60d1571552e0f39528aa93027c16652afa55e155aaa3c6ff07bd5516a4991a6aa87103c270554194820b7c552553f82da07040cf553d88b611aaa9dc1b7028554e6397872d036e46d21c8c391113954de21a8437221d499e9338076aa6b06dc09f801f017554ce2b7856b0e5a543406c9495013e030c0da93c3231a0e1aa98c12925d3078c974552f954a0b844b1552d823a12baa95cacb15a253662918d8b8882453212dc25b29b2362aa94cd390aad549e56b951f955a0df44dc54d9a9b216742d08f670ad653b422d8f7a9a1334242ab54d98e4a1c74380951f29b1549634f86bcaa47548c7b2845d1ec1548e22d845f1ef13426427869f1a115486429854f15a5547e1588ad50562469aa6cd4d91eb14fc6932800d00ba4fc2a8ec1950a2d546e02a9264aa330b8c53d54d98b3e15aca6c551792c60ba452054e5a51a155aa6fc60d14a14b8e56a91a78c1a2b626c5c25b0ad61c9438e8f5b25c61c048d38f4d1f220cbc6c594df05463c6404f8299058e09aca7282e7020225d2a6fcf4d29be3e42a85cad714820dfc4dc52e38b3a3e328d3c25b0e4a1c743808d8b1f22542c7ad94e51eb60a8c78c856b013e0a6431982b9292a469c7b48f8d04d236fc01882651e0a012411c836d05ce4b8c1a2821929f21ec4006875d24ca01dca8ac4331ee54b8e30c92e317862dcca89c73b2a25317e34f8c5eaa171c9438e87012a163e42a89c69f2a2318f435e950f91322202a86c0d90599542e56c8ad72a1319e455652e38dd63e226c5c25b0bda3e32584c8510723219431e425b8ad6171c1c88d8b0c764b8c15882a51e863c3404f825b05320b1c1368b08aa0f2efc5a0837d13bd2d9e30a8b66aa0b2f045df86791681362e1c885c70ad6362ca8285a11ed23d6c7a682a304b63c6404f829905720b1c782826d14f60b9ca7b8959020236faa82cd8b0722171c7ad8f4d1f220a8c12d86b31e3229f45df826d058e4ad2a81c5cf1669540658083c3164553fe5df92b585b62c826c5c3910b8e3d3412d8a4104ea4ad47b98d8b0b423da42188ac89b173d346c58f90a9fb0b1c31a54df865e2ab294fcaad19032b1c1dc8ad88723171c2b5929f07224b8c15882a519023c32a6ccf5108b653b47aa52e38c762b521c8d29f0b8e15ac1c88f5b05463c64640c09f05320b1ca79826e87234a7c2e392e307223204137803929f147d604f80be990315b42b585690e4a53641a783110032063411b82c7075d0e462e3856b190209bc7ad94f3292a007c78c80d1072132067ad856d0ad6320478c91f507230e4479f52e3a53e171c2b685a31f224b8c137803d29f2537aa7dc01701094b8e7c885c70b4615b42b592e329bf3d6c556832306763cfc6b48e58a5c71c9402094df25c553e62b6856b0e4a1cb4971809f0532030c05f82c90312040c1d693c306a253d608d8310a5c70ebc9e0819101854a7e94f863b1612091c56a82b1054a3beca6d8f0c961315ac392871d29de293438082b1054a16847a88f0d08b652545848f54a53f4a7c7ad824704ba3c14a6d8f1905464b8a94fcf5b0ad6161c392871d14820a8c78c94db013e3c1414c85ad057253d438085a11ed2) (q (ReplayFast.packedGroup 6 0x44caae6c02f04161e7c3d387b70eba01dc0259001111a44caae5c02f1aee10d402591feab9305741b455c78e7622d25fdcbfb0f3d571600c8084ab8719dc35f55c188b24042adec73d2a5556ee6ee82c71b9d56de1928fdcab5b38fc8948433227d569e392871d2b230f4438254db805e00dc6ea5451a8a21e8a4b9c97329b555fe1638cb2aa5707b42ab9193a32603ba63bc5b118ed536eab78ad4a92301bc4b153f984420e1a8d3d11708be452a4e7c11f2b3910be2788acc8597103c2e7913e825b096c165812d05ca5242096cf6d0596096c15682af0542273cac895830c6615ac911842f020227c4319856b244629c43928a6f234e04b428a8a770a4a362a7dbcfb11f6e373a8d3c5690422536c8d3957b27f2167c9ccd001086a404a217c63314e207cc06c856f0ad21cbc392872d015a02ccabf952b035e29fc0ef85152a8e463c53b842f14ea29bc2919398ab2315ac7f794952b0618cc2b5872514e2488c87a844114ee065428a5491840a2d029fccddd29b6373a7dbc4331f6d469e2b494db196755ec6ee8ff7086640024e7c9cf059531a66348da7064a37ea165cad51966096c520824f04a23db4aa082cb2b5a4fe44fc42cb9eda096c520824d049e0b2c8d393158202381a659c2cb04b629047b68ad5049e0944126954115a6524498a952b13f214bc659552b81b215bc2b4872f0e5a07bc05680b3035e0f440ef957f2b4d52461289279262932ce0808e0285972b54a48825b1482093c11d82511eda5504659959113f20b2c9fcc7250e3a1bfc2ce868902022b3429a8e38859727e41d995410c662b2c0f9856915b20f6c30692d915a2065416581011b9d32ce392871d19661c1456c4cb39eda096c5208251292207cc127823b049a4fe44fc95410c662b2c2b5952b077e2b1c08094ed0c1a373c71894db088232cc568552b820218349fa53f98e6e550431980d90ade15ac397872d0c3202b4059957f24462aec306863d11021f5c9fc8acf231e077c0c5952aa9233db4adb8ad50ad61c94aa08ad30c661cfc93c83b32b2227e40f392230a5e4aec4269225291e52440ba851515a156de12d8a4115aa0944569931595b21cfc30c860d0a5a18f498a8886ab5b07cc06c856f0e5e1c94396871d015a02cc38286ff035e1a240ef918f09e9569eaa3930c834f069c0dd81a8aa2f19e439b878b0f1e2264458925d0df21c44a8b55938066082aac8c0d90ade07bc05680b3070655fe397872d231a4f0c0ef930d030a08ac01452ad8e7a4ab20dec49d280d05ce35f889f0efe05be0b981bd02dd5056a0a8556aadb07040d1554589e2050a165c7250e5a1c74394957f0595545e31d86b69edb3db4a8b8ad48aab1ce42aa52b9885603841664f11ab62017c31994b09393136c27b4973aada48d2441c56f0ada1ca44418369051e56441b2496f93920b9c4b98b7484b725bc080825b257225ba6e0c2e713092dd6173898e965b0a9478549ef831a1a524bec9af14d20dbc52d494b929625ce4a3837706fa25ca4a5c97d16860dbc4a549cfab36560a4e4c9cf16862cb41bb89c8939f27bc1be8371139d27be5ba836f13dd25be4b795450ad615a4788826b04ea167cabd95932b4a48dc6e055938b3e15ac31995baa46b48d417382db12d95616a8382db256a270c1be8b00aac30dfc4ef554780b608d28efd1df1c0a091c6e251df84ba09147d14f11aa8a25bc12d95610b3e568cac18f6d0ad2040c78891df2b0a558c30895929e2315a4a6d957b1b833704aa384331e21564e53d8da984b2090c6d4556184b655144b795611eda560cad1856f0ad6564c02088a30206569cadb5561ab46560c7b685692ac236c47a595ad086a3d1c08191deab27568cac18f6d0ada1ca4ade88a32b4e0da41b295932a1956fe7c68dbf086e3da2adecf451b6210dc7a555bba44656caadcca7d05ca2efaadbc12d2a1a0a3ca4a55ab8652390a4b7c96f020256aa79bcf751c9e0ca479b55ab92de4ae412d5547ab563da2788cf11054a3dcaa9acb8d05ce2602a8cc09d2a694e6e05080bea57353ec01c953529f61cbc396803910aa4e6a94cc05109dd483e9ea84f69edb546494c82e712b125beaa2856b0ad2483c2cf896f0c6a11d423895a525720a947b692372a8e3c3aad5c2a51e1d56965c6953385b62c4a4b7c25b12de483ca9985ecab07560c16d82e514b1568e5c682e514dd483e4b7954504b60e34907826f2b4615a42b592372b49568e2b4826f2af6483c1638f171719483e16d826f0ad255ec90795ab1625483e2b4826f2af615b42b5863301b208841638dc12b46040c78c81fb24463df42fc80992a9e3cfc7c68f730b56012c1f885872b6616843e48f912b52194c016810d241d56d60ca83b097b718545ed55b3aa463df47b484591f1156c602f8232ab5f36a41238dbcab5b15a4a6d95a4aaff016cabf55ab8c22555a4b7c96f2a895696ad28b8cab53395c31d8e58a38b1a7c8e2934892df25bcab69234ab4f15a4a6d95a5aaf63c5e6e09557054a3c5c21a8f1092df0b9c16d856b0ad25694ab6863512de11d430892b8ab4b15a417282db05ce25644b6898104de55ec16395572b4718ec1528f16ab4302fcaa4c0dd2a911eae2d68d870f561762aaed2371b8336fc6d5c2a51b552fa66348dc0934f19e44d385568e9f19e49e841838cf22fa2096c1d32aba) (ReplayFast.packedGroup 6 0x96c10482a1055e167cad2856b246e37747fb843308ea40027dbc57112e6220c12d820905420abc0968fb7020209d4135859f058e32cc5c64fb78ae225cc12d820905420abc09695a5020215ac13a826b0b3e48dc659c56919653ed6abd90009bb746bc0af4c17807e54e2441cddb1106082416d8571025a25cc7da8fb7182e0e1ca8680d904de02042b8856f0ad603fcaa49495231a389260bc20905b6305c4b94fb784120b6c2b88973025a4fe460b4fb5982e3eb6132859d1f570e1c06c950d0ae215bc2b587252a9252540818e2503a246341a880b3075a524c1ef4e258e5e1cb4394836b1c2f0e840ef4ddb8ae2096c104854d055e23b4acd888c9b972eb42e78b8691db07ac30c887c9107082416d857104b60a841578973025a23b4ac6859f1b96018c133888324a64c526eac69f06ee1af2441c0810ae21ca41b481d11106305a6e5c0e90472161c1358211182e18cc11182c7044256eca588feb29b63fdc8c29001041a012c21991fe982f15ac2b4863508fe2c72476c2af0c3207ac43e85c72b19223616d95a50b9e2c8243ec73f1612155a3ddc5330df10bae2c38569005e082c3d387a30eba1f1403b82eb008a0ae411b46c9a6fa05b2358c11f03bd19ce8e181708bb71bb437490d68b9318345784209841210e6080897284132b5456482090ae2176c2b585690c6a11c423a857112e611fc2348439041203a4096823904b6161c2e492370b3e09946ed86731b92385c70c8e251ba919ce01b820b0f461f14175845b1b960aec6eb4439841215c42ed84388b674f2427c44398ae2096c2c3812d047225cc074856b0ad218d4234847f08ea11c421c826f0b3e48dc3398dda887315c44b9825b025a082413285c884132b242b8825b025a09ac13a859f12e603a411c856b0b0e53b421c82b9058e08843dd85b31bfe38646ea9551111a490410445b3857215a42c3803704161e7c3db85b32afe223471844398ad653b42b4857104b604b4135957b04ea167c2ce85c712e603a411c85870c3218d491b8ad708d211fc39d84390d6218f47188e21110e1164a9046b18e76181c2d98dff1836305c70c8dd51c46026419986b1041210f43cf88030f6e1fe436445b388b6117c716443995ae1cec108823903ee161c30c802f04161e7c3db87f9087218f4440887d0b6634d485f912d1a6244647fb86b1013217e4364d25110b61b2422445b387de10cc6a49001218e35348a091330d6217e42d98fad10b510e62c38239005e082c3d3875d0f3e2b5c39d86190c0e23b421c804b00ea3eac68bd0b908ba42ea21cc7f90f6e42dc8858ff11a36444468b84389f5b193c3cd44398d62026492884390892200c364885a9f570df455647bb847200bc10595750f4519ce017820b0f3e1edc3a58fad0ce6012c3dd85b11392107a339cff11f5619cc8854fad805e082c3d187c508660bac7d682bb08b63fea7d6c45b1f69376e7db8ddb1bba38c47148e25857631dc8d0888c9bb700bc024820b0f3e1edc3a584f709b6376c70fc5b1083d376e80091330ce70aec44645db959215ac12d812d12e653b408180fb0b9209942cf859d047207dc2c3872d057218cca869549292a176c33993f11bb6372470c8e231c2e0fcc2fa8c770b6246643ab87990f3e194c1058df300560e5ca7c4ddb806e082c3cf91991bb631dc22d8dca9bb7116c71246738ad604b413289732a1a5254aa48633057253b408180fb0b3e08e412d85870e5a00bc105879f23324fc4476867318ee1eea476c43308b6117c89747bb9f5a11747d74673a21a117488545db8ad61724132950d292a09dcaa486330572040c07d859f0472161c39685db2b76388401b820b0f3e466463b93f11c51176e2b5950d292a552431982b929da040c07d859f0b0e1cb4017820b0f3e46649f88fb70bb631dc88745db886644cc22c913a8b9308e42b5856904de176c15c92372af653b456485c90c761eec2c3802f04161e94430867311da0fcc2c3802f04161e7c0fb809908b611748918041080e44e402587490f731f242658eeb021e455a339d1310866445c2d08041080e1f248a984cb1dbe452c8a2833d0ca222e22e4c5870b9237747148e3f1c620fc42d584311c42168402084070f9239042658da51c6e0cf432892da8b9307dc2c3802f22a2082c1f9879f0b92404c89f8099009610cc3a491290082101c3e484cb1de2043c8ae45c987e6161c2e48435086e400488785f90b420104203879b2282132c32891368bb709bc07482390ad615a4abd94ed0bb648dc55386730c761ee43ddce2f08ba38e23dcc587005e1eea339c587273237747148e3f1c6210c471085a10f923904a1d8da48bb715aca7685692af608442c382c70bb618ec3dc802f0ce61eee105879f0f4e1edc3b987bb200a23b622e900e8f7700bc2fb888d04fe44c40478433222e168402084070f92454c06184cb1dbe06648a2833d23a11ee66ed8e2f111a1edc3cf820b006e00cc70f87c91b4519ce017820b0f3e1e9c3db875d00ee012c7ff888d2261176e2b594ed03ee161cae788ed2b9a56ec7148e3f1c6217e42d5888d0f721edc3dd874d0f3e216410580371c4216842ed82090ce63902ae7c56b29da161c9cc95bb1c5238fc7188431111a38843db85a10f921e7c7208da5067a08229ccc02f04161e7c3db9151111a4e628a8d151086a))) (q (ReplayFast.packedGroup 6 0x218ca8989c4905b14cc200812f0cfa2ea4264882d11612ea6299867d0df120deaba8bbb2aea2cfc096957505e6570c5c586150c4e2e5c39a8725078619e4aa48a1b09f220dc45688b11066206c8999337175252ec5d848378cf20df439a93990de2227c3618837176244cca5d8ba8ab8755d40968629163955d609682f30c4e1c9430c873903d6185429692bb1096213440988632aea570c5c78b9b01a64cd499b94bd087e2ed42078bad168657461e186f90dea19f45bf95d11745570e09682f32aea1ce40f5852d25762134431880f1096204c42788330c4e1c94a8995c30c2a2cdc8999335266e2cec21f8b3d2ba60f1cae789ff29762ce2ae9c7bb0dea2ce459795d1893a5472ae1d513166955d6179812d0c522c8439c81eb0a5a4aec4268863025a18a4a898b00a81f110436193a5a74a503c45853998cf24e6240bc9af05ae270a351c40f0d46205aaaeccb108d9542653e82d716414f1e33c94089b9b29bc16b8b1291d313dc9f884f885e70bcc56b48e586f22ab23e6c2510476373221dc73926210bce217812d09060bca10bc6c1042e1f32179d51f2a1204b4314842f159210ec11c80e90c4e18dc2c3861905e5104eabd94e704dd0bce39a89b915962a9447288e905e62b4c9e380d30f8607ac2ab852d068a52f48cc8cad1096213420984110e221a643de8863043e1e6c37785f70585556626584eea78f1cd44dc8acb154a2b4c9e38abaaa531ca4abd823700b613ba9e3c1eb0a5a034c9e7869f297a10d4a94443b885e04b4241812d0c4e1cd452089b915a62b2c1bf81eb2ab22b248f685d5159e155c9e793c72a52213c4258abb03821c444028899107210ecae1840d159a2bfc248849d15a214742814d0983ce3422a04c7350a5a07ac9c7871119594fc624e8afe996b1cd429681eb19694b1e12e8245049e3c0a217c42f130204b4a0492c70c5215ac9f882af2aea566caae5575825a178c314856b0ad2018c137957b246e3c5a9f8c12d28124b1caba86290ad64fc4acd8dbf246e555e1508ddca7e3018c09685e30c5215ac2b4826f2af6555c150923727e11eee39a86770f7554be1e3812b2a5d4b1e4b1842f825a55d4314842f05b2270c9638b00ab9b2c4c03780ef0eca1d8c419880f22662c64ae695cf8a66100423352c78c52189c58a80cb03d21c9438e86192b9e2c8c589806f01de1d84409846b087e110458d92dd0a2a4b1c38255cf8c52189c58a8b2103d20df433c8b1300de47b43bc8b192b9b13c458b55bb9c3a566ea7d94f2885f55d44dc842f155955fe0298084885f2b5c0968627159607a41be8ac92ae610bc56c8829159a4e063449492905301bc1be80cb03d204bc9c0442f80de0df433c842f0ef304bc299840102de13244148778aa230f04094852f034d4ab609781eb0e7a0df4a51867b255a213c4258899102654442365575a9b604b2ab9cac9159e554603791ecaa9f309435c5549825254baaa0c397052d54e629788bca9b7189c2434fffa9b60f0409481c3038a3ffaa97c6150a7254860d388b30df1544e39e83c30c2a19e429686f8aa23018c21a86bf29f30db413a54db83d204a49c054a38e7a155aa45c01f0032039a45ec12906fa1cf445e92aea81304b431493f9a7f250244b182d712d950264ac93f9a7f20b8c16e8aa4a7f3290416c8a58a7e3189c2b48647202610d421b90011fee109c21584f12ae54f260ae836aa52710c46cc4cb5a6c232d28fccac11d2a10d45f44a29a3f228a450551f9825204ac5ab4a29825e28a279bd29325752a7639e8a9c9583528c79b8ac11f1d31a6025943723f201da5f4cc6917d14e6637887110d714df62e79512a62b18f4a8786be95830ca419e8f3c957f2afc2788ac0a5b71ffc63b52d18efe227ca924817902e11b2964c5210882445241ac98d019607a45b7937f26912066207913323da20d40df881908d947b60a8913323da05c243ec1eb10f915be91a952e84b715bc12d513382a244ca45ec1c1117949060a794c48777079c1dd92d0a3870df452d51a18e7a1f6a515ca27081e28aa8a8c1291ffd44ce207869d09c144c643188968fb707ac3ed510b8e7e155a85cc73f0a9d3cdea518e569d2b3a5479b4fff83c64b240b64ff183ce14bc1e092ce9fbb1ceca884b7196d22dc45948b6b0b9e19ec200912a9f6f100429a812b1d95159e2b386829f6b09bc110838704e93eb60e2846c9f57173cae34cb3a46a54bc56a4973ab06550456a48ed87822872441c437086a3d7a2b7c2db111a23b458e44398252069a17cc5cf10f904b621c812c851f277c12dc2db13850826a048074825b3fc42b8897304b604b4104828f05f209bc2ce82af05423eac2b742f9855e0a842b780d90c660ab4074823903ee15b42b585870422099411182c7044256eca588fef20263ed4017900100fa16ac3ac875b0f424fbc5b494ed0206553c8038fdd05f2522a2b7c63304ea09ac2ce859f0422088c16390152b7652c47f58cb3281a012c800428f9ffe15c412d812d12e6082415782a111063edc7d682632a1a02042b8856f0ad603fc04f94950d2a063414783869f5b18cc07482390b0e3eb4137821104460b1cadd94b120263ed40179001201f012c93392289fff10e47f8c57104b6082415082af025a15ac7f8826f2b4a48dc7dac5691bba404c21a8fb49fe315ac2b486350ae2) (q (ReplayFast.packedGroup 6 0x57d62a6936aabe70a9478655ef855e0a8473a557385620ab47a647db86ee1f6a69cd4a30d3a34e2aa7c92d05ce230aa8fc93105ce23129f8c93105ca238a9cac729295a475c0ae94b111ca13ba8dcc40f2372155a97fc5b50bd14b2e06992caa3734e5497c48b3a372549217cc1ff04d505b64dc8ad702da22cc278951f05f2189c241896303d255cc56552b78e52057457f957b06d52bc62ba857b0c692aa6565844115a122ce0b682f909060be4566862715962ab44b1882915910be617c8ad48b93516489942178d3e053c1f3873503c61f543c1885b27b653140bb82168347068c459925c8a33053c34f954e82db26e456b8ad315e22aa4a8f82f90b9204b45528ad511ce23ac5568627251e2b2c0b68acd256e462c9f8416d8e7a07ac33d812f185a2b3caf78ad10a324aec427884b0ef6226441c816d0d72070438892feabdf12948c552b78c4e128c9f84af1aa3e2bc4a8f873d05f21724096872515aa239c4758aad13f2188c94781292aa20ecc1db92cd158d2aa6569951f15522bc6556923315752aa617c85c915aa189c95b8af115514ade17c92b715aa17240968aad2bde32049e355efabde0ecc9e354d786ce0d940ac8232a56f2b640f592b6a59b0c1c1d594d707594ade39e8aad256e27e2946c73902524b32364c1510d9130960948c248fb707aca51928d0fb557be311872503124f041d6820105320c1caf755f1876e05a23edc73d0fb557be011928eabd31cd4af442f985f226e2af6c23704d557ae11b827287231cec33c860d07221adaaf4c1e7256d55ae20085332249232e0f9803f119549262be8634a35711d4a584cb182f20edc92449fb8e5e1cb405981af015a46aa17cc9fb0c6e172465885750af618d423f8ad715a607ac658861909f2505456c860d05f15056392871d0d0e1bfa9bec60d26f93f7631b8ef50c763f72966c531279d445e01f813e996327ec2e4911715ae50542788acf159211fc5528acb01a644cc65892cca82b2b4c0f58ad72a3e50540f5956b292550565568ad715b219e4a0a556f83fe080c1b2556d8bfa48daab5c66f282b1cec56485cf2829554e94686ba85f30be456455518a5e4f3aa48c7250e3a1c0295bc3c5256d4f3e0f192bb109e21343bd92252ada05b295bc5310cf210be21792baa25705d428b5117959a2b5c0968691155a19ec88b8ad70c6e04b43e48ac90b9e1004579912aa22f2b5c33d812f0c6e04b456485cf1fbb3bcc579c5b50bc92bb62e78ae7805e47fc6bb49fb8c6e55ba4dfc62f256d26f60f495508b9317243148ad492d305749e78afe91971cbc396814690fb18cc3148488900b0f144fc45c98c5218c4096880526d625a42f295e30c6621f456b85c91376173c46589bd11e22704278860d084e576c4df48ef894652e22e4c629096218c42f295e30c661cec56485cf2a3e13c447786330c32172408088f490fb2b9c571863315da04b4318862d10fa18a42f28725080a100455f863b09ea449429a852113f62bcc25294b895cf04b420286290c5a18c42f286331592173c5668abf880244a4891845d2446445a478d419292523bea49941911de316c47845c98b9e1cec2e4869d18b63f743068ae68b932afc2e4937c92d326e456b873b2ad6173c3198acb26d6547ca488acd18b613c4aa9896898b7316c899555383d255caa48caad2a3e1cec2e794910d7d54f6097867b2a9d4f3e336836aa6d718cc314848499cb088447a815d29ce0dac4728afe91eb088413748f399ca2b5a472c20307fa19b42c247db8fb64f3c9b5952490fb23cc47a8584900b18a44028ad4903300e40444805959218cc5208acb025a18a44dc80730ba6201431885e90c322b5caa98819159e13c4566838d080a100485e480593722b2431986191482174c0398ad3159607ac39f910b10fa213c4258805102610f44729311038a54f27b8cf7108663d9a62dc69d1062316aaf3c49f09f11afe09786beabcb124426c55e3840207fca8646bf8cf605ca35dc6bf0e1a1aeaaf0c69d0d79533ea67825927c52c9e5938b22abbf2c4c16c8980abbb262c16c8b1cabb7103c89f55d9831612b25d4c7390a5a574c30a87250c32212c426881310c64cd497c9337087e103c5d48bb4aba71ce4ae955d796020b644ba55d187865742a89c0e703bd4d8639e81ed164614b49b09512abab153424355d38a5a153a548c67b0cf22a42ae8c52d255b1cf433c92acaa971cf4aa552ad8a9e10be427884d1132218c35c82f38e224972096c7250e3a0bcc956812d085e2bee24184f885e72bec17989e2aaeb028c14c53f195a62b2c568930183d6528c9ca933695f704b4217848315f61c9438e84f9255b1a2437f4afb825a10bc31482f315f6178c241862726022ef40f58b9d01a62e4430c8bc32946213c4258833102644cc99b92f9175e2edc2068b4506fa48cc9568b7327e22e92980c12d0c522c8a578cae515e213e257dcad916460b5c53f4af797ba2f4c33d8b4c95eb4c0440ac815266d2bc639286190e522bec57b8ae70e7a07ac2ab884f109620cc4099133266e4be499a8af115ea103421f849d0a2e074427753d3829e4f4a351c0d302a61a8a179c12d085e120c1794b27aaea2c9cae1c67d168555d633c867716094e6658e82d714f12ea6ae88bac906f084413642f3906e277441b82f30e722784296854f109a) (ReplayFast.packedGroup 6 0x20d42b7843f094644aa360c2cb02da1b043dd43bb8a624c843f3878f07751eee4a382d913851b0616586c102da04b491a87bb05b2230c462928f1322189c31187250c2a260431889530f862614202956a8f87260c4778989089e53623ddc96d02da48d4313944d0f761f0c58e483596462c9c58b812b0a6e54823e1cb1501962c8c0f486152b991eee0b6944d26c22c02360c2cb02da04b491a944d0d821eec58088f711f24a3c3e189fd29262c4ca0a866100de2c5c202918b08022c6c29095ba8f870df47ff8b128f771b04165896c8d8305b4165944d246a04b416c897511862314947862506fa18c44a9949313025054ad386630cc213d44c2840512fe0d0c95b840104f20e1c7f0463183320302305c73d078204a4aa845cd92a225e47db897683471b0c293817b034510be33c873d085d172e72182a51cb115be298922727ed096e165816d0c6e56140b682cb04b60b6c3088b210e7618dc30c9493111a19bc98a425b859605b495a816d05b60b2c178825b1646183c39d86370c3215bca99888d0c7a13c423f88811632216458a456f82da0b6c1658b230c1e18dc0968b172a662bcc202888d080244a21a1c5fd052d096e31b82cb02da0b6c591860f04b50bc631b856e859718a416589df059657d4314862d0c6218cc0b6812d119e23344f089dd15e6274c2e7834311e20bc21a1c9d513a6173c4f1860f05e213c4aa489d885e3274c4eb8405157d0b2e31482cb0d8220d4af182f1126223c2178c12d0c5220d436083432bc60b2c3168633080a0bc449a8be717b2495c20085cb292619848c58be317ea113c96445cb8c522f645f380d9146e232c7db42f18c520b2c0968af3106a1b041a1816d080a578c06c80e90c5218b431982b9125e24ac4988ba1171a495c3268abf0baa172c2e682f10f861e6c30587bb11963edc50e4835859618a45df862902da54d43948f6d025a553ca8f9257172a18c43198b99131a01bc4de8835175608840ae896906d610ac183887d802e038498647bb9732524c330918b1766113c3dd46c1825a05b416583430d8221f242cc83322651b06af180e90c5218c431982b90c322efc4978b99125624c45e0854324ae1cd43268af3171a2e7c2788bab084e185434e9133081e20cc89f8d4910ba17542e585cd0d820bc43e28858973f18a45c68ba1080a1854ab54b9586fa2d025c9c1510d3a2dc61be953c86870b2cafa862917710b2e31982cb0686578c5b88b9311e224d448b891312021cec2e784f106fa316c4904b93825a18a40b6862d0c6218cc3948af3080a2e4cadc8ba3171e100430884f519ca494c1c390be972704b431482cb06862dc457981f32bc60364392871d17262e5438289fb09e92e560b686330c5a04b420280d911962e545cf861102d92e7e5cf95f914252e7e09585351dd92e565c285cf0c22525c7784b938c5218b431983f7123a2bccafc891296e30d0caf182cb2bea24a447884f886870b2c0b686292a3e553c478816d05ce2dd4314812d2a9e547c92b863313060b2c31689850686254ca4986612316262422786110f7714846c5434382da0b9c4c2812d0c52553ca8f92570e763db439481e30256524c1a1866f0cc61464616897b130e08849e4434386fa25d2165c16d0c5218c4319812d173e0d0caf1936b0f7613c4579842716e22f0c5ce8b91175e18441654b718c6218cc27884270c522bcc392860f16e224d45cd8b8f175a495c20788ef2276148c5da4b718c661c945b88b83122e173c92b916111de148c5ca4b718c6613c431884270e4a2dc42e7913f22c2103c2918921174e23bc92b4b718c5a18cc392891324ae23bc5c485231fb91eee09686290c5a18cc3dd8bc3174a2bcc20295f917211eee096816d0c1e10143dd8ba32ad62e3a3ddc12d173e0d0c0b686330c5a18a4307840515e61eec5b88b832bf22e4a5b8c6292bc62bcc202862d0c662dc492b89132bf224725b8c62915e6101439b862d0c6218cc39286190e5254bc2e7863d09ea220467288990d1e2dc49299524aa5f2e1433b85331fba52e433091649fbb113c6c58b888f770b9453995f92b450d0e096862902da0b9cafa86310c662dd44c1898b1322183c1a184f115e654d44c3842705950d0e0b682e713220d0c1e18974868705b417389910c1e2dd44c2853322021eec45687d10cee25d4347837d025e58041a14b9f82da57d43148633025a5814af18b9f1fba2bcca97893517362f0c50f92570c1e1cdc0f183c70a724b649738bb52bfa2dfaa97c16d0c6218cca978b9d1722173c30884f1175e552621395daaa5f05b431886330c1e13c4213952f1432284c1658a14aa5f0f1c307873b07be44142e7954916693f7650d8bbd078e183c50d8bbd17762cfc1ef81290cf23b048e09108973f581406c816d2bea2e7c7ee8bc3143e2e8c30788cb2a5d3f76096816d2bea58145cf80d91fba28845d28b91119610147db552f825614dc7764fdd82da183c09683df292e050c3478ec11fba0f0c33b8b38973f2eec50d8bbd2a5e2e7ab02c16d05ce57d45ba898b1322254c39d952f1b82254c0f1899112ea0df409486792c0730b42788986aa5f1cec33b952eac0305b415795151de93ffe0378ffeabff19dc28c55fd8946501a612c1e3184957ee094867902e557e62e78abeaa9319e4aa455e7abce13baafbc1511755))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc07d92b30766305c1dd84f509b219bc1c3917b06aa077c0ba84a31686287c4f0915110af05445d644a390ae26944e28a250e762cd42e784a3140a316c50144a38e76173c4978525094528965a88b5d16962d84505840f0882149489749a5944a1cec51389a51456284c2e7892f1dbe11647664a2b83c6067c6428abe944f26844ed89d30a4a24ba512c9df143a57dc8a849a5864a56ca42bc9a5144a215c59a4a2596a22d745a58b611416103c292908e934b2694512873b10ae284c0f18129185a2e1a512ca2b144e2892515d1510252054474c8e9b1d2e13f45f64a27944e28ac5168441211926964ef89d310af173c8489087086637da209c88d05d611fc51b85bd0825127e4e289a1078a278a1ddcaff07750bae0818b99172a036c315862f042e02bc05a80b709f213dc446872f05d60adc5cf8201053a0ff426584e7099a128424f802910ae52645d2822707420994929831716862bec59f42eb87660baa1ddc72909de54a41378af3296615c48c742eb82062e645ca80db0c5e085c05780b5016e13e427b888d01d208e414f8b9f07fa124426584e7099a128424f849d29262e942e38af30ae200a442b822704ca494c17583bb134a078c0f58a1a8777494c17589a516360eec5dd4b1b96da2c6a175ce031e9242ec861843305d52e9613785a303fe26fa5cfcaff070e54a41354b9988ea2e525cbcbbb167e0df44ee4b95911a12125b6c73d2946213c42588991072549435e8b6d16e6283c388852d26e90eee59f8bbd143627741dd8bb0861352b4184488d842e191c4464b5b920224d41be88ce969f240449a86791271223605780b5090613dc5a7826f04ea07fc5ad81ff09ee0d5457f83fd11192d6e8bf918f11192d3e312862708252d264ee81e314352c6e5a18a1f251a2f0a446c4f909ee1ca4af3888d09de132c2d1928e962b18d451b85bf04dd2bee39e8b3516822ca44ff85cf1a112afe35d93d11b962eaa51bc72f0e4a1cb438e94c715e628a62b5863493f72cfc59e944113fd25a639283cf032e143c266949290af1cbc396872900c213bc1fe88568aef15dc92445178e5e1c94396871d0a2d25462fd8452925f173c71c892ba27210cc891446588ca57aa478c72f0e5a23be04e809b03bd232e006800f01cd016602c842a905b1a742078fad09c11f46aab8dbe8d8317f414c46759e2e0a841579013200210d46ee460b814e077a28bd275046d11962da85bf04e510e61578fee859706ac061421782da0b2c10b828f042e0b2c0b68675102d096e2fd9222842f085c1658973105a085c12d843908ca145c498892d025a50544df84848a2f10e427c846582da085c165882d2b0a119412d8931125a2efc36087250e3a186423f86ff0e0a2e64ad2866f01a6145c46584f10e1a2eac0a8840f2aba550a28bc6c103de145a21cc21702da096c1658439177e2d04ac28a1d0c162ee221cc439042e05b412d86c1059611fc2788bbf1682561450e95a517322eac0f1812902a247bc899443984b6085c514816d08ca0b2c30c8bbf1682561450e8ba1078219ec29a843925d21e2c3c381c50ef61f4444c87bd02de566435d80630542171c1378211058520b610b816d04b61b041658bc1177e2d04ac295050e6a0f0c41688cb28122ee2465c4f12b4a2eac23f81510d3a4f445cc94592a8520b65a08bc107862efc39a8ba10c2a20b4ad245178d8213d407d89fa842f085c09688cb126a24cc94794150a2d232e10b8b430d82189c0b6846517362f0c5c7848317522eea446d3df09ed085e23282170a2e19d40b682d7025a53544718859a82a4a3a33ac6c10906191c31286270d820b2c096841309ee19d41378275070e0d5457f83fd10b119d631186250c4e1ca403f94e70cea09b49ca82368ceb0e1c1318aff02ba23941b542178c4e1194360812d0e4a085c28b8675127224dc5ce8a21251e120c4778bbd26022eda42cc6470c4a189c0968729082609bc27b81ff2bce4a3a33ac6c102da119410b885909060b2c33a86470d8207bc312872f020202cc07d80ad04ea09bc1c381ff22f6089c27b92b707fa48aa33ac48305ae4e6433a8a5a90b3120c50d89ff0ceb0f0c1be93c68a2f2bec36042178d82120c10b44a396922d3c62d8b5a877704a40d1421783c60664311862702da04b439284f9042e2ef449389290e6a14e4947861525ce2dec1dd84a3032a145c8d983df075d0eee5cb8bb1089e362a10bc1e3042e14bc45e8b44842f1cf429e812d02da0b2c232885903c6066431186270e4a18641dd85312576212ca2088cb11e24a3c326888d251a23fc1ef88fb166e2cbca0480d3259a19d410b8b28911b1c9446588f1251e188c1be888c91e30ff41fd89252a3a242a465c2010406248cada8908911b0f7c92992cd165d21661e08835878e2d123e1c7350a5a4aea232c46504b60b2c58f446585962c8423286c1059620d409688f911ee4a3c3e19415162d1f0e0f594a3109e2264415877b0a522c041be812f0cf605bc35d84c9086e2c4a232c2cb16420b2c59186c1059620d43e182cb02da21640f5862702da04b439288f711f22c544fe928f0a5a185447794a316362134220880f08c9216659386152a0232d23e1c6c105961f0c41ac48316391f0e1658b230e7a078c0b6812d0e4a0f1c29892bb109a203ca208b1b11ee23e4947861508ca) (q (ReplayFast.packedGroup 6 0x53610b814d1a060bac6c187c306123f845768bab2002492458f80c90cf21cd41be81e91fba01bc3bc80ef17421d942788899157d2bb61758d8320021f0c5d5837d0c32421c924867917da173c7ee47c385d64adc4c69001132225d457986190f8619e435d889d10ca183431e4537870e4c520a6c2eb1b06085c8008537029a2eac1be81e922a249c409492e907660f3c5768b7ca2a3085c17590010a6e360c0a68bab06fa07a41709271025249e41d983cf161e2bb60bc819f0f161dec0b7806f1fb9053610b82eb03061c74800853728f2445c6c1917f256e25d414f82390e4a26344a9812925d20ecc1e795a912fe05e437f819f22a219bc3c5814d0ef622640b78aed0d754ba693c8536a3df027c15b4c1f983e2e828bfc1e312a5424644a95968a6f0bac29b9479222e360c5d58fdd28f601bc9249271025214e46d0453785d60c248008fe1256e26444ba86791b062bcc4c689530a6e078c0949602993f07b4a514a25816228940c481af14560ada512c26f06aa02c4397872d172a077c0da82b686130c24313854d05d6121a3e1c5cf13010c268f782eb1b060c245d5837d22fd0c260c192e9193e0bac8bc8d8323de085c3949091017202c44ba92b70f860f4c99094ad061246341b38a25056d4c860c1931584ea09b40298516a5d30bac6c191ef06da45fc10b92e906da0bac6c191ef12ea340c3e1c1eb0e7a26344c886790f8618342968cad109a1c44980c8630ddd4ba61b691ef05d6360c8bf909185d642448f752a58e5e1cb458d92a5046d4b4613a826d259b00e4abf51ef85d6400431395d4a327464c95d5073822e445a69cc73d1a713c5ea3c91169be306d40fa485b971e3c5c4e941838c8e060a371c3d9056d060e37181830e5241cca5682eb042e1cbc3969179200228a47ee8bab23fa360c135837d00de38246d8833d064e36546f881170e12445a371c64705d64adc1758975145240048bc91ef03061ca483994ad0b8e085c397872d23fa360c13586e323ae13c44c2867b025e3acc0a181170e111b8e4b683e720022bcc4ba86192026150434e94930d7a264444a867910b6437437190d6a593048c25652279c1210cc86051ef830641cc91391ef09ed4ade4ba898f06fa251a913c2eb20023f849138fdd1756360c95ac37d2265489e17589751fc228a480085c70e4a1c746c1837d03d62634885884f11321aec33c86ff132144ae8958b6ea0e7191c839520180b213ba839d253030616d42e382eb042e18646c190731a064802839d00120e6489c4c05271943a493e17089fca4932f041708b22a4033a6ca3d95eca10f0b8483c5073a4023f7483982e1210d489e4c6897b26fa2642900c3772256513a70fc04d1c3d47f601c8084a3df16d42f186230c4e4e528bfd1331fb944ae1708b0a9b9707b4aaa41838c8e060a579c73b1319060e51b94b30b6a17942b881830ada44ac0f88217016202e41328729070e4634579917f056e11e46e5517f8c5630749a780e31c4944ae0c18a37296616d42f285711452289c1348265042e02c405c8729070e13e427b918d22562bcc014813b02461362895c0e3231e3096211806097572d041708b008307171c1348265145216d42f2856d225630947ee82eb20020db410b87250e3a1ca46c1838700de060c9c0870109ea51e41e7815d06262bca0c1c1e922fe2d048f78bab09e2525c0a181831b4d47be8e38735178145fe170873b13fa2c8cafd8b00a10f2f048438b6ea27f078c094953e984b0db417582170e4a1c7439490011b063094278838702ba0dac89f870128f20f3c189513f931a14de4a98975130a525c4c881e30a6e0f14a8b81a8a2570bac895836d20023f847ee8d8322671cf40379313038a54aa895c2eb20023f84848cd8315f6254ca9c8974a0e741cc58f508d857650ea843d3490e6a4b427eecfdd171941e63068b22a0e71cec58991c516153096175900106da261c34e8151131a1cec4a98975184a1af2809cbab130d3f867f0898a97572c641708baa9fc33f845dc5001931e49c45df4fffa3fa01e26c1c9df1b06251a7f0c2e116393f761708b129f5b004c01080bc9e2f0df459a4e9b801a519274cd47906250b0e06982c29d2f10c49144df788623a526eec7351779372e397872d0e520dac0ef86b12b39362e1db8b7e9a930edc5bb46b18e5e1cb408d86b09a133bac7c383252141340e1e9927893df06444f74ce5a16618ec8584cb5814e28aa642c15d09ed0bae08082ea982f05741c34bf594362dec1df8bbc97db1cec98a4be78d221bfa5cacb95069e09ba5f1c60d249d2f667c88bb79cb20ca479f4a25a69e28945154ba98cc60c425d3cb4116fa0edc50e4ba58e7a2ee25cfc3271d3d2e6601787ac972b1c9415a83ad14552db62d58c0096bb00bc9004b1b80b6145a58ac37d2bd128b6297851b14592bee0f381eb13412bce1328d02945717f414e4a298b3a2bca513c59f15e527ee4fd8b42944b007c1894a058e7e4f3a501c5bd084d269606b815900c122362b48a288aef006c00b800d044e463403043bb8252274a175c2eb03e6223410b872f0e5a11fc2bb8a3707762c5413782750afe03ec08e92f5044e0e1a251c32120f1104e85a8ea3065241ca1ddc413111a0bac23f8a3703e6085c39787250e5a2c5413782750ae615ac2fe85fb06da0adc28780b7016a) (ReplayFast.packedGroup 6 0x40bc22f9032a9330afc99a87c190361f02a3ac5e10bc6031209cc59b0976043ca1a41338272000c0995465a8ea081aa27c2650bd94c9e025863b0b1209742d58435264d33c639f81e719e1420e087810d210550ee39f873917814b269648a78a86713149ab54158ba618fa9fbc63d2a1e1ad26b0c5991ac14fbe01694329077046c41d45ef85c217ba942c5fd25094dd62cd93749bbb1cf46ee517f83d245fa5d2c73b174949061bb9240a5f3187c97c41578d4a055a9efc02f27dd4f4636792dca79f1ab4ae453c78b8a56c29d9c5fb29d949b61e8926c997710d465d44ff8a7e13fa656c73519594a6602a92989e2316fc78853998bf6113a9b0c01300360222990ca6f171a0b7c589528180a64d827c2c0a90a12065a729ce531f0a396a729c4b9098a394a576d32115da4a029cad3951d1a12fc73f53958986130482750b98e7630b26b6c73f1ada42e27ccc5bf0461286639f8a188f9b1f347cc4b098e7e2c2495d52858b7e53f27f4cddf2062092c7ca4f4b9e960aa47f451ff8b1e10d402591fe9f8b37b412b8f2c9b9f373c7e28f8d047e38fa6e7d2851b7e09046e7528584ae4a129bfc5bf2af637929bed031204e10dc6ef52c784020ada3e6d2c70f9a56ba9abc3c90b3600dc9ab52859e0a092c7c64dc384a6370a7d1c10f09764a12781cfa304be09241298f029f473e8c77c824b1e953e8e12b823f1f454dd62c9858d1f1944a62c785950b3644a29b0c5bf04654d3e83884c51d15497612594f69f0b12ec7c2523b847e49727d3c6530d053e667cc8deb1f4e36b27cccf9924763bda7ccc257047e3e629a4cdeb04aa36b2990d32125013a0e7418e8708b239fa990c4bd098a411a17dc01105f53e9e12b82411b853bee32886829b8f3bec7098db30482371a77dcfa71eb2092c77d4fa7847e095c7d3531f9ec6393425e8f6aa62b37b46e8cdad05523742984c52f25d3079c98452cb85be270a964cbb905be2c72949c8e312620b7c47c527195fe13da829c42309ed37968298deb1bca10c46f15053a0a610d421b9042a4bb01248ff523d858e1b028ffc02f23fe08328fbc035098a47da8f6c66d2591476e0198d98a2d3165410651518b2648e26e9cdd3055236c2895d027205210cc6ef4fd7a09a41542198dec9f973f5c7e54fd59e563f54154906ca10f3f341548f229f9f3c941548fce9faf45a47eb82a71e593f2e7e5903f05523c82479c8f313713ede27c955909ed14661bb8518907f1cfc41f4b4995f62d22686c0130042030a41fc611107d339e13c82be996b442c2e78ce697db173c3214b959dca12e47654b25821a1eb2576d1db1d09289639f883e943335b42a84a178a2a12ba50ac4f9094213da4ecc28303120f341d749d585060f3c15b45038d8605ec29385028d631c940c686b10761269e1e9921e92d31a7c1b888f18e7a269a415c73d29ca523223cc479091120a6397872d0bfa0a7465a80a303bd1f0ea6281c1072514ae33b852b271d1e3691e925c8efb0214137406586fa1a740a880648deb473c57f4673809a087a29bc1510ce64f42263c06f0b9e1a740a8956688cb1f8498f42eb8c1a1bd20c1d12b12f505c61db83b9144105360a6817108ca14dc0f8862703060bac26381af0efa47f45798aec8efb1cbc3968227243a09ba263c21702e20534232853705d6060c0f88623098e1de660e82b6898f1cbc3968189098e48748fe4537830614da2e6c3b916fd131e13a8a2503a61de224fc77510d9119617594db02990c2601c80bc83470f140d14171829a0bac7d69479222e05c418489a1119e2164a4b89d70a6a127a184c14d0b9a189c175848706121df450f430983060bac74d947b08ca0534313821702e2121ca589479222e1734a7c86270e4a1c741848129093e1c1437f83cf2836131c0378da32526366a263c12917062ddc2a185352be22e140a893d5170d127e31186272446524ca0d8eed1dba116c765430983d22cdc59a80cb098d05c60c182eb1d3651ec232817113a6053431394b11342278c29c85cd13aa079424f89c5138651e488b86190f8609d4137817522f606948fc87870d1e4f5440992cb13b105c6184814d0c4e17343c6817114361df64ff837d142a07a4509806f105247b450b84f1143105c60b882eb06da060ca3d827482e3053431385cd05d61e340c18170835314e45de417183d251e488b8e9b28f652c42328487035220ac03781710efa464429c80ef01962e72415c539172106a60f488f1019206a4263c06f26fe05c60b78171292e04a40a8849189e22cea0d4cb35172204a439a8679078a06a4616878b170e20ac57f84f10922131c5c248f196022c4c094806f1b411e3650f8b2513c22f0c5a181e5025214e41e281a90f1a46449d980ee8b9b0bac74d8217030617340a6862329da189ca3d846515e6251c38e87250dfe506c3828e9b090e51e488b855b11e22bb44b4898513023edc4a94af384ea0d541374aed8e5e1cb4478951290b34e0442c45cd85d626442e6853912a517360c182eb1d3651ec232814d0c4e52c495b83091316251c4c89479222e08e413a826f0f8645ec04e80bd0056010457684db09e21a3c2e68be915823a548fc8c6895db254c4c38975078a2afe0a895308f87060c10b872504ea09bc3bc917b056a34323bcc275056e027c5ca4465870e1192179c2f32b2d))) (q (ReplayFast.packedGroup 6 0x4dd47b485891ecd4c1e01b9307080558be53e8bbf05d2263ab16d383236558ae1e28b80ac531c9416754a5854a0aec2fb94a5000a09fa6bdcd7b1b05589e58b82dd13093cf672b83211e79226e44d8b1f05ba2632b12c629029932862cd8ca0a6a71f1c9a9496581b20b4a4aac741254505b60b6864a92872594b12895500e6250ab12c07100de26aa4b2ca4312ca01b44dd53c98d5a4f22b11d023064a3a3257ccaf91ed5588614586d907611ff63fe9436ac3f11bc6de561d98ae49ec22840a5814a11cc22856198aea15b42f255cb846a498c02b91acab3b2b0c2379197001a003ca40842aaaff11bc215551b8e96106aa6bc469083551261938339067a3a429e5d3cb064a0cdc84053cb9d860c7c75053b584420b4a232c539269a1e1c23282b6a69b05e41df81a48deb1bd48eb533984ae572a960ca7f05d22642508c9ff02e228428d2c4d7043115262a493389f2b15d42b685ea9bb7199c18a4dc382ba1ab48eb836b04420e32699c651021e5122696c399062934760f781b8837f012c12285b100ee4b049da40f780765672078c0f1037e03da3c4c3e5029e1e22603c1dd180e09146334ced83a20eb266cc45b23491f0e1948f2e85d71cdc17543b987721f0a65fc73f2699182e14a80a30c15329611e823f1bbd31be6e18f94983315cc2bd831329ad2fde088957e962304443d64b0d9bb6077a57ec5790ae2179257ccdb721160c947684a57a7962be430a8bf694ab15a42164a538ae615ac2f243e187da1d14314873085ef4a3c3254219997e077452a8a531832091402483e119b234cc68e8ca50bee5864b0e829f07da31bc2ca802f04161e7c3db919904fa086417b8b0094ab0f8466c8cbf1a3a586469983e90e5e1c841f583ed1a5a192c31d8b11161a0bdc5834a53aa3632fc68e961907d20fb452a826914a6295a52acc6f1a3a0f8466c8cbf2c3207741f583ed19da0d1c18c8afc94a734741f08cd9197e58641f583ed14aa0bdc529551b997e077411d8c6e9a4f11bca8d4d1d9a660fb41f486591a3a1174693561da89634cc65f8ca52c320a941f68aa4ac3716b42ec561983ba0aec6525617874a5272351c61f0d4535ee1b781829a5734ac6abc5450a961212695d6131aae10246954d578a8e152c9178d5708b635eab0ac09f29e54d562cc93551df5584e396871f0c95424608784bd0ca2126210ec21d04fd30d62c782571aee4cc461a4bfb97f6082a533c9b313ee04a453347c386e20bdc34f86c521221f543f087c2ac234f1c0728dbcac1f062c0f881b8ac1b01bc0b5560b807e4d72b04c0c90f254b3e0f392cea5ef16e4213419383264bdaad7c0392b5d4e169c286f2ac0f16742f2560589e21a3ab01c6d30b0a112c28a524da83a00cc086924cac0312c427a55fd832a1b6c1d655fb896213e25e7cbcf17a54bde0c78028a38b0ddc8e246d7832a4bda369c6d30dae1612afcc599096a1bac19c8efa8087010c8cd52558b2e4952afbc013004a0502352c5b70d4a1612afac05523f957c601e932eabdb010405080bcabd756ec64155e781d20212aedc5430a7e02642fc8448abab00fc94e4c03866a300a611c4cb184557368fd8d04ab930a7c06055c3836e41caaddc33d27bd2f1e2a18541178d56e6262833d0265495625c840324aa56c629f85410ca2124a412c82523a156be0508028882f150c2a08416ab570954a2355a9a4aa569e29f8541021e1252acec119005156663a59436ab0b012c20c417d8f6e0254140817d0e9155fe32d830083b7166c0ed557b8dd2164430b47c181a61f02691c1e900da348a62bc0ab18ad559e24080d9237a36f602f8dbc85af0b5c52d4875802221d28b7c013004202fa7b8d16f046d36deab3833d064e3a4a441cdb711063dc2ab5c95700de26b24bbc9c700da25da6dec5c5085536de6de8db5086236da4a2c07300e225129d5cae5155e19e4571439f873e4eaaab3ce4d06523cd2aa7c629237a553c167555d8ae615ac2f54bd18cce0c3a57bcaf72ab22d1c33c8bd0a8531664a144ee19dda3b3c22c8ee0aab319dcae15557a36652fc2294669856a0302332c6690cca1cc2aa8c6a50e6219a4277554f81ba0a6aaa4d2650b72016402f91bc8cbf16ec11a465d8cbe1974398553f84c6022aa9ec265252154e6202859f254554d636883b0a4e7034c93953ad91021c5435e449f893e04da784c1e92759137641884dc80fb56ac784407b80fa000403d5529aa5229ea5eed535168619f45ee55358cf619dc5a64c1f983e2612a99c427140654c62e08730a83f531c2f24be78ad615ec5f34a91a95217b2547ca91151d489ea0f8b909fbb3f744c050c9a44e4322a97c433209d54ae81790330dce40d25d5cbab12e954a652c82e112b154864d482d30c66280a5f3c6cd17cd2a8633580292536014c1694a8f96862a3c33e8aa097db173c53340878026006c04348818e762fb23e0c61f266a1f04160482d8c361cec2e786431102221c419882ca26344c4378482d903620b2a54c26b0b7617926e0d53512ca52a45704b79959a2de459c4ba1959a37045d04b7595ae2dd45df551f9592547659a950f87862e42a82cb4105ce25d2a80c57500b14e569ca904920d6131474354fd8982411aa7bd049086e37a2a76d04920c212ec74354c58e4a1c6432554b18e4a1c64a3a864a996b1cec65a54a3a04e) (q (ReplayFast.packedGroup 6 0x81200ec401209100561a48015126200741fb83f923fa24d4a59892f12250d261758939069224a4b268925004e23e400a89310c3a231406483e7003a0fec290891d09e224d4a598913119e47f4490964f0e76173c03781e902a213fc717434985d624e4b268925004e005449888f9118a146c3b3401585d624e44628023002a02f405f83d30e0e19bc1fe834912510ff64608554869324d4b2782eb12720fec9e8892503da146c39e92bb109e22645ad86b885d70bac1a486df169d0bae1fe892905d6234c28e8e1a86930ff427c83fd12521ce417588d30692009c47c9389124a17bc46280c903da1d9c8c992bb1262212c426881310c61bcc1d99337122e232448981d3039a231c26a81b88bdf17bc17588d3016e185447545ef87fa24a429685ef12621ce417588d3004e23e49c4892511aa212c4099337122e120446488c51226031c0f688a7232523561fe95d31251229e03788ce8ed30b6c6b645ef87fa24a417588d3004e23e49c489250a3a17bc05b88eb05b641a22f7c02711f2187431b88c522f207b450c43fd85d6234c2f789310c1a0ff22f7d6510aab11f448b43fd85d6234c9c489250a46009c47c83fb229a110448b847d08fe24c4462917912261cdc9d190110ed10d261fd83fd0d8a24ea175c2eb1a9615541a484811261155649481e70e7214e401388f907f60ff448b92bb109621344099225266e249436b934d12150d26175892903ce14e401388f907ee0fe430e860d1612244c89d843122490bae01388f907f60ff417583bf12161b5c1a4891708fa24c42f7847f11890d264928539004e23e4220881523cd0bae17589310332008c00a848301790bae01388f90bde2314175847f122d0bae01388f90c3a1cdc29c83fb07fa150c96c89250dae242c17588a72842593c49a40279202009c1a488d307fa0fec2aa86d7124a05ec49c88d512521ce41e281e70a4e3cdc09488ce91ab24fc241802706920ff41fd85550dae24944698939078a235448b92d912611556013834911a624e41e283d90aaa0d2449f80271272234c24189310a72160630691008aab009c1a4890b1272234c2aa89288693009c46988d5122e24fcb26892508821494102c3f707f20fec88a912f0202367c7164027927e02dc46a893f122e008c2be83fb07fa23ac1028939004e4b54241829b12521b5c30a93a50a5a1ce449283b3281d009e49f82051272009c47588d5122e036401183fb07fa24c4307834904422414986434991d6081449c89310c1e235448b83fb07fa4fc41a486d7124a110482e434991d64fc449c89310c36242c1de92451c35081649f80d907f64f44492802711d6235448b81ef07da008c2be8441069218a494b92d5276a0a6c471926d1202385c1028c7a8693235449f891707f64f444928441004e23ac06c8023126218448e9905d07a24fc4110930c804f23ac46a89170692009c49c86152749009e49f8c53004615f496a829b0b02009c188926c98a70d2447588d5122e24c4629861123a70fec9e8892511d6110482e90f507f60ab47be4c5392620d2449c88d5122e23ac30783fb07fa314c1de890b120b1b5c482892498a724fc46a8917004615f41fd83fd21ea4e4c14d92d70e4a314c8e9539391aa245c1fd83fd27254e9647580230afa0fec1fe944929b23d6c87a82a1274a3fbaa6cc3fb07fa0ab41de8f7d2726242aa24c8eb004615f41fd83fd1f9641749d2c29b27271b5c8e9c44112490d261d9893f11d6235448b80230afa0fec1fe834905361b5c1e8892512721b0c8e984831252185429184410e724e928e9c93911d6235448b89310c1e24161fd94d8869324fc2c0802725ae1c941a4818923a50d2649f890b07f60ff496b872518a6249406c82cd04220ecc482890127261f943eb834912694f2ea2493caacab3e2c19290a4aca71cec2e88d22ac9b0fec1fe8c64a5e34bc49d3493f91aa245c49f964d125223064628d4b12262304278893516b6233c4de89209a97008c00a8d4aaca30fdc1fc83fb2712249448984410a4644548978401081e24742788920ac9f0fe41fe869f0d3a241457f8920ac9b153446a8486a0230fdc1fc913b0866449270dd3891249367e2198912927f23542444769910e1da407848d58c66235249dc90b0d861b5c49248d587f20fec072847a91a307440e581b8918f0fdc1fc88c691930fe41fd862708f5231e89e8433224d0aae46382ab1f11231e15382b32021230648e8027003a0fdc00a8483118e230446a80851192050403788d11276387425d8da0927712dc2598d9891a30fdc1fe8d9f1c6a130470d48c78906007400a80852712120c23e893b124a10041fb83fb0a42387488a8441118e01bc468493b804e0fdc00a83fb07fa24ec49f85210882450c88a84bb028a3b729c4c18b2711443621a910ca2db03948b6564ba926192ab24c60d1431591e3a292a2ac2358448d6564586fe278ab21cf6b21820cc476856419d823d6c19e9108ac7f58fc19c93caac7f58fc72d83231c8d58fe190833b1e8158f639885072c7158ee080808aac7319942564db788ee232a57ccdb715f158de068836aac6b58d44b954bd81a6187ca5e551391de544a983c59b260d58d67b69633842e2592b18cb4112ea0ba452d4e1786b6385a9bad38312a24dd232bc56b0cad4dd68d982cea25319842564f67a252) (ReplayFast.packedGroup 6 0x7fc10193c91246006c009808504de171c01282bf08fa24cc48f88cd1a72249a491c01b00260db448a4919867a3a3a481c20304023f6478583271fd9230e9e48386804b24b42f4893b0406009400988c31e5e3c74194929d1c89230e461929d2c45230e193833d253a39e23bec203206a3c7c19390168bd30afc2f4877d08fa249a3bec2bf0bd2189c49d85830efa15c434686fd0c96171c0ff893904d60db446181ed126634e410181ff123e55549e4869f12051df646f91d323cd17a63be88df0efa15c42bc85e923cd245604282f88efb15c42bc85e50ef924260f680f28f7f079429c934c8afb3a3473c83271c890afe7d68b091232230c2be893b076623dc48a893707a20f4c48488e704f2526415f843f0f7e4f443f193bf124515f647b820303fe374c49381ed0e72245448193c9123e15f44874dd3924e07b448a8dd312121be449193ff10a246449fe4dd392660ee447e4b09923224ec47b8dd31186245447389270a86187c1e683d3121224dc47e86c50e722c2448183b912652c2647b83e7040607fc9e4891f12661a749108c9e923324647d64815902a0fe248cd16f12760f4c58488fd122a24ec101801b0ae215e40db92b30856243c57c8e950802103c48c84f1123d4d8e02e94aea6c302ac3018298a6a306241e88d1ca69711542ff87049e673d741948f32a68b038c014452b83da14aa994c0b90162463a000c001000e04d298bc10f09314c362bc85bb0b72018401453018da6065a97dc6d3074e065a161c61f05850b2e04e82ca8daf488c36b52f58dea36f49e752038b0a22a42f2488183ee51922b7c0cb02a201bc236856e8fff14b4b2445df83d201bc90188808bbb1ffc011455d8bbe15742ee52d98b7a54c2404c5b1009a0aec20f880918ed005600a938a81ef005407b52c7802a56ba957c0152c051b4e00a86d28d4b005435242f7802a0bda0c9c01503252a8600a8aa0a54b0054a58529b802a4d2a0c3c015030d4a4e00a9474a51f005497d4859802a21624f7c01513dd15de00a8576937f00544df528d802a5062941c01526ed035600a80d4a4ef0054a0b5215802a485292bc01524ad49b600a9350a48f00549b15245802a4bd2919c015251d273600a89cc8e130054384522b802a48aa062c0150189463600a918ca31f00548c74695802a1a52014c0150051161600a8584a413173c31e87150d6947fe8d9961d273252fa3e1c7c31e39479e0ff87cd04724d8248bc653122d075e0ea81d6a3a715c42bc85ea840b079c10250118e6e40421fcc52307f1386e70d88dea38b0eccb1f4ca5847632920edc03703b524d60c68934804f00dc0134c07a93e301a8dcc629276934b608f8d2ca327163cad543e18a8a0f828bcd4d511ed238e04f88e2a18b005415c88f7253542de1f292089e6f079c79b48bd83d622f235fc37d0d7d32b60f58caca0230b849944fc9878a4a32573c25715cd31a621a8c68895319842544e4384ae47fa2dfc5bf254938be1be92328493232477b8f1f049236b265fc739262d24ee49d8cbe9b3f438481f493b9b3e24ea713c181248d24b647b88c305c224b26cfcd9f258e239c1da88fc8efb006c0ff80130ef9386e47b82df125938063a1921e9bef4f2427b4dd391ee0b644614d9f9212080c10083a9031232fc14f8d0c919b249c0f588cc9a97117470e4cbfa58e239a63dc7390aad31be72c831b1e7d314e0ff820123b12d6ea9a83d4969f4f2427a48bf80e201cc45f4b098b0615c434648f791ee24feaf181ff270608048ec8488927708047e5893b08730a8421c493b8402244eaf98f5a906304a4036816e8e174a1c1b547038d9e1c0a298c53127cd1be60ca89128def1be438586f688db103c409883108da1c54aa149398026006c0424935860a0ec2498c5bb04ce49da497c4e3135124a61d683a90c0248da492d5e128b25042490c0a125dd0bfe15282fe923b166c2c68f2a922f0c9ca1443bf877e2d12489c20304021b6c1d8490b913654a2482c9051c1610d48734905886610c470949018b2e100a47cc435216d23ae57c8df71581238e15a839e91ab38042188e0491a710cc21b90c4919f374c70348c9994a31ba463c6d1079e4a0a462d06919b2416a28cc1e90a31230687090f5114f43a422c91008aab1cec2aa48879c3a389c2188e3890c71d04325476983d64aba3b3d6250c951bce7218e69064e39da35ccfc91e3e0aa4819467386f20dfc5a145ef81b24ed22bec61f237115be3b080ee8aab173c8e24521a602213227fccbf110d0ff6813902b08b640ca1fdc485091e036c23d43f98882479a0ebc1d70e610fde2a0853f09350bae1f28380840b1ce42b740278b36082a011c5b10ce5005610289290046234c0f3802711f214bc2a8884b10260bac4929337122e0fe400a80db07f611ec30c848112620814494802311a6079c4898027126a32d40a6929285d70bacb2689388693187416d883e80470814494801505d624e401388f907f64f444928023122e1204498861d0a360d2447586110ed10d2605b801480470bac49c8015004e0d24011890a8693009c47c83fb05d624e49e88925040a24a428d8af48047008c2be9345016e0a62102c015004e23e41fb83f9040a120c05b8101126223ac48982db0c223f5a102c2eb1272593449288d30a4a0bac49c964d124a005423f89170882)))) (q (q (ReplayFast.packedGroup 6 0x294c91b549f808247d2a42c7df053e5214a4d82a305623c64ab692370ad64accadf95a50c961d04a8e549b8fbe0a7c7ad82a51e1a48dc2b593611eaa4acc21c54858fbe521415182b11e32040414f82d6a933355c042548582021f7c14f8f5b054a0b5c786547583124f12a32c2a305623c62a2bc02d28150f1e1e38b90a1eb13ac21448a79eb210dc6d94381809216b412e80310b1a0e023efc29f055a0a8415787df1fde4d8445390f4a7cb1024874526789d210b400691f48fbf0ab415791050fbe040470a829f05423fbc91b856b256643a421b802f0b1e4fd407495a51b9a18dc240826f1b7a403c87747df855e0a84156829f1fde441491b809f0ad64acc874829f2bbe1eae21b94f31c2917667cf93c487031eac2ec82d924cd090e1a7946c80030a7c000824326c21f7c7aa8f5b070224a6204843988b63d421c0c243053e48dc2b587df00020e049598f5087031f7c00083811b663d6413a84388fbf0a7c121936100020abc87a87df114f102445347df84860a7c91b856b00020abc1c08e1504ea44146e68437256643a221cc4371b990e06080829f048600041c0946504ea09ac3ef809f052a48dc6d98cb32bbe10243248f511a6610cc21c8f528fbf0abc70a829f013e0a5491b8cb32bbe102432490e91a6610cc877843989d226a21c0c29f04860b5e01c91f485270cd47ae42438002244c21c8001855a0a8c15880011e3101d669b823680030b5c14f809f052a48dc2b99457055a0ac412193e501d20a4c1358dbf12520034015803f008208dc72c8f69068a0cb40b383810fbe1dcc3ae8075009600047b984bb125e3e0a494c29f1252035c02d810328d33e7c0614929927600a411b818d060a24a2149c09f052a48dc49d803900fe27bc1498928a7cb0a7c04f94f127c90a4e1499252a7cb0a7c04f8295246e15cc15882ad1912515c49d826b1b7e4f943dd81671cb24de401f81ab12524aa41498f70a7cb0a7c04f82b1055a32240e581cd1a7e396419695d685af515c15682b105ae090e121825927ca3c145598dbea8cb0a7c9fc42d785ae515eab9945680c30fac0f780b3015a040407d918d00c2061c0ef5459822e00a216bca592a12205c1be82d6a8af3d0c15790b2a7ff1b9c3769040a70b05ec36193848f874ffc3e1544983a60764092541781a20c3c0aa9416a867031437f542986620cd479744578da6115a149c305052600a28e4d1c92839507e369850ea833046c0af541786d216dc2f2540f85ba2c029ffc33d2c453f3e7e79054a7fb3ca47e982a920d133162cc803319894fc6a038658a7d7046c0ef53e78cce0c429e1c50d08af17fc22b450b8a16075a9dfc6d30a294e961d3829ca7470b7458c53999caa0ca479d5393a39e1c3c66b538b832200a29c4c33706723a329bbc7310dfe0fa41ec5367991a0f7a9b1c2a91e8d4d360c8818d00513e9e7d393c4875753441d553498b72567a799d3cb1e66392a999c397239d4c6e86282d4921f0c7448752a980b6015c0ef47f3824619b46144301898a00cc48087f310c21fbc3e3810d0ca64aa438f945706014b6621b825719414b0e3288086a553166ca42529da21259042628ca0a4eb098c0298818a497165c954524786525382910c4c5107a492c4804f119e2258449e34ee9828e3b260d581de972b2e549108ee9097e3b22910c4b3096a3b425cacb951ddd2f6e05381de95c32f6cabb8ae0a43b0cf4a194bdb8c222f6a90ac45308a217fc289521182063c2a901c6490e6115162a293628bd315142f451eb8a8a4b628f3c54524052f462a28bd0a3cb1514a8951bb8a8a58f28dac5452c71385e2a28e16961b151458651af8a8a4d9a305c5450c15376e2a28ddaa2df1514aa84fed8a8a526a7ecc545283d23be2a288ee8ccb1514332465d8a8a19727d6c5452a653dc62a28f70828f15140a34fa78a8a52aa7d2c545298d32362a28c8c8ccf15143334f9f8a8a4f0a785c545242904762a2811c9ba715149234d5f8a8a4cca6abc545243934fe2a291ba915315144544d378a8a49d2384c5450e1134ce2a292109a5715148da4d218a8a46ba398c5450e61077e2a281de9a230db49f594cf2691311e16e8986976f1514332952c973f15140d591b4961315149b1842a95734d843874ab58cc6311a559c05304ce4b7a496c575125924e62d8879a926f07ac34e8d3e92671e843a69228925b15b42f3485f8b2e217a3b7c76f0269249e32891ea924715d43484389868a0e2248fcd83025e307a48ac00d263515162a28d2a90bf0ca442f437586ee0dd43ce490f868e2fda481c03b027d23f668884568e5b2acc55a851d15711c7e2cc83271f4d152e42891911211151e0a887688a8b355c396871f0c96240c2a585470a8a113c20488fd1abd240e22e84592c26102469b48cd801a51a22a2c71f0a8a233447e8d5f08b234da47ec45f08ba3482466c56b0afe15ec20482f68a8b151c2a5922e8a0b0fa42a287430da24b62235c407080a00348f2446182f61104230880d102620e423587130a0915be0f4856e917f495c00a477d976e0cf45cf45e980724b0a15fc33502ce34ca043c10f0976125a010c4cb24b1006e2ce947e802723f400d80870bd224ec1018021002602f40db8be911be22fc487402591ee080c0ff877d12060aec77c8fa5064e3e7a00dc025070e006c0098914804b) (q (ReplayFast.packedGroup 6 0x48b405dc21103ba077c8c68f70811b156c6ab400181760a7c00082950fea027ca4f808d26ea56ca14ac29f0fea02eca4f808d08720a547ad8f51056232245508db28563023414f87f50176527c14a8f5108724b34453429588720a7c00083ed01761fd416282d707020b1ca4f808d12760ac47b487750b7632246df84331ee624bc4d48f8309d212ec14a86490e62030430094950312357c1d185850bc616743d84775811a0a7c3fa80bb293e10e496695be887302343ba829f00021fd405d82c70f5610e432485bb1eb6527c7a8886d0bc6030422d8f550c06497c8c08d5f24fd1eae21c8001011a1dd47ad92a30e8218545c847758562023414f80010fea0b1405d949f07da0b5c1c084390eea21b4132887d1e991dd615892a30e661d043a2886b2a1e0f1c96681991ece3e347b48dbf2bf600d445587f719761dd47b98137125e043c7c14439853e370405dc001053e03643d58101000203643fa809f011a0fb449d829f0176559c4948913056236cc21c8f53081210cc7a84913820236fc4898f73081210cc7b44929853e00041f680d90fea02ec3388381090246ccab3810101d202345308db31eb63d4c7aa802d264e24a47ac4a61853e00041f680d90fea02ec3388381090246ccab38637020203a404682b11b7e3dcc0168a61081256ca69fc235030e46340ef4a619f1a0974807858725663d9a05dc101000203643fa809f011a0fb414f80bb14c236cc7ad843908123d44550c4331ea6587c22d8f54887304046d9810312763d6445384351ea23d4c020843894c302ec0818101000203643fa809f011a0fb449d829f056236fc48984091ed210cc7b9944f00be3d34785838102ce0cb44e24913820236fc0818f8d2b7e10d40208f730873030c4d4805f253502ee0468439081202ec7ad8f5108be3d5a43ec32d166910e608181010002036407487f5013e02341f6893b053e02ec6d98f5b1eb2097431d8a8704463c2c1c0802d264e3d4cb0f89a91eaa4a6c0618041087102ee08180010fea0a7cad1887d016602ea43ec3ed01b2088c785809f12764a720e6c1d3039a06e21e3c3c714251fd6046946512251ec6046926b09b247144bc82e314c119c6081949a8703023472c82b11c950b5e04f8ea326f10ab621a900e8177284c1e08b34811b000414f808d01b21eac0468381055e0ab41508fef000202ec9f280d907da166c0808e1527ea10cc877956700be24bca27921121f642cc760810f02ce12ec1989434817700040468381055e0ab41508fef27ca036407483ed0b3602ec70a93f502060b5c877804b1a8612c4338803f2422016c77446718b363b0478686711c190b5e2dd80d907da559c02f92112c0e3c3205dc2c701b2027c1f6803900a603fc5508f0b023a3b0487d9267049a49d4859408d87020abc15682a11fde000414f80bb0f624f949c182d71c2a10cc87785b908565524acf8059001a21f4246808d0ab63e7a3d8c3ed058a322470a93f527ca16ec04f859b086643bc497959f21f634fc76084bb021e03040cc91cb24ba590205dc381055e0ab41508fef00020ae414f80bb27063ea411d840921d200dc6e0954921de31dc96d87b109b61fd4b0093e881770fb41628c8927ea102487480bb1942030475190ed1d8102ee04f80bb1d463b04786925d866238362ce953d2165322601c826724f90e06000829f1c1a58cc1c047ab842e0b4a1c0c2ad055e44141508fef013e0a7c1c0949f0f5643a21c0c2af055a38347d48001220a0a847f782b9053e527c8748c891c2a0e04173925c9c1b0ab4157910505423fbc04f8001053e0b1470693eb290a43a4020810102064acc70a80c30ad215ac21a949521de567c7cf5485886e040470a53eb9c1a0abc15682a11fde000416291050b1e094404f83ed12760a7c9f590e90082040c061819925664c3ca0d856b096252540c492a9242200a47609641020e472a9f5d4851c2a03a4162910504a20fb408193eb293700fca4d53eb9d823c34a578331064a42cc83f834f0cc60c3c18883a127d552be6508e43097643bc49790faa937484416592a8a90b0b1404f83ed127600e402980ff1e164a7606181870371499e25d8ca124ea0cc48594e0d855e0ab41508fef220a0a7ca4f90e91c1a10c421b90ef1c2a017c8fe4e0d855e0ab414f82a11fde527c8748001058a441412883ed018221d47518ec11e1a383465090ed89824402786d29d1d813a8e04f8d3f0362016c78540bb81764de40088ec12c82383619883252166520c83f4c89853e0abc15682a12c2a3fba436ca6f10d70b8c4c047dfa1da10dc7064759898a0cf4650430ba16a0cf475142a586161612151c251049e384a14acba109e2123a0dfc0370b1e48a4435886d0eba1fd43d4879d115604bc9ef4001854a52143ef8001053e526c15182b11e3248dc04f82951e1a1204a5785730ad617ac1348dbf037e10cc9338f72837f15cc2b585eb04d236fc01880e92a7a3c1402482390af6322403b87590e9619240818d3328ea3dcc0df9205068a136c3575475a4ca51d45844f0da9360ac43ef948500020a7c1518f19246e15cc2b585eb04d236fc04f8295054a577c78694af88123da2786c57308663c347b95267884e19242748d329e1b19249338d32854b52143ef829f054a0a8c15894ab1e310a963ef9485053e3d6c1528f0d2957) (ReplayFast.packedGroup 6 0x1794a4a859d073a156458691bf0e612416000828f053e085c96b89650112089406c83ed05f610242f2867114a613dc27c859d292a0e7470684e709b10a3e17d8089053e1024147847f14a648dc91182dbab660a841578ff72b82401a147c2fb051e53fc04485c700020b6c5d2958909ee213c44c8dd5120a0fac0ae8e0d13d605d40d78ff127150b1e163826a9daf1f4459681670b95343676b84331b490bee044800105f6120c27c84f7081206dc0e781af015a02cc14f82170bc619247068aa109ce463c39884d90b061bec34642fb890613dc044829f042e120c17d8d0d0bc6178400083d507d21924240810301f63c34354872315421a943028e0d032a48ba354c3e90e6234cc3544f0d91c6027c7868730a9a3181435254c78daa0ec27d4c7231f5152fe85f8e070866431aa58c4f7279e494a94dd4fb1b6e509c0e74089853e4a6cacd80889b6f00e4a8c94fb1b6e47f2a42c05300e94a6e080808885b72ee416d8b1c9fd702b494d4fa98c0a1aaa6e6d18d070d36de42a8d5693df27bc8c781de9b571b6cada4b2d965a3fac1508f4c965b0abc596496f836a3ea22f4c0392a3217a2158c7bb0562513233ac8ef0185022614f8dab07023734044829f27f2577c4b780891b9a0a7c6d5821727f209bc13a95df0c961c6400086750486534a4b7c29f000209bc6e68dab10d603040da9485035e022491b949f23ea15cc4b78db7046e2bcc0ef4d43802e350a0d1c129034549a63329268a7d72e449b3cb350cf22e3a6e6c0891b564d9c05680b3000206bc4358e0d297e120414f91791b9a52c43ef93eaa97f09d4a59caf3070d52c6044829f22f237343ef896ea6cf4d9c14f80011b5652bc044956d278a46ac33a8dcca6cf0a7c00093c526ce0f52a57c64b0e820f7a9b3cdab0112000414f826f04ea4d9c1ab83df042e32329b3c2370a2e170c9b3549b8a8a10b2a42c00d2a324aa2117d2a9045d519650a93f4a833238c1ce93cca7eb383447781969b570224ad292352b06000414f8dab008255e413793f515e608440ee8e0c9b570224ac1826f04ea48d4ad293f5000208440ee829f13d60d3c1138af303fe25bc4d48dbd01b6040c706961f11de4a6c1ea93e92b660e746d595eea7eb022414f93f4a7d74fac33a53f5a8da19d44b793eba46e01042b59196a7b71c8c1cd836aa79b34dc7b84d3d9a7a0c429c5ca1d05b627f26d5c2a1055e56da3e8c7d1055e36aa706c10301f6077a044ce0d2c7602224c6c935271502260448e0d279a0224706829f2b463db44c6950ca79b4b54436808923b22636044898ca4bb1aac39851898e460e6c1b34f3180ae08d2634cf4f1e620ca472443db816634fa044c29f00020224951874107b6027c3a2871b0c523834a79918918d219a40da93cd05a61f3492e81d92b294f3604492a30e8a0fb41628c8503bd31a614f8e0d29e60ae447b83ed01b24a5cab3810303be0d548c694cf008231a28c4ce0d01124a8c1c58745299e4f6c53c4c6992de29ba172c33d21ad022614f8e0d1eda31a40f783ed000206bc05982e51aae0222751c61129dd38a67a68e291d610b9614f8e0d1eda31a404f80b3057223dc0f783ed01b200040d781df231e46340db963523124aa4aa394190ad215cc2ba829b07a21a3417291f92b4531a69f5829f05f64f1404f80c3005600e401f8c690002238c7068f6d01b20fb410b963502060f541cb839d1b86077c1b087310e8613da634c00111c6027c14f8e0d1eda040c14f8e0d1eda036407483ed000258d41c588a3231208d49e694cf1d4615cc37e829b072e0e740ef82e502be2fa456084db18d14fae14f83df00014fa617d911685cb296c1728b40a7cb1ab427b53db935e29f452d8e2f14d1497600083b314fe29e44ac925d14d94f3669b8234a6f34de47b284c31ed54de626084c51f154b6e93d848685cf0b9c8b252cd89822e5294ecb95098a4a22230c52508c11aa636a85848a9315243548584a4fb42241928ecea4d715ec14d526789f2136427284f68a5707b429587110aa549760f693cca42307ac4a34b0d8ab613c458651bf89ea156c27681dea1df199426c50ed8cca41de08e926887b70e740d783daa01f403c26084c32181403e85d84c521ad3fbe25f8eac9dab47ac2154d9b9b363b346d184331da9366e7f784370862366a7f7cd99086a3b12769ced31d9610cc6d046ab8d561a9c2c24f0d89ca13b40ef839d032e497c28745cbabde172a18ac57b062938367da8e0d1e1a09b411191fc9f5321d405f815f11dd3d1e2ff87309e1b0a7c7068fb50072098cad042d785ae3702751d0c7055e3d1a714c32520ed38360808fb4931b49ec6de867492df220c15787aa85cf1314261912485af0a7c5ba82d712de0b9a3eccaf917d210dc56042e785ce3eac9ed814f131a1f643bf8f089a87007c0af42e792f60b9c5b74b0d83be13d4586815f1977047426c4aa189da13da530c1df09da057a4f5cb4105b62c024a5d1d709ed24a694987049227192407d81030e62030c357918f1f3d24165b782db1615229e05180e690fb4f3c27b486b8e421cbc32547f593d604da3efd18f094d1ec649d89ef075d1eaead695371c4210c4714458d806216348074775a37e274a21cc9050fbe437a1c0c74105b3085c32542d7928e0b9c4ef42b192960ddc16c8b0a852b028422980c30ae6))) (q (ReplayFast.packedGroup 6 0x512c91b9495252e1764352ce1714c917662dd865f2a8e176216dc2db20991a560009314878f027c10080fb02061204ab383c7053200342b9842a8ce33c8481e82571bc117a60008fcf1fae0b6c2198dd08b97000464e8ccf0552319a2e4c5b70d5d1636451838b055d0f1e04f943d0fbe51a2063c3c7018d06fe73e833d2081031e080826f04220774063893b01d218dc11c8001053e12047e580fb020636f404f8671247a192c27681bf256601042b580c3246e52541118f9f22fa046c01441bf800237940df8f2b1b5a3c942c68f22837f00046f282b3209a37b48369055037e3a2a276cf21207a378481c858f055b00bc15643c7853e17241329297018e00047e59361090248dc300857b2ada120ca1e809f28961784080810308121924a3a8d331b3e13b49f2864912760a7c48980b30e0a0f1a2e4c10104ea102413584811b7a00040638fcb2366367c2768649127624a4a8e44ed80023f5c15983c19b5a3c942198f2285c70f041e18a20852b531414a871d0e8252bc1eb8f9f10760eaa14ac21103ba01d4ac093cc818f040414a826f090236f40818483018e4b5414f84f709f20b8c6b8821103ba07fc05681af0166463c70642e38e82192c16b85172b0216fa16bd3d529250a5614a829f09060b5c27b42db8002421a16bc10301f60b5c1c383df07ae05747cf42d78c92191c132838707d60ac60ae86ad27923834646949c852b040413582f90bc2178c06392d5053e120424180fb0206191c32484f7052a0ac405681af016602ea14ac21103ba1cc435286ad0c0a01d40068294855f000435c4181806a3912063c0c7030203648dc83868303040413a80c701b246e42f1800124a640cc24092b32366409c22d902a818f0a7c063818110d650f4080810301f60e74a5981de852322a41eb41a98352286a0c0c0c7053e0994a1e8483072e04b646184f6818f031cac640ff81fe1a52063c29f025a17842f1826b0c92031a096c0810402512c04f943d01fe03e424189ef09ed031e66e82012ada50f41ce86a9020638341b09418810700e40418290811305e479b4001818e0e34000812d0112031c045829f042e4fe4a60942703023b5c47183ed1eda55747ca886d292a0e741cb82af23ae13dc27a87451f4a102423e92d309b221d4aab8a16855f031c0c0812d11460abc037807312b10a4642a85e88303060417189ae830304b44a340c78002060414f821701120b5c13282cf05a60764063812d14a6525416d80130b3e0a441c342db83020a7c10b808905ae09941678001018e294ca4a8397025a370416980e1270649940ec83ed1b6e5304a1380132a0a0e1c482859d05210b5e063812d053e00040c083ed1b6e09ac108822105ad0a46148839704f31aac1b54181818e04b491a40c781120a7c13c80c704ce46f406e94f2818f09e404482db09da09942f183ed053e085c3a2800123b246f406e839f0e6211f48d98277018e0db409680130112171c20480c1284e21d496e83870d5a1aac35384f5095e0a4426c866f0b9617244c08bc703d22e3c5c38b8916ee1aec0a8818107c634622e5c0890b8e00041d989e10d7622543f089db25ca27422e4c12d0112171c2e4806f03d203bc3b2877b11323c2435d88568b93263c35d89830b92261a276c279053e04b416d8745042e530405f826b04420304000800d035e06d443a84ed24a62cb2276c3ed11c60b145308730855f36c41578e0685f7197487742db811209e41f682db04ca476400088e3053e085c044920309ee1ab41c342db950a09e4135812d25b600040d7812d1be20a7c10b83ed0112238c16281df1542480a13cc279053e0004044812d28a64a6a158c5e30bc21c8c94982fa84f302243248409025a5134aef85e30bc2000414f87bb05621f44037827908fa03040db85cb039e059c276884905b513b614f812d0182085c00980890e621a5c4c184ed13221bfc32e943f099a16148c58f0c89db02242e3812d0e6a185435e8c5b113e261c40884f12b9e261213cc12d0f76513414f8217002602242e380010766577427b873d2b12213c425896d11321f846ea897b07d61ab4354873112fe1b4c13c92e513110ac6044864908120a7c10b812d0002238ca25809f246e50f49b08731284e15ec1ce83970d2e0ac423e80c110ea02fc0da83d125ba00344658ff123ca46fc276938c856304b43dd944d0112171caee81eb2aaa0db44a582b087bb0f74135517980821362542c29f025a0302532cdc309ed205e542890514c90a3e4e781de825b04b4147838c825b205c06c83ed051e0a7c8bc808900024bfc0f780ad035e02cca6a82d3252e04b2a6ac5bb255234fa97fc817051e0a7c044800129aa17b2096c12d25fd53561f692d5252e18a4471809f0b764f1411a86490e620d84aae955b1c19205e14f8001102e06dc9f44817851e0004a7081af03de205c14f8089051e10240e794d91dae355ca6a54e1853e4f14147881701125354a6cd55d246d535640c8ed6a9a71cec35e469581f2348434a50939bf2424c2199088a7172edc26c51518b2e166c8a88f909fb3167437d8fd89fe3167432e868c9e1b48bc30249eb8812073a482ce9515f210cc5f443dd8b763dc217dc6a907b90b2e01f82ca8273059c09c428f851e03641f682fb0112000414f821712ca4b5c11282210446238c482840914a6) (q (ReplayFast.packedGroup 6 0x1cb23b4c11f03bd009624080250f86040400580b5015e02dc1c388111146518c8d980fb02060fa4695870f0ed242bc7a48ead066e296a40bc18d1c191da651888188427230419595b2804b1f0c080800b016a02bc05b92bd07d20e1c1d984812826040c07d88111146084c3b485710b061a3401247698766228c07d810307d234ac27c84f7231e13bc3b48fb7241a133440b41a9946206a2012c02511b51f0e1c3810111ad084e15687c302ea025c10948d79022232653e8a6914da29fc1dc8a5a85ff01242d682fe90af477c7f4480f94362cfc1db8b7a900b191c24092f709d2480a3efc5350a722f923e1d46d0f9a29e20abc30d02ae0c3a35bc7350cf21ada3cbcd8b16850eb64f5886a854b0a2c15283ac877f0efc597417182e258aa1fccb4507f22cf23bbc57b0c02172439847699c1a05d40ca8a3125d2288450f92ad13fd1d5665d80288ea313dc00580b5015e02dc240941310d609bc08181ff1b7a463c27785b328c914862968cbe8887029c14e42d7a5124a7494a8b9484274ba44f84105823a46d204bc52d0a5e2882030c7390a424aea005c09700161d040308777020a0fac241864727ca55bc0b6d2930e6104163bb8061018e120c0b640fd8e821c1204bc00b0e82018404b87770906504c32594ad235613dc16b84f8812f002c3a092a30016031c1098061090604143a08097042251b40ee94c5290a110a005c00b252e084c063875500164a5c108848300c2084c06389b901fa1d423aac22114811d464d58a4f1496468451e4105948626ec0828ade8d4336f42dc93cf084d002e24180c715a6120400589b903d62b5c56c8aa515963774ac4852d109652f4409840d266a23a4554400b80c2084c06388f31372120407e800a8a9309ac520416d81fa26e2082cae30fb62af207ecad315761f6c56b406b820a03f40ef406180d61d04030877704ca098c2408dbd0906031c0b6838706aa1a8456444678a921cc2035c0610eee099413184811b7a120c1b680c7070e0d541a78ac915a601ac1d986a102da119c8be929e8d4327cc6f24443a826192c0b68b1b1f6e3792030c483012e0e34221874100c2184e49d892880c3025c1b6838d08860e1c32383eb0e82171c0638ad711ce4a4c398869700c22d24aaa8ad280c3025c24083eb071a17840f7885700c1110e241844288cf019c5564443871a025c2f185e10b8e0db406386490c8e2b5c4dc8ad303d601ac1d9893b2aaa1a5c354929e8823049c3e14097820209bc3bb406b8e1a2622033c80515b1002e51c88d711b226ac51e8a511496291452183e7029e1ce429e81eb2aca034c30f852d08761da4425884d297a019c03588130f06203c2198411266e4cd40ba810b149210fc04b844300161d4423381790a2a1b6c51f44678eaa508423386a10c261e5a3e8c19d23951dde10980c714811cb61588f1f1b62091477c46a59106366c19b843885632324652824f049a371214ac0a908a1084e11c81010426191c3ef421389060a5410983eb04720ac408187d12aba4a442dd859d0d4a08cc96a949527ca3232352c00d255255e438342b189060a543a0821307d60ac427b429582020a543238776852b08e43e8955d0906084c1f580fb02060a5439692d50d4a5252396c7d10472084c24186492aba102414a84812446040c07d80c72b0e171c1f592df001a05647d393c5059655e47cf818b11820e34396949d23ae24da14ac2390529261605680b300511f460808777818e561c11c87d08e1b14b456c43738166061a109c4830472031c4dc8abb15922b4c1b9814f130a4f4c98887770e1a1f541a6821104264a5c5524b2d82b63faa54ac65d287d1cb61d9872d1a3a06246404a8594ca2a147ac82531c252a1612a825f1b6529968588f4304ae37f2530c4c5097a438a50bc72329a127d65ad83de93e713dc3568fb68463084411889ef83ba34da4edd3c9278e2bfa4c4cad7155a4ab456c4987a3d6526a4c2d58f137124de5698acf15ae24dc4dc458d8b1a274a4bece0b215a059c75a491383261442465cf571c22095c87f48c385c627fa43ec51b0a5e27ca3ddc52d0f7521b61f5918d0052077c08f836a90af06bc5844819952a14944fa48119a224f8a3efcd110fa30e349f1468b8cba1a2a3ddc53913e919ce33987bb06f627823ddcb4306fe2712360c62925011af61f481de828f00fc0a34209805e0822173c4c105cd1ae68c6838a857f00b415f45d9866632822e5c6a9260116361bf8b8e89db355c40c42db80020b6a14bc601052d0f6e3008730878f409478f82b320650e76932958116110e162d09196855b151487a81de852b0e3443e429188821f02116c4371bd9031e080822d0d2a4b542c680fb0206120c24080c70b9600047e5829f070a0a541578f0312f908b62c68101018e000414f863701d20f1c2ec838d28260a7c1e3809f040221ac07d8103018e000431b80e9055a344414884ed045a0e74a7180b3231a3e7a1ced4130e82323495186c0845b027c10080c7053e50f4a4a94cd045a08ac45483db29c50a4604f820110d6504c148839d072e38341b2918d247a02cca574291852252522ecc385055a34444be42ad9e3e40cc6ef902920624f8c2ca82ac8b1b120c24080c70bb216342e5c5cb00023f2c27b838d02ba475c97a86a7873238322ecc0c72aba03ec0818483053e) (ReplayFast.packedGroup 6 0x77a124c2490e5a0ac46d44369a79e109c25385c106d13b5e31980e505a93a7699585849d0b16ecae544818902409a729c73123d61aba342c017032e4aa233fc6850abe19fa31fc611206513fe27f863e929718744a54e178c3a2892185c30b1e85384e1998f209bfb1da418943c780020f1a6fbd175204937c639493ae9a232e441e28a128de70c9483d407d8de601f4192833d1fbd17465c785d1171914765c88b8b0a3a2e22436cd1110d93786729931e8d570a1c355429583260a526eec59922cd376e1a8839903bd344600f8d1103bd37468e28f329b8b292c7ac4db782520b7a6d9c93b036e57da6cdc6fb1f4925ce005963312e5362e0da81af03bd35c63948fa89a6f15a49534d3386262bc47f64c5b98b63912629d3071e3d2e564d792cb13bd1da608d87688903328478f42d785ae2e54261848080fb01f478d42df85be296a2e9c5d318a534767288f7f06523ce268cc00104a24c1a688c36b03220342227c5fb089d33f673f84b31d090416285810499e32ea433186bd823e046c35e830e991b323478f8e7b067a40d25f6cb4317da29742e88b4a97db17545f64cdd8bf61152667c337064a40625a3cf21260e40da16fcb4105be2c02511c9e5168e04a45114cbf9e3e39ec19290168bf717ec7a34bc792a22f1a65dc21725ae25ca652c40728e211520b7c12902dd3236a148e4506663a3262dc33b1e5d275e38f90168ce719cc4d791c314f906fe0df8f2092070464481457d86f2275a208c4110af9174e2ea85d3177d314e2e98a7a983311bca4094e697eb0fac92e4be5a6ea2c6a5e3c8490e612aa65548a1c976329ecab08bbe96f746cc96b4b5b8312110a58dcc572bfa1962169d25705a516362c68a6e957b49ec24245d38ba6173c53e4aa993e20b7c4fe4a698cd63c72528c72906d5292e5258337063e3a72525d07d064a3afa524c00127f928fe0008fce857f12f415f43778e6a0dda41fc001107d28f60008fd494731844aa642ed80020bb23efc26907190b8e29787de80cf0b8c033466b806a488200ac66b002928c662992a493df00047e54641800219024f5c93f24ed273649f89cc85df000417741db8002076a4d5c21113dd0dde1bb95fe93131cec9f0417d83f605f2150c2a12119252e2978cf0926f1334a2d49319cf6409c78f921d206924a619b83391d6523ce07381de854b063415248df9cfe3c8c192901a91af589c5394873a09e3c8c19e8e7e8907260416e8b128017120c00541a383c6068a402c17927511f2e4028bbc8d4f0de44f142a3854636cc12e8f5885132cac3e58bf6804b0d9cab7918c8017002c1448025071a252a350c9d30252284a2e5c8730c2d120625b92cd2241002e24080250d4e040446b800b015e080c05a918d07d61a842e5835d1c1a191c32488de91af009414486a72826002c0578203016a46341f58e0d06d2047c922822b11e6235c15b48f3823e0e8460c844291af1a9c00580b5004a02bc101918d07d638341cc88d691cf005c11948dfac2e1cc2402cb3f078a286a353c38d051312040128289100a1a9c1328df68d4f0094402800b016a02bc353893b231a504c1b582271b7a236646c9244900b0094144800b016a02dc8bd8101015e1a9c49d918d07d613dc46f85e10bc60adc4738aff24ca006470692fb1009239e2718123134a491246fc28922f61d46080826e8d4f0a240058101056a009427b86a7279207fc1138265248a531449a87508d4f009414484f70d5a04041f5820322f609bc2f186a70e8222a4949864708cd1a9e005802509ee057405b83eb0d4e0f6246dcb4913ba2ef450d8bb103462eea46cc4f7142a2bfa46bd2f509ed0a26080828890d755bc94745cb801602d4057918d07d626941b19245023e3832144c2f9004a002c27b91d7279e089c922830509024bd2063cb37266a2c02012c387004a0a24005810124a609ac10881dd0e8212046de84f70f8602d405b82f90dbe08e40638637020603ec69582752526178c32384670be2172cab194bf0b2a185c43b87a9004e564c75247c3881209d22e5cb8b13a62e3c3ed8b688a1f00649324289a4a6009414484f7001602bc05a838702020be48c78409016e178c2f0826b19fa1204324864701f638346de916f0b0a49dc11b80190b9646cc14592fb032e16cc28745cb8bc2178c17c864704d636f42048cfd09ee463c324916f0b0a518c2e5922f032a0f622e5ca170b961812381d0bb218610cc70144a1a24e44f42198e3c851300941c3958c81fb0a241d840259146040407e955d23a600943819263001602d405780b70e820e1c07d84a125a6231c8f8872d183a518c1d98a7913e229f4a208a768e07002c05b874107da4b5495e9297056a040c32f85bb2a8e4a4400c859d0e064fd207ec0250e820e1c951864b10d6504ca628f990202215c46f93b30206002c05a80af016e03f427b83cf231e1f0c8d584e30032143c9fa47c389ee13e427784cd23e5009645180250f864a5c32f80190b7624c400592d5056a4af431483ed016e171c1c386490bd6376c2ce83171686236446b88c891b32fd4508954b0d3e2ca246bcf43204a093c6fe47c391461f0a1d7c45b21950a9649d82a5075d12862db85b909f213dc8c784ef09424c323e1c00b0f86009405b85c714fe29e43dd89af14fa29a434f8d5a8f87009493183870202)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6dc78b499d933a25d29dccbb7291612ba70cd21113b9114628484509bf3420c8e54df59bf2117c6fa4d4b9c42352c70c53b588be116c76e491d923a3c8c2c7904aa75f000456b538d863e39e29c2c217276a32ca534c2212705230e2088a68906b20d4461534ba2f61042908c1ed24213c8643a9314999f39f46678f208a9f153c9f3501f9d0e407c194906aa6574cac824534580022b32534ca691e4639fca53901a94d332845348f2ea6573284794531fa42a1442832c4bf09664192592d04f1cfe406c5928f2294d332845348e4497c314f42a0854317c14c6e16e8b20a62b00fc0a25075a15e3d2418f9074933f26ac11b42a5803e0a9414e46ef8e6a1bba4b8cc4712e1146e28d899b0a46267a986c52d0a722822980c13b0e112676a078a5a8a3714b428d899c96ab418425c906a8a5314a45aa853316c914a6294852d16b1229e16288a6a5ff365c75f82571c954bee16a9449263528ce5168a32a5eb1d740038078a57b0c1495e4fa7821e472217fc24505fd2e7e7d388cc83ab07545cf4247848e529293bd3bd0525320674d927697e714bc5f942d3927e0b4a1dac3b519010b262fe82c8a5d302a49e152e5840651624a0c013001625021cec5b907394b6e33194169a7f07fc69f430186520c0250bc729142d1dde2fe877685ff18ec17f4fd98dfa3f6296ac527270902ee0ff80ba9dd300fc7744b9f83922e7a8d0c0a12695461e1498daf062d2e061499187062d0ed61da83c317013e7609e813b005123b64768ad49e9f085c1678cb29cbb39747ce4f4380022ab2724d62d26c10b26164957497e308849e7422ba77208ac394886a92530b844bf47098422077438448d5aa361fba185cb0123422cfa149c30b11aa24a41498e4a92530cbc1968e5a86170c2c4948f4f06763922233c71b08cd28d651a852517e13b0e408928b049137de6fb8f42945f14bc28d8a2e91ab0cc419583331d85104e46a8412a59b1cec31e430d8ed20c325f9c53917e54b2e75e8f57067a440a503c51b0a5e281a963d6551ddd4b066c88e89086a3a0295ed1770051138634e815128de138272ece5d067a3bda4c6c98d2c414ae60168b24a54f4b045e0529d84464a0a5a7cb4f070d49c62679270a53706cc0d68d56a52f15643a35295905211ea947c0112b894a2694c84f4820b139c272810487370d4c1cd8730a5033ad419e90ea8a9f0fa41864285850a153a93bc01328f24b1a82bd0572a5e37ba40bc3e9102d4976137838ca4af309427b5249939a51b2210c42109ed1a163428232a47b49244c849cda4f6273291ad52101c203942145221a9ee419a4e6c9cd1b7a15a495c521d942614945c4520389e24e327e7c1b11f9d2fce2928bf2a3d758b432c51df98ae11ea2a7d0c50599079e0f385568a97152c2a751d3a39e13628e2d047209e12d482451c3a706259424442e994de0ba44c051bfa4f6315c8b651bda9da12dca7e51bb806200d46c751a19c2e2d028bac0b1017200a26a7c34f1a9d0c861908ccf1e391d560818754822b445c78b8113022a383289ec357070d43d62088b3497ff4aa41aa88f285d30ba45c649cda4f636f44e69501059928465ff8c3a84f3195c13c838690fb43148d643bf9e52419c12b8de8874b0d441a983a503ae077a0b8c3bf02e228421dfc3bf142118d631a873081bf037c9a2481990fa2062877c33706723b42871c00f288542e60f490b88c6b26ac31a50d98b5a2fea1d2c1df074a37f2866d18d06d52a0e00c8c4093cb4f6454f499393ca2a0c0368992a197062c2884f8582423e1285ec3e72c11395e72b833b1f1d119e39187290e56119a35ec6bd062117fe2ff9222a1032c04590837d13852dae20088d686e32ce45b5837117453cce04d847a9d233ccc8574d5f8e7a539439e86b491ab235419a831d1d212356761831b210118166af860511a942c626a943ea11b11dc5844d9b9b364b4a828d0491bd210cc828508788fa109a83ecf970046410a81ed23713dd3a762a281df1612037c0144bdb80022b2247cc7410c25028e0518bda91ab357c74e47eb822e3fb2396c427085215cc3f54273a07a09cc339872c90af0da4451472da07a1cb4005885711a611f41d79223245e15cc2ff84270856138ca5c8e9a90af40f4139885714dd234e47c88d311a941ee92993cf09e9417694991f2a08313948dd503d84d619cc396826b08fa557481cd223075d40ae00089b8a03319cc1d7500f80163fbea6d864a9fd353ac520496f818202fc00b896e8bb7176c86e86eb21a93f56820903f0dce40ea7e5c5fb243530960ad8c2497cb138c501472da9621cb2055c0ab17c91cb6005872d04d629bc4ac89af14fa44cc53c4c2581c630927a5cd1116693a3e8078ea51fde3aca1edd44b07b65252030c52d00c123e685e88f91bfd345e7a590d887ab1b441ea432386460cec74743af9f96345c22f83ae9f9f04ec0d5854500513f2e85f90d508b2433222bc6030156115c2334fa98d0e1a242c24f5991de02f2241c48314dd3d1e03789ae98a7314c8134f399c120cf46ca4f37851a02f2799d0ad08be42ca302c28b0b090a36050828d0c093c6e31480149e1b003421640438b3e010a781d45104151a1600c86849df3537c5264e1388b241721b4cdbd06d137de98390ac9b53002c24344a78b72526a158d1751bee384c8204105820a) (q (ReplayFast.packedGroup 6 0x2a625ecc0fb03aa38325ccc3eb11450a062fb828096d728a4a484b65a43a2bd2351cacb15922a943518aba843b16c410e4397a85e0e5a5b0c64715292d460058958960f002ca6d4ac18b7255fa55ccd7b175529569448084946b00bc7ff430386520c0a519cb6b090528beafc9112945b074c9e94a0b87ca2da24fdc1e5034113ae30a84ea93e73a8c77c463586aa0d5c0ef92e90c69252e9ea8755a69e4132385d04f1bde10dc837446b89a6050a1b9c46b167d08b6116904c80eb1cc41ab807481870dcc49d80c3007e03ec081811503aa077c0568dcc86e7030c103c1b70229030e14780c300161c2c383961904ca03ec08183730e8e12149c18f3d13de0e1c62483a5042e081a1b9c10301f6030c0058a530e165864147826508fe0e1c3aa894b246e0dcc4b2872519da38924a5c00b2c320e1c08180fb0e0e54344f78a3718924a5c1d24755820603eca4a8dfd13de3122385c0c304ca1c2c05a80af0eaa13e2385c10301f6030c147800b056e02d40578a532c3224ec132847f070e4634706870b102e0e8492293c91dae269249ad20309e91c2e2218dfd14a225921d5c00115a50a3e061828f04ca0eac00584f72c321c2c1c343ab83e611fc1ce840900162bf4b0c8a53070e488c4d283ab09ea1c2e0ae870a875707cc27883ab0e86524c8f880fb27150eae1eb83df0e1e136405980ad130a335c8c6811d27b60364aba83aa851f030c005961915fa099405780b5070e463414784f70e174f244e78e0c851f02bc05a800b15fa0e1c8c68265056a543405b847f126a0f643a181f3001603ec147870a926b11fc0f980af016a463415a826527b624d492280d5134a376c9e48ed690ef1c54aaa4755801612142048afd09ee03ec3aa45058a0a10aa414ca55232d1c369408f508c1715a42b68d3c8a3f0104959930f2af215a4278949a89d718445e0446b83d62712185c34f0d79081e5528ad50c3a2b6430682070615118623584f119c10dce1a8926b03bd0c1e27891ec851f0d443b48d33060e0a3a185cd6d15a5081e3868ad2831f2ae46d540c3831e0c2c081826f03fe0e1c57982271c1a23bc1b9826f22f611fc6de82390016030c0158041146a4d2c9ca8de5155a2d2c30893d4831f02d405b829f04de0c2c23f810301f607fc1c38af3044e38349228295031e041c08e826f08fe36f41c38af306ae13bc47a834522f608e400584f509b20ffc2758b4308c2540c28f860b1052081c019802f1b45081e103845d0f3e425c9a99152905311747bd460ba14e3e3471f8b9922cd11865838b5114162d8406984608a3f458c8508e391dd63e1c01687ac89d709bc8bd80e917d24d2c517802f005a347472a845d1cb10c2e28f84eb020609bc005838722f63a5457988f51ba200044f78e0d0c1606245a4830b0c222d0228fc4eb056e040c13781ff00160e1c57988f5044e0d5c7069245102e110c41486010e621c1c3a344eb820603ec13781ff0a3e21dc02f89a91fd613ac271867522f213e243bc51f10ed236647192d690ef09bc1c3917b15e627cc5198b648a3f0ecc08180fb04de0db4005829f016e02d405782b5090a49ec46c924913523f9c1218af309b604749c3881707b213e436f84b109b24acc2c3894b0016147c4fd8ac100fa28b45608be917b24b1c68485f70c2e21dc3d48d772731236613781ff070e089c46c4e9584de45ec624cdd115592fbe31d82ee97b33e248b291591c7631248514a3581d200045178f42946700047a193e3158218ec3be4a2f97d22b0474a9339264e2f624a5d34b16862cd44a585cf168128b651685cf145e28d2516ca33145a2fba9ffc63b1c711d566128754a72713642719392a7fb00044fc52578016495c24253f59bfa0daa83bc4e720ed4f9e37593ff20e146ae83486e920d528168d58e7e843b0aec026821c8a3f002c59a8b8b0d42274c5c48a13171a147c50253e380162b522e9cb4d0c1a2d2a2e8c5d10ba629ba1dfc3bf29da4caa6a4cd4916694e96b0c943ea4734124891863b2249115623880a908aa075a053c0a703ae18049d25141a25a390421991409a134f8431d8d08a39b173c35d4bed991a2fb265dc00b19750f761ee8274874f075c1d383da8efb1df48558f91064a3bd28a8d15124712cc659891cc9fcf07fc02f802894873f9c7a482a921a918d62fd86348a1b02a422943d58dfe0f5438344558a1a115251dca4323f228ea491c569124549ae05383a124d637f29b4c46709dd4c369a096370e0d35266a48a12a47f1c849b451ab9d1210dc6c84835854e0acc7fb406780ce20d2379c6f31ea145a68d58de494134c3450450f5a97e4324861c6e70e05314e1578c529e7b09bc9c194aa929710444a54ed793524bdc1374835906a2ab26e2c44b0b09292e5258f3d1b89235646a88aa940726a416a8ed7140534562cb8d1491fb048447e46a38d462b3a5b2cde521e923f6054850911f90e5e4d48270862b0e5c18a9540941b434c701843521852826506852f16c9281e5038a0892972cfc58089ff12962d022e8c2390ba617426eec20d22d23772504ca090a4a2d7a5fbd23f17ed21b61f5886c97df14945f753e19f123bb419290a29c3338640f4898aa7b3413483890210cd63a2a9ead04d19423cb254dca970c1a2a6a4afc95d0c1a257a9e9c1d9024a037a9e6c28b056d4f0e35487eaa77b) (ReplayFast.packedGroup 6 0x34721b8d203236a0b5c28f8371075d147e0ae893485570aac46044719f32498c3254425814a002c21288cd23fa11c427a887528360b54009847d0e86248c2a4842b24464f448948aff070e08dc1394471814a11c423e84cd231648bc005842510ea506c16a83db287a2ccc28f83871545147e052847d028a13348c5922f0d12002c009885907b61d0c6b887310df603144688229261911c6052800b0d12004c42c8743283658ec1c682732522192a212c2d5028a156c3a183d31a0606e49a080a7814e0ada16ac0a50016004c0a2855b0e860b541e980b9254606e438386130b3a4b4c7ca85bb030a22fa16ac145014a002c43a86290e860fb416a865d283611f41ed80130c6e1b7c1ac88cd08e208e4518842507c23b5432594c103a643142db85e3287e53cc0158585096213342f892150d16000428f8cd9208a117c82d451f9fae147c9ea468bab6612b4556851fab6613b419293e12132116493e44ad8b2a3c0a238c2d5014a18a41ed87430c961674aae92912a9d10961f0862907da19748dc864b16c213c42e443db8e860e9e368959085ab029400587430e0e1bfc1e886cb05aa0d6643a831285ab1c1c1e880a507da4a1c45486a30e861bfc518862906b20e9c16a838d03a6170413943a78e0e0f4405283ed250e22a435187430dfe28c431491ad0c960764742838d06cd0d6638383d1014a0fb494388a90d461d0c37f8a310c520b3c325828f8b3e4a42068c405080e15a478640a5851e11fc00981450ab61d0c28f83db166602944d383d31a0602e40dc87052342074c0c386cd08f610942118fa909e90296147851f08fe05142ad8743014a583c0dc934124f246840e983a708f603442788a0306b103460529279051e05143a1855b03724d041d3927b051e11fc43a8145014a583c3a187050d9612b48d0851f028a156c0dc8189051e11fc068435989da2304ad982ab066e1af2068ccb31d06367c8de8b78814b0a3c23f887507b6147c009814507a206bc06885c11fb2029410b847108ea18ac31793d11f5244a46f28b3509ea216c57f8978814b0a3c1ed847f1fb206bc2e0887507a2034437d88cd0a3e05142ad87430e621a2c41a88c309621334344918b130e33840528d8b02be0d841ac826d0f9a58d43398de518a5261e009916d196650f46f28d710eea2cd44bcc387197d230e1ed86fb0e861cc427a88358e86156c14781af07b61bec345847f0026147c27884e515fe15248c5838724a6486c1d7468b89d2261a1edc28f0a3e11fc0a287430e0e524c94386ff07660f4c1e88b3307b61b3c365887524063fb48da82d7174225e228fc47f0e8620d4a0d930f00820f4ca4992870dfe13c48f880bf119a1c9c4148fcb1e650a3e0a2855b0e860a3c41a83d307a2230ca4986ff0e4e1b3436586a32566102402081af0a3e12242b88e0d0b8203ec05691ad1bfa463434583dd1146249c1578a3a92c3167c94548c3a8360a3a41ad41b0e0d1a8e1e994948a9315cc2b5935b286513b677093b51d961174763449fa72a230a155d5b3106a0aac15382b308b2401a147c489028a156c14781b90312074c3a1934124f2234405b8101074e46b424f84ed1b7a52741b389ef0d4605142ad81b903a649e491f874309e204144b044ed93de09242a4449f828a156c0dc87430e0a1b2c0e99341247e2344276849f070d13b60a2855b0372061449d89850202074c6de82c9870e15dc1c6428f89120b240a281af166638340808387071a0a3c1aa8fd904dd0b2616481af1666170427684891c1a02cc056858d15621dd2276c1af1666170416484ed102209d453744ed8e862c22164c3d107a605142ad8743160a06bc59984ed059217044698b099fb24a1c5a945c18ab600e40809498859336f41b48b09055a15142ba85bd0b8216e40ec80fb01360b2421491e5061e09c4271803925f513b62f684ed11a636f4b1a937c96a71bfc3678fcb075d2c165828488966705140e74b05a4a619cc1f581af016604040568e0d15630be48c64979882249ec5588979160a2d4c5ab8e271665342683b81de99c31d0c62b921f134e0f4492f4145828a1d0c0db8e0123412d568e2906516a92abe0db8706828b2abc3e480b1035600fc0a283d30ab61d0c681923f0e0e1c149a084d512462a5432e86d11ad200946848ce125524bca684caaf07a61c1c26a80b719db4a3ca654ce184e2228c1d74c4984da58ea0a2c3d30ab61d0c05b803f1a0648fc383870509aa4d6c54a86d10bae05149cf8d21056e0e3460e82c504dd2abe5578c49036e24ec01f80ad070e0fac8c68bd8989306dc38384d51e412cb613a8a5c955f06dc3e487430e0e1c1493c923f09aa1b443f584f523ae2a8e92983ae950724ec59649619276156c9a0923f165a13ba1cfc36915fd0b261cf82c90e61249e11c963b10211af65a189b7156e2abc55185df12c11ae60ca8dab1076077a345c10101861ae470643a5874a1af22c5c56d0ad22a0c61445538b3a1cc4949868a8a8f4834a0393a089bf0fd4493449f9f3e4fd2242cda9090901a60a8843b0e7207ac2ab884f1066504444c877b09be1a745f494e91a72151ca46855311e201a42c59229021e127a21dc06d06fe10ea3fac653021a1fd25f4c1511e11177e064861d05c2177a236c0cb23c611b43b04a9d80fe58ea54cca990e7e2a7254cca970e76))) (q (ReplayFast.packedGroup 6 0x4e6c26983af0556549a397c03f017d1cae0fe8c728e4f3f549f391aa8e43117c709468ba5663792316c62d0d15086650e924f12a505063e4920728721c843e4821902820fa41f5803f24ee241c3d28861267e494c6808ceb19ea57e467b4721836e0504393872f0e421cac9bb4231836e0ada0a0c14107d625cc451814117fa08c467c8c6b03ba304c65c88c3234925ce0a0963a84630504393872107da58ec8ce82310bd905060ee8211287225e44b984d5287216740ee82110e5600fc135814114aa13e403e945a92f304041354973a87225ca0a0c03f110a05024b9c83703b925be387932d25b9176e2ed90b5215e1b9c85946c789a64d7a17ec6c705fa4dba4b0c0b5219924968fe80531891243e514859d0cc248ca1decda7119e3b621dac3b5168a1b7c94f83bd165d2296061838c8ee3030c13a43a58cce0e92359c71b06a6153a2e2d2eb1149126e3289422857f178413a4147828e3c4a11dc4c52495051e0058cab04763e4c0a38ff3057e1dc46eb802f121e126c3599005086a3fec49285c500be24bc80480c3188208d48018fdb068a2c423b8c2bf047649d47c9449b80c60afc0a38ff31956126ca0d80c2893708ec7c9896f057e051c7f9823b1f26002c074804b09361ace132896089371dc480242bf857e401411d8f930b76051c7f9859f0016179215fc9731ce23f948c987a510c2051c7f982bf096213448048c030ca2132c80142bf857e40240a3945d1fe50afe4b98e711fca08ec7c980e9057e25e46eb42bf8d66163c1988e43057e126c7fd4979828e4d7c7f9497392e604046eb4973828e3fcc11d8f9301d2018c7e88001233a401413a933912df3c447fd49438002093c5ae490f849e3f423adc15d249104e612983310271051e11d8f9303fe002c65581011bae03ec0818fd10002093c0a38433086e3fec80285c500be26a4924892f289e567c8eb90031fca38343b49245059639c4198816709763e9a0a3c1011bae3f441278001020603ec2cd823b1f2607fc0748cab16ba4c1c022804b09623fec3ad8e711a4226140a3475b8976126a11dc1010422375c017823f0476243c804941b1fe61d6c024800b01d201dc21984371ff6401449ac5b92c0d08ee6eb823b124a24d4017804901d208fc03b875b8eb61e840ed8fd0924b002c4a190050b3a17942dc8ffb086624d211dc00b1956030c49290091bae08444b7843704763fca4b7cdd7009203a43b8c77115cd250e21b8935a8363fca1c4c041186108ee7c98fd1047600042cc866f1956375c017890f0416030c3cf9199081240141c48c3a924b17b4802477180023f42340c651021e1dc44308efb026a1a0439a81671249243e0748fe5126a1e9c3ae83330b323e4c9f7923b1ce2243c80284370f923fca487cfe501d224d43d3875d1f260ccc2cc923b27de39c4005879f0f8e018c8ce8ff308663fec7e8826b125a32ec93782b72006570c4878fda926b1664017833304a60832499c02d067a158612b9354893724bc801423d847a511a03dd02300f63e847a08001047642ac2ca849b0f3e076cac9908b0f923a8224dc561213624cc7a090ab0b2a01ec7d0823b00021edc8cc881d18ee4254ace946108de422c7ef80370bee09fc0028009245e2fec27d872d0ac6136c24d84e3213d24ce03d8fa105763f7c15c8561213602ac15a9360918716b40ed87a10e9a1e7c8cc859b0476000421b8d8729ba22ea2aec2210ee901ee46190a9204601ec31d90aa80f742ac4998f41118642a481180010aba425446a8dfb007a014caf3807a8abb24ccace855d213524ce7a09023118642a4128858f0002422c01387a10e9a116c74b909b2c3e425203dc07b1bf6242602987ec80f7230c854807b1212426c2b0d0ab0abb1174852407b99d2018c49988c304ea030c1b68f412152408c0009339212a36f46bb87a10e9a1e9c3ae802f04a201ec8558c010c7615842d489970aba12b4656847d132924ce7a088c32152408c0009339212a35dc3d187c504a24f1c15c8bef2155248e133963a918742ac46184092115242621b84352116567484a48d58b1e095c6bb84351265233e2c78257086a012c51a48c388be42920eac915009e00340ea81b11aad22fe0da908d1b1520d637691268f8325cc9fc43c593e20f1452d46bd8e823db20abd1cf15fe055a0dfc1bf2712316a1b8d06d1bda235482a4291816e0dc403e8291091d128e26a94ca86470c8c2518eb28d474f3c9e386f48d171b3497e45c192764ca21b8d2170b4213441b84549866e472a28fc07d09f11106aa99588884b03cc4848e18852f02dc14b83db80fa123a1b8c0b9233508c61f59439046209ca1acc41f009601346e442d9a1de1c3216ac049047e28d214bc3d30e82184c383859d25220a5ca0d838d04e50a5ea2987df05230f4c93c874107a60a44309864a814b002c052429190c6002c1e987070b3a0296948808b04e501f603e838d014a10943a186ff0016004c95241459286377a03ec55b028a029400583db084a1c1c1e987430dfe1b2c1ac887508fa1c9c94386cf1f96524c16a88cd035e17048f281d9055a0dc49878409008213c416c896f06ca084403e885b23f2420459b87c108822cf203ec7430dfe0a5c367807d23f22ab44678d17086a3f8c9b190c680fb01f45538adb05222b7203eca43166a38a403e845d0552) (q (ReplayFast.packedGroup 6 0xcc662943525ea1e9a40ac33104a650d23dcc0bd23de030220ad57d0b2a07dc40a845b08ba17d41f99123008222c498787c90962132c26887b91dd6455c8b1803310f61e3c328879f088e1e6c40e8749092e011426d8415105244e2418c101106122c60009066841350d40038208914f043432989ec902b20548d3483183aa4e7a40ac8150f923b7a40acf7b261e506c8a984cb22964514373878f0a4a35823c7c33d0b22194425e8c21212103fe0a080fe8e57050477446f787ea1caa0eac14103a91b660a08f0a8d671d0c8f841918e521aca07ec19101f911469088e18815302a422846c980ae229a361c1b102823b2213cd47f04f1184e36c898c8c0b0fac5ff44579e6e0302100c20108ad17762ce92da88cb08e476143ad807e3f3a1bcd04124d10c8637e8d9a85e705041d641a186f220c208ac141022905ee1d9832081a7034c5c482f300d2274c5898001159202dc50981e302f6487459a86a103421e1c409933708fe2e0a069c06905e6034c0008ac91c0202dc59a86a113a6284c0f180b500162e345c88f4b0c1a11945bb95fd1b5e3b02241c6a116690bce0008069159202dc50989d317162cd429788bd171d034e0008069159202dc1d9806913a6002c5c680011592284c0f182f317220f3c59a8b7702f2120c9d48787244a21349218b8b0e86204c509817900d2274c0f18b1307ce002c990847f1706150c0698605266a1e0c367843f02a214546328b8709ca05340eb44839426000456482f317220f3c5bb8179090614bc5c5448380d22cd435089d31426078c58983e708fe14d45c18b850a86034c278885b0d922e1a179ca130a7201a40058b8d0dbe284c1d9860d166a1a8417993eb0ded0bce458878f034d0b0e1e7861280d32e3c7ee84832c4a2c4c1f3801300d22e2c3a2872f08fa171c2f185e11706150c30f82f3142601f45c893eb0e6a0b0c5c486c30a46359457a86970d522dda179cb351fba01a45c587450906589439785e10bc6171c5c7898117b6004c0cc81e50bba2e4494991f30c260bcc1d988150d42067a40ac66f0f16226442d86ba8c0b2d945c445dd9fba01a45c5847d17062c4c1618815171101a65c7898117b63f742a681ed0bba284c4cb8b9100d22da44b48b348bbb2cd42978b8f117a274a179c17502f22ddc1e7860485872c4c1f389811222243459a86df1fba2e3c9f582c3031607c423e8b830c3e274c42d8065170e13c43478b850a6604bc6bf90d7009a0e1c87185d702ba23ca161ca130a721b7c59a8d11171e216c35081a70f161e3c44c88b105e509de1e78e0080d31b7c9b382c3076609dc59a8069244d0b0e5ed82c30d8a2ddc1e6827700d22cd2161cb8b130207b4296938e80d345f45ed801300d202e495e42778dbe2e3c7ee84832c4a004c59a898117164fac0f6885b04ee489c4158b870d5a192c2f185e10d5109de4c08b8b03da1b7c5c7852b170a09dc28e842e84ef26045c581ed171e1cd40c5882b170e1274474851111e210fc2378715272e2e0a034c4831fba1c6c3a294ad06da2e2c7ee8b8f13a61d143a0871d0e322e447e48a13079a4f0413b864900d2120c1e6917d22ee06249b2801313a638bc5b483050172037c014822704de015423d88e9243501a60058483047218dc42d89d31c5e562442587bd102626045c18b91162601a416185dd25f1265e14b82998e82403a051c0a305312656a62800b00261d0437f868705ed261e01f81b71eb125e684384f2860f0c1c66b48b383c607944a34767870e23d41c6438381860e0a28cc8b3248114062e89030878b0f1453f4425a95209d2169c0d905a5107606c89ea85ab2e3c39e8b8a849707b49818424809b013420e8ed080ef4864957404d8812013463180771b4e3bd408092b3091e15ac2ad8eef23fa51ec6ab918108ba3b8a03bce8d1de63bd431d80011cb6235476c8ef500ee587c1258ee2809b396c20e8ed105aa3b8c2048e8d000201346d386371de62354ace8ed8883b3bd422f8eee809b013420e8ed0809b50942b58ef5007a013400587ed002e3a6c777845d1dc64604a628ca4883b002c1ff841d2bea3b6220ece5b1da2013477986371d1a00dc2c7800104a235cc9988e96877b095c025802f146a082c5ae8c3511aa07a43cf873b185a56621bac2392c75013602694531da1013602681012c7608e413382691cb63a347338eb303b61e7c8cc83751db231dc01182b9068a2ae2026c101191219243238e8d1dea514c76883751db2399cb1d85b1009a0004631823904d217842f18e5b1d66009c22d879f1dc646640118cdf068e39dc03d866724fd0dd677a8d2708b63b8a10fc039273501de72d8e670ece087c03b8ed12b3a3b8c16acef504971174777421f849616b4024802f1ae61e7c8cc821f0f4e1d743a580631db20ef421a8c3511aa107499c8375217101de12585ad009200bc6b9879f2332087c3d0874d0f4e1d742c784370a0201dcb0d82d50e7614624b9c31900f51d9e0008e8c8e5f1d143b343b589aa13e40a1807d0d1d0b460ec83671e610aae0a0872f013a026c00b84d509a60aac168855b161a027c0a09515013a23bc1a883a9007e4e6c060807d076a2302168c2ab0e5e13dc06081410362305c47742abaa2a0aaa15fd2a105a20afc11b4907a24a38ec219913a91873ff46ec84331fe90aae397809f007e) (ReplayFast.packedGroup 6 0xf20b5c06f0e924c2c0b54a3994722d9c55b4bd9aad23daa288c51108e64c7a283c4732766141c2448a430e622f448ec82210b910fb68b683ec97a31d143254bc783ca4b525dbc679025201325d0c5c707d52e7e21f870e973338ec9ff8de8889f1cc4367844e96f31cdc9f94b65807e28c250cd22328ba13b2402c00b0202030c2f6460f876e2012303c0010c1e28622b3c6070acd2d863a08a9496af0c9492640c58452089c062807496a72fd42a74b3390f2377248ccc69123201344ebc32500f524661938918872705e41c9420d9bbe3c7c81a802f0b324d54106902d0f4a483443089d68be7377c81884352051008601085f2807b008401e438380420e0a1f2c02107c9261e0108986857f008415f477180421dc2452c02111492cc6010929a917f008445f4b2780422f622a9c0210aa5020e01080828d73008435c4a8380422a0a061c0210185081e0108206874b00841d24635804218d2588c0211bb501d6010807487bb00841ee430d80420c321cdc02107352c3601093c2961300849dc410580420412583c0211eb11a160108684875b00841d6437980420de23f5c0210fd52c160108fca952b008454a432180420c8257ac0211d390806010820095e300847294add804249a256dc0211bf9129e01084a69573008466e476980421da2558c0211b152a9e0108bc68bf700842fd444f8042113a3bbc0210eed01ae010806a873b00841ce42ad80420ab2551c0211fb10bee01082fa951300847f84675804219d2530c0211c1908be010822e94ab00849544a4f80422e7a526c0211a7d15160108544948f00848f34a4580422f42521c02123c928ee01091b4946300848d74a03804245ba4f6c0211fd923be01088ee8ccb0084332465d804219724f5c0211f5925760108f70928700849c3493980423e92254c0210951199e0108666823b008408e491b8042374a459c0211aad22a601088a890ef0084915485f804234aa398c0210e61077e01081de905b008487648038042342226ed2c5081e1374401482980da274a3f2ca47149a29144168a4e8f9b008457886648f8304c43ccc67b00991e26199804c877b4b047228e811d1236440e783bc8e9f0764900474983d24c622ebc0210bae039c8d7472d8ad640f207fc0ff2c751c5e65a85cf10ed0a1600782848def163c86c46d5879a1a0614182b68cd734dcb03465994d21212142c01f0509005694e80148c73173c220416da82600843a0816d0c9518863a08fee83af00849d9846f0bf212142ff82ad09d215640eb45f988de1cb21f6c65925290fae11c963b0f990aa61548ebf07d20fb2154cebd1c9617e46cb802f0b8e4bfc76083e91d6a0aa46b9879f0e964acc2b5845d1d72567491194d71d6d0aa672583e91d6a0fac760829f0552527c73645f980423b041f48eb5284a3af422e8eb90ad6171c01e42a59276161414e86d50549171611092528a3309cc48543eb9cfa04046cb8e4b01d200bc760859507d63adc025932712863afc21983ed88123ad21f5cec107d23ad4ace8eb908ba3af21f4cec108be3af2051c02101450ea606c8283059a02d493642f3897a304213dc37d0e9d090614183a903a6171210ac02100823d620eed1ef0611073e2ca858f20d905fe583848e813317e404c41418b320cf44144021839e07741088021287209aca29826c819b22cc8bf89a08043033401083ed05e6242a066d63b180e0fb40ee821100421f0406980cd0962073c1f483eb001602dc9598a6d1552050402080af081215ac2d08179053a518c1d984cb26124b2423f838b173211845068cf519f231ac6098c451a0214e449940cda61e073a010c02119a6073c20580cd285632e40ee821124b903360108cd30712073a010c141187a00842618cca8043050461e81dd18ce00846668241067a00cc43c879f0f8e03346639455196e491c1818653021a073c26587a510c21ea42d6859903f20fb438f86df12362c9c3cc821504f63272066c1dd18ce00846668241028230f419e803310f21e9c3b9879f103a194425e9355262e47442938cca8043319c0a08c3d067a1664019942b197207742e3862128e63314607879f0f4a466440e8861004232dca2a8cc70ca2043c25e93550936125ca1a87350d021464011402198ce050461e8621198a1e9443087a70ee61e7c40e87c723320774a158cb928e6303c02485c7067a16640198bf9021a194c9238021198e12f49aa86f7262e50b48e8849b286a1cd40bf868103c61e240668c76804300840e74621839e514c60341cf8282073a2f9c1d303162eda1f9c4e319210f9632486471fe10e561f28c5e857b2d444ae42458c762a1a067c5910ca600b449c823b23ee1b9437087ef019e1fc204cc3f301324dea0fec04b0b62091466f41c79bea37ca067c66b10be078c3e3830302f2491c329810d03fa131401a83ef019e0e542fb879b038e1e242d390b6838f011c0488748819f1a7c1f2814f021a07f401a83ef0fca1f9c3f187d71132071c38b93911baa033c2d386390be60af431049e593ca2a224d3c10f1661265e53090fc8f131e244508dd4931b2c8c53f82dd132124e668a890091e71bac77645cb8b22172c34148e987e224e20f3c85303cd0b0630e82c0811b0fac35688a8807b486c9af84cb007a0404af6918129725314042808d091d22c6001820e9053)))) (q (q (ReplayFast.packedGroup 6 0x3de07b84a3094a10643a585ab10ce10cc6308c01187d129601f935d19c5128e01e8d7519c616749dd40f7984e3164080928f0945000e00187ef0e962074ad38428800700f429f854101ee569c24a84930006041c2af864d080610c421984a5180a42c461544a5894a128e251803c81ef207c3fd80f708532fd447e803d085214eca64810118721354676453b98ba326425ac10123a910a620c8c05076a00f207bc81f0ff623f420c88270f5200f407b84291856302c2ce92912a7a30bc11c8c150b26511c604442981ee207c3fd88fd104e1ea40808429193254fc6438cfb2c76166c11c9446885323f44918c9b08be00f420c88fd184e532464b4417886236121fbc5430a7e150429e8beb08fa2f7a1e4c5fb08a5097e25b95a68223196c08883f684b3506c01e40f78862105ca44403d81ee301c07b840911aa150498784cb007a096412f8d6b1ade359c63f845d2b76354c412879e84bf2354ad888270f520f2412f95eb1ae90f2646a8c8b2b76361212fc8d50ca203dc29f8541079211746438c790ffa567463a4259807a03dc98784cb04b2102446a853f0a82318462e8c5518b2194422e87fd18a25674626403d81ee4c3c265825911aa14fc29e803d180a318462a8c59020256c4373845d104210a4628403d81ee4c3c12f8101007a03dc98784cb11aa14fc29e8c7f1916320cad886e708ba208463c8429908657b40cc853a807b040407b930f099623542148d6f007a359a214c33d006615140cc947a807b03dc98784cb256615ac20488d508ba0f2401e8d52879314fc3c7425f81ee235429f8c23181e30ba12cc7c901ed08f62a185412b0903de46a825901ee08f4258825f1a6a34a426184b51896349463883c90f3e47eca9d8d0487931d2c1e4845d1a3d0f2608c803f273624845fe87091a3623f4649425f847a12c407b88d5097e12e45fc8d791ace320c12f879f0e96106422d842884bf47eca9d8d0e847b096411e85970d8618c422f876d007e235429f853d2736248414f8199036e344c37583390a76097c1e44631847a03dc12c85970d8600fc46a8d7908b635549cd8921053e06dc68791fb06721e7c9ab881d086618c22cbc23d01ee2354252859718662074318c8412b6218c422f8d6f17fa1db622c8d5c8c6335e46b3845b17fa35522cbc23d01ee00c446a859704b21db43cf87ef080618c436148419a8a117c6a646c39202320a318c33d198a21ec039829f0c6204ca252ca8d18b108f612c88d50a7e14f469a8d290dce117468f823d0f3e210429d8199124203046098c4a847b235469a8d2908ba347c37382590a7e14f4252853b033224840608c4b047a0a7c3618890894b235469a8d2908ba347c07b8259108e21143d4888f047a24840db8a92847b235440e95b11a4a1d2c69a8d2908ba347c07b8c4b047a2ff468d423d8a861504025841f0ac622e419e8c7081ef096400988d50a7e14f411e8d351a52306c37384a508ba347c10f8c81053e066407b853b1896211c361c7a9182103de29f853d033206ac0d8853b116621043fc881d180656c407b8d24894b08f460d8d2904b2235426184b518961294692423d84b2235411e84bf09722fe46138d67094b4e7c4818051009e1b0a11ec2590026235411e8d79184e129462c8c8308b635540508921036e06ac0d887071a1e246c374833902762d62252cd7904b2235401a845b1aaa028410f8c19053e35145fd8d751246325c47e88010f5221ec641423d894a117c61788d508be096454b8d851246326c01c85970fbe33fc5748d4d11fa20043d4823d19152ba612c932e952f00e446a803508be2fec9978d4c951b117c630490188be322a252c45f18c220c46174259984209642528d351a52312c01f8901151a4cfc6924a93ab9a31c2546c8d50dce14fc29e95b11042210c29d81990229240612c84a5189603ec08184b116c9129646a84a5120212fc25c8bf91ace00fc99f49018062235422d810301f6117c6aa81d71a8a10cc20c91e9120112966308cd1000223546bc84bf007e03ec081853f0a822a346b79195099e06ac05b880315d612945744a8d91aa00c492a84331869096646a8c21187a3084546816701d2235469a85911a52130c19a8cc104b208246384a8d9842018c00588d5188234d46948cef0986030c6608a8d100a34ba546c5410a7a18ec12e8a97151a13c45494c4191aa30f608180fb186630d422d845f1aaa075c6a24c359af2353422c81d71ab930ce219841923d208ea214cd5508523512610cc21020230c6613845f185d30860808c1a9807028404f8c0298270a7c608c87b18e1303e3c78c08980f12c49874be18002330247ec5430a82387a412c74b2b3a50dc6a04545904a56c2214c4e308de10a45f088fd0ab61512601cca72bb6347a5ffcd2f086a306a5fec4e30bf12fee2188901082f47a420b425f8f52211a12ac2551812097c643425584aa094c6154bf9897e131462c4bf58862105a5f7ca7905ba2c7246acd8d11aa323a20cc5430a82012c219841891ab23545f78d3a96cf0004127820a91ab235401785950812362412b8bf50f3e2d9c1054bf5881236242a1874b08363544ace8bf491ab30cc5f78d3b11aa2fd66b1845d1b012356080803911aa4e6a5f7c45f1b012d9e0008cd491ab10246c4959d1aa20a7c6478cd50c76235461992b30ad6) (q (ReplayFast.packedGroup 6 0xd1c1c683870202002c4688aa315e50d1e07d81ef0a3e0a04343935115b61a2405b8101001611941a386731482296c0008cbe868f0404005842485030a04186c10111490a0607d8707156206bc1e88aaf292602b40598101016e07bc00582810af615b42c19495231a4b5c9298465061a0f7448c8a5a85031c1c1e88aaf250e147c25880fb015a02cc05b81ef0dbe066456d80250502228c48c8f43206a405c78f8e7b0b3200cc3fa4281815a02cc07d87071562040403e82f9231e13da07cc0f904dd076e1558f20811f023c97b811188fa13da047c6470c92138c0478007022210241a39049000217d47b281db0b2a191470e824f04161e8c438879f103a18dc25686df0b722a2488e959f001618dc893957b21ca09549778ecb09b20bca047c007022210241a39049000219242fa8f6503b6165400586451c3a093c105879f0f6e18dc25686df0c8e004c007808f002e007c04f9431285e244c7fa84e9050209fc398838f05761b747d7953d249227b48eb434788ba044212cd14f228651f476e4111800e10248228f61022208e4127963b1a95044608880070812411400091150b72567c32386490016004c31b859503b6082c25687a50aca17c48d1886104b2230412f911b116e57e4258911304e3138c4bc425f8b3a19742c242598cd209560d788be83b700bc0198d4b181a13b2088c0070812445436f86e707ca446a03cc6e7007b2b944b5806f1381001e3248ac108de005c97b84e90791000e01e80070b3a000c2dc80790712179400586490c8e34d469480130cba161422e8d1f0bf6021627485f880f3001c001803d0b3a16e42f2800b0026076c32486470cba161403c941f0da62b04a5c800d08ad01e60038003007a16742dc85e525a6191c324800b002614fc29e83f709d2154c27895f517aa27a44cd806f1861000e0018d450006001c6a6840908be346a003c003007a001c03c941b1a3501e60018841000f076c088825f010a018c01e854304b2001c6ba8cfb1ad6095409c84b318ba135422c8d5908de587c1388a8a800f09640ed811104be02140318543086e095c1e980071aaa116c6bc400784ae10dc01885430a7e15041a384b311564b643f787f70fe21fe440e875f0e9a12542498009000e15942b180790892496c1be8cf287a711bcb0f827115010d1e22c8d5284b3076c0888085007a150c29f8541190e31fc6418437083612cc61b803f09aa2f1449e8bc91796108c23789128223097c0428063007a150412c8d2f18e233bc69482570222349426684e307e624bc255827119264e7466d834714d5044612c8d2f010a31c412b858f04be33bc1ba8c4b07a6045c66d8319022251dc9ef43d3807a096462584d508310dd61988167021e12dca1a425f810a00f41ba82591a5e31c41da8d291896076c692825f104e1ea420b4375883e00f41da808503b60dd420d8c5909660f4a1bac085086e315463f8d670982346466441db83b600f2042c4a5085212ec61886450109076e26684e309e902160ed8039000600f463a8d4102020dd401b84cd011654fc04284f909ea3254022804f0ab6156466181050002053415c86f683b7000c01e864518ea0404a9f83b5192a35146268cc304be51dc0ed44bb894a30c425ac101124910a60018428894b000c01e84a50816191468d44a5807a506c60d44299a8e1914615441b897656a4455441797c235da0adc119007e4aac6d981ab0362261406a815b03bd0f4e01e853f0a8222ac3f79199103a1254088810718862ea41a2834f0851017600b801325de017400c803f035606c457a423d807e04649778709017d03de017823f0415000e01e80f7000613341e9823d086630c401e8039020253ec05f84a5017908f625a82591a3e08f469a43d381ee0f4c12c841687a712d412c841b07a512d600180f7096a142429d8431086630aa29dc25917fd142601e84cd195d12d6050803d0006133407b825902023204a7984a5096a105e20b8d34896b0284a798003007a09642a18541096a0dd4660890919264dd447e88091002329c3ab82b500462c6c1a28123175112d605094f3007a000c26681011902129420dc0f70862106a07bc0f70007000c12c8d251ace117c6b743d39a3e08f622e8d2881ef00f4266825901ee0f4c60d823d0e96219c69a8cc116da32bc69743d381ee096408094fb007200f42668661017a0f4c2ad91fd251e576445943d387a600f4266853d179a2f5c2998d2887a700e408094fb017a53cc29f853d07a601f45ea933b091d129614b868e81ef03dc01e84cd1945107e6c2841b88be35d207bc41b083e03dc6ae441f88b235e220dc45b08be355407bc03d0ad61334330921b2446142423988030ab613e2001c259000600f407b8c4b09aa107a07bc0f70006150c08795a7103e1fec47e8c93096a129469781010836306a252c8fd1926129425ac03d0b3a5324a9e8c1b1a6a33bc0b38c710b2a2052252c8fd1926150c697841b1836128ea9f892481ef000c258841f01ee12dc694441f8006128c088881f10421fec40588fd1806324c20f84b51835107e47e8c9303fe00fc01e85430a82012ca1b841f1a5e1694969859d0d1e179427c84f511f2002c2ad918f130d128e0938cdb022e1062214cc3b1871106698a80f7807a51746254003800612cc25d84b101ee044440f87fb0851) (ReplayFast.packedGroup 6 0x884113839f09ea12c417d84d90b0a02a4276941f00660cc4a0e87a70ee6058c14694790586065c9498a8885870b0c544428d844202e4058828c857f12142ad8665057d0a360098227231a061c5214163818240ac0cc816702c604dc5678acb021e13720cbc731051a0d840cb8a42860f18dc11c85e304ce54f410180012c4a19246de85e100d2494c18542bfac4a494c2f1953d0bc2002c0098221057e1cc4369830723ae2c2215fc2210bc6002c0098d7109ca027c3648b09095225bc387905d0cd20a260b888c0815315ec2f884850ab636f411c800b014221248d98aa7245e0a2427280a90d5e2954110836114850a2627d80a1001618dc28994b903a6030474d80bd057e0adc01583450d5a0d7427a84b106a6424c18c8289223e0d7e71b8433226d0d4e25686df18d90d46219813922690c2e38194bf075e117c05084531d4a17c401984ad0dbe2a2487a4069ac4a002c242855b00d20c2c1d78221044653048d98aa708a648bc15f857b03a6076428884e50a0d0c2e2ae8068860b3dcc7b484331b7d0b2e32384d50145080e2f1953d04ce002c101803f055613e427a86470ab60c14165887523ea21f41ee4203861606dc98080b104060ada185c00b1e2d0c1601f822702ba475c47792e4840700fc005801309f213d423e918f0d924bbc0f8872a81f30e1c27c83ad24e1029605280f911f20f9207cc00b29f6105c18440dba53247f206bc03929f6546442a83f6814b102c3ef859d0149035627c859d24161d1400580130c8e154a051cb610d1d020698d8a7c80ff296c4f883b714d9004610180110ad21674344838722f60e34035835306a201fc04080a310da07cc27c40a38102080c06d80d529ce0c140ab84f480d745ec92e4011802207240e5806b03e6002c331838722f6028a008c663023600446788adb06a21b440ef83a101ae1ec4b1d40d7823649e40088cf10cc60c2c00583a50e86028e1c6869104de24d490740118cc60f2408d800b0406035c0089245056e0e1c8bd838d06be294c07c40118cc6074c08d80a324c20c4c008808303b219d2051c1d90cc60f2410180a30ae60e1c8bd838d06a6291c07c43c985a60364185435f803e0c1414e418586a60d74135411b8702002c1e48663139e080c0c28a610202040c07d815d06b6046c1a8815906be09ac12484a915b62ad492283f30292543410b83d108fe14144468a6f14521a2a1e8ca41103229221e4c66306225114a7a881707010f1e2ad81f48703020c1c083cf01810e0633180831d310d0e4d5823286432b3c569882b15ad092e064824a828b11d42134083811a0f240418185071a05141e8838106420d0c3398500868758ec408895510c60d0c33982af14810c86041808d064205121c0cf6d06420e020a2c083011a0e341e48185028a085c7b686bd07022a542ce84d101490516046838d2c760f240c28673078e05121cad06320c2117482c4347a0423cb41928e8a811b02341a3400380060e52067c003019d125600190bc8927000c3c94169800605a2245c00310b9112600187848853000c3ca442380061e0a1f9c6fd0df61cc21d3cad70e2e2b22046c0830a3e1a1c34483f3030a01f422883c90cde004c43185c70bc2291c34b808d00022b4c6af8ad6811b061400980830a3e0fcc43186870d12178452386970b8e0f2403e808d2a4e258c56b8dcb15a502361f987410106218c2f081850026097c03e83a7011a0e1a1d3c429030a004c041851f07e6218c34386890bc2291c3a0825f074e23e41e4807d04d6108c15781af036a460c55081de884701f42114429830a004c04183f310c617843a0825f00fa1f7ca2994a30847494c046c08d09ed107e74584c120d1106e7c484c11cb1106613a913d04dd0fce1f9818500fa1064323848a87e70fcc20cc1850026020c317862b1f52147a1f9c18525a2061493c81af036a0fcc1fb8fb487e749e40da81af030a106413783f30b7d10660c29279082f06bc0da83f7916647f21f9c26f15e623bc302418187e6060479143f3806e00cc73f417b999e05ec9c68e4487b756cc276833711810f2614b818500fa18841a3438f84da475413a4389a4f647fa162d1cf0821020e0418346845f454424f408381060614009905d01cb1d04b254083955e039404187410bd9020e90b8707071e03941c686ff068e1b341e8818501061024a4a8273055e3c442f4858c81cb0e3c117874101ca174451e40e58e0e06bc0da921707a20e3c11787410002061403e925f287a52548b885730af60b140728ada858b1044339809f036a0e24162823507922ac4020835507f90f261628a4c845f06141c78707045e485c1e883c907b61bfc00083d311c6020c34a894516690f6e1c78001045e061438383d10792296c1e9c411069e32321e4c3b307d6524c37f864b0d9e238c167895914da29ec53b8e2714b108bea49838f00021c1c1e88a450c961bfc36683c9242e1c1c1e8818500fa06d40d79495045e49ec24543c987d6104452d438fa42e061438383d1076601f45698963158e0e3c17a91cf23162b4490987e710a6327c56b438fa42e2ab4a85838d12310396072848a87130fac52d4347830a0f6a140d1bd19fa53b20c2c51f0502135428f82810d0e03ec05680b303de4d4456d8347070e0e341c481df1562061449d9341130a089c86643898502))) (q (ReplayFast.packedGroup 6 0x50d4099810705c6023e3a283528057001c20480091ed200cc892821b2c4a023409382390146006c25884cd24fa4224841911f283a1e7c3d3881d0ee62cac2928136801308e42f0808d0012023c00380330436589401580a3034a09942f1800b00262a243a28279190a0e1a0d2c00b002618dc36f8fa90be212b200dc01b023623e2047c0090056099410d9625081200842f082390016004c31b8db52b663bf4324808f04be3d7c3018f0f02ef07f43d787c505d904d60098937099a020ca3c8352801300ac132821b2c4a02340038127081200842f185e10016004c82e915100123d949bc8db52b663dac77e802d0dce19240478f5f026a15ec17d86650cce486c4cc8bd31ec613ec0378af9134d04d600580130c6e161493f85f11e1e185c8ee81fc801310248a8800b002641740158265043658940468007024e08e4ac9879f233204d400482d702ee449caac8b4482ef00cc2f185e10472002c00986370a660a0209ad625024e102401085e30bc22be419e91271c463ecc22e911b0c92023c333911124fe07f47fc4009800e08e42049151011a564c3d188710f4a21843cf9199006607dc0158265043600840058637034a04d430483f700123ebc89390e502ee07f463b802311d23fd415c83450ca60ad48428875062905de204808f29410026304840922a20994046800704721b9c20b85391f66472c0478009021e0434888821d224201ec9998ff8826b001c11c840922a20234ac987a510c200cc0158265043658942f185e10016004c31b84ad0aca17c42fa85f70d06446c7fc80a126ea486c72482b5054a1b4c58d864916a500ae0468007024e102411c86370056454409a90bb1e8a430474786e70066564c19e84ad0f4a15943a941358016004c015905d0812001c09a81771eca4de47b586e7066a2d620bbc4090056086cb12808d000e049c019817705d614ccaac912685d7102416b800b0026178c2f082390c6e0a0625685f10b0a19243324177800e18dc11c802108120234015833122a2564c3d28861034a059c3d38773026a002c009905d0436178c2f08177268e043c88e91210dce279a0d2c033034904d6204802b22a20084139821b2c4a023400381270bc6178411c86370962136409a80332b260cc43d2886102ee0696711840b1c3905deac987a310e21e943ee88610f4e1dcc198803302ce4d1c5ab820905d604cc084817701da03ac21187870502182429c83f703490a0625685650be21a0c472807a826b102409384d90962454401085e30bc23d946da95b31ed600b40b386e7066a229c3248f3505f623942fd84e506ba1722015c021081209cc10d9625011a001c2f185e10472002c009863707ca1b7c3a09293010623e41f9825f1d36115c1c085f10056482c25684b1099a36d47a28f631e6a420c0b385c50636267c09a834517ed086e0468007024e10242f182390c6e4124791904d03021654105879f103a129410d8409000e049c0c0904d1e46023411c800b0c6e1b7c04188f9095a19a42fb8fcc84374124093893706b2006c14090470436406a252cf230b2a049c0c0820b0f4a2184827887308171b9c45c856509590d667918127126e006c14088df1bf102360038127081200842f1823900160a7c00082db01824124791904d1bc60664046859506b254f4813833102ce511c1ba87a7208e1dcc49b939502650d668248e490f65001e204800b06b2001c14f800105b639fc01f91f486b310240058e4d1ed2548c07bc3d1007e4ef423e83c8800f102401085e30bc2002c00983590e8a11f40038203076a4544205904d224a38848968fb12c4a03dc3d28861277a43a4afc911f099e127e08c8352882f1b9c37690ea881708e40058637007e4ef420590491bc61c9c017845d095a208c822440ba2a208e400580130c6e58941e490e11a9600bc10587a50f46218443883f70be217d42c291152236199451743f7895a55ec41a43c9a3660adc9cd400788120d6423e8021047239fc6cc8ecf005e16542768007041646cc762879f1cde46640fe81631cc10d6620483d11d9e102401083d11b3200bc76583c909da58942f185e10472002c00986370b2a082c3248485000e1e7c2348ec50e9646641ac953d1d4a0fdc2c2825f05f64174146852887ef17c425686df0dce2a2402643599b3239842d881fd06b239bc26d927f05f613ca1e8c4090042002c009820304e613e415593bd23de03e497743c98812008411c90491cfe41346f18595005e13dc27c820b076a136c25884cf0f3e1e948279047103a2184a1695f92036570c81b43a588b63c9a1d0c02f23b50de623e9570861700cc185435386f22b7451d93bf09ca142a185ccc50f4e1dcc3cf881d067a4d54848852723a10c1e4e4849685870d7439842bf85262ab209fc03b273e2cc409f426789de11dc3a741d5809e2ac2010c0210016566a010c6470c92514c052800b007247f402881d504ce13dc27a855b09b22c1c01088b284cf002c8fe804f00a2191c9478039002a1924a29826704d24f3c2a782bf1562494c15b8b1b075d0afe005947a851b0cc43c4419795fe0e1a0b1c5e304ce54f4054d625000209cc6de82030bc6178411c800b002618dc32480690616058c33282bf015216120b1c6370472178c1398203000258943248dbd0bc201a418584850ab6002c00985c7060e) (q (ReplayFast.packedGroup 6 0xae010840904e6007c00480070bc6178411c800b002618dc015859b004e1e8c43880311bd241a4743902f0272418449b890f00bb1b7c3a0825f0be2185a018c01f000e1024010823908be1c8420f961f1fae4c1a015c08d1e51007e16580088033000400480070bc2002c00986490c8e097c00c808d0472102400380090596178400580130c8e192412f801900020084015845f083d00660008a4920d2180c22d905a8013001c20480210472002c004800100322924794906920d60acc81d9487272a3a1c19e8ca108b64144a30905a803300240008007081200842f185e10472002c00c8647003e00ac9ca808f16a900ae000829f1942117c3908fd7119a2b0200fc5e10bc60024324864700020a7c0058013003e1044646887503221aa44f6401f8016076a00cc009000202340034009803e1024003801900560024046401f804210240038019005602348a8874508fa007c206845f2b663e446df8305236612fc0188f1908061fbc8cc81fd00ba3c12046c45f1e59007e204847d0e8a001c2f185e108be56cc00f8f728057006420485e30bc200ac3a2847d2b6602347b7801f803e109a046c40908fa3ca4ad9800723663c543a280211b7608e431b843300ba01a679481771e01017620480210bc61784a9e80688057102400c8f29001358942f185e10016004cad9864907a200242c292670bf50066003823901da009c015930700ba117c22d879f103a466420480210bc6178400c84d909f213d43a2847d09b609648d9801f1da6128482888c32586058c7de8e3503fa44d200fc4e924ca005c5534019800e08e4076802700564c1c02e845f0c6e116c3cf87c7006e07dc204915107de00842f185e10016004c2e386490c8e19942c285f1095a006400f84f708fa03ac1bc8ed309421b94370808d20a202a43298917248e2d5c1b6879b116a16bc001408d838e10cc847401f89c613942fd808c8033002c00985e10bc6191c32486650b0a102401084f909ea0d4c23e855b09c6139400f8019023a4144073873081db017420485e30bc2002c00984b1272a0b5cb1284f909ea1d1423e84e506a61994398855b003e006408e858501cf1804073816323b10176015800708be001c015845b0016017407b914e80bb08e4003802b08b6002c009905d00ba2f74983405d8042001c005805d07a200fc9de847d079202367168433225d00ae20480070042178c2f08239005602348348eed22ca5894047915909724c1c483805d8bc2002c1e8805d08fa4992046c02b0472001c01387a510c21e7c40e84090042023425f93070212080c0768273022e06442f185e10016004c32486471619042600384090042178c2f084ed1a1a02842fc846f0c92042a076c00708b212fc2f185e1001604240768647011d03b600583d108fa03b2084d5f902122cac291871e82134ef483f40eda28e00fc9de83c8811f002c00984cf0232023c27c408d8056102400380210bc6178411c800b002641c40269625011a12c425984f922be1d1424f408da60e450422c805d15824552015c239000e009c3d288610f4e1dcc20480210bc20b9c983802b011a1164084914122aa11bc5fe80a1242a0724076410988b20c2c0849099213a2ff48494109907a14e438f408d804e1e9443087a70ee61e7c3e3803722ca428c41e89170e3e0c0c5ab81e30e6a4b9a015c239000e009c3cf881d0bc6178401584f90e8a0424046916505e64562084c00b0026048c472862306a50236003823908120b9c22c802b011a13e423e874509ea4c1c01085e30bc2002c00986470ab6199c2c280ed061638dc8a3806f0142080490a85fb12ce0adc3568d2c81db45048aa805903ad02360158007047210241739307004e1e9c3b991510016004c82e80210bc61784046845901da04248a0915512f211bc32480a1021713a4553410980160c2cadc8e3703320b8c2198e9b08fa10ac89b40ed91ca12ac31184e3026e0cf48a0408d920e4594449827122b100ae09380070812178c2f0823909621364983812311ca19b431180eb011a00ac146833d066e473c188910921ba19241cd408d800e102401084f709c6241c22c808c81d7178c2f0840909b22394311866d0246008400580130e8a13c490186d30e6206142e4408d8016004c82e8409004216cc933851b00de19242fd8e308057001c11c84b1260e102409384d9004e1e9c3b9800b002641740108133005613c4271849d17e6241a015c239000e009c3d38773096204cc98384090016004c82e80210bc200ac483837909ed00ae29c89ca80130bec27c4007811a001c20480210472002c10d80091ed244947108d3100564544896959309860cf43cf87a70f4a1edc3b98861043a50d410481330212042c07680eb033214e40ce84230852030434190e9101a1f8c15a846305fa49447fb421d800e086c004800b002600ac82e840922a2449489684c31ed20cf411c830b223e0234ac9879f23321e9c3b9821d0c9210240108e2102ce42fc1328fb1225a3da4b1281270bc61784005801305f6161413c92670e6217ec300911905423fda13cc409004238842f0823909e20de488781fd00463fdc1a28776843b10240108e21224a3da4b1285e30bc208e40058013026e059c27a84f9217e139427184e70e8a09948878a030e623ec40fe85850c023fda09bc00b0026) (ReplayFast.packedGroup 6 0xb9e40e83f50f36125c2d684db13523f0a171c3f503ee194417182a91c2243cc46590ff1a16043cadd85f512661e7c3d2879b0dca1b8440e88610b4e16a424b848b10664b2ca1a941109350b8e15988b711221ea48fd887b1b410b6e16991571dca456c71a914321f2095c01985f505661ba4256863b07290b4e169845d22910b4e169845d1c550b4e169845d22890b4e16d93df0f4a1fa416942db867a0ce475d42d385a6117487842d38dce0acc22e8edb033a0f2a165c46109090b1eace8f78856350942b4945e855b167c2dc8280854b38dc6d28e41061638ea150c33312e50a6e0aa9244850317ac00385e484f3002c496928b05a509c602087b884b33d6c18590fa849b0aa437488f2843b0da42bb421b92322d0c52e8a63135a297c4de8956841326d430689b28407032407a92bf2669080686a830b1e9907f631d841483df0e8c14d41d59d5a0754752845f1d6107562048eaf261e506c02684cb03a9076e2dc81a483ab19bc2e38eb103aa12d46ca41d59d5601340ea8ea72b3a076a0eac4350b56012c0ea874b09be21a473584692366076e754845d1d59075621a886716da39ea0e3c28526e90696b03800725a506463478a8f028601320c2c67d009905de03087111959058e0008ad4826f04dc00585ed071a00044938a40826f04dc04180c0826f00044dc800115ae04dc56c867714820dfc0b18ad3088217545ed4163826a19dc2588f6d27f21d14a9c8bdb080214cc3479126826f0004520800117b6542c9a293af0baa04d439a89631372348c56784f122662b4a09ac00115b104ce329832923ed02a6054828d1e7102a66d894b51b1d028e05180a913450466339836d0232002ca0994f923fa52b49294123ab3e095208cc0070ce5042eb228a7e821307bc9a1893b130903de0a881e900de11b2076c00710c64e044ca40eb8c820f0c43f93d681cf46a482640d597de262a054c12b0262271a051c12b025e2802047d63b1bd5023619c85990ca257e427e888b112220743d488b10931021e003826e810b44ac4984069856201761038c8c80b30a3472a83351f1500c602c8805001617b402c94930016040457e803101f611fc05b81f304d64a1402e8223248a1ac4371405d801611fc51b4059801628a2018c00b14520164018800b08fe040440285ed146e09ac1638695055e0b6c6de82210eea10cc51f40598016289a018c00b042e11fc0808a292926289c02c803115c241a4826825b0e4101660058a292926085c0f985b50856109c02c82ad17ca0e749e284f103560b5c3938aee8063085c7eb905119b2117c12d90448057156c0dc8b5b056d009e74d805103a900869169214803f0ebc12695b28037001c13a40199b46366468c8d8e8013013c23d400780120f9400580832b92001c00c8037004200242f08239034a035200cc021003e001c00d801908be395200dc3e50011006600480190036001c010800b11f20e0422f8f4906363cea00dc0090036099400380210b2610242f0800b0026117c32395b31e523c0479d80a30c920f9400081f9099a097c01888a91f0217c443780850cb623a47b740218032007c00484090042178c2f0800b0026191c0158f2d004e56cc13280a126ea19241f2825f1152021418280d280571024323802b0962006400f8009000e008411c801b27c20d1c22c8001260e04241929093213219241f2846f010a113a015c019003e002400580a30d1e589447c8381068d009e7a68e5906360cb479f8f5b023651fa00cc06900ba0024015801b04ca006432380a3000e08e4258930700121334013879f103a00dc00f83ef081200842f08109011a0de4242846f010e3f04851914d1c764564024810d1656111c44040878b36116484c8087228d02362cd890721260d7c043c10d165614948e54069803208e4003805d004e1e8c438859b00121784323803107c9017602e80210812001c01582650012178411c800b002618dc324864704be117cad98dbb0bf6180c0428f1500d23dba02ec02b04ca002420480210bc2002c0098f2d1e0a5894ad980a126ea192412f85fb0c063c6415d8085060a2c0a015c05d003e10240438e591e9a00846df8167000e106c8dd80190056589413980090bc6178411c800b2b661924b0f81351ee60c147c1879d021e1dba043c05d003e00640159625004210241398009000e178c2f0800b0b26021c6dd8e551e92059cad986492c3e04d47b78f8108663e8a043c45f000d0176003805d08be017400f80190056589400485e30bc2002c043808d1dce24dc3a08134811b007c003823909660424983408780ba00842048273000e1164043892f1b7a11bc1d78e310272451a043c00700ba006422c823909824c1c2cd802b2c4a008420482730012178c2f0800b002652fc324825f026a0d7c1ba810f1c62472c0b1852f0a4a11f42258b5e80bb007c00c8239000e009c3d3875d006e0084204827300ba3bb471d90d50272059c8ac892f120e1e7489d405d803e006411c8007004e1e8c438859b00565894010840904e600242f0845b00621a3c258930700ba3b4cb0f8edc80bb001c11c801f003200acb1280090bc2166c01387a310e200c434784b100421024139845b0bc624dc983805d0f3e20740b1847d09ee136c043864d0d1901768a18ee51c6a433cb0f83508063002c009863700b9))))) (q (q (q (ReplayFast.packedGroup 6 0x1f2498787c3102212c42658093005a026405b809710322834817824521a5025e00b8409007a017c3e18811012601041c287c9261e12c4265802d013202dc005809f153629bc04b8a0c813f4a1c0a481d11f6d026609b85f314dd024e2048041070a026202fc05f007a10244088041070a1dc423f800b002e1f24959930f0ad612c42659223013200b44f980b7012627dc54f8a870a72283204cc7710ce5024e30689e5082900b601690d080bf01041c2874300be4acc98793810e0e236437f405f80820e143598743010600f420488110ee207cc23f87c925664c3c07d85690ada12c427887070dfe238c36886850ce6002c157805f026e1f94537405fa50e1b7c00580af10d62b6c48c82df041900f60208385114a017c01e84f6811b0adc0e6848f298a05fc24294b923bd017e00b930f0996065a024c8ef15e6350a01ec38d0082102401e9479017a3a6c04e809b261e13c40468af302bd011e60f90011756247c3cc403d807a4c3c204838d04de06d40d78a55036e004c02084cb256615a40238af311ea0d3c558812501be290a023c1b5035e09bc7da895c807b09c40f880130082005c3e481cd03720b240c3402d9d62080486e4017813e005c95985692b3e15c42c3930f0962010415687c90126011ca0d959d0c8a0b2c23b820f007a07dc0e49579042a0a7c15a87711e22017c32880491f1a39646df8f7d1e323c14087802d03f60262024d41b008e0ab43e480930c8a010495985692b3e4c3c25885870ae2005c04f959d041e00f4165847703ee55e414f82b5039208543b88f1100be373c152819b005e3bc47458e750092399202fcdcf1c823e448b39071202a3f1c0178048807b00f48b2804d22120674074403d807a051c123805f1cb206747c442479b4a067471d405f807a0ce43288707005e017c59993550f3e093440e810f060d017e6e7825700be458448981a8841f066412a80e9028e00f67ad91051c2a095c01e4147828e0ce419d8e58828f051c7788e591b4a09340178560828f051c7c494571b7d051e08780332396502c8b082571c7503a67208f9122ce01348848257021e152204fd2b30ad2567c2b5930f09e2118421680e308fe156c74d88cd1f3e095415b9235183900f688082590551005e0498047261e005c27889a91f7e0ab48ae82b11c6e3e0ca0d915f0f923b9c6e78cc50f3e466461d834508c24acc2b4842d01c6567c2b6959d08ea156423f855b15e23a6c12a870721963e7c36e40178126506c0238f83055a45748ac8017091e56743228e3720c61dc412b8137016e1eec40c8c6513c9005e02380931f060ab48ae930f001657c471b82570596506c8af87c91dce0cf48ac92b30ae2161c2b484b10082567423b80e9002e027404f891303ee403487d8707054e1bac0d480b1007903a605e81992396041c82980288093012415d86f681a30cdc19c804c8127138c26580d0808f1914987941b008e024c7c5959d08ba3dfa049c047028e0b1c2fa84d31caa0ab47c384cb012619442588f29000218ec0748f5706761ba42e540e9808e3ca416584771b760ab47c392b30ad2567c020941b04aa07dc0e49579042a0ad407487711e2a3c4417f8f00828f567402092b30ad2567c1078047055a506c165825508ee07dc22e81c92af236e47bd8f27042a0ad40748771028e3c4417f8efe841f132c02380932566161c269845d1b723944a2b8f5481273e04ace845d1eed011e95985692b3e010415684cb283656741658477008e09540fb81c92af2085415a80e90ee23c44049820f22ae38d4830900b05fe3ef2107c45d082a38ac801905905fe3ee2049c04700820ab495985692836134cacf82cb08ee07dcabc82b504aa072410a87711e220fac14f959d0b0e024c107804d2b261e7c3db919908ba454c82f9009048e3eea107c093008e010415692b30ad2506c25884d32b3e0b2c23b81f72af20ad412a81c9042a1dc478883eb053e56742b686e70336117476f8d9d005e35dc9aa879f064e1edc8cc89cf1cbe39a41238e788127506c25884d3055a4acc2b4959f008e0104165847703ee55e415a8255039208543b88f1101d215b42c3809303363bac6d08e871ce60bfc73141f7ab3e0954046419b821e194402081c92af2085414f847f10f61e7c40e8306812756740268e3d229e458c2fa819b01264b1a0cdc10f03ee4f7c3cf82e70cb601ec049c9cf011b29841e381de808f506c25884cb09a60ab4959959d03ee161c206809305b6011c9e5808d05c6013471e914f22c601ec08793df0bea196c173879e8127506c25884cb09a60ab4ace829301260b4c3838ee522b638d487c90cf0dd2059c4e54093ab3a4acc2c3840d01260b8c0268e3d22c6435c087946a81270a4c046d59d2566161c04986510dce1a0c448845d082a1ea49ef8d9d1c1e00cca054047a83612c426584d3055a4acc16584752b3a161c02082db008e024c0cd82a9056657e404688911b3a1ea48fd419b8066502c18582392462371a049d59d2566161c026810f08ba454c71990f704ae0cdc3e8404787ea0db417a81f709621034171804d1c7a453c6be91632206043c01985f504ae0acc19b94352396083c0b281610332066c3cf919905ce195402384230892212c3eb8551069630ec7e1805f135248c41a7824309e2030c56294792505011e02380931101) (q (ReplayFast.packedGroup 6 0xbc203ccaad08120bb403c82bb00be0bac40287df252e0f5c0f18387091206cc1788ac88367062415d805f05d64d2423a84770736077c0d9841085e3414422f8fd685db0aec02f8f4305d6201409a8dc1008640aa03cc2bb00be0bac402944f0fbe01e47a1951515f2341c7a74079a09e412482680791bc50bae551866a8577017c096c12d012648dc15d8805289e4ec215dd44f1452470c0499237025b513c175812d05762dac167412d85da0baca2785ed0fbe085c16782f1018600441da81a50b6e04b410b855908fe113ca0d83db1e850bb64f78ad485d7513c2f687df05d6085c94b8f4f1512030a175c9ef252e0bac5148a8885d71c9c56c42bb93de0db42e38ad515ae0aec337870685771aec39d889d10ca190c30e8aa485170a2c15d42e78202123a115c00d04550b8e21a8b6c85b70a7c39641f983f223a20ecc0db0645072e0e581d8804f2a7401341458b7a0512017c02f16cd0b4e01b83a0859748841df42c783022c92099c30102650aee2bf861283b3076454142b38bf61152158d3a312e10416082882c855f00fc59342ad863a0cd472342a7809a01ec18d8918854b14b45f1402d805a25dc52e427181724c040d88a3084b30004673424d8c1a2de2123c33106560fa2122c3350666396211acf231b5a10dc795421b84ca030c0d283871a6e0044a0040dd81ba32ca10ac72323121fac1b34209967a2d1428189fe83c70f541ef41b98c52189431388e712a1033e19480ce80c31ce4021930503d6010c030950b06de2aec4b181b90c1a1ffc70b86190bde2a92030c1eb008606e4885885112c6219430687ff282a385c389861914822a9403085ef0cde04041c1903283732b540058962808700049d7804303724ad44b140438002010c56941b98016000456a93af06fa19e400080430c722b4a021c13700021b7ca9393af0e6a19e410a821b159e13c434781e307662b3456a812f0b9e06e40268173113e2274031806f103621944b1820d08fe030c5528acb21b6187497c8043259a435c219841683c71b7c00093af042a086c56784f12a4e1cd433c81e303e208241eb81890dbe1a3c9d786790e6a0004a938137159a2b5409785cf037205cc44b806300de1f3c4b18341041a030c17a91d707b9086e9d786790e6a0004a93827b09c2227c207877f15962fa423f896284130004a9393af0e6a19e410a823509e2086c56781e90412138211ad3af0cf21cd400086df0d1e549c85a8acd15aa173c35f910700de20144b1421b8002549c9d787350cf213c4567853709c201bc104c40f12c611fc56541e3800227e41ef806703c604a461682a92a8a082210ac1fb026d083e09b81fb000226ec08c93ab15c6000456f8ae52a3e5022100cfb501a507be09b838714d2083424340dd841a2dd410683ab06da00041008f4301ba04d404189f91b8240ac094940512c5037636f8747041a0db4107820d026e085c1c393850442370c35680dd059e1cc430081ee841f0eac000867912c607b4190420da056085c106896504222f6c005800115aa3eac56b420d842e04dc2f78001157508260008ace84031cec56a41fb800e1cba0fbc60d0e6e19e40fd83910c7a1c440fb41fb8cf21c5438991310d6d07de43f86f0837319e48e641ad87a639720cec08b296e014c136400980aa00220cdc275000e065e2ce8a9082bf162c945414b942222aa0a3c0a3144504968df80d280b7050c02d411382860752087cf2d064e4082086d41b0d65037e34795590099036e197832d00990216646848080b7525c0ea401f81b607fc02d810d124616ec11a8155248a0d6c1b0815d25be037c14f810f236e17b4acf828f010a13dc1f0847d0bfe007c10d40db8296084406d811304422d0c594869f069a1f5444a80070b8e2d0434f94d28227001c11c892301be04348db810f03aa036c02d81cb03a216ec0ff895d068a05541ad92451756377c80b8f1f257240d2086c9230b76016c0898007046a0d6c1a281370016043c06d91b71bbe075480b810d1e3e00cc0d29035005a25dc3d641138b76248c0d2959f021e036c8db82812c32167c089815d02aa13dc27a85591e86480ca95912b23e22d32089c5bb12460a042cf959f01b646dc10885c71686044c0009033225618445a54113936e2adcae38aaa821f07fc089805b007e00a405091b7233a0eba074c75b1351036e06d835b0b76072c0ec8769062215b414040dba36e037c48c811301b5037e2dd81a481b72464aea8316813f06b40d981de813300dc8dd4035806a00ccaaf4097a4a60e1c91783ae812715cc2b58280811b24e4140405f800e0e32016c9452ad500ae0168101005600b40209466805700b4204805f0016249402f8409005a002cacd9413256615ac9af84cb0d8e0104a9f94b7251e036c0138f1b005613da02fc02d020200b4959856b26be132c3638409002e566ca5b804f00a2009c15b808d03e2583c7cf921b007b0fb4244402d8f9200f42048275012619cc04b80831022017c0208385002e4c3c25884cb005a29bc104895f0be601bc0549630812f00f4204881104ea01041c28096812700f4204881104ea01041c28093012f2d443e48a6f102209d452d8f470151024e02f95ed007a1024408827500820e1498784b10996134c33981d5005a299c20a863b17d9017e01e8041070a102400b800b00be) (ReplayFast.packedGroup 6 0x19d411b81d1003e0d6c4fa82db2a4d025e05385bb020202343e182f901f607cc23f80ad0176061c0c5821d012d04760538101011a002c54840a7820209d4046c101018602943b3810101861564052806704de506c23f8dbd01f607cc080800b070e18d407380d302c61eaa033c10100ce030c052826f08fe36f405a80670202030c0ff941b014a02bc05b80fb070e0b247da918d06ae49145308817052a1564073814d060e029a033c0b700ce016c0468101099a0474135811f863609d208ec4f102020be407d81f3011a04749228559016e11fc005811f04d60f6415a82230d721f34257411f811a1334080847f01f60be40f9811d248a08749068067016e05240ec85db1689023605b80fb03e6052403381010f86016c0cd84d880cf02dc03380b5015e0db408082f901f611fc929918d043a29849228121023e0e7c1b382ad09e9019e1b6810105f200ac07d847f00ce02bc05a9253231a08745309245031a0a541ec828880cf00ac2ac847f06da040403383df118202842ff84530ad6023413a43658b1246c42564361927649121afc03f25c90d66b1d93c70a310d4e4ac8f4714dd0d467c78f6b08623dd2030c00101a640ac1d5806102690d36005943b167d0d2e50d8129167d0d0656b8ac90e2e2b4a109cae10b9e295a0f0c4b10286438c01f834103c2114410985d6868312c40a18083247a400439a803f26ba04bc1bb8b930306404c06c91d68427020c91e867d025e084c02680d3283610042998eca8427020c91e81f1096200fc9ae8a3101b206dc18b853309ae41d42398212866b2c3c4948b7c866731bc7a6431986620c6474f4327a546110a0c2c12f03090c461418daa85e72ce42be8a7285bf0b7c005899c843751e418841df81b2445a0edc9ff13420df450f41559d163a1c22f8e7e829300fc42f4035806a3932096c9f105ba254a052c0a50292002c0ef85ed020206942dd857903b60e1c10d89a502aa4914096414983be029400581a50b7616dca0d8d37029211fc700933d0bba0d9404b414983b606942da85790126029400593a51a6e13342ce83fb09ee4da40e88149243502960ef80a4832f00f413540a5814a0bcc01e819685e70c9c2ac81a5014a12242ce812d05e634da197d23d0a720862193c48f014b017c0d285bb01490c8e2048dff0643381c22f8e02863716ec1408297813e09941c6409f8e0e167c2b58323013e0ad493d9038813f027c191801f063a167c2b682971d1e528c18d810314c203ec56d83af054e3e1426c8b388637027c1908007063a15b45d582a706360c3a04fc323003e1c1c18e856d0b7635a49438367046e015c04f4323a4a60c8418dc221000e167c2b6829706364a1c8eb836709ea13dc0aa86b3222e480a190c2d10bd90c6e1ad831b063b0f3c383431b8626473c6b4811f14c20b5c26c8c1f191a2ce2052c0a5283609ca168c2d10812001cb1d805f04e50b460058083018216ec0d288c7000e020c323874100163a6ca3c92df13da017c16886690e0d0b468d6928705a10c56204827286170f3c99e430787e60f62182c0d3000240ac181c06115b108961129382860345cca6340df8dbe037a054c36d01520a345ec83351c9e10cc72642ffa446039a173c99305ce01cc038894885cf256c03789b08313001c01e40e781ce231202aca171ae2172201ec2e7020200e4491959b29f602f40f891fd1166014402a804f004e062415b91eb0079039e39080e685fb0714988416382c6105217dd3730d564dc2179c2b701260234a9e86d12706307209fd28f027d058e31d816285db0b346f882ce85d7002c5ca8db715510aee00589df143a04a45a0409f813e2452156c2ad0e461c6c27489eb08fe13da156c2ad250e4d04268800b15461ca415d810111a50aeea5180d3041a0ad496b42ada50e1a2438d8723011a19cc0808418854f24641538333055907660ec8412849b07941264267857223dc94683f284bb097404182670a6629fa133ca7314fe14b453c8a7f04ce19cc2788a7d135e29d44ac81e90e6a296c33c853700de29ba155c1c502324c4a133ca7f04ba002c2e88267001629ec53e867303ee296a133c0b71fd109764f8810d0a7229fa086c25d14f227c4292853504ce29ccb1d847f071a29bc53b800b0bda13c43a186cf021a27ac33988d284cf27c429a8a73135e27c429a826714de13c453a895900de29ec0668a7d0ba21cec33991c684cf29cc4ac8a6f09e226bc53a856f08fa29c212ec52f13e1077e0d28d370b6e16d41f941cb9132122a0adcfc504ba09446df4109a7e2315a07ccb430b9a2f0a06cc0f901b213d207fc477091103e60d881b7268624ec0d580f9055602c448d930101b20e3415d8087091103e626a81b7127606ac05b8109015a03fc5278159070503660db893b01f20ed406c82ab015a03fc45240d9876a06dc49d81ab036200fc9ae82670396056c05680ff03be030c06c89db0705099e79080f981f200fc278935d036206ac0db893b2652099c0ef40f9816206dc49d80f884cf0e1c99f838d0d5a4f241148266857713d47ce83ad01c60b220f1c06f0e92201c21e41b38ab20f5203cc07901060aec02f82eb100a030203cc2bb00be0bac2048079000217b411c944f0fbe4a5c1eb81e3070e06240cc82eb100a54540da81b3162211e41cd41b3868a4f24163822f094e))) (q (ReplayFast.packedGroup 6 0xf1204bc7cb169206a490d92bb075e212c06d8839292e579410440899276018407d80b70206052405780b5002200ac08080c307064634530808902e2065490d80e709da0bac1d482408113018405a893b015e04041c1918d14c203ec05b810302920044015801f0552525c04481a909b206547c288c08113018407d80b70206052415480b5127602bc0808383231a29840ba801f1692004400582bb02de50ec95d884d244a523c2c08a20810b01840578011003e002c15b93cd0bfa0a1c99687470e61004604b8387003e4f9404480eb099a018404b83b5010a020c1c6838701760294008802b003e040408983f306aa089c1b0817b01f6040c4a18a07059503ae0428107012e0e341c38089014a04049ad80ea810b007c27c809701120e341c38729022608a40ff871d017600ac0428fa88227025c1c68089014a1d42083c061012e0e341c380890022041a05dc089012e00440308387071a02ec083c93f0bde08840ac8a508177022405d935b012e0e341c380a502020534075c41900c202bc05a8089012e00441f9893b02b225845308227269a32a205dc097071a08e41c3808301120294008836d0cde018414f802b003e002c25886870d1210740a680bb07e624ec0ac836b0452089c05a82af14c20d8415b8fa90516064c083860309da23041ed95b3174e203c5a18a072392110491c86391a3102ee04b8387003e4f9204bc08900c2002c14880970ce602ec02d868901d616dc2f340eb803e13dc05d800b012e047c70d808900c20a44339805b0d12119c394802b003e0404274848511a60fec22581248177025c33980bb00c203ac49f80970ce60a4404481010016016c3448267251a09e497694cf00ff29ec03f8ce481d7025c33980610522022408f82eb01d6044a08fc0970ce602ea075c67305d613540ea409781120294ac64089803e13dc044810100c219cc1b68097023e4f3a04bd253011304040448083114a016a044c061242e018418e8163001605dc04b8a1316ee2e346a486a10a5e022204bc17702c6061c0bb801f1692025c0b1802b0202002c5d288a509ee155c075884f1096075444c87e1057647342e7833b06525554a928711031a04a41c989d0831b283c8eb86f508de4e4a0c3c18713c2007c5a48551109a48945bf860f143d061e2978a1e82ef007c5a484b102c61b7c0058b35138a23fc47d89ff168214bc9218b43109e22648e685cf1ab6262434c869b0b22159a044c73f011105660ac829a82c7058c041801f02df0d2c4ee4163861a03ac0ea415b85661432075c2070e0d02ee01594a280c3007c05d89dd02b60d2c0058bb915a603ac30880611d1502ee05d806180c2048604193e8817704844dc800b13be18444e280eb0056007c080816302b62d244d0852f017608b435041639372002c4ef861101d63a2a090c12102b627fc556800b168207ac075802b02021844297904d1bda02ec21b8b3482b7020c030412180c2002c0909507177e5624427884d0ef6489404188ed227e2872090c12103d60184885884d244a061c0ad817703d6442c427877b01d6018438b816f0106287a0adc1eb22162134912815b024201840c38349107e058c58986190bde0e320bbc1eb22162134912815b024203ac0308073030e1c5c53e8349107e05dc5904187810654440ed415b8242002c1c3918502b6058e075863e82b72efc7178b6e8243002c56a81eb01d6549c1d340eb80c2007c0008f432056020c1d593fd0a5e22f456b406180c22d140308f43001628e400f8b3f0a5a41a2030c01f01d6083403040eb82b60484075800b09d640ca0adc12102b61a9c00f800b09d62ef453f8bc113c607ac1b78b73144a002c5e086190c3a17bc591415b803e2e5c0ad81210786002c29681eb25c21c4c303950682b704841e18615003e002c4ee89df02b61c4c290415b93ba14b430a8d6c8243007c56489b906062b4a075c36d0202002c452866f024213ac1b68101114a19bc0ad80eb003e002c59f8bb917760f0c0fb85cf171503ae000800b01d6061c5a081631389061eae880eb8a5a002c5a189e1177e0f0c0f580eb0e260a920adc18702b62f0a0c3c01f177905de30c85ee82b7002c4f18bc10c722e42090c01f00162b54090815b15b22b5c56989b902c714b465687151ad9056e00f93af026a0eac81581eb02ed048600592e2823b029406140bb8002184427f40b3a74e214443281010c1a14c4152866f0e261dc42e392cc815b18345e140a7844e495a04bc01f090902360ad93ec8063249c537401f803e0e3401840858bf6039a033c02b1bc900c600f847f0202002c2f68067015e02d404684530ad6465c04b8085006216348184085820211fc00f800b0bda02340428067016a02bc229856b232e03ec0f980d30ce6075c46940978016007c2e8408d8056002c00f85ed08fe040404683af114616345d8836903fa1eaa046c00b0bda00c42c683fc810b11fc9d98b7a80cf002c00f85ed08fe040409b802b00621634a5140319bca215c9be401f81f607cc23f8101001608e4033808d0f86029c018801f041a17bc8e192d71b7a16ec11186d9034a4e54929912b0109007e046810104d6029c2dd801f007e019c046810100162a440d2809705b60afa04bc067014e16ec0d2801f016606cc1ef401f814e16ec03381f3023a15ac91b8097278a) (q (ReplayFast.packedGroup 6 0x1d843da87bd01b6037c07084091bda378c22d82031bce2c4c9179223089a4dd2070c01101a6013423e8b8314de26044e9806d0196009402e80f50eca1ed43b087bd01b60fac06fc36d009a29bc012821124e6098458985c72c8d036e0088981004a013453789d300da022c2c68dde81a7034c026858c81a7274c0698011130201745c5804d14de0094036808317221ce49db801113020134537806d05f9034e0088981009a29bc01289d300da03c44e98a13002226040268a6f0eca1dec0d08b3480ff01ac00d405d83d2274a026c04d00fe1a3c5c293eb1722009402e407f809a01fc3a2808916260f9c23e8b830c3e2cd45c78b9100162604488890d09e2274c0328b8680ff013403f8007298a13e442d8b8b001626040f693eb171e20ac5c38b3517221cd401280d301b6547c7a589d9162603242a540dba55a2e3a069c1bd0a3901fe02693eb166a2e445c7800b1302216c0038b77244e1b1403f8b8b0a5607b45c294c525e220ac5098b87297614743c6932480ff01343a28089162611f45c1861f13a62e0c5c88b7707c62cd45c7800b130224444868065170e2e449f5802509e22e14347805d8a6641aa026c07f000e18dc4a0800b004a2c4c4c080d30106218c59a8a13009a189c5c180db10b22e149ac85350ec601749128b89196209dc5bb40db800e0a62069c00b130201fc589802501a62e2c16a824a81a7002c4c089d303d201fc23e8ac900162e0c4c08b13004a01749ac8b890ec2380435987bd023609640c78b768187004424740bba736039a05bc1231bc902d601590e7220a117c87f40b38016022c0038924815f002c045800729f602bc23e87450c96254408c83ae815f002c204819c814f0d140a54097831258ea044c007254501fe003895480bb2e0c0129337257e4d62026c1e5142500c6443892b086e4432012c011004a01741c6802500ba00c402683eb14dd0136012805d006258ec18a4031804a034c02e8137006201345c8403180fe009402e858d01160004018828f014a13e4258898114de2e3c4e9806d1c1236c46ff867926ad00c6012805d006101fe069802500ba1634314964701260a3c23e9557075d013631488632522029414b4025809a00945b48b8f0d3e2e3439d8a0b1302370417480d313a607a40a7807f166a2dc45c28089004a274c59a87751b82034c04180b3014e284a044c911121a26045c883b916ee4db45c1861b00ca13c45c3407f8fb62e2a026cb8d171e1cec0128b691302370417480d3166a02bc5c893eb07722ddc9b686d514263d2c5e38b890622483436b857b043500960698dc105d2088401280b716ee0f8c05a89d301062e445c78b8d14d22e0c30d8911121a260459a8065170e4f242788b852c1604bc06f402581a60ba41108981142601345bb89d3004a3524241885b02d205445c393c920e6022403f8fb4804b5864509804d05d2034c11089d3032e2ddc17480d314d208844c0836d166a00940a88b872792055c2878312809b370406982e904420a1414182cd059e0bb407089d506be4fac24180971452013205bc2832c52276205ac2e901a629a424640b3a8060f3c36881c903a609049918cf10e0102be041805d1b82034c4ea836d1426274c053c98116ee00940a78b6880ff029c134807e814f0174053803d04d9029e0418a13166a034c11087750776075204bd1fd040101fe03f805d01a60e1c534848880ff09d4041947a80c34d7c13a405d81a6001c314805d10c6083a02ec0d303f619640fd8b8b01a618a4003801302da531402e89d915f62e4459a8b6912d22e3a02ecb9116ee2cd45b483b9171d009609483b702d1007e4cb82a88023009402e87290e360044544801f154200ac157926680bb0094080841900c20404012805d012e249c0058a7b003e19bc34b867314fa2a648cf889f13e2079c53c4061816e018202ec02b0b46009439480610202002c1c6867308ca01fc9768a5b00c202d48c3820700ba0bac0ea407f802205c41ec810100162294339807f2049025e20c838c81130f640b882a8810b2c044e1812913f901fe532807e804b009404b801100c202dc00f808507b20ad405383b3001602243a385fa804b0e1c0088061016e02141ec80970afe02bc05a918d14c20e640598024812f018404282b5002202dc1ec80fb020600ac080800b014e486c04b8387162202cc0ff836b01ce386c08e8af28167004403080b7010a0f6407d8103015e02d4080918d1622298440b90cd269a3f9c16440a780c2065437c8dab14c205642a34097810a0ecc90d80898022018405b801f169203ec08181490056002c27695b3075e0cc433981db2a0e2e5c1a68b4327ba02cc5b14085810a022404b8061016e00440b8893b015e02d400f8101014a02ec1c68387231a205c05392448177018405b801101f6040c0a4802b003e040405d81a924360ebc276832d138a0aec0b38b98812f021404b893b00c202bc05a80110056007c00583870e8e4634460815b14c1025e04480850056040404b88c1244611bc42d80a50871025e0158e908113021403080fb016e040c0a4802b0112025c74882a900560404061816712fa385422f8e1081870a4c4e240978112018407d80b702060524008802b003e002c3e5943b0176486c04b84ec8177018405b801102e204040ca94c32bfa298441d826b0492) (ReplayFast.packedGroup 6 0x33e08a804908220e3411c802312960254001804d018611141378177000a174c11b86b30e86170c58280e6812b0e34011804d000601d42e9406780920e34011804d01861114001826f042208e408a8193249201d403381ad0ba6252a033d6051351008e060804900062474222838d04de04540c08239053e064c0bb806722d208d46de9249135224bc105834506ae0d3c26d879f0f8e207401183f30d1e03b491084f10351008e502870b058e491c961901c800704540608049030211141c68239053e05dc1b685c7014a09948a88023012a082c3cf87a52332218406790571fae4e540aa9051067a117c45c86e71f2e410c83e85650c9e12b433f8c770e76187400140cf9582039a04acf2d1e460f0456083a4804701241c6800701860304052915104ca04540c0844504720a7c0c9815902ee02547968f071c8a3cbc77b85f7004650bc2788146812b0294105879f103a052c73f904f012a50bca1884db019d052e9ca9306812b082c3d3875d0f3e46643a5904d1f9a39fc8218f971bc641f42fb83f100961e749028c771176054c0be8165092902460e79592800b0ae40c980c1071a012408a8239053e0584002845f1e5100160c980c1053e04541c682390092058422f8fd3123a0604105879f0f6e117c2fb827f04fa001404a809107c63a1c6f4814b16b9058648e8181197a3c8c7e68de31cfe412c10585f70f3e1edc13f8005012a0244573814b946a05940b0849281fb31f46a740bd8472030414f8159209a3cb498384450eaa520c137407581820e340248115088a09bc1e78239068a01ac1ab80e7017a0f4c1638075129502f69d983f280eb117c9d98307272a407c9954049818201241e7800b00560e3408a819302b205dc222807504ca0274b0c8312813b0294012809d03120bb41c3409d813a2be203ac0c100920f3c005802b071a04540c9817704de009406180f50e8649ec0c48d4f0fb21bec0a68074813b1df4482845f15824b1cad9833d09d9026e05e81888093012401c838d022a064c0bb83b306da0f6404d809d04ca03f4a62962500fe3ed403a8dab07621ccc0d4817502962cfc96789fe8297052c51093091779052e066814b143610bc50f414b840a236a07ec36d157a05b204ec08704de029455e809c8137026c043826f014a027405ed27b01e902760b781f703b206245db8168813709940fd836d00d63ed46d5816f043e07dc0ec818902d204a40d181a72a2e2eca024c02b071a0454060819302b205dc05e809b013a0284024814b02e2098c132876701fa53140b781f7031204a42764171859a1114043826f02de07640c480a5030a13c40c6414b817a052c60b88ee809302f404d838d03260db4024814b11de350c1aa82cd088a021c0b6c1f703b206240b695e902d1012605e809b071a064c1d98049059a0db40b84049817a0e341318265041a01220b8c1fb02e2087c0fb816f157e062207ec3d901fa0c0461440cfa08e2bb4a3e40239e46131479685911b5a0ecc79283c10476033c3f78f1d233207e4011864d189d02ee07a927b031d004600880ba847b00441a9422780220d620f0c01103c104b6008812c8447004419a421f80220cba016c0110059037600880dc827f004409f40ff802203fa009c01305f5011e0088046843b00441e4421b8022521a06bc01101ad0866008838e841f004c8ba420d80220f1a06ac01101a90826009825e8407004411e40c5802603120eec01103b9080600882e6819b0044066417f802205fa0ffc011131907f600882bc83ef004410c41f580224a9a03bc01300ed07ce0088a3283df004ca1941eb802211420f3c0131459076e00882b083b3004491e41d780220c220e9c0111241074600888d68393004462341bd802258ba0cec0111965066e008889a832f0044b184193802219a20c7c0111215060e0088182831b004460f418980222eaa0c3c011256d05de0088e9a82e30044809416f8022360a0b6c0111fc105a6008900082c7004c4df415b802253ea0acc01128f1055e0098876829f004c8c640bf802202fa05ec0110179030600880c0829700440fa4149802225d2014c013005104be0088958824b00444bf41238022253a08fc01112d904760088982822700444a6410780222602081c01112f50406008894681f700444c740f580221222078c011132103b6009940704de0f6436786fd18ca1a2434389ab1b89004e008801281d741e458f40e59c520c64199408b81ca0044947808b00721fb407593b3043e00540138109056d03ae052855b0fda22cc02780510c8a1564008947b2b36009c7cf82b707da12245e88623064d0396008928f099a44a42ac80a50116039413680eb0d9e1c1408d8b4e81d7133434740e58022029425140419c22010470a40df809a2e3202ac3250551010622f802b1c15002e005870724f20294431400b81be001c3a080ed10c62f9c313962505fe037c00388630c4e096c00580830cd20394020805481cb037c00380e481bf0e34b1d800b01063a6c33480c101be09cc02095ed00aa47cc20494c480ab1d040058013263a168442c868705ee01541f940df8e82038437d80df068503868f9831b2989037e05292a281b7085c0f78f430756218c182407f800e01fa069c4151c7d0176026801101a6022c23e802514de26044e98b8300ba01b406580f50eca)))) (q (q (ReplayFast.packedGroup 6 0x2cdc0a489c5011203dc248408988fa2cdc0fd8149138a19cc5a189bd0921007604480c301122cd405d8b39261e14d400e4089833203040bb814903ca002c5a280d308fa2cdc9ac87610ec6204c41c922507f21efc5978089173e031a044c6db0e8a18a414183e12546022418882cf06ba197a069c00b168a052459f91e101922c049b581992982075c59f852f0292002c5a28b4325e24e9c597884d0506489415b83b30006523c00d81c1138a10ec52d40cf967e033c1b98149138a01bc9fd8851232203bc06781490556271205dcb43029213c459d89c51682594c52d80bb166e2cd42ef8555160229a459440bb938a13c459d8149098e2cd204dc09b0c5202ea067c73d1685027e2ce809e814f1c6405340c581b245aa05ec0d9022902ee0a68056817307a40b540b784420312057c2a30ce1029e3928214814702d421b8040813b173c0124099822601c44da40958c1a277a043c18903b219e40b44081811609d203fc02b1ea101961499277007e08ac9724057871a015a02fc5c109dd015e015806500ae017c16e82e114f629f40648063015e56f406a406580ae017c16e806505c229ec03f800b14fe009411387ab08721bb4018407f80ae017c16e82e114f60b440328137056e01fc52d8f9525622e041498317074658ec8ce86490c8e0b0c139407f80ca04dc15b91ef01260a7202fc12f00be066c03f82d101e101fe0cd805f00ca02cc08c8101014a00940398e091c0e1ba4020405f825e066c05994ce80af047c52c805707d6063c02f80b30491015e52c80571566020403f808705be0dec191408780e2009203fc18f00be015e02b8081031e153452c8025201e01c42ea874103fe14b4036d63b1c71015e0c78a5901aa020403f805717a21b0401281b900e217540694057938601fc96f80570b8e4f1c0368a5901aa063c0408745001607fc39a8d2303b62bfc278855b0c8e041203fc18f00fe002c591407f94b201fc5d0806d01021cd469181db071a4f3a036c0d5031e1d142388a592c760e2c124406585be04dc032809501060f3403682dd03fe049407d83b902060264032806d031e04dc04a82dd01f6020c0ff83cd024a1b141f381c900fe021c30f8111023901b609b809500ca0f340364099871a1a8a036c083023e0e34840808103fe2c3c03f86790e6a0ee403681e9161614dc35181da812b063c0058065012a0b744fe8065012a0b745908065012a0ecc0ff838d0146076c34e8099013a227a051c2dd01462c2c33c837b23ae027417a87d3113e1aec128833e81470dec34f809d113e565a04ec77f05ba06844e1409986f6565a04ac137012a02641e780f081370b444314099831e002c1ec409581f6019403f809502521cd433c806506f600942ea807302e502560968122810f1cd434e81cb04f501960c78087026e27c404183cd14fa29fc33c8673135e0e341d9806528120352032ca7f14da0f8c53e847d025e296447088dd119229c4351861f00ca29d2043c38d031e066453e8137010e0354b1d89af0ce62c540948a7f03aa11ac8e080e104e5021e53e818f010e002c53f87350cf206644d780cd0ce604a461684f114e9021e0c7819914fa04dc0e8867b026206441e78a6d02f204340e881f309922d44417879113f501fe08082dd138501e6339838d2c7617442f6823d1c0901de00182b680eb095c6bb933106c9019e03380751e920cb47ab4075866e0cc485740679d96395412381d4809338043a187050d9a486c383941b004a039a01ac0c100060772011c09905a600d2002c31f1d25000e0028023000607ec1c64003871a00140018023090a01240d780d9036a0e1c013807f01b62bcc04380b901622ac452a81e7142a00a2024c05f004700140118137056a02ea011c04904ca09a40118409014a000c05883cd056a001406c80a301ea2ac493d80e3008e474c04e40498006008c05880b9079a0ad4002808301b2012434780f524f6088c0ec818902d20ee40c1814f1562019c26681e680930124033c02700d501260248003004602c400280d9014600ac55880ff11d60092024c023056a026c0024023800a085c0ce94c129e601e447a8386800b008c02e8005004600ac0018027016e37943128bd108421212011c0050056000c04181af004e0124050809500ea1a3c32b8d37004612c490d807708d22b0c2398ab101462b8403340a38172053c1c340959bca11bc07a4075800603640159395004e0014041819900ea136404a8ae1079a0b142e94095a09a41b46f693d90fe648340538f9a80eb2f3c57b907080cf0dc48264027804e1fb2024c02b01cd008e32b9222800b000c02f80c3007a036401581af036a17b4a278093000a13d407382ff184a028423980790172055a002c239014a066426c84f1094e01e41e68387239e0d1411782f1058d000e015844500920e3411c811501820a7c1b680030046019c05e80cf0cde0ef4002904d1e5a41b46f69055068e4c1c467812b1401001600180c1088a019c024811506da0a7c05e80cf0cde0ef4011838d0472064c0028075012a0f64051865701d90016001844501820e34011804d017a033c002826f009208e408a829f032605dc11b85170ad215cc2ba85c307e61a4c2e984b107b203b646f8dab260e116c90d8f26817b0e340118445000609bc024811502b205dc05e800501f9) (q (ReplayFast.packedGroup 6 0x168c18d80c0806f004c92c8060805b1ab427a8013809e014402c802d014a00f401b86890d0e058c92980132102061c03b82e1019201f406680f30ec21ef40394037809e00b402c805d09e200f4052868900fa05dc2228037072e234c024405da83600b202cc02d014a1a1c344805102c61d0c045838d070e02dc1374053811609ba027c07d018100b60158707040e01f40ac802c806f000c03d402d8e861acca4984d90cca480a00ac04f16fe014c07d802d143e09345e1874301121e5c00a8ba30a6a04c40a182a90326000c0ea8e8700b22f9c02e927b143100560168a1f009e1e5c04480fb03ca00542788bad13c20544094819f0f161decb068b8e805b013c07d805300fa062c4f08bc3015a07a40479219011203e405580370162028415a901101ca00b4590830f26e2018a058c04f00a601f4056808f01f202ac0db8037831648640f8960f2686077c01f80b10e1235a4859803724a502ae9d7801c802b013c5bf8179143e0054047c07d17862e8c2998053015a2e3c987840122490056029804f16fe05e450f807d178627840dd81c1038603ec0478b9b00022b5c5c7806f0156049c09d813d01720174319801500c502aeb0780a1004e0ad404d901124f64202047c46900a1013e0ca86db009e018c02e93af062214542a38221038d013e027830b00022b5a027c053015a0072000c29f0182000400e8615009d01ce41b82c0809f020c5e180ab00e6020c02780f11722177c2aa8b2316e6023c1b6810b17e229a45ce80f7175d02ae04189e28143000cb07407380a2020c4f180f1009e01940398a6916e600942aa8bc2810f315c1c44007800e021a04fc00701d502660038b8c812b001c0f04091800e084a046c00714f501ee003842480f3001c56a4077800e541a023c007008d01ce00381f480d3001c2e84065800e0762031c0070379017e003816e80bb001c0b44057800e2c7a029c007177d014600380f4809f001c5e0404d800602f40df404b809600a601480248097001c06180830365011600380dc8087323400181be807b001cb1d838d00761194493809f049100ee00380788073001c04a89e2806f053c1b14035800e030a019c007031900c600381f7031a05a43e08188805304d481580431e85004600385ec801700fc00880e70142074c0059375036e06c40d58231043a02ac0848473099e19b44014021863e01ea00ec021003a37b4796963b047200a425884d309aa133c826907120c600dc0179355004e1c9a017cf2d004200a426a9071003a37b419c813f207d00a60149071076a0082014c007003a37b40148f2d003a37b40108c0d20aa58ec11c803b26ba043c363904d0862328425f9068803b0074031808d004202f413a825d20d1007600e80211e5a00bc82680a520e202f4819906904a612fc2ec402fa33a008200ec01d209a1f24010401d80c60ffc7eb802107fe00740734021804200ac017906d00623f5c2dc82811586039a018c007004237b4015802d005e41b40529071209a3a2c7968759047e3e6c11c813302be4082017ce8b1e5a00bc19b903f000600b2017c02b209a3cb40108ded083e4b62016c02b000e00b481980211bda3a2c8268fd7045a41b4796813920c624bc13585ec805b3a2c0108ded20663cb41988253165a00846f682531d16059c0529071281a050425e80450096418ca1890548043001c01e963b04723a2c8368f2d006600b43fb87a9012221e419b8021207d00b60ad906d1d1600ac826841f01ce522460c9054805300f48364021853e035a00ec03f0142074c05f94610461006e14682451f21002609780730201001e003963b0012001c1c6400b8142080c0e9802108e609c2004c0090036001c01582730b760694034800b005a378a005c009003600ac13985bb034a01a40058ded08be37a2005c007005900260038673013600ac139800700ae18a4a60801b014a0ae40058637252200942c380092ac64324a5f824f005e1e8c3e282ef00de430c04c4009826e015c4e682b505060024016401b800e18dc00d8025124e07f408c8f470135006e015800700ba19cc9be400980ca0c5a003c0c70012001c00e826f009a4c3c00d8bd103f64dfa00ec03504c600e405e8003000e056c4428077039a234478d805f003713e4004c009003a02f400d401d9062002600e80390062056c01480531e36013c02880b3000e111403b800900bf2f440f88f9f1455002600e803102b602cc03b8445007200a400394c5090a05fc27b80092976315a018c885003b00ac00e8031019e039a018c007009a12146f28bd109e2051200ec00703f6002c026801b0006032c00e803101a6073402f8a150592083a069c0030d4a282202fc0072826017c27b401d81a611bc00d800307b60072069c1fb0909033e003846f0c6e379406f40cb800e036a03bc07729e5031e059801a81770cf40ea409b864200ac6ff4089803a022423480f48113022459b408f8b9e1cec047888911424eb2047c76b0f021d240e28f08811300745a08b43166a173c0a489c50bbe15540378b01165229a40cb85ed011d007600e80cf1669007659a8149138a01bc0448b39003a026c5a2811903f61a3caac963b071a382200ec47d166e05240448b390802271406587450e92078c3b085c7102653149518b01018e4cdc21f8b3d25ba00744ff408988fa) (ReplayFast.packedGroup 5 0x3600d8089001a002c01380d1037e02bc05a96410c760232006c001001a006c013823911ea002c044803b011200e498382d8801b002400f801b003212c40068017022e031200bc02704de02942588089008e06fa006c4b101121fcc1a7860b2776005c08b935d001a03f200cc00b0112006c00c8033814a03440274019804e008c00082390112007c00d826f1ece090c10586a50f424c1c3a68033066e39fc00c8ec51d9e0b8c766403b804e0344051870c806700040138041016a2d1c87482e321bd007e00d80010016007c052803a803f009c044801f0136075419b90ad016a10dc5428df70982019a00dc00b003600cc02bc0a5004e01aa019c01b014a009c13a80088037000c00d401d804a026401a801d001e00ca00dc05701120a3400d81d508be0b9202bc089051a02ecb2140278016009c022c08b006900a6022800f0051009e013808901a200ac027c2d92c82117c9654049867a275a01fc1eb007d007e195801e807f0d0403c4005800a0cdc3794005800a0aa201ecb21007e2c5c02b803d001e2c8c39b86771626173c04f80490a661bbc388871327ed00fe590811f138607a402b803d001e2c8c39b84f116262c642e7806f2102471a01ecb1d007a2c7401f8b22809322bc43288ad1132482201fd081023e2c8439e89c301060214a028b12807b047c5908057007a07b4044908111e21c543ff403d80ae00fc4278899013a00f201fc1ed18f500f639c86df193e214443280070dbe1ad438a809f259900ee0058012807302246e8920d002d00de00581d4802b01e40f595270681002e00a800b024200a200ac03f001202f40448219014a0054418826b04360c5c8c381170e110056044800b006e005405e8009012e09ac9808114806f49ec028400b8056002a019c60d17210056019809500bd00460688e56801300d4008803b001220a40834009807601c40044011801e00440348037178600545da852300d900deb1d803700760dfc1c6809a806f01a4008800f007238fa00fc3310551006e00d8f4d0176437200bcde101a2007a009c2930111003e027800f267a004c3a187050d9a1de2009c00f1c02003c38380130e861c1436586910b424d0401b8017160a406201bc38d002f013c007807d002e1c1c0ee80a50ecd005e02780870c5a003c3a18051044a18cc38382090101003e0018017001e004c83d402d854e0222007c00f002f004c03e805a801f494c009800f02ba13d2007c02d06ce046c3a186ff014e004c35991ed006e58ec01e840500a2101c2b4800d001e08cc55c801722d900f61b3811b05ae0804179809a806f00b41b3811b006e1d0c11481ef00fa))) (q (ReplayFast.packedGroup 4 0x40c2001c0090016001405280030e0e0034044804d002200f400380490036007c37680168023001400182b7001a099404980390081000e001800d801a0014204807b04d600b40098569056a02246468025008e587c074804f04aa4e4c018400d812e0016015801d004a0014137803b2c3e00ca002c0190112007402280250c8a00dc0028003001a004419d80230862117c010401d803a014401a941b00a900d600c826300a2014c01a405180860222020c04100a1011e204800b014a011a00cc4b504e9003600680190169011e0548046803310c400c4057814a323201ec681007900c615c8030800f0ae40034005800a0d4202ac0050469013e4e6803c80930ae40324047800a558a020d383007900ee002888280730ae460e4037800a562a019c0052b65009e0028f2a804700147264021800a3dba00fc0051f15006e0028f90803300147a94017800a3d72006c07f000b0024013800504ea0294044800d0542012401b4005811200340028003002e02940058dd0802f003452580b5076a005a002c239000600ac05e800101120034013817b2796001400c8023003e10dc00d93070c7612c403a86df0d1d007e18f80548037003483f83371d3d0066006802700820cdc18f8d92802f003419c8020801b00ac00f8057001a006c00580330111) (q (ReplayFast.packedGroup 1 0x22400080a50016010a000c00301120014017836d000201e4013803f001e0242002c089000a002c02b40058006000403c8089005e0054a93800f0122) (ReplayFast.packedGroup 0 0x240018005014a012c00040058006000401480188003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40139 : (runProg 6 (evenMask 217) (s40139,get4 s40139 0) p40139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [30] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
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
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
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
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h70 h76 h82 h88 h90 h96 h100 h102 h104 h108 h110 h118 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s40139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R Z7459 u118 118),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5105 u90 90) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1723 38),Z5951,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2744 113),Z6820,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z179,Z3828,Z7587,Z179⟩,⟨Z1048,(R Z5269 u100 100),Z1048,Z1048⟩,⟨(R u104 Z2066 104),(R (R Z6218 u82 82) u110 110),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2989,(R Z7086 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u104 (R u70 Z392 70) 104),(R (R (R Z4380 u32 32) u90 90) u96 96),(R (R Z7728 u110 110) u118 118),(R u104 (R u70 Z392 70) 104)⟩,⟨Z1259,(R (R (R Z5420 u32 32) u90 90) u96 96),Z1259,Z1259⟩,⟨Z2304,Z6490,Z2304,Z2304⟩,⟨(R Z3225 u118 118),(R (R Z7184 u82 82) u110 110),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4849 u32 32) u96 96) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1415 u32 32),(R (R Z5662 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u113 Z2537 113),(R Z6699 u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3439,(R (R Z7279 u82 82) u110 110),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3701,(R (R Z7499 u88 88) u118 118),(R u65 Z29 65)⟩,⟨Z948,(R (R Z5147 u32 32) u96 96),Z948,Z948⟩,⟨Z1808,Z6006,Z1808,Z1808⟩,⟨Z2829,(R Z6846 u118 118),Z2829,Z2829⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3864,(R Z7627 u110 110),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1077,(R Z5312 u124 124),Z1077,Z1077⟩,⟨Z2113,Z6302,Z2113,Z2113⟩,⟨(R u63 Z3031 63),Z7106,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4532 u32 32) u96 96),Z7758,(R u65 Z450 65)⟩,⟨Z1294,(R (R (R Z5462 u32 32) u96 96) u124 124),Z1294,Z1294⟩,⟨(R u38 Z2353 38),Z6540,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3252 127),(R (R Z7204 u82 82) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z693 u6 6),(R (R (R Z4910 u32 32) u76 76) u96 96),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1490,(R (R Z5735 u32 32) u96 96),Z1490,Z1490⟩,⟨(R u113 Z2575 113),(R Z6744 u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3489,Z7331,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3742,(R Z7521 u88 88),(R u70 (R u65 Z68 65) 70)⟩,⟨Z974,(R (R Z5197 u32 32) u96 96),Z974,Z974⟩,⟨(R u38 Z1873 38),Z6118,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2883 u40 40),(R Z6883 u118 118),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R (R u70 Z297 70) u102 102),Z3980,Z7651,(R (R u70 Z297 70) u102 102)⟩,⟨Z1154,Z5346,Z1154,Z1154⟩,⟨Z2154,(R Z6363 u88 88),Z2154,Z2154⟩,⟨(R u63 Z3126 63),(R Z7126 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4578 u100 100),(R Z7796 u118 118),(R Z507 u76 76)⟩,⟨Z1311,(R (R (R Z5539 u32 32) u90 90) u96 96),Z1311,Z1311⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6579,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3292 127),(R Z7226 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4951 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1517,(R (R Z5751 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u113 Z2634 113),(R Z6763 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3542,(R (R Z7393 u110 110) u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z139,Z3773,(R (R Z7553 u88 88) u110 110),Z139⟩,⟨Z995,(R Z5228 u90 90),Z995,Z995⟩,⟨(R (R u38 (R Z1946 u6 6) 38) u40 40),(R Z6163 u118 118),(R (R u38 (R Z1946 u6 6) 38) u40 40),(R (R u38 (R Z1946 u6 6) 38) u40 40)⟩,⟨(R u113 Z2946 113),Z7058,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4211 u32 32) u96 96),Z7689,(R u79 Z343 79)⟩,⟨Z1192,(R Z5379 u100 100),Z1192,Z1192⟩,⟨(R Z2214 u44 44),(R Z6434 u110 110),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3182,(R Z7150 u118 118),Z3182,Z3182⟩⟩,⟨⟨Z567,(R Z4785 u90 90),(R (R Z7849 u110 110) u118 118),Z567⟩,⟨Z1387,(R Z5578 u90 90),Z1387,Z1387⟩,⟨(R u49 Z2514 49),Z6626,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3392,(R Z7249 u82 82),Z3392,Z3392⟩⟩,⟨⟨Z758,(R (R (R (R Z5010 u32 32) u76 76) u96 96) u124 124),Z758,Z758⟩,⟨Z1553,Z5824,Z1553,Z1553⟩,⟨Z2680,(R Z6795 u88 88),Z2680,Z2680⟩,⟨Z3589,Z7424,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,Z7467,(R u1 Z12 1)⟩,⟨Z886,(R Z5111 u90 90),Z886,Z886⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5963 u82 82),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u38 Z2761 38),Z6828,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3832,(R Z7595 u118 118),(R (R Z191 u76 76) u100 100)⟩,⟨Z1057,(R Z5276 u100 100),Z1057,Z1057⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R (R Z6226 u82 82) u118 118),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨Z3008,(R Z7092 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4470 u32 32) u96 96),(R Z7732 u118 118),(R u1 Z408 1)⟩,⟨Z1277,(R Z5430 u90 90),Z1277,Z1277⟩,⟨Z2339,Z6510,Z2339,Z2339⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z7189 u82 82),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4854 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z5712 u32 32) u96 96) u100 100),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2542 49),Z6707,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3452,(R (R (R Z7288 u82 82) u110 110) u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,(R Z7503 u88 88),(R u65 Z34 65)⟩,⟨Z952,Z5175,Z952,Z952⟩,⟨(R Z1813 u100 100),Z6018,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2841 127),(R Z6854 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3874,Z7631,(R u65 Z238 65)⟩,⟨Z1083,Z5326,Z1083,Z1083⟩,⟨Z2130,Z6314,Z2130,Z2130⟩,⟨(R u127 Z3061 127),Z7110,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z471,(R (R Z4540 u32 32) u96 96),(R Z7766 u118 118),Z471⟩,⟨Z1298,(R (R (R Z5510 u32 32) u90 90) u96 96),Z1298,Z1298⟩,⟨(R u38 Z2359 38),(R Z6555 u110 110),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3257 127),(R (R (R Z7211 u82 82) u88 88) u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z697 u6 6),(R Z4920 u76 76),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1494,(R (R Z5739 u32 32) u96 96),Z1494,Z1494⟩,⟨(R u49 Z2596 49),(R Z6748 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3496,(R Z7351 u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R (R Z7527 u88 88) u110 110),(R u1 Z91 1)⟩,⟨Z978,Z5203,Z978,Z978⟩,⟨Z1897,Z6130,Z1897,Z1897⟩,⟨(R u104 Z2902 104),(R Z7041 u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4052 u76 76),Z7659,(R u15 Z308 15)⟩,⟨Z1171,(R (R (R Z5363 u32 32) u96 96) u100 100),Z1171,Z1171⟩,⟨(R Z2162 u44 44),(R Z6379 u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3140 63),Z7131,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4744 u76 76),Z7807,(R (R Z511 u76 76) u90 90)⟩,⟨Z1363,(R (R Z5546 u90 90) u100 100),Z1363,Z1363⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6593 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3317,(R (R Z7234 u82 82) u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4976 u76 76) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1522 u32 32),(R Z5768 u100 100),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2653,Z6769,Z2653,Z2653⟩,⟨Z3555,(R Z7399 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z152,Z3794,(R (R (R Z7562 u88 88) u110 110) u118 118),Z152⟩,⟨Z1016,(R (R Z5236 u32 32) u96 96),Z1016,Z1016⟩,⟨Z1977,(R Z6182 u82 82),Z1977,Z1977⟩,⟨(R u113 Z2955 113),Z7069,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z353,(R (R Z4271 u32 32) u96 96),(R Z7695 u118 118),Z353⟩,⟨Z1201,Z5397,Z1201,Z1201⟩,⟨(R u108 Z2223 108),Z6446,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3195,Z7162,Z3195,Z3195⟩⟩,⟨⟨Z586,Z4793,Z586,Z586⟩,⟨Z1392,(R (R (R Z5598 u32 32) u96 96) u100 100),Z1392,Z1392⟩,⟨(R u113 Z2525 113),Z6662,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3397,(R (R Z7255 u82 82) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z763 15),(R Z5047 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5851,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2696 u100 100),(R (R Z6802 u88 88) u110 110),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3602,Z7431,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R (R Z7484 u110 110) u118 118),(R u65 Z21 65)⟩,⟨Z917,(R (R Z5127 u32 32) u96 96),Z917,Z917⟩,⟨Z1771,Z5978,Z1771,Z1771⟩,⟨(R u38 Z2769 38),(R Z6835 u110 110),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u1 Z206 1),Z3849,Z7602,(R u1 Z206 1)⟩,⟨Z1064,Z5297,Z1064,Z1064⟩,⟨Z2083,Z6246,Z2083,Z2083⟩,⟨(R (R Z3015 u90 90) u124 124),Z7096,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4515 u32 32) u96 96) u100 100),Z7740,(R u1 Z426 1)⟩,⟨(R Z1285 u90 90),Z5451,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2343 u110 110),(R Z6526 u118 118),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3237 63),(R Z7193 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4858 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1452,(R (R (R Z5716 u32 32) u96 96) u100 100),Z1452,Z1452⟩,⟨(R u49 Z2546 49),(R Z6734 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,(R (R Z7292 u82 82) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R Z7509 u88 88),(R u1 Z39 1)⟩,⟨Z965,Z5186,Z965,Z965⟩,⟨Z1821,Z6026,Z1821,Z1821⟩,⟨(R u127 Z2850 127),(R Z6861 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u70 Z281 70),Z3878,Z7640,(R u70 Z281 70)⟩,⟨Z1091,(R Z5333 u90 90),Z1091,Z1091⟩,⟨Z2136,Z6338,Z2136,Z2136⟩,⟨Z3075,(R Z7116 u118 118),Z3075,Z3075⟩⟩,⟨⟨Z478,(R (R Z4544 u32 32) u96 96),Z7773,Z478⟩,⟨Z1302,(R (R Z5522 u90 90) u100 100),Z1302,Z1302⟩,⟨Z2364,(R Z6561 u118 118),Z2364,Z2364⟩,⟨(R u127 Z3263 127),(R Z7215 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u70 Z708 70),(R Z4930 u76 76),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1499,(R (R Z5743 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u49 Z2610 49),(R Z6752 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,(R Z7360 u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R (R Z7535 u88 88) u110 110),(R u65 Z116 65)⟩,⟨Z983,Z5207,Z983,Z983⟩,⟨(R Z1919 u102 102),Z6139,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2920 49),(R Z7045 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4092 u76 76),(R Z7676 u118 118),(R u15 Z318 15)⟩,⟨(R Z1179 u88 88),(R (R Z5368 u32 32) u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2176 108),(R (R Z6395 u88 88) u118 118),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3154 127),Z7136,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4754 u90 90),(R Z7815 u118 118),(R u15 Z519 15)⟩,⟨Z1370,(R Z5563 u90 90),Z1370,Z1370⟩,⟨(R (R Z2476 u40 40) u44 44),Z6599,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3323,(R Z7238 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1536,(R (R Z5772 u100 100) u124 124),Z1536,Z1536⟩,⟨Z2665,(R Z6779 u88 88),Z2665,Z2665⟩,⟨Z3566,(R Z7403 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z160,Z3813,(R (R Z7566 u88 88) u118 118),Z160⟩,⟨(R Z1020 u82 82),(R (R Z5260 u32 32) u96 96),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u104 Z2006 104),(R Z6195 u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2968,Z7074,Z2968,Z2968⟩⟩,⟨⟨(R (R Z376 u6 6) u40 40),Z4292,Z7706,(R (R Z376 u6 6) u40 40)⟩,⟨(R Z1207 u32 32),Z5407,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u108 Z2269 108),Z6458,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3199,(R Z7170 u118 118),Z3199,Z3199⟩⟩,⟨⟨(R Z590 u44 44),Z4807,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1398,(R (R (R Z5606 u32 32) u96 96) u124 124),Z1398,Z1398⟩,⟨(R u113 Z2529 113),Z6670,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3417,(R Z7262 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5062 u32 32) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5864 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,Z6806,Z2700,Z2700⟩,⟨Z3633,Z7444,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R Z7490 u88 88),(R u65 Z25 65)⟩,⟨Z938,(R (R Z5142 u32 32) u96 96),Z938,Z938⟩,⟨Z1787,Z5990,Z1787,Z1787⟩,⟨Z2806,Z6840,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z213 1),Z3860,(R Z7610 u118 118),(R u1 Z213 1)⟩,⟨Z1072,(R Z5308 u124 124),Z1072,Z1072⟩,⟨Z2108,Z6283,Z2108,Z2108⟩,⟨(R u63 Z3019 63),Z7101,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4526 u32 32) u96 96),(R Z7746 u118 118),(R u65 Z441 65)⟩,⟨Z1290,(R (R Z5458 u32 32) u96 96),Z1290,Z1290⟩,⟨Z2349,Z6534,Z2349,Z2349⟩,⟨(R u127 Z3248 127),(R (R Z7200 u82 82) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z671,Z4888,Z671,Z671⟩,⟨Z1479,(R (R Z5729 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u49 Z2550 49),Z6738,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3464,(R Z7317 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3733,(R Z7513 u88 88),(R u70 (R u65 Z62 65) 70)⟩,⟨Z970,Z5193,Z970,Z970⟩,⟨(R (R Z1839 u40 40) u44 44),Z6107,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2860,(R Z6878 u110 110),Z2860,Z2860⟩⟩,⟨⟨(R u70 Z290 70),Z3882,Z7644,(R u70 Z290 70)⟩,⟨Z1129,(R Z5339 u90 90),Z1129,Z1129⟩,⟨Z2144,(R Z6354 u88 88),Z2144,Z2144⟩,⟨(R Z3094 u44 44),Z7120,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z485,(R (R Z4552 u32 32) u96 96),(R Z7791 u110 110),Z485⟩,⟨Z1306,(R (R (R Z5535 u32 32) u90 90) u96 96),Z1306,Z1306⟩,⟨(R u38 Z2368 38),Z6566,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3267 63),(R Z7219 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z720 u110 110),(R (R (R Z4941 u32 32) u76 76) u96 96),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1507,(R (R Z5747 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u113 Z2623 113),(R Z6756 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3519,Z7371,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R Z7540 u88 88),(R u65 Z127 65)⟩,⟨Z987,(R (R Z5211 u32 32) u96 96),Z987,Z987⟩,⟨(R u38 Z1929 38),(R Z6155 u110 110),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2930 49),(R (R Z7051 u82 82) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4191,(R Z7685 u118 118),(R u79 Z334 79)⟩,⟨Z1185,(R (R Z5372 u32 32) u96 96),Z1185,Z1185⟩,⟨(R Z2187 u110 110),Z6410,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u127 Z3165 127),Z7144,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4773 u32 32) u96 96),(R (R Z7838 u110 110) u118 118),(R u79 Z555 79)⟩,⟨Z1377,(R Z5571 u90 90),Z1377,Z1377⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6619,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3351,(R Z7245 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5786 u100 100) u124 124),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2670,(R Z6789 u110 110),Z2670,Z2670⟩,⟨Z3578,Z7411,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z165,Z3820,Z7577,Z165⟩,⟨Z1025,(R (R Z5264 u32 32) u96 96),Z1025,Z1025⟩,⟨(R u104 Z2013 104),(R Z6203 u82 82),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2978,(R Z7082 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u70 Z380 70),(R (R Z4328 u32 32) u96 96),(R Z7719 u110 110),(R u70 Z380 70)⟩,⟨Z1239,(R Z5415 u124 124),Z1239,Z1239⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),Z6482,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124)⟩,⟨Z3203,(R Z7176 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z621 15),(R Z4819 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1408,(R (R Z5656 u32 32) u96 96),Z1408,Z1408⟩,⟨(R u113 Z2533 113),(R (R Z6695 u110 110) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3433,(R (R Z7268 u82 82) u110 110),Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5077 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5899 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6816 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3642,Z7452,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3652,Z7462,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5107 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1736,Z5958,Z1736,Z1736⟩,⟨(R u113 Z2745 113),(R Z6825 u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3829,Z7591,(R Z188 u76 76)⟩,⟨Z1051,(R Z5270 u100 100),Z1051,Z1051⟩,⟨(R u104 Z2076 104),(R (R Z6219 u82 82) u110 110),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2990,(R Z7087 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u104 (R u70 Z394 70) 104),(R (R Z4426 u32 32) u96 96),(R Z7729 u110 110),(R u104 (R u70 Z394 70) 104)⟩,⟨Z1260,(R (R Z5421 u90 90) u100 100),Z1260,Z1260⟩,⟨Z2318,Z6494,Z2318,Z2318⟩,⟨(R Z3226 u110 110),(R Z7185 u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z643,(R (R Z4851 u32 32) u96 96),Z643,Z643⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z5709 u32 32) u96 96) u100 100),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2538 113),(R Z6702 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3445,(R (R Z7281 u82 82) u118 118),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3703,(R Z7500 u88 88),(R u65 Z30 65)⟩,⟨Z949,(R Z5150 u100 100),Z949,Z949⟩,⟨Z1809,Z6007,Z1809,Z1809⟩,⟨(R u127 Z2834 127),Z6847,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R (R Z7628 u110 110) u118 118),(R u65 Z232 65)⟩,⟨Z1078,(R Z5313 u90 90),Z1078,Z1078⟩,⟨Z2115,Z6306,Z2115,Z2115⟩,⟨(R u63 Z3037 63),Z7107,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4534 u32 32) u96 96),(R Z7763 u110 110),(R u65 Z452 65)⟩,⟨Z1295,(R (R Z5463 u32 32) u96 96),Z1295,Z1295⟩,⟨(R u38 Z2356 38),Z6546,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3253 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z694,(R (R Z4911 u76 76) u100 100),Z694,Z694⟩,⟨Z1491,(R (R (R Z5736 u32 32) u96 96) u124 124),Z1491,Z1491⟩,⟨(R (R Z2593 u82 82) u118 118),Z6745,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3491,Z7340,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3745,(R Z7522 u88 88),(R u65 Z70 65)⟩,⟨Z975,(R Z5198 u100 100),Z975,Z975⟩,⟨(R u38 Z1874 38),Z6119,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2884 u40 40),(R Z7038 u82 82),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),(R (R Z4006 u32 32) u96 96),(R Z7656 u110 110),(R (R u70 Z298 70) u102 102)⟩,⟨Z1155,Z5347,Z1155,Z1155⟩,⟨Z2155,(R Z6367 u88 88),Z2155,Z2155⟩,⟨(R u63 Z3127 63),Z7127,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4735 u76 76),(R Z7804 u110 110),(R (R Z508 u76 76) u90 90)⟩,⟨Z1314,(R (R (R (R Z5540 u32 32) u90 90) u96 96) u124 124),Z1314,Z1314⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6586 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3293 127),(R Z7227 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4955 u32 32) u76 76) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1518,(R (R (R Z5752 u32 32) u96 96) u124 124),Z1518,Z1518⟩,⟨(R u113 Z2635 113),(R Z6765 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3545,(R Z7394 u110 110),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z141,Z3774,(R (R Z7555 u88 88) u118 118),Z141⟩,⟨Z1004,(R Z5229 u90 90),Z1004,Z1004⟩,⟨(R (R u38 (R Z1947 u6 6) 38) u40 40),Z6166,(R (R u38 (R Z1947 u6 6) 38) u40 40),(R (R u38 (R Z1947 u6 6) 38) u40 40)⟩,⟨(R u113 Z2947 113),(R Z7064 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4212 u32 32) u96 96),Z7691,(R u79 Z344 79)⟩,⟨Z1194,(R (R Z5380 u100 100) u124 124),Z1194,Z1194⟩,⟨(R u108 Z2217 108),(R Z6435 u110 110),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3185,Z7151,Z3185,Z3185⟩⟩,⟨⟨Z568,(R (R Z4788 u32 32) u96 96),(R Z7850 u110 110),Z568⟩,⟨Z1388,(R Z5580 u90 90),Z1388,Z1388⟩,⟨(R u49 Z2515 49),Z6627,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3393,(R Z7251 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5011 u32 32) u76 76) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5835 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2686,(R Z6796 u88 88),Z2686,Z2686⟩,⟨Z3591,Z7425,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R Z7475 u110 110),(R u1 Z18 1)⟩,⟨Z887,(R Z5112 u90 90),Z887,Z887⟩,⟨(R Z1762 u100 100),Z5967,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u38 Z2763 38),Z6829,(R u38 Z2763 38),(R u38 Z2763 38)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3842,Z7596,(R (R Z192 u76 76) u100 100)⟩,⟨Z1058,Z5285,Z1058,Z1058⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z6227 u82 82) u118 118),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R Z3012 u124 124),(R (R Z7093 u88 88) u118 118),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4472 u32 32) u96 96),Z7733,(R u1 Z411 1)⟩,⟨Z1280,(R (R Z5432 u32 32) u96 96),Z1280,Z1280⟩,⟨Z2340,(R Z6517 u110 110),Z2340,Z2340⟩,⟨(R u63 Z3232 63),(R Z7190 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4855 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z5713 u32 32) u96 96) u100 100),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2543 49),(R Z6710 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3454,(R (R Z7289 u82 82) u110 110),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3710,(R Z7504 u88 88),Z35⟩,⟨Z960,Z5180,Z960,Z960⟩,⟨(R Z1814 u100 100),Z6019,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2846 127),Z6857,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R Z7632 u118 118),(R u65 Z239 65)⟩,⟨Z1085,(R Z5327 u90 90),Z1085,Z1085⟩,⟨Z2133,Z6318,Z2133,Z2133⟩,⟨(R u127 Z3062 127),Z7112,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z472,(R (R Z4541 u32 32) u96 96),Z7767,Z472⟩,⟨Z1299,(R Z5514 u90 90),Z1299,Z1299⟩,⟨Z2360,(R Z6556 u110 110),Z2360,Z2360⟩,⟨(R u127 Z3259 127),(R (R Z7212 u82 82) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u70 Z702 70),(R Z4921 u76 76),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1495,(R (R Z5740 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u49 Z2597 49),(R Z6749 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,Z7353,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,(R Z7528 u88 88),(R u1 Z92 1)⟩,⟨Z980,Z5204,Z980,Z980⟩,⟨Z1911,Z6131,Z1911,Z1911⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7042 u82 82),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4060 u76 76),(R Z7663 u110 110),(R u15 Z309 15)⟩,⟨Z1174,(R (R Z5365 u32 32) u96 96),Z1174,Z1174⟩,⟨(R u108 Z2164 108),(R (R Z6386 u88 88) u110 110),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3151 127),(R Z7133 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z512,(R (R Z4749 u76 76) u124 124),(R Z7812 u110 110),Z512⟩,⟨Z1364,(R (R Z5548 u90 90) u100 100),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6594 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3318,(R Z7235 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4978 u76 76) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1526 u32 32),(R Z5769 u100 100),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2655,Z6771,Z2655,Z2655⟩,⟨Z3560,(R Z7400 u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z156,Z3799,(R (R Z7563 u88 88) u110 110),Z156⟩,⟨(R (R Z1017 u82 82) u88 88),Z5241,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2001 u40 40),(R Z6186 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2956 113),Z7070,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z359,(R (R Z4272 u32 32) u96 96),Z7696,Z359⟩,⟨(R Z1203 u32 32),Z5398,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 Z2224 108),Z6450,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3196,(R Z7167 u110 110),Z3196,Z3196⟩⟩,⟨⟨(R Z587 u44 44),Z4798,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1393,(R (R Z5601 u32 32) u96 96),Z1393,Z1393⟩,⟨(R u113 Z2526 113),Z6663,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3399,(R Z7256 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z765 15),(R Z5050 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5853,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z6803 u88 88),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3613,(R Z7432 u118 118),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R Z7486 u118 118),(R u65 Z22 65)⟩,⟨Z922,(R (R (R Z5138 u32 32) u96 96) u100 100),Z922,Z922⟩,⟨Z1772,Z5982,Z1772,Z1772⟩,⟨(R u38 Z2770 38),Z6836,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u1 Z207 1),Z3854,(R Z7603 u118 118),(R u1 Z207 1)⟩,⟨Z1069,Z5300,Z1069,Z1069⟩,⟨Z2104,Z6255,Z2104,Z2104⟩,⟨(R Z3016 u90 90),Z7097,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4516 u32 32) u96 96) u100 100),Z7742,(R u65 Z434 65)⟩,⟨(R Z1286 u90 90),(R (R (R Z5454 u32 32) u96 96) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2344 u110 110),(R Z6527 u118 118),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3238 63),(R Z7194 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4861 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1470,(R (R Z5725 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u49 Z2547 49),Z6735,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,Z7299,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3719,(R (R Z7510 u88 88) u118 118),(R u1 Z43 1)⟩,⟨Z966,Z5187,Z966,Z966⟩,⟨Z1822,Z6027,Z1822,Z1822⟩,⟨(R u127 Z2852 127),Z6862,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u70 Z284 70),Z3879,(R Z7641 u118 118),(R u70 Z284 70)⟩,⟨Z1094,(R Z5335 u90 90),Z1094,Z1094⟩,⟨Z2141,(R Z6342 u118 118),Z2141,Z2141⟩,⟨Z3086,Z7117,Z3086,Z3086⟩⟩,⟨⟨Z482,(R (R (R Z4546 u32 32) u96 96) u124 124),(R Z7774 u118 118),Z482⟩,⟨Z1303,(R Z5525 u90 90),Z1303,Z1303⟩,⟨(R u38 Z2365 38),(R Z6562 u118 118),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3264,(R Z7216 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z709,(R Z4934 u76 76),Z709,Z709⟩,⟨Z1500,(R (R Z5744 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2619,(R Z6753 u82 82),Z2619,Z2619⟩,⟨Z3506,Z7361,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R Z7536 u88 88),(R u65 Z117 65)⟩,⟨Z984,(R Z5208 u90 90),Z984,Z984⟩,⟨(R Z1920 u102 102),Z6146,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2921 49),(R Z7047 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4148 u32 32) u96 96),(R Z7682 u110 110),(R u15 Z320 15)⟩,⟨(R Z1180 u88 88),(R (R Z5369 u32 32) u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2177 108),(R Z6398 u88 88),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3162 127),(R Z7141 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4757 u32 32) u96 96),Z7816,(R u15 Z531 15)⟩,⟨Z1371,(R Z5567 u90 90),Z1371,Z1371⟩,⟨(R Z2477 u44 44),Z6607,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3324,(R Z7239 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1546,(R Z5773 u100 100),Z1546,Z1546⟩,⟨Z2666,Z6781,Z2666,Z2666⟩,⟨Z3569,(R (R Z7407 u88 88) u110 110),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z161,Z3814,Z7567,Z161⟩,⟨(R Z1021 u88 88),(R (R Z5261 u32 32) u96 96),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u104 Z2007 104),(R Z6198 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2969,(R Z7078 u110 110),Z2969,Z2969⟩⟩,⟨⟨(R (R Z377 u6 6) u40 40),(R Z4306 u124 124),(R Z7708 u110 110),(R (R Z377 u6 6) u40 40)⟩,⟨(R Z1208 u32 32),(R Z5410 u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),Z6463,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,⟨Z3200,Z7171,Z3200,Z3200⟩⟩,⟨⟨(R Z591 u44 44),(R Z4813 u90 90),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1402,(R (R Z5607 u32 32) u96 96),Z1402,Z1402⟩,⟨(R u113 Z2530 113),(R Z6690 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3418,(R (R Z7263 u82 82) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z793 79),Z5068,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5865,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2701 49),Z6808,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3637,Z7445,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3686,(R Z7491 u88 88),(R u65 Z26 65)⟩,⟨Z939,(R (R Z5144 u32 32) u96 96),Z939,Z939⟩,⟨Z1788,Z5991,Z1788,Z1788⟩,⟨(R u63 Z2814 63),Z6842,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3861,Z7611,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1074,Z5309,Z1074,Z1074⟩,⟨Z2109,(R Z6287 u118 118),Z2109,Z2109⟩,⟨(R u63 Z3023 63),(R Z7103 u110 110),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4527 u32 32) u96 96),Z7747,(R u65 Z446 65)⟩,⟨Z1291,(R (R Z5459 u32 32) u96 96),Z1291,Z1291⟩,⟨(R u38 Z2350 38),Z6535,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3249 127),(R Z7201 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z677,Z4894,Z677,Z677⟩,⟨Z1480,(R (R (R Z5730 u32 32) u96 96) u124 124),Z1480,Z1480⟩,⟨(R u49 Z2551 49),Z6739,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3465,(R (R Z7318 u88 88) u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R (R Z7518 u88 88) u110 110),(R u65 Z63 65)⟩,⟨Z971,(R Z5194 u90 90),Z971,Z971⟩,⟨(R (R Z1843 u40 40) u44 44),Z6110,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2872,(R (R Z6879 u110 110) u118 118),Z2872,Z2872⟩⟩,⟨⟨(R u70 Z294 70),Z3883,(R Z7648 u110 110),(R u70 Z294 70)⟩,⟨Z1130,(R (R Z5341 u32 32) u96 96),Z1130,Z1130⟩,⟨Z2145,(R Z6358 u88 88),Z2145,Z2145⟩,⟨(R Z3095 u44 44),Z7122,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z492,(R Z4560 u100 100),(R (R Z7792 u110 110) u118 118),Z492⟩,⟨Z1307,(R (R (R Z5536 u32 32) u90 90) u96 96),Z1307,Z1307⟩,⟨Z2371,Z6567,Z2371,Z2371⟩,⟨(R u63 Z3269 63),(R (R Z7223 u82 82) u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4942 u76 76) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1508,(R (R (R Z5748 u32 32) u96 96) u124 124),Z1508,Z1508⟩,⟨(R u113 Z2624 113),(R (R Z6760 u82 82) u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3521,Z7376,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R (R Z7542 u88 88) u110 110),(R u65 Z128 65)⟩,⟨Z988,(R (R (R Z5224 u32 32) u90 90) u96 96),Z988,Z988⟩,⟨(R u38 Z1930 38),Z6158,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2932 49),(R Z7052 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4198 u90 90),Z7686,(R u79 Z335 79)⟩,⟨Z1186,(R Z5374 u100 100),Z1186,Z1186⟩,⟨Z2189,Z6411,Z2189,Z2189⟩,⟨(R u127 Z3166 127),Z7146,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4777,(R Z7839 u110 110),(R u79 Z556 79)⟩,⟨Z1381,(R Z5572 u90 90),Z1381,Z1381⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6622 u118 118),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3352,(R (R Z7246 u82 82) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1550 u96 96),(R Z5787 u100 100),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2671,Z6790,Z2671,Z2671⟩,⟨Z3579,Z7415,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z166,Z3823,Z7578,Z166⟩,⟨Z1038,(R (R Z5265 u32 32) u96 96),Z1038,Z1038⟩,⟨Z2029,(R Z6204 u82 82),Z2029,Z2029⟩,⟨Z2981,(R Z7083 u88 88),Z2981,Z2981⟩⟩,⟨⟨(R u104 (R u70 Z383 70) 104),(R (R (R Z4377 u32 32) u90 90) u96 96),(R Z7721 u118 118),(R u104 (R u70 Z383 70) 104)⟩,⟨Z1248,(R Z5417 u124 124),Z1248,Z1248⟩,⟨Z2295,Z6483,Z2295,Z2295⟩,⟨Z3210,(R Z7177 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4827 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1409,(R (R Z5659 u32 32) u96 96),Z1409,Z1409⟩,⟨(R u113 Z2534 113),(R (R Z6696 u110 110) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3434,(R Z7269 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5086 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5907,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2738 113),Z6817,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3644,Z7453,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3654,Z7465,(R u1 Z8 1)⟩,⟨Z875,(R Z5109 u90 90),Z875,Z875⟩,⟨(R (R Z1759 u100 100) u102 102),Z5959,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2750 u118 118),Z6826,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3830,(R Z7593 u110 110),(R (R Z189 u76 76) u100 100)⟩,⟨Z1052,(R Z5273 u100 100),Z1052,Z1052⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z6222 u82 82),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨Z2991,(R Z7089 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4428 u32 32) u96 96),(R Z7730 u118 118),(R u104 Z397 104)⟩,⟨Z1273,(R Z5424 u90 90),Z1273,Z1273⟩,⟨Z2319,Z6495,Z2319,Z2319⟩,⟨(R (R Z3227 u110 110) u118 118),(R (R Z7186 u82 82) u118 118),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4852 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z5710 u32 32) u96 96) u100 100),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R u113 Z2540 113),(R Z6703 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3446,(R Z7282 u82 82),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3704,(R Z7501 u88 88),(R u65 Z31 65)⟩,⟨Z950,(R Z5154 u100 100),Z950,Z950⟩,⟨Z1810,(R Z6014 u110 110),Z1810,Z1810⟩,⟨(R u127 Z2837 127),Z6848,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R Z7629 u110 110),(R u65 Z233 65)⟩,⟨Z1080,(R (R Z5316 u32 32) u96 96),Z1080,Z1080⟩,⟨Z2121,Z6310,Z2121,Z2121⟩,⟨(R u127 Z3056 127),Z7108,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z455,(R (R Z4536 u32 32) u96 96),(R (R Z7764 u110 110) u118 118),Z455⟩,⟨Z1296,(R Z5486 u124 124),Z1296,Z1296⟩,⟨(R u38 Z2357 38),Z6547,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3254 127),(R (R Z7206 u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4916 u76 76),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1492,(R (R Z5737 u32 32) u96 96),Z1492,Z1492⟩,⟨Z2594,(R Z6746 u118 118),Z2594,Z2594⟩,⟨Z3493,Z7342,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3747,(R Z7523 u88 88),Z88⟩,⟨Z976,Z5200,Z976,Z976⟩,⟨(R u38 Z1879 38),Z6122,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z2885 u40 40),(R (R Z7039 u82 82) u88 88),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R (R u70 Z299 70) u102 102),(R (R Z4008 u32 32) u96 96),Z7657,(R (R u70 Z299 70) u102 102)⟩,⟨Z1167,Z5348,Z1167,Z1167⟩,⟨Z2156,(R Z6370 u88 88),Z2156,Z2156⟩,⟨(R u63 Z3128 63),Z7128,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4737 u76 76) u90 90),Z7805,(R (R Z509 u76 76) u90 90)⟩,⟨Z1341,(R (R (R Z5541 u32 32) u90 90) u96 96),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6587 u110 110),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3298 127),(R Z7228 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1519,(R Z5761 u100 100),Z1519,Z1519⟩,⟨(R u113 Z2636 113),Z6767,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3547,(R Z7395 u118 118),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z146,Z3787,(R Z7556 u88 88),Z146⟩,⟨Z1005,(R Z5231 u90 90),Z1005,Z1005⟩,⟨(R (R u38 (R Z1948 u6 6) 38) u40 40),(R Z6174 u82 82),(R (R u38 (R Z1948 u6 6) 38) u40 40),(R (R u38 (R Z1948 u6 6) 38) u40 40)⟩,⟨(R u113 Z2952 113),(R Z7066 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4269 u32 32) u96 96),(R Z7693 u110 110),(R u79 Z346 79)⟩,⟨Z1195,(R Z5381 u100 100),Z1195,Z1195⟩,⟨(R u108 Z2218 108),Z6438,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3188,(R Z7159 u110 110),Z3188,Z3188⟩⟩,⟨⟨Z576,(R Z4789 u100 100),(R (R Z7851 u110 110) u118 118),Z576⟩,⟨Z1389,(R Z5583 u90 90),Z1389,Z1389⟩,⟨(R u49 Z2518 49),(R Z6658 u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3394,(R (R Z7253 u82 82) u110 110),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5014 u76 76) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5849,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z6797 u88 88),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3593,Z7426,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R Z7477 u118 118),(R u65 Z19 65)⟩,⟨Z888,(R Z5114 u90 90),Z888,Z888⟩,⟨Z1765,Z5970,Z1765,Z1765⟩,⟨(R u38 Z2767 38),Z6830,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3847,Z7597,(R (R Z193 u76 76) u100 100)⟩,⟨Z1059,Z5295,Z1059,Z1059⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6230 u82 82),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z7094 u88 88),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4513 u32 32) u96 96) u100 100),(R Z7737 u110 110),(R u1 Z414 1)⟩,⟨(R Z1282 u90 90),Z5440,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2341,(R Z6518 u110 110),Z2341,Z2341⟩,⟨(R u63 Z3233 63),(R Z7191 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4856 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R (R Z5714 u32 32) u96 96) u100 100),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R u49 Z2544 49),(R Z6711 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3455,(R (R Z7290 u82 82) u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3713,(R Z7506 u88 88),(R u1 Z37 1)⟩,⟨Z961,Z5184,Z961,Z961⟩,⟨(R Z1815 u100 100),(R Z6022 u118 118),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2847 127),(R Z6859 u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u70 Z275 70),Z3876,Z7633,(R u70 Z275 70)⟩,⟨Z1087,(R (R (R Z5329 u32 32) u90 90) u96 96),Z1087,Z1087⟩,⟨Z2134,Z6326,Z2134,Z2134⟩,⟨(R u127 Z3063 127),(R Z7114 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z473,(R (R Z4542 u32 32) u96 96),(R Z7768 u118 118),Z473⟩,⟨Z1300,(R Z5518 u90 90),Z1300,Z1300⟩,⟨(R u38 Z2362 38),Z6558,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3260 127),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z703,(R (R Z4923 u76 76) u90 90),Z703,Z703⟩,⟨Z1496,(R (R (R Z5741 u32 32) u96 96) u124 124),Z1496,Z1496⟩,⟨(R u49 Z2598 49),(R (R Z6750 u82 82) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,Z7354,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R (R Z7529 u88 88) u118 118),(R u1 Z104 1)⟩,⟨Z981,Z5205,Z981,Z981⟩,⟨Z1917,Z6135,Z1917,Z1917⟩,⟨Z2912,(R Z7043 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z4078 u32 32) u76 76) u96 96),(R Z7665 u118 118),(R u15 Z314 15)⟩,⟨(R Z1176 u88 88),(R (R Z5366 u32 32) u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2165 108),(R Z6390 u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3152 127),Z7134,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4750 u76 76),(R (R Z7813 u110 110) u118 118),(R u15 Z517 15)⟩,⟨Z1366,(R (R Z5550 u90 90) u100 100),Z1366,Z1366⟩,⟨Z2454,(R Z6595 u118 118),Z2454,Z2454⟩,⟨Z3320,(R (R Z7236 u82 82) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1534,(R Z5770 u100 100),Z1534,Z1534⟩,⟨Z2661,Z6776,Z2661,Z2661⟩,⟨Z3561,(R Z7401 u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z158,Z3800,(R (R Z7564 u88 88) u118 118),Z158⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5247 u32 32) u96 96),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2002 u40 40),(R Z6190 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2958 113),Z7071,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z370,(R Z4275 u100 100),Z7702,Z370⟩,⟨(R Z1204 u32 32),(R Z5401 u124 124),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u108 Z2225 108),Z6454,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3197,(R (R Z7168 u110 110) u118 118),Z3197,Z3197⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4802 u32 32) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1394,(R (R Z5603 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u113 Z2527 113),(R Z6666 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3412,(R Z7257 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z767 15),(R Z5053 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5854,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z6804 u88 88) u118 118),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3620,Z7433,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3682,(R Z7488 u118 118),(R u65 Z23 65)⟩,⟨Z934,(R (R Z5140 u32 32) u96 96),Z934,Z934⟩,⟨Z1785,Z5983,Z1785,Z1785⟩,⟨(R u38 Z2773 38),(R Z6837 u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u1 Z211 1),Z3858,Z7604,(R u1 Z211 1)⟩,⟨Z1070,Z5303,Z1070,Z1070⟩,⟨Z2105,Z6259,Z2105,Z2105⟩,⟨(R (R Z3017 u90 90) u124 124),Z7098,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4522 u32 32) u96 96),(R Z7744 u110 110),(R u65 Z437 65)⟩,⟨Z1287,(R (R Z5456 u32 32) u96 96),Z1287,Z1287⟩,⟨(R Z2345 u110 110),Z6530,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3241 63),(R (R Z7198 u82 82) u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4864 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1471,(R (R Z5727 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u49 Z2548 49),Z6736,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3462,(R Z7308 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3721,(R Z7511 u88 88),(R u1 Z44 1)⟩,⟨Z967,(R Z5188 u124 124),Z967,Z967⟩,⟨Z1828,(R Z6102 u82 82),Z1828,Z1828⟩,⟨Z2855,(R Z6870 u110 110),Z2855,Z2855⟩⟩,⟨⟨(R u70 Z285 70),Z3880,Z7642,(R u70 Z285 70)⟩,⟨(R u70 Z1110 70),(R Z5336 u90 90),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2142,Z6346,Z2142,Z2142⟩,⟨(R Z3092 u44 44),Z7118,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z483,(R (R (R Z4548 u32 32) u96 96) u124 124),(R Z7783 u110 110),Z483⟩,⟨Z1304,(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),Z1304,Z1304⟩,⟨(R u38 Z2366 38),(R Z6563 u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3265 63),(R Z7217 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u70 Z711 70),(R Z4936 u76 76),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1505,(R (R (R Z5745 u32 32) u96 96) u124 124),Z1505,Z1505⟩,⟨(R u113 Z2621 113),(R Z6754 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3510,Z7362,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R (R Z7537 u88 88) u118 118),(R u65 Z118 65)⟩,⟨Z985,Z5209,Z985,Z985⟩,⟨(R Z1922 u102 102),Z6147,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2926 49),(R (R Z7049 u82 82) u110 110),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4152 u100 100),(R (R Z7683 u110 110) u118 118),(R u79 Z328 79)⟩,⟨Z1181,(R (R Z5370 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u108 Z2178 108),(R Z6399 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3163 127),Z7142,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4768,(R Z7817 u118 118),(R u79 Z550 79)⟩,⟨Z1375,(R Z5568 u90 90),Z1375,Z1375⟩,⟨(R Z2478 u40 40),(R Z6615 u110 110),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3325,(R Z7240 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5779 u100 100),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2667,Z6783,Z2667,Z2667⟩,⟨Z3572,(R Z7408 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z162,Z3816,(R Z7574 u110 110),Z162⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5262 u32 32) u96 96),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u104 Z2009 104),(R Z6199 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2976,(R Z7080 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R Z378 u40 40),(R Z4308 u124 124),(R Z7710 u118 118),(R Z378 u40 40)⟩,⟨Z1235,Z5411,Z1235,Z1235⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),Z6470,(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,⟨Z3201,(R Z7172 u118 118),Z3201,Z3201⟩⟩,⟨⟨Z618,(R (R (R Z4815 u32 32) u90 90) u96 96),Z618,Z618⟩,⟨Z1403,(R Z5650 u124 124),Z1403,Z1403⟩,⟨(R u113 Z2531 113),(R Z6691 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3420,(R Z7264 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5069,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5866 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),(R Z6814 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3639,(R Z7449 u110 110),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3697,(R Z7495 u88 88),(R u65 Z27 65)⟩,⟨Z940,(R (R Z5145 u32 32) u96 96),Z940,Z940⟩,⟨Z1789,Z5994,Z1789,Z1789⟩,⟨(R u63 Z2815 63),(R Z6844 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3862,(R Z7621 u118 118),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1075,(R Z5310 u124 124),Z1075,Z1075⟩,⟨Z2110,(R Z6294 u88 88),Z2110,Z2110⟩,⟨(R u63 Z3024 63),Z7104,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4528 u32 32) u96 96),(R Z7755 u110 110),(R u65 Z447 65)⟩,⟨Z1292,(R (R Z5460 u32 32) u96 96),Z1292,Z1292⟩,⟨Z2351,Z6538,Z2351,Z2351⟩,⟨(R u127 Z3250 127),(R (R Z7202 u82 82) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z690,Z4897,Z690,Z690⟩,⟨Z1481,(R (R Z5731 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u113 Z2569 113),Z6740,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3467,(R Z7319 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,(R Z7519 u88 88),(R u65 Z65 65)⟩,⟨Z972,Z5195,Z972,Z972⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z6114 u88 88),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R Z2880 u40 40),(R Z6880 u110 110),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),Z3885,Z7649,(R (R u70 Z295 70) u102 102)⟩,⟨Z1148,(R Z5342 u100 100),Z1148,Z1148⟩,⟨Z2146,(R Z6361 u88 88),Z2146,Z2146⟩,⟨(R Z3096 u44 44),(R Z7124 u110 110),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z503,(R Z4562 u100 100),(R Z7793 u110 110),Z503⟩,⟨Z1308,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1308,Z1308⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6570,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),(R Z7224 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4944 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1509,(R (R Z5749 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u113 Z2632 113),(R Z6761 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3536,(R Z7384 u110 110),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3769,(R (R Z7544 u88 88) u118 118),(R u65 Z129 65)⟩,⟨Z989,(R (R Z5225 u90 90) u100 100),Z989,Z989⟩,⟨(R u38 Z1932 38),Z6159,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2940 113),(R Z7054 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4209 u32 32) u96 96),(R Z7687 u118 118),(R u79 Z340 79)⟩,⟨Z1188,(R Z5377 u100 100),Z1188,Z1188⟩,⟨(R Z2211 u44 44),Z6414,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3175,(R Z7148 u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z557 79),Z4781,(R Z7840 u118 118),(R u79 Z557 79)⟩,⟨Z1382,(R Z5574 u90 90),Z1382,Z1382⟩,⟨(R u49 Z2509 49),(R Z6623 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3357,(R Z7247 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5008 u32 32) u76 76) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1551 u90 90),(R (R Z5788 u100 100) u124 124),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2672,(R Z6791 u118 118),Z2672,Z2672⟩,⟨Z3585,(R Z7421 u118 118),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z167,Z3826,Z7585,Z167⟩,⟨Z1045,(R (R (R Z5266 u32 32) u96 96) u124 124),Z1045,Z1045⟩,⟨(R u104 Z2064 104),(R Z6210 u82 82),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2984,(R Z7084 u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u104 Z386 104),(R (R (R Z4378 u32 32) u90 90) u96 96),Z7722,(R u104 Z386 104)⟩,⟨Z1254,(R Z5418 u90 90),Z1254,Z1254⟩,⟨Z2300,(R Z6486 u118 118),Z2300,Z2300⟩,⟨Z3216,(R Z7178 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z630 15),(R Z4836 u124 124),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1410,(R (R Z5660 u32 32) u96 96),Z1410,Z1410⟩,⟨(R u113 Z2535 113),(R Z6697 u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3436,(R (R Z7270 u82 82) u118 118),Z3436,Z3436⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5091 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5915,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2739 113),Z6818,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3647,(R Z7457 u110 110),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3660,(R Z7466 u118 118),(R u1 Z9 1)⟩,⟨Z885,(R Z5110 u90 90),Z885,Z885⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5962 u82 82),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u38 Z2756 38),(R Z6827 u118 118),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R Z190 u100 100),Z3831,Z7594,(R Z190 u100 100)⟩,⟨Z1053,(R Z5274 u100 100),Z1053,Z1053⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z6223 u82 82),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨Z2997,(R (R Z7091 u88 88) u110 110),Z2997,Z2997⟩⟩,⟨⟨Z406,Z4450,Z7731,Z406⟩,⟨Z1274,(R Z5428 u90 90),Z1274,Z1274⟩,⟨Z2338,Z6502,Z2338,Z2338⟩,⟨(R (R Z3228 u110 110) u118 118),(R (R Z7188 u82 82) u88 88),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4853 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R (R Z5711 u32 32) u96 96) u100 100),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124)⟩,⟨Z2541,Z6706,Z2541,Z2541⟩,⟨Z3451,(R (R Z7287 u82 82) u110 110),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3706,(R Z7502 u88 88),(R u65 Z32 65)⟩,⟨Z951,Z5169,Z951,Z951⟩,⟨(R Z1812 u100 100),(R Z6015 u110 110),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2840 127),(R Z6852 u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3873,(R Z7630 u118 118),(R u65 Z237 65)⟩,⟨Z1081,(R Z5317 u100 100),Z1081,Z1081⟩,⟨Z2125,Z6311,Z2125,Z2125⟩,⟨(R u127 Z3057 127),Z7109,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z459,(R (R Z4538 u32 32) u96 96),(R Z7765 u110 110),Z459⟩,⟨Z1297,(R Z5492 u124 124),Z1297,Z1297⟩,⟨Z2358,(R Z6554 u110 110),Z2358,Z2358⟩,⟨(R u127 Z3256 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z696 u6 6),(R Z4917 u76 76),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1493,(R (R Z5738 u32 32) u96 96),Z1493,Z1493⟩,⟨(R u49 Z2595 49),Z6747,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3495,Z7350,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3749,(R Z7525 u88 88),(R u1 Z89 1)⟩,⟨Z977,Z5202,Z977,Z977⟩,⟨(R u38 Z1880 38),Z6126,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u104 Z2891 104),(R Z7040 u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z300,Z4020,(R Z7658 u118 118),Z300⟩,⟨Z1168,(R (R Z5352 u32 32) u96 96),Z1168,Z1168⟩,⟨(R Z2159 u44 44),(R Z6378 u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3137 63),Z7129,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R Z4740 u32 32) u76 76) u96 96),(R Z7806 u118 118),(R Z510 u90 90)⟩,⟨Z1343,(R (R Z5544 u90 90) u100 100),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6591,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z7229 u82 82),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4969 u76 76) u90 90) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1520,(R Z5762 u100 100),Z1520,Z1520⟩,⟨Z2647,Z6768,Z2647,Z2647⟩,⟨Z3553,(R Z7397 u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z150,Z3793,(R (R Z7561 u88 88) u110 110),Z150⟩,⟨Z1006,(R Z5232 u90 90),Z1006,Z1006⟩,⟨(R (R u38 (R Z1950 u6 6) 38) u40 40),(R (R Z6178 u82 82) u88 88),(R (R u38 (R Z1950 u6 6) 38) u40 40),(R (R u38 (R Z1950 u6 6) 38) u40 40)⟩,⟨(R u113 Z2953 113),Z7067,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z349,(R (R Z4270 u32 32) u96 96),Z7694,Z349⟩,⟨Z1198,Z5396,Z1198,Z1198⟩,⟨(R u108 Z2219 108),(R Z6442 u118 118),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3194,(R Z7161 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z579,Z4792,(R Z7852 u118 118),Z579⟩,⟨Z1390,(R Z5585 u90 90),Z1390,Z1390⟩,⟨(R u49 Z2524 49),(R Z6659 u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,(R Z7254 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z762 15),(R Z5041 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5850 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2695 u124 124),(R Z6798 u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3595,(R Z7430 u110 110),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R Z7483 u110 110),(R u65 Z20 65)⟩,⟨Z889,(R (R Z5116 u32 32) u96 96),Z889,Z889⟩,⟨Z1770,(R Z5974 u88 88),Z1770,Z1770⟩,⟨Z2768,Z6831,Z2768,Z2768⟩⟩,⟨⟨Z194,Z3848,(R Z7601 u110 110),Z194⟩,⟨Z1063,(R Z5296 u124 124),Z1063,Z1063⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z6231 u82 82),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R (R Z3014 u90 90) u124 124),Z7095,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4514 u32 32) u96 96) u100 100),(R Z7739 u118 118),(R u1 Z415 1)⟩,⟨(R Z1283 u90 90),(R (R Z5443 u32 32) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2342 u110 110),(R Z6519 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3234 63),(R Z7192 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4857 u32 32) u96 96) u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1447,(R (R (R (R Z5715 u32 32) u96 96) u100 100) u124 124),Z1447,Z1447⟩,⟨(R u49 Z2545 49),(R Z6731 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3456,(R Z7291 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,(R (R Z7508 u88 88) u110 110),(R u1 Z38 1)⟩,⟨Z964,(R Z5185 u124 124),Z964,Z964⟩,⟨Z1817,(R Z6023 u118 118),Z1817,Z1817⟩,⟨(R u127 Z2849 127),Z6860,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u70 Z276 70),Z3877,(R Z7639 u110 110),(R u70 Z276 70)⟩,⟨Z1089,(R (R Z5330 u90 90) u100 100),Z1089,Z1089⟩,⟨Z2135,(R Z6334 u110 110),Z2135,Z2135⟩,⟨(R Z3068 u124 124),Z7115,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z475,(R (R Z4543 u32 32) u96 96),(R Z7772 u110 110),Z475⟩,⟨Z1301,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1301,Z1301⟩,⟨(R u38 Z2363 38),Z6559,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3261 127),(R (R Z7214 u82 82) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u70 Z705 70),(R (R (R Z4926 u32 32) u76 76) u96 96),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1497,(R (R Z5742 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u49 Z2607 49),(R Z6751 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3501,(R Z7358 u110 110),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R Z7530 u88 88),(R u65 Z115 65)⟩,⟨Z982,(R Z5206 u124 124),Z982,Z982⟩,⟨(R Z1918 u102 102),Z6138,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2917 49),(R Z7044 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z4080 u32 32) u76 76) u96 96),(R Z7674 u110 110),(R u15 Z315 15)⟩,⟨(R Z1177 u88 88),(R (R Z5367 u32 32) u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2166 108),(R (R Z6394 u88 88) u118 118),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3153 127),(R Z7135 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4753,(R Z7814 u110 110),(R u15 Z518 15)⟩,⟨Z1369,(R Z5561 u90 90),Z1369,Z1369⟩,⟨(R (R Z2475 u40 40) u44 44),Z6598,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3321,(R Z7237 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z745 79),(R Z4988 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1535,(R Z5771 u100 100),Z1535,Z1535⟩,⟨Z2664,(R Z6777 u118 118),Z2664,Z2664⟩,⟨Z3564,(R Z7402 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z159,Z3810,(R Z7565 u88 88),Z159⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R (R Z5258 u32 32) u96 96) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u104 Z2004 104),(R Z6194 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2965,Z7072,Z2965,Z2965⟩⟩,⟨⟨(R (R Z375 u6 6) u40 40),Z4284,(R Z7703 u118 118),(R (R Z375 u6 6) u40 40)⟩,⟨Z1205,Z5402,Z1205,Z1205⟩,⟨Z2241,Z6455,Z2241,Z2241⟩,⟨Z3198,(R Z7169 u110 110),Z3198,Z3198⟩⟩,⟨⟨(R Z589 u44 44),(R Z4803 u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1397,(R (R Z5605 u32 32) u96 96),Z1397,Z1397⟩,⟨(R u113 Z2528 113),(R Z6667 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3413,(R (R Z7261 u82 82) u110 110),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5054 u76 76) u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5863,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z6805 u88 88),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3632,(R Z7442 u118 118),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3683,(R Z7489 u88 88),(R u65 Z24 65)⟩,⟨Z935,(R (R Z5141 u32 32) u96 96),Z935,Z935⟩,⟨Z1786,Z5989,Z1786,Z1786⟩,⟨Z2775,Z6839,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z212 1),Z3859,Z7609,(R u1 Z212 1)⟩,⟨Z1071,Z5307,Z1071,Z1071⟩,⟨Z2107,(R Z6279 u110 110),Z2107,Z2107⟩,⟨Z3018,Z7099,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4524 u32 32) u96 96),Z7745,(R u65 Z440 65)⟩,⟨Z1289,(R (R Z5457 u32 32) u96 96),Z1289,Z1289⟩,⟨Z2347,Z6533,Z2347,Z2347⟩,⟨(R u63 Z3247 63),(R Z7199 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z669,(R Z4865 u100 100),Z669,Z669⟩,⟨Z1478,(R (R Z5728 u32 32) u96 96),Z1478,Z1478⟩,⟨(R u49 Z2549 49),Z6737,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3463,(R Z7310 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,(R Z7512 u88 88),(R u1 Z45 1)⟩,⟨Z969,(R Z5190 u124 124),Z969,Z969⟩,⟨Z1834,(R Z6103 u82 82),Z1834,Z1834⟩,⟨Z2859,(R Z6872 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u70 Z287 70),Z3881,Z7643,(R u70 Z287 70)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z5337 u90 90),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2143,(R Z6350 u88 88),Z2143,Z2143⟩,⟨Z3093,Z7119,Z3093,Z3093⟩⟩,⟨⟨Z484,(R (R Z4550 u32 32) u96 96),(R Z7785 u118 118),Z484⟩,⟨Z1305,(R (R (R Z5534 u32 32) u90 90) u96 96),Z1305,Z1305⟩,⟨Z2367,(R Z6564 u118 118),Z2367,Z2367⟩,⟨(R u63 Z3266 63),(R Z7218 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u70 Z714 70),(R (R Z4938 u76 76) u90 90),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1506,(R (R Z5746 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u113 Z2622 113),(R Z6755 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3517,(R Z7368 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R Z7538 u88 88),(R u65 Z126 65)⟩,⟨Z986,Z5210,Z986,Z986⟩,⟨Z1923,(R Z6154 u110 110),Z1923,Z1923⟩,⟨(R u49 Z2927 49),(R Z7050 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4189,(R Z7684 u110 110),(R u79 Z331 79)⟩,⟨Z1183,(R (R (R Z5371 u32 32) u96 96) u124 124),Z1183,Z1183⟩,⟨Z2182,Z6406,Z2182,Z2182⟩,⟨(R u127 Z3164 127),(R Z7143 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4770 u90 90),(R Z7837 u110 110),(R u79 Z551 79)⟩,⟨Z1376,(R Z5569 u90 90),Z1376,Z1376⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6616 u110 110),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3328,(R (R Z7244 u82 82) u110 110),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5785 u100 100),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2669,Z6785,Z2669,Z2669⟩,⟨Z3575,(R (R Z7409 u88 88) u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z164,Z3817,(R Z7576 u118 118),Z164⟩,⟨Z1023,(R (R Z5263 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u104 Z2010 104),(R Z6202 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2977,Z7081,Z2977,Z2977⟩⟩,⟨⟨(R (R Z379 u6 6) u40 40),(R (R Z4326 u32 32) u96 96),Z7711,(R (R Z379 u6 6) u40 40)⟩,⟨Z1236,Z5414,Z1236,Z1236⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R Z6478 u110 110),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124)⟩,⟨Z3202,(R (R Z7174 u82 82) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4816 u90 90) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1404,(R (R (R Z5653 u32 32) u96 96) u100 100),Z1404,Z1404⟩,⟨(R u113 Z2532 113),(R (R Z6694 u110 110) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3432,(R Z7266 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5070,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5872 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),Z6815,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3641,(R Z7451 u118 118),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3699,(R (R Z7497 u88 88) u110 110),(R u65 Z28 65)⟩,⟨Z941,(R (R (R Z5146 u32 32) u96 96) u124 124),Z941,Z941⟩,⟨Z1791,Z5998,Z1791,Z1791⟩,⟨(R u63 Z2826 63),Z6845,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3863,Z7622,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1076,Z5311,Z1076,Z1076⟩,⟨Z2112,Z6298,Z2112,Z2112⟩,⟨(R u63 Z3025 63),(R Z7105 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4530 u32 32) u96 96),(R Z7757 u118 118),(R u65 Z449 65)⟩,⟨Z1293,(R (R Z5461 u32 32) u96 96),Z1293,Z1293⟩,⟨Z2352,Z6539,Z2352,Z2352⟩,⟨(R u127 Z3251 127),(R (R Z7203 u82 82) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z692 u6 6),Z4900,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1482,(R (R Z5734 u32 32) u96 96),Z1482,Z1482⟩,⟨(R u113 Z2570 113),Z6742,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3488,Z7320,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3741,(R (R Z7520 u88 88) u118 118),(R u70 (R u65 Z66 65) 70)⟩,⟨Z973,Z5196,Z973,Z973⟩,⟨Z1871,(R Z6115 u88 88),Z1871,Z1871⟩,⟨(R Z2882 u40 40),(R Z6881 u118 118),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),(R Z3974 u76 76),(R Z7650 u118 118),(R (R u70 Z296 70) u102 102)⟩,⟨Z1153,Z5345,Z1153,Z1153⟩,⟨Z2153,(R Z6362 u88 88),Z2153,Z2153⟩,⟨(R Z3097 u44 44),Z7125,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4572 u100 100),(R Z7794 u118 118),(R (R Z506 u76 76) u90 90)⟩,⟨Z1310,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1310,Z1310⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6578,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3272 63),(R (R Z7225 u82 82) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4946 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1510,(R (R (R Z5750 u32 32) u96 96) u124 124),Z1510,Z1510⟩,⟨(R u113 Z2633 113),(R (R Z6762 u82 82) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3538,(R Z7386 u118 118),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3771,(R Z7545 u88 88),(R u65 Z130 65)⟩,⟨Z990,(R Z5227 u90 90),Z990,Z990⟩,⟨(R u38 Z1941 38),(R Z6162 u118 118),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2943 113),Z7055,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4210 u32 32) u96 96),Z7688,(R u79 Z341 79)⟩,⟨Z1189,(R Z5378 u100 100),Z1189,Z1189⟩,⟨(R Z2212 u44 44),Z6426,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3177,Z7149,Z3177,Z3177⟩⟩,⟨⟨(R Z562 u76 76),Z4783,(R Z7842 u118 118),(R Z562 u76 76)⟩,⟨Z1383,(R Z5577 u90 90),Z1383,Z1383⟩,⟨(R u49 Z2511 49),(R Z6624 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3359,(R Z7248 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5009 u32 32) u76 76) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5823,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2673,(R Z6794 u88 88),Z2673,Z2673⟩,⟨Z3586,Z7422,Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z173,Z3827,(R Z7586 u118 118),Z173⟩,⟨Z1046,(R (R Z5267 u32 32) u96 96),Z1046,Z1046⟩,⟨(R u104 Z2065 104),(R Z6211 u82 82),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2988,(R Z7085 u88 88),Z2988,Z2988⟩⟩,⟨⟨(R u70 Z390 70),(R (R (R Z4379 u32 32) u90 90) u96 96),(R Z7727 u110 110),(R u70 Z390 70)⟩,⟨Z1256,(R Z5419 u90 90),Z1256,Z1256⟩,⟨Z2303,(R Z6487 u118 118),Z2303,Z2303⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z7180 u82 82),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4838 u32 32) u96 96),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1414,(R (R (R Z5661 u32 32) u96 96) u124 124),Z1414,Z1414⟩,⟨(R u113 Z2536 113),(R Z6698 u110 110),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3437,(R Z7271 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5104 u32 32) u90 90) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1712,Z5943,Z1712,Z1712⟩,⟨(R u113 Z2743 113),Z6819,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3649,Z7458,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40139 ok40139)
