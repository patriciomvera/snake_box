import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s15378 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105565330604086) (lf 90117) (lf 90117)) (node (lf 26941189349415) (lf 118761215098928) (lf 26941189349415) (lf 26941189349415)) (lf 778331) (lf 3342675)) (node (node (lf 1171471) (lf 14497079332) (lf 1171471) (lf 1171471)) (lf 94902964506261946789871642) (lf 1958123) (lf 878297596123529256)) (node (node (lf 10330428900450345598996) (lf 3221520396) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 14295801989) (lf 16711884985) (lf 1116971880478343184)) (node (node (lf 6510092321) (lf 101158828245028) (lf 6510092321) (lf 6510092321)) (lf 64327672045589) (lf 3285391) (lf 7600842270470639566876))) (node (node (node (lf 1597587) (lf 136352327729216) (lf 1597587) (lf 1597587)) (node (lf 4362477609) (lf 7674728341350577111096) (lf 4362477609) (lf 4362477609)) (lf 1990885) (lf 3342691)) (node (node (lf 82208726765350394861289480) (lf 12818677808) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 35738222026781) (lf 16443662515) (lf 878307492130979886)) (node (node (lf 8043618171440365453450) (lf 118758664650764) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 12175328519691862294538) (lf 16846119099) (lf 116557896908816)) (node (node (lf 8486322024707362447522) (lf 118760409694244) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 9003002018649834406084) (lf 3391773) (lf 783718700582027304))) (node (node (node (lf 107762072748165) (lf 138555109113976) (lf 107762072748165) (lf 107762072748165)) (lf 31339772796967) (lf 6778560549) (lf 3359103)) (node (node (lf 14161191059) (lf 74774038741000) (lf 14161191059) (lf 14161191059)) (lf 138551150198940) (lf 139104933028053) (lf 14362894422)) (node (node (lf 990879889489084564) (lf 118760409694220) (lf 990879889489084564) (lf 990879889489084564)) (lf 8781650092016033906830) (lf 1056887) (lf 819747494782369816)) (node (node (lf 10920724719606218145800) (lf 936839989206581286) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 14564376788) (lf 3178801) (lf 9150449844055423057960))) (node (node (node (lf 2751668233) (lf 14965571596) (lf 2751668233) (lf 2751668233)) (lf 66524279136297) (lf 2040037) (lf 1335320)) (node (node (lf 116558232961156) (lf 7305739390291907379208) (lf 116558232961156) (lf 116558232961156)) (lf 869299194305118368) (lf 16577880247) (lf 981890282822516800)) (node (node (lf 1564827) (lf 945837291111579668) (lf 1564827) (lf 1564827)) (lf 118211795902611) (lf 9445859000902036996286) (lf 864791188308672536)) (node (node (lf 3288686605) (lf 101162317971504) (lf 3288686605) (lf 3288686605)) (lf 53332555816989) (lf 3178821) (lf 7084387489496965791790)))) (node (node (node (node (lf 286739) (lf 119858981978166) (lf 286739) (lf 286739)) (node (lf 131403384971431) (lf 990907372917112880) (lf 131403384971431) (lf 131403384971431)) (lf 1827031) (lf 3490139)) (node (node (lf 9731956875) (lf 860288695038050342) (lf 9731956875) (lf 9731956875)) (lf 103916399648923) (lf 16040943823) (lf 864783498371137576)) (node (node (lf 1946378259) (lf 108856349065228) (lf 1946378259) (lf 1946378259)) (lf 6912860231) (lf 8389615723) (lf 6420223621556246741008)) (node (node (lf 303139) (lf 111055640854564) (lf 303139) (lf 303139)) (lf 134704738771155) (lf 3375377) (lf 102265050841116))) (node (node (node (lf 1409359877) (lf 13825212494) (lf 1409359877) (lf 1409359877)) (node (lf 11215908654132681310224) (lf 972891881875308612) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 1990891) (lf 3277173)) (node (node (lf 114909770817673) (lf 134154915668084) (lf 114909770817673) (lf 114909770817673)) (lf 68723570860061) (lf 16846315699) (lf 95668451147822)) (node (node (lf 33537050976269) (lf 103358119936012) (lf 33537050976269) (lf 33537050976269)) (lf 14832771269) (lf 114852675792889672658288700) (lf 138548129792016)) (node (node (lf 1384489) (lf 118760543928356) (lf 1384489) (lf 1384489)) (lf 12618104422856248672278) (lf 3359007) (lf 105564391079976))) (node (node (node (lf 10134560903) (lf 9298086860234290741312) (lf 10134560903) (lf 10134560903)) (lf 101717107859607) (lf 6912794663) (lf 3506559)) (node (node (lf 15944596496403) (lf 7305658325498614562824) (lf 15944596496403) (lf 15944596496403)) (lf 516151) (lf 1135043461982863572) (lf 786499)) (node (node (lf 270363) (lf 115455969345548) (lf 270363) (lf 270363)) (lf 53331750412305) (lf 909407) (lf 1134999473395925016)) (node (node (lf 12416524425) (lf 93465736511530) (lf 12416524425) (lf 12416524425)) (lf 104576584825608357357961242) (lf 3359031) (lf 1134999473396383784))) (node (node (node (lf 756683911430455428) (lf 14965669900) (lf 756683911430455428) (lf 756683911430455428)) (lf 66524816023577) (lf 1925227) (lf 119859854393368)) (node (node (lf 3691192343) (lf 972886380290555912) (lf 3691192343) (lf 3691192343)) (lf 1153027620231119008) (lf 1693423836756623476) (lf 1135020368882270286)) (node (node (lf 1826959) (lf 1098959680723877908) (lf 1826959) (lf 1826959)) (lf 8929188018558074372242) (lf 8658067521) (lf 1116998268757737496)) (node (node (lf 7315218445) (lf 103361341259824) (lf 7315218445) (lf 7315218445)) (lf 53332555767837) (lf 3342661) (lf 864786792409727022)))) (node (node (node (node (lf 1204357) (lf 105565599039546) (lf 1204357) (lf 1204357)) (node (lf 1071961176664260774) (lf 14496399408) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 106390194929471084095471648) (lf 3440993)) (node (node (lf 11745222795) (lf 118760074952742) (lf 11745222795) (lf 11745222795)) (lf 138001260044443) (lf 2105553) (lf 963877533915988008)) (node (node (lf 10537361555) (lf 14495809548) (lf 10537361555) (lf 10537361555)) (lf 1035945575395639430) (lf 16980599027) (lf 756683908678221840)) (node (node (lf 1400995) (lf 120952453464100) (lf 1400995) (lf 1400995)) (lf 121510599237829) (lf 3178773) (lf 119857237147676))) (node (node (node (lf 2483134469) (lf 136353669906516) (lf 2483134469) (lf 2483134469)) (node (lf 133603213631667) (lf 118761215328336) (lf 133603213631667) (lf 133603213631667)) (lf 1597603) (lf 3408249)) (node (node (lf 114359947894926) (lf 118756382703624) (lf 114359947894926) (lf 114359947894926)) (lf 8389107741) (lf 68727597867109) (lf 12215148598)) (node (node (lf 85837127537679366701088780) (lf 14495907852) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 14765605060) (lf 139105067049149) (lf 8043645186436697161744)) (node (node (lf 31339370061863) (lf 1098992666072973348) (lf 31339370061863) (lf 31339370061863)) (lf 135804250415303) (lf 3309861) (lf 11275075624))) (node (node (node (lf 13355835527) (lf 9298140911126400680014) (lf 13355835527) (lf 13355835527)) (lf 9076653869361651925142) (lf 1892519) (lf 10939924496)) (node (node (lf 10182981046451145187346) (lf 828737101985349640) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1564855) (lf 8121147479) (lf 16643981379)) (node (node (lf 86441664369572614215221262) (lf 134148204101644) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 14027448465) (lf 2105583) (lf 12214255640)) (node (node (lf 129205167055019) (lf 936842188229836842) (lf 129205167055019) (lf 129205167055019)) (lf 9224371956933029675210) (lf 3473723) (lf 105564793733166))) (node (node (node (lf 92368641532038) (lf 105014500835364) (lf 92368641532038) (lf 92368641532038)) (lf 136901614297257) (lf 16040943787) (lf 878294296783290396)) (node (node (lf 14429642899) (lf 81366276538380) (lf 14429642899) (lf 14429642899)) (lf 680003) (lf 1693423836756607032) (lf 138551552344160)) (node (node (lf 2214830097) (lf 118758396182564) (lf 2214830097) (lf 2214830097)) (lf 51132995625029) (lf 17249050873) (lf 119853210615832)) (node (node (lf 4094042125) (lf 118760409694256) (lf 4094042125) (lf 4094042125)) (lf 121510733455517) (lf 3260747) (lf 927837187193028654)))) (node (node (node (node (lf 1335431) (lf 136351925076026) (lf 1335431) (lf 1335431)) (node (lf 4362477615) (lf 134148204101680) (lf 4362477615) (lf 4362477615)) (lf 942187) (lf 3539297)) (node (node (lf 1187857) (lf 882810541734133802) (lf 1187857) (lf 1187857)) (lf 9224227824150619963546) (lf 7852679219) (lf 11678277678)) (node (node (lf 12550627475) (lf 93461709930508) (lf 12550627475) (lf 12550627475)) (lf 5436383241) (lf 16846315739) (lf 100065222246416)) (node (node (lf 30239724216359) (lf 101162317971492) (lf 30239724216359) (lf 30239724216359)) (lf 119311307415701) (lf 3375385) (lf 9298023790048298139676))) (node (node (node (lf 4630814725) (lf 136354072559706) (lf 4630814725) (lf 4630814725)) (lf 1089971177395601554) (lf 7315693637) (lf 3187075)) (node (node (lf 3422724115) (lf 74770012209160) (lf 3422724115) (lf 3422724115)) (lf 139101174472861) (lf 13724936101522781798484) (lf 12886237248)) (node (node (lf 85837127663781805736230924) (lf 846777889042399244) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 114912858300615) (lf 1153060609606779068) (lf 981870486713761816)) (node (node (lf 26940786647049) (lf 120953527566372) (lf 26940786647049) (lf 26940786647049)) (lf 9076798002144061571222) (lf 3408175) (lf 9150404808059149271080))) (node (node (node (lf 1122313) (lf 860288693024784392) (lf 1122313) (lf 1122313)) (lf 35737953558569) (lf 16577781927) (lf 963877532305375248)) (node (node (lf 117108525670547) (lf 118756382998536) (lf 117108525670547) (lf 117108525670547)) (lf 96718788228421268288176160) (lf 16712130791) (lf 927848737836482614)) (node (node (lf 1564833) (lf 882786895388868628) (lf 1564833) (lf 1564833)) (lf 102158438002440724053245970) (lf 2023663) (lf 14630469656)) (node (node (lf 1053944578863022218) (lf 882806686598234160) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 9224371956382669815962) (lf 3473729) (lf 11677728814))) (node (node (node (lf 11476885643) (lf 105015708942372) (lf 11476885643) (lf 11476885643)) (lf 136351858475176) (lf 8389501029) (lf 13087506460)) (node (node (lf 13745439023113) (lf 945837291111350284) (lf 13745439023113) (lf 13745439023113)) (lf 1728707) (lf 16712114361) (lf 9663873040)) (node (node (lf 4362346521) (lf 936842186350477348) (lf 4362346521) (lf 4362346521)) (lf 46734814781461) (lf 17249018049) (lf 6420223628153316507676)) (node (node (lf 7315365925) (lf 936857579513495600) (lf 7315365925) (lf 7315365925)) (lf 14832803997) (lf 3457359) (lf 981880382721572910))))) (node (node (node (node (node (lf 155653) (lf 113261912113206) (lf 155653) (lf 155653)) (node (lf 91277957943850287122169870) (lf 990906273405468720) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 778327) (lf 3359063)) (node (node (lf 3154255887) (lf 14966161444) (lf 3154255887) (lf 3154255887)) (lf 94905178124558541550665754) (lf 1958119) (lf 11275624488)) (node (node (lf 10330428900450345598984) (lf 101158828146700) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1026937276495052932) (lf 9445854497302812229816) (lf 6420169578360718196752)) (node (node (lf 10805813393) (lf 103358119936036) (lf 10805813393) (lf 10805813393)) (lf 64327135043605) (lf 3318163) (lf 783712103512260636))) (node (node (node (lf 7158066364012550996100) (lf 138551351017536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670225) (lf 7674737348549831868472) (lf 3288670225) (lf 3288670225)) (lf 1925351) (lf 3244397)) (node (node (lf 82209907356971112272592904) (lf 14966161456) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 68723839311931) (lf 16577880275) (lf 927837191689322542)) (node (node (lf 1286173) (lf 93465736462348) (lf 1286173) (lf 1286173)) (lf 8634058124478159274122) (lf 2072701) (lf 119856431841296)) (node (node (lf 8486285992611741450374) (lf 990899676335603748) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9003002018649834406036) (lf 3473693) (lf 9150368779262130241576))) (node (node (node (lf 1105927) (lf 864791190456238134) (lf 1105927) (lf 1105927)) (lf 93696104730989123407855638) (lf 2007269) (lf 3383707)) (node (node (lf 14161436819) (lf 747672308155727880) (lf 14161436819) (lf 14161436819)) (lf 138551351550108) (lf 136905641205973) (lf 14631329882)) (node (node (lf 990895282853224602) (lf 107759387836428) (lf 990895282853224602) (lf 990895282853224602)) (lf 1712209) (lf 1007735) (lf 864783491727163416)) (node (node (lf 101716168335497) (lf 828755793683021866) (lf 101716168335497) (lf 101716168335497)) (lf 16644776150) (lf 3162419) (lf 9298023796645367906344))) (node (node (node (lf 79790579942186610048679940) (lf 105014500835340) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 66524279136281) (lf 1876137) (lf 1597464)) (node (node (lf 116558702747780) (lf 7674674271766769500168) (lf 116558702747780) (lf 116558702747780)) (lf 1153027620231151800) (lf 16577781975) (lf 981891934036115520)) (node (node (lf 1826971) (lf 118757188304916) (lf 1826971) (lf 1826971)) (lf 133605361361107) (lf 2105473) (lf 100062001020952)) (node (node (lf 7315267627) (lf 1098979471933243440) (lf 7315267627) (lf 7315267627)) (lf 51133398294557) (lf 3227973) (lf 7600923345159537033262)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214599734) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403384971407) (lf 115455969345584) (lf 131403384971407) (lf 131403384971407)) (lf 1827023) (lf 3318163)) (node (node (lf 9731956871) (lf 882810541465698342) (lf 9731956871) (lf 9731956871)) (lf 138001394393267) (lf 16040943791) (lf 878307491728326696)) (node (node (lf 3959660571) (lf 111055640756236) (lf 3959660571) (lf 3959660571)) (lf 1035945575865442498) (lf 8389615707) (lf 92368640737296)) (node (node (lf 319523) (lf 114354578391076) (lf 319523) (lf 319523)) (lf 119311307530389) (lf 3440913) (lf 105563585773596))) (node (node (node (lf 2483101701) (lf 136353267253326) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 1098986069003436100) (lf 1466419) (lf 1466419)) (lf 1925315) (lf 3342709)) (node (node (lf 87970662170760) (lf 666607512983797768) (lf 87970662170760) (lf 87970662170760)) (lf 4362575901) (lf 16309182643) (lf 107214061436974)) (node (node (lf 51129237020685) (lf 107756703318028) (lf 51129237020685) (lf 51129237020685)) (lf 120960239354052) (lf 114852675792889672121417788) (lf 7084369458605781860368)) (node (node (lf 26940786663461) (lf 108858899480612) (lf 26940786663461) (lf 26940786663461)) (lf 12618104422856248573974) (lf 3490079) (lf 113260972589096))) (node (node (node (lf 11208302727) (lf 9298122889031309770816) (lf 11208302727) (lf 11208302727)) (lf 135802102669479) (lf 1958119) (lf 107212047581200)) (node (node (lf 15944596496389) (lf 7674593206973476683784) (lf 15944596496389) (lf 15944596496389)) (lf 516143) (lf 1117027414004498644) (lf 1597536)) (node (node (lf 221207) (lf 1098993765584617484) (lf 221207) (lf 221207)) (lf 6510223377) (lf 115457138689183988937637950) (lf 11677319192)) (node (node (lf 101166412513416) (lf 972880885014036522) (lf 101166412513416) (lf 101166412513416)) (lf 104576584825608357357895706) (lf 3424567) (lf 9298275998224501112872))) (node (node (node (lf 79174032212100) (lf 14966161420) (lf 79174032212100) (lf 79174032212100)) (lf 66524279021593) (lf 7315742795) (lf 13087014936)) (node (node (lf 5838675991) (lf 972888579313844232) (lf 5838675991) (lf 5838675991)) (lf 1597507) (lf 13872528070710259515448) (lf 117660831187030)) (node (node (lf 8191210140627507527822) (lf 9002857866071852417044) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 8929206032956583854226) (lf 8658034785) (lf 1117005965339246616)) (node (node (lf 4094042149) (lf 891820483057057840) (lf 4094042149) (lf 4094042149)) (lf 68725987057693) (lf 3424585) (lf 9150449847353957941294)))) (node (node (node (node (lf 1597573) (lf 113262180548666) (lf 1597573) (lf 1597573)) (node (lf 1071961176664260750) (lf 134154915053616) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 12987084341976450596896) (lf 3473761)) (node (node (lf 11745222791) (lf 990896932522786854) (lf 11745222791) (lf 11745222791)) (lf 7010609527555859234970) (lf 17181819088) (lf 981891932425502760)) (node (node (lf 10537361547) (lf 120952453365772) (lf 10537361547) (lf 10537361547)) (lf 5436399685) (lf 16980599019) (lf 95667175669776)) (node (node (lf 1466531) (lf 7248150564) (lf 1466531) (lf 1466531)) (lf 134705007239381) (lf 3277077) (lf 10469769244))) (node (node (node (lf 4630618117) (lf 138552693194836) (lf 4630618117) (lf 4630618117)) (node (lf 133602945163411) (lf 1098992666073202768) (lf 133602945163411) (lf 133602945163411)) (lf 8929278100447367282850) (lf 3424633)) (node (node (lf 936836693155233928) (lf 74774038544392) (lf 936836693155233928) (lf 936836693155233928)) (lf 106115557187741) (lf 68727597867093) (lf 13087719478)) (node (node (lf 85837127663781805736280084) (lf 120952453464076) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 14765654212) (lf 141304224719037) (lf 864770299735310352)) (node (node (lf 26940786663433) (lf 990907372917112868) (lf 26940786663433) (lf 26940786663433)) (lf 135804250415255) (lf 3326245) (lf 136350717116456))) (node (node (node (lf 11208417415) (lf 105012487553032) (lf 11208417415) (lf 11208417415)) (lf 9076653869361651826838) (lf 16040911047) (lf 13087408144)) (node (node (lf 10182981044251920580612) (lf 882780298319101960) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1564847) (lf 8121147447) (lf 16644595832)) (node (node (lf 1319067) (lf 81367081975828) (lf 1319067) (lf 1319067)) (lf 1712273) (lf 2105535) (lf 12885426200)) (node (node (lf 837765199679471754) (lf 118758665191466) (lf 837765199679471754) (lf 837765199679471754)) (lf 8191345281055680184474) (lf 3506491) (lf 113261375242286))) (node (node (node (lf 92368641532036) (lf 12818186276) (lf 92368641532036) (lf 92368641532036)) (lf 136902151184553) (lf 16846250155) (lf 783715955829489692)) (node (node (lf 12282159239) (lf 81367081844748) (lf 12282159239) (lf 12282159239)) (lf 1614019) (lf 16712130777) (lf 1135043458626453624)) (node (node (lf 4362346525) (lf 93461709930532) (lf 4362346525) (lf 4362346525)) (lf 64327672045651) (lf 2105597) (lf 1135026961187029016)) (node (node (lf 7315365937) (lf 990899676335603760) (lf 7315365937) (lf 7315365937)) (lf 16980353243) (lf 3293515) (lf 9298086850338686091310)))) (node (node (node (node (lf 1597575) (lf 116561118134336) (lf 1597575) (lf 1597575)) (node (lf 3288719377) (lf 990889781804892210) (lf 3288719377) (lf 3288719377)) (lf 106994141370981130044981282) (lf 3228003)) (node (node (lf 26939175837705) (lf 105015708942384) (lf 26939175837705) (lf 26939175837705)) (lf 9224227823600260169882) (lf 7718199347) (lf 13087653934)) (node (node (lf 14698111123) (lf 828755793682972684) (lf 14698111123) (lf 14698111123)) (lf 180325276237832) (lf 16846315707) (lf 102264245534736)) (node (node (lf 56628540203047) (lf 936852081955274788) (lf 56628540203047) (lf 56628540203047)) (lf 134704738771093) (lf 3424537) (lf 95668786282536))) (node (node (node (lf 10000343173) (lf 138553095848026) (lf 10000343173) (lf 10000343173)) (lf 1089973376418857106) (lf 7315693605) (lf 3375485)) (node (node (lf 5570207763) (lf 828737101985251336) (lf 5570207763) (lf 5570207763)) (lf 105565801365660) (lf 13724936103172250566740) (lf 13087801408)) (node (node (lf 121508719763613) (lf 101162317971468) (lf 121508719763613) (lf 121508719763613)) (lf 8781650092566125297862) (lf 1139548161054572732) (lf 85768349646872)) (node (node (lf 31338833158153) (lf 134148204101668) (lf 31338833158153) (lf 31338833158153)) (lf 9076798002144061472918) (lf 3440943) (lf 9297978760649094119464))) (node (node (node (lf 22541666230281) (lf 118760074706952) (lf 22541666230281) (lf 22541666230281)) (lf 35737953558553) (lf 15503777959) (lf 107212048171024)) (node (node (lf 117108525670533) (lf 74774038839304) (lf 117108525670533) (lf 117108525670533)) (lf 96718788228421268019740704) (lf 16712130775) (lf 107214598307894)) (node (node (lf 1826977) (lf 891794094777827348) (lf 1826977) (lf 1826977)) (lf 102158438020455122562727954) (lf 2023615) (lf 786456)) (node (node (lf 8633913991695749628042) (lf 891813885987192880) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1810525) (lf 3506497) (lf 136351119769646))) (node (node (node (lf 13624500363) (lf 107764957872164) (lf 13624500363) (lf 13624500363)) (lf 1116998273120780456) (lf 1639378441399517284) (lf 864780749122306076)) (node (node (lf 18143619751945) (lf 118757188075532) (lf 18143619751945) (lf 18143619751945)) (lf 1613893) (lf 136905641107641) (lf 819734300642705424)) (node (node (lf 6509830169) (lf 118758664650788) (lf 6509830169) (lf 6509830169)) (lf 64327135158293) (lf 2105537) (lf 92369446043676)) (node (node (lf 7315169293) (lf 118760543928368) (lf 7315169293) (lf 7315169293)) (lf 139103053717661) (lf 3162451) (lf 1135002771931267118))))) (node (node (node (node (node (lf 286725) (lf 116560447045686) (lf 286725) (lf 286725)) (node (lf 91277957943850287122137102) (lf 114356457701424) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 778319) (lf 3424599)) (node (node (lf 5301739535) (lf 105014500917286) (lf 5301739535) (lf 5301739535)) (lf 94905178124558541550600218) (lf 1958095) (lf 13087604776)) (node (node (lf 10330428900450345582600) (lf 103358119837708) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1630279) (lf 2056315) (lf 85771570872336)) (node (node (lf 12953329821) (lf 107756703318052) (lf 12953329821) (lf 12953329821)) (lf 121510599237843) (lf 3260681) (lf 9297942725255005323292))) (node (node (node (lf 1089541) (lf 116562057658446) (lf 1089541) (lf 1089541)) (node (lf 4362477585) (lf 118759873151036) (lf 4362477585) (lf 4362477585)) (lf 1990887) (lf 3285391)) (node (node (lf 82209907429036952849072140) (lf 118760544919622) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4094124061) (lf 16577880243) (lf 927848737299611694)) (node (node (lf 51129237069845) (lf 97859890708492) (lf 51129237069845) (lf 51129237069845)) (lf 14027415749) (lf 68727329366109) (lf 9664462864)) (node (node (lf 8486322021408760414342) (lf 107759387836452) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9003002017000365523092) (lf 3490077) (lf 9297942731852075089960))) (node (node (node (lf 4765048839) (lf 9150449851752004452406) (lf 4765048839) (lf 4765048839)) (lf 93696104730989123407757334) (lf 1876165) (lf 3408255)) (node (node (lf 7748434236364146507923) (lf 6789149491433807593480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 532543) (lf 139104664461525) (lf 786467)) (node (node (lf 990895282651873428) (lf 108858899480588) (lf 990895282651873428) (lf 990895282651873428)) (lf 6510223439) (lf 1007727) (lf 92365419511832)) (node (node (lf 12416524455) (lf 846770192460939306) (lf 12416524455) (lf 12416524455)) (lf 16644776148) (lf 3309875) (lf 927833888658145320))) (node (node (node (lf 92918464454791) (lf 105014769303564) (lf 92918464454791) (lf 92918464454791)) (lf 35737953443865) (lf 2039977) (lf 107214866432024)) (node (node (lf 1237015) (lf 972878683709046792) (lf 1237015) (lf 1237015)) (lf 9445602264933595545760) (lf 16577650871) (lf 1135012670153392192)) (node (node (lf 1237135) (lf 990873288056373268) (lf 1237135) (lf 1237135)) (lf 133605361377491) (lf 8658067577) (lf 1116992771199516696)) (node (node (lf 2885984269) (lf 936852081955274800) (lf 2885984269) (lf 2885984269)) (lf 68725718605853) (lf 3260741) (lf 7822284274044454305838)))) (node (node (node (node (lf 1106053) (lf 136351656640566) (lf 1106053) (lf 1106053)) (node (lf 131403384938639) (lf 1098993765584617520) (lf 131403384938639) (lf 131403384938639)) (lf 12986944728738600452128) (lf 3375457)) (node (node (lf 11745239183) (lf 936853736994242598) (lf 11745239183) (lf 11745239183)) (lf 103916399583387) (lf 16040714415) (lf 927848736896958504)) (node (node (lf 6107144219) (lf 114354578292748) (lf 6107144219) (lf 6107144219)) (lf 963883583311200390) (lf 8389615675) (lf 7084306408210998558736)) (node (node (lf 417827) (lf 115454224236580) (lf 417827) (lf 417827)) (lf 121510330785989) (lf 3457297) (lf 113260167282716))) (node (node (node (lf 4630585349) (lf 138552290541646) (lf 4630585349) (lf 4630585349)) (node (lf 11289920813158002606098) (lf 972891882009526342) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1990851) (lf 3252619)) (node (node (lf 936836693155233928) (lf 74769206706184) (lf 936836693155233928) (lf 936836693155233928)) (lf 8389140541) (lf 9224480056519836713138) (lf 1135002774548742190)) (node (node (lf 51131384569869) (lf 114354578391052) (lf 51131384569869) (lf 51131384569869)) (lf 13960298692) (lf 114852675792886373586534460) (lf 9150404794865009737744)) (node (node (lf 31338833174565) (lf 118761215098916) (lf 31338833174565) (lf 31338833174565)) (lf 119311441748167) (lf 3178789) (lf 116559507521576))) (node (node (node (lf 13355786375) (lf 1116998268757999680) (lf 13355786375) (lf 13355786375)) (lf 7010591510958326464662) (lf 2023655) (lf 878294295977984016)) (node (node (lf 46731190542357) (lf 972868788104249352) (lf 46731190542357) (lf 46731190542357)) (lf 1581247) (lf 1135043461982748884) (lf 16643981347)) (node (node (lf 221199) (lf 14496399372) (lf 221199) (lf 221199)) (lf 1712335) (lf 2105595) (lf 864786790262095896)) (node (node (lf 1400875) (lf 8117414162626811232298) (lf 1400875) (lf 1400875)) (lf 138003407855819) (lf 3359035) (lf 100067235512366))) (node (node (node (lf 756683911430455428) (lf 105013292859412) (lf 756683911430455428) (lf 756683911430455428)) (lf 106115288719529) (lf 7315742763) (lf 138551552344088)) (node (node (lf 5838921751) (lf 972891877848776712) (lf 5838921751) (lf 5838921751)) (lf 565315) (lf 1693419988264583224) (lf 119859854442586)) (node (node (lf 1318945) (lf 91262686642212) (lf 1318945) (lf 1318945)) (lf 8929206034056095482002) (lf 8658034753) (lf 1135020364117164056)) (node (node (lf 3288637453) (lf 936856480001851440) (lf 3288637453) (lf 3288637453)) (lf 14832853205) (lf 3162443) (lf 9298023799943902789678)))) (node (node (node (node (lf 1138823) (lf 116560715481146) (lf 1138823) (lf 1138823)) (node (lf 1071961176664227982) (lf 120953527566384) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 942181) (lf 3490145)) (node (node (lf 13892706439) (lf 1098983323579875366) (lf 13892706439) (lf 13892706439)) (lf 9224227824150620029098) (lf 1990771) (lf 107213658783784)) (node (node (lf 12550643867) (lf 7248052236) (lf 12550643867) (lf 12550643867)) (lf 4765294601) (lf 16980599003) (lf 783705506442493968)) (node (node (lf 10773348921001831055364) (lf 134148203610148) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 121510599237781) (lf 3293461) (lf 136349911810076))) (node (node (node (lf 2483200005) (lf 136353804124246) (lf 2483200005) (lf 2483200005)) (lf 837769598262853778) (lf 1876069) (lf 3449251)) (node (node (lf 114359947894920) (lf 666607514057605128) (lf 114359947894920) (lf 114359947894920)) (lf 139101174472891) (lf 13724936103172250681428) (lf 12483584058)) (node (node (lf 85837127663781805736280076) (lf 7248150540) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 100949364644900102929465358) (lf 139104664395965) (lf 9150449830861283524624)) (node (node (lf 31338833174537) (lf 14496399396) (lf 31338833174537) (lf 31338833174537)) (lf 135804116164807) (lf 3424553) (lf 138549740404776))) (node (node (node (lf 13355901063) (lf 860278797419986952) (lf 13355901063) (lf 13355901063)) (lf 9076653868811560468630) (lf 16040911015) (lf 878301992559493136)) (node (node (lf 10182981046450943836164) (lf 891787497708060680) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1581121) (lf 7986667575) (lf 16912769148)) (node (node (lf 1319063) (lf 118757188206612) (lf 1319063) (lf 1319063)) (lf 1728595) (lf 2056439) (lf 13825064984)) (node (node (lf 1053944579064422562) (lf 1098997067743658026) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9224371956933029675162) (lf 3350935) (lf 116559910174766))) (node (node (node (lf 5033271307) (lf 14965669924) (lf 5033271307) (lf 5033271307)) (lf 105565532897448) (lf 15772246187) (lf 878297595318222876)) (node (node (lf 14429642887) (lf 882786895388639244) (lf 14429642887) (lf 14429642887)) (lf 1630403) (lf 16712130745) (lf 756683904919994384)) (node (node (lf 6509830173) (lf 828755793682972708) (lf 6509830173) (lf 6509830173)) (lf 51132995624981) (lf 17249050817) (lf 136347495694360)) (node (node (lf 7315267597) (lf 107759387836464) (lf 7315267597) (lf 7315267597)) (lf 14832853149) (lf 3359055) (lf 954858784957300782)))) (node (node (node (node (lf 1204363) (lf 119859653066816) (lf 1204363) (lf 1204363)) (node (lf 35737416622121) (lf 7674692312553558081592) (lf 35737416622121) (lf 35737416622121)) (lf 1892581) (lf 3260771)) (node (node (lf 44531361882121) (lf 107764957872176) (lf 44531361882121) (lf 44531361882121)) (lf 1548349) (lf 16577896691) (lf 878301994572759086)) (node (node (lf 12550627467) (lf 846770192460890124) (lf 12550627467) (lf 12550627467)) (lf 180325276221448) (lf 16846250203) (lf 105562780467216)) (node (node (lf 100617059377319) (lf 118759872757796) (lf 100617059377319) (lf 100617059377319)) (lf 121510330671253) (lf 3473689) (lf 7084333443002902364200))) (node (node (node (lf 13221568645) (lf 16643981408) (lf 13221568645) (lf 13221568645)) (lf 8929061901273685835922) (lf 7852564549) (lf 3391869)) (node (node (lf 5570453523) (lf 118756382900232) (lf 5570453523) (lf 5570453523)) (lf 138551351550138) (lf 136905641320661) (lf 13825761358)) (node (node (lf 121508719730837) (lf 936852081955274764) (lf 121508719730837) (lf 121508719730837)) (lf 8781650092566125297806) (lf 1153060609204125884) (lf 1134992876326060056)) (node (node (lf 31339370061833) (lf 828753594659766310) (lf 31339370061833) (lf 31339370061833)) (lf 9076798001593970114710) (lf 3457327) (lf 7600923341861002149928))) (node (node (node (lf 1677860873) (lf 1098983321566609416) (lf 1677860873) (lf 1677860873)) (lf 66524816023607) (lf 2040039) (lf 107213658325016)) (node (node (lf 85771907383428) (lf 972875385174114312) (lf 85771907383428) (lf 85771907383428)) (lf 106115557171361) (lf 16712130743) (lf 1135014320695902262)) (node (node (lf 1269911) (lf 909808493555744788) (lf 1269911) (lf 1269911)) (lf 120410953392339) (lf 1958111) (lf 16643981336)) (node (node (lf 3288686629) (lf 936849882931986480) (lf 3288686629) (lf 3288686629)) (lf 53332555817045) (lf 3522881) (lf 138550143057966))) (node (node (node (lf 1946296333) (lf 108864469516324) (lf 1946296333) (lf 1946296333)) (lf 136352328261800) (lf 1957999) (lf 981891931620196380)) (node (node (lf 31337759285257) (lf 81371108376588) (lf 31337759285257) (lf 31337759285257)) (lf 11953940565910645915652) (lf 17249018073) (lf 864770297587499024)) (node (node (lf 4362346513) (lf 93465736462372) (lf 4362346513) (lf 4362346513)) (lf 64327672045637) (lf 3162371) (lf 95667980976156)) (node (node (lf 7315365901) (lf 111057922768944) (lf 7315365901) (lf 7315365901)) (lf 16980353181) (lf 3277139) (lf 9298276001523035996206))))) (node (node (node (node (node (lf 155659) (lf 117659958689846) (lf 155659) (lf 155659)) (node (lf 91277957943849737030778894) (lf 1098992666072973360) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1827035) (lf 3359067)) (node (node (lf 5301985295) (lf 860285396503117862) (lf 5301985295) (lf 5301985295)) (lf 103916399648939) (lf 1958063) (lf 878301994170105896)) (node (node (lf 1269787) (lf 107756703219724) (lf 1269787) (lf 1269787)) (lf 5839118407) (lf 8389615731) (lf 7822122127965194256400)) (node (node (lf 12953329809) (lf 108856349163556) (lf 12953329809) (lf 12953329809)) (lf 119311307530437) (lf 3326221) (lf 100066027552796))) (node (node (node (lf 872488965) (lf 119860592590926) (lf 872488965) (lf 872488965)) (node (lf 35737416572945) (lf 972886384317087812) (lf 35737416572945) (lf 35737416572945)) (lf 1892547) (lf 3482023)) (node (node (lf 82209907429036952849072136) (lf 1098987173548294214) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8389107771) (lf 16846315731) (lf 981891932828155950)) (node (node (lf 51129237069837) (lf 101158828245004) (lf 51129237069837) (lf 51129237069837)) (lf 14832722117) (lf 68727329366077) (lf 136349106503696)) (node (node (lf 8486322024707295297670) (lf 1098986069003108388) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1761367) (lf 3522845) (lf 100066832859176))) (node (node (node (lf 9597689991) (lf 1116992771199860790) (lf 9597689991) (lf 9597689991)) (lf 101717107957927) (lf 16443547845) (lf 3441023)) (node (node (lf 1220629) (lf 7231871349203642138632) (lf 1220629) (lf 1220629)) (lf 516155) (lf 1135043461982863588) (lf 1335392)) (node (node (lf 990895282853224596) (lf 114356457701388) (lf 990895282853224596) (lf 990895282853224596)) (lf 5436465169) (lf 1007711) (lf 1116985074618007576)) (node (node (lf 11342766217) (lf 936842186350526506) (lf 11342766217) (lf 11342766217)) (lf 51133398278219) (lf 3326259) (lf 9298086847040151207976))) (node (node (node (lf 92918464454789) (lf 12818186252) (lf 92918464454789) (lf 92918464454789)) (lf 66524816023593) (lf 136354878750888) (lf 113262784528408)) (node (node (lf 1677910023) (lf 972885280778911752) (lf 1677910023) (lf 1677910023)) (lf 1153027620231151776) (lf 2039929) (lf 113262784675918)) (node (node (lf 1564815) (lf 81371108605972) (lf 1564815) (lf 1564815)) (lf 133605092909203) (lf 8658067553) (lf 105559559241752)) (node (node (lf 7315218469) (lf 990895278289027120) (lf 7315218469) (lf 7315218469)) (lf 68725987057749) (lf 3293509) (lf 8043645202929371578414)))) (node (node (node (node (lf 1138821) (lf 138550679928886) (lf 1138821) (lf 1138821)) (node (lf 855780147877691534) (lf 120960775323696) (lf 855780147877691534) (lf 855780147877691534)) (lf 12987084341976450695200) (lf 3408225)) (node (node (lf 13892722831) (lf 945860936248999974) (lf 13892722831) (lf 13892722831)) (lf 138001394393259) (lf 1958097) (lf 954870334661230632)) (node (node (lf 6107389979) (lf 115454224138252) (lf 6107389979) (lf 6107389979)) (lf 1035941177349128326) (lf 8255135803) (lf 7600815242275805528080)) (node (node (lf 1368227) (lf 14495907876) (lf 1368227) (lf 1368227)) (lf 117112149942421) (lf 3490065) (lf 116558702215196))) (node (node (node (lf 1409392645) (lf 14227865684) (lf 1409392645) (lf 1409392645)) (node (lf 11289920815357025861650) (lf 118760544239686) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1990819) (lf 3375481)) (node (node (lf 114358941237384) (lf 74770012012552) (lf 114358941237384) (lf 114358941237384)) (lf 68723839311901) (lf 2007157) (lf 1135014320159031342)) (node (node (lf 85835946946058649289785356) (lf 115454224236556) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 14765654218) (lf 139105067245757) (lf 7084387473004291375120)) (node (node (lf 22542605918217) (lf 114356457701412) (lf 22542605918217) (lf 22542605918217)) (lf 135804250415315) (lf 3260709) (lf 117659019165736))) (node (node (node (lf 11208351879) (lf 1135012667535917120) (lf 11208351879) (lf 11208351879)) (lf 9076653869361651925158) (lf 1892551) (lf 878297594512916496)) (node (node (lf 83418980732527781374738436) (lf 801715503818473480) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1564859) (lf 2023543) (lf 16644333688)) (node (node (lf 188431) (lf 120953527566348) (lf 188431) (lf 188431)) (lf 14027448465) (lf 2105591) (lf 1135002771930857496)) (node (node (lf 3959808043) (lf 972891880130478122) (lf 3959808043) (lf 3959808043)) (lf 138003407855771) (lf 3391803) (lf 102266258800686))) (node (node (node (lf 92368171745412) (lf 860278798225293332) (lf 92368171745412) (lf 92368171745412)) (lf 136902151184567) (lf 16040943819) (lf 756694358065217564)) (node (node (lf 12282159251) (lf 972892977360420872) (lf 12282159251) (lf 12282159251)) (lf 614467) (lf 1693423836756623416) (lf 136352529055840)) (node (node (lf 2214830105) (lf 828753594659684388) (lf 2214830105) (lf 2214830105)) (lf 1744981) (lf 8657838145) (lf 1135023662652096536)) (node (node (lf 7315267621) (lf 945863679390810160) (lf 7315267621) (lf 7315267621)) (lf 139103053766869) (lf 3244363) (lf 7822347324439237607470)))) (node (node (node (node (lf 1204359) (lf 12483035194) (lf 1204359) (lf 1204359)) (node (lf 3288719401) (lf 1098999263142838320) (lf 3288719401) (lf 3288719401)) (lf 876647) (lf 3514795)) (node (node (lf 13892968591) (lf 105014769352746) (lf 13892968591) (lf 13892968591)) (lf 9224227824150620029082) (lf 7852679251) (lf 1135014319756378152)) (node (node (lf 14698127515) (lf 134148203511820) (lf 14698127515) (lf 14698127515)) (lf 5436399625) (lf 16980598971) (lf 9150368766067990708240)) (node (node (lf 1368103) (lf 846777889042399268) (lf 1368103) (lf 1368103)) (lf 134704738771141) (lf 3326229) (lf 138548935098396))) (node (node (node (lf 4630683653) (lf 14630518874) (lf 4630683653) (lf 4630683653)) (lf 1089973376620322978) (lf 7852630117) (lf 3506553)) (node (node (lf 1543675923) (lf 747672307484622856) (lf 1543675923) (lf 1543675923)) (lf 139100906021021) (lf 13724918087124272316500) (lf 13087752250)) (node (node (lf 85837127663780156267462668) (lf 134148203610124) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 100949364644900102929432590) (lf 1153060609606975708) (lf 10469212184)) (node (node (lf 31339370061861) (lf 134154915053604) (lf 31339370061861) (lf 31339370061861)) (lf 9076798002144061571270) (lf 3359023) (lf 7084369471799921393704))) (node (node (node (lf 13356032135) (lf 105012487651336) (lf 13356032135) (lf 13356032135)) (lf 1515577) (lf 16577781959) (lf 927848735286345744)) (node (node (lf 10182981046451145187332) (lf 936823494652854280) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 96718788228421268288241696) (lf 16712130803) (lf 16913031292)) (node (node (lf 1319055) (lf 81371108507668) (lf 1319055) (lf 1319055)) (lf 102157552558725185994768402) (lf 2056431) (lf 14227767320)) (node (node (lf 1053937981793255562) (lf 846777889042399280) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 9224371956933029609626) (lf 3440961) (lf 117659421818926))) (node (node (node (lf 11476787339) (lf 105015306240036) (lf 11476787339) (lf 11476787339)) (lf 136352328261814) (lf 1126030764498567338) (lf 10940022812)) (node (node (lf 14429905047) (lf 936830091722391564) (lf 14429905047) (lf 14429905047)) (lf 1663171) (lf 16712114393) (lf 783705503086870544)) (node (node (lf 2214797329) (lf 846770192460890148) (lf 2214797329) (lf 2214797329)) (lf 64327135158341) (lf 2105593) (lf 138546787385368)) (node (node (lf 4093943821) (lf 1098986069003108400) (lf 4093943821) (lf 4093943821)) (lf 16980353237) (lf 3440975) (lf 963865984212058158)))) (node (node (node (node (lf 1597579) (lf 12885688384) (lf 1597579) (lf 1597579)) (node (lf 35737416622097) (lf 7305793459875714990136) (lf 35737416622097) (lf 35737416622097)) (lf 1925349) (lf 3309923)) (node (node (lf 44533509398537) (lf 122609505796144) (lf 44533509398537) (lf 44533509398537)) (lf 4362575931) (lf 16846332147) (lf 864786796906020910)) (node (node (lf 14698373275) (lf 936842186350477324) (lf 14698373275) (lf 14698373275)) (lf 1663051) (lf 16846250171) (lf 113259361976336)) (node (node (lf 100616656707719) (lf 103361341259812) (lf 100616656707719) (lf 100616656707719)) (lf 134704470204565) (lf 3490073) (lf 7600842277067709333544))) (node (node (node (lf 13221666949) (lf 16912449632) (lf 13221666949) (lf 13221666949)) (lf 1499191) (lf 7852564517) (lf 3416479)) (node (node (lf 12013707411) (lf 990866690986508296) (lf 12013707411) (lf 12013707411)) (lf 1135012671898730652) (lf 139104664576213) (lf 13826023502)) (node (node (lf 846764701413228692) (lf 103361341259788) (lf 846764701413228692) (lf 846764701413228692)) (lf 8781650092566125265038) (lf 1056891) (lf 11274616856)) (node (node (lf 89462576903014139050622984) (lf 882796790993518630) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 136903762043093) (lf 3506479) (lf 864783493874843688))) (node (node (node (lf 2751602697) (lf 12818087948) (lf 2751602697) (lf 2751602697)) (lf 31339772715033) (lf 1892521) (lf 107214061027352)) (node (node (lf 116558702747794) (lf 7231952413996934955016) (lf 116558702747794) (lf 116558702747794)) (lf 141300197728441) (lf 16577880279) (lf 864793393975787578)) (node (node (lf 1269903) (lf 936830091722620948) (lf 1269903) (lf 1269903)) (lf 133605092925651) (lf 1958079) (lf 16912449560)) (node (node (lf 4094042155) (lf 118759604289584) (lf 4094042155) (lf 4094042155)) (lf 68725987057755) (lf 3547567) (lf 9297978763947629002798))) (node (node (node (lf 9887580933094851559428) (lf 115461539381284) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 1531963) (lf 7449731119) (lf 107212853477404)) (node (node (lf 10330320810210796666888) (lf 93461307228172) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 15369674949) (lf 17249018041) (lf 79171279847440)) (node (node (lf 6509830161) (lf 97859890708516) (lf 6509830161) (lf 6509830161)) (lf 51132995510293) (lf 3260675) (lf 7084333436405832597532)) (node (node (lf 1433647) (lf 945870276460675120) (lf 1433647) (lf 1433647)) (lf 794719) (lf 3293523) (lf 102266795671606))))))
set_option maxRecDepth 524288 in
private def p15378 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x22e231fca65030e18f611187268c7302140534635901a06643ed462d86ee2562314c4870421189e06184ab0475185e29484370a5511560c78454841b0b4c106423385a208ca305c3ff149518261688a80881f15ac20740a182e202822fec18514e5177e2898a5a83fb07e40fe44118e821d1a162c2c514d90bb61768a74880315ec24943cb88020f2a0acc1590bf9080e1658202843f05f410f424587fe1042117c2c9048908161658204840f0b2c1034195831206520c6c18d045d0d661628a3485af0b1416b42fd85da0bf2178c2f106b10d5e1788356866b101419a45dd8bbe17720a8c61702a1169630b85a48bab185c304458f8c2e163a2cfc6170b3d16ce2ea85b28b0f17542c345c78baa171a2ffc60b0bfd17e631385f88b7b189c2de46058c6a18122f5c6350bd5189631f863c8b9f18fc2e7461b8c86186a2bec6430af9181e32186068c07190c30145f58c8617d22e6c6430b99172632185c88c43189431445ef8c5a17ba201c639080517ee31c85fa8a9719142a5461f8c92152a30ec6470a95186e320854a8837187420d45ab8c36106a2d4c621083515fe30f841a82a316ac0a8457d8b520542005c57f0015100e2be800a85030b1c1404283858e0a0a142c2c705090f2620083c88753100c1d443ab88060eaa19bc405066d0c86177832086b70bc41ad4a9787fe103a206c3ff08192a3e0c08a8e95130b3c544430385e60c0a071c40701c52a0e1668a82950b0b3c5424a6988b629a216dc56f05b529f60c38a7294c3101c530453d85a614f2523c445148d084616982108683102c1a041d38322074a0ebc19103ad07560c881d487a3101c1e8432385ee0c8a19dc40b06750cfe205833e849f0b44127425385a2094a12ac2d104a90a6e167829a852b0b3c14a4293859e0a4a0d2c18f0349069e0c781a683b306440ec4235832608d211cc19304710db617c836c86230bd418843bd88120ef21ddc40907750ee620483b8849b0b44126425185a2094251ec2cf147908f60c9823c846f064c11b423b832608ea0edc19103b50c3e17a830e86170bd4185430d85ea0c321b5c2f906d50ede20483b685c70b3417142e5859a0b92170c2cd05c10f6620383d887ab101c1ea43d3880e0f4a1ebc40707ad1da60c88a7c886310c43b44a71830a29c252cc19314b129461688a5080a7063c029422d817208b451580d4809f02cc02781a2952b0404549c6110b3718d42cd45b58c6a16d22e5c6350b9508362b0820d02d5024e049809100452a46213801b03452a3e1ff856f081d2a3615583e90f712a2e169808d0a79169e2b583e90ec205d430c81330bbe169a3dcc1810f712a2628b829488270ffc2094303807a0c0a543c45108cd2406241848108651ede30886338c6a18ca3b0c3ff02ea0fa420747418ec21edc3a1825d0e811ede13482630f6d1d86135826104ce1d823b2c54f0aaa14da3a3c7650e8d21164fb896906f2283222ac57314b6115421947b987fe15bc2078a5f13911da6213801b03490a5e16782968ecb1d94132825b0f711d963e0825f10891d1e3b2874704b21da222cc013003601a222ac45908aa1582116c18d045907f60f981fd12012a1628b829694b715cc52d4a838aea0b921b4c2f906d12a0612980f300dd29fe17a844f061d06860c7845103410a66167829894fb11d403d81d894f7060c058421585a6085253cca7914f62004134880c94f7096c131882094f31d743a8825d0ea529de0198a7588720bf22f3c60b0bcd165630585948a6b14d41c984c88b2f17542cb4a3f88b628fa539c08d016129c615c8a6f8aea0b9a16cc567058a060415682d894db15a416b4a6b830e0b9a515c0b50b21170e28885710ac102d631c85c2815f02d40ab80ae934f269c21f843b1455269e4d28437134d090e164824285b70b1416d4a69848e28fa119c023148208cc12845b78c8616da056c15902ce02b2533c60f0b4318fc2d045118a26144421941a3831e068a51fc18f147d0ba6166857904de0ba2532c2cd05d1298e0a680a4879704341e5433d8816025c19e4a618a320d8c1ea4a5f8bb6185630b861485b7060416d4a5d859e147c52dc4810ac1296625580c30471051e0468187015505160a28153028d295e243849294ab15cc29b4a538c06190c2cc4623851a05aa2f1c5e30c5a188a528c4e501ee0942527c015001e01aa526c37b01760352525c17502a2103c2d486430c1929262d785938c4a164a460c59f0c2e18da459c34d115b121424945fd82ae055410a855904a514f6243821481c714541ea40df81c6004406f407380e607bc0f688b280e722b40fa88c080e301cc006807089fb13cc27e856080a711440e2824900a6069219ec48d0679084e16982128a7714ec2a6853c8be7102c19e45ed8c7217b22c0c5810bf9083e169820e8b07160c2f94a478732291617983029487184c2c6c6270b19290607980ef00450b9e16682e6843f020c10f80a6947f015c0d24a3d85660614173463b8b9a190c31d49c9858a0b62266c06500ce008a050c07d01411326266842109912466491891903f62722491c1ef03da07744914a3b9202264c0f48972947326d44c781f5122128de4dd899503ea245a49bc1fb03de24da45ac15702be050a455ca371156009c01588f0915728dc45a8031115528de014802f006a22b251ac18105ad) (q (ReplayFast.packedGroup 6 0x83c10a848b03b10a0e141883c8a0f03a440642838e4e168c2b985070e4e168c2b983ff0f2a01f40b8800b0da61b3c459882b010a0a0c112821b10421f6c16682b5090e20643ae846308be0b1c085851100ba028c2c4857d01d603a441a880d079310244d142838b460ffc3ca807d02e2002c14e80a50b1216342e686130bb2191441082b510321d74163810b0afa039407580e9106a203420984e504da094429f822b05050c761f983f7107220c418e850f06f20f224d9c29d113f1914368c5db0c2a104a324c087066d168e4208795107a0b0c3ae85a30e4e0d4c536800b0eba168c39383eb0ace05d412286110b3615ec0c38a6504da203412b875d01d205d4081863d80b202ba31ac52107b1168e1f58567069601f40ba829d048a183c30985a10b1a04d40a6805d014508062498a57140a12040e281c90fb6270405982010112075c4e84407811602ca1fac11f07ad0f2e0fd891e816f043c287828480d324840fd89d2801701a42b9800b107a1ecc14e863d016e1e5415c82b7104206041fa85a30c8a0d4c2ed87270b1e18e205bc0690ae620f43d986d30d9e02dc1ed83e907c220c441c84070a2a032c320890109260d4c54384670e4e1134111856105a60b4431a8884816f20f40ba80690c7a15cc00587b3053a0f2c2f28821056a206408585a306a61c9c03e80b70c71168e5028a570926079c24081d5138d0f2e0348573107a1ecc11187270b460f2c3ae463d80d215cc073883c81970f6c1f48537097e20c2034c0cb0c7a20f4034882103021ecc14e83f50c8a176c2c786d10e4e192431cc34d1056017c31c46d18f6620841fa83530c910fd611383f506a61c9a31ec83d019629dc1a1818314c50fd610e82270fb61c9c0468a7a819701a416140818102023c101847f105501a6420863d14ea032c15987b3030a0b3441e83f50da21c9c1118a0307ce0f7c4188839022e1d7444f805b00d2235a368c1850da21eca1fac2b3103206142bd800b107a1ecc14e83db0da21c9c0bf8223125a07941fa46d1903229f405887db0112085c0e781d3138d032e53a88410f2a1b4406587268da31ecc11189b2819720f44208a750f2a05d42b383eb048a15ec005860d0b6e18f40c380cb10561b4453e87db010e11fc10181e512592a0602581a287eb14342b383f51072043c14285d30c2a2a5a53ac83d14ea29de1a5872694eb18f441e8a6d830e298e0658345105518f641e88410ace1ecc1a1863d06a61c9c0bf834d1056017c04280a70b1a184c2094a35946a09124d9c83d02fe159c14e83eb048a183c30985a10b1a01f453181348c7b1ecc1a9863c934713942b04649904219243d9498f88a2068a45fc16f0eb91b463d9821714ae1f6a366c48103b519263ae827d04ca277210fc82b0306032a0dfc1770eb9032e04780b080171ecc14e800b037e0ae4410822107fa20f42b781811392176c2c786490e4e0d2c02f80a7043e020404287db1056121c1a6833f01960cca324c00b037e0ae441087b304420ff415b8353065e1da451d46458ade2722320c4c50a6d18fe53381348a0f0d242834617811a0e922f2c56f1392297c12241bf8f661d740df872700b6088c03888b8837f1d743ca883d0bca0f6c1f483e1106220e41a981be8bcb20f43d9879500160f2c2d1c3530926155c24185370b3f110c2334535821604d21e5c1750796039c2064507916620aa1e5c175053a183c30c85a10bba0f2c41082b51032042c09980cd07ee20c21e5c56f079506fe00585150da61b3c29b84c5097e2404249400b837e0f6c0058841107a0f9c1ef88311072101c08b85670f660a743ae806102f6141c393834b0826184430986190b3616342ee83cb1042088c053814f030a299412b81028a0f1d740bd85670f66060c0a080c701b6141c41082cd14ca095c082859b0c22104c1a180af0c8a01ba283c265058a04142cf85da837f002c3d9829d037e06140c1883d10421c9c11387b8837f1d7442087b3053a20f42b3817b152e18642ee81bf10420f2e1328358837f210441e85670eba05ec54b860f0c4a18342e686110b6a166c3d9806100160a7415988190a1a14ac532875d0f66095c13c810301ca052c0758283050a20d411581e309ca06fc0cb82548017002c16143a5890e084a005c7b30eba002c31f8a65030e01c43204357891a084a073c34301cd081623f820481cf0d14456882a819711142278466816f02dc09a400b84ae002c13c40b78b1a168a005c7951082002c1f5883c801702dc3d9875d00c21e540b78841053a264441e8567152e263c308860d0c1e0f1429a8649070a166c30385a10c4a0dbc4ca8953131a040c24b80cb0192052c073800b026902de3d9875d00c21e540b78841053a1b4441e856707d62a5c308860d0c1e166c30385a10c4a040c08280e5029603ac05b80e7018e032c0668135106a20c42728a6d077a0f2c45f89b3009a01bc01e89a3074a12bc294852d0a1629dc1ab85810bc90f2e3ae83eb02de159c54b860f0c4a1834303829d0016141c0fa852a801720c41f585670da21b341f688390a160f2c294861700ea12dc310800a94db0d541ae88390a160f22034c64500d2296e06d8140949720e418f83ca946b14ac3a3c6250c1d1d0630d860c8c930e5406f46478afa1832322c047009205aa321c485067d19060c3872700b6) (ReplayFast.packedGroup 6 0x10fc0ca85af0c4220c4273827714f22222415c6210b5d1f6e168882b059a20043d382d30fb520d601f8a448fb71f6c3e6482b85a20b3413a882a90630b3c1688237092a128425b889490570b3440c88889043111418148199032096412f875290331cfc12d87a88fb70874442464386a2190a212c2c70a1a186a1b3c425061e0d9a3dcc191031e08421b3c3670779129625484a48a5714342954607810e181a0a1c1830285148608f852107a91e56044808b004508be26a80ed045d09ce139879481970ac40e780ca8f670fac09a43a981d613441d447958af229923aec389077918fe0ba810d07c218fc54b45f784c617da3a3c26301d2134c117473d8e7a249c0f789028e7b07ec0fa89808e4f24ec0f689988da728e436981fb03de24c2369ca1103da2532367c0f70779191e1ef873c8a17142c150464582f6040a2fcc4d109d517de07485888bab00f403745b983ea26e22dbc00f002a01ba2c4c56b040305ec1004407802e006400d80150306133420345638af622ca2a6c54d092512261fc8a5b0222008a096c1d7091204b2294c983125207944e2433d87fe03ac323841282370cf408d8234838712340e1450780ba040a19eca59067a08da1e9c47303b10d5e285852a867b12a41ea431d8bf2184a088c11101b20502170c3e702f60b8205fc0bf04690c0607b83ba85c32a5c3a3852880830c0402042a18ace28d210fc2f905ee0f4a0e1c0970429019619e876900c9037600b80dc837f16242fb412784da29942a7855101cd04162e785b881cf067410a816504a5020622d80570621019604b8356801720f40828727001618e44108065024e060c3ca82af1082039c0404065824e04143938157001618e4410806501020d0c057821904421f6c3d9853d033a070c53c893903da265a093c1050e4e002c31c882100ca02041a182e080cb02041a18127020a1c9c10f8065010105ce3a38a96824f20f40df8841024e208418e8795001605cc15088190a2e14162b9853882e706fc420831d0f2a049c410817301020d0c00586450bb617542b98539065e141c2828515149506fe0938821063a1e5400581be863b20f409388210f2a0aac1ed81270f722082096c4750be5049e093800b0c71049e393810581020d2c41e4081824e04b40408105104220ac0c182e194e608643ed413f83ae0224058412d905602040c1812700161b4c3678a7b015e057c044808b027e00ec01180d9078a2802082c00b010220ac0c1812714f6057c09f80af0eba031c45a83db00b229ac170883d0ac6095c0bd810504890206415812700161e54040812d05b22084155821904421f6c3d9808d0a7a06740e2831c87eb075c0e9847507e904b60408795024e002c4f2892d025a04a4501895f07ee037a040c8410f2a16dc040815f02a6049c058882a8b6f049c00582b1127a07b44cd40818f2a22fc040431d94f22872040c79501020f2c41e40819056049c30686190b6e177418e882114fa1f6c4158187024e002c0588a6b13ca02042a682a9039a20d2415c72710562084093800b044a20c241ac299103120ae00585fd105520c64f2898b03ee24b2415c727001615ec17382e302ae20ac111821b0f661f6c0e2853c90571e54393807d024e24b2406c60d0825049e1a981268c7315ec53540678216019a2f2c059020515a61c583c480cf0aa403342d9830e29ba0dfc3eb055e279a082ca930209049e0df8727024e002c2fe8834837f1c9c093883d001617f4410856f037e15a416c829f1082206428b85730016179429c42d98ade0b622f2c3db07fa179415688408c0f11fc19a44a5894a15822fec1850b4715ec173459d88fe080a2b4c1bf113d0b6636882d8863b0abc2b489c8824f20f43ca81270e4e05c418e858d0c260f2c42085730a0e10321e5c3eb0ace091218ec7b3044618e2093c83d0e4e049c410856f02e2002c1e588410ae6141c122831d1032145c29c83f710620894546450780160f6c1f085390a2a20e218ec2a102160f2c420857302e2002c36986cf0c22183430786190bd6181c2d085dd0c8a118c22f85110a720f6c09a813301360c721e5c171055e0fac11285e4824f0ffc0b8800b0eba0f2c420857505c6095c136880d059203a41a6882b00ba021408185990b3a166c2be858d0c22028c093840c87971d740b8800b07d6159c12286110b3615ec171805d04ae09b428381028197042c033c50d0509002e005834301960f2c0c180b1011e20ac032c3451079002e2fe88210b46032c1e5818300161b4c3678a73015e02c43ed806500ce057c04480230432247c0a08a0301b2030441889ff06e60dc450389ed088e291248fc0cb0796060c2d18a730fb617f4410875d02f2086414e83db0bca20f22fec0cb056620641e581830b4617f405887db0112073c0e98979138e07b448f45a386a60f2e41e8a770e4e20f42d183cb106b089441045d9839e0a122d1c3cb104215bc0bf89b28797032c00582b90af60614532884104ae09b43ae85670795162630283aa87972034074828382fe0174100c4131526040a065c83d0b46032c073c57301cd032e2d182010576145c41085730f2a05d4141800b053a1b4c36783530926295c23189010fb6032c10c85e48403168c2b9828300160ad40c38a65103215cc1a982010926295c24087db03aa073c1e589788917))) (q (q (ReplayFast.packedGroup 6 0x86438a46f78dee086437e4997844a086c3e8497188c625c2310c62109d525f642e871892f315ac209470992f21c2410c870c92f3088c112821b0f390a862b282b102de0f2c1f585890816183c0a585430b420a840fa87b292eb03dc12a4971890e12de25b8223042e1c4a25bc70b04361e6a0b9c16f0aca0fac0b984b6927b0a1c11b491b94ce2a5a2e2ca670b89240e49e890303ba246a49ec1ed03c225d211dc23b02d524ee31b885c837f06fc19b492781d60eac5298102855f0fac1578358875703ac1d5453581d2090a0bac175054a14d21d5c30709a20eaa48fc20f02d523fe269826309dd239e2b7820091830f141ae83c287170e2c1de48bf874e0f0a45bc0f704a522d601c81949153005c03548a785c629940c282c08a73155c2a882b70a71052652180a2827328844718315144504de09b8149027104ce0a58132914b172c121489f878a0f0c1c283bc913b002c37c82630e3122460de81b1116d223e44788908c4f189c12a411d913a2692089c113023a0b0244ec1f5120d2266484889783ea26aa1f9c3f30a6d225608f829a8347015c0d14893917a06cc4b841e3936a078c4bd489192fa078448a488f83ea078c47f488d935e078c4bc448b935e07d4486428989a60f9a107c15f0916083a11dc2890475222e32083c4911316dc0eb486f830221ba029c05302d5221e0bc886f868a21ba442c56b02f6104a440c0e9040113ee27d827c90ff22f44d08315135121f602b8a7e89170a3403c848a90f715ac205487782f221ba438c18110dd0d665478a5f06b121be2b786d106b121b60c38a648a1f143c3a0486587ee14da205c40b0825218e27d83c490bf103c209485d89a613ba207c61109a6103a42dc04d14fd1ede3db841290af054c0af80aa90ab01341874841908207cc0f88914908324140fa899e907301e40eb454d8aae153219ec17b067908ce216823290630d4c05743e78aca0f9a285c3df0a151ece0ba87b285c3159c170428386960a0a2ffc1750bfd171e1f085c6905700d40ca45538596154a320c3f70c811dde0e38776833f15ec53240f381e6067a1e5c17507950d662b783588c87023c321481982a6057c05847db8d7a0d1436346898432085c34447898326064415e82c3022a0a6a180c4e506011dde22184f7150d1dce225844d0ac11dc61f887708487134c121477186ba1cee08b83d48e7315642ab84ad12011bee37d8319062e289a37dc8e90626239a1b3c15d02aa0502078c01701e20d9a237c46f06451b3e229830e8c8f01440b5419f833e094a31fc4a5047517fe1f08a968bf31e2c40d80cd0ea5179e2a885570a6d0b960c282e48b8f04342e2c1750269097612e825b0ee916a62b585f88943128426344198ad618fa021c3c70832010a2cec82b0329164e02585d48b0702f40c6457f80222912004c3c705de010c2f885830b0215fc004835a88171edc27744098812102c186458580f611d419140d381a616143b883eb0ee516161f083e50eed156e043859c861b013418644b78ace14b2207c63309dd0f9e1ff83e70966103c3db84ea81a71ce4323873a817302e424c80d31456063220cc41906b511462ff85c4878314541e84303878a0c0c2bb856086070f1426d83c0847b139436741a18b62179c01c844105f903860c685c70b51030e01c819500c708f42d8404380ea0f1c1904025804a0b4416981a108a2071c0e281a9034e003402180e1096e214c43c886d0ab603f406180630b0a164c06983030fb621ea181c36f0605018e37d8062896f009424d84b7112e079443344b7804a126c0f681dd10c90386168802505a606840e380e100e6215a070c0e1096e10fc168802505a606840d4802b032a12dc015878901c210fc01282d105a611440d38017001a16c42f3881910720bf240cc81900491e26168802505a611440d3800d148e1b4a25bc02505a20b4c22881a7001a06840e384b710fa1e2443d8a4711010386168802505a611440d3800d1062291c4548017001a0e7c07048319062009443d881990322272418c02505a20b4c22881a7002e00340d081c710622174070839b10b520f627b83c4906312dc4188315114d20e61b780e090630b441698451034e005c00684b7062a22941cd80e09033077424d88988fb70b4416981a1038e12dc43e8789862a214a061c0b9017621dc061887e8df721cc04d885e89370b3c16882d303aa126c0e94621918204022d7c8190f4d156e015802910d9154e202808702a1132e37d825d0df912de16882d308b6015c0d3449b884600540d34447809a0c4211ec5e705f9030e16782d1018612ac11e403f807e291a012c02510e10c0e2228a44804b009444882d1059a140413b42a38886132a094c1290f161e241518796818300d40698a49032902fe24d80bd05e1009644482d1059a29e401284f7112102b622383970605009616882cd111229e42a9855b112a140c056886f017e009401c8a47111502fe444889505a20b3453c80ad10de1f6c05f8887093210fc27381a9032a16bc31084b706de20c4410803b111603841bb80c1111d20c60e587da815b0b441668a790fb602fc4438499087e139c0d48035032a16bc31084b706de0e0c1c0888b1126208442a8863065203f444680ad013a1be205fc7db03520b3c16882cd046e296405f84a1111e21bc44a837b006a) (ReplayFast.packedGroup 6 0x426091821b090e053c2a885590266095c44e82e309e212dc32982c102122402099c56b02f6086c0a78729096e194432983eb12022a5c308860d0c661734065871b12fa04262a8855904da08c4532815504a102d624387d9016a29c4243877d016a121c08481330453098c3e641338906120424380b5029e04c434c869b0faa181c2194109829e1544099886d04ae04c434c869b02121f520c6c2f905ee0f44353413389061214240856b029e15442ac84b704da03cc53282e302aa0ad412884ab0e261f4c3e78349010a0b1c0858543067a1f5a05ac4870fb2121c14180b50aa2061c173829d10da095c21087d5030e1a6434d85eb0ef903261a985c4809f10cc1a9813f009e142205ac5510506061c173886d05aa121c14b8123053a095c04c8487029e0b0413c81a90452170405a87d904fe05bc2b587dd0d321a6c3e683eb120203a454b8133092a1844064818d11490a5e2a8818705ce21b412b84ed0fb21f740b781310faa15ac2418123029e15641f586990d362a5c14b89010c2218cc08887d709a213ba141c4870506095c131855105c629940c28155029e1f342ac84f104a20a5e34d829705810a0e243836505051d1e1f5891b0f650a0e3ec87130ad60a0c3e643658e8e15441b2818514ca1c0e13684b686cb053c2a885590cea19cc381890104da2994171815506ca0b023a3c1230aa2156425b826d14ca0b8c0aa82c104a20a1c48147038e06088c3bc41318ad604c230dc47103a9108617087dc826305ec1f4861b019a1d8421081f10c1e052c2d0813082030aac06683e302011cee259881a86bf07bc0f688fc82b303c41af81588e4f0fb4530464183da24e2313c73d0e4d186e210814b0b4d10761f8841c8b4f03342d345c98d9e12ac1de431d868a0c1c209831d0c9103b6043834501d9090e0dc88cc8213181c480410182de0b5c2eb85db0b36169408040e189a603a4165856502de17242be861b0e8e090c08480e08c4303a42698620899b133442b43fb87f6060c1a98603066620641cf814088ab0d4c1fe8333104202ba195c2f705e60caa1dbc55f0aae15742ac890108aa06440c983b6852f08c4480429584620a5441c82968c0f12fc301c5570aa221922f5c3530075044607b835f04aa068c11e403b87f202bc05888190222050401d87948b8b059405845098aae156411883b78a1209521aac355076d0a0e07482828b13054c1734543861e08f22a0c1070c1514260ae829a881f103c54b44f1831e064c127413382de2a5c308860f0b361684080c133020113b6136886c86cb08c412840f586ca03d2256c565096613aa20ec3630e750eae20e83aa87730d8c25643b7895e12b207ac3b9076e03d418744ab83260be4255843282b308d4256412784da049c0ce8158884305ec0668a950ec1107626886030c5e13ba19bc4f10a8213b218dc31b0fd908ee11d888c866b266410d87e883c7086c38e414f8aae15440f1814e85431714206414f829e0a84243874f042e118c3a442ff80ee075a0a7c2ff029d0c061e286d285ff155c2a881e388c2222c369414f829e0a84243846303c6086410b87c283c71fb411087a4829f11842a189710c72061c2428487084210740a78463009e078c100c3c30da5053e0a782a1090a080423182170f920d143e342018a86118c150855112e221b40a7833705fe095c0c38639090a121c210841d037e085c3e487cb0f8e05ec2b589790816183426985f50f7608043df860684030f0c1c2826d01ee080411e41e3830e15444368559056a09e407b82010c4e0ef20a7c48f08c225c431c82a1090a121c20f85570aa2078c0a7864109a9053e20f8487090a25c4150863908c2123c0f185570aa219040a7423b83de0c020a7c41d090e25c40c3848f08c61184222855110da095c31c82a1090a108423e85590fe61ff43d287fb037e15ac030817b082617dc2c4860d0fbe053c07285f504020cd20f1c3c5066e135415a81d50476078a26ac7f3068a1fea19bc3c5037f28c40f789ac81db03b40df431f89661d5a18dc7eb09661f92180c9d103ba26ba150c4630542121c3a582170e7d0a862308301090e0a84231831b042e135218dc7e904421e82150c3010a86118c24284870f3e0a8410b82190f7a05ec222834512f218342fa8607063e0cb2150c485090e0a82162c2ad04d20b12150c443088a0cdc135822100c21f8c1a2831b054212cc3bf87e507f20cca19bc79d04d21422180c46106020cdc10b84630f610cde24387d88603150c180821712e2118c2a8886d0c7212142228337068a1eaa19bc00b02f6159c209860d0bea095c14e848505c2102c268847d0ab21eac13c87ad066e1eba18dca3303de26c2180c485090e0c041a287d2860325c42a8886d0a86118c222817b0ace104c30685f50c2218142f58257090a121c23e855900161e6c3e9827900c20eac0cd831b0fae053c072830506020cd619a889f0f7f0c7c19547a384d221da26ac2190f7d06fe18384d5037d1e7e3cf8221042e1faa3cfc7a304321f02284c79d0f3e1e841568886847707740f789d28403157c2ae855903460c3c12a801700a208ea0cdc56704010386284819b01c1223e1c383bc866f181c043833701ee0c7c182832b07760e1411e454386a625c2027ca81009d0f9e491888e85c305ec1f384b30a860b824ccc7330e2b)) (q (ReplayFast.packedGroup 6 0x32e027848101ea086405a84870196077c0f8878b03060d4c09f83c51241032e05a80f50432032c0c18481090e0d4c09f881b09660462065c2c3099217e406f873b12d5013e07a8219009e03fc066881f01ea086407f88230ad605bc10c814f0aae032c1f58a970c1e18941638101020a240440e8113102104160c881930dc2225436f410185f20bdc37183ed07a103fe1588822819b02d41a9804f01ea086440f8219103615ac0b780cd0ec2169c308814b0b3618f407f40f5801602ac0058105090a02d4243814f01ea043c080826902220fec30386730cea2402088c35308aa1e041e28887068a07cc51841018efe044422a40f5820a120c2428487029e156408d87e90d521fc4355856d04d2240430383c50fea0eac08087f701ea1fe208dc16f0aae15442b587d104d20aac16b83590bae0f6c3198537095e0cda082c105001504360aa85c4820b02d41a9810509021214243810f021a1abc3f987ed0d5a1e141348183027e00ec26a83c510de077c4e7410f816a0d4c2418485090e15643f487830d521fc4355817904d2060c01d80b1015e0f1442a816500b2249c1dd87f6821b041424280b5090e053c2ab810d022209a4156835907b60f7c0c6811b021e240208dc86f0d45043e2ab835907be0f6c0c68485085e043c437878082231a7c350877f021f060c2f5410d890a121c3e88269055a0b8443787ee820b121c3ec8485090e04143f987ed04d20aac43741058ad605bc091814f05620fac54b860f0c32168431285dd058e0b143f3869f0d422404082811307da0afc30d87e1139a05d40f4852a820b05bc2b583eb152e18642ee82c50c1e1684158831b0fca05cc06681f5026d02d605a810d04361be2065c3eb019604142e981f50b4a05d2086c487016a1d2a084c6f7043608943a641058562032c31d852a816b121c05a8105021208943e84109820a121c3894105816a08640f140e181c21c5c11287ea81c3086c10c8734816b002c055c551016a085c0278a71090a041443682d904ae0a7415a80ab0f2620a43d8881702de13b40e7810b101603a42a985d3050a14fc07040ab809e041416c82b50aa221b412b848514e202d410b814f02f615ac08684ed01561e1c141878c815711f424281110ad605ec16585570ab204c4085810f024a134c08481330d7a1afc413890107de046c055413381d215ac0bd80e0824b12142ab847d0ab2200c35986b1063a240440384bf02b1043e402810f104904462b5817b10260a0c3ff410d8d0a1a0c3bd89010262181c3d64105816a086c3928485009e29c405a821b090e05ec2b58105021a0ad4382889d02210436538821b0e0a15441718257020a15ac0bd848504360434088c71f0e361c64085810f81d20382086c55105ce054c24284810596155c14c8a850e3e1c640eb807b14b2021c07483d9021a1c8a082c48514e2086c10b814f0aa211f42ac810f0e0629941718155053a0944129871f0e0a1c6c1158197010e073c0858207020a0a02087c4810aae154415a82e3052a09b432683b682130ffc28785fe81c3154c49d40ab897e0ee2027c0b5009e02ac31c829d0aa221b412b84850596053c2ab847d0212038451e86c7105220fc3658817101610142b28901039e1434269854b0c3a173c3198285095a043c417841d106d0386160883f04fe0a7412b848508fa15943c986c710521b2436286cb101605bc20280871202134c07484950222188427586370c5e18c42a980e10c4a049423c852c82231b1c3658901092a12144148087080a1b14364856508fa12c4070862f10b904262a8821709da1ec2055c21b0e49013e055856b02f602d42438551090212142418109030e21b431c8257053a013c16081110266203c416828389a60d142054133890a15ac0bd83ff059611f41708283026617ac35886b50fb6134c2868741082504ce2b583ff0d661afc09986b6850715ac1ff8805102a2094099c4d3068a1094406411989920f144ea81dd136d044624380b5015612042428483021218e402782c1042e154427687b50aa213b431c829d10da095c0c382e10d0a1eb434185ea809f121c24084850906042431c829d0aa221b412b8217029e155c51e804f0f2e15ac0bd82e10f1e1e1c33b86790866103c1ed83df0f22047c1b183d4809f154451e818709061204276866f0ce2013a084c21b029e155c2a8847d0212229c12b84b704da1ca42b5817b07fe086c16587050e361c6438f86510ca6143426980e90512021c219861f0e42054420e810f0e45042610d8551147a1c12055c1230ad602d410b82cb090e053c2a88109030e21b41738257058204c42408485022209e4141842d015620cc416880f010e03a4086883b0227047c393410d87c2043430540ab8aae15ac09182c1026604c414e817b07d62a5c308860f0b36172c3128297058e02ac0898119099902ae0bd855701560d5414d40ab8abe15740eb808902d602ac07285e486ab08ac52c853510120cf61f68520858f0fac2b5841903ea0d5a14bc17b0ad60fac54b86110c66217440242838aae1214099848105062402099c2cb0322064c35886d502661af2141c2cb003e008436b86b30d7e075c11c813387d603a404385410535044624182570ad605ec2ab855904da1a143da86830f5a0fac4808a970462184408886050c661ebc2d483550751) (ReplayFast.packedGroup 6 0x159c1e581190c1e168409a85c700ba19a408f866482b7049c36e86f10cda0d2423286f30ad6098c42f41218d76087c091801f085604840cf835902ae0ad40ec83a4824310b4010842b0242049c11c81a3042504862ba801f08560bdc17c815b05ce0ad429881d90242057c1d2415b890e0b4c0ab815b02d214f42b0824b086103ae17a82f901d203ac36d823d0dd50a5e0c2819e8523061415c8a8284270714108420d8d260f8434a4169803e10ac2ab851703b2084a090c0210036007c21584270422076409081a5074a055c0b4816514ca092c106425185ee0be41e0421f85e60bdc19841a38aea0ad42c48a8482eb017c11188ae822f123417a82f7012e0d02054c2f505ee12141a0408f822e087a040c26f09ba09440aa82e880cb102404782d302ea0d4403285770ac202a41864065811e05d4038808103462a2c51f829710fa124c2bd8065052209f4528828710810d4622b835110aa28fc0e14291811e0a4418643658af6168c16f8a6485230a440478081147e05d4169840906a202a42b085730af6068c0f581ed03de0d9415e893e86cb095c5288287127d0a460ba808f05a6102451f8351015215842bd808106ca05d40478a3f10fa068c040834d14a2019414381eb0c8102a60ba81a308e605d40d1808105a6102405441a38c52068c10940a9834628fc07b85b703b2153414880a886cb29a412a430d951601c2040c08103860c321b0c561079a0d72047c08f00e10d76122836a86a3115c2728446811f216c1a8808f0b6e04b41f34175890a05d216fc23b05be158219dc08d042907f60478485067507de14e81f703d621020fbc1fd132607dc49a433989ca25d2054c16b015201c2154c33910f904d608582a902690cf61ae833c84ab03dc2728a5104aa067413e40a58436020c05243598af60b8a1abc57b10d902260e9807701110d560d681af11a106360c689bc867f1374128433b869e17ca19bc57709250cae27b859e82fb05e40be86fe863f071c2c94173887e16740b9431d81760dec18dc49706b5068e0d1809710f90c3e0aa8a648617130c25e8432860b113c185415f82be0f62170c51507b10b66242833a823f047c31a42d78a32147421942c7811e0cfa155c44d09be10ca150c57505c50a6e235832085330b4426e8560852f0d44046887d0a790a56230845d08650a26385805d0e7d0a16030805f0df10a0e27183ba85030be41b0809284770a3c1e94211890e14f411d821084db108c20f846680a7014c29e425d802a02440d2853c848b129c2518560847702440ec405794fe113c02880570a7908ce24f849d0ac1036e0e28a8681b3036406d8092845715dc52b4205810e081210cc4d909ae10ca10bc1770a0d08262b88536840f0ae431c41f389b60eea011c7b90046024c0258214832f065c4f98a1707062592026c06d008e013419f4131830204c20f8c46108ba144206bc45f08c61442068c0d7000603420f2c19f02ae14f20efc3e703bd03c626f80f083c7139445b41a388b6068a0efca3b037e24640f28934838307042da85d682eb0134367407f82560354003807e826705d40998844832f065c4b4837d12b1065e1c0837f13ed01a60348196839f123c05741bf9476079c48c406980d225ec0f48910832f274c4a681e5136906360dd88c282eb21141bd838313dd05ce24b84b8829305244f6817311a505260a48173062623520a4c14911ad05ce18b831913d505664fd89f1062a2362034c1e700d1053e48383151211052e21c89a682930c544fc414393b2276c18a88d08283122c0f7894703da122a09fc98b03f624b209bc88f0785046e12e811b04d21d8a099c62d12c104c636882da824b0f141b083c282370974423411982920912089c00b0e3a09a437c41118222132c13482630e55044639a870104b61cb2087ca6502aa094a082c3471051040624c858281ff042c15040f586a60cb206fc6fb11da28a418a8a2c819b114c18540cb81e608ca064c6bb001609a433140b58abe1574104820b123d02ce2af855d0c360bfc31140ab8e220d14387405180a20c3a045c47103ad022603c816a809f013c241814f08cd013e044804f090e1d4c10c874a811302d40448551030e21b42428353039202cc0b2808b0d9e156418080c90c05022624380b5090a013c044876b0eea0d140c3848106a604fc11d4089829e02d40c3804f01ea02ac242855906a603341fc84070162131c04486cf02ca032c06f8661007502ae0a78487009e02d431c82c10eb6061c2408353027e121407f81bf078602ac05840ff868a1d5207ac0b506a6121c05a8187078a1204242804f027e04643ad831f0eda0d140df40df85f20bcc1d040cd830610b421785ea81970e2c1e140c98da61d741e1404f809e002a055c481090612142ab855902be059404585c90535013e02780ab016a0fec05a804f08aa02ae05a83530da6013c055860307ee0e5c19940ab815603d410c85f901be0f144aa81ed11f502260c188190281013e05a80c901ea086402780ab0f16032c0668353011103360c18219042e1a2434585ea811302d406480ab0aae060c20388190162050c044878906561222065c0c901ea086402780ab07f21e2a064c0ab009e03d410c80b501961e640c18485109211f42ac884f078a15ac0bd831d068a212c4bc860d0bea192418280c90775)))) (q (q (ReplayFast.packedGroup 6 0x7b40fa888282c721d443481fb1145012e02581c7131d058627c827c81bb003406e40438bda17ec02140078536001c18d415f8a020f0a06fc1a101bd056e12b83570821056605d837905e1053628a83f280ab0154323414780f611d40eb40e5950e14f2022c0450942039428241358bbe02d2098c4730169004e009830a8243004c16b411780260aaa011c0130045036600980d881af004c06b4115802607c2083c013043100ee009803a8207004c39c40ed80261222075c013120103a600985c281cb004c28840cb8026290205ac013086502a60548a36816707b40f78942815307b40f78950814f058408a40a383560d52047c0b5011d02162178084813315ec52b4093830205f2030c01303fe0184049407f805e01fa047c4710165021627080ca80eb019c4b68981036a22e202fc43908f50116022807500be29c40c9819100be2a2435a829f0d7101d60c9819100be2a24042804480bf011436a808f0326064415682b100be01d433d408f8daa17f433b82b10089021635a82a50ced01be0c881de80c31a640c781910c51017e37282a70dbd01160c8804500be24140f0897680bf07740f6891c808b06442944021849e09342a7830e803f0efc0f9401b8026146c28f829480270484022805f00de018404c801b084e069400f808f0026029c32a806d0042028c042864f0a02066446240a38026006c03680a30686007c32580e911ce196a053c08f0aee006c21381a5003e0bd43218a8b014e1aec10e869d0d4a1aac2b783451102051a053c0a7011d0266037805f00360114047801301d6026400d8427034a0bd43218a8b01ca1b6c05486d881cb03b40cc80e481db1aac35280a9868a02a2072c0ed01ca1aaa076c01f03820b6a072c01f011e0bd417c86e7040a16ec2cd85cb045e1bac26d83bd0cd603940bc810281d71aec00d808f002603ac04cc06d01320082075c08f0aee029e00d8013022e21b204cc501003e2342030c0130036026403680610026006c04c806d00de007c17982f50446050a051c021003e023c17982f50a02237c0ad88e080df017c00d8045084e0694343806f0c9a029c1a1834701461a32053c01f0cba03a410b81770b36184434a801f0336239c20686970d760f6c5388251041a19c2043c0830436029a037ca8b0d02004c00d806f0042197407482f50c861a34043847f080a0b2400f808f0d2a19140bd834501da066c2cc859b11ce1a4434b857d0c221aec1df8207020e103434780eb026902a600f80a880bf017c098814d06a605a20a6c01f05e60c5418b8353144104c602c806180421404047405f80c2017c32e4045811e011413880130036045e037850100410186030814c815315bc09840458242056404782f505f208f40b780a9023e2a4408b804480bf017c32540a982ca02a417a82f9047a011622c801f05ea05d40af865d0c9a01140b1415f803e0bd411386590c96057c32b417588b2007c17982f5028505be090801b002601bc418415f80c2057a0b4c01f05e60bd450f83191445058e02e88e082bf0c1c470415b8626238a0acc08f0d7615e4042812115220c3c08f41478cba087432f401f803e198a033c3550319007e033801f0856051c0ed81de829b0174326414782420214132868480cf019c132868502431194047406784ae023c35d857900ce0b8a08fc4dd04a5019e17c82f7023e1aec12b8121011e15e40a386790dae1b0c1f28066828f0acc172412182421aea09ac13507ba0fa433e41358cfe0f8c3764121856a0a82047c301011e0bcc17b80ff87ee0cc2047c08f0dad03264e1898103ce2782047c1210d760324005866302f20b142ed86150d962a3c1ef82af0d86023c33c40678d9619e407f80668243007c21582d5010a04660eb81de811f0fc4047411582c6158206fc441116902f626e824e80eb0454149402185e600844d0894103da0482022c691060e1a32010c2f305ea21fc0908021062a051a010c2f511d20bcc17a802101be0be4359823d0d820c1c1a686be80430bd4179801b084e08fc43f80bd004206940d381c5010a01d4472402185ea0bcc216823f004208e443f80bd11ba110409a8044817b0c5417a8147024101d612d8662808b0be447780bd05ee23ac17a88e9031204841758119119a065402285ad080601d4458414783de28ba09ac02d007222f2090c2f305ea056208cc8930356090a07fc34301460d1435f40678dae0a740b7840d0c1e168416a8085003e10ac17b82f900ce047c36181d70b8e142c0fa81be80cf1adc2b3829d02de103430786250c1a173407f852b03d2019a075c2f705f20b82051c2f505ee0b62042c0850d76004c0c3801b014609cc03781468147002c331801b0026051c53e8059068601bc36581270bee1aca042c6bb010a028c11f86790af610ac0c28a3d033e08440e284308147021435d86630ca6045c17a82f90cf21afc3598185047a049c360868501460ba400540a380b605dc1358926810b1aec10f81210ca6045c05186cb00fa004c0b883db003601b407580850692046402f805d0cb9046645781190446159c34b40eb82ea1a32051c65300fa05c41ed8117024e028c09a86e90cce0ac42b3834b00ba1d1c0a6811881471b9c36d866b01d602141a3805d0146162c2cd84650206098c377413582e2056c158808500fa0f6c17b82f90692) (q (ReplayFast.packedGroup 6 0x5e232846308be022c03986d3007a0f9c061804f0786005c166857b056606140b5804d0111005e01e83e701860c043b88147039a013c025806f053a038408480a100ba15ac05c81410f46221424887310c22183431985cd11fe02dc395872f09ca005a05cc34307f20cba045c6d307ce051c01e80c308ca013c231845f009601bc18083c306de03ec08482cd0af605ac02683b1075e0404045839107320e5c16e806d0eca062c45580a90112034c13f8287003e02e40f78a1a81f7119436983c3060200f41f380c300e6013c025805d0116095c0e280eb059a15ec249816b0686133c1d881010732062c07d800b10f61c92075c2bb04ee0a1c19c408b807a0f9c0618465009e012c31381cb018e021c24d857b0791021e025889d0436021a042c12107b20ed40b5405384760644369404b8096014c1a9822a80a7012c30b80eb007a014c1368831010a16dc0ec86d3050e09541e1404b809615dc0758353015e124c2db808b07cd012e1a9804f01d602bc08684010926012c2a7811d04a6056c313411d81d609f208cc357022f07244184105887a11040a589ba8207110c0c484c68203025c03940f5802e0af2071c3c511820cf41f680e3057d03ce0e88116802f0b3c0b5816f002d02fe0808451017d03ae0758830812f019418a809700ca0c540bc814e818b049406240eb88ca013c0e3833b07ce051c0fe80d5802603d2065c01f03de07b44a740c388e6030a063c9970225030e14781d4816706341b440a1866a089438a405580aa0c4204bc1ed112d003600a800c812b070c04b82dd0141021613d84110c4d01f61d680cc802f146c05a400d801a005a00cc0190c4d01ae1a680c310fa2262023c843008e2132032c0b3023901361d983c280930ec40b5404784c61d9a022c1e30785008e1c8832e802f005c011403d807a210201dc0130076070a01ec1eb03de07b449f403b838e004c032804c8027004c232801308be06a401d8257063e05c4063885b1042111401e8059019601bc02383590af607940cf8a4f00d605b402480eb09260d0c1948325008a02140e6889d010e01f43694087801608a43a5407d84ae086c04380950b1a184c005888500f90216222803b04ae004c22f806f008e15ec02480eb09260c9405a819f030a0d6423b85130a3e0b02024c03b04ae011c18f80cb149e07942148118808f0c7c01d80cb007a05a40b880c7063e00ec00980cb00de117c12b8821088a00f40238329064a123c527806b14f20116024801703c603cc12680850786155405a847707ea074c1b68287008a0e8a060c995126e286204ac36f072e0e1c04a80c10085011e18f803b0196095c01e8a4f008e29e2065c25706a60d5c08681a314f1010e50a89fd126a010c50540c1887607ec06080bb125d02960a0813f1409007e48985b9132100662328a7880272084009839101aa175442d8049003e032a009c03b04ae01c41ab85d50032035418f803d0026113430480a481970cbc1e1845d034d029622e841080db04841e8404780de032c0d1403b834a0724038885b034a07242ea8049003e057c22281a50392175402380d50162061c0b08821003200ec00a8171037e04141c680a509fe111418f81c90baa058406a80470a7a0054085801902e211740ac8493016a040c1f38275058608c4498812900d906fe22280c7074609f427f845d02b202d41b18323065d0296233844b080209f2009c821088a02942bb81590025069631381a4835710fc41541a78baa006400a8327064a208422280a50aee124c23780eb14c2206403841a58e7a27820bcc1ef128905460ef81510ed105c6410817102f1062e1af818a834703e4129417982f20d7c0bc818b92ae07d44784095930e25b4224809482f32084083817187321b4a083c95311e607ec4b340138026041a0b4c53d008e01aa085c1d7021609b20acc4810925042e0458336803f2084222801f0216119c1c3844d077905462908584826305e411c40a7879e029a097c12107ad03561a9807080370b3c00d816a808702ec095802f0086164406a4095932a26244c9896d132226340c58007886e11ac17783c7092e16ac20d85ef0b02001a036c9cb133a079c512404d890a00f40268325069e0d0404a806c82170a0c0f980a4815702ac1a3834b0f8904161fb8820809b0b1c02640f98a9e156424940a5888a119a03cc49702b1014e166818706ae0234029861706ae18e424382cd051a01e40cc81d909ea09b2050c2cd049609240cc808380f205a2040c2cd010206040bc813080fb086c041881705661e4c03e855b0ac620a203ec07d02e216fc2c780a5068615ec45681048107086c041829d0596042c09785470a8a1434101883f0b7e15d414885a50b1e29943c9816d00fa02840a880f90eb5042e08582970f2504be10d8083059617642e985d10b4a163c2de857b040629942a4816d030a05443ad879300fa028407cc0f9025d058e248816a80ab058c02a413582c604d20d0c16306c1066e0b1835c8333058c16f419382c60d920c8c16309f902260b18088831f058c31f405382c6014a0c6c163048906260b182328303058c14c417d82c61dca0bdc163060505e60b184a482eb058c2ef40e982c603a20b7c16314b905ae0b1856082d3058c0b5403b830600ea083c1070a05058e0b1816910d607bc430416982c6) (ReplayFast.packedGroup 6 0x3261b9838111f1031e046832c818b0d3400940c1801a25a205fc48502f502161cd8862803f003400f893303f6285203bc3850789019603b80be805710fc01581bb0329001e0328085000d02fe11d800302d500d629d823b041100c60188034817b0ff40a240b987fa14ea058c47303ad008e011832c815704144d340938a421da40ec851d07a1022e049808a8147024c05181770e65028e049808b0ecd023e04781de812f06740e1406780ce04c2042c37d06e2283202cc09b11ed001e5048377142d00160068084800711c405140018056009c016890700b222ac4868097073e245c1c7890f092e0dbc001832512160e7448983c706b616040008005122a001c20b85f10641001e1b980068147082c17f408b82fe1c72041c96314260e04507407d941225941bd8a1680e70724038406b802222a2033c2cf046901964f789f706e627ca02ac56b0f6e15ac274405380a60caa024c077010500ce1be8525006d009606b8a5480430ebc0d0401b804215dc00b846508ba009416880bd023e137404581e302ba05540b280ef00aa14f400d8485091e00cc02480a30e11012600b806b015604e2019c021004a0b4405e84dd023e03bc00d848f08ba05540ae81e300aa052200dc57700de006c0c740258042119400b8033059a0b4c01280750e12226a019c02108ca019403a80bf053a005c0338485091e01ac055803311c601740244067804211940328075017e0a742bb8493068601ac0394065801a00842328095016215dc5328185017e02e400b807d091e064403280670e7e1c2c02e88c3119e09043d3407d88ca02542bb8493115a052436780cd00fa03741df813300ce1eb2058c0210aee29940c280bf001a119404a84f308c2117403780b1091e006c07482c0817f00840068465012a13cc1ac80750172118422e801700de27844eb88d113c6149c058848f01d20a143da40b988ca13dc04a40a38292028c0de81b111960c4c464405f80ba034a010c1cb004100de02f82ec8043008404a83c303c600da05bc8f3013a257a024c70d10e21c42010c04d016e123c248800d13be226c1e18049004102de00680b08093070c02b81428043003401080c30092050a058c9d911a20c644ee404782220d2c02340af8016207c134875a80bf178c02f40a9897e131405a40a3814606c40de88c68147234c0da89be812f111441a4075812e16ba033c07500d6019c44840a191b622e40fd88ae813312ec20a84b4812f025c3a982590ea1025e132825f100102560068095001a005c14288d8812b005c385873f00ba2362026c00d0099014e297817c806f002c01b800b0f4e098c39f403380661d0a01bc26b00a500ce4388744805f00bc01b803311e502460e981de80a3014439f87a904d2002a029c2610ea100c601c8030806b00cc0294031806200d447a408d828e077a017c92b005e2562038c01700e1022e137810e803715dc00d408981520302032c4a900c9021e1668192810b26144fa81fb125502060068106808f046c02340738f6221c43d4406b80ce260445d81b312dd019e03380a3037206dc4624065851608da030c189054500960128061036a06b44294061804a21640d7887880a700dc4784051801609ac1338752802f0d4c00b80af03be014411585b7021501461a9803b03be005c0288a7d14ae02342b980b103060b0a028c0af04da2222026c9d7130207e44f0404b801a219c45081fb10e5010645c8319130900f645c8987062a261200bc017007700340fb8983125207ec4f4401788ca005c0ef4021801a032200bc831002e071c54540178232005a00cc97f131a02fc4ca4017822e051c0fe80c3034a29e406a82d1015e073c248816b0da613941e1400d802e00842bc801905a60034037803d090e118422e83e70102097402940218da60f9c027801700320b4c006803d06020f0c0108279012a03dc27280570332227c09b807b0661008600c801701320c041b7800d009601c40398627033e00840de8157086a111429e8065062a01aa010c19f02ae039200bc01905a601bc01e8487002e118422e85770da613cc07480f4802f005c006827c802f003400b804b00e201cc313805d02250066025800d096d005e00b822504461d0a00bc04b0dfa088437a400d802e006423281c70a7a02440ab803d041e013c006806f0da6008407683c48043005c00c803b08ca117c23181c7039207940e1853d00a20594314803d041e01bc1e183c501c6161419880ff113e03cc15f4019802e119422f803d0032071429e81c3041e18a40288101060200f436983990041006600c8017009a062c369803f0081013600c801708ca0c043138073052e049c2bd804b007a0a7407e800b0da60184065804d072e227439b875b013610641f58759029a1d7a026c019002e0794232845f08c6026414b819f02a601cc369806101960f0c2bd82d3009e01bc080804d0552021406b80d280c3119400c801706020e44020c1010ac6015a00cc01708ca117c01e86d3003207141f3853d0386014410781c300de0f0c1e2802101b203aa010c3c507860594037804100c20a0406280f1047a24f200cc6d3002e119402783c3003213940734017802e07241f38627011207240e38465009600f452781d3050e00840434089802e072423286270096031a026c065012e0c641d881630281))) (q (q (ReplayFast.packedGroup 5 0x26c48740238032008c04d81fb1415008e006892e803306ac2d885950b5a17ec0b9831d07ca2932009c1df115a15ec2318465002e004c0e1809701b6029402381a4802715340a38023017d000e0e381c908ca011400c802b002e293c07c81c7039211940d281df0026055c0018087008d004e0ef853d025a004c063402b814a006623283c308ca071c0e481e3091e1244062803b003229e40d24019878a0dbc00b806b03c6019c1d381a9052e0d640f2800d000a037c046836f066203fc03b82c104fe0062000c6d308ca0f14369803f08ca118c06d81c707360e54006836f034a02ac0208005003e022418c800105fa02942f485b30056264c01e8033055211ac4c44041801a028201dc03b09ee1ddc039804509ee005c3bb8073008201245278a7903ca0ad40484049907a13dc1c980ad00960cca020c073034900d623284c8803b01044c5400f81a61322005c00b00e2025400e800b00a629c400e800b09f6003c028804c801f13dc00e400b801e15cc00e845f00de015c01a84c114e2002c13b80a30401002e037801d006a130400784bf098a117c070857309260d0c0d284cf002e29c4045801d095e02bc02a800a806b003c00e857308ca0182007c48f07fa0ccc1fe85390896154400e8035001e077a01ac5570ab201fa00ec3fd003a01bc012401d803a02e409e85e7006a01bc538827504fa15c405840358172007409e8765056e29c40ef81a50ed201442b88503007e0cc200ec57307fa179c02480bd056e29c41b381df034a030401a801d01b201d2024c049001a29c413a8065048e09f428084e7047e01c405e8523024604ec04188ab003e02240408099019a18ac4bf892500b6233a032ca7104fa02f4024813b0ae2179c29b806503bd0126538827d0a0202f427a80c30ae2023c0248068811f023c05440c387fa0d9a032c5550186019410a40b1822a060202bc44301a202d200ac48f092222cc18283b1015229fc00a80570162077a03ac075067e0142069c57300c1030602881a480fb01f4069896106e60302024c0490475034e03e837507022832025c04b01a502fe02580be8093012c024402180960082030c04b00c1014e02580528167012c05940e1809604d206ec04b03350366025818e81af012c0c640d180960622054c04b02d501fe025806f14aa05d4054400f809611942228a4500c2003c24386cc80b704ac2cb85870b6601fc068805b0355027649a809d1409035604d809f128d034e248848f0205033624c822c81970ccc198834d0b09028e16884e502e901960b3806480630bec018408b8116028a010c0210165014e29980528193032406083751295) (ReplayFast.packedGroup 4 0x641c9836f001206a401c80ab00c606ac044400b801200641c98385072a0dbc232800d005e26144c98953132a263417685e10bf622fc03c40098012007c1c880188013009c004838100de0f6c25780250042002c00780110a4a004c1c3805d0edd004e00780128023035404e400f804e00241c08021005201bc1ed800b08c6117c0d48491091e003c011802b08ca22fc00480bb004e125c005802100de117c23183db0922123c007832500da0e04257802505e218042cb805f0052048c02e80ce801f0e1c2bf800e8013008400583db007e118c22f806f00120e1c522803500221244247800e801300641b7806f07b6009c25780250042002c01f846308be00d4192834d00da00344b0896711e6257424b80150a4a10dc23583c70012256c1848850806b02dc04f8058804f00641cb80888017002c010c0030081002e0058019072e008429280888043005c03783db00320e5c012872880270f6c197801307b6054200cc4650789002e232800b070e0f12007c0210166037409783af014d002e01f800308ca002c00c8397001e24d200cc1a90192245447e8951115600644a4400b807e06a4013803b001600341ed807d12ce286400c8992801700fc00b8397007a259c0958375006a002c383403d88ca003e027800e80770034505402b931a)) (q (ReplayFast.packedGroup 2 0x148c2348475006e010a000c0070012000c00080850035001e005801f001a0014005800908ca06a400780df032e15a4003400f801a01bc00580050012000c231845f1172264c4ca802d006611a4235846d016a26244b9801d028e121c03d849101ae024c065400580120012005c009000a00641ca80810016) (ReplayFast.packedGroup 1 0x201c40208017050a0a22000c6d3000a00240008031000e002c232845f00de0034040801f03be0dfc00c838906661244247804b00ae)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15378 : (runProg 6 (evenMask 217) (s15378,get4 s15378 0) p15378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h36 h44 h70 h76 h82 h88 h90 h100 h102 h112 h116 h118 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s15378 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5510 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1130,(R (R Z7547 u44 44) u88 88),Z1130,Z1130⟩,(R u63 (R u15 Z2417 15) 63),Z3706⟩,⟨⟨Z300,(R (R Z6214 u44 44) u82 82),Z300,Z300⟩,Z1468,(R u127 (R u120 Z2834 120) 127),Z4196⟩,⟨⟨(R Z588 u44 44),(R (R (R Z6903 u70 70) u82 82) u88 88),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u102 Z1756 102),(R u116 Z3117 116),(R Z4749 u76 76)⟩,⟨⟨(R u15 Z768 15),(R (R Z7203 u82 82) u88 88),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2155,Z3324,Z5094⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5540 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1193 22),Z7645,(R u22 Z1193 22),(R u22 Z1193 22)⟩,(R u113 Z2527 113),Z3774⟩,⟨⟨Z374,(R (R Z6394 u88 88) u118 118),Z374,Z374⟩,Z1503,(R u113 Z2947 113),Z4328⟩,⟨⟨Z669,(R (R Z6941 u44 44) u70 70),Z669,Z669⟩,(R Z1896 u38 38),(R u127 Z3166 127),(R (R Z4819 u26 26) u90 90)⟩,⟨⟨Z965,(R (R Z7252 u44 44) u82 82),Z965,Z965⟩,Z2183,Z3452,(R Z5218 u112 112)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z5586 u26 26) u90 90),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,Z1343,(R u49 Z2551 49),Z3880⟩,⟨⟨(R u65 Z441 65),(R (R Z6762 u82 82) u118 118),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1551 u86 86) u90 90),Z3003,(R (R Z4400 u26 26) u90 90)⟩,⟨⟨(R Z719 u70 70),(R (R Z6996 u44 44) u70 70),(R Z719 u70 70),(R Z719 u70 70)⟩,Z2029,(R u63 Z3233 63),(R Z4924 u76 76)⟩,⟨⟨(R Z995 u52 52),(R Z7381 u118 118),(R Z995 u52 52),(R Z995 u52 52)⟩,(R (R (R Z2290 u76 76) u100 100) u112 112),Z3545,Z5266⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z6036 u70 70) u82 82),(R u36 Z161 36),(R u36 Z161 36)⟩,Z1403,(R u120 (R u116 Z2684 116) 120),(R (R (R Z4066 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z6820,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,(R Z1653 u88 88),(R u127 Z3057 127),Z4534⟩,⟨⟨(R u79 Z749 79),(R Z7089 u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2113,(R u127 Z3263 127),(R Z4980 u76 76)⟩,⟨⟨(R u22 Z1079 22),(R (R Z7510 u88 88) u118 118),(R u22 Z1079 22),(R u22 Z1079 22)⟩,Z2352,Z3632,Z5443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5516 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1168,(R Z7553 u88 88),Z1168,Z1168⟩,(R u127 (R u79 Z2446 79) 127),Z3739⟩,⟨⟨(R u79 Z328 79),Z6246,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1479,(R u127 Z2846 127),Z4210⟩,⟨⟨(R u15 Z619 15),(R (R Z6908 u70 70) u82 82),(R u15 Z619 15),(R u15 Z619 15)⟩,(R u36 Z1771 36),(R u63 Z3126 63),Z4769⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z7207 u82 82) u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2165,Z3392,(R (R Z5103 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5562 u26 26) u90 90) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1207 u56 56),(R Z7749 u44 44),(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R u113 Z2534 113),Z3847⟩,⟨⟨Z397,(R Z6686 u44 44),Z397,Z397⟩,Z1510,(R u113 Z2956 113),(R Z4354 u112 112)⟩,⟨⟨Z688,(R (R Z6948 u70 70) u88 88),Z688,Z688⟩,(R u102 Z1961 102),Z3200,(R (R Z4825 u26 26) u90 90)⟩,⟨⟨Z970,(R (R Z7260 u44 44) u82 82),Z970,Z970⟩,(R Z2212 u44 44),Z3460,(R (R Z5224 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5731,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1375,(R u49 Z2610 49),Z3885⟩,⟨⟨Z460,Z6770,Z460,Z460⟩,(R u63 (R u15 Z1572 15) 63),(R Z3014 u90 90),(R (R (R Z4407 u26 26) u90 90) u112 112)⟩,⟨⟨(R u15 Z726 15),(R (R Z7025 u70 70) u118 118),(R u15 Z726 15),(R u15 Z726 15)⟩,Z2039,(R u63 Z3244 63),(R Z4936 u76 76)⟩,⟨⟨(R u116 Z1016 116),(R (R Z7409 u88 88) u118 118),(R u116 Z1016 116),(R u116 Z1016 116)⟩,Z2318,Z3572,(R Z5309 u112 112)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z6048 u70 70) u88 88),(R Z188 u76 76),(R Z188 u76 76)⟩,Z1413,Z2700,(R Z4104 u76 76)⟩,⟨⟨(R u15 Z518 15),(R Z6851 u44 44),(R u15 Z518 15),(R u15 Z518 15)⟩,(R Z1657 u88 88),(R (R Z3092 u44 44) u52 52),Z4648⟩,⟨⟨(R u79 Z755 79),(R Z7094 u88 88),(R u79 Z755 79),(R u79 Z755 79)⟩,Z2133,(R u63 Z3268 63),(R Z5010 u76 76)⟩,⟨⟨(R u22 Z1086 22),(R (R Z7520 u88 88) u118 118),(R u22 Z1086 22),(R u22 Z1086 22)⟩,Z2361,Z3641,(R Z5460 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5521 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1177 u88 88),(R (R (R Z7559 u44 44) u88 88) u118 118),(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2478,Z3760⟩,⟨⟨(R u79 Z340 79),(R Z6274 u44 44),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1493,(R u120 (R u116 Z2902 116) 120),Z4232⟩,⟨⟨(R u79 Z645 79),(R (R (R Z6912 u44 44) u70 70) u82 82),(R u79 Z645 79),(R u79 Z645 79)⟩,(R Z1815 u100 100),(R u127 Z3151 127),(R Z4780 u112 112)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z7211 u82 82) u88 88),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2173,Z3412,(R (R Z5110 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5570 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1274,(R (R Z7825 u44 44) u118 118),Z1274,Z1274⟩,(R u113 Z2539 113),Z3859⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z6726 u44 44) u70 70),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,(R u22 Z1520 22),Z2976,(R (R Z4370 u26 26) u90 90)⟩,⟨⟨Z693,(R (R (R Z6954 u44 44) u70 70) u88 88),Z693,Z693⟩,(R (R u102 (R Z1975 u70 70) 102) u118 118),Z3213,Z4854⟩,⟨⟨Z975,(R Z7277 u82 82),Z975,Z975⟩,Z2223,Z3495,(R (R (R Z5231 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5831,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1390,(R u116 (R u113 Z2624 113) 116),(R (R Z3994 u26 26) u90 90)⟩,⟨⟨(R Z482 u26 26),(R Z6794 u88 88),(R Z482 u26 26),(R Z482 u26 26)⟩,(R u127 (R u79 Z1598 79) 127),(R u63 Z3024 63),(R (R Z4415 u26 26) u90 90)⟩,⟨⟨(R u15 Z741 15),(R (R Z7036 u70 70) u118 118),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u120 Z2066 120),(R u127 Z3250 127),(R (R (R Z4966 u26 26) u76 76) u90 90)⟩,⟨⟨Z1064,(R Z7472 u118 118),Z1064,Z1064⟩,Z2342,Z3594,(R (R Z5420 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z6170 u82 82),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,Z1429,(R u113 Z2739 113),Z4124⟩,⟨⟨(R u79 Z551 79),(R (R Z6884 u70 70) u82 82),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u49 (R u1 Z1679 1) 49),(R (R Z3097 u44 44) u52 52),(R Z4720 u112 112)⟩,⟨⟨(R u15 Z760 15),(R (R Z7183 u44 44) u82 82),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2141,(R u127 Z3291 127),(R (R Z5047 u76 76) u112 112)⟩,⟨⟨(R u22 Z1090 22),(R (R Z7526 u44 44) u88 88),(R u22 Z1090 22),(R u22 Z1090 22)⟩,Z2381,Z3666,(R Z5484 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5530 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1184 22),(R (R Z7566 u88 88) u118 118),(R u22 Z1184 22),(R u22 Z1184 22)⟩,(R u49 Z2518 49),Z3764⟩,⟨⟨Z353,Z6310,Z353,Z353⟩,Z1497,(R u49 Z2921 49),(R (R Z4314 u26 26) u90 90)⟩,⟨⟨(R u79 Z656 79),(R (R Z6932 u70 70) u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,(R u36 Z1831 36),(R u127 Z3162 127),(R (R Z4813 u26 26) u90 90)⟩,⟨⟨Z922,(R (R Z7236 u82 82) u118 118),Z922,Z922⟩,Z2177,Z3432,Z5147⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5579 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1285 u90 90),(R u49 Z2547 49),Z3866⟩,⟨⟨(R u1 Z414 1),(R (R Z6750 u82 82) u88 88),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1542,(R Z2990 u26 26),(R (R Z4378 u26 26) u90 90)⟩,⟨⟨Z697,(R Z6971 u70 70),Z697,Z697⟩,Z2004,(R Z3227 u118 118),(R Z4916 u76 76)⟩,⟨⟨Z982,(R (R Z7288 u82 82) u118 118),Z982,Z982⟩,Z2238,Z3538,Z5245⟩⟩,⟨⟨⟨Z141,Z5982,Z141,Z141⟩,Z1399,(R u113 Z2635 113),Z4028⟩,⟨⟨Z492,(R (R Z6801 u44 44) u88 88),Z492,Z492⟩,Z1630,(R u127 Z3049 127),Z4440⟩,⟨⟨(R u79 Z745 79),(R Z7085 u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2107,(R u127 Z3257 127),(R (R (R Z4974 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z1074 u86 86),(R Z7502 u88 88),(R Z1074 u86 86),(R Z1074 u86 86)⟩,Z2347,Z3617,(R (R (R Z5427 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6186 u82 82),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1444 u76 76) u90 90),(R u22 Z2771 22),(R (R Z4136 u26 26) u90 90)⟩,⟨⟨Z567,(R Z6895 u70 70),Z567,Z567⟩,(R u113 (R u65 Z1705 65) 113),(R u116 Z3112 116),(R (R (R Z4737 u26 26) u76 76) u90 90)⟩,⟨⟨(R u15 Z764 15),(R Z7195 u82 82),(R u15 Z764 15),(R u15 Z764 15)⟩,Z2145,(R u127 Z3297 127),Z5058⟩,⟨⟨(R u22 Z1094 22),(R Z7532 u88 88),(R u22 Z1094 22),(R u22 Z1094 22)⟩,(R u102 Z2392 102),Z3684,(R Z5499 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5513 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1153,(R Z7548 u88 88),Z1153,Z1153⟩,(R u63 (R u15 Z2420 15) 63),Z3716⟩,⟨⟨(R u15 Z308 15),(R (R Z6228 u82 82) u118 118),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1470,(R u127 (R u120 Z2837 120) 127),(R (R Z4198 u26 26) u90 90)⟩,⟨⟨(R Z590 u44 44),(R (R Z6905 u70 70) u82 82),(R Z590 u44 44),(R Z590 u44 44)⟩,(R Z1762 u100 100),Z3120,Z4753⟩,⟨⟨(R u79 Z786 79),(R (R Z7204 u82 82) u88 88),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2156,Z3326,(R Z5098 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5541 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1194 22),Z7653,(R u22 Z1194 22),(R u22 Z1194 22)⟩,(R u113 Z2530 113),Z3813⟩,⟨⟨Z375,(R (R Z6396 u88 88) u118 118),Z375,Z375⟩,Z1504,(R u113 Z2952 113),Z4338⟩,⟨⟨Z671,(R (R Z6944 u70 70) u118 118),Z671,Z671⟩,Z1923,Z3177,(R (R Z4821 u26 26) u90 90)⟩,⟨⟨Z966,(R Z7253 u82 82),Z966,Z966⟩,Z2185,Z3455,Z5220⟩⟩,⟨⟨⟨Z88,(R Z5604 u112 112),Z88,Z88⟩,Z1364,(R u116 (R u113 Z2569 113) 116),Z3881⟩,⟨⟨(R u65 Z452 65),(R Z6765 u88 88),(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1552 u86 86) u90 90),Z3005,(R (R Z4404 u26 26) u90 90)⟩,⟨⟨(R Z721 u70 70),(R (R Z6999 u70 70) u118 118),(R Z721 u70 70),(R Z721 u70 70)⟩,Z2030,(R u63 Z3237 63),(R Z4926 u76 76)⟩,⟨⟨Z1004,(R Z7399 u88 88),Z1004,Z1004⟩,(R (R (R Z2293 u76 76) u100 100) u112 112),Z3553,Z5267⟩⟩,⟨⟨⟨Z162,(R Z6038 u70 70),Z162,Z162⟩,Z1404,(R u120 (R u116 Z2686 116) 120),(R (R (R Z4068 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z6822,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,(R Z1654 u88 88),(R u127 Z3061 127),Z4536⟩,⟨⟨(R u79 Z750 79),(R (R Z7090 u44 44) u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2115,Z3264,(R (R Z4987 u76 76) u112 112)⟩,⟨⟨(R u22 Z1080 22),(R Z7511 u88 88),(R u22 Z1080 22),(R u22 Z1080 22)⟩,Z2355,Z3635,Z5456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5517 u26 26) u90 90) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1171,(R (R Z7555 u88 88) u118 118),Z1171,Z1171⟩,(R u127 (R u79 Z2447 79) 127),Z3756⟩,⟨⟨(R u79 Z331 79),Z6254,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1480,(R u127 Z2847 127),Z4212⟩,⟨⟨(R u15 Z621 15),(R (R Z6909 u70 70) u82 82),(R u15 Z621 15),(R u15 Z621 15)⟩,(R Z1812 u100 100),(R u63 Z3127 63),(R (R Z4770 u26 26) u90 90)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z7208 u82 82) u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2166,Z3394,(R (R Z5104 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5564 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1235,(R Z7768 u118 118),Z1235,Z1235⟩,(R u113 Z2535 113),Z3849⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z6713 u70 70),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,(R u22 Z1514 22),(R u113 Z2958 113),(R Z4356 u112 112)⟩,⟨⟨Z689,(R (R Z6949 u70 70) u88 88),Z689,Z689⟩,(R (R u102 Z1971 102) u118 118),Z3201,Z4827⟩,⟨⟨Z971,(R (R Z7263 u82 82) u118 118),Z971,Z971⟩,(R Z2214 u44 44),Z3465,(R (R Z5227 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5742,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1376,(R u116 (R u113 Z2621 113) 116),(R Z3976 u76 76)⟩,⟨⟨Z470,Z6772,Z470,Z470⟩,(R u63 (R u15 Z1573 15) 63),(R Z3015 u90 90),(R (R (R Z4408 u26 26) u90 90) u112 112)⟩,⟨⟨(R u15 Z731 15),(R Z7026 u70 70),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u36 Z2048 36),(R u63 Z3247 63),(R (R (R Z4952 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R Z7439 u44 44),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,Z2319,Z3575,Z5312⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z6096 u70 70) u118 118),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1414,(R u49 Z2706 49),(R (R Z4108 u76 76) u112 112)⟩,⟨⟨(R u15 Z519 15),(R Z6858 u44 44),(R u15 Z519 15),(R u15 Z519 15)⟩,Z1659,(R Z3094 u44 44),(R Z4680 u112 112)⟩,⟨⟨(R u79 Z757 79),Z7127,(R u79 Z757 79),(R u79 Z757 79)⟩,Z2134,(R u63 Z3270 63),(R Z5034 u76 76)⟩,⟨⟨(R u22 Z1087 22),(R Z7522 u88 88),(R u22 Z1087 22),(R u22 Z1087 22)⟩,Z2364,Z3654,Z5462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5524 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1179 u88 88),(R (R Z7560 u44 44) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R Z2479 u44 44),Z3761⟩,⟨⟨(R u79 Z343 79),Z6278,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1494,(R u120 (R (R Z2909 u88 88) u118 118) 120),Z4236⟩,⟨⟨(R u79 Z646 79),(R (R Z6913 u70 70) u82 82),(R u79 Z646 79),(R u79 Z646 79)⟩,(R u36 Z1819 36),(R u127 Z3152 127),(R (R Z4799 u26 26) u90 90)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2174,Z3417,(R (R (R Z5111 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5571 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1277,(R Z7832 u118 118),Z1277,Z1277⟩,(R u113 Z2540 113),Z3860⟩,⟨⟨(R Z404 u88 88),(R (R Z6729 u70 70) u118 118),(R Z404 u88 88),(R Z404 u88 88)⟩,Z1529,Z2977,(R (R Z4372 u26 26) u90 90)⟩,⟨⟨Z694,(R (R Z6955 u70 70) u88 88),Z694,Z694⟩,(R (R u102 (R Z1976 u70 70) 102) u118 118),Z3216,(R Z4855 u112 112)⟩,⟨⟨Z976,(R Z7279 u82 82),Z976,Z976⟩,Z2225,Z3496,(R (R Z5233 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5962 u82 82),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1392,(R u113 Z2632 113),(R (R Z3996 u26 26) u90 90)⟩,⟨⟨(R Z483 u26 26),(R Z6796 u88 88),(R Z483 u26 26),(R Z483 u26 26)⟩,(R u127 (R u79 Z1599 79) 127),(R u63 Z3025 63),(R (R Z4416 u26 26) u90 90)⟩,⟨⟨(R u79 Z742 79),(R (R Z7039 u82 82) u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u120 (R u102 Z2072 102) 120),(R u127 Z3252 127),(R (R (R Z4968 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z1070 u86 86),(R (R Z7481 u44 44) u118 118),(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2343,Z3595,(R (R Z5423 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z6178 u82 82) u88 88),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,Z1438,(R u113 Z2744 113),Z4130⟩,⟨⟨(R u79 Z555 79),(R (R Z6887 u70 70) u88 88),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u113 (R u65 Z1695 65) 113),(R u116 Z3105 116),Z4732⟩,⟨⟨(R u15 Z761 15),(R (R Z7188 u82 82) u88 88),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2142,(R u127 (R u120 Z3292 120) 127),(R Z5050 u76 76)⟩,⟨⟨(R u22 Z1091 22),(R Z7527 u88 88),(R u22 Z1091 22),(R u22 Z1091 22)⟩,(R u102 Z2382 102),Z3668,Z5487⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5535 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1185 22),(R Z7628 u118 118),(R u22 Z1185 22),(R u22 Z1185 22)⟩,(R u49 Z2524 49),Z3769⟩,⟨⟨Z365,(R Z6354 u88 88),Z365,Z365⟩,Z1499,(R u49 Z2932 49),(R (R Z4316 u26 26) u90 90)⟩,⟨⟨(R u79 Z657 79),(R Z6934 u70 70),(R u79 Z657 79),(R u79 Z657 79)⟩,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u127 Z3163 127),(R (R Z4814 u26 26) u90 90)⟩,⟨⟨Z935,(R Z7241 u82 82),Z935,Z935⟩,Z2178,Z3434,(R (R Z5208 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5580 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1286 u90 90),(R u49 Z2548 49),Z3873⟩,⟨⟨(R u1 Z415 1),(R Z6752 u82 82),(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1547 u86 86) u90 90),(R Z2991 u26 26),(R (R Z4380 u26 26) u90 90)⟩,⟨⟨Z713,(R (R Z6980 u70 70) u118 118),Z713,Z713⟩,Z2024,(R Z3228 u118 118),(R (R Z4917 u76 76) u112 112)⟩,⟨⟨Z984,(R (R Z7292 u82 82) u118 118),Z984,Z984⟩,Z2240,Z3539,Z5246⟩⟩,⟨⟨⟨Z158,(R Z6010 u44 44),Z158,Z158⟩,Z1400,(R u113 Z2636 113),(R Z4036 u112 112)⟩,⟨⟨Z503,(R (R Z6804 u88 88) u118 118),Z503,Z503⟩,Z1631,(R u127 Z3050 127),(R Z4456 u112 112)⟩,⟨⟨(R u79 Z746 79),(R Z7086 u88 88),(R u79 Z746 79),(R u79 Z746 79)⟩,Z2108,(R u127 Z3259 127),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112)⟩,⟨⟨Z1075,(R Z7503 u88 88),Z1075,Z1075⟩,Z2348,Z3618,(R (R Z5429 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6194 u82 82),(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1445 u76 76),(R (R Z2774 u38 38) u56 56),Z4146⟩,⟨⟨Z576,(R (R Z6896 u44 44) u70 70),Z576,Z576⟩,Z1712,Z3113,(R Z4738 u76 76)⟩,⟨⟨(R u15 Z765 15),(R (R Z7197 u44 44) u82 82),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2146,(R u127 (R u120 Z3299 120) 127),(R (R Z5059 u26 26) u90 90)⟩,⟨⟨(R u22 Z1095 22),(R (R Z7534 u44 44) u88 88),(R u22 Z1095 22),(R u22 Z1095 22)⟩,Z2393,Z3697,(R Z5505 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5514 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1154,(R (R Z7550 u88 88) u118 118),Z1154,Z1154⟩,(R u63 (R u15 Z2421 15) 63),Z3719⟩,⟨⟨(R u15 Z309 15),(R Z6238 u88 88),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1471,(R u127 (R u120 Z2840 120) 127),(R (R Z4200 u26 26) u90 90)⟩,⟨⟨(R Z591 u44 44),(R (R Z6906 u70 70) u82 82),(R Z591 u44 44),(R Z591 u44 44)⟩,Z1765,Z3124,(R (R Z4754 u26 26) u90 90)⟩,⟨⟨(R u79 Z787 79),(R (R Z7205 u82 82) u88 88),(R u79 Z787 79),(R u79 Z787 79)⟩,Z2163,Z3355,Z5101⟩⟩,⟨⟨⟨Z35,(R (R Z5559 u26 26) u90 90),Z35,Z35⟩,⟨(R u22 Z1196 22),(R (R Z7725 u44 44) u118 118),(R u22 Z1196 22),(R u22 Z1196 22)⟩,(R u113 Z2531 113),Z3823⟩,⟨⟨Z377,(R Z6582 u44 44),Z377,Z377⟩,(R u22 Z1508 22),(R u113 Z2953 113),Z4340⟩,⟨⟨Z678,(R (R Z6946 u70 70) u88 88),Z678,Z678⟩,(R u102 Z1951 102),Z3194,(R (R (R Z4822 u26 26) u90 90) u112 112)⟩,⟨⟨Z967,(R (R Z7255 u82 82) u118 118),Z967,Z967⟩,Z2187,Z3456,Z5221⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5606,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1366,(R u116 (R u113 Z2570 113) 116),Z3882⟩,⟨⟨Z455,Z6767,Z455,Z455⟩,(R u63 (R u15 Z1563 15) 63),Z3008,(R (R (R Z4405 u26 26) u90 90) u112 112)⟩,⟨⟨(R Z722 u70 70),(R (R Z7007 u70 70) u118 118),(R Z722 u70 70),(R Z722 u70 70)⟩,(R u36 Z2035 36),(R u63 Z3238 63),(R (R Z4933 u76 76) u112 112)⟩,⟨⟨(R u116 Z1005 116),(R Z7400 u88 88),(R u116 Z1005 116),(R u116 Z1005 116)⟩,(R (R (R Z2294 u76 76) u100 100) u112 112),Z3560,(R Z5288 u112 112)⟩⟩,⟨⟨⟨Z173,(R Z6042 u70 70),Z173,Z173⟩,Z1411,(R u120 (R u116 Z2691 116) 120),(R Z4076 u76 76)⟩,⟨⟨Z512,(R Z6824 u44 44),Z512,Z512⟩,Z1655,(R u127 Z3063 127),Z4550⟩,⟨⟨(R u79 Z751 79),(R Z7091 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2121,(R u63 Z3265 63),(R Z4989 u76 76)⟩,⟨⟨(R u22 Z1082 22),(R Z7515 u88 88),(R u22 Z1082 22),(R u22 Z1082 22)⟩,Z2358,Z3637,Z5457⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5519 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1174,(R Z7556 u88 88),Z1174,Z1174⟩,(R Z2476 u44 44),Z3758⟩,⟨⟨(R u79 Z334 79),Z6266,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1481,(R u127 Z2852 127),Z4224⟩,⟨⟨(R u15 Z622 15),(R (R Z6910 u70 70) u82 82),(R u15 Z622 15),(R u15 Z622 15)⟩,(R Z1813 u100 100),(R u63 Z3128 63),Z4773⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z7209 u82 82) u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2167,Z3395,(R (R Z5107 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5565 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1259 u26 26),(R Z7777 u44 44),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u113 Z2537 113),Z3854⟩,⟨⟨(R Z401 u70 70),(R (R Z6714 u70 70) u82 82),(R Z401 u70 70),(R Z401 u70 70)⟩,(R u22 Z1515 22),Z2961,Z4366⟩,⟨⟨Z691,(R (R Z6952 u70 70) u88 88),Z691,Z691⟩,(R (R u102 (R Z1973 u70 70) 102) u118 118),Z3203,Z4836⟩,⟨⟨Z972,(R (R Z7273 u44 44) u82 82),Z972,Z972⟩,Z2217,Z3488,(R (R Z5228 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5748 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1388,(R u116 (R u113 Z2622 113) 116),Z3984⟩,⟨⟨Z472,(R Z6774 u44 44),Z472,Z472⟩,(R u127 (R u79 Z1589 79) 127),(R Z3017 u90 90),(R (R Z4413 u26 26) u90 90)⟩,⟨⟨(R u15 Z732 15),(R (R (R Z7029 u44 44) u70 70) u118 118),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u120 (R u102 Z2059 102) 120),(R u127 Z3248 127),(R Z4955 u76 76)⟩,⟨⟨Z1023,Z7440,Z1023,Z1023⟩,Z2338,Z3589,(R (R Z5418 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z6102 u82 82),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1425,(R u49 Z2707 49),(R Z4120 u76 76)⟩,⟨⟨(R u15 Z531 15),(R Z6864 u44 44),(R u15 Z531 15),(R u15 Z531 15)⟩,(R u49 (R u1 Z1669 1) 49),(R (R Z3095 u44 44) u52 52),(R Z4696 u112 112)⟩,⟨⟨Z758,(R (R Z7174 u82 82) u88 88),Z758,Z758⟩,Z2135,(R u63 Z3271 63),(R Z5035 u76 76)⟩,⟨⟨(R u22 Z1088 22),(R Z7524 u88 88),(R u22 Z1088 22),(R u22 Z1088 22)⟩,(R u102 Z2379 102),Z3661,Z5463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5525 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1180 u88 88),(R (R Z7562 u88 88) u118 118),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u49 Z2511 49),Z3762⟩,⟨⟨(R u79 Z344 79),Z6290,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1495,Z2912,(R Z4240 u112 112)⟩,⟨⟨(R u79 Z647 79),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u36 Z1822 36),(R u127 Z3153 127),(R Z4809 u112 112)⟩,⟨⟨(R Z888 u26 26),(R (R Z7214 u82 82) u88 88),(R Z888 u26 26),(R Z888 u26 26)⟩,Z2175,Z3418,(R (R Z5113 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5575 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1282 u90 90),Z2541,Z3861⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z6731 u82 82),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,Z1530,(R Z2988 u26 26),(R (R Z4374 u26 26) u90 90)⟩,⟨⟨Z695,(R (R (R Z6957 u70 70) u88 88) u118 118),Z695,Z695⟩,Z2001,Z3222,Z4857⟩,⟨⟨Z978,(R (R (R Z7285 u44 44) u82 82) u118 118),Z978,Z978⟩,Z2229,Z3510,(R (R Z5234 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5966,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1393,(R u113 Z2633 113),Z4000⟩,⟨⟨(R Z484 u26 26),(R Z6797 u88 88),(R Z484 u26 26),(R Z484 u26 26)⟩,Z1606,(R u63 Z3037 63),(R (R Z4418 u26 26) u90 90)⟩,⟨⟨(R u79 Z743 79),(R (R Z7048 u44 44) u82 82),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2083,(R u127 Z3253 127),(R (R (R Z4971 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z1071 u86 86),(R Z7482 u44 44),(R Z1071 u86 86),(R Z1071 u86 86)⟩,Z2344,Z3613,(R (R Z5424 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z6180 u82 82) u88 88),(R u1 Z201 1),(R u1 Z201 1)⟩,(R (R Z1441 u76 76) u90 90),(R u113 Z2745 113),Z4132⟩,⟨⟨(R u79 Z556 79),(R Z6891 u70 70),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u113 (R u65 Z1701 65) 113),(R u116 Z3106 116),(R Z4734 u76 76)⟩,⟨⟨(R u15 Z762 15),(R Z7190 u82 82),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2143,(R u127 Z3294 127),(R (R Z5052 u76 76) u112 112)⟩,⟨⟨(R u22 Z1092 22),(R (R Z7529 u88 88) u118 118),(R u22 Z1092 22),(R u22 Z1092 22)⟩,(R u102 Z2383 102),Z3680,(R Z5490 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5537 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1187,Z7636,Z1187,Z1187⟩,(R u113 Z2525 113),Z3771⟩,⟨⟨Z366,(R Z6362 u88 88),Z366,Z366⟩,Z1500,(R u113 Z2940 113),Z4320⟩,⟨⟨(R u79 Z658 79),(R Z6935 u70 70),(R u79 Z658 79),(R u79 Z658 79)⟩,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u127 Z3164 127),(R (R Z4815 u26 26) u90 90)⟩,⟨⟨Z948,(R (R Z7243 u44 44) u82 82),Z948,Z948⟩,Z2180,Z3436,Z5211⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5582 u26 26) u90 90) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1287,(R u49 Z2549 49),Z3874⟩,⟨⟨(R u1 Z426 1),(R (R Z6759 u44 44) u82 82),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1548 u86 86) u90 90),Z2994,(R (R Z4390 u26 26) u90 90)⟩,⟨⟨Z716,(R Z6985 u70 70),Z716,Z716⟩,Z2027,(R Z3229 u118 118),(R Z4920 u76 76)⟩,⟨⟨Z987,(R Z7308 u88 88),Z987,Z987⟩,Z2241,Z3540,Z5260⟩⟩,⟨⟨⟨(R u36 Z159 36),Z6026,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1401,(R u120 (R u116 Z2678 116) 120),(R Z4056 u76 76)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z6813 u44 44),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,Z1644,(R u127 Z3051 127),Z4468⟩,⟨⟨(R u79 Z747 79),(R Z7087 u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2110,(R u127 Z3260 127),(R (R (R Z4977 u26 26) u76 76) u90 90)⟩,⟨⟨(R u22 Z1077 22),(R Z7505 u88 88),(R u22 Z1077 22),(R u22 Z1077 22)⟩,Z2349,Z3619,(R (R Z5430 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u22 Z261 22),(R Z6198 u82 82),(R u22 Z261 22),(R u22 Z261 22)⟩,(R (R Z1446 u76 76) u90 90),Z2806,Z4172⟩,⟨⟨Z579,(R (R Z6899 u70 70) u118 118),Z579,Z579⟩,(R Z1737 u38 38),(R u116 Z3114 116),(R Z4740 u76 76)⟩,⟨⟨(R u15 Z766 15),(R (R Z7200 u82 82) u118 118),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2153,Z3317,(R (R Z5088 u26 26) u90 90)⟩,⟨⟨(R u22 Z1096 22),(R (R Z7544 u88 88) u118 118),(R u22 Z1096 22),(R u22 Z1096 22)⟩,(R u102 Z2394 102),Z3703,Z5508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5515 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1155,(R Z7551 u88 88),Z1155,Z1155⟩,(R u127 (R u79 Z2443 79) 127),Z3733⟩,⟨⟨(R u15 Z320 15),Z6242,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1478,(R u127 (R u120 Z2841 120) 127),Z4204⟩,⟨⟨Z618,(R (R Z6907 u70 70) u82 82),Z618,Z618⟩,(R u36 Z1770 36),(R u63 Z3125 63),Z4761⟩,⟨⟨(R u79 Z792 79),(R (R Z7206 u82 82) u88 88),(R u79 Z792 79),(R u79 Z792 79)⟩,Z2164,Z3380,(R (R Z5102 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5561 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1199,(R Z7736 u44 44),Z1199,Z1199⟩,(R u113 Z2532 113),Z3830⟩,⟨⟨Z378,Z6598,Z378,Z378⟩,(R u22 Z1509 22),(R u113 Z2955 113),Z4352⟩,⟨⟨Z680,(R (R Z6947 u70 70) u88 88),Z680,Z680⟩,(R u102 Z1955 102),Z3195,(R (R Z4824 u26 26) u90 90)⟩,⟨⟨Z969,(R Z7256 u82 82),Z969,Z969⟩,Z2189,Z3458,(R (R Z5222 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5648 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1369,(R u113 Z2575 113),Z3883⟩,⟨⟨Z459,Z6769,Z459,Z459⟩,(R u63 (R u15 Z1569 15) 63),(R Z3013 u90 90),(R (R (R Z4406 u26 26) u90 90) u112 112)⟩,⟨⟨(R Z723 u70 70),(R (R Z7020 u70 70) u118 118),(R Z723 u70 70),(R Z723 u70 70)⟩,(R u36 Z2037 36),(R u63 Z3239 63),(R Z4935 u76 76)⟩,⟨⟨(R u116 Z1006 116),(R Z7404 u88 88),(R u116 Z1006 116),(R u116 Z1006 116)⟩,Z2300,Z3561,Z5291⟩⟩,⟨⟨⟨Z179,(R (R Z6046 u70 70) u88 88),Z179,Z179⟩,Z1412,(R u116 (R Z2697 u100 100) 116),(R Z4092 u76 76)⟩,⟨⟨(R u15 Z517 15),(R Z6843 u44 44),(R u15 Z517 15),(R u15 Z517 15)⟩,(R Z1656 u88 88),Z3071,(R Z4636 u112 112)⟩,⟨⟨(R u79 Z754 79),(R (R Z7093 u88 88) u118 118),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2125,(R u63 Z3267 63),(R (R Z5008 u76 76) u112 112)⟩,⟨⟨(R u22 Z1083 22),(R Z7518 u88 88),(R u22 Z1083 22),(R u22 Z1083 22)⟩,Z2360,Z3639,Z5459⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5520 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1176 u88 88),(R (R Z7557 u44 44) u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R Z2477 u44 44),Z3759⟩,⟨⟨(R u79 Z335 79),Z6270,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1482,(R u120 (R u116 Z2891 116) 120),Z4228⟩,⟨⟨(R u15 Z634 15),(R (R Z6911 u70 70) u82 82),(R u15 Z634 15),(R u15 Z634 15)⟩,(R Z1814 u100 100),(R u63 Z3140 63),Z4776⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z7210 u44 44) u82 82) u88 88),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2171,Z3397,(R (R Z5108 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5568 u26 26) u90 90) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1260 u26 26),(R (R Z7789 u44 44) u118 118),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u113 Z2538 113),Z3858⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z6717 u70 70) u88 88),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,Z1516,Z2965,Z4368⟩,⟨⟨Z692,(R (R Z6953 u70 70) u88 88),Z692,Z692⟩,(R (R u102 (R Z1974 u70 70) 102) u118 118),Z3210,Z4838⟩,⟨⟨Z973,(R (R Z7276 u82 82) u118 118),Z973,Z973⟩,Z2218,Z3493,(R (R Z5229 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5749 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1389,(R u116 (R u113 Z2623 113) 116),Z3992⟩,⟨⟨Z481,(R Z6793 u88 88),Z481,Z481⟩,(R u127 (R u79 Z1595 79) 127),Z3018,(R (R Z4414 u26 26) u90 90)⟩,⟨⟨(R u15 Z735 15),(R (R Z7032 u70 70) u118 118),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u102 Z2060 102),(R u127 Z3249 127),(R Z4965 u76 76)⟩,⟨⟨(R u22 Z1025 22),(R Z7469 u44 44),(R u22 Z1025 22),(R u22 Z1025 22)⟩,Z2340,Z3591,(R (R Z5419 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z6106,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1427,(R u113 Z2738 113),Z4122⟩,⟨⟨(R u79 Z550 79),(R Z6869 u44 44),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u49 (R u1 Z1678 1) 49),(R (R Z3096 u44 44) u52 52),(R Z4716 u112 112)⟩,⟨⟨(R u15 Z759 15),(R Z7176 u82 82),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2136,(R u63 Z3274 63),(R Z5041 u76 76)⟩,⟨⟨(R u22 Z1089 22),(R Z7525 u88 88),(R u22 Z1089 22),(R u22 Z1089 22)⟩,Z2380,Z3665,Z5481⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5528 u26 26) u90 90) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1183 22),(R Z7563 u88 88),(R u22 Z1183 22),(R u22 Z1183 22)⟩,(R u49 Z2514 49),Z3763⟩,⟨⟨(R u79 Z346 79),(R Z6294 u88 88),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1496,(R u49 Z2920 49),Z4252⟩,⟨⟨(R u79 Z648 79),(R (R Z6916 u70 70) u82 82),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u36 Z1825 36),(R u127 Z3154 127),Z4811⟩,⟨⟨Z917,(R Z7227 u82 82),Z917,Z917⟩,Z2176,Z3420,(R (R Z5114 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5577 u26 26) u90 90) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1283 u90 90),(R u49 Z2546 49),Z3863⟩,⟨⟨(R u1 Z408 1),(R Z6748 u82 82),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1536,(R Z2989 u26 26),(R (R Z4376 u26 26) u90 90)⟩,⟨⟨Z696,(R (R Z6958 u70 70) u88 88),Z696,Z696⟩,Z2002,(R Z3224 u118 118),(R (R (R Z4907 u26 26) u76 76) u90 90)⟩,⟨⟨Z981,(R (R Z7286 u44 44) u82 82),Z981,Z981⟩,Z2236,Z3536,Z5236⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5974 u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1394,(R u113 Z2634 113),Z4020⟩,⟨⟨(R Z485 u26 26),(R Z6799 u88 88),(R Z485 u26 26),(R Z485 u26 26)⟩,Z1629,(R u127 Z3045 127),(R (R Z4420 u26 26) u90 90)⟩,⟨⟨(R u79 Z744 79),(R (R Z7051 u82 82) u118 118),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2105,(R u127 Z3254 127),(R (R (R Z4972 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z1072 u86 86),(R Z7501 u88 88),(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2345,Z3616,(R (R Z5425 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6182 u82 82),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1443 u76 76) u90 90),(R Z2750 u118 118),(R (R Z4134 u26 26) u90 90)⟩,⟨⟨(R u79 Z557 79),(R Z6894 u70 70),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u113 (R u65 Z1704 65) 113),(R u116 Z3111 116),(R Z4736 u76 76)⟩,⟨⟨(R u15 Z763 15),(R Z7191 u82 82),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2144,(R u127 (R u120 Z3295 120) 127),(R (R Z5053 u76 76) u112 112)⟩,⟨⟨(R u22 Z1093 22),(R Z7530 u88 88),(R u22 Z1093 22),(R u22 Z1093 22)⟩,(R u102 Z2391 102),Z3683,(R Z5495 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5538 u26 26) u90 90) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1190,Z7643,Z1190,Z1190⟩,(R u113 Z2526 113),Z3773⟩,⟨⟨Z372,(R Z6376 u88 88),Z372,Z372⟩,(R u22 Z1502 22),(R u113 Z2943 113),Z4326⟩,⟨⟨(R u79 Z660 79),(R Z6939 u70 70),(R u79 Z660 79),(R u79 Z660 79)⟩,Z1871,(R u127 Z3165 127),(R (R Z4818 u26 26) u90 90)⟩,⟨⟨Z951,(R (R Z7246 u82 82) u118 118),Z951,Z951⟩,Z2182,Z3437,Z5214⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5583 u26 26) u90 90) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1341,(R u49 Z2550 49),Z3875⟩,⟨⟨(R u65 Z440 65),(R Z6760 u82 82),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1550 u86 86),Z2997,(R (R Z4392 u26 26) u90 90)⟩,⟨⟨(R Z718 u70 70),(R (R Z6990 u70 70) u118 118),(R Z718 u70 70),(R Z718 u70 70)⟩,Z2028,(R u63 Z3232 63),(R (R (R Z4923 u26 26) u76 76) u90 90)⟩,⟨⟨Z991,(R Z7310 u88 88),Z991,Z991⟩,Z2271,Z3542,(R Z5264 u112 112)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z6034 u70 70) u82 82),(R u36 Z160 36),(R u36 Z160 36)⟩,Z1402,(R u120 (R u116 Z2680 116) 120),(R Z4064 u76 76)⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z6819,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,Z1645,(R u127 Z3056 127),Z4470⟩,⟨⟨(R u79 Z748 79),(R Z7088 u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2112,(R u127 Z3261 127),(R (R (R Z4978 u26 26) u76 76) u90 90)⟩,⟨⟨(R u22 Z1078 22),(R (R Z7507 u44 44) u88 88),(R u22 Z1078 22),(R u22 Z1078 22)⟩,Z2351,Z3620,Z5442⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z6210 u82 82),(R Z269 u38 38),(R Z269 u38 38)⟩,Z1447,(R u63 Z2826 63),(R Z4176 u112 112)⟩,⟨⟨(R Z587 u44 44),(R (R Z6902 u70 70) u82 82),(R Z587 u44 44),(R Z587 u44 44)⟩,(R u102 Z1755 102),(R u116 Z3115 116),(R (R Z4747 u76 76) u112 112)⟩,⟨⟨(R u15 Z767 15),(R (R Z7202 u82 82) u88 88),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2154,Z3323,Z5091⟩,⟨⟨Z1129,(R Z7546 u88 88),Z1129,Z1129⟩,(R u63 (R u15 Z2411 15) 63),Z3704,(R (R Z5509 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15378 ok15378)
