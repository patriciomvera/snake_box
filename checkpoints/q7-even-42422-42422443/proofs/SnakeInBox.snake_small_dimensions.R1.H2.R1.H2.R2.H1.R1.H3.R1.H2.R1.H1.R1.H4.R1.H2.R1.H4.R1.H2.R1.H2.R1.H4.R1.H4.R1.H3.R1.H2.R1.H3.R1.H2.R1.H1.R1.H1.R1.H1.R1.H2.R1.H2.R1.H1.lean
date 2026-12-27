import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s27873 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277139) (lf 14496399420) (lf 57349)) (node (lf 90067113590792198824411146) (lf 1008892084880637976) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 182526178721866) (lf 900819986669961270) (lf 182526178721866) (lf 182526178721866)) (node (lf 16443662547) (lf 6789203534629336137736) (lf 16443662547) (lf 16443662547))) (node (node (lf 13422895238) (lf 3473791) (lf 13422895238) (lf 13422895238)) (node (lf 8929061900174174208146) (lf 123155772080156) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1117015867454570696) (lf 945830694914506760) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905641238713) (lf 828743702544842772) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 46730922074117) (lf 16644333688) (lf 46730922074117) (lf 46730922074117)) (node (lf 35737953558553) (lf 117659824472116) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925349) (lf 118760074985514) (lf 1925349) (lf 1925349)) (node (lf 2056383) (lf 1044925280483311652) (lf 2056383) (lf 2056383))) (node (node (lf 778263) (lf 1008926176385433690) (lf 778263) (lf 778263)) (node (lf 11806492703664705568800) (lf 138555109113976) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1080992019110461640) (lf 1044943978019749958) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3227941) (lf 1098976173398458418) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597575) (lf 3375457) (lf 111057922768964) (lf 1597575)) (node (lf 1417261) (lf 16643981336) (lf 1417261) (lf 1417261)) (node (lf 16107815112) (lf 119852807913536) (lf 16107815112) (lf 16107815112)) (node (lf 112434676557187077582389300) (lf 74774038937608) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11611119749) (lf 107212852920344) (lf 11611119749) (lf 11611119749)) (node (lf 31339638464533) (lf 9297969746852769595420) (lf 31339638464533) (lf 31339638464533)) (node (lf 1126021967331868826) (lf 828743701672427540) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8255266907) (lf 8560181044298291658772) (lf 8255266907) (lf 8255266907))) (node (node (lf 5838675991) (lf 1008913530592428078) (lf 5838675991) (lf 5838675991)) (node (lf 33539064487979) (lf 12482773050) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258181) (lf 105015306715186) (lf 7047258181) (lf 7047258181)) (node (lf 17249050873) (lf 1044925280752042020) (lf 17249050873) (lf 17249050873))) (node (node (lf 2214830105) (lf 136347495104528) (lf 2214830105) (lf 2214830105)) (node (lf 98531217785703672605851654) (lf 1116987273641459756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194667) (lf 1044950575089516626) (lf 7584194667) (lf 7584194667)) (node (lf 3506479) (lf 891813885987291192) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11074084997) (lf 3342697) (lf 1044953874094161990) (lf 11074084997)) (node (lf 11745452199) (lf 1080962874132037656) (lf 11745452199) (lf 11745452199)) (node (lf 981902380672499858) (lf 8265123239698251857992) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 9002920909869565952008) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 13087506460) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025301) (lf 1080949679992766492) (lf 134702591025301) (lf 134702591025301)) (node (lf 8389402717) (lf 860280998322323492) (lf 8389402717) (lf 8389402717)) (node (lf 70926889492541) (lf 6272640672762163413028) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6107144219) (lf 1008913531397734458) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311931) (lf 16912449600) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274535) (lf 108858027065404) (lf 7047274535) (lf 7047274535)) (node (lf 3482023) (lf 972878685990748202) (lf 3482023) (lf 3482023))) (node (node (lf 1351843) (lf 16912449552) (lf 1351843) (lf 1351843)) (node (lf 8486466157489704943750) (lf 6863008549512073887796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 134153237332060) (lf 16175194343) (lf 16175194343)) (node (lf 3244349) (lf 909828287046959160) (lf 3244349) (lf 3244349)))) (node (node (node (lf 11208417415) (lf 3375481) (lf 118761349546066) (lf 11208417415)) (node (lf 32439284441139) (lf 136347495432216) (lf 32439284441139) (lf 32439284441139)) (node (lf 12618104422856248573974) (lf 14497079391) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528440295481) (lf 738671706776043540) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 82814444134824463330082835) (lf 1335360) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107957911) (lf 98967723868206) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843297) (lf 1098983323445657636) (lf 1843297) (lf 1843297)) (node (lf 1056891) (lf 7305739405685070168100) (lf 1056891) (lf 1056891))) (node (node (lf 33537319477269) (lf 963883583041880142) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570745373) (lf 15033172052) (lf 68723570745373) (lf 68723570745373)) (node (lf 66528037642313) (lf 14497079364) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424537) (lf 9002920928561263624234) (lf 3424537) (lf 3424537))) (node (node (lf 1368103) (lf 136347495432208) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 9298059832039456702516) (lf 6107553867) (lf 6107553867)) (node (lf 16175194345) (lf 6789140484234552836104) (lf 16175194345) (lf 16175194345)) (node (lf 3342661) (lf 115454224400444) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548869) (lf 3408215) (lf 134148203970620) (lf 548869)) (node (lf 90068884532267569981440010) (lf 11677319192) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12322920488879339913230) (lf 9150666024534118629430) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315731) (lf 7305739390291907379208) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033287691) (lf 1597456) (lf 5033287691) (lf 5033287691)) (node (lf 31339638579237) (lf 6641602571436743295004) (lf 31339638579237) (lf 31339638579237)) (node (lf 1117015867454570696) (lf 1044940126038065160) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136904835801273) (lf 81370034962452) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 83418980840614172431630340) (lf 878301994438541356) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524816023605) (lf 136351522422836) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925351) (lf 1098983323848310826) (lf 1925351) (lf 1925351)) (node (lf 9445859000902036996286) (lf 8560181053094384680996) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319063) (lf 1080987068958376032) (lf 1319063) (lf 1319063)) (node (lf 680003) (lf 7379508371979579588652) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 945866978798223434) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 118759201931314) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3490145) (lf 1098993765584617540) (lf 1335443)) (node (lf 59927477723173) (lf 94562295316504) (lf 59927477723173) (lf 59927477723173)) (node (lf 50033618231379) (lf 138546787287104) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641320629) (lf 74772965261320) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11544002698) (lf 107214597963800) (lf 11544002698) (lf 11544002698)) (node (lf 64325524299813) (lf 837755296893321244) (lf 64325524299813) (lf 64325524299813)) (node (lf 6510321755) (lf 909832138022010900) (lf 6510321755) (lf 6510321755)) (node (lf 16980599003) (lf 972892978165727252) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159239) (lf 107214598045750) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 123157785346106) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693605) (lf 891817741928415288) (lf 7315693605) (lf 7315693605)) (node (lf 17249018081) (lf 828753594928267302) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214797329) (lf 85767544340496) (lf 2214797329) (lf 2214797329)) (node (lf 127007486189767) (lf 9298059827641410191404) (lf 127007486189767) (lf 127007486189767)) (node (lf 68727060930605) (lf 1098993770618060882) (lf 68727060930605) (lf 68727060930605)) (node (lf 3277107) (lf 101161244327992) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1105927) (lf 3285391) (lf 1098987168514932806) (lf 1105927)) (node (lf 16040452263) (lf 900819985864507416) (lf 16040452263) (lf 16040452263)) (node (lf 51132995625029) (lf 1135020364117213262) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 118756383358984) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892968591) (lf 1135014318951071772) (lf 13892968591) (lf 13892968591)) (node (lf 1098979476296319124) (lf 9298140883638609985564) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6241820701) (lf 90166329376804) (lf 6241820701) (lf 6241820701)) (node (lf 68726792364093) (lf 6789167521225479897124) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361555) (lf 1135014320964337722) (lf 10537361555) (lf 10537361555)) (node (lf 33539064438813) (lf 119860189937736) (lf 33539064438813) (lf 33539064438813)) (node (lf 16577798375) (lf 12818546748) (lf 16577798375) (lf 16577798375)) (node (lf 3326217) (lf 93464662868010) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 1116987273641295888) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 9297978767246163886132) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 1099005865245966440) (lf 16040943791) (lf 16040943791)) (node (lf 3375425) (lf 9002956965054864048184) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 3506553) (lf 1098993765584699474) (lf 1122313)) (node (lf 92487031319406406334308386) (lf 138546787287064) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 119311441649815) (lf 666607518017028104) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466164280) (lf 738671708923527188) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14161191059) (lf 13825761358) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 109962840309806) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450695200) (lf 105014501277734) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007735) (lf 828752498637864996) (lf 1007735) (lf 1007735))) (node (node (lf 10478164998020239958042) (lf 1080977171206242382) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 95509714830349899516968988) (lf 123159664394326) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 13282196222757368004680) (lf 14966030404) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3277083) (lf 1098997067743658026) (lf 3277083) (lf 3277083))) (node (node (lf 10847144907794593103878) (lf 119852807913488) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 981883680853753908) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17248952553) (lf 972867688592605192) (lf 17248952553) (lf 17248952553)) (node (lf 3293511) (lf 7248314428) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 945864778902454340) (lf 77978150488493595035746308)) (node (lf 129205167038635) (lf 524312) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714439) (lf 900822185693216826) (lf 16040714439) (lf 16040714439)) (node (lf 2007157) (lf 8560117987306438590472) (lf 2007157) (lf 2007157))) (node (node (lf 1171595) (lf 109964249595920) (lf 1171595) (lf 1171595)) (node (lf 33538661834773) (lf 6641611578635998052380) (lf 33538661834773) (lf 33538661834773)) (node (lf 104575551798932480008470554) (lf 1098983321566609416) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9187586568371679461560) (lf 909808493555908628) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 810733704834072708) (lf 1008900885470511148) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136901614297269) (lf 109963377180726) (lf 136901614297269) (lf 136901614297269)) (node (lf 1990891) (lf 891817741525762098) (lf 1990891) (lf 1990891)) (node (lf 8658067553) (lf 972892979239469092) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269903) (lf 85763786211344) (lf 1269903) (lf 1269903)) (node (lf 5704851525) (lf 8264952087519248678956) (lf 5704851525) (lf 5704851525)) (node (lf 7181262891) (lf 1044946177043005514) (lf 7181262891) (lf 7181262891)) (node (lf 3195179) (lf 1098976173398655026) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409359877) (lf 3195235) (lf 134154915053636) (lf 1409359877)) (node (lf 1417381) (lf 1135001672419213336) (lf 1417381) (lf 1417381)) (node (lf 63228026183699) (lf 1117024657037197376) (lf 63228026183699) (lf 63228026183699)) (node (lf 136905641205941) (lf 7748524298456525225992) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1140973579) (lf 113262784528408) (lf 1140973579) (lf 1140973579)) (node (lf 101716973740197) (lf 900805692213428252) (lf 101716973740197) (lf 101716973740197)) (node (lf 68725718605909) (lf 118757188689940) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250203) (lf 118757188665364) (lf 16846250203) (lf 16846250203))) (node (node (lf 18143619751945) (lf 981891933365026870) (lf 18143619751945) (lf 18143619751945)) (node (lf 855786745484361882) (lf 13422362688) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443580645) (lf 118759604609080) (lf 16443580645) (lf 16443580645)) (node (lf 3195139) (lf 91264028999718) (lf 3195139) (lf 3195139))) (node (node (lf 6509830161) (lf 12482723856) (lf 6509830161) (lf 6509830161)) (node (lf 127008023109831) (lf 1135001672419541036) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 127557845188703) (lf 1957999) (lf 1957999)) (node (lf 3359031) (lf 7453376419664914595896) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764803079) (lf 3506545) (lf 945866978596896842) (lf 4764803079)) (node (lf 16174669997) (lf 1080963973643681816) (lf 16174669997) (lf 16174669997)) (node (lf 46734814781461) (lf 1080987063388209236) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 1044909887320719368) (lf 16712130743) (lf 16712130743))) (node (node (lf 149535729000462) (lf 13087653934) (lf 149535729000462) (lf 149535729000462)) (node (lf 1499191) (lf 102266124582956) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 118760074936356) (lf 794719) (lf 794719)) (node (lf 114852675792889672121417788) (lf 6789203550022498926628) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627475) (lf 136352529055808) (lf 12550627475) (lf 12550627475)) (node (lf 35738221977629) (lf 138551887888456) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040911015) (lf 7248535612) (lf 16040911015) (lf 16040911015)) (node (lf 3457297) (lf 118758664863786) (lf 3457297) (lf 3457297))) (node (node (lf 10773348927598900822020) (lf 98961684070416) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490512009) (lf 9297996781644673400884) (lf 13490512009) (lf 13490512009)) (node (lf 8855513644349823500462) (lf 6789068426640514777096) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3506497) (lf 1098997068683182136) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40133315338245) (lf 3391869) (lf 134154915053660) (lf 40133315338245)) (node (lf 100617462112403) (lf 98966515908636) (lf 100617462112403) (lf 100617462112403)) (node (lf 8191327264458147414166) (lf 860280996443275272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775554777) (lf 972875385979420692) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14161240211) (lf 14362632278) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 136351119769646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564909216) (lf 91266713640998) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 909407) (lf 90166127984676) (lf 909407) (lf 909407))) (node (node (lf 87971467575444) (lf 1135020368882270286) (lf 87971467575444) (lf 87971467575444)) (node (lf 516151) (lf 131956025983066) (lf 516151) (lf 516151)) (node (lf 132506789404873) (lf 7248535620) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490077) (lf 828760191998033970) (lf 3490077) (lf 3490077))) (node (node (lf 127005338427527) (lf 1008926169741606928) (lf 127005338427527) (lf 127005338427527)) (node (lf 981897982089117834) (lf 9298122882434240004148) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679251) (lf 765686707470549000) (lf 7852679251) (lf 7852679251)) (node (lf 3293515) (lf 108858899480636) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1335429) (lf 3178845) (lf 1098987168514752580) (lf 1335429)) (node (lf 6862972516324592599178) (lf 14362001432) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16174932169) (lf 1135009369000935482) (lf 16174932169) (lf 16174932169)) (node (lf 68727597867061) (lf 891787497708158984) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11476787339) (lf 119859854393360) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412501) (lf 7379508363183486566428) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410684874907) (lf 765693306889125908) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615707) (lf 1044916484390289428) (lf 8389615707) (lf 8389615707))) (node (node (lf 810733704834072708) (lf 878304193596047406) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136351858475188) (lf 123157516910646) (lf 136351858475188) (lf 136351858475188)) (node (lf 8929278100447367282850) (lf 105015306584114) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034753) (lf 118758262538276) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564823) (lf 100059182202896) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 900814488306450476) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 1098989372571549770) (lf 16846250155) (lf 16846250155)) (node (lf 3326251) (lf 101161244262456) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630683653) (lf 3342691) (lf 127550597431364) (lf 4630683653)) (node (lf 61026049777679) (lf 837768490630152216) (lf 61026049777679) (lf 61026049777679)) (node (lf 102158438020455122562727954) (lf 963880277192114248) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863540) (lf 9002902895471056437256) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 3154239499) (lf 123158389325848) (lf 3154239499) (lf 3154239499)) (node (lf 134702322573477) (lf 1134992876326354972) (lf 134702322573477) (lf 134702322573477)) (node (lf 68725718605853) (lf 1044916484390510612) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 1044916484390486036) (lf 2072701) (lf 2072701))) (node (node (lf 10330428896601853558792) (lf 927843788759089210) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227823600260169882) (lf 14630469696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 105015709368376) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 972886382303821862) (lf 3285391) (lf 3285391))) (node (node (lf 303139) (lf 14630469648) (lf 303139) (lf 303139)) (node (lf 8486466157489772093634) (lf 95663149285422) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584210991) (lf 127550328922204) (lf 7584210991) (lf 7584210991)) (node (lf 3391803) (lf 891813888537444408) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208302727) (lf 3277173) (lf 1044946171204436042) (lf 11208302727)) (node (lf 16107552940) (lf 1135009369000722456) (lf 16107552940) (lf 16107552940)) (node (lf 64327672045589) (lf 9298276029010826690656) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781943) (lf 9003056017858387312648) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 13087719478) (lf 3422724115) (lf 3422724115)) (node (lf 65424633258023) (lf 123156845821996) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843423) (lf 1044940127917113380) (lf 1843423) (lf 1843423)) (node (lf 140754468946164) (lf 801730899799851044) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14698373275) (lf 981894683016511560) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311901) (lf 136353267253326) (lf 68723839311901) (lf 68723839311901)) (node (lf 9076870068535266164902) (lf 111057050353732) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178773) (lf 1098971775351947306) (lf 3178773) (lf 3178773))) (node (node (lf 1026919682631049378) (lf 102258876825616) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15638012041) (lf 1135006070465888308) (lf 15638012041) (lf 15638012041)) (node (lf 1657386792662171752) (lf 972858892499451912) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3195205) (lf 1044936275868319800) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9195012228) (lf 3359103) (lf 1099005860212703324) (lf 9195012228)) (node (lf 102816619585683) (lf 109961632350236) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709622509769) (lf 105012487749640) (lf 123709622509769) (lf 123709622509769)) (node (lf 141303956283625) (lf 7453313349478921994260) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15944596496403) (lf 15033720928) (lf 15944596496403) (lf 15944596496403)) (node (lf 1515577) (lf 12080119860) (lf 1515577) (lf 1515577)) (node (lf 942183) (lf 105014769516586) (lf 942183) (lf 942183)) (node (lf 2105583) (lf 909817289648930852) (lf 2105583) (lf 2105583))) (node (node (lf 778273) (lf 981902379597906006) (lf 778273) (lf 778273)) (node (lf 1564847) (lf 136354475212896) (lf 1564847) (lf 1564847)) (node (lf 136904835899593) (lf 945864786217418822) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490079) (lf 1098976173398392882) (lf 3490079) (lf 3490079))) (node (node (lf 1035923583015338118) (lf 783712100156669976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6241738821) (lf 100061195796534) (lf 6241738821) (lf 6241738821)) (node (lf 7718199347) (lf 972870987127537672) (lf 7718199347) (lf 7718199347)) (node (lf 3408207) (lf 1044950569250865212) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 90117) (lf 3293523) (lf 134154915053628) (lf 90117)) (node (lf 90068884532267570048622626) (lf 1080949679992307736) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 182526178721860) (lf 7896107283534492270646) (lf 182526178721860) (lf 182526178721860)) (node (lf 16443662515) (lf 972875385174114312) (lf 16443662515) (lf 16443662515))) (node (node (lf 13422895236) (lf 3506559) (lf 13422895236) (lf 13422895236)) (node (lf 8929061901273685835922) (lf 131951865233436) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123159866687688) (lf 118756383383560) (lf 123159866687688) (lf 123159866687688)) (node (lf 136905641107641) (lf 9002839851673342902292) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 46732801155093) (lf 16644595832) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524816023607) (lf 119858847760436) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990885) (lf 105014769713194) (lf 1990885) (lf 1990885)) (node (lf 2023663) (lf 90167201792036) (lf 2023663) (lf 2023663))) (node (node (lf 778255) (lf 1080983770423492698) (lf 778255) (lf 778255)) (node (lf 565315) (lf 6715425585324827770924) (lf 565315) (lf 565315)) (node (lf 1117020816129425608) (lf 108864469827654) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3260709) (lf 909824987438334002) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1204363) (lf 3408225) (lf 118761349333060) (lf 1204363)) (node (lf 33538124898341) (lf 16912449560) (lf 33538124898341) (lf 33538124898341)) (node (lf 16107962574) (lf 123151745450048) (lf 16107962574) (lf 16107962574)) (node (lf 112434528969722038816768052) (lf 909801896486141960) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 94568470102148) (lf 1335320) (lf 94568470102148) (lf 94568470102148)) (node (lf 64325255864357) (lf 819740898383806492) (lf 64325255864357) (lf 64325255864357)) (node (lf 1126021967331803290) (lf 105013293121556) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8255135803) (lf 972888580119150612) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838921751) (lf 1080971124630487086) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487963) (lf 109963645616186) (lf 33539064487963) (lf 33539064487963)) (node (lf 7047258149) (lf 105015708975160) (lf 7047258149) (lf 7047258149)) (node (lf 17249050865) (lf 1098968476817391652) (lf 17249050865) (lf 17249050865))) (node (node (lf 2214830097) (lf 10469212176) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821732469624815622) (lf 1135001672419377196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389501035) (lf 1044950569250971730) (lf 8389501035) (lf 8389501035)) (node (lf 3162419) (lf 909828284765208632) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1220741) (lf 3178861) (lf 1098997069622706246) (lf 1220741)) (node (lf 11745452175) (lf 1116991671687872536) (lf 11745452175) (lf 11745452175)) (node (lf 1089988771729391762) (lf 9298167929425630068808) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147479) (lf 945830694713180168) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706443) (lf 900827138327379996) (lf 13892706443) (lf 13892706443)) (node (lf 134702322458773) (lf 1116978477548601372) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510321693) (lf 860285396368900132) (lf 6510321693) (lf 6510321693)) (node (lf 68727329366109) (lf 747687702123823140) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959644179) (lf 1080966176089964602) (lf 3959644179) (lf 3959644179)) (node (lf 33539064504365) (lf 113263120072776) (lf 33539064504365) (lf 33539064504365)) (node (lf 7449927719) (lf 111057050353724) (lf 7449927719) (lf 7449927719)) (node (lf 3178761) (lf 828755797172748330) (lf 3178761) (lf 3178761))) (node (node (lf 1368227) (lf 810742494416699408) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 819754092523339828) (lf 1646665) (lf 1646665)) (node (lf 16175194319) (lf 134148203995228) (lf 16175194319) (lf 16175194319)) (node (lf 3277117) (lf 945857082992246840) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13355901063) (lf 3408249) (lf 1098997070428012626) (lf 13355901063)) (node (lf 63225878470707) (lf 138546787123224) (lf 63225878470707) (lf 63225878470707)) (node (lf 119311441748167) (lf 127556167467103) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306077753) (lf 738671707312914452) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10134659219) (lf 548928) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 100067235512366) (lf 135802102669491) (lf 135802102669491)) (node (lf 1585337444088922204) (lf 105014501081126) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1056887) (lf 7453313358275015016484) (lf 1056887) (lf 1056887))) (node (node (lf 51131384569877) (lf 981897979403911246) (lf 51131384569877) (lf 51131384569877)) (node (lf 95507501207548606221221916) (lf 16107044948) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 108807751488355205487820872) (lf 14496292932) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3473689) (lf 118758665060394) (lf 3473689) (lf 3473689))) (node (node (lf 30239724199943) (lf 138546787123216) (lf 30239724199943) (lf 30239724199943)) (node (lf 7181393995) (lf 927840484922605620) (lf 7181393995) (lf 7181393995)) (node (lf 16175194345) (lf 738665109706276872) (lf 16175194345) (lf 16175194345)) (node (lf 3162439) (lf 14496071740) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155655) (lf 3424599) (lf 127550597431356) (lf 155655)) (node (lf 102816082665643) (lf 12080021528) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893198023) (lf 900822184887844922) (lf 13893198023) (lf 13893198023)) (node (lf 16846315699) (lf 7453313342881852227592) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885902347) (lf 107214061027344) (lf 2885902347) (lf 2885902347)) (node (lf 31339638579221) (lf 6862963500321660567580) (lf 31339638579221) (lf 31339638579221)) (node (lf 136354476007624) (lf 1044909887320743944) (lf 136354476007624) (lf 136354476007624)) (node (lf 9445854497302812360920) (lf 81371108704276) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 83418980840616371454885892) (lf 878304193461829676) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524279119897) (lf 138550545711156) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990887) (lf 860288695843356722) (lf 1990887) (lf 1990887)) (node (lf 2105473) (lf 972888581192892452) (lf 2105473) (lf 2105473))) (node (node (lf 1319055) (lf 1117015865977405536) (lf 1319055) (lf 1319055)) (node (lf 1630403) (lf 810742496564248620) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 118760813355082) (lf 7449976939) (lf 7449976939)) (node (lf 3211559) (lf 118759202062386) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3514795) (lf 14496268356) (lf 1597587)) (node (lf 1351139264859291684) (lf 927836086473162776) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 63228026200147) (lf 1080987063388209216) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104664576181) (lf 74774039003144) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 94568470102148) (lf 107214866432024) (lf 94568470102148) (lf 94568470102148)) (node (lf 64325524299797) (lf 7379535384781250838556) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725987057755) (lf 909808494965243924) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980598971) (lf 945837291782946836) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642887) (lf 900827140072210486) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109995) (lf 131953878499386) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564549) (lf 909832140437930040) (lf 7852564549) (lf 7852564549)) (node (lf 17248952545) (lf 828753595465138214) (lf 17248952545) (lf 17248952545))) (node (node (lf 4362346521) (lf 11543085072) (lf 4362346521) (lf 4362346521)) (node (lf 113812943986823) (lf 8265069181109560524844) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584194605) (lf 14497079388) (lf 7584194605) (lf 7584194605)) (node (lf 3309875) (lf 1044936275599589432) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1006706695) (lf 3375473) (lf 1044943972449714246) (lf 1006706695)) (node (lf 16040452239) (lf 100061195714584) (lf 16040452239) (lf 16040452239)) (node (lf 64327672045651) (lf 8265105228598277226574) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130803) (lf 1044953869933412360) (lf 16712130803) (lf 16712130803))) (node (node (lf 927837190347636870) (lf 11544059948) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 9002839869819446395028) (lf 9298167905236374257692) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725718556701) (lf 122606552907812) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658419804) (lf 765702101170208804) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361547) (lf 113260637044800) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860077) (lf 123158724870216) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638257863) (lf 6376095804) (lf 15638257863) (lf 15638257863)) (node (lf 3457291) (lf 93465736609834) (lf 3457291) (lf 3457291))) (node (node (lf 10773132750418740527108) (lf 810743593928343568) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259970569) (lf 837768491032854580) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911055) (lf 134153237332076) (lf 16040911055) (lf 16040911055)) (node (lf 3408193) (lf 118759604584504) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13745036271623) (lf 3539321) (lf 9003056058540317540434) (lf 13745036271623)) (node (lf 92487031301390908245950482) (lf 1117015860944044056) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116164807) (lf 860277697908342792) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259417144) (lf 9002749779680795328532) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12013723795) (lf 13826023502) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 113261375242286) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585337444088922144) (lf 91265841201190) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1007727) (lf 9002839860469435924516) (lf 1007727) (lf 1007727))) (node (node (lf 10478164998020239958036) (lf 1080977173353726030) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1564735) (lf 131955757547606) (lf 1564735) (lf 1564735)) (node (lf 13282196226605860044872) (lf 127556167467076) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3375389) (lf 93465736871978) (lf 3375389) (lf 3375389))) (node (node (lf 10847144912192639614982) (lf 123151745450000) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129207314800843) (lf 1008905279020630068) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974505) (lf 8560027915313891016712) (lf 1974505) (lf 1974505)) (node (lf 3342663) (lf 134148203774012) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 118760543928388) (lf 1106053)) (node (lf 129204227498123) (lf 13422362648) (lf 129204227498123) (lf 129204227498123)) (node (lf 13893165199) (lf 9298059835337991585850) (lf 13893165199) (lf 13893165199)) (node (lf 66528306159701) (lf 828737105475076104) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1269899) (lf 113260637044752) (lf 1269899) (lf 1269899)) (node (lf 64325524299827) (lf 6715425576528734748700) (lf 64325524299827) (lf 64325524299827)) (node (lf 104576584825608357357961242) (lf 738671709124853780) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302006923448) (lf 945837291111743508) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 85771907383428) (lf 1008913530458210348) (lf 85771907383428) (lf 85771907383428)) (node (lf 12416630964) (lf 113261912113206) (lf 12416630964) (lf 12416630964)) (node (lf 1925315) (lf 909832140035276850) (lf 1925315) (lf 1925315)) (node (lf 8658067521) (lf 945846087875969060) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564827) (lf 196624) (lf 1564827) (lf 1564827)) (node (lf 6778691653) (lf 9297969755648862617644) (lf 6778691653) (lf 6778691653)) (node (lf 16040943819) (lf 1044946171204460618) (lf 16040943819) (lf 16040943819)) (node (lf 3244331) (lf 101159633649720) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 3228003) (lf 127550328897604) (lf 2483101701)) (node (lf 1433647) (lf 810743593928343576) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222141603906) (lf 1135039055815114816) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104664461493) (lf 972886380290555912) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1140973575) (lf 117658683621400) (lf 1140973575) (lf 1140973575)) (node (lf 101716973740181) (lf 85767544635420) (lf 101716973740181) (lf 101716973740181)) (node (lf 51133398294557) (lf 105013293318164) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250171) (lf 1044953870738718740) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759285257) (lf 1008913531129298998) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998078634) (lf 13825065024) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15638241445) (lf 101161445851192) (lf 15638241445) (lf 15638241445)) (node (lf 3219847) (lf 118758396362790) (lf 3219847) (lf 3219847))) (node (node (lf 6510092321) (lf 524304) (lf 6510092321) (lf 6510092321)) (node (lf 118211393151111) (lf 9150593961442522431532) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211051) (lf 14497079404) (lf 7584211051) (lf 7584211051)) (node (lf 3424567) (lf 972886383511781432) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3539313) (lf 118760812544074) (lf 4765048839)) (node (lf 1425580) (lf 1116992771199516696) (lf 1425580) (lf 1425580)) (node (lf 64327135158293) (lf 1135030259721961556) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 74774039199752) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224996691971784712) (lf 12080930868) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 31339772796967) (lf 11543248940) (lf 31339772796967) (lf 31339772796967)) (node (lf 778331) (lf 118758262431780) (lf 778331) (lf 778331)) (node (lf 114852675792886373586534460) (lf 801730897652367396) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698111123) (lf 927851487487967304) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311925) (lf 13825114190) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577781959) (lf 108864469516356) (lf 16577781959) (lf 16577781959)) (node (lf 3490065) (lf 93464662933546) (lf 3490065) (lf 3490065))) (node (node (lf 88255274414894044026257412) (lf 1135006070465789968) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128107668906183) (lf 900818886352961588) (lf 128107668906183) (lf 128107668906183)) (node (lf 1974385) (lf 666607516205088776) (lf 1974385) (lf 1974385)) (node (lf 3522881) (lf 1044936275599786040) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40133852274697) (lf 3416479) (lf 127557845221480) (lf 40133852274697)) (node (lf 133602945179827) (lf 100066027552796) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798002144061571222) (lf 860285394489851912) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554745) (lf 9002812830075578630164) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161436819) (lf 14362894422) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 138550143057966) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843877) (lf 860285396771553322) (lf 843877) (lf 843877)) (node (lf 115457138689183988937637950) (lf 90167201726500) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270363) (lf 119859854393428) (lf 270363) (lf 270363)) (node (lf 516143) (lf 136354072559706) (lf 516143) (lf 516143)) (node (lf 136904835915977) (lf 14966161476) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522845) (lf 9002839868166017318962) (lf 3522845) (lf 3522845))) (node (node (lf 127005875298439) (lf 1135026961187029008) (lf 127005875298439) (lf 127005875298439)) (node (lf 1053955576127045770) (lf 9298167918430513791028) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852679219) (lf 765686708007419912) (lf 7852679219) (lf 7852679219)) (node (lf 3342667) (lf 118760812396604) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597573) (lf 3293533) (lf 118760812396612) (lf 1597573)) (node (lf 8633859947400709554314) (lf 14630469656) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16175079631) (lf 109956800512064) (lf 16175079631) (lf 16175079631)) (node (lf 66528305913909) (lf 118756383096840) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13624369291) (lf 123158389325840) (lf 13624369291) (lf 13624369291)) (node (lf 33538930286629) (lf 810733700471226396) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003407855771) (lf 860285395295158292) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615675) (lf 81371108769812) (lf 8389615675) (lf 8389615675))) (node (node (lf 98966516703364) (lf 107214061338670) (lf 98966516703364) (lf 98966516703364)) (node (lf 16644513974) (lf 131953610063926) (lf 16644513974) (lf 16644513974)) (node (lf 1876069) (lf 97862910967858) (lf 1876069) (lf 1876069)) (node (lf 8657969249) (lf 1098997067341004836) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564815) (lf 4295163920) (lf 1564815) (lf 1564815)) (node (lf 47834058006599) (lf 927836086473326636) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772246187) (lf 118761349439570) (lf 15772246187) (lf 15772246187)) (node (lf 3391789) (lf 1044936275599523896) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630814725) (lf 3178857) (lf 1099005860212703300) (lf 4630814725)) (node (lf 11142112669538808283150) (lf 98960341893144) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102158438020456222074355730) (lf 981894675970031688) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1117027414004498612) (lf 909801897694150664) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5301723147) (lf 131954482479128) (lf 5301723147) (lf 5301723147)) (node (lf 134702322573461) (lf 9298059818845317169180) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510321749) (lf 105013293449236) (lf 6510321749) (lf 6510321749)) (node (lf 68727732084845) (lf 81371108966420) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10330428900450345598984) (lf 927848738104918074) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738222026805) (lf 15033172032) (lf 35738222026805) (lf 35738222026805)) (node (lf 7449944167) (lf 1098983324787834936) (lf 7449944167) (lf 7449944167)) (node (lf 3293443) (lf 972888581327110182) (lf 3293443) (lf 3293443))) (node (node (lf 319523) (lf 15033171984) (lf 319523) (lf 319523)) (node (lf 7896134315035445444742) (lf 8265069182209072152622) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449731119) (lf 12818677852) (lf 7449731119) (lf 7449731119)) (node (lf 3440955) (lf 9002902921859335503928) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355786375) (lf 3309941) (lf 111057922916426) (lf 13355786375)) (node (lf 1966254) (lf 5637668888) (lf 1966254) (lf 1966254)) (node (lf 64327135043605) (lf 105013293342740) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 1098953083654602760) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 12483584058) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 131952938975276) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827035) (lf 1044925280483532836) (lf 1827035) (lf 1827035)) (node (lf 17181942010) (lf 9002812838871671652388) (lf 17181942010) (lf 17181942010))) (node (node (lf 8043618171440365453450) (lf 1008916280780783688) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33538661785629) (lf 138552290541646) (lf 33538661785629) (lf 33538661785629)) (node (lf 1908841) (lf 122609103093828) (lf 1908841) (lf 1908841)) (node (lf 3277077) (lf 8560181056392919564330) (lf 3277077) (lf 3277077))) (node (node (lf 1026915284114751620) (lf 1135009369000722448) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906121) (lf 900818887158333492) (lf 128107668906121) (lf 128107668906121)) (node (lf 1657395039200723052) (lf 666607517815701512) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3227973) (lf 1098979471933669432) (lf 3227973) (lf 3227973)))) (node (node (node (lf 109960357789828) (lf 3383707) (lf 134148204101724) (lf 109960357789828)) (node (lf 6863008549520194945170) (lf 113260167282716) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 136904298930391) (lf 105012487815176) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303956283609) (lf 7748461254658811691028) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 46730922074131) (lf 15033172035) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737953558581) (lf 109963242962996) (lf 35737953558581) (lf 35737953558581)) (node (lf 942187) (lf 93464864260138) (lf 942187) (lf 942187)) (node (lf 2105535) (lf 945846087204765732) (lf 2105535) (lf 2105535))) (node (node (lf 221207) (lf 1008923977362178134) (lf 221207) (lf 221207)) (node (lf 11806208975238779568160) (lf 138553498501216) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136905372803273) (lf 118760544133190) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522847) (lf 909824986230325298) (lf 3522847) (lf 3522847))) (node (node (lf 1035927981061849222) (lf 810733698323546136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7315480645) (lf 1008906378532094006) (lf 7315480645) (lf 7315480645)) (node (lf 111830139851395719213236274) (lf 765686709618032648) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3490127) (lf 1098993765584617532) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 155653) (lf 3342675) (lf 127550328897596) (lf 155653)) (node (lf 90068884478223274941366282) (lf 1116978477548142616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 963870381587464246) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 828737102253850632) (lf 16577880275) (lf 16577880275))) (node (node (lf 1138699) (lf 107212852920336) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 136349911810076) (lf 1482805) (lf 1482805)) (node (lf 136354476007638) (lf 105012488011784) (lf 136354476007638) (lf 136354476007638)) (node (lf 141303956185273) (lf 81368424349716) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46732801187861) (lf 16912769148) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136281) (lf 123157382692916) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876163) (lf 1044940128319766570) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 1098968476817063972) (lf 2023615) (lf 2023615))) (node (node (lf 86441664369572614215221262) (lf 1117012567442522202) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 581699) (lf 6862999537914772619308) (lf 581699) (lf 581699)) (node (lf 1117024664621465800) (lf 108858899685446) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3309861) (lf 909824988512075826) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3440993) (lf 115454895603780) (lf 1335435)) (node (lf 59926403964965) (lf 810742494416699416) (lf 59926403964965) (lf 59926403964965)) (node (lf 16107962568) (lf 131948912214080) (lf 16107962568) (lf 16107962568)) (node (lf 112434676543674628493180980) (lf 945830694041976840) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10470113412) (lf 1597464) (lf 10470113412) (lf 10470113412)) (node (lf 64325255864341) (lf 819740899725983772) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956382669815962) (lf 81370236354580) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 909808494763917332) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159251) (lf 878304193998700596) (lf 12282159251) (lf 12282159251)) (node (lf 33539064422427) (lf 113262180548666) (lf 33539064422427) (lf 33539064422427)) (node (lf 7852630117) (lf 105015709040696) (lf 7852630117) (lf 7852630117)) (node (lf 17249050849) (lf 765703200144965670) (lf 17249050849) (lf 17249050849))) (node (node (lf 4362346525) (lf 810733698323546128) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768159698950) (lf 900814489111822380) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584194661) (lf 115461539594322) (lf 7584194661) (lf 7584194661)) (node (lf 3195187) (lf 945857082321043512) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1351813) (lf 3244397) (lf 1044943972181180486) (lf 1351813)) (node (lf 16040452267) (lf 1135006070465789976) (lf 16040452267) (lf 16040452267)) (node (lf 1089990970752647314) (lf 981897974504915022) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147447) (lf 8560235080896750436360) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222791) (lf 927848736091652124) (lf 11745222791) (lf 11745222791)) (node (lf 828761849185206420) (lf 1134992876326518812) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 68725987057693) (lf 860288694903832612) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366077) (lf 747687702660694052) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107389979) (lf 1080971125435793466) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504349) (lf 13422461000) (lf 33539064504349) (lf 33539064504349)) (node (lf 6912794663) (lf 115455096930364) (lf 6912794663) (lf 6912794663)) (node (lf 3211529) (lf 93463052255274) (lf 3211529) (lf 3211529))) (node (node (lf 1400995) (lf 94562295316496) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 819754093865517108) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194287) (lf 127556167499880) (lf 16175194287) (lf 16175194287)) (node (lf 3326269) (lf 8560235107285029503032) (lf 3326269) (lf 3326269)))) (node (node (node (lf 13356032135) (lf 3424633) (lf 1044950569250947154) (lf 13356032135)) (node (lf 63225878437907) (lf 963880277192015896) (lf 63225878437907) (lf 63225878437907)) (node (lf 135804250415315) (lf 134153237332063) (lf 135804250415315) (lf 135804250415315)) (node (lf 13872528070710259515496) (lf 7748371182666264117268) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10403094675) (lf 1597504) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 102266258800686) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585320401457348640) (lf 91265841004582) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1056879) (lf 972878685588095012) (lf 1056879) (lf 1056879))) (node (node (lf 10478164982626875818004) (lf 981897981551394894) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 95509714830349899919687724) (lf 16643981396) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 13282196226605860044900) (lf 12818546756) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490073) (lf 1044953872215113770) (lf 3490073) (lf 3490073))) (node (node (lf 56628540203047) (lf 109956800512016) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107521035) (lf 9298086853637220974644) (lf 6107521035) (lf 6107521035)) (node (lf 1974511) (lf 738665110243147784) (lf 1974511) (lf 1974511)) (node (lf 3211591) (lf 6174572604) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155659) (lf 3490135) (lf 134148204101692) (lf 155659)) (node (lf 129204361732267) (lf 12214255640) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714443) (lf 102260219052090) (lf 16040714443) (lf 16040714443)) (node (lf 16309182643) (lf 972878683709046792) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033517067) (lf 107214597963792) (lf 5033517067) (lf 5033517067)) (node (lf 64325255864371) (lf 774704902110019612) (lf 64325255864371) (lf 64325255864371)) (node (lf 67626072694859) (lf 105012488142856) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445854497302812360888) (lf 1098959680723976212) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 99516339626131) (lf 927836092177694764) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524816023577) (lf 102266795671606) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892547) (lf 105015306387506) (lf 1892547) (lf 1892547)) (node (lf 8658067577) (lf 909817290856939556) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564833) (lf 1117024662070427760) (lf 1564833) (lf 1564833)) (node (lf 1663171) (lf 7896017206044386557996) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 111057050501194) (lf 7315742795) (lf 7315742795)) (node (lf 3309863) (lf 1098997068280528946) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 127557845188676) (lf 7158066364012550996100)) (node (lf 1417387) (lf 1008900880973791256) (lf 1417387) (lf 1417387)) (node (lf 50033483997203) (lf 1117015860944044096) (lf 50033483997203) (lf 50033483997203)) (node (lf 139104933028069) (lf 1098953083654275080) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11544002692) (lf 13086752792) (lf 11544002692) (lf 11544002692)) (node (lf 64324987297813) (lf 837755298235498524) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332555816989) (lf 945860935041040404) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315739) (lf 8560235087493820203028) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429905047) (lf 927841589735833654) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109979) (lf 136351925076026) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852564517) (lf 909828286174543928) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 972878685722312742) (lf 3162371) (lf 3162371))) (node (node (lf 6509830169) (lf 12080021520) (lf 6509830169) (lf 6509830169)) (node (lf 127008023060679) (lf 9150512896649229615148) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389500973) (lf 14496292956) (lf 8389500973) (lf 8389500973)) (node (lf 3326259) (lf 101162318069816) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1543577607) (lf 3457393) (lf 9003056051943247773766) (lf 1543577607)) (node (lf 131403384971431) (lf 963870381587218456) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995624981) (lf 1135024762163740756) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130791) (lf 118756383490056) (lf 16712130791) (lf 16712130791))) (node (node (lf 1224996691971784712) (lf 13087637548) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1098977826827436180) (lf 98967589650476) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8389369885) (lf 909832139095752740) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658419772) (lf 972870989006585892) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550643867) (lf 119859854393408) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860061) (lf 131954818023496) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257831) (lf 127556167467068) (lf 15638257831) (lf 15638257831)) (node (lf 3375377) (lf 891806189405896746) (lf 3375377) (lf 3375377))) (node (node (lf 10773348927599370608674) (lf 1008901980485435408) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14564270279) (lf 7379535397975390371892) (lf 14564270279) (lf 14564270279)) (node (lf 16040911023) (lf 134148204101727) (lf 16040911023) (lf 16040911023)) (node (lf 3440961) (lf 1044953873154637880) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40133852209159) (lf 3187075) (lf 127557845188700) (lf 40133852209159)) (node (lf 92487031319405306755432466) (lf 1117024657037197336) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804116066455) (lf 738665112055087112) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710125199416) (lf 6789203541226405904404) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14161207443) (lf 1335380) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 11677630510) (lf 135801968320663) (lf 135801968320663)) (node (lf 17248821465) (lf 1044926379995160614) (lf 17248821465) (lf 17248821465)) (node (lf 974959) (lf 90164517371940) (lf 974959) (lf 974959))) (node (node (lf 10537361557) (lf 1117005968225271886) (lf 10537361557) (lf 10537361557)) (node (lf 532543) (lf 138552827412566) (lf 532543) (lf 532543)) (node (lf 13282196226605860028488) (lf 127550328922180) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3391773) (lf 1098971775352143914) (lf 3391773) (lf 3391773))) (node (node (lf 100617059360903) (lf 136347495596048) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416439435) (lf 1080962874132299828) (lf 120410416439435) (lf 120410416439435)) (node (lf 2105585) (lf 738665112927502344) (lf 2105585) (lf 2105585)) (node (lf 3162443) (lf 118760543928380) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 108857825738820) (lf 1138821)) (node (lf 129205167055019) (lf 13825064984) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092016033906830) (lf 1008908577555513402) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329415253) (lf 9002839845076273135624) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1400971) (lf 113262784528400) (lf 1400971) (lf 1400971)) (node (lf 29140480991253) (lf 6862999529118679597084) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357895706) (lf 747678908379611156) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854496202495295672) (lf 118757188468756) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 98966516703378) (lf 1135014320024813612) (lf 98966516703378) (lf 98966516703378)) (node (lf 136351858475188) (lf 12214501430) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925283) (lf 118760075051058) (lf 1925283) (lf 1925283)) (node (lf 8658034801) (lf 9002956954059747770404) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826971) (lf 94560952975376) (lf 1826971) (lf 1826971)) (node (lf 5704818693) (lf 837764092986343468) (lf 5704818693) (lf 5704818693)) (node (lf 16040943787) (lf 111057922941002) (lf 16040943787) (lf 16040943787)) (node (lf 3260715) (lf 909828284765143096) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630585349) (lf 3260771) (lf 7248511044) (lf 4630585349)) (node (lf 25841409253391) (lf 927837185984806936) (lf 25841409253391) (lf 25841409253391)) (node (lf 102157552558725185994768402) (lf 1135043453861691456) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135043461982863588) (lf 891787499184635912) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3154255887) (lf 117660831105048) (lf 3154255887) (lf 3154255887)) (node (lf 134702591025331) (lf 1008892084880932892) (lf 134702591025331) (lf 134702591025331)) (node (lf 8389369947) (lf 81370236551188) (lf 8389369947) (lf 8389369947)) (node (lf 16846119099) (lf 118757188796436) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330320810210796666888) (lf 1080971125167358006) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1126004372998078618) (lf 688192) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443547813) (lf 1044940129259290680) (lf 16443547813) (lf 16443547813)) (node (lf 3252619) (lf 91266713354278) (lf 3252619) (lf 3252619))) (node (node (lf 15100813469) (lf 13422362640) (lf 15100813469) (lf 15100813469)) (node (lf 127007486173319) (lf 9298276000423524368428) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584211047) (lf 14496399455) (lf 7584211047) (lf 7584211047)) (node (lf 3277113) (lf 891813887463702584) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9597689991) (lf 3424627) (lf 118760812675146) (lf 9597689991)) (node (lf 16107552940) (lf 102258876825624) (lf 16107552940) (lf 16107552940)) (node (lf 64327672045637) (lf 9298167939321234718810) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880247) (lf 1098953083654471688) (lf 16577880247) (lf 16577880247))) (node (node (lf 149535729000456) (lf 13087703092) (lf 149535729000456) (lf 149535729000456)) (node (lf 31339772796951) (lf 109962706092076) (lf 31339772796951) (lf 31339772796951)) (node (lf 778327) (lf 105014367060004) (lf 778327) (lf 778327)) (node (lf 140754468946164) (lf 801730898189238308) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12550627467) (lf 109962102210632) (lf 12550627467) (lf 12550627467)) (node (lf 35738221912093) (lf 123159127523406) (lf 35738221912093) (lf 35738221912093)) (node (lf 16577781927) (lf 108858027065412) (lf 16577781927) (lf 16577781927)) (node (lf 3522833) (lf 1044928579018194986) (lf 3522833) (lf 3522833))) (node (node (lf 125906229502117) (lf 100059853537296) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638143177) (lf 98961684168756) (lf 15638143177) (lf 15638143177)) (node (lf 62129856946281) (lf 7305577260705321746440) (lf 62129856946281) (lf 62129856946281)) (node (lf 3547567) (lf 101162318266424) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205138888510980100) (lf 3506557) (lf 1099005866923688040) (lf 9740205138888510980100)) (node (lf 102816485367955) (lf 102265050841116) (lf 102816485367955) (lf 102816485367955)) (node (lf 9076798002144061472918) (lf 801715506838388744) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775456441) (lf 828743699323617300) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7748434236364146507923) (lf 14631067738) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 100067638165556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876645) (lf 105014769451050) (lf 876645) (lf 876645)) (node (lf 2105595) (lf 1098968476816998436) (lf 2105595) (lf 2105595))) (node (node (lf 270359) (lf 131954482479188) (lf 270359) (lf 270359)) (node (lf 1564859) (lf 138553095848026) (lf 1564859) (lf 1564859)) (node (lf 136905372803301) (lf 134153237332036) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359007) (lf 118759201669170) (lf 3359007) (lf 3359007))) (node (node (lf 819750800901554310) (lf 1135030259721961488) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1053962173196812426) (lf 9298239976024551850036) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7986896947) (lf 7305676339897124077576) (lf 7986896947) (lf 7986896947)) (node (lf 3391821) (lf 111056849027132) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138823) (lf 3342685) (lf 111056849027140) (lf 1138823)) (node (lf 8633913990596238000266) (lf 15033171992) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16175079625) (lf 1135017065582231616) (lf 16175079625) (lf 16175079625)) (node (lf 68727329169461) (lf 74772965195784) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13624500363) (lf 131952334995472) (lf 13624500363) (lf 13624500363)) (node (lf 33538930286613) (lf 8264952078723155656732) (lf 33538930286613) (lf 33538930286613)) (node (lf 1126021967331868874) (lf 801722103908155412) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8255332443) (lf 1098959680724041748) (lf 8255332443) (lf 8255332443))) (node (node (lf 1237015) (lf 963877534318641198) (lf 1237015) (lf 1237015)) (node (lf 16644513972) (lf 136351656640566) (lf 16644513972) (lf 16644513972)) (node (lf 7315726437) (lf 1044940128856637490) (lf 7315726437) (lf 7315726437)) (node (lf 8657969217) (lf 90167201988644) (lf 8657969217) (lf 8657969217))) (node (node (lf 8191210140627507527822) (lf 5637341200) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821735768226848834) (lf 94563637657644) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1126030764498567338) (lf 115461539463250) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3359023) (lf 101162318004280) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1122437) (lf 3211625) (lf 134148204101700) (lf 1122437)) (node (lf 11142328850567594852366) (lf 98961684070424) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120410953375891) (lf 1008916274136907848) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135041812513980596) (lf 8560199052099731406856) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5301723143) (lf 136352529055768) (lf 5301723143) (lf 5301723143)) (node (lf 101716973625493) (lf 981870486714220572) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725987057749) (lf 81371108990996) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727732019261) (lf 1098959680724238356) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10330428900450345582600) (lf 963877535123947578) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 35738222026797) (lf 16107044928) (lf 35738222026797) (lf 35738222026797)) (node (lf 7986815079) (lf 12818350140) (lf 7986815079) (lf 7986815079)) (node (lf 3318163) (lf 118758396624934) (lf 3318163) (lf 3318163))) (node (node (lf 352291) (lf 16107044880) (lf 352291) (lf 352291)) (node (lf 8486430125394151096454) (lf 9150512897748741242926) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110620845065368920025317422) (lf 7248535644) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3506491) (lf 909828285973217336) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208351879) (lf 3342709) (lf 1098989367538188362) (lf 11208351879)) (node (lf 1966252) (lf 123151745286168) (lf 1966252) (lf 1966252)) (node (lf 1761367) (lf 105014769737770) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 6567779561946705330196) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422773267) (lf 13087752250) (lf 3422773267) (lf 3422773267)) (node (lf 93696104730989123407757334) (lf 136350985551916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827031) (lf 105014367191076) (lf 1827031) (lf 1827031)) (node (lf 16980590836) (lf 828752495416639524) (lf 16980590836) (lf 16980590836))) (node (node (lf 1286173) (lf 1080973874818842696) (lf 1286173) (lf 1286173)) (node (lf 68723570810925) (lf 14362001492) (lf 68723570810925) (lf 68723570810925)) (node (lf 66528037642343) (lf 115461539381316) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293461) (lf 891806191956049962) (lf 3293461) (lf 3293461))) (node (node (lf 1026919682161262724) (lf 5637668880) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1044953874296258696) (lf 8265042163909842763828) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1657395039200723048) (lf 8559955857719852957704) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3260741) (lf 108856349327420) (lf 3260741) (lf 3260741)))) (node (node (node (lf 109960357789828) (lf 3408255) (lf 1099005860212736104) (lf 109960357789828)) (node (lf 8929061901273753084066) (lf 10469670940) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 136903762043081) (lf 74773166587912) (lf 136903762043081) (lf 136903762043081)) (node (lf 141303956283577) (lf 828743701471100948) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 29139004497941) (lf 15033983072) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813337) (lf 113261777895476) (lf 31339772813337) (lf 31339772813337)) (node (lf 106994141370981130044981282) (lf 945860936517435434) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056439) (lf 118758262210596) (lf 2056439) (lf 2056439))) (node (node (lf 221199) (lf 1080981571400237142) (lf 221199) (lf 221199)) (node (lf 96718788228421268288241696) (lf 136355548954736) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9150666052579048063176) (lf 108864469696582) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178789) (lf 97862709444658) (lf 3178789) (lf 3178789))) (node (node (lf 8486322024707295297670) (lf 819740897712504856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315628107) (lf 1080963973643763766) (lf 7315628107) (lf 7315628107)) (node (lf 16577896691) (lf 8560054936911655288840) (lf 16577896691) (lf 16577896691)) (node (lf 3162451) (lf 14496268348) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 7248511036) (lf 286725)) (node (lf 90068884532266470469812234) (lf 11543085080) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12322920488879339945998) (lf 9150593966940080570422) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880243) (lf 828737102790721544) (lf 16577880243) (lf 16577880243))) (node (node (lf 2885804043) (lf 1335312) (lf 2885804043) (lf 2885804043)) (node (lf 33538930286643) (lf 138548935098396) (lf 33538930286643) (lf 33538930286643)) (node (lf 136354006221000) (lf 74773166784520) (lf 136354006221000) (lf 136354006221000)) (node (lf 141303956054201) (lf 118757188403220) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 83417800140907063963435012) (lf 16913031292) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737953542169) (lf 131953475846196) (lf 35737953542169) (lf 35737953542169)) (node (lf 1876131) (lf 105014769844266) (lf 1876131) (lf 1876131)) (node (lf 1958079) (lf 891802892347424804) (lf 1958079) (lf 1958079))) (node (node (lf 1319067) (lf 1135026965952036954) (lf 1319067) (lf 1319067)) (node (lf 614467) (lf 810742495222071340) (lf 614467) (lf 614467)) (node (lf 1117024664621449416) (lf 1098987173548294214) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3326245) (lf 9002956961756329164850) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597579) (lf 3473761) (lf 1044950569250865220) (lf 1597579)) (node (lf 59927477723179) (lf 837764092583575576) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728595) (lf 136347495596096) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 118756383162376) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11543855236) (lf 107214061027352) (lf 11543855236) (lf 11543855236)) (node (lf 33538661720085) (lf 9150404801462079504412) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332555817045) (lf 891817739512496148) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599019) (lf 909808495837659156) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642899) (lf 878304194132918326) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 12482936890) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693637) (lf 101161445654584) (lf 7315693637) (lf 7315693637)) (node (lf 17249018097) (lf 765703203366191142) (lf 17249018097) (lf 17249018097))) (node (node (lf 6509830173) (lf 85766202163216) (lf 6509830173) (lf 6509830173)) (node (lf 118211393167559) (lf 8265042159511796252716) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389533805) (lf 115455969452114) (lf 8389533805) (lf 8389533805)) (node (lf 3227955) (lf 118759604387896) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11074183301) (lf 3211631) (lf 108858899660870) (lf 11074183301)) (node (lf 11745419407) (lf 100059853537304) (lf 11745419407) (lf 11745419407)) (node (lf 8929206034056095482002) (lf 1008919572671791182) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986798647) (lf 9002956938666584981512) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892706439) (lf 981891931620196380) (lf 13892706439) (lf 13892706439)) (node (lf 1098979476296319140) (lf 8265123215508996046876) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8389369941) (lf 105014366863396) (lf 8389369941) (lf 8389369941)) (node (lf 68727329235005) (lf 747687705345048612) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85232590957988797898440714) (lf 1116999922454822970) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570860085) (lf 117661166649416) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040927463) (lf 14497079356) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 118758664798250) (lf 3293449) (lf 3293449))) (node (node (lf 1466531) (lf 1008900880973791248) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 9150404814656219037748) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943823) (lf 127550597431391) (lf 16040943823) (lf 16040943823)) (node (lf 3350935) (lf 945857084065988664) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 115455969427538) (lf 7305658333200028598407)) (node (lf 92484965266054652776169490) (lf 123151745450008) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 119311441748119) (lf 860268901815189512) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872528070710259515448) (lf 972867689397911572) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12013707411) (lf 13423370312) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 11677466670) (lf 135802102669479) (lf 135802102669479)) (node (lf 12987084341976450695200) (lf 118758396649510) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056863) (lf 828752497564123172) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736280084) (lf 1008919579315667022) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 95509714816837451367415836) (lf 16912449620) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 13282160193960349040712) (lf 6376095812) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522841) (lf 118758665191466) (lf 3522841) (lf 3522841))) (node (node (lf 10846928735012479320070) (lf 1008919572671741968) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7181262859) (lf 963869282075836468) (lf 7181262859) (lf 7181262859)) (node (lf 17248952553) (lf 7305649318299359805448) (lf 17248952553) (lf 17248952553)) (node (lf 3260743) (lf 127550328700988) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548875) (lf 3359067) (lf 909835981346619460) (lf 548875)) (node (lf 102815948431499) (lf 12482723864) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893197967) (lf 1135009369000771642) (lf 13893197967) (lf 13893197967)) (node (lf 9224480056519836713138) (lf 828737104401334280) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9814001136677396004875) (lf 107214866432016) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 33538661834789) (lf 9297933718055750565916) (lf 33538661834789) (lf 33538661834789)) (node (lf 50033349713947) (lf 74774039224328) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445854497302812229816) (lf 891794094777991188) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 99516339626117) (lf 963877534184423468) (lf 99516339626117) (lf 99516339626117)) (node (lf 11511308765289750364184) (lf 12214337590) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1892515) (lf 97862910771250) (lf 1892515) (lf 1892515)) (node (lf 8658067569) (lf 909817291930681380) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269911) (lf 1135039058432458864) (lf 1269911) (lf 1269911)) (node (lf 1728707) (lf 8043591158634331406380) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 122609103241290) (lf 7315742763) (lf 7315742763)) (node (lf 3162411) (lf 97863783383090) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3162467) (lf 14496399428) (lf 1089541)) (node (lf 11611234469) (lf 1116987273641295896) (lf 11611234469) (lf 11611234469)) (node (lf 63227623530515) (lf 1135030259721961536) (lf 63227623530515) (lf 63227623530515)) (node (lf 139104933028021) (lf 7453376393276635529224) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1171471) (lf 109964249595928) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 9297996768450533867548) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241869909) (lf 945837291984273428) (lf 6241869909) (lf 6241869909)) (node (lf 16846315707) (lf 9002956945263654748180) (lf 16846315707) (lf 16846315707))) (node (node (lf 963870385950048390) (lf 927848737836482614) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260044443) (lf 138550948364346) (lf 138001260044443) (lf 138001260044443)) (node (lf 6778560549) (lf 118760075100216) (lf 6778560549) (lf 6778560549)) (node (lf 3187075) (lf 828753597075750950) (lf 3187075) (lf 3187075))) (node (node (lf 4362346513) (lf 12214255632) (lf 4362346513) (lf 4362346513)) (node (lf 118210990497927) (lf 1008900880974118956) (lf 118210990497927) (lf 118210990497927)) (node (lf 110016824881924623630630956) (lf 127557845901416) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3424565) (lf 1098979471933341752) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 972892981789605962) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 1008906378532012056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158341) (lf 1135026961187029076) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130775) (lf 1098997065461956616) (lf 16712130775) (lf 16712130775))) (node (node (lf 149534722342920) (lf 11678277678) (lf 149534722342920) (lf 149534722342920)) (node (lf 1098979476296204436) (lf 100067101294636) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 105181121531399715726983196) (lf 945846088077295652) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 114852675792889672658288700) (lf 765702102780821540) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698127515) (lf 131952334995520) (lf 14698127515) (lf 14698127515)) (node (lf 35738221977645) (lf 136352864600136) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040911047) (lf 12818677820) (lf 16040911047) (lf 16040911047)) (node (lf 3440913) (lf 945849385739649066) (lf 3440913) (lf 3440913))) (node (node (lf 10773348923200854310916) (lf 837768490630152208) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15638012103) (lf 837768492375031860) (lf 15638012103) (lf 15638012103)) (node (lf 16040714415) (lf 6051198663690790535176) (lf 16040714415) (lf 16040714415)) (node (lf 3473729) (lf 118759604715576) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13745036271621) (lf 3219847) (lf 14496399452) (lf 13745036271621)) (node (lf 102816619602099) (lf 94568469331996) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798002144061571270) (lf 747672311309844488) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775554793) (lf 801722101559345172) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013756563) (lf 1597524) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 123156980039726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272225) (lf 105014501408806) (lf 15101272225) (lf 15101272225)) (node (lf 974943) (lf 118758262145060) (lf 974943) (lf 974943))) (node (node (lf 10805813397) (lf 1135020366734786638) (lf 10805813397) (lf 10805813397)) (node (lf 516155) (lf 123159932829786) (lf 516155) (lf 516155)) (node (lf 136905372803303) (lf 12818677828) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473693) (lf 1044928579286925354) (lf 3473693) (lf 3473693))) (node (node (lf 127005875364007) (lf 138546787287056) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173398212802) (lf 1135006070466052148) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1990771) (lf 6789167505832317108232) (lf 1990771) (lf 1990771)) (node (lf 3260747) (lf 1044943972181000252) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 108858899480644) (lf 1204357)) (node (lf 129204361715851) (lf 688152) (lf 129204361715851) (lf 129204361715851)) (node (lf 15101190345) (lf 1116994970223018042) (lf 15101190345) (lf 15101190345)) (node (lf 68727597867093) (lf 74771354583048) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1663115) (lf 117660831105040) (lf 1663115) (lf 1663115)) (node (lf 64324987412517) (lf 810733699129049116) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003407855819) (lf 860280997248581652) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 81370035027988) (lf 2056315) (lf 2056315))) (node (node (lf 98966046916740) (lf 878301994572759086) (lf 98966046916740) (lf 98966046916740)) (node (lf 136351858475188) (lf 117659958689846) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990851) (lf 118759201955890) (lf 1990851) (lf 1990851)) (node (lf 8658034785) (lf 118758262407204) (lf 8658034785) (lf 8658034785))) (node (node (lf 1237135) (lf 98959536357392) (lf 1237135) (lf 1237135)) (node (lf 97926681115941660810297348) (lf 9297996777246626889772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846250187) (lf 122609103372362) (lf 16846250187) (lf 16846250187)) (node (lf 3309867) (lf 118759604322360) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 134148203970628) (lf 2483200005)) (node (lf 61026049810471) (lf 819754091852234776) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438002440724053245970) (lf 927851480038883400) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9298276040563618513076) (lf 891787500258377736) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5301739535) (lf 119859854393368) (lf 5301739535) (lf 5301739535)) (node (lf 99517816152213) (lf 1116978477548437532) (lf 99517816152213) (lf 99517816152213)) (node (lf 6241869853) (lf 1044940126843371540) (lf 6241869853) (lf 6241869853)) (node (lf 9298289549712696230074) (lf 1098997066267262996) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330428900450345598996) (lf 1116999922186387510) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1126004372998013082) (lf 14362001472) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 134155989721252) (lf 1044936275599810616) (lf 134155989721252) (lf 134155989721252)) (node (lf 3260675) (lf 118758396428326) (lf 3260675) (lf 3260675))) (node (node (lf 15033704604) (lf 688144) (lf 15033704604) (lf 15033704604)) (node (lf 127008023044231) (lf 927837185984954414) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584211023) (lf 134154915668084) (lf 7584211023) (lf 7584211023)) (node (lf 3359035) (lf 8560181064089500958776) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134560903) (lf 3178869) (lf 1098997069891141706) (lf 10134560903)) (node (lf 16107552940) (lf 102260219002904) (lf 16107552940) (lf 16107552940)) (node (lf 51132995510293) (lf 9150666047623862812768) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781975) (lf 1044909887589253128) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 12215148598) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 11543412780) (lf 30239992635415) (lf 30239992635415)) (node (lf 778319) (lf 90166329573412) (lf 778319) (lf 778319)) (node (lf 140754468946164) (lf 972875387053162532) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14698111115) (lf 963880284506996808) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311917) (lf 131955220676686) (lf 68723839311917) (lf 68723839311917)) (node (lf 15503777959) (lf 111063492804676) (lf 15503777959) (lf 15503777959)) (node (lf 3522835) (lf 93465736675370) (lf 3522835) (lf 3522835))) (node (node (lf 810742502000967812) (lf 1116992771199516688) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14564270217) (lf 1116991671687970868) (lf 14564270217) (lf 14564270217)) (node (lf 13577380161132323242088) (lf 7748299118475156291592) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3178821) (lf 1098979471933538360) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205143286557491204) (lf 3539325) (lf 134154915053676) (lf 9740205143286557491204)) (node (lf 133603213615283) (lf 10469507100) (lf 133603213615283) (lf 133603213615283)) (node (lf 9076798001593970114710) (lf 860288693024784392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775325369) (lf 828743699860488212) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1220629) (lf 14631329882) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 102266661453876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942181) (lf 93464864194602) (lf 942181) (lf 942181)) (node (lf 2105591) (lf 891802890871013412) (lf 2105591) (lf 2105591))) (node (node (lf 270351) (lf 138551552344148) (lf 270351) (lf 270351)) (node (lf 1564855) (lf 131956428636256) (lf 1564855) (lf 1564855)) (node (lf 132506789388489) (lf 134148203995204) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473695) (lf 97862709379122) (lf 3473695) (lf 3473695))) (node (node (lf 1035927981531652258) (lf 10469212184) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634058124478159274122) (lf 837769590544482358) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255332403) (lf 7453250292487068925960) (lf 8255332403) (lf 8255332403)) (node (lf 3359055) (lf 111057922768956) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1044946171204288580) (lf 1204359)) (node (lf 8633913991695749628042) (lf 16107044888) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15034073288) (lf 1117005965339246656) (lf 15034073288) (lf 15034073288)) (node (lf 112434676557187077582389332) (lf 1044909887320457224) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11611119755) (lf 131954482479120) (lf 11611119755) (lf 11611119755)) (node (lf 64325524332597) (lf 8855247889082935050268) (lf 64325524332597) (lf 64325524332597)) (node (lf 999919527894007962) (lf 860288693830090772) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8255332411) (lf 891794096254402580) (lf 8255332411) (lf 8255332411))) (node (node (lf 3691192343) (lf 981891932828155950) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 138550679928886) (lf 1531963) (lf 1531963)) (node (lf 7852597349) (lf 1044932977064927282) (lf 7852597349) (lf 7852597349)) (node (lf 8657838145) (lf 1098968476817260580) (lf 8657838145) (lf 8657838145))) (node (node (lf 1318945) (lf 123151744958480) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 1008900880973955116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68727060930667) (lf 115455097012306) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457327) (lf 1098979471933276216) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 118760544108614) (lf 10000343173)) (node (lf 11142328850567594819598) (lf 1008905279020367896) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089990970954113218) (lf 1135017065582329928) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982748852) (lf 909801898767892488) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5301985295) (lf 10940022812) (lf 5301985295) (lf 5301985295)) (node (lf 134702591025317) (lf 1008892084881096732) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332555767837) (lf 1098983322371915796) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889558125) (lf 1098959680724369428) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3959660571) (lf 981891933633462330) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 16643981376) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274567) (lf 6375899196) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 828755793951522858) (lf 3326211) (lf 3326211))) (node (node (lf 417827) (lf 16643981328) (lf 417827) (lf 417827)) (node (lf 8486466154191170060422) (lf 9150593962542034059310) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194347) (lf 14966161500) (lf 16175194347) (lf 16175194347)) (node (lf 3178813) (lf 8560199078488010473528) (lf 3178813) (lf 3178813)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 118761349414994) (lf 13355835527)) (node (lf 1466419) (lf 131948912050200) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 12818571332) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2039929) (lf 6789140490831622602772) (lf 2039929) (lf 2039929))) (node (node (lf 5570453523) (lf 524323) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957927) (lf 138550008840236) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827023) (lf 90167202013220) (lf 1827023) (lf 1827023)) (node (lf 17181942004) (lf 828752495953510436) (lf 17181942004) (lf 17181942004))) (node (node (lf 33537051025429) (lf 113262784577614) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570810909) (lf 14630469716) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528037642341) (lf 115455096930372) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326229) (lf 909820590465564714) (lf 3326229) (lf 3326229))) (node (node (lf 8412526040113556504708) (lf 123151745286160) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 8855337974269622157364) (lf 1663051) (lf 1663051)) (node (lf 1657395039200706664) (lf 6272631650169745866760) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3293509) (lf 111055641018428) (lf 3293509) (lf 3293509)))) (node (node (node (lf 109960357789828) (lf 3441023) (lf 109960357789828) (lf 109960357789828)) (node (lf 8929043885775664726162) (lf 119857237147676) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 136904298930377) (lf 945860934235734024) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641238745) (lf 8560117993903508357140) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 46731190542357) (lf 16107724912) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136309) (lf 12080283700) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892581) (lf 945849386612178986) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 90166128050212) (lf 2056431) (lf 2056431))) (node (node (lf 188431) (lf 1135024766928781398) (lf 188431) (lf 188431)) (node (lf 11806492703664705601568) (lf 138554572243056) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1117024664621465828) (lf 108858027245638) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3195173) (lf 97863783186482) (lf 3195173) (lf 3195173))) (node (node (lf 1400875) (lf 85766202163224) (lf 1400875) (lf 1400875)) (node (lf 7315628101) (lf 1116992771199598646) (lf 7315628101) (lf 7315628101)) (node (lf 16846332147) (lf 765686710691774472) (lf 16846332147) (lf 16846332147)) (node (lf 3195219) (lf 127557845188668) (lf 3195219) (lf 3195219)))))))
set_option maxRecDepth 524288 in
private def p27873 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x110a8a3c3dd08160f028a2c4d10e3e139c87a8a60866b0dd419a51438082016403c47998f8e1e628a0cb3f06022c7289fc0e9088944f600d802100f144ee01f81132273007c03c4c2789b6137421f4c178aaa1544384426b837e09aa561cac3182e0cfc6135137871e03a422151358d560cd2732d1351cca1124734513588ae114478950e78e46439a899c38f08851d1e40f8746a263070c2a681f6a25f02d411f433786ea0cda896c3750d560cda820c5210ad12f5e2e685c90a312f1e1ee84110781291e523902d0792404a523c3cb078e4102521c3cb0a420e5a51bca47146e290c5e1830d178d290e180830517ad28de5238a43146e0c0c51d512b8dfa1bd434951298e1e1b3a893c1bd011a081a3efc81f0fbd1d7629a86368bd3207c3ae45e38bd2178c38441d7808a075a892c7e10ebf1f1c3af4e559c8639542278e28a247142428586b6a243140428186b697ff155c5ff511f8e021bfc37e81ef05ee065c127511d8e021bfc0f8824ea23702d43a0423d8b720dcc05a823c86ff1c441b681b306ae0dfa88cc71306f913a6268871b09d1002604f800900ba00b286ac5250066435288bc1bd0be60c841349097040544563d18758a22702b439087088f4721b43d142db86e20b6a888c7450fb143b61b690eca21f0e2c02f80c907814436299910b845e43ba884c09707e1441e0a7814b07e11e7643d879ca20b134427481652207208c3b6c8730ed902b635386a50a3102a60548015015907e60e181f8a203025c1f94bff83862ffa87fc59707e60fbc01286ad0a3143f60be80d0a1f71aa436d50f98282125287bc09707e943d63e88829905620a2879c53321e308c4877c045213543b60d98380a1d71a8c0a28326a1d30dd435990e78b7e1c22872c4db06ea1ad438450e38c1a03cc13f50e18bfa1464326863aa1bf0a6422d80d90215437629181d0a1b7151402983a2a1b3073c03a90d78efe1d164378744a1ab06e4869c2a90452074a868c03d0149433e0dc877d0fae20ec0e883970c3615a234ac6ab0e111a4634a86f70d2143364228780a1971cbc3eb50c98d86116431250c7878601ea862c03d014d430e0dc82a90446074a85ec0a302da05bc0ce50b98026029a3edc7db108b217c42250b7855242d63628624a1673b948598fce9f973f2c7e750b384523e5a856c225039d1cf63ef873d0f0a073a7e5cfa707fe3f2a854c0430149428e01e807a8e731ce442c8624a103196c09682f29ddb007400a807a9dab182c35a82809d9f114c06d810a9d8b14b415681d29997196c09684728fcb1e0c3adc8490eb51e4e33786790e111e2e0908643027619ac3c4c765105621a239ac3db0101046e29981d8822b046c00b81148107025405140818106004c04046dd871a1b72399c54d05ca01840fd46df81ca044236ec59b013a0fca31fc6b30665076e04a82410435039607280e303390006037800103b600d40198f0283b700d411881c1005e076c29a903d206a001c7f486c71445079e2b48071a1721e22000c0b500e201bc05b80af216e079c000451b89be173c20a4205844e3b3a0f3c035006600c47318cc7199600bc85a82210c7e08143c887330f161f9485e90b31d8a3bdc1c590ad001305b40b7809f033a038c0f340078dba1bd436f4001800e08840198035216e18fc10287910e661e2c78085eb00120004762854d0b020f5477e41e783860294016816d03cd00062f5803500660002004c221006600d431f82050f261cd43d38eed1e0200c47318cc7199600bc28085050a0e428c8548ed501ce00247628ef9012e0fd4052802d029e079e0b79080801300d4019863f0442079a003d0b7216900060038001001207a477b85390a3542160e382bb210942d601a8033005e42d405350b7846242da004c009000e00042a281e9074243063c687e9903e1fa23f6c6f30bba21e443d884a8fc721b43f6472f8e5e1f8a85fc0e7022d42f600380010a8207a2854c007000a0a4c85450bb8fc642e6436883aa16f284c50a8a070b56106450f478f90da1e3a85ac0971df33be41fe8efe840b001c001858f0409200639c8800a167002400090b18a7e0e8241ec733107942be0748112a15b0294855c023022542a619085f304d91ea639c87a8a14f1ccc3f24ecb83820af40eb463f845a3b2a28dc3cf0b01079e01a80330062001c00180010a06141c28d90a721463b547318eed1e06039c2c786c5040a1e3c3c8872f0e661efc42b878b03ce07a416884f904fe0a0c31f8285063e3b7c310830306c9429e01a80331e014296437878aa14714c478250a18bd6160284fc1c103ad1fc639e87f0a13b1c54333509b8382076a84cc86d0f11425e3d3909590be1e4a0efc1c103bd424e06a9091904e1d464278750a11f049c095802ca11b04a4092802ca1171aa40a784a0a11302d406950878b5a10025ffc06503f529861b6837e94a71c6c26980b5036213a43a0c8270e821d4406840998132090c10f463f8566039c13f46398c7e140c31c4a4794a6298418582ff148d29865298bff05fa2982529c30905f60c1c529508581ce180c13f4e33878a0f2c71941cf8372073a841d0852106421c77a82891ef14216842829f050e0a6c76d5087851a0a8c7695083a1064216842829305523b42842ceeb051e3dca841cedd1ee20a5c7cf508180c2067283fc1b306f9) (ReplayFast.packedGroup 6 0x1c7453051a58da21bac2ed51a38ea61f428d0c1b3233f1c7c530919d8fa220a42754041808207723d0c8290f41466e3a880d2a33314c42c15191908e17728c4c0970155440e0b4910322e1461e35484a290a71f4c4295161a2a213aa8aec7650fa101f6882807ca2a320a442851478fee1d323b7c7510edd450640087dca25f45c436891199072208a88bc0470a660772849c1b1212645c2882c05500ae067287fc73b0ed143f687e8168a1f3424c8cb50e7830a20ca86fc0d10bb61d563aa8852a1bb007403c50d98a56461a867c0b701a5427e020909ea1931c442629170a18703cc30682808233004c00f8118a17b20e436940098086002285bc52b219d42c602190bca1130e348a34a538952294a83fc1c323213b1632191609487069c88248838526445a440c03321b1139e38b84e690ff1494864487d8a5a42da43dc375231121e6269915c90e700d452148718d4e439a437d151120521b61b9912e90cf454c8a0485f86da446242cc4d321f121561c290b0909f00dc762484d8a5a430a424c1b921b920ae1c690fe903f00e486f41db838a076a133c1bf04cd072e0dc81ca87030db41c04203837a080a103c1bd040d08260de820887d30e1c1f44815835e42221cec38507390e8e1c283a285bb0dc416e41eb837607aa0f4c1bb03d108fe1b9823e84770dcc11d41d1837207420e6c1b9039908060de820083a706e40e9426d837e09b2134c1bf04d11f561b6907e86fb0db41be437b86da0dea21bc389086d0e7e1c2839e87430e141d043a5870a0e92219c389086510ee1c4843a886b0e2421a449189a6124224ac4d30929101e26b84068e971f543a540e18faa03823e9c7d50fa51d9e3ea87668eab1f543aa4185905606123b8c82b0ee11fee41587fa8f8f20ac40a475390561d4a3b2c82b0ec900463e380108f8b1f1c3e247878f8e1e1a3a4c7c70e911eb63e387ac8e77207c39d481b903e206a401c81f1005023e427808e908f213c426479f909e1e7a2fdc8670bf51ebe43387ae9017219c405483990e621c2408c87310211fd643987f48f7321cc3dc479b90e61e6a417c87b105d1cfe43d873e901f21ec407480790f6201a3fbc87b0fed1ede43d87b68f6321ec3d841479092051a41bc84910b11f0e42487c28f6b21243da47c190be1f022dec86f0b791dde43687768e5b21b439647fd90da1ff2379c8810de520d643e86f29067220c379483190fe1bca417c8790de517ee42a85fa8b7b211c2de44fd906a13f23bdc83309f91de641884fc8eef20bc27e4775907213f23b4c83709f906163bc81848eaf1ddc0c2474b8ef6061239fc7750309051e3b4814681c31d5c070408f8e96023a008c73f00211cee39d80108e6f1cdc00847318e620042396c72d0021434e0dc852521a50c9e1b7832686530dbc194449389a6124a22fc4d508bd118626a84608813135c2044439871210e28b8c4d109cd138e26884e289cb1344272515b836645c289fc37522b544d61ba913483af0e3c89f41c18382075a8cbc1b109d143b638f90eca24f1644893511d818a4472883c38d220d44261c69108a1ef0e3487b4ed5838e3b52875c36f21d5046e0e0811aa2030e3488050db870a436a31fc3750c7d3b2e0238eca849f0de412741dd838207720ecc1c103b1105626f84148433071410c421b838a086a24ec4db09390fde1c683f687e30e341f843ef871a0fba178c37705e10bd61bb82f485ef0ddc17b443f871e10fa19cc37506710cce1ba833286630dd419841fb838607ea0fbc1c303ed07f60e181fc843b071410e4099838a026213dc1c704f509fe0e3827e888f0e3c2234441871e11020fac1c303e90efe1c583be88ef137423b447589ba11d2239c4dd08e50bbe1bb82ee85e70ddc1794283838e0a0a13ec1c704f90a060e38280843f071410f43c187160f021dec38b07790ee61c583b887770e2c1dd43f3871a0fca1fac38d07e911161c7844488df1374237447189ba11c2278c4d909e1129626d84a48943136c250449f89b6127a251c4db094545ee1c5917a984f0e3c6134ccb89ba332a871c1c721c542061bb90808e67070c399511581b209ac88a810aa32b04dc8c9c8250ec3219c3b0519197fe07ec2a683dca31f12f48af518d80720e5a8c5c10b224a0e5a406c82b10191ece43387b2a313082c19851878c460e5c8c2c7df10b5460e06c914aa30317a442d517f8aaa1534346517d80b201941ee517b80ca155c1e05179838e1aac3528282a2ef0314060802c872f0e0c1cb51758036141484d51738a1a00840fc517189a21c7c27351558e3e12fc07f9155220645928b7d16f08a6113c74a516f9d52116c811516d9662284c1808b10a2d71aa436c4443871e110a8b4c35522cf12fc8af5165834a0cfc09f8166a2c7114c81251618e2e13548ae8429101e204443d887310422024273817508bd1dce3ea8772a2bf06cc8a2515d828a1a8c2148492a2b71aac1994e659cca3bec731844d1dfd13ae26884eaa0db15342c14eb3a05a3acc22b906ca2b317042df8518a2af2094432c86710c9455626881a7097e139a8a9d15314220c0c5065153861a0c145875151914a0c34472514f8a9a15fa8a6c059007e01e2834cebd206e1144834514b870600e40849125072d110e3068442a283450451051498e461b5a7fdce8d1ff611447f5444381e6)) (q (ReplayFast.packedGroup 6 0x3194642d2b51919319695a83ff19090e8e6d78c650746354c66acd831b5e0ffc6be43a3874620366638cdd07fe33523a1c03507f648d21d1c53f079201441c281bf0e020dac0c980330e86317c6b792fb101a1df467c872f19c20e8c6ab845d0b1a1ddc2f785f91aba128c21f52fb90920a3c69e4855806614fc1e483790fc21f643c3883d039e159c11085d304b11d0e019853f079201441c2874310e61f5c3f087d90e5e1d243c3883d10aa01dc03a81cf0ace15a40d480b70e2a16ac2db90de8e8700cc10c874307f648d442481cf051e089467a52358a7e0f24028877d0f0a1dfc3978747107a215403b80750ace06a405b85d524691d0e29f83c900a21d0c39783a308ba36ec22b84491976486c6d24743806614fc1e4805106ee1d0c3be883b00ee21242b482850616197c18b8d3899c30dd41bc92ce843302541ba8379045a0862632c37506d60de46ba8d8718ca33846e5838300760f2c4068d0907f63664967c097259d203629f8051037e163c11281cf0efa1e143bf872f0eee1d1c41e8855074617e42fb85f500ee159c2b485b725261c544068832a5f313fc0fb5249a49215a297bd1fd0acd4bd62c78776a5e714241f951ff8a4647fc42452f1a14e1cc24ccc9990606266a401c8030f0936be1bb83790aae01940fe4d2f9a5e36dc3318daea2630ddc1bc913099d315ec3454ce399d2338a977c07b19df00740524ce999d20ffc67752ed8a624282975c62f09154ba620586dc873b14fc1ce52e785064b9600b80230149306619f835918314b8e02d807aa5c3180431a52df86ea0ddc96ec0f30c1a0a0a96dc8450b5d30c60018005040e425c1364bfd98620c145fe52d986ea0de496652d786f2094a96ac23103b14b4e301827ca5a30cfc5e852cf8b36087a550ca97152a0d0455052cd812a0862965c3c90a7e01441d147e5806e04243f281d0a5930f1429f9040a58f152c1df52c58bf2037c21b52b783a6188c41b8782862b4adc18a52c38be6188a960c379257f17ac12d41d78c02075a95ed09125294aee505830115f14ae61bb8312a56f1bec1bb870506261a3295ac37706f24ace02c81f4a56316e42ed52afa55e2f4c1a08bcca55f0d1c1a98c0aa55b1ec43e446078c16181a368c69b0da105a60d18168a40702fc90152ab80e6389a954c8290f8e45c40b98494a1af01dc86b81d0a54f06b4952c1370ec2209427552a382b21ad425052578e22495a950c7290d1d4a7e3949298a53b468c1c0529b8cb20bda94cc1b509e14a5e0d89228a52b06c427552938242190c22f52918f661eea3b9c4cd0ee54a3e29783968ee70d343b9528da11a00b413882f2a51716dc2ed5283860a4a0a944c305023e191416e5287825a11da942c6430ccd4a0e08f927e81db03c4076819ca503130426184a9159149fe38b9193835a464a894c699096244a293ec1ab06a61c4c183837ca3d71c4c34c84b523d549ee1ba814d033949e60a68336a43b01cc90e52518246494293bc28524b6420a8ddc6a3237549d60a69134a3f3180c31d484b83461c3c8fc4587905e212a2c2c58509fe161a87ec1a30ea61dc487e5273816e43260d187412191487e0a6921ea4e3082c19b5217a42e0342937c1b123ba034a936c03d014549ae02781eaa4d301cc09d526782f60ca2932c6990da1498e37e86550cb644dc2505261824a0bba92fc26121d549761308326a4b7039c13d5259825a11d292bd17122321b3a5dec0b7016a2ef2897c711225d49561c7838d093d494e0a68170a4a3192416d524fa28e034a3b9c13f0d361dcc0b451a58b524692926c04f0a8243fa925c1410925492641e87788287050c19352478d66084419b520186ea4802922c03f220a00b2921c03f2483441403c523fa23245c291ec7610f9a0e0291dc5010a2218ea91cc53503b148de4058824a46b47d420352338a6218ea918c811104548be3e38494a45b29840b4922b8ee21f42914c0b701a1489e2e9825aa44b1a9431d51e1a3c20e5a8fcc5a723f1488e403882109d548862998582a43f082c896414b8292052c016521d823e04ea90dc601226d48660ce82e9049d485e3a887568ff320443fc484b9096176a90ac14d2259484e37b86fd0db54846389835723d1483e392920d8d561b6a8e0c71306824702905c0e9022d48263fb8406a40f194c384520587c2480e2dd8406a4031abc19a86078c0e1c228ffc56923fb20f43bf51fb8d660cda8fcc0b50b72437a8fbc13f067e05a28dac359236947d68a380d0a3e702d406851f18e06093a8f7c71122e1473e1ac91cea3db1c4c8f5ca610da220e43e551e9835e47028f3c07301a545868b085daa3cb06c4039919389d6464c09d51bd8e3a46f28f1c17d238147863c387e0a3bf01cc06a91dda12213aa8edc79d0e99476635183e10929475e106859ca3ab0df48ae813aa3a7423417a51d1817e10228e7c1a5098a45128e6c6b50949472e0f082dca3930e6c8e3c649024611828e2c0b708120f242ee51c3816a470653091bfa34603428ded1a910a6176a3b9c6d10ee621da3b7c76f01a146ee0a28494a37301640fc51b78a9a07e28dac71314c146ce0a784a2a36316dc20351af8aae0efa8d6c6990929469638791a5232d46ae0ac86b509451d9e07f81668bbf1d9c40b45d98bbe1b942ec51a9834a469a8d2c823104e20e442391a4a34f) (ReplayFast.packedGroup 6 0x7c0e887850bd21f7c084839702660f0c03d8c8898cb0074053484d807a4bba3c5c37506ee0a14150827d0c0634ea331c3591641188e9608cb681130ab4044459f86ea0ddc30182b504f910de13d821f04be35ac65186630b3d02260e885f108a6036c1c483a303760dac3be87850f061ff42f48837086e10e476781090c46189432181210d3212e40a081a10e1a19ac3c58869009e1f1c0c2872d01121252331c285055a4bea2cfcd6f1a7a00dc96f8d5d04be0dd41bb822903a61e143c185e9106e167c97d8d750c060ad41418d25002e008c00f8d8301b6041c0998d6118f60f6c03d459f88a617c485a427b843e4b7c1ba8377210a337492d85ef0a220a1413d8d5d1a7a168467c8223039a1e0c41b8d3d1aea35bc43e844b1ac90f8e2c785ae84f70ddc1ba925b050a00ec13d885d0f0e074213dc37706ea496c159828519ba140c28885ef0a16421496f83e30b3e197c2d0827b0c4a198c67a86c71a05198e32f83770cc6219c69146638bde197c01d884d10fa1e143ef83970786140c28585831b8909ee01d8dc903a21e143ef827b072d16861ba83791b01167e96f8377210a0f8c1ba925b050a337428885ef0e02064c31184a11b8243dc1fc8d9887c70f8c22784551b390f8e6d484491b810bfe2d390de84f70f0c2c1421fa5be097c1d181bb06ea0ddc2a08d53070600ec10f908519ba496c2f78285056621243be87850f061dfc84c87770fbe20dc41e827b05fe013c1e581eb1b2207a213dc3a30a8209ec1cb85670b42319217fcc7f192231ac227862284f70f142ad83e304f6198c69782ff1a5109ee1d185410aca09ec310844f0b3e36921f1cd871b6e0bfe02d8ccc84f7188c2d08dca843f354c96f83e3195a087c2248cb2843f00ec1c183a30a820ddc10f8c67009e0f2c43987d70fc21f6484c8787107a07ac424904105fe0a1432f8317193d087e01d837506ee00f410f8cbf0c060a0c13e801f050a21243c287df218e0e5a10fd2df195a00ec1c183a30a8206ec1ba837706f217c4653828504f609f4011801f0a22087c64b8cfd216e1ddc2c78cba99fb00f48634ca7807a00ec42487850fbe0e5c1e183c525c6329a1f1cd5300760e0c1d1854125be06ec95d88490efa1e143c185e90fbe20dc67e845b10e60e5c1e183c507c631fc6bc85df807a4b8a1f1c7fd01b617c476781090eee10dc21c86230c4a068409083e30d3212dc42c86630bbe04ea67ec03b10921e142f48daf04324b7c1ba837719fa342406d84510c06042c97382829b5f00ec42487850bd24b7c95a8daf25f2115c6ce52f981ae042c973c15d25c94ad63c285e9074615041ba837701b61144085815d25ce17bc30192b4a577354c01d83a30a820dd41bb8379050a0ab413d827d004617bc2888603043e342495a81cf044a372a95ac383074606ec3be87770b1e372a6a9c25f06ea0ddc6a9828524b64bec1568ca29aa74b7c6ae8389074615040dd837506ee0de46a9827b24b609f40118ca30bde144401b821f109233e43be87772263163c6b74d53a262073411092d91aa544c66b783a30a821dfc41e8783106e44c42b291538ba6460a898c377226235d415a91531a4944c696f8d5d0cc617c469282b31a7a44c4651518386f2096a898c45310f936463bf883d0f0a1d1c03a80770ad202d40d4811f060a191406882db0f661d3a682c58f0b1a34146708d90a2230c8461850d78a7e159a856c0591999338e30091328747338c89883a29b5f0dd41bb92df0506180c6d44cd9806a0e5c88880748747338c1d1823106ee0de466c41df8a6a0b0c0ef4c6598ca372a66cd2f906ee0de40fa801321350e8e1d18cd90a4614846634cd99ad614bc66c43a38746338a6bec3cb2081354e67c82231a7933761ba837719ab039c1414ccd807e0f5c03d4cc18f1204da57ad2bb15e9321622d918298e7014403b4c6b9922198c63b4855806e04cc86b46138026007c08b431586ee0c521d1c3a30c260a1497f885518d6336414b8d1c98d70a1497f861106ee31ac661828d062a3312635c28525fe36bc1bb8379052e31cc6884855998e0a5c68646139b5e0de43098d531ad6331c29f92b518f60f2401981d10efe20f491385668c270e8c6d790ad19aa35f43098cdd190a00ec1e28855072e319622a8dba8c2735f41e2853f0be606fc1c1837506ee0de430992b518d601440fa81f7003a142410f8cc10b1e0fec3b48ccd0fd231941f950ada15a48d468e50ada46a42b2964d1e103a148d61ba837706f24c140fa4613807606e41e2853f0706074485b87850efe1f7c41e83972592159c30985a10eed0e8e1ba837706f20e8c91a90ad26064c1600f82830a1607da981c37706f207d2980c051026601da856cdaf06ee0de46868d11198631ce69081f52602142401d837506f2007402c821f18e633cc3a190aca6030ddc1bc81f6a5ff0dd41bb837925fb09f413d850b003e07f297dc37506ee35d49698d0ca46b0dd41bb8d6b19b237246e28d1d00764b7c301827d05060aec6d08285002e035c0118cb71a9a114411481d30f0a17a40858d8382ba02921d1c3a31ad635f666c8dc5256a32246be83fb1b21360604a821e9afb36bc6c083c700a200ec6708d05044a36bc6c0837706f207dc6ab87eb0f0e074c1478d4c9aaf142429c910118cb10141d043a38746319495a8c7a98cb))) (q (q (ReplayFast.packedGroup 6 0x6ac09b48b583860e2c2ab80ac916722cc45a8518a2a706940d781ab1321452e8a583ff07f63fd28a5cfe507fa3f7a52dd14b22a62f5407e8a5aa2a7041407f8a3aa29727fc54b8103156543e66f48e03051e386a863c5b7016e1f443e787530ff6211c8e280d2a16f171c28c50b5816a1d048cb50858b521c3c2ed4ecf816e16dc2044ecb8c0618d26e5c095043921d6390868a82e712d434c926523d621d40b9922e9b8321e491884e494d70c0c1808a6a8edf069405b876f23ed36ee38b928484d717cc1354db78e2e06b491192929b5f0f148c64da9856a09fa31bc6030c6d318e6318abe9b4b201c4304d298a6a0afc6944da18fd21e126cec031260132a601b8ca89b3301646c8c03d00f1361e11892389b0300e41cb87d70f4603641359289229535e615990be9ad70acc6b2c0e71ac3010c08b4d5d80764b226a9c0950435353e0d890f89a9306f428e92f49a770c1c09b915d06f934e602285350462426a30fc6c30c3d09a63d182689a5f148c0e74d2b83661c7c1c090f522b510c639684310eed348605b926e9a3b016403f4d1981ce0a02689c71b09ca34468a885da83fb09040fe4d078c06039c15d8280843314bc10c483190ca20c23eecb3506022c521d0c0530a8a0e8239cc7390fb9340e2888446817b180c14040a3803a028a05dc0bb017a1cb267ad1810c49077e301863c808f011c0ef4cf3834e32ec8b84ce184623b2a66ec4db09be442265bccb7070132ee8a885dc996f46443e74c278c02309a659c0e9088132a615681d099471c443694c9b8e4a4a6264bc4cd03461c3c1ac91e32459318e56284ab1579318635a8159066d317e03291ae89cf134425e861709ce31768ab866698b71c9c34946958e461a52618c0ed22652fe602981e88b071a242c14bc18a960ef25dcc6a909391f0628481f88eeb166c1fa46c1848207e2331c541009e07a22fbc53f079201441d045f585be07ea2d0c6ab0dad0f9e2a0926a86d714fc1e4856886c74294398430f85be09fa16cc6fd0dee0b5e31986d6846f196c9434235803a0fca10cc03b03a5083e0e983670f821e020aac20f02aa0cc2083c0df051e09b408381d2831b086427b81cd0efa1e3c3d1818c843309a461887a90f06072a101c2bb23f10806852877e831b09a413384fb001a081a0b0c26d103e0d3431241478046029a083c7a30ef902e60d2922c811f023c69e8d4f07fe3522047c80d0112023c05c80891a1a0a3c1ba8219196e33e206ec2d3061d02e665180371a1a0a3c62f82c51ade14a411481d10efa1e143c187810f1e1e8c2f48845028e1f0c17c80d907460dac190858f017209b41338203040e1b0435e85f505ae08dc11a808b1066041c0c281a101b9051e10c8cf8817303641d1836b0642163c101820704da0d941b382670b5e08dc11a808b0bea17dc38e816105ae439a047c03b0a5e063414282c5059a07443be87850f021f7c422808f193602e466e8ce1072e34840a383830b1e0fec689809704020b6431a86b922a616ba16cc5010a620fcc68e840b078a3442100c3a3037617bc288877707e615142058d10828f1a0c68a40b98442088c96c8cf2811f00ec297828503a21e0442287830f861df43d1878f0f0e023c05c81470442088c96c8c96828f051c10c8c96828f0c840a38203040213ec0f1c00d04d9051e19083831976163c0a38207001a099a0a3c3a303ca0b6416b8235046e0c8462d81bb06d6163c1038775011617dc0a385af06ca0d9c38e81a521cd051e3648cb281bb0c843e1836303561c4c1c087d10f92061441780dd01161a640a340b9807614bc14281d10efe20f43c187c30f0a17a43be87a30f1e184417c83a306ea0dac06c84570172088c190826704da0b5c16c84fb09f217bc2fb8203040e08dc11a808b1b76078c13186350a622cbc360810701fe0d8c0d583810f9a1f443b08865030a04ec3338c63079615a2083c28506ea198c08342638e021bec36d41e386ea0dac3178683165e2c845078c610d8206ac87340b98432115c681408f850a14bc01d8ca91782074406c828507060e8c0dd836b06ee0de43be87850bd2042c0b0815f19ea0cfc5fc8bb905ae098c0f281e30eee1cb42c483e7017216840478c5d0ead33d61ba8b2697830dd45e04ca986ea32a464b8bc186422c9a0c6c3751782063464d828f179e0c8467a418d86ea06340c982a7179e2f5419f817115352f065e08c9b19c3115c68c4cdd99e6338469083fb1a252f061d1818d03260a3c66e8cf508a2116c22b8d0705a605c45e04d079a560fec6834d0986822e1a683cdcb1a7236946d98d070c021a0c68485a09a57340c67085a11b32362c69585010a2234a6341863a9a13140431d4cfd8d0618e267acc971953338465483fb197533761478375196d32fe3e9886a996f0c8457b4cad84da1eb43ba4ca78f461efa644c1ab070131fe38c8c7b8cce31ae43587d307012f0e28085110c692f061ba837717822f0c19f8a9298cf02d4426c1af23811e2e1eb80808113022413d880c8c470d34606459f8816108221bc3cf0af909ee1bc821f8462094a044c0890a5e14a46b74089843e09ec21b92df0c464b046d0859f055a114406d8c630076074404487850bd21f7c084810b072e04cc0ae83c3109a32222cfd2df1b42114406d803b06ea0ddc6e486030b3e0a0c69a878b002e) (ReplayFast.packedGroup 6 0x38541e38fae93ab4e5c23b49a180a64ce24ccc9a113320c3418289d4934327844d0830113ad4ece1d98066a0870f1c82153b18032009405253af8d920d9a677c01319dd2a4e5528a92a75b47f40e64c2f878a435a4fec9ff060627f2454c8ad060622a24a8c70d185d24de4a88301126d4eae1a28c0aa7531bfc37c86daa74f00ec01b8e94a74b169c83d4c2b8a9e0f02604c60304fd297e38b871918552946528830314bd2ff66048bfc9e7301440278f38a74706cc0d381ad13fd3ffe7ff8fe30796386a9d0c7431a5d4e7e2a783b89ee70a447b9539d9f3e39d414c8f709807048408f8c02978f18ac8a4466d922619b2557c33b06a20d4c5574ab594ba068455a437d978e153c1ee416b86a20df4915816a98b31c4c62c539b8b260fca824d03720f20f148245045a08a0f1c819475d8c061d729ccc093012206729cbc05f07794e562ca821a947f28040828a3ea72709bc89a818f05e54e462c991008157010c85580aa82f703fc265871102f51b4e2d686d2a71f0c3409b538d871e4a8c4c3538b8242190c9bac30b26e92a9607e81031549330630b8cc0906303fc57f427784ee20c2494c4bf02f522b6456830512514e263fd87d08a8f151c2c0437d834a0d441be5359897a4d629c3c41d090d04de07f81ab06b2132c42f87cd0fa21d843b881369983047c3228cc0994f0c1c5844a8b994e0d9a487c38f071608dc4874a8995162a2419f8b8495170d4419d8a8aa70b0bcc178812903f14e0e1e6847689cf06b42735381829a4dfe1378334a6fb070c0e382f0a6f716546a9417b834245c441288230ec21db409bc17b026d4de62a3857ea16f172c85b537786be2a329bac1030c3633029b7c56126dd4dce021811292270e3c1c5846e922324444898518a6e309cc179536f86064bea9b6c06305ed4a960908db7250a114c952536b8d4605142494f099e120f1c78046e38ac22b6a336d08f08e919a633686e30cd14da60a78444a6cf0d0434d86170d9d4d96065819c98bb1c5c30d84bb18b94d2623a934908dd46560d684bb08b646529b1d1d90ff202fa9b0c10314f92a4608180ff15214d7e081935d835a047c8ca535b8c3a2c229acc3530fa942f6386927d06a6186485e5357a6ae0c341848a24a6af28a41858b8698bb31742714ac1898206b456046d38e1a185c369486390c6199a660ccc10ccd4d5638b84eaa47f008c00f80caa32b46542724ca3825a0bda560d23f1945117e091845e953f4d545608a9ea6ab03f407f8bec9583040c560534d8df21c0c9a64bc5835a06a44dd4a93952603fc5e247e98fd22fe29a9c711097a45c29a8c26f05994d3e214845e98130c341808c08a69b11fc345534b898a0d643ea45d1835a17429a4c12708894d1e1379134a4d7047c93547318e8a1cc224ec4a3093a054c89953458c861182431c83910c54d0e38d84ea9fe71c6c2714e3387c23fca523ca471c653bde1e583c91ded4d06072812ea67f1914182866a8ba31c6c2e884ea8da7131c36951938e3e464a99ec0ef033942f685e87caa6771b243628fd6a67315141d2533782b20544222478982761e243335335825a0bd2999c47b0d254cc600f807aa097395c81c83c720954b6e96d878097f315145fc532f81da111298ac68926290b5e344858482eb00dc0e7413d8dfe1be416b4139827a05d409c417b82f6059a996c06103f54cae50f8b3d06022c6a994cfd91c260f2c7d651d583564752993d0c305ed4c9657d8a1301fa29e2991c4291b6d3c3e0ac83389df33be47878f0307f23c72990c06503f14c7e341831ca63b1504331807180e2159a98dc47f062d3146612930b18a1396632284e69c67392c7198e269c7338e472c83c51c594c660318469077d4c5e0d68645023e1c5c27588250ec21ecc432926b026e0a6433350e78c8a047c87353158d0614da989c05900ae0bda988c717261f06b427540a38026028a86dc30715a53b8676f8ee11bc11fa63c687e921b54c363618bb0a61706cc9814ee1878e3b82984c0311bc94c1e1cd8460a60b0f241e590168fab456c87a87d4a6071c7c8ce87d4a60303b422352ff8d06122a97dc6450cd53be677c83fb07fe3c3297cc3d901014bd68ab84ea9063053419a45d7906219aa2e8c827108e175a126c24d0ba12e5e97a835306762e5a97acb95068e2e8a977cad315be0d0456852e7812a029a96fc40d22014b265a0834b16414b0602d83bca57317cc06c826c98632d041b08a7684d703641354a6f95be29bc1ac8ad28013070c00441738e2605ca083c5f9020d309e6138c30a3bf06a48ef4dc1894e370230fc5250c3d139e38684e68e87149c3a148558542215290ec1a92439470e0d791c2a35f03bc8d750b5836242d26d7c5211b5d1a561ba8694a40b0b0495c40bf817e48128ecc14523b147ce0d791f2a28b06c48a251a986aa46a2697c0331a5d46d60d291b490e70e0c439484f8372213a0edc22d03b51f5638f87d4a117136c84552bb894e456a95ac03f022d4a1e29081d18076074292cc65b24b149be298867f07b641b206ec28901b91b062a686c0a4d7191416d525b84163182917c14f094148b638186ff0c1e4562911c50d0a0a15f28fcc063077547de2a783bca3c7017c0ce4e71a3c639c41478e66a3c70a9c1488ed6a38b0c440fb51c1856605c28d7c195032646463038280a303)) (q (ReplayFast.packedGroup 6 0x34f46df8cf9031a0c84686418d9a1a41841428dbf044209ec66383a3039635bc69282d3039a13d40c64d6f839641846df822104f60de46c78843011e0b046b7825b1aea163c2e982689b1f41841428dbf044209ec66387a31b1e13d427d81d3000a09b20e5d061050a36fc110827b198e0e8c3be87a3039644c469241cb85a6072c0028266a2631df48988d8f8f461e3c83082851b7e088413d8207011e00341608d8f04d9418613d8cc706ea34348308d3d051e2bda830cd0d1b7e34f41908cf9845a33e2686c0891a1936fe0448d0d1a7a36fc1ba8ad11a7a09ec66382291add36fe19092d919f1363e2f98d749ad319fc8cc499f9d6a40bc22890608be306ac0d7899e89b735a426d84df2212363c1fd8dbe8873036c22985f1087151462918d2f23fa0daaa27ca9f143d513690c80c91bd543d66dd90f511594aee25392bb246221e2925c14f036a05c26b2d275029a35940b848118966492a404c64f08dd055e408880882a7055c0a95437807a50daa25c0fd17d551260ac86b50669511e43b87d314c105ae183816a82a7054c0165445a7e21c22857c03f215d510e0cb8476894b064425251cd82b24732356c6ad0d621462855c0152155510622a8dac8fd308cc3f4459189ae134c046859107d150fe393943d8c9e1a2aa1dd0d51a7d50e626984d50be210caa1bc09700590e7626b84d5073945068a0943589a6135406d8434a86703a4016543180a20e7a95bc7871a5d48de2db84bf19e511869a1923708c109a636285250b5d072e16981cb031a1df427d82689eab189c31690b69e9b0ddc32887088eeb02743ba4deb80ca37aa2bac5750ade1462784c64f0d19051e00b81469def3d347aa83c91be537966f28ef71e113aee4d68073141537ae2ab83bc9bcb37ac6f283c51bcd3a9e29692b69d373aec74d83f91d4d4d6e30b935a8c0b182430287089df7112c77d4f13889e3c4aa17c54d03f550b62ff85fd0e1132fe0d78719197e0e02a15c6ab06710cde87b86b30b360cdaa14c1af284f0d5c5305425821a043c8bb5423835e0cf4530519d8e3e4672a10c7d110524a52a0fc76d0f960deaa0ec64d0c961462a0dc38102fe1f343b09268a43b06bc180923d24394a760d7929ca83315ec62d529da53a034aa0bc1210c861c641c087cd0ec2202c43291812526114c333534582424d12934c1a924d145768ae88aca82b15cca0a4dbb8e364a52635c717061231ac6dd54158af202b236ac7210da9504e1e892e2a8231c5494a8825104e21944238665281f1bb42ee540d897634aaa05c62710e950263278474a80f14ac40f85f319e950061dc939f2087154c3844fbba55e5002727d0312086393a4ebc9d71f7541ae224845520d550160e1824ea3e347c417b5403835e2982a00cc1d0676304a527c715149d4ffe94e80d0a7fb40cc2269026a7f7180421f4ba98a1615f25c4d3fb17122e641a98ba8a7f74fec5e9835717c14fee1a7835d183934260c881708aef2e146848b928ae315c42bb80aca64f04b492c8ccb24324c9a9fcc31d21014fde3178006a7eb1aa44dc53f38e3246760d9919ca7e315d42b780aca7df0c741794cf38e3633ca9f6c17d080d4fae1a08a74a74729dc5a0834d164130ce38d871118653b162538ec4849b16541264f218a5e3c824a8c71712a1269e0d489a68ebb0ae43ae4a5f8e2a297a9b8c65526e149ae182926aa3a316ec8e853358066212213bc6af04ed4c8635491b2a5bf196c99a52198aae4c82218c59325bd0e261c48430995b06fc6564c0786f248621becc0706f909562e785c304a947de9d19342882310448fb53e992fa260c2148974a7cf0e9c92c53e5827645741bd4ff386062c52688c71b1a223fca9f1c55103ed4f8652393df96622d3c1868a1290a7214c45653dd84de44fa9e2d3c5167909362a8824ca7b72cc46958b4aa7b318bc36b53d795a6281c1868adca7ab214c8d3504d96fa2cf41868a1e975f0f2c1e3904c973b2e746958bae90a7214c9dd4e4788aa112472351e1843214bc01d91e0a7a34f4418d4e7b9cee3a0c2278e7aa7a70b3c9e8c2df05993c8629385211e414f3e29185290a5e40e29e6c55103f14f2e2a091fe9f934f2c22d84511f914f2e7d784531f494f2623b8484a78f17c431253c596560cfc5414a05867e28129e1cb3b15020cfc59453c18a3a149c81653bf8446400286cc03908b6436270ac60d1c2937be01b8dd29bc337bc1128de0928f251c4a08927277b0c0c6954a6b8c6614da500ca0114d54e8e38d8cba940b04fc05c49fd93fa281255ac1ab061a22b2535d3a315691106076844093fb0c344fe4a4f8ac2177249bca6b126e0c3452748bd915222f2755ceab089e3a5a456c71d070122a6454830d11594eee38e85daa2a345442ec519da33a43b28b0c71b22c14ee6317868ca76f18bc3474c7b8e32197c3228a6b18f5301e1c583dc94034e8c0d581a514012a9e1059278940b2a9c1808a04926f29ac60348bd926e22f297ac71725ea36ea881c1b10986440a0f5d0c3046d014e02981ea8ecf132c3b353b58b4e1b429cbc345068e2ae27cacf931f3a0fec7ca49518e3225425ddc0b7016a2eea0b5c0fd02d54a1626684b70992313a65fccbf2509269e0d581a1134d4ce673a8f71052a3b725e3c1b309d51b2e41c86ca827b1bfc5e3813d22b13856079844493af) (ReplayFast.packedGroup 6 0x24aa635c1b318d5508609980ce925724ac2b08934a7db1c44a109428a35b09bc162489787160e3c3218645112d1fee3fd87c707c24fb48d640cd8e9a0332a53c8b10242258245bc38d071e22da9aac26f05914b1640292c4925f0e2c1c7892f046e2582446c38b071e223248ec64524d64d54333491787160e3c48b8237123952961c5838f11e608dc46c46cb8d96208aa51c72909e152861ac80b8a93f009c00d80a4a12f17e484b549d8e264a72a4dc71d0bb952662db85b912ce405c49052ada55a0b6a0b3c1a50282059aa4bc6990e261b3a0cac1950e110446160811090df0b0408b452f85f2525443741d18a5e0742a4ac65105e1425e06f826d864209b484b9126a927053419852d18dfa452221dc4d509a610ea06ec65f01b9413e00887f307d12abe9688aae9d47413c2288ea2a92344f4a44548f91e60e6c4755489a9121414286838b291e428452344b984de0bc417786fd0971523ea4488e6a91b0e341c7901b089e413aa45c6fd0dea1a3a9dbc721276d5226472838b07ba522c38e9489082e156c47585b70bba21443a98889035e48a2a45c38b07ba17ac47f548987160f742f588ff291223f245cc1a91171522638d9489178e2392a44c71b07160f742ad85eb104e1d4442385dd0b6216e41c5838d0846405c20a888b015e46c22a2c5eb04b9014e2a28052a2df0884013801b014d3ade8b790311d6e114483154878dfa1b5aa42c4a926c5510ea218414a36306c40684db383621d063a091709b5736cc6d5498d85ce07ea4bdc1b11a2524ce2db82fe916f22dc8e688aa912f24cc11b897a911b223411b8896931746c44c5871b131946c638a871713112ee6160800691870e341c78bb8910b221446147f9a3621fe442c491388fa193c4894ff99ff240142248fe6a907193c23d8912a02f173c1c5838d019210527a4c18f031205c278ed06508a23ae22e1c38b071a170c20a4979a0be40ac2279070914308148038f49044a3bc2102c8a1040a3c72450c22304523daa442c8a10786008400d888500f625e26ebc8ef0056008400d8895110a1074461807b1142044c4bcc07312f2261471484511bb5261622684491ba525e61c78dd71c86115c71248958042006c20e807b1129253633f9232912b495420e872b2532106c1c5838d12b20e4444a889912ca520c4c38007242618444a689790736403c1fe9016929b25340d7838b071e11ec11b8477116e261449888bd023a01cc38c86450f11520e7148073116d22561c8838d095e38a480e83e1112a01cc45849598056006c1c5838d071e254c4ac84af07c2414480e844f08a210a482e8ea512ae11ec11b8117117a0b047de5255829e4952a40c3912901261e26384af130d52061c5947fa06638a4a3ec3c9202938ee0398e3aa26b44d435582bb0db1146e064851aa8f709bc0f4547985523b5aa3bc149021a05c2a3ac609087d51ce2bd847d287d3696321830d2526369433354718b4e344a968c35904f52abe13d8aaf25a151be0a28494a8db1aa42224edb9db60aa46d54edb9db639ac1498e5c9db70a441558eda9f8b1c2424b92069cff39fc7d584511f8951ae3188690a25f09bc18e46d186821b42262c4c5034e44baa34c4c109762d9aa33cae723a22cca476c8ed097623e2a32c30705fa2c3a9b2d39926c9518e1858af88e7b14bc39e546185460a6c801545f967e290659683411701280e54f8a03020a2902a2ec2c10639516e3908692a8b318c429b5457994651560798cca9ccf3bf478884511ccd4f3e1839358824f049c9d74f218c021112781c7030df21a4a780d3cf1e423c0c28e8f00a8a7189c31685188e7b00ec39e8396868f298c1a38a54a88b0d7c6075433824e11caa0bceb508b641daa07c5530c9e0f029d7c64f08e53b2e76582c4a6ab17cc13652cf813e42aa0f1c32103c6081a6aec52f1ab934060a08d00a52306c49aa525195aa26ac0398a069947196c651523184221acc19c4261868e098492f929124a1331e663917aa40f181422251a38bd61612739c5eb084936ce14b82a9055a39ba6d5cdab052a0a9c7bc4dab9d1a0a3c7394d8ba012116c7f24d47897e34aa68ad1a3019d07ae0f590809a03069c25684e92462124a668c7210bc25112550c5010a2218f20e4c1c9031909ee5508aaf272e2aa20e4cdb30392022468a41c9839209ec66841c9a40e3404293803b044a4b3c0e987830f8607240ae8d471b560c849d741c98392023c02183fb1b16501604b80a4a59f0a3c6a3520786f20dd496783fb1b153dc61308f7089bb137490353b58c0e0a0a17fc70f05fd29b612381f888db11b41e047c197fa29b20bbc03f2865035612087c103b5033e067817701a9493e38a87cd0f9e2194423940f0cd51d2e1b8811f0e9512e60c7833481731c4c0a084b901713b3e0d780b7249e3b3a9a0c65505ea0bdc139831c892b45c49188494a67b1c3c9da532f89fe142c31e5151a2a2465a933c0c90c0a4cba91ec6110db1466693382dca26319443494cbb8e3632ec6dd4fc99d0211447d64e7b9f9239ea830ce15046d36fe159831c9b1f04e46bac1ab247935be0d594169a7b4d040ce4d258a4e1484295907c82e70f840b94d0d8a1214042bf45078a1e141c2bf4cf9838a5012663cccb17fd13d61bc872b0b8a1c221b1c377024a4cf40f4c65105e5072e1b181e8831b)))) (q (q (q (ReplayFast.packedGroup 6 0x3d6a181c8e506020c0c46c44818b4e3442181c889005619441c5838f046e2394183838d239a0be4240840506062354a3d826f2726063c47b88f3227a241ca4484e711fa11fc47388ef291e01cc2148e3089cf4fb443d88cc86072394183831f060512064728307063e1204181c30311a9120680b88ea872b194417a439383c212e2181d17311ba09bc2974203897a34aa080c64509cd00ae47784810606040447785170a0a00ac31a8392805723bc2828517040618ec240802b0c86240c2468941124a239430d88b318d6191445c420391de04041018393871a0e3c80e9051089e4172101c10111de190c282802700360e341c7901d20a222341c9839504060b0c7c18f0d1fea041c247c221014d04060808481805623bc013801b0de504064778101060722bc46183028203190c1c6838f020247344a0848112760e3c1c691cd0c86240c38b84e3104e1d4494b888e890300ac20c838b0c860e3ca488481046e251c472448d8e461682080c02b0c86222c08088b107c222da080c9030056222c24688ef0202123c1f09323125d123e1c5838f114e24c2246c98107c2259a080c903060a191401585d311de190c1c5838f0e2e138c941931726ba209403480fb0f662194a44891d267e199c24587a50a3e114c22d83c3107a435c808402b91de190c481838b071a0e3c0158945239a260c26984af0202262c4c4850d27d208dc49a83710c8a138c410882d0b0e123424783e1105e25ac2d88415113e02bc45d81b10e95161e48188ef005604044c58989071e0e343218945239a14349f48983095e138c41288650b0e4072286c02b071e14344be81011312262c477838d0c8625148e68983095e240c271882510ca40942c3c38b071e08dc49a86451176047c18291950ccd143601581011312240c6db88ba820300ac080896b11de0e3c1c68643128a47344c184af0042006c20b895d2446510a080d49f00560e3c1c68643128a47344c188ef0a2e14141f0810127d2143464d948d0c6a415a286c47929562572080c8ef00560e3c1c68643128a47344c184af20a100ae47789030a2e141408086350606226445485ab122a08b41c5838f11de0c0c2c3864312924e34214897f046e145c015838d293e053493c83310dfa50a413f847712e206241f088bd23823ef2181c817098e2254464410182021aac46188ef1206145c282800724261b6c31d88e50e4a2314181850d0b0d0c0e4c08d2b05f20c0c9c989308a1b040435586db0e4a239447784af085245bc48180270036143411692150149143628b85050a261434488890f277a2422080c8c311de190c49f84af0b0e04040034587871a0e3c828902507f6419a080c611071a23bc32188c3127e12bc481871507160e3c214893d11720dc432285870b5616944858813242608c423b8ef9023a22ac182866710d221843b287b105b6041c08080330271161e1c6905b09a612341f0893b202e161c48c48c5871e0e348e684af099222bc4638725036a053489a817091730e2c1c7893d046e249a459c30918b922be25d84af130122a61c794ac9133185c9d245878b72161a321c8ef1132131c48186170a2e14143218635071a417481b83fb20f5139e18284e6914f08dc24294909133190c4834895a4aa261a442c33f14c1205e26684c912ed204e1c68731a2963fdc7f483f9200d190e46186428cd31cc403b46438c86009c00d8d828c8723dc32184af11dd190e47788e512061c6447b81450d46190c010801b07160e3c4428c9b1026205c43588a723b221e4249811d1132225411b88a911661f343b088b9083601ec91186692902114c8c088ae9173240c38c838b12b222c44978391035604eca3e92fa91672264481871911662564497936f1bae25aa459c9030e32008400d88b89027240c38c802100360e2c1c787d31026121c11b88a9116622e620d807b24460e04a4081ab115d22ce481838b071e121c11b88a90fa61c6445948139206145c28285130a1a204a459c9592956322445848a78c86326c481871911ee1c941c5838f102e21ac8ec88791132225411b84771152190437e923d0ccd225644a89569133105c23c89609027105c20e8479102610a49f48ab51165225e0d588ac90270e341c7849320a2204c1f0880b12c24a4c458489592060e3c1c894ab204a10a44b0841b27d2488c2b09032910b23dc321802b0036044c44683e1118a105c442488d871a0e3c80e905108a23a92379c8950149190e47b864311fa2394254915b1042203c8ec86f31117106444546f39206257c76286f29117122ca4848338852117a379d3bd125d190e481838b071e42ec4b290170c8625d44c489831246227c76284d1028a02d40d8897d252208dc41689350e9622ea321d0bb12ca405c4c5836f1206226426986a30c86225c490949911361bcc05a875111720342321c1450d46134c80b898b06de240c1c5838d0952138c41688290c8620cc2d885b9082a246c44580af1d8a06c448b874b114d190e3218645122e294c446489992e6260448f8899097642d285dc40508452596481895f12ce259476284a7125e4ef4472436ba1760daa88cc71106ae456c88c9264a95b419c81a844f20f552ae1c684af07c20e4480e54a99c5238d41e28e50a88701eca40542987160e341c786fd0dfe510a495c197082919a633386690c8a) (ReplayFast.packedGroup 6 0x4d8a484cef505323b4a483c0c7005924160f691f092070d548af48ff8e424f6216cc21105b2146247ec0a1013e233224ac141034e1252287c50f0a9a152c033802c8ff712d42db87fa8adb1c0c37c868c87370a6c0e640cd816e0484039839b019915ae260947089e715b4279856a8a9f153c82148f9a1822fe247bc4291b49055e0ab85168037006ca294177803605da47ac01b286d1ab600d86ac82a7006c0a9414b8036052a479c01b282923c600d93f091df006ca0e48eb80365092474c01b23a5239e00d8f548ae3006c2b8413d803604f2472c01b216d238600d922c91bb006c94648db80362f5a46cc01b2489235e00d91588013006c00448d58036444a468c01b21c102b600d80ac919f006c84648cd8036423a016c01b0059146600d8518871f04848c94029806e17cc1c740198052006408b48c981b217cc65648c783564f92462cca30635230e2bd864f08fa316a0cac193032923060d7838091231c4c44846d18e261b4245fc5b9293522f60d990f491770c44a3d45f18e3e2f1a236c55308d913d60d985f089b3136427a48b98c96502a45bc71f186522ce00d8233004a45da458c37121cd22be0d692a491471c44560476783421d9a0b5c1ab02d517462db85d091371c4c9b348878c02309a1b9c33b272d0ce637e82f6817300941b9889b110e02d447081af0172134c0a292171146071c0e1811f0242235c65188f0817302e419c872321f623d2455c419077d21b60d7874d0ea21e743e7886d0dca0e02454c5ab21bd229e1ea8c9a914b1c9487d489f8fa21d4c8f9489d834e13a244dc1c7038a02e489f88da91330cec17d8f70817302e401288e1120a236c633888690f30ff47144339804a08cc12d40b9920a071c0e28331029a0ce405c41078bf24444083433991c20d6445f40b9838e0714198814d0672238447a80b9117d0b5638884ea804b009447c82d5110e06c48cf88e085ab233c16a802510f2238446d8423067a0944465489399461212015c5b10055222605b929c8a2b06bc456437b9946121a16ac1c7038a0cc419981910dfe33e2012c8cf10f2070c0e2888904a2171412780af0322221c28a802507e60b544708515004a0fcc0e381c5035e232c90880d1120a1d343a8918728561fdc3e788f511b60f84a1186e5080d0b560e381c3038a224c486894b035e03441b692110e9a1d444b787b70f9e461ca1589631272134c0a286a328460cf490b83270e320dec16a896d05f25254496488990f24ec4444889b113222744b4894f1286263c05b884c913721e40e381c3038a4ea464d92130842093c003847f08f2065c30882f710ce221c4708901197e23c244cc879120a22642db88e89133169c38788e9110e238405b81af21bd22560cb824e91230d04a01488f816e4842446c251084121e606485cf19f1055e0ab88788ff30f843fc488ba0123bc414b8f769113071c0e294928d9b1c3c2d486cc906717ac2bf433982b20ce240bc1c7038a44fa409c5c9049d201e01086910ca20c4a204c01b19a10e6e1cd87f7100e102437693068f4b118c62f47658ce219ec3844763812e42a2379c45708a23f0a321c5410a4615a230dc7030df21a2a2e1c64d0ab1098661d8c11187e30e41308c008aeb062c684450580361abc3598574871f0a5c753438d8966132c25f8c5487170d345ec4339838e071435a833883bb07741a98351158907765f78359153501fe5b08a7d166a4d2c5b3402b8e3a32da013c0271c2e0f247f34027878e0f1470f401b8036239438e8643004e0e2c80b802b1122254c05b807f253900ae1c590170036239438e81dd004e00ac44d8967035e431c456402b8716405c444802b2906006c472871d004e06bc45687cd218e1d84a53926911610e2e913801a864714ac1cb43039f9e08947a042db87923e820eec30311c9006e16d801b11fe236444481dd11ce2294013811f24d206a43b1875101a6433c05785c311d5077689e81dc8607009c8ce42db80d201fc0eed489005611fc181801b004e0e341c788a511fe236447988ef11fa0dc408f84d50c9206b4444841911d612ec05b84e5104a208440587b30e7e20cc16d88e511ee4c0c8e6832311b901fe3b288a480431c9c674401b8056186c00d831107160e3c11b80210c8601fca4486830d12229447f801b004201fc46a88e50356141400d81dd004e0e2c37987cd0ec21d9409d81390242255c6f282ad1c711d963d288e68de723940d585050036077401390ed06f60d443b286f30f4b01cc44447659bae256a379c38b1bca0aa471c464391ca00aca48847f004e190a30dc8ff11ca524401586f3072a45cc80b838b071e08dc30d46f387160e3c11b81970b86186e379913d004e0e2c30d46f3804e00ac23f864391de503447e461b914a2224473948f00e638222d0ce09078a38422c3c3c707963eda297cde11c25145e32488328a2706cc1ab919e804f229489e80268607244c0154027804e522203dc7212771009e013802b08fe11f418188e511ba23cc47788fd22aa4aec460925511ed009e472802722e60be4015830104b6529444488e711a2236422e8073072a065c2e188eb291e47448a38814804f008400d807b0606405c472830111d6529444488e7073601cc76788ff04a2009c289838b043a45d44668df51bce089471b450d902a476c43644e78796)) (q (ReplayFast.packedGroup 6 0xf9a760cec1044a08a47924f3f9ece37fa6f8cf3f1dba08947ce4de385ea44bc17b4ddf9be2377c1138de29be308941148df0a1bf03949b950dd919e0c6a867c4ff0a1618d27b3c2231c413b0e9df8f669d833b041138ec29e873d0c1118f9ca18f3c9c1118f34a183219c96f8486a177166438450b7966246845a550b1966246745a54c119822306c6688c3ca11f2bec59882fb162142362d68b7b23422d02839cfe91c420f2c80550679bd60ee48fc929aa0bb328c6f59258a0b7282c50883091441304e096865b04de0bda605cc13183a0d2c6054c1386ae0cf4609505594a6181c1664ab9869e0d6c1ae8ab882e716b40b9504b937e01cc5a750439d560bda81bc59d0a311ace71f8e5307f238aa357c6b30d5e2462548c53321dd28ce38a866a93f32a444fc8105146540d604b8414a02f0fe482a46f98e061be43475015a8aa4202808c3750e123d364be8f4c9feb1bf47fa50079f5a384c1e38fb89fef23bc3454ff58b3a3aaa787c6b51e1d26be2ac851885fb26bc17e89929c33007470c4fef8c0a44ca7f6c60d03e93f1675587089f87393481783cb20e53ede328831100f53e1e39089e89eef264c18089ae9ee30c0458f4f6d92fe07ea7b0c1b706360b940ce4f5b80a214fc87f4c21984212a46114f5988ae246a7aac91b08b641a207ac0f500593d36357851889bb137432b85189e8312ac88c4f0d875a156277bc3cb0792404480c844b2029382602292e697f72fec7048c2c9deb10648bd495392a6129c25589ee9d9f06b44cd4ec5803615b2757c6051d4303b48994e8f9d1e115c22c8fae9d1f3ea422d8fd69bbb115473e4dd588b611648154dd39ba63a646ee83c71d41374e6e983cb078a37526e9cdd307923a3a755c6590caa1462753c5970e113a4e29b85189ceb505c817465d8a22197271bc5011b9538c6339867d0e11387e22d845920693866011812e9c2319dc34387089c130c1452e4dfd817202b447f4dfb9ffa115c7434cf599ea042a6fac3cb1bf1379e82593051c560f1471b44e79dee379c2738df49bcf0f141e38dfc990b32147ce4d3d8e4e24ec477868c804f009c69e8fdc93b327641a589e29bc323fc37e807a931b15544c64dd79bee37ec1fc8df2990b32148054db78cb604b456088dc9b573d647b083f91ed9365e0fd814b119e06726b9c6fd0dea1a326add3d1063930c6618835506ae2a1a69ecfef07963862688cf9f055a39d2684d1fd09e51d1e01d852321ae20fc42087470fbe1e1c639887302064cd2681d34106352ff61528ef493532b0405349a5812e029a4cbc0e7005926464d489a5132e04144c849a581fe040c4d249a9933a274407e89a88a9302f413e81250a91294646684768f83054c250457d97fa29443e04549872a0bd42a4857c995314b46544cf985520a3c7c3449b89360652251c6ad094514161ba85050e1133a60a8802c99bb386c1e38fec99a30cf48d04cbf98c23852484cdab12123982252c3eb0d62129420a492982060c1c38f8351125132de459824e995b0f343d2460d80c201740ce430f81e618341874c8987963572642ce8b1fe2401c7108c6b0e921f847f484571b5d31ae02883c9026600c403b4c67a5be110a632c52b231909ae14c826a98bb116c40f9125064530ce01181168dbf1b7c5d4c16d0339246e48d8ba91d5e11547494ba98892112c74e491b9d563af22ffc3f307e2165c25045fd8c6a246c2fe85e38bfe178a48dcba90c69136e26d891a984f136c920493f89b624fa2a7c4db0a9d102626d84088ecb136c3b24c1789b64d92603c4db1f89300626d920697f3136c69e4bd789b64ed21b1c4db06c5110626d8440978f136c8c84ac189b64e62302c4db0c09294e26d942c93e7136ca00407d89b601f24f4c4db1e99178e26d85e28d2b136c34a460789b6181a4c7c4db24f503b626d80ec91b3136c46c498b89b6490a4c4c4db180d261e26d92009307136c882498189b642c2438c4db10e125fe26d8c168013136c00448d589b623523c9c4db0f2525f626d90e88dbf136c36f40e589b60392384c4db0e11067626d819c92ef136c302930092eb136c0b686de92e7136c48d83bc92e31ca423d943c92df142c281858092db140c2bf496b806647fa4aec52b12b925a611881c092cf453c17b496587aa16124b1d1b704a2453a4b0c50b0c75257e29992d49293008c10e44db9292136a419c6810a6248cc285883292bb0a64642495b94260c1c59849598a9a1602083c321020d0fde68183f692af0a64a03495393d212f44f9494f82424a9a4a5c01318c9252666e89491b2e0fe46b9494987fe0ff46ad4947845a4b9a36cc4450c021a9436c40cd835203324a2c4c11a55137e2e784df06f2499a4a1c71123c9117e324845e9283005486e493f807a490249ec713099a05aa49dc6310c52146249cd21924b124d607382bb022d24c62f985250d8a163c31288570f1e1e8c0f1436b86d64b2a497cc61050524b6260915e924f1c3c2d392b0924b193c34749238e361772490c5a710a5247e26190b4923b14c431e491b80c6478a48cc5790ae614620acc1590d6a4dfa48bc1590d6a4a8c2218334813b02742cd821a86734e0413788cf0671245605b81af23d20f84372c0d10dca48243a649138e4243ea488c3f50b2e1b6a487c30d27e5201e2bd8806921b0c1c695490b895e) (ReplayFast.packedGroup 6 0x108c1c7851b081a0fd47188ed51d6a39c446385a718a1280e7048c27189a338c95a808107ae0be40348dfb083a4a7c74a8a5b1322280c754cd150a2937ee04083d71c12309c95a8c4d19c6399c17c80691d2a4c141538dfa9d2b3a5475484491d6137ee6fd8fe2989b0c4c3288e09256a02041eb92f90c364c044038c4d05f2096c79dce0926fe082c9414c4d81020f5c88c93131b21309e79d8a69984e44ea463ca691852231c6264f3b81024be4a2c8311050a197c1e883d7078638244a080b905f24154339867d19c63b6c12d92b3083210742f285c30d624044941899f1cce3acc9d393cb1e6e0fec79d5055862202041eb92f905f20b34892927b059a4be404083d72526186ca2c83111c12250405c84190bda008497d905517ae193448b821107e240da93dc61b1c12096c9bf820b17ae1ca49414edb8c52236c718937f0b3209042e1893a9833236c76d4623983249ec3118c28a55f2d44598834116452aee1a9835115753eee61e8d2b18353e2e9578fbb17c13ad678c8eb5052a3e2a8f8c31b007a366411690dd23e14dfe01e8d99196d306660c927aa683366412d825d1c12250405c803d045a233c459934111b6093a106c25b04ba0c6c05c914d19824dfc1068eaa935f236c127820d1d5626ba9bfce09128202e401f914d0566233c8f8c8b323e1301608f8c04a6ef11f492c4edba6462352484cedb12114dbe5b38b35125a2d829b6c71b0e1e314a9b3c2f9072a1f729b2c03d1282029a1c7cbe717d62f541c78a3ca6bb084493c5357a4f20a0a8f2cb35233a2d827fac7031fe9462e01c918a81d703ac8f2534d9e1a30043568708984f00f40b6816f184d3d6607281169eab1c1437d869292373d5448d84591eb144c63949130a697194434542fb941a0bec50853278e0a1bec346532383de170a1f7c59307dd3d9e57c849ba33a2c12076c49b01d903be07780eb1ece09f298bc59307e93a9e390868c8b27164c753530797d634ac5ea50dba1b6281a982cb01160a282c1c78af8a0b7416c9828ca7861a329a982d463167d4c0e7c383129edb27a47b65301a69a1ca4348929313d20c4a97dd4591fed499e9338b3ca5e71bac8f652c188164bcc9604fc586ee3f1295dd4490ee91ac69cd83f307e21ac471852a5a2663ada7b8cf7116814a8e32888dca2c716648b1821ca5271bf437a868a8c1f1c0c37f860f11c925b6285896ca0c711248314ae395c60c045044b13942a2c4c1808b32a51f0d04594528d941e0d045115283964e2cd49858b60964f2c9c59a834116cd45de05c807922ee146293dcaad158a0d0455952678ac22cfa6f1c26f066a1bf46f15139a24625fa704c017227136fe06c81ca9983250401f807911d236fc98945058e4e141224ac4ad092923de38c88f692630a4c4984ab98e1a330254ac6a528d92a2654a8a88951f2ae45474a95869e2a5262ec03918b924be301892e9b4b1c646d2495788b6255a2e3c22f1c1112962e384a49b53180c6d4526580764a3a889c60b222511b6031846ca4ab02e428c497f83c225fa827c387209d072e0dd81ca99830c146604d3b835634ea457c717115d491632d932691bb4df446e5243854e0aa47415241a05640c422c8e94a06f02e481b523d96722b9c590936316653b6615482931db130d659d8b05060e28724a8c9510e2230d2916c2f326fa233a814c72d0fae0e5a7acc44d1eb240a2913c30d14ed488e5b28b35242f0c3450b521186562f1a904cb3b16f20c3450e495b92b62bea903cc2906be2aca900c717186923a69be88e88fb71f6c2d74bfb9f523ed41e38e0e926f24dc5fd4ff396ca3fcc59a4fbd87f63ef28f2c0ef03391f763ee8a16a3c71cc414d8ef8a3b71c9c34651d9a3b647627b8cf711445473688291cca3b74e8c1ac833f165d476654393eb14ed474e13a8330a39b2dec50e8b61167604dc5404e879ce23a1c77782951ee930566298c150682308a8e0cb7b15022cec1ac8730a33f023c82a438b87162f2a8b1c32b05990dce1b99444a06f235c81b506991e245227aad0691eaa458c48d517195322f4c1ac8be081db03b460046cb8e221b2c8b84ba186a62b7a517d357145e329c5d04ba390e2006a516ca2d17660c345cf4a2995a6281c56f8acd15ae4f3c56c44dd89ba1c222bbcb970aed289e5138a28951f2a3c9bb8ba2a32b1c8c36d4ba79bca374c153802697332e9c8ce8b98a327404414151918c1a07e2518ca532465289e5188341144d4636086810f005945de02c85c2951f0d4c1a88a8ea2eb116c2298fe0a2e74b6c0e9516f95a6281c1808ace8adb16fc2e0893b0ad93c3e95184431e1d456e0f081f712ff0e8c4bf513fa3f244fa8acd2190a964db41df51479946486411b513fa4324a6c1dc49399272328a89ece171f2604cc742415382a6127a5fcc14b17f144d61a48a96a25f4d1459b50e189824382892c2cd2233110c75b5113865a03bc1414a95867a0d5454a511186360a0c1625105943a2cec1808b18a1d343a487ac4c3097629f2502cb3b16f22ca45408719140943a65b784b71501439e5c08a2316822d9c5b68d6f861a35ba31aca530c6943862668a80a18f2bdc57e8b0515c2521458146578cae1562786c6571e19231e09088c69ecf0dd40ce4f3f93ee288c50894a1143537b679f8dec9e4b129c5644ec7a18e3b1a038c54100e2))) (q (q (ReplayFast.packedGroup 6 0x194c28bc5171d8608a41128f468a2f145c78c48cb8192093a37cc2530b8a1be401585eb123a4f7c4338a4725be232c1278095125e142425c8dca925f42e41df491d894a42c245cc993137e0c344d946f98bd600ac14286f90bca0f74129886725be232c12784b91171232e96f8197221e196417a48b99b964b9c28488a38026178a440d1fb0a311be61e185d31c1a3b9479685eb1f9a148c99a854125ed1b3602285e50b8e029c04885108ca7090412946439dea0f72288c24f04a5087605c85110ca6404410e45e387ba10641e045d186ae0cf452c45b1925e0b122caceab05e115e629a90ee8a8f089c1148ec88a5b00d401c8dd08a2724642ca85990f2511c663392dc871b3d0c77442fda76e1c843179486805700ac82d8fca84ab22d4384402b85fa0f0c32f802b0d223c0c895923904aa15147e68e0d1dca34bca28877f1f6620f43218f2d17fe3e1c2968ad284ab00ac34892390cbe0bf41e1825d0ba65064328825515ea0c0e7e68e0d1dca13cc8fe933484ab0bf4015825d2832194417d85d30d2248e41e18fcd1c1a3b94291825304664c7479682410605046e25e8afe80570bf42ad85790af615cc01581c90a8e046c58288d314162c1c0d6838d0cde095446a85b123ed09562ad85790af60e345838a0b11a607242b98b0b0b52174457e8af904aa3d043c986ad16050e36a4586f915ea2be47c385131615046e2a381c900560bf42b9857b0af20bec328937d023611c41c68611060e178c59e8b4106ba16a4451411b8236151a17dd46505f50e3650e8a1114460e3425e8a168bc72ddc5bd835d0b52400208dc11b1171151e015811b2165091605c801a809b09149ca402b8a8a2b6450381ad05fa15ec56d85730af2046c2ad83c31c1a3b94026866f15a6072456d88cb0a5a00ac46a452d95b22b3456f935915ad01365668fd115a60ab429682a90e3622f469d804d1101145e76682271ddd11c631388d511b6094a237c59b049d117e4a78bea871f19e4337845e871b0d3c8af42fd85fa0e3c517838c871f0bf482d838e88c3332c5ff846f08e21554996438f88c20e3a17ec51705fa0e3228bc38f05fa1182252ce0d1f9a0f2c7d34461a47242ca22fc8d514a624721bfc7d306fd0bf64ad82fd160a282c4d684612256117c39386db14bd11862f5845f960e1c6c8ef42fd81720e3c17e8f03225615142a38a1d1326117c50f872713d20bea22fc1b122563c0c3088dbb104a208c413880b1072211c2f18a2328b618b47c386410c9e23bc50b8a0d1432472422f812308c2145c50a84270732129450d45e386ba1b348424547a2563c0c3088bc5060e2cec55d94650a8e1c9c4f4454796820d7453442fd871e48e417e925117450bf61c7866f0172072417e8a1d1326178c50b81b10cde14c40e4854712de160450f87930c7a15342a58dbb0d561aa42a48821141e286c9a494950f6e0d0c6e0925f14992e8e6f4829b1c350bf633780b9039248e417e85e38ade2e8c29881c90bc618f217ec5310392151c4b785810f2618f42a686ab0a9243e4a4a807305f92aee7c3946494d32cf45a093430b52208c8b088390d9b1bac3664a5f960a26b45858afb14161c448ef48b9a8c23bbc14f8f1a90eb344476e467d9dce3e641148fd4871f07041c790b307190e3e1c7905a8b1b03ac1404545a1b62b3223acc6121ed0e3e2a28690871b4944706403f807e4d9219cc41d04b90836456838114be315a0eec38d097a3c9203cc1dd240e2f52029cabb183a0d7c558403f846200fc1bb831b00a61a0c0e44053807e0ddc18d870506f2020412d83d7004100fe4a090c5010238244a080b9071e0c7401f841d04b6014c15a91f080a70c6c97c8537268100fe1c7831b063a0be401f82b500a608341288339007a01e490993128673250405c90cf23724a0c01e83390149083610686332681083612d808107a2108c28d840d1e75014e04083d707a20e3c18d92591c1200fc671945d063a0a14110894125f2399c9d380530d7218cc9a085d308323c044cf81d30f0221142d785890b1a0fcc751901a80a702041c783d707a20c6c92c803f28ba38246718e67274e0c7414282d10442250497c90cf041a10642f285ed04a23c044cf86352372074c280877d07e6426474a805308a20ffc1fd905080a7404c0298f36841b382418e82b5128202e48f8825a807f0e3c18d831d128202e417c84750cfa00fc8a68cc12276083419c92d1250519f6040838f063a0f4418d847501724be417c935127a60b341718273250619f42f288710ab23a4a33ec0b904b6108c0648537135d11d61c7808107ae0f4418d9259063a29a4892420d863a4be429b820c871f02041eb838f0c9e4be41e89377062602e44a0866d007e11d40c7846f10ea02041eb838f0c9e4be41e89377062602e42378e090cfa18c445c85e504a24acc9a648b98c6202041e88e0901724be476d825a90eb51cc949825b24e24b74166438f81020f441eb80b925f20e3c45c88c70626194443a862d1406096c2f28871007a45da501c6511831231e317929311fd0e3e04083d712820e3c01e929f01490e3e5018c27189a0c4c3288e09256a02041eb894105f20e3c20c85e50d6238c477c803d00f21cc49898ed5118e30848ce8beb06a6314a463d307054e3ac21c7c06905f22a8470492b501020f441eb894104b6) (ReplayFast.packedGroup 6 0x29c0b78a408bb3171c50c92e68a5b2c4c3668bc480ff04042f5807f04a214b43598de10bb11ace11886b28e8f27044d9834113611ace16281cf0202010c96790a911f205b44618419243617fc57a452d8bd604046f0852d0bb33dc43ee9105178a12f40d884e50e22209c3a88bc503622bac0688419016a45b48ef8a088a5b17ac15c82bb0202073c05c856d0eca08843188de1050a197c29685d9265233743648bb107223ea22eccf01039e174c8588419079a170c10e882b0e8d14b67cd8f931e52381476e852d07964f2a121c64d0bb105ee0998dd7044e1aca03fc5eb020202e42b686111bc2073c3b2869700fe3dc48b787dd220a2f1425e81b10b5a1b2a03fc2fd0bd6040405c8de10c2215b40e787650d2e01fc12986710c6215e405c856d0e4e0e3444f832b012a090c808814d058a170c0868981008605bc26d88cd025d01fe50091cd00fe3dc48b787dd097a30c492b407f80fe46745698a7714222d04618817a984f377c6f64c198e4e02e42828bc6978b3ddc4d94ab78b2643da47cc0b9013e043420f802d090604ae09588f8954701cc5084a6398f232443628c8c948338645604841812240d23a3c7471c0e0fec70547478e8e3eac76f8fa11082435a3a3c3fb1f7e3ec473c87471dc523e606393b2874323e41d0405380a645c24fec9b313460d644e048c19d1e39dc6ee8e82913f4b6485d8dca891327f455189ff060a2ada16dcfab05b6381a080c101113e219c96f8489039d227e2f5889f0202174c2458c18913f0404015c48b00550856946830d1481040610a8231042a040482d82510832298c4dd8b7915de2cec38c889f1181298e8ce8b3f1366309c9484101839e33040e783cd0bca17b42f5810114d6272432b8484939302e44e2c0ad0db504060e78c5719ba04045bc8a1d16762d8458c8bc514c631ea080d19d0982040459a4995938a272418689948e872b343a18b0a9a233ea47e98e0f1e5e148498e4c219f363e4c2908c2099bb2dec8ce8b408cfb19f45a0834f1615276e7d58e07263a3caa4ecc9d906ae276a66ac559202133064338c57a5be1212629c293055639b24edc9e3067a276a57acc5315ea0ffc7de4c539f5a3f541fc8fc0842b17b410a4c219f36381498e8f288cfb0d741ab8af8842b073c10a84848a8f171c0228cb6843b3ee47ec8fad1c263ba43a38e80842b4b7c43392df0bd6094c2e284191e1a02a40a3867d25ce02542e3854700860854280853714d6372c6049274842b171405c821d0a3202b410a9149222218ea33ec147049e22cc0228635871a0bf22a3c2530b8a4b5c0e792e7012a1b742e380431f2a18d428085371b9618e4162832b0e12119477c82fd0cfa08a4a34854716c118d62e280b90c6a087428c8599042a1c2494184651cf52ec659a8d2b16c104064338d2b14222cfc5a08101161d298e30b8b7894ab02e480886fd24f11d0e1b08a708a8f3f247e3438d871a151c6f845d18ba2298c1a58a54840301144d28f94839f073c2f5820106060944610921917624f820e7c2010606094490c85eb04423f347068fcf1f4e3ecc01a93c104623b943a181ce98431c9c781912b13d2456a5d8c2010bd60c0c1ee8ae384a248623eac9b30faa26ea463c28325ba50ca100cc2104021c9c2f586930c9e3c0c89589e91eaa0c0c17d946b118e107420d916d13e6291a463c7dd05f6231c7b8864f0c9a1c9c12891050e2212f427188210fee2b8c8b68a4713e6102c11685d895c70f7420c83991626519c8e88ae2840317ac2e9820118a6107443393df1762291a629cc19060531467b28df51ea10806610830304a217ac110920920b6219c911828505a222e462893df1f864f041c88231205a3bf47138f37039a08041f34c518362106425d8c4d89ca309e413875115d746c494b80b515d5308618185eb0ba6306260eca7d166a2d842618d2a983308847e68e0d1f9e3cb47d3854104624f041e585671dca210695b88409763106c3214ba38142027c4744af59f520ff47d14ad183aa14da567d28d14212aeea4a82fa94d32d2453c8b3129422d42109c2130149297e1088518949b0b1c66a82ce945f33747f14a1980860b3a50ac10d0011084e04b82130b39283603288e88fb7149c3ed839685f70bec57a494f84620b3a497d2db039d232e05c837520221bf481b86070665228e3628bb08c8737ac3214303860602a412e88998e564a6237ccad3159e2b3444c8ad08d9b4af494b45d98dfa192c81b44a5875e019a10bc217049d0c0e015825c85fb2b648ce8ad280570bf4252802b050a1b3432f87271e0644aca358c5b13d21934327916f0ba6383492883c30606228c84d457b816a432217ece730ab6129401586cd0af62b645038adb0e3606b42758827108e17642d382fd15bd1b36252869195ba2b64503890f15a503b6076819c8c874b7c1dc91f90aa60bd2252c4a504b9178e2e788ca84cf036413344a58bd6190c34885790056316c328864f0c9a197c14285e3094a45b452383bf003a24ba252c5d3094a0c0a2f1c94b0bc5190e2f586f9017207240158579008a3f2c366864304a64f7c4338a4703da317c6db81b702de488c1c892408c8700ac36686f921de3f2c28080450af217ac05c81c90c8645f483f9209083236dc0549101000e05bc9119469248239d448ec3fb20a51b3636686f98df2)) (q (ReplayFast.packedGroup 6 0xdec18c43b18762195a5d0c5a105523792575cca3110e332a00ac01518652b4e16686931d6d2b2e1bd831a92ff25fc983432d833a0cb42c64ac9919e0bda563ca9b096e2fa2534c6a928e9225e927889682af12bc0ab4a39a27207e24edc4870256108237cc9db0df228e252fc47f08f60eea526c605226d290670e8fe50796401250cd06b143128ee7be8f53204a425c80e49798992131c54346cd8d9a25e251ccefb1e092866813844b2075279626384c9095e2b224edcf1f1e263bfa4c4d0792066113c83249679d56259a4c3ce471c4a112c71649819daa48ba4bfcbef09562fa2366c97f08aa1b324bfd063206125f6127825a92e712ac61d495b947229141a08a3a929f2dec9478b3a929345ac36c460998c2385419983310c124cda47ccd8b1d11224e0a7849e911f224c18d488b959612c4563472ba46a1caa443c8871c290b5e1ea82d6910f31848614881852e222a395c1f71fda444c4bf4705851e33e415484491f011be622a84491e291b767888ecd1e16425c76b42979db23c7c1478f9085270a5c36e829328f11b767c6828f1e350a5e8018f75052e3bba26ec6fd0e061c1426e40ef81de09fa366c44b20451a4e65f92dc8b2f165c880467d82de26a22ecc2870536330a2e0caf714e20cfc57c45a19c722ebc80c83c9207516662cc832b12922f5a2a3cad50b5a2d42288cba51836279461f888f186d139648d8c10854b094c2f2824e851b1394152828d1cdd1396746828b1ef108d64c38a5f04690e6e26d819d12e6030c0164395a38e2cda11ac987110108760738bc6839f193c99941758c06525203fc3b90776142411a405f80fe073c277841b0a2208742f585d3072a088411682311e02139423d817500be379c6f284e7004e163c1cd8781108a16bc13486c9209219c45d187dd072251fa02fc3c30c860ee41dd91f905f61f745e2850900be37841c89101131e3dc43988acf098e01cc71441759e020f0c2e98cef25ca4dcc1dd8dd31bce3794273802702ea163c3be87810f1e21142d786b90d9227f48ec831f18c2449c8848e3b1e7d139628883c309ca08721cac5e500fe073c277841b0a220f0c10e85eb0e5602a40a392d70b8211ec12985470bb20e5417d8545292a27a49088100872b17ac2e1851100fe106c0a38547043a1cac05c94591a7a16841ca89e9032e166440945a19bca379c8b785a1020117664f983b9077647e437e911d00be263c44f45c180fe051c2f2841b0a220f0c10e85eb04a6219c9eb85470c8604046f38de50b431b7411487308a2301fc20e841b043a17ac39580b90bca1444118895b22da4f7c6f094590ca22e8c32189e914d2170c3564511828e02e42f292d704a6256c8b693df0a8e52541ca86510c865164303826f032e170c28c889f102508762f5807f0a22073c23d847f043a0b6c20d83bb0772007428483f315e9087603f8511043a073c23f8251136a284c57481a9016a106c5a18af507be47d490145118bd601fc0e7851107860b6c20d8af522024424284859707720ef4231922f19dd144610e807f04a2106c20e8af507be2cc44da8b4f16862ba49018719035e4e241c042db85b6161c2d0421d8bca073c03f84ef083614442f592d70152051c10e932904a6151c57a91010dba441c284897302022fec92883ff1c0d087605481cf00fe13bc20d85110bd64b5c2e982530466344457a80972202441c0538509008a010c4b98f01043a0ffc4ed4511883a01fa272d0c1039d08062328c068203379c27382251bc901fe08085c1292a17ac39386510d1a01fc1ca8125017a08042ec85e521ca09444be8511174608c487b8a0123824a0427288270ea2478c5708af923e626b22ecc1010b82194439394950bd61a3403f8395024a02f40cb872704a61794127832b13d1170603f82fb040301fc2f581010402174c32894950e4e1a341ca8125017a14442e0897d045a318487b8af48a2316fc34a427da26639ea100c07f0bd6040413e8201033218b496a420184fa08c413e807f0cfa080213ec1010bd61a4c2df807f0e4e197c0e781990c4e19c434a8f6704fa1b3411085d90a2243ec415809f0df120ae662828f1a151be6338931715e9144660e93c309761442366d2d70df221c46e5838c8d2717ac03f81010cbe174c2e082210bb219f666e8f670a5a13042888bb08bb33e4c7948e051f363b742a08d2f23fa35f22e0c253037608cc7c98e051f360f2c61045bf817216fc2e08ec48a5b2cec1a98b7a8a234674587935f142106ee33e8acd17422b4a0cccd73229101fe2f581010e4e197c05c85d3050a15b403f8377292a0e5432892df1f6e09bc0c481970d261a3444382bb0572120c1e1819923b206ec1108511227a4dbc7fc8e6509e647f410c45119422285c50e916713ed06ee08085eb292a1c9c3288395031209bc05c856d031e065c129889f131106665d1889f0a2101fe2f5807f02024c9c32f818d037606649b383910a5a45b20ddc383074606ec1428c771a6a013c01a8541079641048ff883b198a0ae41618d0b193e0364396808504620114053452d8bd604046f08f7108324414388852c80ff17ac080807f0bb21c9c346864b1ae6253c118822d0a6e293412192790ec51ace99d8fdb0d8e3f522ecc5eb020202e42b6872700fe1a343258d731e1202a40a385d924f229345eb80450592) (ReplayFast.packedGroup 6 0x11418d82c494bf1c9412c8c9b09de05c40a693a924263d248d7847f27de11fc98d894893b71c9453486da84473a6c6488e9707fa3a42102cef9151e0814111822907f23d7a4b0c633090e0edc056407d807a01f2446ca490339096612c84dd8e4a43ec40b425984b2027c02189db111a258439293a904c6001c36d921314a61aac68c922d1291095624384dd08ee104412a49db84b2326c2779477021e22344b080b90e4a05b404f8a15005a4ea400382630db6484c31988d909b602b402f8559114e276a446d3f704b2001c3168c9b1b82098c05c93a911aa13bc6b2867f002a11fc4b08a5f1a0e010c0b6922d13d622347f64a5f8c2613bc2e18a5f082603946b0496199362ee46e78c9b09de05b40218263000e484c4b08117217e038c072831905ee091c8c84dcf8d06001a6e0c67112fd096612c8874929328dc57a425999360964003862f0672121a12cc9492752326c23c80b9021e13bca3b84210186105423482590cf9252664d8479264213bca3b894908362ee46e08643046d37065dc8c9b08f6219c57a49498e4a075c4a44db7a2661b324b9d34b06250b867dd8973187903be17080ee9b2f1f44414930e9b17209c0bf919a99eb17cc06c8cf49a9f1c3c2d3928a924316dc4904897861a225a69ac1a900e61c64186941b2539349605b81a9237e2ad25dac7170e222ed21a4ca0f0692281a689c8f30da934462c7820695772aec82d4a518c9e29422fec67f07aa17f24b2c5eb12c9319e633869285330a6495c4a6588d229924fac2e313ea0cc24a1c121128512c65a88b4509622d22685c9871dee2622606cbff13d6080423b4165834605921cac395161d300e245938309092d561fd8c0c95df300c5948b5515de4d8c5b74c03a33a2c845738b33290a2ce25fdd21917f52e161fe901a951b12d49428abc95130ef423c83c094cb018c097434395120d0c5468b849493119c7504123980629940918a4899f32fb42d38bee99d325b49194bdf97c2169c5ef493b9ca2261472240c1846600942e180c112752ac635587250dad153e2a783be9557328c94d83c095332a6455883511555337697a8b3e9467455c519432fa0c242020cac195065e227a662cfa90de639f24b0c4ff12c11276354849c99873494661903b0a4a40e2661c51d0a3e40f2558d3ab15612a3e11182291ead1d0e5478742972b0ffc80b4a8d972a0d14546473998be093c2f1939e87ef14ac39c409b81e2026a1a1c3431709026e04d849907ed31ee291851f0a3a3c8a083cf631ffa3e248378f1720be163c08346e395ba1b8c56a4a5d969a169c5a844f589ea31ea4efc4f514ba06a44ef4cc196ee169c5bd4cbf937a169c4e0497795f2457c582444792ee48fc2234a5d89ea31ec52e4b2f867a0d5c5974c4d8362313264fc84f219a09a243cce2b10f2388a648c3ff07f63a9263dc1b11d9d19f605480430cf931e62ff849e98ef02440654c6387060e1480749ffa2a627fa62ac44d1f49312e26884d509ae312a627c19726e1306e2e293cc981f18a448c482b83e6237207ac14b01e914b62968b0483bb20ac0ee4155866205546744bf3946e348a5f5c7090ab21ab250cca1917d6131c5f94a19897613045f74989943226225fececb059d2fe6593936e972f11fc9504b8f91ce108a57bcaf716160d0457c4aa98a464eb42b44997895213046274193897612bc2638c54830f064c0c341078446041a4bad277053d24c66778c1a9057130c5fc45d98bb220aa2e6c5cd264524461e892c091930c4495145cb844e24c21a7c34f172d0ec62e583b085af17ac16b41cf8e52073a10bc713284d03060608216912b071c4cb45498c061522445c1c31b2d1b7e02186de8bfb14c42fe4187830e25d240bc09712210b6640b82d88b330a644644107851e041a0eecc6303ba222a251c04d0b310d762518503226d0d6e1398eab05ea236c44a434386b62a241a18aa8869f0d3c1a1835d181d16662cc870884b30de412c4317a7f20c5a5c6c3cd0a352e165448bcb226a2e1a5c1c72522d521d60218147022d055e5c28b8d17162e3c0ab8b828547113c9e3400983c20e8c004429f90ea0a8c14f8bfd1cc10a7e14f829d1cd521d643a92431dd60aac72f44dd8dee137262bc3cf082928265048af1061a2b9a61fc4c31a9d30ce2e7842285470a8414d82a31d19261e4c38e54851b0a349ce4c2187ba105c1e04bf9899a2fe250dce891de20ab480449eb97fe146c50d44a39966053c251495392a627aa232c017266103b6233846501d91e26322811f0f11306e05c92e511e930461c88a3a981b38bc71e83c51c452fee651913e97f312dc62a43358d5e0cd24fac191082927c63758d1293d727ac4fa84b113e12f360878bf88ccf1c5c3334bb19dde47847f146dd8dba3bba5d7c0350072373a4b9c973187d2e965bd8b411702243c5114ab3813e02840164a1583c20e8c50a4aaf85be4bf254ccbcd17a60cfc54c4a75867629d252ccbd5181a0d1455944a3a26e32cc28584a287eb01e413d860912350e2e20983dc86e7005408b88cf01ce0bda171cc6102aa0fd2170c2e105c60cb40ca819c868f0d1c19d835314b109ee1c5827b155e0dca50dd21903ea4f8c02e841487172abc1c5827a920f288c50d84ab1439030e061890695570cec55540eb81d62f5a4bfc6f7290d195e4bf8bea86f7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25a40b7808902da23ac0ce82b7008e025404b9493049a43c42808503000e1adc5248892849b025405c823112d205bc044816d11d6067415b82bd008e093412790f109fe4cb484082ed04ba476c26c8484849b025405c896911d608c412482a4843f1724126419ba29e34342ca418da44e2a12044d1830bd6174c0cd87010df60de410f92d7044208b436b818d011220341638315050a08643c08845007e0e8c6e48d4d0d6609a46e242c786ea0ddc9938975058e2bdc5f943a398f60e8c2a087810efe211441e8567079632346388a63184e0f8a0cdc69f25ae48141d181e10e0e066c02f84468d6734146e2469fa2760e060b7816d0393072449f42a5854a09720f3c6b31f3e3e643618f9c8287079c1f341378d3e09940a1411b86222be450581ab05f2046c0758b050e3e365c1c0411b862226b45058af902364a7c09b847f151d046e1888b0b06222c1457c82f90236234a547c07315f5234e6958b04826f0c445858a0b05f22a3c1888b0b0e26282c469803f05f21a0c23d8aff160204dc0908a7123aa06d457b814d122e0cdc0b8835d130d2a3e394929914e204dc57f45779f162f845e9892d17b90d3e23290a309164dcc02b8055036a2ea219ec34f0aee2f645c9833d17a115de35c857706960d5c5e54a5f895212d45bd49dba65e45fa303c52b0c4903be30380ee906320c49b08a70906303f441849a9898e4cf24becb2f25dd25862f589498a66256249dc62f076a3782497c0b90c5e41a248ed12b1e063db204ec241045a0272479c45b18c9239e2c2906d00bd23461e68dea914f016485145d98ca23a9a2c1ca1526e510162a590a0830f14cc2a583d30b05046608c80550026061c0b7898287e740c41e5907486bf0fcc1af835915f10fce538835314ed098e38487652476234200dc01b114e07a40a4822101d6027c3c5921304c62bd41f98405081608c42ec83ff1fa6383c77393a11f6917667d58e071f423b7c2fb8da11a5d006e453878b03d2384c0a48fd9114e176411080eb0462006c7748d2f0efa1cbc2118425080a0f342fb8fb8914f07a47e543f3884621c41f9428d851a314c7b98e82902f1e2c02f41e983d2176417d47a188160f72126c6a723ad07a62ec905b0bb2052405c87210ca21a3431681e9015a1e840f792d50036096a0f4c1490e42194434686270c5a0ddc2ec80b90e12235c46d88e50f42093490a881703d202f400f93cc902f0ba4050809f24591e863288ba28e73247483746e38f4208f2352cb21233a2ca234ac0b911f9176604f80a1000e18cc3158263242605246f080b90bb21c8c43890fb0a3243dc57a886710562e8a2ecc231013e028490981491bc203ac2ec88b910ce413490492231746237425d90b503da28222ecc5d9058a03ac2118425000e18ac2ba8f492752484c0a48de115ea102c34a8e0901e6300c1ee4695814202e404f802d045a111c12d921503da0a0a2ecc0b901d6043c08693a904c6027c50a816f02da236402f85d883931e2c0e445bfa33a06c466e4205863a0812287c0d12362277a0a4c1490bd60284003918301d64ea428785bf0a62453c2ecc4230172030c22345bf821a33a20a4c5eb000e460c07581490a1f02e43378721084a108c47988e70e1105262f580a1000e14c404f858526f215fc8a78f4907b205240b8818b088f08b44be43b58172344a12cc31d268e0c6a12ac251236d07ae01b86e2829306440a4850e8037179400d41998102017a00dc5eb017203ac128819909fe140429b801b232a1aac82d820503e2017c90c81eb03ed081682d84851f9507c63c58fca83331c8c05c80eb0332001c0f8923b0c763f145298603146e348c2ec8f6683e3001c912819983321c8c90986950172098c46a88710db6189c12890fb01d643dc050809f03e2106486391e315e907c634a80eb083e07c445a89eb082a48b40c8818b1a3205c20f8c05f25c61562075cc9b0e4a13bc12c81f10836483c07580070d0618bc33f86710b7e095487d80a1013e44240b891af245a081212ac1f10836096464d800701d611ec0a38ce32116442490786270c5e0ed434186711e920bcc102c2fb15e903ae0758006832b081439840eb81d6065412940eb99361c94277825903e2106c0ca90fb275205c40c8826301d6294c12a40eb993607c420e84870e4a326c27781f10172483c9d482591e92098c36d921302e20644050814b01d610740ca90fb0836442423b914712c20c644a440eb94a616340758633056a02b40f982f484ab03b4223419583e209440f885c5083a0de405c8259193613bc3928007028e1a94319924b1e9205c436d92130db2252c0c881950d4e095412746e38a5224ba352c1f1000e48e464d85c504b213bc392924b02e2484c40b819504461cc477c8205054e2b321dac1470501095e39c851a83e307c405c841704b2326c2778725000e098c12b90fb275202840b886db102e06440a586a7082a0ed41d9801b090d095e9d481f104b2492c3928817193613bc0b88191082a3d244d480451582431436d86a5242606540a38007082e111412b85e30e7222d423d86330a621b8c11187311df208141538b8a8dc71cc410292510dc624ea0f8c259193613bc3928421114e11e41e6847f0172096c1bc89db211644240b880070db6484c9d48191029a297c31980ad0ab207c40f7814b01d6) (ReplayFast.packedGroup 6 0x36422d822f12ae01b42e5815d0106314206cc28513be02ec13680310096021c0279033010b1b14292845902c633d2036c04b010e013c3628045017617cc01f89df057a0a1422d822f12ae172c0ae82ab0106162c273404f808a021c05d89df057e330c098804f010a01b414c87ab0bd2360c40f406d8176021c2f9804b04da277c142831f0642280c7b783cb011a0d3462e404f810e277c22d804b04da00c405d80d9037e0a141588161009e01b43d1826b05320b441908a8f1eba2ffc793406d88b600c43ac87d7021201b44794161870603640df872d0e6e1d6442b87a902c10ac61c18051078e40a2098c08713be387c4ef808701760ac414c87a3057e330c025826d050a04c2158c04b01760c7c1908a031ead04c602285f3006203643ac8857021618940ae836101063d5c4cd8a26811b0f2c117408784620afc043818513be09b405d80d9050a40f4548907d19860f2c8c5845720f5021e1d8808700960afc15e82f9008a171c11880a70152024c0b884ef1b56089c17e4087857e40c415f907704da00fc15f808707860fcc72785330809021e4ef80bb057a0afc136804b050a2924293803101b2462c1cb815d0fae1e3c02280831ed22c044cd90568097012c15f900d1fd60ffc804404b810e02ec2f989df04da00fc1428fe914c6116c025900b20e625d44398c5d12ba436438687d702621e8c3b982988097021c7f48d5104da02ec4ef82850ab644347a5804b078e40040c38ff08097116c1c185f3006203640df8c5d12ba23cc86c83f702621f5c38687a3009609ac14c813f0e95021e87989df057e0af4043845911f1021e158815d0a4a02ec2f9826d13be0a1422e83c3010e0ca47f1858f1fce277c1368031017603640df83b1079a3f7c37d8fdd011a3d6a22ec0bb13be09b401f828508ba0ffc520808688bb0a144ef803f017609b4158815d0b460ca47f1858f1fce149405d85f313be09b401880d9037e0ec47ef8387011a14ec79887a518be1eb47f0845d2589168e2f98027010e3f9c7ee8329070a14fc6a488570b45021e1ff8d4b010d0ca60418f44810f14942f9803107ee23cc86c86bf0d761f5c04387d8856343cc29282b10b1e0ca405d85f313be09b401880d9037e0a147f383b11fbe0e1c046853b1e621eb442e85a390fe3f922c5c3cd0a87025c20580a5083e492c1f8453b870e023492644fd88164402194c525017617cc4ef826d037e0a141c1845b07fe207c62e87590bd20f0c1e5877710b614e4961865f24424012158c0bb0be6277c1368031050a0be4194845b18ba44541e3837107f60ac467b8d4325d23502194c5c71e890ac629285f3006206fc1c1845b12ae207c62e91150d7e1aec3ac875b0bd20f2c2d187a309fa216c14c86472586175c335854310c21ec43db919884db0ca4136803f056109b619489df017600fc15f85c704da38b41fd83b11c8109b614286c504da116c4ab85cb02ba01141fd94051bed09b63628df312b60c841368a8b1c4605744d74329817600fc4ef82bf1cb638ac29d8dff0652207c3ac87a3151e0a6229dc2bf007e396c4ef8e2b08b602ec2f98e21050a0c8414c87ab0f4601142f48857103e181c0ae836104da501471f432982ba020a158ce1704730ffc70e422f8072116c1fb41a186422a2a041c045045e020a0c2c15d046202a205dc2b101763e3c7bf83f907623e1205dc0bb07fa0ffc1d88f7a81773df41fd83b11f05021e62e895d03421e8c14c813f04d617cc06c81bf08b600e41c180bb0652163c3bb804b0e9614ec458404b8096021c39640bb8c8a0dc408f80d9037e00e41c187bb0f7a1ee43d98865030a20d46c0933f017614ec2ea858b047216f2545ca8b05312c061138321011a34420b0c45b02c11eb606c81bf0f5a0044135805105a22ffc7ee4a8f845e0c7c6e58501221529b60908c0490d745d47fd474b8e9621ac99f4a638a4a14ac7f44a49a482375422b9070944f172c136902082c314ac06c85f302c10fde1fb83229407442c1178e3683c71e3c3d185f303c5277e1d882bd044526be022899b846246224cbc59b2576372a4bac625230a21ca4adce17044e37ca49fc2e51fd908fe2dc823e90fb20dc43e48d3845a02a242cd2e526e50aae42c83fb07fa40ca136c2ab01b217cc13648b78bca109242cd01f07fe416236fc0890dbd04660448118901b148461742578192095a33ec0890cf91c0625d8996865b1c041964407897a101a3b5c05d14d907a617c81e882a305448e9470793be13d627084f48df70e1c631463f82de02245d4460b9176378a1adc1c706b5084e10980a8841b43b4106438f8a620e3a2a4c0b9135d0dde1bb8a0286e714c42a4401980320dca100c2011fdd08d605c8234866b02e419a42e38c7e0b8a196c60b0659101e0d691ee87c302dc0a083e102ca1dac3fb880f080e1bac42c46d79b1649fa359c1a1034606944cd469f804e42da2e8c35f16822c2c1a88a868a1f06c48ee850e8b934af48d844d9a2563c0c2ce43e39d3a3afc1ff8ebc8763011411889a4874700f4a094379807a26921bac3b112e2107a1a3c05125e24b2a18ac34712b50b1e16092ff022a03ac67e40ab8c1e1052023c231015625a415e8231011205b40b78047127e0c0a023d0f30462011c1294269916e4a9a023c2310086011c053424d8ba2289a023c0b90462)) (q (ReplayFast.packedGroup 6 0x13c0238177008621846de83fb1b1a26941108d4b21aa0aa43be91e10ffa0f1c191404f80aa01044308057009e255c3fe8323864650e41cf83ff1b6a369c03f843987f236521cfcdbd1b5a367c1fd818780fe3632027c055008200d4430852b00d21df43eb8873072e0f0c1e38ca902ee0c8c0278dbd1b5a36e41fd8961030e0e7c6c6404f8082015403483ff07f2371c0278d9512c20e7e02f859e864735fc156c3ff1b0905de4af8cd680af32d41ff8cbc80ab218426984d11ae2359c36183fd1ab2025c02a877d1032133c0ae8763014a02a465280450442250202ac8611ae2359c1fe8d59012e1b0c26984d100ae133c0ae8763014a02a46528055008a088442e8cc90f0e213a02bc8611ae2010440e881b0f0e216c02a804712b50156430872f1ae2359c1fe8d590d86010426b84d309a2329402a8d550816311c6228b831891015626b84d500a217dc1cf83a51ada0f0c29c84f910fe187c156865f24423322020c0b910c2134c26880411ae2359c63e86c300aa0ff46ac809706f2244449882211aaa057402b84cf194a206440e872f0f0e24744278ce52286332202bc4d309a205740b6816f099e155440c87e30ffa1644a1c81771abd01560208c7d1ace218422c844b1ac6329402a8d5e808321840208455089e116ca208c871b3e015666690af00ae015431f4041817221844ba8dbd190e010465a804719ae0fec6c680970ec605b40b780071a96166436282a9021a2fba020cdbd10c2134c01c83fb1b1a025c1bc8931122208840ae8d7f064636e41ec88a719d624743f587e70ebe1e1c400881f109e10e468d8cd71b3e14cc2e3804118cd25d61ff8c8f0f1636d24afc3ff19bd257665c804719b5256ea1d8cc892af0f1c44690cb11e5250e64383ff191d164604b80950b2125064278cc8927f0fec6d34925806a00e4634491d89ae13544d0409b88c6102c1dd8c4b013613bc26d459199f616446ac43c99ada0f2463e407f879a118c03f4323878a0c8c47cd0cb073923663c3881c91ab11ec394892488b7115422d8cb491630f141ce486190c23732446c4d709aa01441e3839e90c335dc1ff8dc2865b1bf419682f28e73218439c488ba53202a2438c2510c4921865ca8b85205d1ce639c902a909710740404227844e18e232ed0f70a1243dc32e87368f5708c42f287aa908704049868de6906b127c2078c788ff31bfc21891b28b47168c56b8b6706ae2cd22d1cb5316be26dc48a8b3487731fe41dc85a3029a448a415c1af27fd05ce5c58bef17d22f8c0b98bd48ff3136c1dd47c181d618e23dfc7d3280504ee03981a9104a209c3b08751027605fc1b047bd89b62f023ddca6728962afa3dcc7d1105217c221ec02d087a1f02252c1ed094914f629e82dc87df144c35483ee8ee71c3c3b947b1a202088a3d6c41716a5089e6748723044d1eae30282c48ab3484c2ac89c4864f43ac193813f15791ea659f919d16f10216042893e8f4f02147ac434f810a0d3a131c08504c501f6042807c8f27021448e45fd810a17f22a7c0850a9d03be04280ee8f1f021486f4777810a30323b2c08517d5128e04284a281db0214076475b810a29323acc0851799080604282008e97021460c421d810a087239bc085156d0e6e042839a871f02141c7472d810a3fba2c6c0850b191c2604293168df702147504593810a164a1f7c08507dd1ac604286b08d7f02147b646bb810a3d82359c0851c6119ae0428e108c1b02143064667810a222a26dc08509b5102604284088c8f02143b24625810a305a310c085180d181e0428c008c0b02145eb4441810a11022f9c085178d175e0428ac08b97021430245bd810a294a2d1c08513e5166604288d88b1702144c54555810a260a29dc08510e1149e04288d48a4b02143c940e5810a0392289c0850e110676042819c88bb02147574405810a22321fbc08502da46340b784da838b02140e2851287e7097c30880f7045d0f8e5988b4b169e243c50941e388ae078a1c1c19713a90d860d491e6869b07bc1294349835e02dc8df85148653212c64b8ae6859b155441542bf8e02297c5b740cb810a184c0658f58857b2cec4d98a1112862cda046cb511662284c389808c85634f6c5a884c116950a669338b30851f1bf47a642879282434213ccef30e7a3fa2136c62b0c661462135c01704f248b203fc40b00fd081e3008d2880070c8414785290d92163c1b387bf0f861e3c3c182070006074a107c2a7006e083a117c2cd001e0b22020c00f0081089e0428a3083c711541f141bf9d0a3a2c1ff8e88834319fc1814185849246da0b0c29b050e0a7472e4143948a0d644fd41318352457493441099852169c6124105896e1fe206cc541028502ee2e28c32811f285c4fb8105141502366ba918081131acc4d389fe810f19143334085a5ae08c4044808e81072b8c40b406d88c6338a027c00f12bd012e1ea8d62801f43cc05d80870096277c1368031050a013c29286c500da003c041818519e9003e36285250be6089c190858f0532078c3d3884310ae42542d786211a2215740078598810708c42e389df010e114c142826d017617cc025804f0d8a01b40468f4f0c12020c07f83488107171c4ef8087050a09b405d85f30096013c362806d011a00c40428f530d8a089c0d0406d8096021c02786c5017617cc01f89df050a) (ReplayFast.packedGroup 6 0x32aa04ec055008213546b18d271ace02746af846300da32b42218ce524c2343c1698b16813b35b40c181791992148c02a8d27013a329408980e71a1e0a2406f88032669044e02a8d2702f23324089829b1a7d044e6b6818302f2332499a877d0ffa037c089409d854204cc06d844d0fc901560c18179008201546b186831ada33241e682c71ace329404d8d5f064620143c3814881370f34020860108c601b404d843f003e03c48c390cf077d01560c18179022e36c4669805500b3366c02c84491b5901661e5809c80ab010402a8cb10086016202ac05510e632243eb8285052a426468b90e3061e0b441f38ce6822f060402083cd058e1a0c0c18219044a05dc65a8449022d08960c183cb02f232bc6678d9f08ae1cf46d383fb044a36249748cfe84330f3423184868307060c4a183a3000a1e2c6bd4183800a31f41d18d5482f334e4020417788a245044394149a66a0a9c69f41178082134c26a88730fae42643fe843501be035c64e8da905a20b7c08b41198a62152c21b406380c6007c021816d02de0e6a04ec521006a0e5c3ec883d0fc21e1c3eb87fd0de2134c0bc81830dce1354697809d086a10cc00584f919b222a42b3409d9a8a08a46d3405981d221ba02ac4571b59001602a80051b69015602a83ff000a36b202ac0051ac5012e02180e921520024053400580960f0c02c8005078e250c020803d1dda029c02a80a4800b00146ac81771ae101660258119000a02740bb8d58800b001402583c300b205241e483c5078e322a0a4c0410bfa19fc0a480a901d6122a0a4c0410bfa1804218805525ca111410088a50bce109202cc0970082012c49890c500aa016408cc39d1ae1016600281191ace025c86282211262057405c803d0762251c01f8cc919f634fc0018d0f01e6319c02c88f48233025c86280411262015404ec04b078a0462002c04b000a01046af83c5078e368c640803d1b4e0fec6c4893100aa2692027c93f1b11012e002804b1abe369c1ff8d9e80970104025814918fa013c3f587871ae205dc6ac83b11992027467d82251a5e35b4103c67f12c9027626a809d0b3608b467287e91aa505de1fe8d668293012c1eb8eed007a010430080a5029213bc851846526d215520a4c14907ae134461e8c43098e359a0a4c03d07ae3bb405284d309a203ac620842500eb1aa48ca4055829217f2025c78b00aa010403a82850096086464587eb0e921e1c0bb81d11a6e081c66d404b8082012c02a8075050a0b0c97083d509a613445a588a516910b0e02086830cfe34dc10c8c8b0fd61d243c381779b3a07444ae407580aa012c02086010c761a0c33f8d370432322c3f587491b3a32e4021920a80ab012c02086010a4214fc458872f10761e2c02a863b0cbe15a202ac055050a22c43f5878700ea4a1c6364075850a22c43f58787266a05dc02ac28511621cbc41d87d70fd61f143a4852100960104378817903061b9c26a820705860ae43c5892500aa0e5c028834f194206fc64e836b0cbe01d4639880d25c222a418686b90b8e0d941908c98869f22c43f5874918d6115c699405598d2015422b8c868097012c02085310303371c08cc3ff1b71012e02085350a021804458872f0fae046466f92650302365404b90f72202012c24c840f08ae101465e816f215106061fc8dbc82330fec1ff8d8d009722c4397883b0fae1fac3c387490a7e010429a85010c021bbc0bc81810dce10c487b910119ae125c24c840f00764994323840509de012c4a193351afa4dd4639404b87ae122a002c00500960464652404b869e00146b194350ffe429c1c080051ac60f0c02583d704310e0648e8ce507020104298843a8703247467284d71ada17dc6cc8c7c869f001408c8ca5089a359a08cc0051ac6046406f87ff214e2474672834f215a31f21a7c04109ae1354028804f25960e941e18d6d0a7235a208cc0f71a1e039c089411787ce3252089c041194a010c08b82bb1a1d001600284491b5a001422484510226037c3ff90a7069d044e65a8041008624d468d405788ca044a002c0050fae1cbc3fe888d123a22c4a1a83d8800b010426984d5073e50d406f84350866001406b84f70bde0e5c1e183c5078e046402b8c6918ea322c15d894c80af015c089c03d0702044a08cc0411962320c68b80431dda0aec08c8894873f1ffc853888d123a0e7c45883d987b20d3e458891d0082112c227867f07b649bc1a78c94889f32e48568cec889724744468c6f0896322c1e282188897112c020439f8ffe429c48e888d008201541ec839f191631bc225c53107aa10ee33f906c873f01543ff90a7123a0f5c1cf88a719d90e7e1eb891d114e33c41ff839e87b3320c6738db107b2229a21cc67f11cd0e7e020888d123a321c9378cea873b0f146e34323889a50d2154c40b168508661ce804f1915061e2a583cf25da010206fc5f901be10ea02ac3c511f236ba027c4d709aa50c2020c8610082013c02a8d711ace11642258d63194a357c0238cc9030e1df4a1d41878e5e061c1fe8d58830f03a402189a50ec601fc0048d55123a339202ac04f0082218422a844f08b651046de8d9f008e335c02a877d0e5e22341fd81871afd015686a8d4a809f0154027804702ee0c8c1ff84390086218426984d1134a1d8c110815d1aa21b1c15484cf11b20862191c0550082))) (q (q (ReplayFast.packedGroup 6 0x3ffc158408580b601ec020806d0e4e02a40ed82630d16316c4b48ae301064cbc17c83bf077a2bac20d8c090109076e054805b00f601040368419281e0084a0c8083265e0f045718aeb062501b646980b9012a00b439380a100da1064a0780212832020c550932f1b96086c1e085c504820c4c289832b194501b605c8095005a0284393841104c6144c44f868b18b61aac35a932f0c0e0c4c66583be808301ec4b4807b00b60f34208872704c60e8c12c806d262a144c02082c30d061c9c05c8375062640442f98ca280831a0c17c80b912d2317c2ab85f50f4a4c544b880ad0d5a2424020406d8e4e0a0428983cd0746017c346806d18be2b8c69c87a5154216f40e780a91e02224c0ed86b702ba0c7c77c8af50e62088c0ca829b1712083c5128b9113862e1c38991de85132bd40ca854484b31c9c131856f17821a243a592c72632017c840877680f717ac12c83a30e4e016c1318281082202e4144805f00f61a342ab8ae31a7218c4808889f052b1cc40ca92ee85131c9c02d825908220a541318311001e1a0c5ff9459233e08bc14482d386ea0b0e241841b07750a5602d872704b2098c154425980b61c9c1e68419281e0aa202dc7270172007402d8065129633bc02f82590622003c14a82c307560f3ca2c82d30d621ce2169c22f0c364a4c7fb935d0c090b0e677805b00ca017c14a80130a861ce212cc72700b60194677894b00be0a5494c8259055b19cc154c2810e7109664038727116e0c4c9a5825104b10a56032805b0e4e1a241e68683000e0a544b8812a852b0f3424184ef0836492c1dc42898172235c8c942818b2613f2131c6fd0c9e153a12cc651017214142b7924522b20efc00f874a844b144c3568708806700cc6f7421988ee104c1c142058c5a189c46d8f8683fb2c140fe8b0312262c2c260820483fb2c1c58284a904320894585869903f908963908977241a07aa10ccb05160e1c6c25484e3104e211c57085b9040a2c2c02689230ab625fc75382f91ecd08165838ae10b7212020fec5a714e20d7c26241eb8b8207ac53b8345164107ae1a88a7483c703f41a881be825704ac20f41d99d823b1a0e8ce29130a38920e3c0830ca210220c1c603030618cc0e3828103a2006c0a341d1830618cc026831c838f053490a81830c660134301825901d6006c102825d04a6090402f92df1c1209fa0c1c1830e4601340759213232a48346838f490aea071c96992dd22f20ad4011801b09463824152830317fe4f220e3c1830e4648346838f490c06071c90989c5009a18ec15a82f500360d320d0d0911b75060e0268603030618ea0c3c0b50a1d060e15a801b04b9060605c88d682f3136ca0740e78466009446d404d8c4e18b431787210172039c3559215009a1a0c131801b11b64dea026c0e7242a1aac1168095218a0134359830281cf06046cc80e702f10606073818102f3006c0d0817883030604073801b218a0244152418181ce02e4313862d0c5e1c8411692cd1b96025446d86a704c6431418140e78d02039c0bcc08304b9039e3408083017203ac0738b8f0d65039e340862f0c5a020c05c80ad02f21bfc116809f014202e488e8313005a07bc88f80e70aea111a0bcc08304b5001600287ec82ef00143ab4157800a1cfa0a9c005105d0526315863311c9045e209819c8227490452481e31d61037e6b986be81bb0cf439840a3809e1ab204eccd50be502167438f66810718b439380b90c4e01b4341867311ae1acc354807f8e6e1ce2036c7270c5e01b437e912b0d561aa439b807f04620944041878b0036021420c841d21d2431c8f18aee810b045404281bf004e4c92042ca99174e170203fc06d017218b4056862711ae01fc6cc83a30b8501fe31680b900da02b402f834d017218b403680ad0e4e189c46b912b00be155c35586fd113e18bc0ec86a90e6e1ae405480eb00fe11f457a819523c6055a03fc5d3083e01fc42080850137010c0534085a11e139c6f281011ba6379c2c781ea80ff0b6c1c68b9880db1c9c31680b90c4e235c323851313d21934477807f010a16741168095014649b40364085815224c412881f700bd01fe39380b911ae144c32689e900fe40dc00d8379060501fe326822d012a252c862806d83fa017a02cce271c92115c6ec4055810a1834312404f84a6173418940419236195a01ac68d1ae619449ab400d93a62f940668bf0801714c42de8518800b00140c3800a800b00146bf80051b0a0ffc6aa400b800a002c6aa8005001635fc00282ad0017060c0bc809d0082002c6d8805919a5002e020809d09ae002c6dc8da308920fe46c9840b16a5002e03683cd0082027402a818309ae0f2c154800b1b1a0fec6de400b879600d426b84d309aa013c224887319121f5c3f087d90fc61ff43a4883d086a10cc006800b09f613e403b83e920820c2c696406d879a010404e818302f2135c26984d519b6333c66b83cb02ee11246498043186e255461c8c3b0766102c0a94041813a060c0bc84d50082334c03f8cda808301046d681830082027426a83cd08c601b46dc4041813a01540c184d5008234c469b807f879a118c036c3cb168d010604e804100fe01b41ff8db480ff02740c180e901e6037c0e8807f0f060f2c3da8db11972347c656809b0266037467640df85420a2464e407f9aba115c1fc8cb100fe) (ReplayFast.packedGroup 6 0xb141379122805f14e402d85e504a21c9c02a85eb007a017c0248017046200841ee86470b2e230c20e83c30c523c046f0822d04420a1432f85d300c633bc9728859014a07d489982c5005e09bc03686230e6101b673281d30efe20f42b191d91ff1018e29c8221050a028450a82cd058a444c3498c7900c639945548e7f220a2f140c98c4c80c71f748f2403d8bd608c4a2c805b045a179402a808107ae5064326912b118600f439380b91a7a13641099109245e3824396405b80aa1064010819880ab015442c80b900b64b3c8c682c1000e2854159810d02da17ac110803f001e0c4417c8285002e1c9ca2c80630cee01b4046807b0906106c03e88e119aa2d145938026811b10748f2406d9e022164393865f0172174c03683c3083211f403e86f9131234240e6407d8eb64e441ae406d90b2001c00b872700f601b46858cb30ff21d6a03dc47b025501b607b81230119018e39383dd148e1a2ca1f92930c364a64325872d094236dc170405580b617ac1288221007e003c1888285002e1c9c32f80b90bca467c02a80830c6219cc34183dd148e018c8e281f50a72004c00e801f0cda1cb45a28e671d6625ac02c4063802e291c1ee87270cbe02e43b28cd50e6e4d2421f8b451cce267c1558b5116222ba45988b23155207941a08f3280ab17ac007945900b608bc00785e50e4e467c11685eb04a200fc18880170172015467792e503ea0a0c2e18cd51196193c33b90890226291c5a240558622016c116822f0d2617942f5825105f2005c393806314aa053493c8c610b864a4c19b89eb00aa13bc036406380b608b42f5803f001e0c4400b806307ba291c5698b4480c702e4393801700b60c442f2822f0c0a027c11686930142294417c805d090606d4a3b405d883a01b202dc5eb028e0c444a5805b00ba11f40978683083a1c9c17c85e50e5a19f4036405d80b600fc00b83dc80b71c9c054831100b6106c075805d0a224a640a3894b0e4e1a0c23d812f0cfa246c2f2872c80bb02a402d80eb08361c9c0a3894b007e0c4400b8a470d0619dc23d85e50a2604bc39685970cfa246c44985a280b71c9c054894b007e003c17c80170172107c45b884104a6463428d80c900b6291c34186770cd6168438491630d52125c080891b10862e7202dc2f900b61a0c33b866b17321c2435a849709c9016e00794590172016c3458ff7131a11ba02dc00f05f20ad44cb85171731015e02e8c76804317ac2f68251004201263468d730ca2456a010c5eb04a217b42f28083004201244ed876b03ee07e489889e900c213bc19640498bd600840e7841b0bca17b42de808304623c0411682510442005c32f85d3050a18c402b82c50886016c04f80a1249606d468e83f10e56090c8d689e911ba1adc02485890e62018c6e982db1bce379401b81d30f021dfc1558845107a16bc56785650d9204cc29f8e3480c73c0457a8ef90446215443c91e108a2115c721405b80ae33bc35f81f50b2e46b48ec873080af285442c40218bd6020c1188251002e17b42f2841f1082008402b82c5142a42a202bc5e50bda005c2f582510106107c01082bb00b6194402b405b845a17b40fb81f513d6142400f84750f55015e2f585e50bda005c1288083083e008415d8631108208c405c91ad04e2016c20a81910316017403e8ab300ad016e11282cd007a028402bd1d90d3d00864ed8aa10ed607dc0fc84150ca24e1400f8cef21ee18844c040198e3220aa00ac017079a106420e801905f200540548cef0bda08b4571831d0636008418d8007056a2aac23682a880432e94870802104de0b8c39c4021a3b228143ea915f14ee2ccc9398b40802b006417c8015083a0f3402b8021056a044c8f240578032005c18e4021883a00841e687070142027c00c82f9002a005c05c822f0c222b8c12887a9063624e4564864118fe2cdc4d985bf167500862f680211296106427e8097220e0a0428483c108d617fa010c3cd0e7100661e8805f079a2b8c181401588320f3442c816f0086006400a80a704a2032a00cc0b907ee025c39c4017802e010c00c83cd0832015c67792e5281e0084088941880af006420c83cd002e010c0b7816d02f2136c01094190582015c0cb87a680af21c433e40198e4e005c02b805b00c601ec0b7816d0032017c62f8deb08d2045a00cc01910ea051c33e831114c9006602180b9013e2b8c1fb8019062501ee42c801680c717ac393801700b60a0402180b90d16316c04182c1022a05bc0b6929f09b622dc20f8413128e03940778ab32926037202dc0b90c9a098c0318cee80833d9c1588041143614b48ce82bd168101064a9890714be04ec5b785f11671005e39380b90082005c011801f028e0e8c02d83cd04c62b8c02f868300f608bc042cac9062501ee1e6801f15c6017c34182f90bd603cc16983bf12e201b648d91e480b7010402d83a3028e007c00b87270bd6251c118945900da1a2ca1f864d04c64224121406d8e4e01041d1814715c60ab402f405b803e0e8c0a38727017217ac571805f06264d2c0e39457265e22ac1e040418bd601b4042841900b601ec020940f0042020c99783c101722acca0c872705020c4c6658f2123560372036c0b900b60214559807b008201b4393826305021a2c62d8083265e0efc1de841b0826177c17c8083054a118479091ab067a)) (q (ReplayFast.packedGroup 6 0xa4030800b0cf2258a005c00b0386049401480611565002e014823105da144c2a681c30016063c1748029246214c4056811b00c21ccc4b1867f058a09ec7cb40298bd600a439992f9060500a639a854d02261ccc08d808d022201841ea89491ad207ec2c2896f025a0494174865f04fa0b2c3608afb1dc2275c75d852f0052380208dc5eb04ba018407181970312070c559878e82270f4c98c41118a9a01840fd82e9236e0a14399824901e60a341428061236e0924079854d03f60ba43999117210503ce2a681c3071e089a078c1af016e1b948f440efa496442201cc03b175d00de01c8037261103968848af481bf2a7c08a81be81bb1d541b040c781e24da2060d46916f6131c5b040a5a6060c72051cc3114dd02764be92c925dd024e1b8836d06de2fda047ca230b4e287a046ce771cfa0ffc74040858aae01943334083975a28ac1868b9a80f708c403d82f90bd6020c84f805f05d6416c91c91da810701ec13882b9056e0be42f58053008a43c412985010b8a22cc6e5824f26fe0bac0f688dd23b6025c9eb8731044605ec126407b85f208c402389690af20b22036d38709090176511830d1681015e38f87112401014e17c805300ae02e4036805d0812194417d405d85f2014c026805c80db24bc6f0406382424d3a02ecd730bb223fc17d405783d20972029d05b0172219c17c81e92426094c12e8723000e060c31982f103de2712020c1ff047500f6105825c805f283c1808b0c80431bec75b4017803a2832006c727005e17ac010805312e6018c02e8053004200f4118822d0bca17ac128802f002e1c9c05c866b007e19dc020841f0b2e13bc23d83130a6e003466a860900ae0b7c17286df131e242448d83f5004e2f6a006c00d1f161cc2006cde70b42009c3628ba1001a0c52020c41b004219dc01e806300ba014c17c8231045a17942f58251005e005c39380b90a6e01b439b8415032e031c189807b0b86335417b821d21860864020407b83f228e416f850913e901b6029803d046217ac29b80170bca210420d80210cee00fc031805d045a0944110802f0e4e02e48728765155e01b4021811502de05b490588350f4d01b62e989090aee379c2d08dd3004e3794273858f193d018e029800680bb10640298021007a08c42f28251005e0174677811518ee107417c8727036e03bc4848f6680bb106401085e50bd6005c02e85970cd6018a02ec053083a008417c803d046208b42f285eb005e005c39380b90a6e090c189805d003e184c7b3890905be027202ec03d013e028405c802f0042014c1188313119e1064128814b0c4a05bc02e89090235017601e82510832027c05080b9005e00840298313119e052c312816f05f208b4443805c80a700842f580170d06014c031c03f07b9014e2f58083005e4cbc01086830bd6020c17c803d0bca094401780170e4e014c20d806d00f6428c031407b90821acc33980b90026007c06384150e123b54042406d8d060be48dc8063948e0ac2029c5eb002e00843418081148e107c3938083005e4a64029405b95f62d441a98b3080a704540299325037d00862f5802118b600bc328804880ab441c2ff404985f63f2a010c03d009210640108816809300f411885e50bd6094401787270f16017c0108049083a020c323859715ea01548f189ac80ab2bd461a94691899013e418808e807b17ac02d804f007a051c4a580170e4e0154851841f060621040538043148e018c04185bd0ce61acc036880928124d2424b892a80db051c6718b450a8e267a031c7270d1650fc32592a51689015601e801700a9016e027803d002e178445b8055a6ca0f72027c03d0e4e222a01ec02f0382051c05480170e4e02e49b2803d0d061a2498a805508fe106c075897110ea1794335872d0b2e246c0278511051e379c19e914a80ab00bc01e801700aa106423e85e510ea070498a86770d121a0c0a38727017219ac396804f0146149c14785f3067a246c484817280ab00bc0e0803d002e4c5420f88b71082015428d825280ab19dc34487270172013c112403da6ca252c02f8c1b0bd61c9c01e86710b7a020c9b2805f1296035435f802f038202a400b88750c7a0154872873705110156890833d249632148468a28805f17ac02a802f1296005c39380b90ada094c01e805b0f2602e402a802f0152094c00b856d007a016c12386530c6215e40418727028e252c33886470d2e4d94031806d0836073c0da85970e5a224c03d85cd2022023456a8c0b16a2284c59884b1136a16b40d491ec811b379c080925116aa21e203dc1fb0eb2494c891406d80c600bc05c80550ada00f433880170152094c02d86530c6215e439381471296107c420851b231a089438481ef0b61018e01780b900aa15b401e86470ce2094c00b805b0ca615e420c841d0b2e018c0f78635032a45ba031c5970c6215e40418727017215b4808829480b702e42b6805f0182431201ec94b0e4e037c9b2805e805f016c02a85eb1bc2094411885e504420a1400b87270cbe02e42e98f0128b200f402f804900420f0c20e88c307ba19c4323802f03ee4044356938527f6341c5fc8e65039a1dfc41e84f31ff21d1c4a78701189900be02d85e504a21c9c02a85eb007a017c0248017046200841ee86470b2e230c3148de1005e00740118093013e42ac0fa9133093e) (ReplayFast.packedGroup 6 0x251c2768417017201f402385371af205b404f8a150bfe0c6c7fa8ac881571a0c344804701d214dc04f86770d0e010c6bc80270172032c23f84210236043450a83f70155046e07480cb08fe05bc343842102da162c3418689008e14dc04f80070cee010c6bc802701720be490587a70c26183c41a840f0826032408d823503f22b240aa8ef90e622e8414b870504c1055657d8de71a1633e208dc0431af21a0c07480cb08fe05bc21080b90d12011c29b920b0c1e19ac3d3816d013e20d4309800702aa448a065c16d02de1a0c02380e9013e001c0218d79004e02e40e583f709b6482c3d38195185631e40bc80cb023621ec89141cb804e1a0c344804701d214dc04f86770d0e010c6bc80b90846072c0868a150157030c055875b081a0d72055c60f0156170c11241cb82de108c0238683000e010c6bc87a7032b03240ca4155845a05520cac0c1110207f2074c027008621d4053867d06223862013c0b90086009c0ca88cd08d2025c074851b083e0654096847d063503a60748252832b03a433e402781d205bc02180270f4e065c33e402788f20b1c0758ce101d205bc0e58eed012e02542eb846908ce0b5c0138b45130e065492840279bce009c08085a11a16228a0e5c0b912964632074c0b902da05bc02188fd033a07ec6b580e9044e11ec11b810d0186072c210423786320deca268236844f07ec2128d6b03f6072a074c0b911fa07ec0b7816d033a010c07480c3083e027c6b5804b03f611ec56541fb808635e423e831d021a002446241cb801a0c7450a8aca8123072c16e407b8d9e1efc43b4045808a029c04b8969001e2bd44b4800f008e011405380910152251c1528579129643bc27f81fb26aa01ea095c71f12a100ee1a2812a802f004c00b4033807600ca011c02304d508760078968842f111c12e4213870a0d1a0cdc507033507de25b83e083d30be455d415581720552076c0ed08b9066613782ee82b3056475c8e9908923ab20acd3fd08ae3c7205fc9c116b603345b6404180822cfc05f81f70331010605f81f703d22cfc0208b79144206ac5be8b810b4e1c74a2f83531612105c5ac89212516219c42881590ff62dca0fbc04116f203ac54281f7167e01045bc80eb150a069405f8b7d0e3a29843e889bf21fa13245b241e9842601045bc81e901d62a145a78b6509920e447f2421380822de40f480eb150a07de59f833f241e2cb20f4c0bf170207dc51080bf169e2df459f81e9137d066651081ab17022df40cc82118b4e03c20cccb81098e2d9209ec5a7098e03c697993d4817f2cfc0208b79017e2a140758b8101e22bc44df813d06a62c24a2f80b51442107420d904b16b252742dd82f910ce0e4c286413d937e02d40208b7901d62e043898a21035e29843e88753083a0d845a740f180822de405f8a8501d62e045108b3f137e06bc1288add042e1f443a9841d2096033a05fc0f115ba094405f8b81167e0d6438989bf23862bc205fcb3f01e22b7409e8b59137e01045bc825115e247cc3a687f7017e22945b9413d8082106c5bc40f1967e2d9426489bf00822de4078841b16b103c61aa891501e21dbc5b983df23562cb2020c199042226fc578813d170201042bd8a84842304f4020825103ed04f61098add167e04f40208a85034e1384108821d0f72083210ec2f920b6219c10cd39327ba196432a82d8842701045428213027a2df40208a85043220b444e42198fa646a459f421196ca2cb40208a851442455459f413d83321c8c0208a851202288459f8b6522aa24a45968b09091a1aac09e86331a8e219c9ee82111f8906660208a8515ba130c4818b3e80832cfc0208add03322e041ab8218843704b4252404184362e0459f804116120d4c10cd15f097a2d92020c04104b626fc59f821b17022d9425e91451a56517c0e08866808326fc0d8821b17020b54410879d167e08641288945125a2bc4a2f8353016a2c2443384b904de078402094928437138402987a883332cfc56e825d19a20664596407580ea097210cc2f9167e50345b24213897e2d920fbca21150a2cfc5c08b7d06b206ac26685a725e646f20f4c71d00e6487458e81e505f2329c12e81e9097207040f08af10b7214320f4cb2d1a2a22420f2c073293a05fc09841db943e26f40398b4c81bb2bb405a80dd256107364f28a8d1589071e8da835924561d9a0e1c0a1142a05bc3d341c1829a09bc43d4199a4ea060c246419381ce4f320c2c5a70ee505ee150829b037d00be0178b2082f30ef423e83c0827704ec94a41738e26511ca4b41478c662712097c70d10c61b3a095c13f24b9048e5fe8638823b06fc99c82a105163b4a08dc66b0909044e139822e8223045452d808c805300541ee4021998a1bcc62a400b80c250bc1748125025a00a401081130016046c08887330a9a15fc4b6853304fa0b2c57f411380c20952010c02900c20954088811d0226048c0108a3d17da2f6c5ea813113a10086030942f0e66002c01088d502260494005811b0e6625bc13e40218226002c08d8197031204ac09684830042140c4ac412b80c250ba091c1131292002c08d80610e660b2c174942e8227002c08d80610e6615340fd82ed05d22e5c164854d00c207ec092800b00521ccc08d808d0222070c0898aff01fe126c5598a968227230451e400b80c250bc03081850a62)))) (q (q (q (ReplayFast.packedGroup 6 0x2c17940d9898636ca066c4831f95032e260909281831c442608740814f1b8437585dc812b0d0c3558742807b00f42f1408b8e3a025418080a70f9e500c09081af06da02d40bb83250115029e05a871d0ea21e7c4238361102a08fc95888bf0b4a0362045c08b0e9e47ca045c71d0ec247cc3a887530f9e2144a01836d035e02d40908095060e029c0ab808b0f3a08fc180871d0b7222a49588927117e34443ca87910f8642941b383e702be04d2053c74d23e5025605a871d105501ee15a8cfc803b007403d8b07014e2cf400e8a1f16c6025458d811f00f62c1c08187131a75025600e8b6300f62c1c30e8a1f020626f40d480c1167a1c4c93e83070f9a1ebc157825f012a010418e938b21022daa04acb63143e007403d8b07167a24f4541927d0f9a1d8418380950206032c23f81db0271032e94f80948183007403d8b07014f0d4c59e4095803a2d8c03d8b07143e2ddc203882d0fa649f459e407b84ba007450f8b63014e2a0c04a807b1636032c02086170c8a03041828b71008e1a6409740cb943e01ec58d811f012a029c5418b3d2656007450f8b63137a06a442f87d11052101c5bb87cd0ec21c4c8ea918103b603dc23f841724962d5c0778e3316e101ee5b1801d00f62ddc04a918f1679030e050809f119101ee04a801d137a2cf438980c316561a6c02380cb05f2413432880cd0c2201ea066c7290d1a2e5c347873503b63872065c01d0d362cf438989bd143e06a45b1885f0f9620e4367889b0c22010418886510e521a345cb868f0e6a076c70240c3814e030c5414095814e2a0c00e8b3d06822cac04a80c38382096a04ac01d167a2d8c995809504062dda04ac095143e2c6c00e8b3d0e2626f490e8b4c812b029c541809500821ca405fc47f253102569958b1b003a2cf438989bd143e06a45b1865f0c2e39640608043012a2ddc5b881db11ee02fa060c01d137a287c0d48b6315720c1472c80f724962dda053ca1f16c6007459e80a71656071c0a08b710157496c12d40a7803a287c5b180a71679007659e8b7f01562a0c50f801d160e0d4406f401d967a2dfc0558a83143e2d8c00e8b7722aa45a46a38b2b15b60be410c932a803b2dfc060862f01562a0c5b18b8316e212cc06188d516d610a449d801d03b6020421f8e4281872dfc0558a8316c603043178b8316e212cc17c8b3d143e2d8c5bf80ab150603fc4de81a915622cac9e2941f22c9030659e8a1f16c62dfc0558a8301fe26f4020904d0e32351c5bb80c30636363c6b780c103b62dac9f388a516ae07dc5b840c3a09a3f2c060ca1f16c62cf45bf80ab150641340208d4716ee1c6407f8d8f1ade076c05fc47916d502ae0758b7700a6467459e40a7827e071a052c9ed133a0c344ee401d8a06142c6fe4013802600740f688e881374a140e64095860a1e2203ec58f0fb501d60d1818480bb27e45764047808e0174075807500a6479203ac04700ba03ac47684bb095e2dbc990908b00fa014c03a8e09007e006c12e82530e4617141008fca80eb03ac50e908b084e4c843548b3b00ea006c00393a9232a029435986110582096c020831b1b4a3d242ba80a116d2025c252843c80fb1aa40758b4b13762cec50e8d350082013436a405d808e030404a809b098e2d0451189c1029e06d405c805d16a202041c88073255634d402084ed08f62db405f812108362dfc12d81310b9e03247b8830701da067458581d1112604a41f6918c80bb06d420e8b7f00ba11fca51405d9682010402e841700f9026e04a80470182285c59a89b7013601049118d35168a10745b183490f59026e5b381b5294611fc5a2847b16ba1ca459a8713136e285c0a780b9019a48745a98b1508362d8c2d381e501ba0be42e780c901da06741b1889302520fb401680a104b9025604a8b67095e2dd204ac4c7096a2d7a03ec34916b5011e023897914fa13345b34047a1ea011c2648b61008e12dc26488a516bd011e53e84af14fe43d44528a808087219c18d8fca804f34344b34003800605bc0b680270172010c17c807d008e226404a831d28ba0c6c86e82b3021a28543058007159209440ce926301860afc57740958006026a023c07d0006009c05c816f0086029c02384f1063a0c6c37b8d79142a2b22023c047000605bc0b681c9004e02e40218423084a0f741c583f70f4d01f6023816f02da0724013809507ba009c03e40958006009c05c816d02de010c1fb84db1af235843d3920b01c6104c09383c1198e4a6c18940478006009c05c816d02de010c0558675008e19b446683cf022e1ef2023c0ab001a009c94f8095084a009c3408047008635e41498685001a4a7c0b680f705f20f0c1da833501960434188811b01d2285a08dc0b91b6e1b342e5843106b903a65d88a6d04d23052065c0f724161b345f6936d17ce117c51e40ab800605bc0b680b900860c7486e810d033a22cc95f40958006010c2474003815605bc2eb80030e66025404f85eb0b0a032c19c8422815705bc2eb80030e66027c04a8027253e003406584228007000c0b7816d0392009c01480aa8197178c12940ab813e0972001c09f008e02540b7816d0392009c0ae80431af2000a03ed29f001a1092001c51724a239346f48e491c0637e40018e1a804f009c03e806d801a01b203ec0ab063a09740558027090e0f5416084850086) (ReplayFast.packedGroup 6 0x1b6c28480b9856a18bc05c825a82b702f4054818325ca0ad4317862b0c66005412d81c5194604b40db824703de175c35d925502b6066c10f41c5817a18bc18d419b87d6108a0c1c0bd056a066a05ec0bd002a066c0c1860325ca02a413f822d225a064416f93a9042d066e355833324ea234a05ec015017a096a095ca5b14b206fa05ec31302564b9405e812d062e4c7c9d78a95033504ae0268183062d02e605c812a828f02e40a340f5817203d20d2c0b904d9066e05c8204832b02e4559418d817215620c2c0b90879052605c814882f302e48214175817216520b0c0b90735053e05c8376829702e486e413581722462098c0b90295042e05c88ea815b02e405641078172233a016c0b9005902563a180950db5038e8bd8deb075a2a22067c0cf11a9034670b82391c4101b61848040802b465407186a921ee034400a805315e900566778d9119de042c08380150152094406891950d52017c01481f5065e01b2083ccef021602a4006810701a2001c851805f15c6034c16d8a4725d6416a085c0d1000e465405c81310a6223c485188e6820f001c00280d1109602a420e805f15c6034c06bc047027103468ca86a9000e1c8c2f5800d01a24b94054828704a2035c15a86d9020e107420d810b228e034c5fd8487148d042e006831a820f001c06b863301a24b948ca86a90e461b6415a8285275217ac054822d04a20884677821d001a0be407190f7017243a408381f50ab2005460e83e318221cc2083c285228e01b408340d7801a0c72068c00d063a00fc00380b901c609b414285eb2752087409a8f0104a2088400185751e92060c075815d001a0be48ca86a921ee484c35c831b0e0e0bdc0f08ae303e6105455980d71df2088c3988033041e01243c287830bd21f0c0858369281a053c5dd80d1105621b438c8bbe829f4fd44f3890b139904d600391950d56038c6e58183001a02e4129812b863a0c6c88f826c801306d40a7800924c605c2004c17128ee00245d140dd8dae4c42069cb3101a603745a589b502561c6432f93df105504ae20d80b716850376006804081a7467400693de819f00140e740a5863a006a041c047200901a612080dc808707c43c580430bd617942f6905b05f644ac4f44043814a0034021808310962ecc5cf871900d20204516841902e9020e052800d0086020c0408995019d020e04083d708320294006804300d23f2c0298083176a3482052c0a503e1033e1eb8fca814b014c040800d1b32212c034841901a612e43838069241204ac2758135104e02943a880ce826b04ac27584bb104620b484988390fa6276453081610da6278a069c9371fe612ec09a40439b3200343c582510036010c25c884b00d23f2c06988b880871e2c02140d3a412011c069871f0e222d020b0c9e1185a058460f40d389c6209c41687510fa6034a0afc74702bd034e0d880d3016a2bcc573889115c905de59d946f167105d65cf89c711122eaa0b0c12b1a41057e4d9915f1375055e0c689f68237434c08d878309f621f20aac1a51109051e3928147000d04e6a549045079651f209ac999126e04ac849411d823a058404682a705223b42097c86b037d046e11486c50235049e30b9128824727c4365412184f606fa08cc2fb0e064e142a881e881e7467408a808d004b00943dd402f9ee20d0401740e98ac2010206fd1310ca2001495040dd845a094a049c9b315462cc2005c00b05e1016651183531415012601981d2800b081c00290011fc60ffc7fe4005840e009c7e58049078600142f581190a62453c2ad80dd00a601649078a0120b612e42be84891fe624dc25f923723ee40fc79e85b90741016606e9213040e009c7e58531000a17ac8a78059146e0bc417a81250179016602480dd040e009c7e5805307864be400285eb023214c48a780df01d2016415d809281d30ae404940599f960b14238805881bf2cd490b8ac281bb14c41038027000a03747e5812f0125037610380270a6200147e58123000a1d740494059933e399c02c8e950a523ce442a40af8b4e13048a840938bd6001401385310336219a024d1a3000b17ac0024025947e03fc0818a9c800b096c33780270a620014024802512b2048417a40258a62009c00280250093039c1248174804b081c33786790a6208cc01285730a4a1ab403f401f8192315a002c233004a037400286af0a4a092c124813905f604d2002d2f9040e009c879867906060014124942f0b7a007c14180f30b060b12002c5310cde08cc01280dd0ae6049c8798679004e081c02480af032e032412585250b7a0e3c34b86ad000a11cc46380e8800b024c2ad80df005e3dc400e8b13178a1c3c2db884d000a2cdc3248b0e81bf009c06f4049804e081c06e8049027308cc0128629181e071440940dd8a62256406e803d084103760138207010214c42c0854b12b219e406e83730c5e04e40aa916c81bb009c040853112b2037429885810a9619e4103916d03d218bc0aaca2f23b24a642124139804e037209ac027040e3f2a083d06f0dba14a408341318ae24652097c2bb0c6d049e31380e70a4d009e2f58833056a02e43408531229e4de418d80270243065c10b411b8a5245ca08bc00f06390086010808c806f00dc73140ed816e143a074c1d70589038e909853a81bf03741ea8fca81bb3f2c29884388017)) (q (ReplayFast.packedGroup 6 0x884022408d818a012a044c0e9003900360068088807b003401e401d801a007203ec00d14b901c60068bde80d300340474065801a085a02fc00d0531015e0068cc080ab003465f404f801a2fd2025c00d04b50116006825c8087003400e8c4902120d244f7403f801a1092015c00d084500a6006904c802b2a046958a76801b0034021803f001b17ac015800d008a00a400a80d3148e3ffc0a2831d0636107c025826f11324762025d05d20cd011602284190056012c20e82f9008e003400a8251174a013c4a28c4d1365013e59d80ab1375012e006802b022e011420e82f905fa011c02580691141012e0158045001a0c7418d841d009609bc447404b8096011420e800d00560be417e8015174a16b408b8f010786174c966809d04660344041931d1e69012e01582f9008a107417e800d06360b4408b8f01063a0f0c00a85d3054a309c0ec8191032e01c4305809d01050116006848b09de034c015841b002a0114001857501de492c7a4898f0096094404e87308097003400a80410e6202343a38d35159d0116069802b0836003400a8cef06360c740238139148223441dd8c1323b100cea3b819480570034019802b083a10640228707002a4f5c45c920900ae13ac076882d16660dfc5ad40458066017c015894b01aa10740228634805700cc181805f0bd60114015841b00ca094c12080d305b604049eb402b805600ce0198251002a012c9ef8419083a22e490480570b9203b404a8099176d012e02f8ae30bd6035a019c05f15c608c41168221002a2bd42f582db009600cc5e191010832034a019c8c10065012e04b804b0ec6015420781c2806700cc02785d3053e02b405b8eeb1dc23b7c7648edd0d8a01f205bc5d3016e3ebc08d8f92816f47842f58586815b3eb4774900723c102ae5dd8015001a006462c882a813302dc05a8bbd1776243c51a408981560972021c043050d01fe0f8804f9c0e384c1ff8e0e809b2d4453c8c97166100ee65d93430dda28ca01cc0b70209009605b89328017001c002872101721bf4354807f0c5a02e40128039002a002c313862f0d0611fc23d8a69004200ec12d82fb0c86053a01dc6a70d521aac37f803b01321dd420a84ef116a16340f4403b89ba095c12d4025804a0054211402580760054317804d004a109201dc7210db61aa401c8015001618bc0268721036e096c26f804f1d2900e6317804d0229002e05c862f009a1aac354800b153627445e78bd5002a007438e80f30fa21dc4563833f027e05a2005c00b0f6e1f24355862f009a005404480fd003a03d48d3400b8c5a02b435386a90d561a5c317804d0e42002c088811501fa03d40df80cd00760c9c12f80150242046434184f1031200e40bc4121954a292a08cc1151b0e0472005c6ab0c5e013400580fd822a04aa005c62f009a138431680ad0d521aac34b86fd0e4203d400582f92615002e08a81bf019a0c9c01d800b1526292a066ca5701fa2ab2005c25f0516420417880cd001607cc01287928223308c55f811503c6299a07ac33b06a22ab201dc03b24be2af2079ca9b02aa2f3a071c1a32451032e0ea8a6a818f14ac15140bd8e22032a05dc0c50435019603280e2803f173c00f409589c2061a046c047247901e608b8d5a80bb0d6c0ba4051834246c201cc1ef04b500de521817d1b65009633d8683079a0f5423f8037004a00e431e80bb0b7900e6313814f05f603cc0884025806e0454338867b0d060f5c1e683d508fa11fc01c8627004a096c20c818107de12748744025878601444c8802514b6017438f818680a3197c74f8e971bb63ae4028853f0a4215a441d82230e5e164c6ab82448073045431e81df017a16f408c808c806f045433d868307ae0f341ea847d08fe0f0c32f85030a6a18b40198095017a06fc0908079122e077421f8e9f006e3ae429f8038817b26440128a5b00ba17c441391a1233a1d4414e88150266050a04ac47f0e0e0f5c1e683d508fa197c04a8025001a296c4c8944f2686468445e8827053a1d44a108142812b048405e8095037d02f6110820b1e1e077474f8ddb1d72514473440b98e421b6a043d311104a21943d98717060a047c935808707e64a9a01cce6523fe056201bc03700723b9c14e8ef080730a9c1508f98806f39a40bd808c804f00e43178037090a00dc013801501d61c9467780a9045a031c05e898d0a261a9c05c40bd804e00dc01c862f0c66121c1e680bc818f03ac677862b0c66064c0a48c2b017b1c949d4818c807302f40758287017a03ac6778725114a18bc01b8027002a031c07a81451082051c384865d081e00e20a3c0bd01d603d4013803719de051400a80c70e4a10540c584f0828b102c39c40f5817a03ac01b88a519de1c94013801508420f74610855300fd031e1be8149084102f601f8027002a109421187a10e7100e61738216806f005412e8147017a0ad4315863305821a54050809f045a00dc84580f500720ecc1db9109015a49549d4859c8073484c23b4037828e027c050801501d602f415a92750c5e18ac31982c10c220be421380c70aea4ea40b8819f04b60c6c10b81ef03da02b492a89c9030a087c38583df003a01043528047006e1ba40bb820d1a561f445b787c7028a124201bcc7f213a2ce459d88690d464aa2019c039006600da0a3c0bd02b61c944698015028e) (ReplayFast.packedGroup 6 0x282200fd08104e249641d78194801f04940948194800b00ac0228005167601745a08047001e008c59c801f00ca012a011cb35000a013c59d401f8cbe000418e905b0c321f047eb400f800a2cec02e8b41008a00ec00e89b314ee01d41948b2124b62ce434c803900c500160238a11005600145a08023003a26cc8cb8825101600ec00f85a7268a2cdc1d39046800b00140078a76803f0e64011801d1366465c413884710461fd45a085a7124e2b9c28d83df0801001600e89b3232e209c3a8800501c62cca002c05f164204fc00e89b3232e208c3b6816501ee247c573815d00622ce402881eb23b22094405802b003e0fac0028b0f010e2842002c07701920114015865f0816020c4b29259000a08bc88c8b348107032c92a81ef0a9101de3158112803f011401d821f0a36007c1cc83a70752032c1ca81a502264952018c8df003a00ec1e189b311c6247c573805f1642465c410880f23760f7c9b5813f104e1d44411876d104a202c015871501c630fc06c816507ca2ccc01880b301b6146c3348399074e44ba02fc01d1366465c41388470ea2208c3b68825101600ec1e1802b0e2a237c471805f216a31845738b39013a05040718c3f01b205945998031016602c401e8077092a34041ef842701b62e3428d866908c20e64897407780621a7435080a70abe1de43b487450e7603e403b4051803a26cc0288b21001a2ce4041919710461db40488a77028205a2048c01d1366020c8cb8823107201140288b21001a2ce4025802b243e2d040938b34810701140288b21001a2ce402584ad095629dc90f8b4080a3007401587151366014453b813f220501464d981b1003a011c274882310724cf45a0800f803a26cc0d8804500562844029801b01ba003c0bf805080bf07fc02289b3003a082c05c8ae6807700ec05b8b40807700ec015865f00be468c04980811ca21b24041403b8056197c02f91a30126020472b402b805600fc4d98a1103520074023802b167602545a085a722a2048c28f856b0b6a16cc46f88e30786492430a8b348057007404a8b41136600ac590807514ee010439480bf166a007404a803b168100ae006802a80c7105c599402b81222cec015809516820244031409580160102031ca11003a26cc59d8b350e364c3c412880b1672129c0d480410ad6169c376906f00c611f459b409196722cd4027c01d00ba2d0404884171666013c6a7409180ba2d0400e803b9662024c04085a7072238aa007cb3505f21c6c98792a7104a040c07d88650002003c04888af166e26cc049806b00de237c47181ad0e36138402880ed007602c459982130e760e9c3c28849008e3c1a048c2f90e3626cc953810300024c3c4138847104a1ecc07d80410622237c47182f906362c3c32f806b00de1c6c09d81b100a20254058873b0f1a20fc04891f70bb61474331853d0ad1024637685b5012102e63718dba816f017401f40898112020a056c2c5023a0002055c29f059e0002038c133006d018620b8b50809f1fec428402b89c200fa012c1b5029a21ec938820b04ea1bfc012898f049e01840ca4025818a0652011c4e10055004618488bc80032be40088001082e2bf4000805d00462914000805d009e00444d68d2506922c2417c830108fe037c5e44023803a26b40d780248023000402e8b0b003a26b40088c9714e1004657f801d00222c24000807115f626b402e81af14162b8409e81e515ee008c0dd4071935a01c4000401180020174585801d0e3a26b400894030f9a1f3c432884715f6158452786ed15fe197c9ad866480232bec4d68d350002017402c400195fe00045668b0500222be4056905b1a5500460088af9015a02ac582800b016e272c4e98d2b22be0d0401189ce816f02ac57080ad160a007457c81b309d220b43e98515228a00440058af700470be455382fb0dfa008c00981948023004453840ad89762c12055c233009500460088b0900162be458281a7003a12fc274882d0fa646d4585409d8aba16d46794011960a2be46a3865f20b5000600e85ab008e2c1404e89ad0e3606c48cb897b22a2424c4128821104620b488d86ed0dd616dc2da85b31b661edc407879b0fea05f40bf80b1016600042008403070e0f2c29080b7015a124c1f4904f0fe61fc4055876904ca04dc00885fa815b0e1c05683e9209e1f8c3f887d70ed210bc1cb40b7837206f411540ad87121f5c1cb842d085643fa008c52107960e1c056878701564cd411581bd0642004405b83e90fde1f8c41b87d7018e23cc07040b789260e2442b80c6815b1fcc42e83e9018e124a055c7990f0e082499a822a813b2c142d489ad036202748cb91a512f64544091882322360d2c2da85b30a3e1e6c3fa80bd0182421c20180b100020e1c1e580ab045625ac30b8c88815706f41048797212a1f7c3bd8615072d027635c8a1881174a2493588970a8236fa038ca0b035202d42dc805d15f201c404582ff17c1022e1b08755277501c657c871d00ba282c32f80b500e201cc1b0929d0e9a0be43ce80cf047a169c0458bf0813338548408441189e10fa02ec04b114a0274022872501d6001c36d86a7015618cc0d2809925ca08c442c82c522f207bc02e40ab80161c94909809d0e6e416c57a409d800e002c013831c813308b402240978416012a032d24b142a1fe40858064811f))) (q (q (ReplayFast.packedGroup 5 0x12003c00f00ba001c0008021000a0c1c00e871d008e05ac00a400780360014047805d001e007400580410d220c34023800700fe009c4dd88fb15022ad4035806f003228143e687d102fa02d405882190f661dc40b2808b1631009e48780048037011400d8007804e001a010c00b014a0112008c08f15a9003e007802b007d003e007802d000a002c02c8acf0056287400e8a23239e27dc13b808f140e0534923813509ea01a4023894502460be402586111ae62a9a007c02d0082023c5038005005628744c9801d142e004445e802100020be40078867144627dc10c833f141d00b6002802b23422872015c04500ba00140168acf00b2288c00e8993192e00aa016c993035e288c00e8069008e03c2015c9f7005300940254023897e03fc01b402186da06c4388861726a612f48ce91a10246504441086610d7a17540a9401f800a4414017892d1ee1005e8da87d10f8e1dc41ac84cb0d3205cc0b3845310210036025800388fe01740228003040e08c4780822d0c720a1423c83d7011e005c972937319c6007c20b8e6500921df43d1802300420c6c03d82d11786440431c82850f621cc48ec831f001a099c04d8f8f14760fec7c14023800a055c45c8029192e439a00fc47925ca338c9b9847f14fa488c02e847f178618e414283c3082e44043d88af51df21cc40b1807b23c228ea00bc045045a0174001847f0c7206d404f80a1001e105c0328033018a039418d814b00f62412001c01f08fe11e402e80450462027c050822d001e005c00181e721cd007e23f84790786017404792e501524dcc118822d01560be403c831d0636178c11793510886007c8ec812e803f007431182790b4e010a00bc3d7015601e418e831b0296340c1178271116600b465b806701ce0f4c568400f808a00140368001003e468c17c8023003600a443388b927be003c0748089005600c432d9259202a005c0ca40318102468c62f8a46805702048d181991c9601cc56740238046007c17c88670916121c0da924b25be027c197944d01420212011c01f000a01b400082f9021a043c43380230916121c0da80090cb64b7c096832f002e155c09881608047007c8d1800500da0004086808127be05b40b7819509b6291a00fc00500da000404793d710ce007c086810f02da027c0b78195020e02340ce401f800a01b4000808f27ae219c029801f05f2008c242924b046202ac8d68bc321ee08543984023805200140368001011e4f5c9118053003e0be411880ad0886267c2d390e6803f0be404793d70052219c45c801f08f20f5c9048dbb104e1d4443382f9210209c404793d7117200148f981950176) (ReplayFast.packedGroup 4 0x6e0128000803300144e089a3271e26da00ac9b924b626c2006c00d003a002c00780050082005400c8045000e4a6437a841700962a9c00d8d2516b5006e002801d156a1f2c41c80471a4a169c3688b24801b002c0068019802a0114020801d001e001469a800716a2002c0d5807d008e012c07892af004a016a00ac01d001e01040028d35000e01340078007000a002c020801d002a349420b8b5a802b003c002800b0082005464b801c802b007469a8a791a4a105c53d401384de22ec0c78330801700540058001001e00140d5801d0e3a023c003804700320c048af8045002647644fe8097009608cc00d801f150e29cc2d3856b024609bc2d988831f1d007e0388c3e8037011c00e8f6b0b4e2a1c0118b668027003c00281ab002a001c00c830d0016006c025800105f20c040208021003e194400980c28043011c00e8277029a07041058aa710f62c7c0a886970dea169c05786cb0ab6184401a401b801e001400381ab002a0064023800b0002023c0af89ab178a07040254019803a011c274882d0fa622b400240158016000400780050356023c003801d00ae2dec4dd8ad9008e325c02580f11502253c0a681c104160cc48828b1904be214c28a811f0dda4ab2005c00f000a06ac003801d050a011c005805716f614b4078400b921a)) (q (ReplayFast.packedGroup 3 0x11c10840138096003400780050356001c00e85d123b2028c105801300360d6453985a70602047c42988ad12421bb43e68a7b0f66472c01e401b801a001c2e891d90146012c1058013002a002c002800f003a3dc400cc3491d522d6c0398060802f011c87e4015811e26ac00389c1001e00140d5801d136e012c00a91a70f9620e400b89a91361005e4e0925b00aa47ac4dc4015800e001400580150096023c4d589c106a6006c3a340158096003c00280071382268c0d5808f135626dc0e38017027e0052006c04b011e00344d580071382003c0028041061a002c0d5801d115a1f2c41c801900aa011c36890bd1362) (q (ReplayFast.packedGroup 2 0x1e0018015001e01cc00e8081008e169c7294003801a002c00981b5002a00140478007001e2b7c5b3804b008e005c17c83071ee2033c00080df00122db40018b75013210a40408b5100e6390a00bc0190039004e00a800f000a06ac003801d0026469c3e8801f002e2a1a00fc005001e06ac009801b803a) (ReplayFast.packedGroup 1 0x1e00140d580030036004c005800d0e5202fc002800306a600041a0800b0026001c00880291645)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27873 : (runProg 6 (evenMask 217) (s27873,get4 s27873 0) p27873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h70 h76 h84 h88 h94 h96 h98 h102 h104 h106 h110 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u104 (R u88 (R u70 Z395 70) 88) 104)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27873 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3703,(R (R (R Z7725 u44 44) u94 94) u118 118),(R u1 Z3 1)⟩,⟨Z1044,(R Z4917 u76 76),Z1044,Z1044⟩,⟨(R (R u38 (R Z1948 u6 6) 38) u40 40),(R Z5610 u106 106),(R (R u38 (R Z1948 u6 6) 38) u40 40),(R (R u38 (R Z1948 u6 6) 38) u40 40)⟩,⟨(R u113 Z2946 113),Z6806,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3884,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1286,(R (R Z5069 u20 20) u84 84),Z1286,Z1286⟩,⟨(R Z2289 u106 106),Z6007,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3112,(R Z7116 u118 118),Z3112,Z3112⟩⟩,⟨⟨Z474,(R (R Z4246 u20 20) u84 84),Z474,Z474⟩,⟨Z1400,(R (R Z5229 u20 20) u84 84),Z1400,Z1400⟩,⟨(R u113 Z2526 113),(R Z6330 u44 44),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3256 127),(R Z7254 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4696,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1631 u24 24),(R (R Z5312 u20 20) u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2696 u84 84),Z6590,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3491,(R Z7596 u98 98),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3758,(R (R Z7746 u98 98) u118 118),(R u65 Z27 65)⟩,⟨Z1076,(R (R (R Z4935 u20 20) u76 76) u84 84),Z1076,Z1076⟩,⟨(R u104 (R (R Z2079 u72 72) u102 102) 104),(R (R Z5733 u96 96) u106 106),(R u104 (R (R Z2079 u72 72) u102 102) 104),(R u104 (R (R Z2079 u72 72) u102 102) 104)⟩,⟨Z2987,(R (R Z6837 u94 94) u118 118),Z2987,Z2987⟩⟩,⟨⟨(R u70 Z290 70),(R Z4052 u76 76),(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1302,Z5114,Z1302,Z1302⟩,⟨(R Z2344 u110 110),Z6123,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3138 63),Z7142,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4356,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1452,(R (R (R Z5247 u20 20) u84 84) u96 96),Z1452,Z1452⟩,⟨(R u49 Z2544 49),(R Z6442 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3291 127),(R Z7290 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4749 u72 72) u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1788,(R Z5371 u96 96),Z1788,Z1788⟩,⟨(R u38 Z2756 38),Z6662,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3542,(R Z7643 u98 98),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,(R Z7788 u44 44),(R u65 Z64 65)⟩,⟨(R u88 Z1156 88),(R Z4976 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2131 u106 106),Z5779,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3018,Z6862,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4124 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1330,(R Z5175 u106 106),Z1330,Z1330⟩,⟨(R u38 Z2362 38),Z6174,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3192,Z7173,Z3192,Z3192⟩⟩,⟨⟨(R u15 Z622 15),Z4500,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1504,(R (R (R Z5267 u20 20) u84 84) u96 96),Z1504,Z1504⟩,⟨(R u49 Z2598 49),(R Z6499 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3335,(R Z7429 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z4783 u20 20) u72 72) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1817,Z5509,Z1817,Z1817⟩,⟨(R u127 Z2837 127),(R Z6698 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3601,(R Z7665 u118 118),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3858,(R (R Z7835 u44 44) u118 118),(R u65 Z128 65)⟩,⟨Z1236,(R (R Z5010 u76 76) u96 96),Z1236,Z1236⟩,⟨(R Z2214 u44 44),(R Z5935 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3080,(R Z7042 u94 94),Z3080,Z3080⟩⟩,⟨⟨Z429,(R (R (R Z4210 u20 20) u84 84) u96 96),Z429,Z429⟩,⟨Z1370,(R (R Z5208 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2454,Z6230,Z2454,Z2454⟩,⟨(R u63 Z3232 63),Z7229,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z683,Z4628,Z683,Z683⟩,⟨Z1520,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1520,Z1520⟩,⟨Z2664,(R (R Z6550 u44 44) u98 98),Z2664,Z2664⟩,⟨Z3434,Z7467,Z3434,Z3434⟩⟩,⟨⟨Z917,(R (R Z4857 u72 72) u96 96),Z917,Z917⟩,⟨(R u38 Z1873 38),Z5550,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u104 Z2891 104),Z6752,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3641,(R (R Z7691 u94 94) u98 98),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3718,(R (R Z7729 u94 94) u110 110),(R u1 Z7 1)⟩,⟨Z1049,(R (R (R Z4922 u20 20) u76 76) u84 84),Z1049,Z1049⟩,⟨(R Z2002 u40 40),Z5650,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2955 113),Z6820,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z3984 u20 20) u72 72) u84 84),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1290,Z5074,Z1290,Z1290⟩,⟨(R Z2293 u76 76),Z6018,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3117,(R (R Z7124 u94 94) u110 110),Z3117,Z3117⟩⟩,⟨⟨Z483,Z4264,Z483,Z483⟩,⟨Z1407,(R (R Z5233 u20 20) u84 84),Z1407,Z1407⟩,⟨(R u113 Z2530 113),Z6346,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3263 127),Z7262,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4712,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5330,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,Z6607,Z2700,Z2700⟩,⟨Z3498,(R (R Z7623 u44 44) u110 110),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R Z7758 u98 98),(R u65 Z31 65)⟩,⟨Z1094,(R (R Z4941 u76 76) u96 96),Z1094,Z1094⟩,⟨Z2084,(R (R Z5737 u96 96) u106 106),Z2084,Z2084⟩,⟨Z2995,(R (R Z6844 u98 98) u110 110),Z2995,Z2995⟩⟩,⟨⟨(R (R (R u70 Z297 70) u72 72) u102 102),(R Z4072 u76 76),(R (R (R u70 Z297 70) u72 72) u102 102),(R (R (R u70 Z297 70) u72 72) u102 102)⟩,⟨Z1306,(R Z5127 u96 96),Z1306,Z1306⟩,⟨(R u38 Z2350 38),Z6138,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3153 127),(R Z7158 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4428 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1471,(R (R Z5254 u20 20) u84 84),Z1471,Z1471⟩,⟨(R u49 Z2548 49),Z6458,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3296 127),(R Z7332 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4761 u72 72) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1797,Z5381,Z1797,Z1797⟩,⟨Z2768,Z6670,Z2768,Z2768⟩,⟨Z3559,(R (R Z7648 u98 98) u110 110),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z88,Z3823,(R Z7793 u110 110),Z88⟩,⟨(R u88 Z1162 88),(R Z4981 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2141,(R Z5822 u106 106),Z2141,Z2141⟩,⟨(R u63 Z3037 63),(R (R Z6874 u44 44) u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4188,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1337 u94 94),Z5186,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u38 Z2366 38),(R Z6195 u98 98),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3197,Z7190,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z645 79),Z4512,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1508,(R (R Z5272 u20 20) u84 84),Z1508,Z1508⟩,⟨(R u113 Z2622 113),(R (R Z6518 u94 94) u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3359,(R (R Z7440 u94 94) u110 110),Z3359,Z3359⟩⟩,⟨⟨Z864,(R Z4797 u72 72),Z864,Z864⟩,⟨Z1828,Z5520,Z1828,Z1828⟩,⟨(R u127 Z2847 127),Z6706,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3614,Z7677,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,Z3863,(R Z7839 u110 110),Z141⟩,⟨Z1257,(R (R Z5041 u76 76) u106 106),Z1257,Z1257⟩,⟨Z2224,Z5959,Z2224,Z2224⟩,⟨(R Z3095 u44 44),(R Z7049 u110 110),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4222 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,(R (R Z5212 u20 20) u84 84),Z1381,Z1381⟩,⟨(R Z2478 u40 40),(R Z6278 u110 110),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3237 63),(R Z7236 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z695 u6 6),Z4638,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1526,(R (R Z5299 u20 20) u84 84),Z1526,Z1526⟩,⟨(R Z2671 u20 20),(R (R Z6556 u98 98) u110 110),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3446,(R Z7482 u44 44),Z3446,Z3446⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z4884 u72 72) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,(R Z5567 u106 106),Z1897,Z1897⟩,⟨(R u88 Z2903 88),(R Z6759 u44 44),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3649,(R (R (R Z7695 u94 94) u98 98) u118 118),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R Z7735 u98 98),(R u1 Z18 1)⟩,⟨Z1058,(R (R (R (R Z4926 u20 20) u76 76) u84 84) u96 96),Z1058,Z1058⟩,⟨(R u104 Z2009 104),(R Z5665 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2965,Z6826,Z2965,Z2965⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4012 u72 72),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1294,Z5088,Z1294,Z1294⟩,⟨Z2317,Z6026,Z2317,Z2317⟩,⟨Z3121,(R Z7129 u98 98),Z3121,Z3121⟩⟩,⟨⟨(R Z506 u76 76),Z4298,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1424,(R (R Z5237 u20 20) u84 84),Z1424,Z1424⟩,⟨(R u113 Z2534 113),Z6414,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3267 63),(R Z7278 u44 44),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4733 u72 72) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1723 38),Z5336,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2719 49),Z6618,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3519,(R Z7629 u110 110),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,(R (R Z7762 u44 44) u98 98),(R u1 Z37 1)⟩,⟨(R u88 (R u70 Z1114 70) 88),(R Z4951 u76 76),(R u88 (R u70 Z1114 70) 88),(R u88 (R u70 Z1114 70) 88)⟩,⟨Z2102,(R Z5750 u96 96),Z2102,Z2102⟩,⟨Z3006,Z6850,Z3006,Z3006⟩⟩,⟨⟨(R u15 Z302 15),(R Z4092 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1316,(R Z5138 u96 96),Z1316,Z1316⟩,⟨Z2354,(R Z6151 u44 44),Z2354,Z2354⟩,⟨(R u127 Z3164 127),(R (R Z7163 u44 44) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z576,Z4452,Z576,Z576⟩,⟨(R Z1494 u94 94),(R (R (R Z5258 u20 20) u84 84) u96 96),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2569 113),(R Z6475 u44 44),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3319,(R (R Z7343 u94 94) u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4772 u20 20) u72 72) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1808,(R Z5402 u106 106),Z1808,Z1808⟩,⟨Z2806,(R Z6679 u44 44),Z2806,Z2806⟩,⟨Z3572,Z7652,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,(R Z7804 u110 110),(R u1 Z92 1)⟩,⟨(R u88 Z1212 88),(R Z4988 u76 76),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2145,(R Z5847 u106 106),Z2145,Z2145⟩,⟨(R u127 Z3051 127),(R Z6878 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),(R (R Z4196 u20 20) u84 84),(R (R (R Z377 u6 6) u24 24) u40 40),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨Z1341,(R (R Z5196 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6214 u44 44),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3201,Z7215,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z656 79),(R Z4548 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1512,(R (R Z5276 u20 20) u84 84),Z1512,Z1512⟩,⟨(R u113 Z2633 113),(R (R Z6527 u94 94) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3395,(R (R Z7448 u44 44) u98 98),Z3395,Z3395⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z4819 u72 72) u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z1851 104),Z5531,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2855,Z6736,Z2855,Z2855⟩,⟨Z3618,(R Z7681 u44 44),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z154,Z3874,(R (R Z7845 u44 44) u110 110),Z154⟩,⟨Z1264,(R (R Z5059 u20 20) u84 84),Z1264,Z1264⟩,⟨Z2237,Z5970,Z2237,Z2237⟩,⟨Z3100,(R Z7102 u44 44),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4230 u20 20) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1389,(R (R Z5220 u20 20) u84 84),Z1389,Z1389⟩,⟨(R Z2503 u110 110),(R Z6287 u118 118),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u63 Z3244 63),(R (R Z7244 u94 94) u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4648,(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5304 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2679,(R (R Z6563 u98 98) u118 118),Z2679,Z2679⟩,⟨Z3456,(R Z7567 u94 94),Z3456,Z3456⟩⟩,⟨⟨Z962,(R Z4894 u72 72),Z962,Z962⟩,⟨(R Z1919 u102 102),Z5576,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2920 49),(R Z6782 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3668,(R (R Z7703 u94 94) u118 118),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3742,(R Z7740 u98 98),(R u65 Z22 65)⟩,⟨Z1070,(R (R (R Z4931 u20 20) u76 76) u84 84),Z1070,Z1070⟩,⟨(R u104 Z2062 104),(R Z5692 u106 106),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2978,(R Z6830 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z232 65),(R Z4032 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1298,Z5105,Z1298,Z1298⟩,⟨Z2339,Z6111,Z2339,Z2339⟩,⟨(R u63 Z3127 63),(R Z7134 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4324,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5243 u20 20) u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2540 113),(R Z6434 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3271 63),(R (R Z7285 u44 44) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4738 u72 72) u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,(R Z5363 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2744 113),Z6626,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3525,(R (R Z7639 u94 94) u110 110),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,(R (R Z7766 u98 98) u118 118),(R u1 Z44 1)⟩,⟨Z1148,(R Z4967 u76 76),Z1148,Z1148⟩,⟨Z2108,(R Z5768 u106 106),Z2108,Z2108⟩,⟨(R Z3014 u106 106),Z6855,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4108 u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1323,(R Z5147 u96 96),Z1323,Z1323⟩,⟨Z2358,Z6159,Z2358,Z2358⟩,⟨Z3177,(R Z7167 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R Z589 u44 44),Z4482,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1499,(R (R (R Z5263 u20 20) u84 84) u96 96),Z1499,Z1499⟩,⟨Z2594,(R Z6486 u118 118),Z2594,Z2594⟩,⟨Z3324,(R Z7365 u44 44),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4779 u20 20) u72 72) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1812,(R (R Z5457 u96 96) u106 106),Z1812,Z1812⟩,⟨(R u63 Z2815 63),(R Z6691 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3591,(R Z7658 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R Z7812 u110 110),(R u65 Z117 65)⟩,⟨(R (R u88 (R Z1232 u72 72) 88) u96 96),(R Z5001 u76 76),(R (R u88 (R Z1232 u72 72) 88) u96 96),(R (R u88 (R Z1232 u72 72) 88) u96 96)⟩,⟨Z2155,Z5871,Z2155,Z2155⟩,⟨(R u127 Z3062 127),Z6882,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4204 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1356,(R (R Z5204 u20 20) u84 84),Z1356,Z1356⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6222,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R (R Z3226 u94 94) u110 110),(R Z7223 u110 110),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R u79 Z660 79),Z4572,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1516,(R (R Z5290 u20 20) u84 84),Z1516,Z1516⟩,⟨Z2645,(R Z6539 u98 98),Z2645,Z2645⟩,⟨Z3412,(R Z7452 u98 98),Z3412,Z3412⟩⟩,⟨⟨(R Z912 u84 84),(R (R Z4838 u72 72) u96 96),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u104 Z1863 104),(R Z5541 u96 96),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6743 u44 44),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3633,(R Z7685 u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3880,(R Z7850 u110 110),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1273,(R (R Z5063 u20 20) u84 84),Z1273,Z1273⟩,⟨Z2273,(R Z5986 u94 94),Z2273,Z2273⟩,⟨Z3108,Z7110,Z3108,Z3108⟩⟩,⟨⟨Z460,(R (R Z4238 u20 20) u84 84),Z460,Z460⟩,⟨Z1394,(R (R (R Z5224 u20 20) u84 84) u96 96),Z1394,Z1394⟩,⟨(R u49 Z2515 49),(R Z6310 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3250 127),(R Z7249 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4676,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5308 u20 20) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2687,Z6578,Z2687,Z2687⟩,⟨Z3465,(R Z7587 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R Z966 u84 84),(R Z4906 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1929 38),(R (R Z5601 u96 96) u106 106),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2932 49),(R Z6788 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3682,(R Z7720 u94 94),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3704,(R (R Z7726 u44 44) u94 94),(R u1 Z4 1)⟩,⟨Z1045,(R Z4918 u76 76),Z1045,Z1045⟩,⟨(R (R u38 (R Z1950 u6 6) 38) u40 40),Z5611,(R (R u38 (R Z1950 u6 6) 38) u40 40),(R (R u38 (R Z1950 u6 6) 38) u40 40)⟩,⟨(R u113 Z2947 113),(R Z6813 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3885,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1287,(R (R Z5070 u20 20) u84 84),Z1287,Z1287⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6011 u44 44),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3113,Z7117,Z3113,Z3113⟩⟩,⟨⟨Z475,(R (R Z4248 u20 20) u84 84),Z475,Z475⟩,⟨Z1401,(R (R Z5230 u20 20) u84 84),Z1401,Z1401⟩,⟨(R u113 Z2527 113),(R Z6334 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3257 127),(R (R Z7255 u98 98) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4700,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5327,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2697 u84 84),(R Z6594 u118 118),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3493,(R Z7608 u110 110),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3759,(R (R Z7754 u44 44) u98 98),(R u65 Z28 65)⟩,⟨Z1081,(R (R (R Z4936 u20 20) u76 76) u84 84),Z1081,Z1081⟩,⟨(R u104 (R (R Z2080 u72 72) u102 102) 104),(R (R Z5734 u96 96) u106 106),(R u104 (R (R Z2080 u72 72) u102 102) 104),(R u104 (R (R Z2080 u72 72) u102 102) 104)⟩,⟨Z2989,(R Z6840 u98 98),Z2989,Z2989⟩⟩,⟨⟨(R (R u70 Z294 70) u72 72),(R (R (R Z4054 u20 20) u76 76) u84 84),(R (R u70 Z294 70) u72 72),(R (R u70 Z294 70) u72 72)⟩,⟨Z1303,(R Z5116 u96 96),Z1303,Z1303⟩,⟨(R Z2345 u110 110),(R Z6130 u98 98),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3140 63),(R Z7147 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4360,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1453,(R (R Z5248 u20 20) u84 84),Z1453,Z1453⟩,⟨(R u49 Z2545 49),(R Z6450 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3292 127),(R Z7292 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4751 u20 20) u72 72) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1789,(R Z5372 u96 96),Z1789,Z1789⟩,⟨(R u38 Z2761 38),Z6663,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3553,(R Z7644 u98 98),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3810,(R Z7790 u44 44),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u88 Z1158 88),(R Z4977 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2133 u106 106),Z5785,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3024 63),(R Z6870 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4152,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1334,(R Z5176 u106 106),Z1334,Z1334⟩,⟨(R u38 Z2363 38),Z6182,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3194,(R Z7177 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z630 15),Z4502,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1505,(R (R Z5269 u20 20) u84 84),Z1505,Z1505⟩,⟨(R u49 Z2607 49),(R Z6503 u94 94),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3351,(R Z7432 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4785 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1818,(R Z5510 u96 96),Z1818,Z1818⟩,⟨(R u127 Z2840 127),(R Z6699 u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3602,(R Z7674 u110 110),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3859,(R Z7836 u44 44),(R u65 Z129 65)⟩,⟨Z1248,(R (R Z5011 u76 76) u96 96),Z1248,Z1248⟩,⟨Z2217,Z5943,Z2217,Z2217⟩,⟨Z3086,(R Z7043 u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4211 u20 20) u84 84) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,(R (R Z5209 u20 20) u84 84),Z1371,Z1371⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6254 u98 98),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3233 63),Z7230,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z690,Z4630,Z690,Z690⟩,⟨Z1521,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1521,Z1521⟩,⟨Z2668,(R (R Z6551 u44 44) u98 98),Z2668,Z2668⟩,⟨Z3436,(R (R Z7479 u44 44) u110 110),Z3436,Z3436⟩⟩,⟨⟨Z934,(R (R Z4858 u72 72) u96 96),Z934,Z934⟩,⟨(R u38 Z1879 38),(R Z5559 u106 106),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u88 Z2892 88),(R Z6753 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3642,(R (R (R Z7692 u44 44) u94 94) u98 98),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R (R Z7730 u94 94) u118 118),(R u1 Z9 1)⟩,⟨Z1051,(R (R (R Z4923 u20 20) u76 76) u84 84),Z1051,Z1051⟩,⟨(R u104 Z2004 104),(R Z5653 u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2956 113),Z6821,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z211 1),(R Z3992 u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1291,Z5076,Z1291,Z1291⟩,⟨(R (R Z2294 u76 76) u106 106),Z6019,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3118,(R (R Z7126 u94 94) u118 118),Z3118,Z3118⟩⟩,⟨⟨Z484,Z4268,Z484,Z484⟩,⟨Z1410,(R (R Z5234 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u113 Z2531 113),Z6402,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3264,(R Z7267 u44 44),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z744 79),Z4716,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5333 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2701 49),(R Z6610 u44 44),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3500,(R (R Z7625 u44 44) u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R (R (R Z7759 u44 44) u98 98) u110 110),(R u65 Z32 65)⟩,⟨(R (R Z1099 u6 6) u24 24),(R Z4944 u76 76),(R (R Z1099 u6 6) u24 24),(R (R Z1099 u6 6) u24 24)⟩,⟨Z2089,(R Z5747 u96 96),Z2089,Z2089⟩,⟨Z2998,(R (R Z6846 u98 98) u118 118),Z2998,Z2998⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),(R Z4076 u76 76),(R (R u70 Z298 70) u102 102),(R (R u70 Z298 70) u102 102)⟩,⟨Z1307,Z5128,Z1307,Z1307⟩,⟨Z2351,Z6139,Z2351,Z2351⟩,⟨(R u127 Z3154 127),(R Z7159 u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4432,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1491,(R (R Z5255 u20 20) u84 84),Z1491,Z1491⟩,⟨(R u49 Z2549 49),Z6462,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3298 127),(R Z7333 u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4768 u20 20) u72 72) u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1798,Z5393,Z1798,Z1798⟩,⟨(R u38 Z2769 38),(R (R Z6674 u44 44) u110 110),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3560,(R Z7649 u98 98),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3826,(R Z7794 u118 118),(R u1 Z89 1)⟩,⟨(R u88 Z1165 88),(R (R Z4984 u76 76) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2142,Z5824,Z2142,Z2142⟩,⟨(R u127 Z3045 127),(R Z6875 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4190 u20 20) u84 84),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1338,Z5189,Z1338,Z1338⟩,⟨Z2367,(R Z6196 u98 98),Z2367,Z2367⟩,⟨Z3198,(R Z7192 u98 98),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z646 79),(R Z4522 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1509,(R (R Z5273 u20 20) u84 84),Z1509,Z1509⟩,⟨(R u113 Z2623 113),(R (R Z6519 u94 94) u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3366,(R (R Z7442 u94 94) u118 118),Z3366,Z3366⟩⟩,⟨⟨(R Z885 u20 20),(R Z4799 u72 72),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1834,(R Z5521 u96 96),Z1834,Z1834⟩,⟨(R u127 Z2849 127),(R Z6710 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3615,(R (R Z7678 u44 44) u110 110),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z146,Z3864,Z7841,Z146⟩,⟨Z1259,(R Z5052 u76 76),Z1259,Z1259⟩,⟨Z2229,Z5962,Z2229,Z2229⟩,⟨(R Z3096 u44 44),Z7052,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4224 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,(R (R Z5214 u20 20) u84 84),Z1382,Z1382⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6279 u110 110),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3238 63),Z7237,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z697 u6 6),Z4640,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1553,(R (R Z5300 u20 20) u84 84),Z1553,Z1553⟩,⟨(R Z2672 u20 20),(R Z6558 u98 98),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3451,(R (R Z7484 u110 110) u118 118),Z3451,Z3451⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z4885 u72 72) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1911,(R Z5568 u106 106),Z1911,Z1911⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6761,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3651,(R (R Z7696 u94 94) u98 98),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R (R Z7736 u44 44) u98 98),(R u65 Z19 65)⟩,⟨Z1059,(R (R (R Z4927 u20 20) u76 76) u84 84),Z1059,Z1059⟩,⟨(R u104 Z2010 104),Z5671,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2968,(R Z6827 u118 118),Z2968,Z2968⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4018 u72 72),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1295,Z5102,Z1295,Z1295⟩,⟨Z2318,Z6103,Z2318,Z2318⟩,⟨Z3122,(R Z7131 u98 98),Z3122,Z3122⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4300,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5239 u20 20) u84 84),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2535 113),Z6418,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3268 63),(R Z7279 u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R (R Z4734 u20 20) u72 72) u76 76) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1729 38),Z5339,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2738 113),Z6619,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3521,(R (R Z7633 u94 94) u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3769,(R (R Z7763 u98 98) u110 110),(R u1 Z38 1)⟩,⟨Z1129,(R Z4952 u76 76),Z1129,Z1129⟩,⟨Z2104,(R Z5751 u96 96),Z2104,Z2104⟩,⟨Z3009,(R Z6851 u44 44),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z305 15),(R Z4098 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1317,(R (R Z5141 u96 96) u106 106),Z1317,Z1317⟩,⟨Z2355,(R Z6154 u110 110),Z2355,Z2355⟩,⟨(R u127 Z3165 127),(R Z7164 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z579,Z4456,Z579,Z579⟩,⟨(R Z1495 u94 94),(R (R (R Z5260 u20 20) u84 84) u96 96),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2571 113),(R Z6479 u110 110),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3320,(R (R Z7348 u44 44) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R (R Z4773 u20 20) u72 72) u84 84) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1809,Z5413,Z1809,Z1809⟩,⟨(R u63 Z2808 63),(R (R Z6682 u44 44) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3575,(R Z7655 u44 44),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3832,(R (R Z7808 u44 44) u110 110),(R u1 Z104 1)⟩,⟨(R (R u88 (R (R Z1229 u72 72) u84 84) 88) u96 96),(R Z4989 u76 76),(R (R u88 (R (R Z1229 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1229 u72 72) u84 84) 88) u96 96)⟩,⟨Z2146,(R Z5849 u106 106),Z2146,Z2146⟩,⟨(R u127 Z3056 127),(R (R Z6879 u110 110) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4198 u20 20) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1343,(R (R (R Z5197 u20 20) u84 84) u96 96),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6215 u44 44),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3203,(R Z7216 u94 94),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z657 79),Z4560,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1513,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1513,Z1513⟩,⟨(R u113 Z2634 113),(R Z6534 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3397,(R (R Z7449 u98 98) u110 110),Z3397,Z3397⟩⟩,⟨⟨Z889,(R Z4825 u72 72),Z889,Z889⟩,⟨Z1852,(R Z5532 u96 96),Z1852,Z1852⟩,⟨Z2859,(R Z6738 u98 98),Z2859,Z2859⟩,⟨Z3619,(R Z7682 u110 110),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z159,Z3875,(R (R Z7846 u44 44) u118 118),Z159⟩,⟨Z1265,(R (R Z5060 u20 20) u84 84),Z1265,Z1265⟩,⟨Z2238,Z5978,Z2238,Z2238⟩,⟨Z3101,Z7106,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4232 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1390,(R (R Z5221 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u49 Z2509 49),Z6298,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3247 63),(R (R Z7246 u94 94) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4656 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5305 u20 20) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2681,(R (R Z6564 u98 98) u118 118),Z2681,Z2681⟩,⟨Z3458,Z7577,Z3458,Z3458⟩⟩,⟨⟨Z963,(R Z4897 u72 72),Z963,Z963⟩,⟨(R Z1920 u102 102),Z5583,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2921 49),(R Z6783 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3670,(R (R Z7707 u44 44) u94 94),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3747,(R (R Z7743 u44 44) u98 98),(R u65 Z23 65)⟩,⟨Z1072,(R (R (R Z4932 u20 20) u76 76) u84 84),Z1072,Z1072⟩,⟨(R u104 Z2064 104),(R (R Z5710 u96 96) u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2981,(R (R Z6834 u44 44) u94 94),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z238 65),(R Z4036 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1299,(R Z5108 u106 106),Z1299,Z1299⟩,⟨Z2340,Z6118,Z2340,Z2340⟩,⟨(R u63 Z3128 63),(R (R Z7135 u98 98) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4344 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5244 u20 20) u84 84),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2541,(R Z6435 u110 110),Z2541,Z2541⟩,⟨(R u63 Z3272 63),(R Z7286 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4740 u72 72) u76 76) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1770,(R Z5365 u96 96),Z1770,Z1770⟩,⟨(R u113 Z2745 113),(R Z6655 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3528,(R Z7640 u94 94),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,(R Z7767 u98 98),(R u1 Z45 1)⟩,⟨(R Z1150 u24 24),(R (R Z4968 u76 76) u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2109,(R Z5769 u106 106),Z2109,Z2109⟩,⟨(R Z3015 u106 106),(R Z6859 u110 110),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4112 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1324,Z5156,Z1324,Z1324⟩,⟨(R u38 Z2359 38),(R Z6162 u118 118),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3182,(R (R Z7168 u110 110) u118 118),Z3182,Z3182⟩⟩,⟨⟨(R Z590 u44 44),Z4484,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1501,(R (R (R Z5264 u20 20) u84 84) u96 96),Z1501,Z1501⟩,⟨(R u49 Z2595 49),Z6490,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3325,(R Z7372 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4780 u20 20) u72 72) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1813,Z5484,Z1813,Z1813⟩,⟨(R u63 Z2826 63),(R (R Z6694 u110 110) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3593,Z7659,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3848,(R (R Z7813 u110 110) u118 118),(R u65 Z118 65)⟩,⟨(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u96 96),(R (R (R Z5005 u76 76) u96 96) u106 106),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u96 96)⟩,⟨Z2156,Z5883,Z2156,Z2156⟩,⟨(R u127 Z3063 127),(R Z6883 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4206 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1364,(R (R Z5205 u20 20) u84 84),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6223,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R (R (R Z3227 u94 94) u110 110) u118 118),Z7226,(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R (R Z3227 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z669,Z4576,Z669,Z669⟩,⟨Z1517,(R (R Z5291 u20 20) u84 84),Z1517,Z1517⟩,⟨Z2647,(R Z6540 u98 98),Z2647,Z2647⟩,⟨Z3417,Z7458,Z3417,Z3417⟩⟩,⟨⟨(R Z913 u84 84),(R Z4848 u72 72),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1864,(R Z5544 u106 106),Z1864,Z1864⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6744 u110 110),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3635,(R Z7687 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3881,(R (R Z7851 u110 110) u118 118),(R (R Z189 u72 72) u76 76)⟩,⟨Z1282,(R (R Z5065 u20 20) u84 84),Z1282,Z1282⟩,⟨Z2274,(R Z5990 u98 98),Z2274,Z2274⟩,⟨Z3109,Z7112,Z3109,Z3109⟩⟩,⟨⟨Z463,(R (R Z4239 u20 20) u84 84),Z463,Z463⟩,⟨Z1395,(R (R Z5225 u20 20) u84 84),Z1395,Z1395⟩,⟨(R u49 Z2518 49),(R Z6311 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3252 127),(R Z7251 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4680,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1627 u24 24),(R (R Z5309 u20 20) u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2690,(R Z6583 u44 44),Z2690,Z2690⟩,⟨Z3467,(R Z7589 u98 98),Z3467,Z3467⟩⟩,⟨⟨(R Z967 u84 84),(R Z4907 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1930 38),(R Z5604 u96 96),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2935,(R Z6789 u110 110),Z2935,Z2935⟩,⟨Z3686,(R Z7722 u94 94),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3706,(R (R Z7727 u94 94) u110 110),(R u1 Z5 1)⟩,⟨Z1046,(R Z4919 u76 76),Z1046,Z1046⟩,⟨Z1977,(R Z5632 u106 106),Z1977,Z1977⟩,⟨(R u113 Z2952 113),(R Z6818 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z194,(R Z3980 u72 72),Z194,Z194⟩,⟨Z1288,(R (R Z5071 u20 20) u84 84),Z1288,Z1288⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6014 u110 110),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3115,(R (R Z7118 u94 94) u98 98),Z3115,Z3115⟩⟩,⟨⟨Z478,(R (R Z4250 u20 20) u84 84),Z478,Z478⟩,⟨Z1404,(R (R Z5231 u20 20) u84 84),Z1404,Z1404⟩,⟨(R u113 Z2528 113),Z6338,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),(R Z7256 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4704,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5328,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2698 u84 84),(R Z6595 u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3495,(R Z7610 u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3760,(R (R Z7755 u98 98) u110 110),(R u65 Z29 65)⟩,⟨Z1083,(R Z4938 u76 76),Z1083,Z1083⟩,⟨(R u104 (R (R Z2082 u72 72) u102 102) 104),(R (R Z5735 u96 96) u106 106),(R u104 (R (R Z2082 u72 72) u102 102) 104),(R u104 (R (R Z2082 u72 72) u102 102) 104)⟩,⟨Z2990,(R Z6842 u98 98),Z2990,Z2990⟩⟩,⟨⟨(R (R (R u70 Z295 70) u72 72) u102 102),(R (R (R Z4056 u20 20) u76 76) u84 84),(R (R (R u70 Z295 70) u72 72) u102 102),(R (R (R u70 Z295 70) u72 72) u102 102)⟩,⟨Z1304,(R Z5120 u106 106),Z1304,Z1304⟩,⟨Z2347,(R Z6131 u98 98),Z2347,Z2347⟩,⟨(R u127 Z3151 127),(R Z7148 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4376,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1455,(R (R Z5250 u20 20) u84 84),Z1455,Z1455⟩,⟨(R u49 Z2546 49),(R Z6454 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3293 127),(R Z7296 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4754 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1791,(R Z5375 u106 106),Z1791,Z1791⟩,⟨(R u38 Z2765 38),(R Z6666 u118 118),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3555,(R Z7646 u98 98),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3813,(R Z7791 u110 110),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u88 Z1159 88),(R Z4978 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2134 u106 106),(R Z5818 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3025 63),Z6871,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4160,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1335 u94 94),(R Z5177 u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2364,Z6186,Z2364,Z2364⟩,⟨Z3195,(R Z7178 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z634 15),Z4504,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1506,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1506,Z1506⟩,⟨(R u49 Z2610 49),(R Z6511 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3352,(R (R Z7434 u94 94) u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4788 u72 72) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1821,(R Z5514 u106 106),Z1821,Z1821⟩,⟨(R u127 Z2841 127),(R Z6702 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3604,Z7675,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R Z7837 u110 110),(R u65 Z130 65)⟩,⟨Z1254,(R Z5015 u76 76),Z1254,Z1254⟩,⟨Z2218,Z5951,Z2218,Z2218⟩,⟨(R Z3092 u44 44),Z7047,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4212 u20 20) u84 84) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1375,(R (R Z5210 u20 20) u84 84),Z1375,Z1375⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6255 u98 98),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3234 63),(R Z7233 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z693 u6 6),Z4632,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1522,(R (R (R Z5296 u20 20) u84 84) u106 106),Z1522,Z1522⟩,⟨(R Z2669 u20 20),(R (R Z6554 u98 98) u110 110),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3437,(R Z7480 u44 44),Z3437,Z3437⟩⟩,⟨⟨Z935,(R (R Z4861 u72 72) u106 106),Z935,Z935⟩,⟨(R u38 Z1880 38),Z5565,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6754 u98 98),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3644,(R (R (R Z7693 u94 94) u98 98) u110 110),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R (R Z7732 u94 94) u118 118),(R u1 Z12 1)⟩,⟨Z1053,(R (R (R Z4924 u20 20) u76 76) u84 84),Z1053,Z1053⟩,⟨(R u104 Z2006 104),(R (R Z5656 u96 96) u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2958 113),(R Z6824 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4000 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1292,(R Z5077 u96 96),Z1292,Z1292⟩,⟨Z2312,(R Z6022 u118 118),Z2312,Z2312⟩,⟨Z3119,(R Z7127 u94 94),Z3119,Z3119⟩⟩,⟨⟨Z491,Z4282,Z491,Z491⟩,⟨Z1413,(R (R Z5235 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u113 Z2532 113),(R Z6410 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3265 63),(R Z7268 u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4724,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5334,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6615 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3505,(R Z7626 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R (R Z7760 u44 44) u98 98),(R u65 Z34 65)⟩,⟨(R u88 (R u70 Z1105 70) 88),(R Z4948 u76 76),(R u88 (R u70 Z1105 70) 88),(R u88 (R u70 Z1105 70) 88)⟩,⟨Z2090,(R Z5748 u96 96),Z2090,Z2090⟩,⟨Z3002,(R Z6847 u98 98),Z3002,Z3002⟩⟩,⟨⟨(R (R (R u70 Z299 70) u72 72) u102 102),(R (R Z4080 u76 76) u96 96),(R (R (R u70 Z299 70) u72 72) u102 102),(R (R (R u70 Z299 70) u72 72) u102 102)⟩,⟨Z1308,(R Z5131 u106 106),Z1308,Z1308⟩,⟨Z2352,Z6146,Z2352,Z2352⟩,⟨(R u127 Z3162 127),Z7160,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4438,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1492,(R (R Z5256 u20 20) u84 84),Z1492,Z1492⟩,⟨(R u49 Z2550 49),Z6463,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3317,(R Z7338 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4770 u20 20) u72 72) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1799,Z5395,Z1799,Z1799⟩,⟨(R u38 Z2773 38),(R (R Z6675 u44 44) u110 110),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3561,(R (R Z7650 u98 98) u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3829,Z7795,(R u1 Z90 1)⟩,⟨Z1168,(R Z4985 u76 76),Z1168,Z1168⟩,⟨Z2143,(R Z5842 u106 106),Z2143,Z2143⟩,⟨(R u127 Z3049 127),(R (R Z6876 u44 44) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z375 u6 6) u40 40),(R (R Z4192 u20 20) u84 84),(R (R Z375 u6 6) u40 40),(R (R Z375 u6 6) u40 40)⟩,⟨(R Z1339 u94 94),(R (R Z5194 u20 20) u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u38 Z2368 38),Z6202,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3199,(R Z7197 u44 44),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z647 79),(R Z4536 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1510,(R (R Z5274 u20 20) u84 84),Z1510,Z1510⟩,⟨(R u113 Z2624 113),(R Z6522 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3392,(R Z7444 u98 98),Z3392,Z3392⟩⟩,⟨⟨(R Z886 u20 20),(R Z4809 u72 72),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u104 Z1849 104),Z5522,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u127 Z2850 127),(R Z6711 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3616,(R Z7679 u44 44),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z150,Z3866,(R (R Z7843 u44 44) u110 110),Z150⟩,⟨Z1260,(R Z5054 u76 76),Z1260,Z1260⟩,⟨Z2235,Z5963,Z2235,Z2235⟩,⟨(R Z3097 u44 44),Z7095,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4226 u20 20) u84 84) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1387,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1387,Z1387⟩,⟨(R u104 Z2497 104),Z6283,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3241 63),(R (R Z7238 u94 94) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u70 Z702 70),Z4642,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5302 u20 20) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2673 u20 20),(R Z6559 u98 98),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3452,(R Z7485 u110 110),Z3452,Z3452⟩⟩,⟨⟨Z960,(R (R Z4887 u72 72) u106 106),Z960,Z960⟩,⟨Z1912,(R Z5569 u106 106),Z1912,Z1912⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6762 u118 118),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3661,(R (R Z7700 u44 44) u94 94),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R (R Z7737 u98 98) u110 110),(R u65 Z20 65)⟩,⟨Z1064,(R (R (R Z4929 u20 20) u76 76) u84 84),Z1064,Z1064⟩,⟨Z2029,(R Z5689 u106 106),Z2029,Z2029⟩,⟨Z2971,Z6828,Z2971,Z2971⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4020 u72 72),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1296,Z5103,Z1296,Z1296⟩,⟨Z2319,Z6107,Z2319,Z2319⟩,⟨Z3123,(R (R Z7132 u44 44) u98 98),Z3123,Z3123⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4312,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R (R Z5240 u20 20) u84 84) u106 106),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2536 113),(R Z6430 u44 44),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3269 63),Z7282,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4735 u72 72) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1730 38),(R Z5352 u96 96),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2739 113),(R Z6623 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3522,(R Z7635 u94 94),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3771,(R (R (R Z7764 u98 98) u110 110) u118 118),(R u1 Z39 1)⟩,⟨Z1141,(R Z4958 u76 76),Z1141,Z1141⟩,⟨Z2105,(R Z5752 u96 96),Z2105,Z2105⟩,⟨(R Z3012 u106 106),(R Z6852 u110 110),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4100 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1318,(R Z5144 u96 96),Z1318,Z1318⟩,⟨(R u38 Z2356 38),(R Z6155 u110 110),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3166 127),(R (R Z7165 u44 44) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4460,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1496 u94 94),(R (R (R (R Z5261 u20 20) u84 84) u96 96) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2576 113),Z6482,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3322,(R (R Z7351 u94 94) u118 118),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z4774 u20 20) u72 72) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1810,Z5417,Z1810,Z1810⟩,⟨(R u63 Z2811 63),(R (R Z6683 u44 44) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3585,(R Z7656 u110 110),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3837,(R (R Z7810 u44 44) u118 118),(R u65 Z115 65)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R Z4991 u76 76) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨Z2153,Z5865,Z2153,Z2153⟩,⟨(R u127 Z3057 127),(R Z6880 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),(R (R Z4200 u20 20) u84 84),(R (R (R Z379 u6 6) u24 24) u40 40),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨Z1344,(R (R Z5198 u20 20) u84 84),Z1344,Z1344⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6218 u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z7217 u98 98),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4562 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1514,(R (R Z5288 u20 20) u84 84),Z1514,Z1514⟩,⟨(R u113 Z2635 113),(R Z6535 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3399,(R Z7450 u98 98),Z3399,Z3399⟩⟩,⟨⟨Z908,(R (R Z4827 u72 72) u96 96),Z908,Z908⟩,⟨(R u104 Z1861 104),(R (R Z5535 u96 96) u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2860,Z6739,Z2860,Z2860⟩,⟨Z3620,(R (R Z7683 u110 110) u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3878,(R Z7847 u44 44),(R Z164 u20 20)⟩,⟨Z1267,(R (R Z5061 u20 20) u84 84),Z1267,Z1267⟩,⟨Z2240,Z5979,Z2240,Z2240⟩,⟨Z3106,(R Z7107 u94 94),Z3106,Z3106⟩⟩,⟨⟨Z455,(R (R Z4234 u20 20) u84 84),Z455,Z455⟩,⟨Z1392,(R (R Z5222 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u49 Z2510 49),(R Z6306 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3248 127),(R Z7247 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4664 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5306 u20 20) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2684,(R Z6566 u98 98),Z2684,Z2684⟩,⟨Z3460,(R (R Z7583 u44 44) u94 94),Z3460,Z3460⟩⟩,⟨⟨(R Z964 u84 84),(R Z4900 u72 72),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1922 u102 102),Z5585,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2927 49),Z6784,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3672,(R (R Z7708 u94 94) u110 110),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3749,(R (R Z7744 u98 98) u110 110),(R u65 Z24 65)⟩,⟨Z1074,(R (R (R Z4933 u20 20) u76 76) u84 84),Z1074,Z1074⟩,⟨(R u104 Z2073 104),(R Z5716 u96 96),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2984,(R (R Z6835 u94 94) u110 110),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z239 65),(R Z4038 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1300,Z5111,Z1300,Z1300⟩,⟨(R Z2342 u110 110),Z6119,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3136 63),(R Z7136 u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z512,Z4348,Z512,Z512⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5245 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2542 49),Z6438,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3273 63),(R (R Z7288 u110 110) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4744 u72 72) u76 76) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1786,(R (R Z5366 u96 96) u106 106),Z1786,Z1786⟩,⟨(R Z2750 u118 118),(R Z6658 u110 110),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3536,(R (R Z7641 u94 94) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3794,(R (R Z7768 u98 98) u118 118),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1153 u24 24),(R (R Z4972 u76 76) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2122,(R Z5770 u106 106),Z2122,Z2122⟩,⟨(R Z3016 u106 106),Z6860,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4116 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1328,(R Z5173 u106 106),Z1328,Z1328⟩,⟨Z2360,(R Z6163 u118 118),Z2360,Z2360⟩,⟨Z3186,(R Z7169 u110 110),Z3186,Z3186⟩⟩,⟨⟨(R Z591 u44 44),Z4492,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1502,(R (R (R Z5265 u20 20) u84 84) u96 96),Z1502,Z1502⟩,⟨(R u49 Z2596 49),(R (R Z6494 u94 94) u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3326,(R (R Z7388 u44 44) u110 110),Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4781 u20 20) u72 72) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1814,Z5486,Z1814,Z1814⟩,⟨Z2829,(R (R Z6695 u110 110) u118 118),Z2829,Z2829⟩,⟨Z3595,(R Z7663 u110 110),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3849,(R Z7814 u110 110),(R u65 Z126 65)⟩,⟨(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u96 96),(R (R Z5008 u76 76) u96 96),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u96 96)⟩,⟨Z2189,Z5895,Z2189,Z2189⟩,⟨Z3068,Z7040,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4208 u20 20) u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1366,(R (R Z5206 u20 20) u84 84),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6226 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R (R (R Z3228 u94 94) u110 110) u118 118),(R Z7227 u94 94),(R (R (R Z3228 u94 94) u110 110) u118 118),(R (R (R Z3228 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z671,Z4580,Z671,Z671⟩,⟨Z1518,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1518,Z1518⟩,⟨Z2652,(R Z6546 u98 98),Z2652,Z2652⟩,⟨Z3418,(R Z7459 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R Z914 u84 84),(R (R (R Z4852 u72 72) u96 96) u106 106),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1868 u98 98),Z5547,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6745,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3637,(R (R Z7688 u94 94) u98 98),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3882,(R Z7852 u118 118),(R (R Z190 u72 72) u84 84)⟩,⟨Z1283,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1283,Z1283⟩,⟨Z2276,(R Z5991 u98 98),Z2276,Z2276⟩,⟨Z3110,(R Z7114 u110 110),Z3110,Z3110⟩⟩,⟨⟨Z471,(R (R Z4240 u20 20) u84 84),Z471,Z471⟩,⟨Z1397,(R (R Z5227 u20 20) u84 84),Z1397,Z1397⟩,⟨(R u49 Z2524 49),Z6326,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3253 127),(R (R Z7252 u44 44) u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4684,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1629,(R (R Z5310 u20 20) u84 84),Z1629,Z1629⟩,⟨Z2694,(R Z6586 u110 110),Z2694,Z2694⟩,⟨Z3488,(R (R Z7593 u98 98) u110 110),Z3488,Z3488⟩⟩,⟨⟨Z969,(R Z4908 u76 76),Z969,Z969⟩,⟨(R u38 Z1932 38),(R Z5605 u96 96),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2940 113),Z6790,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3697,(R (R (R Z7723 u44 44) u94 94) u110 110),Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,(R (R (R Z7728 u94 94) u110 110) u118 118),(R u1 Z6 1)⟩,⟨Z1048,(R (R (R Z4921 u20 20) u76 76) u84 84),Z1048,Z1048⟩,⟨(R Z2001 u40 40),Z5648,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2953 113),(R Z6819 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z3982 u20 20) u72 72) u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1289,(R (R Z5072 u20 20) u84 84),Z1289,Z1289⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6015 u110 110),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3116,(R (R Z7123 u44 44) u94 94),Z3116,Z3116⟩⟩,⟨⟨Z480,(R (R Z4252 u20 20) u84 84),Z480,Z480⟩,⟨Z1406,(R (R Z5232 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u113 Z2529 113),(R Z6342 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3261 127),(R Z7261 u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4708,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5329 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2699 u84 84),Z6598,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3496,Z7622,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3761,(R Z7756 u98 98),(R u65 Z30 65)⟩,⟨Z1085,(R Z4940 u76 76),Z1085,Z1085⟩,⟨Z2083,(R (R Z5736 u96 96) u106 106),Z2083,Z2083⟩,⟨Z2992,(R (R Z6843 u44 44) u98 98),Z2992,Z2992⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),(R Z4064 u76 76),(R (R (R u70 Z296 70) u72 72) u102 102),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨Z1305,Z5125,Z1305,Z1305⟩,⟨Z2349,Z6134,Z2349,Z2349⟩,⟨(R u127 Z3152 127),(R Z7150 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4424,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1470,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1470,Z1470⟩,⟨(R u49 Z2547 49),(R Z6455 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3295 127),(R Z7305 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4757 u72 72) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1796,Z5378,Z1796,Z1796⟩,⟨(R u38 Z2767 38),(R Z6667 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3557,(R (R Z7647 u44 44) u98 98),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3820,(R (R Z7792 u110 110) u118 118),(R u65 Z69 65)⟩,⟨(R u88 Z1161 88),(R (R Z4980 u76 76) u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2135,(R Z5819 u106 106),Z2135,Z2135⟩,⟨(R u63 Z3036 63),Z6873,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4172,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1336 u94 94),Z5183,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u38 Z2365 38),(R Z6194 u98 98),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3196,(R Z7186 u118 118),Z3196,Z3196⟩⟩,⟨⟨Z643,Z4508,Z643,Z643⟩,⟨Z1507,(R (R Z5271 u20 20) u84 84),Z1507,Z1507⟩,⟨(R u113 Z2621 113),(R (R Z6514 u44 44) u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3357,(R (R Z7439 u44 44) u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4795 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1822,Z5519,Z1822,Z1822⟩,⟨(R u127 Z2846 127),(R Z6703 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3613,(R Z7676 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z139,Z3861,(R (R Z7838 u110 110) u118 118),Z139⟩,⟨Z1256,(R (R Z5038 u76 76) u106 106),Z1256,Z1256⟩,⟨Z2219,Z5958,Z2219,Z2219⟩,⟨(R Z3094 u44 44),(R Z7048 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4216 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,(R (R (R Z5211 u20 20) u84 84) u96 96),Z1376,Z1376⟩,⟨(R Z2477 u44 44),(R Z6275 u44 44),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3235 63),(R Z7234 u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z694,Z4636,Z694,Z694⟩,⟨Z1525,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1525,Z1525⟩,⟨(R Z2670 u20 20),(R (R Z6555 u98 98) u110 110),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3439,(R (R Z7481 u44 44) u118 118),Z3439,Z3439⟩⟩,⟨⟨(R Z938 u20 20),(R Z4879 u72 72),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u38 Z1881 38),(R Z5566 u106 106),(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R u104 Z2902 104),Z6755,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3647,(R (R Z7694 u94 94) u98 98),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,(R Z7733 u98 98),(R u1 Z14 1)⟩,⟨Z1057,(R (R (R Z4925 u20 20) u76 76) u84 84),Z1057,Z1057⟩,⟨(R u104 Z2007 104),(R Z5662 u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2961,(R Z6825 u110 110),Z2961,Z2961⟩⟩,⟨⟨(R Z218 u6 6),(R Z4004 u72 72),(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1293,Z5087,Z1293,Z1293⟩,⟨Z2313,(R Z6023 u118 118),Z2313,Z2313⟩,⟨Z3120,(R Z7128 u98 98),Z3120,Z3120⟩⟩,⟨⟨Z502,Z4292,Z502,Z502⟩,⟨(R Z1418 u20 20),(R (R (R Z5236 u20 20) u84 84) u96 96),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2533 113),(R Z6411 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3266 63),(R Z7270 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4726,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5335,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6616 u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3517,(R (R Z7628 u110 110) u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3765,(R (R (R Z7761 u44 44) u98 98) u118 118),Z35⟩,⟨(R u70 Z1108 70),(R Z4950 u76 76),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2093,(R Z5749 u96 96),Z2093,Z2093⟩,⟨Z3004,Z6848,Z3004,Z3004⟩⟩,⟨⟨Z300,(R Z4084 u76 76),Z300,Z300⟩,⟨Z1311,Z5137,Z1311,Z1311⟩,⟨(R u38 Z2353 38),Z6147,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3163 127),Z7162,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4440,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1493,(R (R Z5257 u20 20) u84 84),Z1493,Z1493⟩,⟨(R u49 Z2551 49),(R Z6474 u44 44),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3318,(R Z7339 u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4771 u20 20) u72 72) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1800,(R Z5399 u106 106),Z1800,Z1800⟩,⟨Z2775,(R Z6678 u44 44),Z2775,Z2775⟩,⟨Z3566,(R Z7651 u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R Z7803 u44 44),(R u1 Z91 1)⟩,⟨Z1181,(R Z4987 u76 76),Z1181,Z1181⟩,⟨Z2144,(R Z5846 u106 106),Z2144,Z2144⟩,⟨(R u127 Z3050 127),(R Z6877 u44 44),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),(R (R Z4194 u20 20) u84 84),(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨(R Z1340 u94 94),(R (R Z5195 u20 20) u84 84),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2371,Z6211,Z2371,Z2371⟩,⟨Z3200,(R Z7198 u110 110),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z648 79),(R Z4542 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1511,(R (R Z5275 u20 20) u84 84),Z1511,Z1511⟩,⟨(R u113 Z2632 113),(R (R Z6526 u94 94) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3394,(R Z7447 u98 98),Z3394,Z3394⟩⟩,⟨⟨(R Z887 u20 20),(R Z4814 u72 72),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 Z1850 104),(R Z5525 u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2852 127),Z6731,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3617,(R (R Z7680 u44 44) u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z152,Z3868,(R (R (R Z7844 u44 44) u110 110) u118 118),Z152⟩,⟨Z1262,(R (R Z5057 u20 20) u84 84),Z1262,Z1262⟩,⟨Z2236,Z5967,Z2236,Z2236⟩,⟨Z3099,(R Z7096 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4228 u20 20) u84 84) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1388,(R (R Z5218 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u104 Z2498 104),(R Z6286 u118 118),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3242 63),(R (R Z7243 u44 44) u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u70 Z708 70),Z4646,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5303 u20 20) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2678,(R (R Z6562 u98 98) u118 118),Z2678,Z2678⟩,⟨Z3455,(R Z7486 u118 118),Z3455,Z3455⟩⟩,⟨⟨Z961,(R (R Z4888 u72 72) u106 106),Z961,Z961⟩,⟨(R Z1918 u102 102),(R Z5571 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2912,Z6781,Z2912,Z2912⟩,⟨Z3666,(R Z7702 u94 94),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R (R Z7739 u98 98) u118 118),(R u65 Z21 65)⟩,⟨Z1065,(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),Z1065,Z1065⟩,⟨(R u104 Z2061 104),(R Z5691 u106 106),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2977,(R (R Z6829 u94 94) u98 98),Z2977,Z2977⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4028 u72 72),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1297,(R Z5104 u96 96),Z1297,Z1297⟩,⟨Z2338,Z6110,Z2338,Z2338⟩,⟨Z3124,(R (R Z7133 u98 98) u110 110),Z3124,Z3124⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4320,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5241 u20 20) u84 84),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2537 113),(R Z6431 u44 44),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3270 63),(R (R Z7283 u44 44) u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4737 u72 72) u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1736,Z5362,Z1736,Z1736⟩,⟨(R u113 Z2743 113),(R Z6624 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3524,(R (R Z7638 u44 44) u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R (R Z7765 u98 98) u110 110),(R u1 Z43 1)⟩,⟨Z1142,(R Z4966 u76 76),Z1142,Z1142⟩,⟨Z2107,(R Z5761 u106 106),Z2107,Z2107⟩,⟨Z3013,(R Z6854 u118 118),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z309 15),(R Z4104 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1322,(R Z5146 u96 96),Z1322,Z1322⟩,⟨(R u38 Z2357 38),Z6158,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3175,(R Z7166 u44 44),Z3175,Z3175⟩⟩,⟨⟨(R Z588 u44 44),Z4464,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1497 u94 94),(R (R (R Z5262 u20 20) u84 84) u96 96),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2593 u98 98) u118 118),Z6483,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3323,(R (R Z7357 u44 44) u98 98),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R (R Z4777 u20 20) u72 72) u84 84) u106 106),(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨Z1811,(R Z5456 u96 96),Z1811,Z1811⟩,⟨(R u63 Z2814 63),(R Z6686 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3589,Z7657,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3842,(R Z7811 u44 44),(R u65 Z116 65)⟩,⟨(R u88 (R (R Z1231 u72 72) u84 84) 88),(R (R Z4995 u76 76) u106 106),(R u88 (R (R Z1231 u72 72) u84 84) 88),(R u88 (R (R Z1231 u72 72) u84 84) 88)⟩,⟨Z2154,Z5869,Z2154,Z2154⟩,⟨(R u127 Z3061 127),(R Z6881 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,(R (R Z4202 u20 20) u84 84),Z406,Z406⟩,⟨Z1355,(R (R (R Z5201 u20 20) u84 84) u106 106),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6219 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7222 u44 44),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z659 79),Z4568,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1515,(R (R Z5289 u20 20) u84 84),Z1515,Z1515⟩,⟨(R u113 Z2636 113),(R Z6538 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3410,(R (R Z7451 u98 98) u118 118),Z3410,Z3410⟩⟩,⟨⟨(R Z911 u84 84),(R Z4836 u72 72),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u104 Z1862 104),(R Z5540 u96 96),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2880 u40 40),Z6742,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3632,(R Z7684 u110 110),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3879,(R (R Z7848 u44 44) u118 118),(R Z165 u20 20)⟩,⟨Z1268,(R (R (R Z5062 u20 20) u84 84) u96 96),Z1268,Z1268⟩,⟨Z2241,Z5982,Z2241,Z2241⟩,⟨Z3107,(R Z7108 u98 98),Z3107,Z3107⟩⟩,⟨⟨Z459,(R (R Z4236 u20 20) u84 84),Z459,Z459⟩,⟨Z1393,(R (R Z5223 u20 20) u84 84),Z1393,Z1393⟩,⟨(R u49 Z2511 49),(R Z6307 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3249 127),(R Z7248 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4672 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5307 u20 20) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2685,(R Z6567 u98 98),Z2685,Z2685⟩,⟨Z3464,(R (R Z7584 u94 94) u110 110),Z3464,Z3464⟩⟩,⟨⟨(R Z965 u84 84),(R (R (R Z4904 u20 20) u76 76) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1923,(R Z5587 u96 96),Z1923,Z1923⟩,⟨(R u49 Z2930 49),Z6785,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3680,(R (R Z7710 u94 94) u118 118),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R Z7745 u98 98),(R u65 Z25 65)⟩,⟨Z1075,(R (R (R Z4934 u20 20) u76 76) u84 84),Z1075,Z1075⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R Z5730 u96 96),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨Z2986,(R Z6836 u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u70 Z281 70),(R Z4040 u72 72),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1301,Z5112,Z1301,Z1301⟩,⟨(R Z2343 u110 110),Z6122,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3137 63),(R Z7141 u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4352,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1447,(R (R Z5246 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u49 Z2543 49),Z6439,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3274 63),(R Z7289 u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z758,(R (R Z4747 u72 72) u76 76),Z758,Z758⟩,⟨Z1787,(R Z5369 u96 96),Z1787,Z1787⟩,⟨Z2755,(R Z6659 u110 110),Z2755,Z2755⟩,⟨Z3540,(R Z7642 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R (R Z7787 u44 44) u110 110),(R u65 Z63 65)⟩,⟨(R Z1154 u24 24),(R Z4975 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2130 u106 106),(R Z5773 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3017 u106 106),(R Z6861 u118 118),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4122 u20 20) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1329,(R Z5174 u106 106),Z1329,Z1329⟩,⟨Z2361,Z6166,Z2361,Z2361⟩,⟨Z3188,(R Z7172 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z621 15),Z4496,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1503,(R (R (R Z5266 u20 20) u84 84) u96 96),Z1503,Z1503⟩,⟨(R u49 Z2597 49),(R (R Z6495 u94 94) u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3327,(R Z7423 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4782 u20 20) u72 72) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1815,Z5504,Z1815,Z1815⟩,⟨(R u127 Z2834 127),(R (R Z6696 u110 110) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3598,Z7664,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R (R Z7833 u44 44) u110 110),(R u65 Z127 65)⟩,⟨Z1235,(R (R Z5009 u76 76) u96 96),Z1235,Z1235⟩,⟨(R Z2212 u44 44),(R Z5915 u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3071,Z7041,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4209 u20 20) u84 84) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1369,(R (R Z5207 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6227 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R (R (R Z3229 u94 94) u110 110) u118 118),(R Z7228 u98 98),(R (R (R Z3229 u94 94) u110 110) u118 118),(R (R (R Z3229 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z677,(R Z4624 u106 106),Z677,Z677⟩,⟨Z1519,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1519,Z1519⟩,⟨Z2658,(R Z6547 u98 98),Z2658,Z2658⟩,⟨Z3420,(R Z7466 u118 118),Z3420,Z3420⟩⟩,⟨⟨Z915,(R (R Z4855 u72 72) u96 96),Z915,Z915⟩,⟨Z1871,Z5548,Z1871,Z1871⟩,⟨(R (R Z2885 u24 24) u40 40),Z6749,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3639,(R (R Z7689 u94 94) u98 98),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3883,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1285,(R (R Z5068 u20 20) u84 84),Z1285,Z1285⟩,⟨Z2285,Z6006,Z2285,Z2285⟩,⟨Z3111,Z7115,Z3111,Z3111⟩⟩,⟨⟨Z472,(R (R Z4244 u20 20) u84 84),Z472,Z472⟩,⟨Z1398,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1398,Z1398⟩,⟨(R u113 Z2525 113),Z6327,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),(R (R Z7253 u98 98) u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4692,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1630 u24 24),(R (R Z5311 u20 20) u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2695 u84 84),(R Z6587 u110 110),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3489,(R (R Z7595 u98 98) u118 118),Z3489,Z3489⟩⟩,⟨⟨Z1023,(R (R Z4910 u76 76) u96 96),Z1023,Z1023⟩,⟨(R u38 Z1941 38),(R Z5606 u96 96),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2943 113),(R Z6791 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3699,(R (R Z7724 u44 44) u94 94),Z3699,Z3699⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27873 ok27873)
