import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s36633 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293515) (lf 118759604289572) (lf 90117)) (node (lf 1368103) (lf 14630469656) (lf 1368103) (lf 1368103)) (node (lf 131405666967755) (lf 102261024358458) (lf 131405666967755) (lf 131405666967755)) (node (lf 1153054011731837136) (lf 13959495775) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1006739467) (lf 3473789) (lf 8707755008982864412714) (lf 1006739467)) (node (lf 33538124849165) (lf 837755299040804892) (lf 33538124849165) (lf 33538124849165)) (node (lf 12618104422856248672278) (lf 1004411577682149384) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926621122665) (lf 14496628744) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161207443) (lf 524323) (lf 16376266868) (lf 14161207443)) (node (lf 66524816023607) (lf 1116985074618204200) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 778276) (lf 942181) (lf 942181)) (node (lf 1056879) (lf 11140382732) (lf 1056879) (lf 1056879))) (node (node (lf 33537050976269) (lf 756683908678221840) (lf 936859785784541244) (lf 33537050976269)) (node (lf 1564855) (lf 954858784151830574) (lf 1564855) (lf 1564855)) (node (lf 7449960523) (lf 1564776) (lf 7449960523) (lf 7449960523)) (node (lf 3375385) (lf 103364025614356) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1335435) (lf 3490139) (lf 114362497417252) (lf 1335435)) (node (lf 8486322024707362447522) (lf 138546787123224) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1728595) (lf 138546787385408) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 666607512983797768) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887580933094851559428) (lf 927831143100301328) (lf 107764488110136) (lf 9887580933094851559428)) (node (lf 131403384971431) (lf 8043744272225569259548) (lf 131403384971431) (lf 131403384971431)) (node (lf 136354006221012) (lf 122606686879756) (lf 136354006221012) (lf 136354006221012)) (node (lf 1153058410315284664) (lf 7305757404690416893960) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117108525670547) (lf 16912449571) (lf 7748461271151486107698) (lf 117108525670547)) (node (lf 16644513960) (lf 95669054717996) (lf 16644513960) (lf 16644513960)) (node (lf 1990891) (lf 14496292900) (lf 1990891) (lf 1990891)) (node (lf 2056383) (lf 1769484) (lf 2056383) (lf 2056383))) (node (node (lf 778273) (lf 131951059927056) (lf 9002902928456405270596) (lf 778273)) (node (lf 11953940565910645915652) (lf 138550679928886) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129722712109) (lf 122609506648120) (lf 62129722712109) (lf 62129722712109)) (node (lf 3326245) (lf 9002839851673342902292) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221568645) (lf 3228003) (lf 129749620588580) (lf 13221568645)) (node (lf 101166412513416) (lf 8043537106642709839900) (lf 101166412513416) (lf 101166412513416)) (node (lf 8043744303020015894674) (lf 9298140914424935563348) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724936103172250566740) (lf 666607518621007880) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13892722831) (lf 837759151358033948) (lf 12617220156) (lf 13892722831)) (node (lf 837769598262853778) (lf 9150359772062875484200) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1126021967331868874) (lf 122609640030220) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846250203) (lf 7748542312855034740744) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159251) (lf 116553870237760) (lf 9002893914660080746552) (lf 12282159251)) (node (lf 138001260044443) (lf 819749694476828716) (lf 138001260044443) (lf 138001260044443)) (node (lf 16443613413) (lf 122606687322150) (lf 16443613413) (lf 16443613413)) (node (lf 8657969217) (lf 891820483057057804) (lf 8657969217) (lf 8657969217))) (node (node (lf 1237135) (lf 85766202163224) (lf 1062958370959097926) (lf 1237135)) (node (lf 4765294601) (lf 13825212494) (lf 4765294601) (lf 4765294601)) (node (lf 16175177901) (lf 945863680263340100) (lf 16175177901) (lf 16175177901)) (node (lf 3309875) (lf 118757188763668) (lf 3309875) (lf 3309875)))) (node (node (node (lf 7305658333200028598407) (lf 3506545) (lf 107763548586026) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 7822203199355556839452) (lf 102816082649227) (lf 102816082649227)) (node (lf 134704738771155) (lf 122606687084582) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986896951) (lf 91268592222216) (lf 7986896951) (lf 7986896951))) (node (node (lf 87970662170760) (lf 878297596391964716) (lf 13288308806) (lf 87970662170760)) (node (lf 101717107957927) (lf 131952670539816) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839492374438441861148) (lf 1004410478975811604) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792889672121417788) (lf 945837291111350284) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959660571) (lf 136350381572192) (lf 1062968271664152632) (lf 3959660571)) (node (lf 68723570745373) (lf 954857685445673004) (lf 68723570745373) (lf 68723570745373)) (node (lf 15503777959) (lf 14966882372) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 14496366604) (lf 3350935) (lf 3350935))) (node (node (lf 6510092321) (lf 1116985074618007576) (lf 14497218664) (lf 6510092321)) (node (lf 14698504331) (lf 16643981408) (lf 14698504331) (lf 14698504331)) (node (lf 16175194287) (lf 1099000917913403462) (lf 16175194287) (lf 16175194287)) (node (lf 3473729) (lf 11945787428) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286739) (lf 3457359) (lf 891816085010481188) (lf 286739)) (node (lf 56628540137479) (lf 16912449560) (lf 56628540137479) (lf 56628540137479)) (node (lf 131405666967695) (lf 1135009369001033786) (lf 131405666967695) (lf 131405666967695)) (node (lf 140753663541456) (lf 122609640112210) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 2885902347) (lf 3383707) (lf 93465468436522) (lf 2885902347)) (node (lf 130304812884139) (lf 954848888547180572) (lf 130304812884139) (lf 130304812884139)) (node (lf 119311441748119) (lf 122609506254856) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872528070710259515448) (lf 134149546344456) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7748434236364146507923) (lf 13826023502) (lf 129756465823826) (lf 7748434236364146507923)) (node (lf 35737953443865) (lf 954855486422417448) (lf 35737953443865) (lf 35737953443865)) (node (lf 942187) (lf 122607894986788) (lf 942187) (lf 942187)) (node (lf 1007711) (lf 114360618139660) (lf 1007711) (lf 1007711))) (node (node (lf 85837127537679366701088780) (lf 6715389541134645952528) (lf 114361826508860) (lf 85837127537679366701088780)) (node (lf 96718788228421268288241696) (lf 927837187193028654) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040960235) (lf 16376127604) (lf 16040960235) (lf 16040960235)) (node (lf 3391773) (lf 13959856148) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3277149) (lf 114362765885476) (lf 1089541)) (node (lf 1384489) (lf 1080980466318344216) (lf 1384489) (lf 1384489)) (node (lf 102157552558725185994768402) (lf 954876377143345230) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315699) (lf 828737101985054728) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887652997286160605188) (lf 107213926793240) (lf 115461069619256) (lf 9887652997286160605188)) (node (lf 1071961176664260774) (lf 9150566931048665137180) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16644776150) (lf 1826828) (lf 16644776150) (lf 16644776150)) (node (lf 1153058410180837560) (lf 846751503716155400) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 116558702747794) (lf 100066497396790) (lf 9002839868166017318962) (lf 116558702747794)) (node (lf 94902964506261946789871642) (lf 9297942734051098345516) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990819) (lf 6980100132) (lf 1990819) (lf 1990819)) (node (lf 1958111) (lf 16375513100) (lf 1958111) (lf 1958111))) (node (node (lf 778263) (lf 79171280175120) (lf 118760409890884) (lf 778263)) (node (lf 5839118407) (lf 131953878499386) (lf 5839118407) (lf 5839118407)) (node (lf 13429734148749317144620) (lf 1062972119954849848) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3309863) (lf 972885281584218132) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3211625) (lf 107763280150566) (lf 4764803079)) (node (lf 101166412513416) (lf 9297915703657241051164) (lf 101166412513416) (lf 101166412513416)) (node (lf 1744981) (lf 9298276022413756923988) (lf 1744981) (lf 1744981)) (node (lf 139104933028069) (lf 9127100424) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892706439) (lf 981874339434151964) (lf 108864805060676) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 783718698434543656) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555817045) (lf 6980100108) (lf 53332555817045) (lf 53332555817045)) (node (lf 2072701) (lf 114358336946184) (lf 2072701) (lf 2072701))) (node (node (lf 14429905047) (lf 136352529055808) (lf 8707755016679445807160) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 837764095133827116) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892455) (lf 12819185706) (lf 1892455) (lf 1892455)) (node (lf 17249018097) (lf 108858631045132) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826959) (lf 1116978477548142616) (lf 945866978596896842) (lf 1826959)) (node (lf 180326886834184) (lf 119860995244116) (lf 180326886834184) (lf 180326886834184)) (node (lf 9298240007368016167084) (lf 107758515617860) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3522871) (lf 1062930883168501780) (lf 3522871) (lf 3522871)))) (node (node (node (lf 22541666230281) (lf 3309941) (lf 14496907306) (lf 22541666230281)) (node (lf 6862972516324592599178) (lf 10469507100) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 134704470319253) (lf 74773166129160) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130791) (lf 7231889363602151653384) (lf 16712130791) (lf 16712130791))) (node (node (lf 114359947894920) (lf 837764099630121004) (lf 13960298570) (lf 114359947894920)) (node (lf 135802102669479) (lf 7822239234749645635624) (lf 135802102669479) (lf 135802102669479)) (node (lf 778331) (lf 114359142178836) (lf 778331) (lf 778331)) (node (lf 141304224719085) (lf 294924) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537361555) (lf 954842291477086224) (lf 1098979471933636664) (lf 10537361555)) (node (lf 139100905906333) (lf 9298140892434703007788) (lf 139100905906333) (lf 139100905906333)) (node (lf 8121032807) (lf 13556768842) (lf 8121032807) (lf 8121032807)) (node (lf 3293453) (lf 134148203970572) (lf 3293453) (lf 3293453))) (node (node (lf 303139) (lf 819749693805658136) (lf 14496366684) (lf 303139)) (node (lf 14027415749) (lf 138555109113976) (lf 14027415749) (lf 14027415749)) (node (lf 16040911023) (lf 118760812568650) (lf 16040911023) (lf 16040911023)) (node (lf 3178821) (lf 13288128548) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3227987) (lf 103361072824356) (lf 1204357)) (node (lf 96218610196615) (lf 1080963973643681816) (lf 96218610196615) (lf 96218610196615)) (node (lf 8781650092566125297806) (lf 1135023662652096576) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679251) (lf 14967046236) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476885643) (lf 3539327) (lf 13960101938) (lf 11476885643)) (node (lf 129754989961386) (lf 1134992876326354972) (lf 129754989961386) (lf 129754989961386)) (node (lf 135804116164807) (lf 1062924286098661384) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554777) (lf 7305739390291907379208) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 15944596496389) (lf 1335392) (lf 15839461484) (lf 15944596496389)) (node (lf 11511308769138242404392) (lf 9150566937645734903848) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1925349) (lf 122608700391460) (lf 1925349) (lf 1925349)) (node (lf 2105595) (lf 11945787404) (lf 2105595) (lf 2105595))) (node (node (lf 103914654638229) (lf 774698307187736592) (lf 118759873019964) (lf 103914654638229)) (node (lf 581699) (lf 102266795671606) (lf 581699) (lf 581699)) (node (lf 16040943819) (lf 1004410480989077554) (lf 16040943819) (lf 16040943819)) (node (lf 3359007) (lf 9932963860) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 13959495716) (lf 4630585349)) (node (lf 31338833174537) (lf 1135026961187029016) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605092925651) (lf 1117005965339394126) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528306159701) (lf 74773770108936) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3154255887) (lf 1597464) (lf 129754720993336) (lf 3154255887)) (node (lf 1466419) (lf 9298239962830412316700) (lf 1466419) (lf 1466419)) (node (lf 67626206978131) (lf 103360468844556) (lf 67626206978131) (lf 67626206978131)) (node (lf 8255332411) (lf 972885280778911752) (lf 8255332411) (lf 8255332411))) (node (node (lf 1237015) (lf 1116999922186387510) (lf 846777891995222072) (lf 1237015)) (node (lf 103916399648923) (lf 113261241024556) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047258181) (lf 1004403883113906214) (lf 7047258181) (lf 7047258181)) (node (lf 8658067577) (lf 118759604289548) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319063) (lf 963849491537641488) (lf 107759119597636) (lf 1319063)) (node (lf 118211393151111) (lf 14227767360) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104396091627) (lf 909830485197799484) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309867) (lf 8707754996888236507156) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10134560903) (lf 3260781) (lf 14496874534) (lf 10134560903)) (node (lf 58827831894059) (lf 7822194192156302082076) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327135158341) (lf 1135024762163822678) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982863588) (lf 909801896485879816) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10035172900632860393480) (lf 11274616867) (lf 14497120324) (lf 10035172900632860393480)) (node (lf 31339772698647) (lf 100066832859176) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398294557) (lf 134155384815628) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926889558109) (lf 1062924286098636808) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 31337759301641) (lf 981901277938794580) (lf 9002920936257845018680) (lf 31337759301641)) (node (lf 35738222026781) (lf 963864884029161516) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274535) (lf 1004410480452206634) (lf 7047274535) (lf 7047274535)) (node (lf 3195139) (lf 1098989367538040844) (lf 3195139) (lf 3195139))) (node (node (lf 2214830097) (lf 11274616856) (lf 1062960569982353482) (lf 2214830097)) (node (lf 12175256455500754599946) (lf 138552693194836) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211023) (lf 1099000917779185732) (lf 7584211023) (lf 7584211023)) (node (lf 3391803) (lf 91266444738596) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92918464454791) (lf 3424633) (lf 134151828045866) (lf 92918464454791)) (node (lf 8633913991695749628042) (lf 131951865233436) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134704470204565) (lf 122604673597448) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 97865662087176) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570224147) (lf 963877534184423468) (lf 13556842570) (lf 5570224147)) (node (lf 7010591510958326464662) (lf 837761893963087912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827031) (lf 81370236551188) (lf 1827031) (lf 1827031)) (node (lf 1153060609606975724) (lf 108856349065228) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12550627475) (lf 6346382602065745772560) (lf 882808887232200764) (lf 12550627475)) (node (lf 1135011022429847708) (lf 11677466670) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 66528037642281) (lf 14094426194) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440913) (lf 891794094777729044) (lf 3440913) (lf 3440913))) (node (node (lf 1368227) (lf 1135001672419213336) (lf 129749620686940) (lf 1368227)) (node (lf 13960298692) (lf 1116992771199598646) (lf 13960298692) (lf 13960298692)) (node (lf 62129856946281) (lf 111057654505546) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342661) (lf 1769508) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 107758314094628) (lf 1204359)) (node (lf 127004935774343) (lf 117653516058648) (lf 127004935774343) (lf 127004935774343)) (node (lf 14027448465) (lf 1080983764853276736) (lf 14027448465) (lf 14027448465)) (node (lf 7718199347) (lf 6980100188) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944059559947) (lf 10939924496) (lf 11946229810) (lf 15944059559947)) (node (lf 11142328850567594852390) (lf 954848889352650780) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9076798002144061571222) (lf 122605478772748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956283577) (lf 828737104401334280) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10182981046451145187346) (lf 16643981347) (lf 16375513180) (lf 10182981046451145187346)) (node (lf 136351858475176) (lf 1134999473396383784) (lf 136351858475176) (lf 136351858475176)) (node (lf 1925351) (lf 122609103093796) (lf 1925351) (lf 1925351)) (node (lf 2105535) (lf 13288128524) (lf 2105535) (lf 2105535))) (node (node (lf 103364630364308) (lf 9664200720) (lf 936857587298123844) (lf 103364630364308)) (node (lf 1630403) (lf 119858981978166) (lf 1630403) (lf 1630403)) (node (lf 15772246187) (lf 122610043469874) (lf 15772246187) (lf 15772246187)) (node (lf 3195173) (lf 7231952420594004721684) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3490145) (lf 14496268324) (lf 2483200005)) (node (lf 57728185999397) (lf 6346436651858344083484) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605361377491) (lf 963886874932985940) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936103172250681444) (lf 7231790284410349322248) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301985295) (lf 131954482479128) (lf 111063291478076) (lf 5301985295)) (node (lf 102816619585683) (lf 774711499179786280) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357895706) (lf 111057050353676) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 936857583271591944) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838675991) (lf 981886984287633466) (lf 972885284000137272) (lf 5838675991)) (node (lf 138001394393243) (lf 11543511084) (lf 138001394393243) (lf 138001394393243)) (node (lf 7315693605) (lf 1004413778718703654) (lf 7315693605) (lf 7315693605)) (node (lf 8658034801) (lf 1098979471933243404) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269911) (lf 756690501989793816) (lf 114362497695814) (lf 1269911)) (node (lf 1035941177349128326) (lf 16107044928) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104396091621) (lf 1004411581708681284) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506479) (lf 114359142154260) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 828753597881057318) (lf 13355835527)) (node (lf 96218878664843) (lf 9150359765465805717532) (lf 96218878664843) (lf 96218878664843)) (node (lf 51132995510293) (lf 1135026961187078234) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135043461982748884) (lf 74772964999176) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1224996691971784712) (lf 92369916002344) (lf 134153572876356) (lf 1224996691971784712)) (node (lf 65424633159703) (lf 116559507521576) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725987057693) (lf 9932890132) (lf 68725987057693) (lf 68725987057693)) (node (lf 68726792364093) (lf 9932275724) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10330428900450345598984) (lf 117658683703382) (lf 8707809059874974351416) (lf 10330428900450345598984)) (node (lf 68723570860061) (lf 1135001672419377196) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911047) (lf 12819300408) (lf 16040911047) (lf 16040911047)) (node (lf 3285391) (lf 129756331606028) (lf 3285391) (lf 3285391))) (node (node (lf 4362346521) (lf 954855485616750616) (lf 118761350365266) (lf 4362346521)) (node (lf 14698537163) (lf 131956025983066) (lf 14698537163) (lf 14698537163)) (node (lf 7449731119) (lf 1004418178912763974) (lf 7449731119) (lf 7449731119)) (node (lf 3350935) (lf 909820588183601188) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92368171745412) (lf 3187075) (lf 7305793452179133595690) (lf 92368171745412)) (node (lf 59926403964965) (lf 8043600157037493141532) (lf 59926403964965) (lf 59926403964965)) (node (lf 9002984002601856041108) (lf 1004400582565707784) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9150697582724241866934) (lf 108860778528776) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10403094675) (lf 13087653934) (lf 1769680) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 954855485616947240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450695200) (lf 1099000914557960212) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1139548161054703804) (lf 14495809548) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14698373275) (lf 92368640737296) (lf 972886383780216892) (lf 14698373275)) (node (lf 516155) (lf 131953073193006) (lf 516155) (lf 516155)) (node (lf 1925227) (lf 1564764) (lf 1925227) (lf 1925227)) (node (lf 3178773) (lf 93468420816916) (lf 3178773) (lf 3178773))) (node (node (lf 10773348923201055662114) (lf 524312) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1695823) (lf 981884780768084022) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723048) (lf 115462680338514) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3457353) (lf 16375513124) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 101161244229668) (lf 155653)) (node (lf 30239724216359) (lf 786456) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912858300559) (lf 1080966172667019322) (lf 114912858300559) (lf 114912858300559)) (node (lf 140753663541484) (lf 129756331606111) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 2885787659) (lf 3506557) (lf 114360618549290) (lf 2885787659)) (node (lf 59927477723173) (lf 8855274910680699322396) (lf 59927477723173) (lf 59927477723173)) (node (lf 12618104422856248573974) (lf 909801897895477256) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926621122617) (lf 9127559176) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 12013756563) (lf 1335360) (lf 14497235026) (lf 12013756563)) (node (lf 31339772715033) (lf 1134999473396121640) (lf 31339772715033) (lf 31339772715033)) (node (lf 876647) (lf 1826852) (lf 876647) (lf 876647)) (node (lf 1056863) (lf 11408850956) (lf 1056863) (lf 1056863))) (node (node (lf 51129237020685) (lf 9150341744470226436112) (lf 972888582803505212) (lf 51129237020685)) (node (lf 1564847) (lf 1080959575597252654) (lf 1564847) (lf 1564847)) (node (lf 8255266891) (lf 1826920) (lf 8255266891) (lf 8255266891)) (node (lf 3424537) (lf 107762072190996) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3539291) (lf 118760543928356) (lf 1597579)) (node (lf 8486285992611741450374) (lf 113256140750872) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 63228026216531) (lf 1117024657037197376) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880275) (lf 74769206706184) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887652990688889487364) (lf 981874338628845584) (lf 108863999754296) (lf 9887652990688889487364)) (node (lf 131403384971407) (lf 963856088607408156) (lf 131403384971407) (lf 131403384971407)) (node (lf 14564376788) (lf 93464864047116) (lf 14564376788) (lf 14564376788)) (node (lf 9445854497302812229816) (lf 936852085713371144) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 117108525670533) (lf 16912769148) (lf 828760194145517618) (lf 117108525670533)) (node (lf 1531963) (lf 783720897457799212) (lf 1531963) (lf 1531963)) (node (lf 1925315) (lf 14967046180) (lf 1925315) (lf 1925315)) (node (lf 2023663) (lf 753676) (lf 2023663) (lf 2023663))) (node (node (lf 221199) (lf 136349106503696) (lf 118761216049220) (lf 221199)) (node (lf 15369674949) (lf 12482773050) (lf 15369674949) (lf 15369674949)) (node (lf 68727060930661) (lf 1004418177973239864) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162407) (lf 936852086518677524) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3260771) (lf 134148203970596) (lf 13221666949)) (node (lf 12349415590) (lf 756690505747988508) (lf 12349415590) (lf 12349415590)) (node (lf 8929188018558074372242) (lf 1080980466318442580) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028083) (lf 8707529810309797806088) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745222795) (lf 89620667170844) (lf 12617318460) (lf 11745222795)) (node (lf 1089973376620322978) (lf 9297933724652820332584) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 999919527894007962) (lf 14496292876) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16846250171) (lf 909801897694150664) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642899) (lf 117658683621440) (lf 936857586492817464) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 819749696624312364) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15906676933) (lf 122606687420454) (lf 15906676933) (lf 15906676933)) (node (lf 8657838145) (lf 118760409694220) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564823) (lf 954848888546885656) (lf 1062958370959196230) (lf 1564823)) (node (lf 7047012361) (lf 131955220676686) (lf 7047012361) (lf 7047012361)) (node (lf 16980484325) (lf 1004418178778546244) (lf 16980484325) (lf 16980484325)) (node (lf 3326259) (lf 1062968269248233492) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1122313) (lf 3539313) (lf 108863060230186) (lf 1122313)) (node (lf 129205167055019) (lf 783712103512260636) (lf 129205167055019) (lf 129205167055019)) (node (lf 119311307530389) (lf 122607492390962) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798647) (lf 6789149491433807593480) (lf 7986798647) (lf 7986798647))) (node (node (lf 936836693155233928) (lf 11543085091) (lf 13288407110) (lf 936836693155233928)) (node (lf 101717107957911) (lf 136350717116456) (lf 101717107957911) (lf 101717107957911)) (node (lf 12839492372788973043740) (lf 1004411578487455764) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067245805) (lf 118757188075532) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107144219) (lf 138549404860512) (lf 1062950674377703480) (lf 6107144219)) (node (lf 103916399599773) (lf 9298113870836938735660) (lf 103916399599773) (lf 103916399599773)) (node (lf 1108016365720617126) (lf 13289119814) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3178765) (lf 129756868476940) (lf 3178765) (lf 3178765))) (node (node (lf 10805813393) (lf 1134999473395925016) (lf 134154378182748) (lf 10805813393)) (node (lf 15772246155) (lf 16912449632) (lf 15772246155) (lf 15772246155)) (node (lf 16040943823) (lf 114362766057546) (lf 16040943823) (lf 16040943823)) (node (lf 3506497) (lf 12348489764) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 114361826246692) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 100059853537304) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131405532717255) (lf 1080977167783411776) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663525072) (lf 1062964968028889170) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 5033517067) (lf 3408255) (lf 101167015591986) (lf 5033517067)) (node (lf 12617883818) (lf 981870486714056732) (lf 12617883818) (lf 12617883818)) (node (lf 135804250415303) (lf 1004418174752014344) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466164280) (lf 936846588155150344) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1220629) (lf 14362894422) (lf 134154512400466) (lf 1220629)) (node (lf 66524816023593) (lf 8855392010868080934952) (lf 66524816023593) (lf 66524816023593)) (node (lf 942115) (lf 105015977410596) (lf 942115) (lf 942115)) (node (lf 974959) (lf 118758664650764) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280084) (lf 774698305040252944) (lf 114361826607164) (lf 85837127663781805736280084)) (node (lf 11806492703664705601568) (lf 9150512897748741242926) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846266603) (lf 16375513183) (lf 16846266603) (lf 16846266603)) (node (lf 3473693) (lf 115458653700116) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3293533) (lf 115462680231972) (lf 872488965)) (node (lf 31338833174565) (lf 1135023662652096536) (lf 31338833174565) (lf 31338833174565)) (node (lf 102158438002440724053245970) (lf 9298113889528636407886) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16309182643) (lf 882780298318807048) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171471) (lf 286744) (lf 14497022008) (lf 1171471)) (node (lf 1071961176664260750) (lf 9298140883638609985564) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16644776148) (lf 97862910623756) (lf 16644776148) (lf 16644776148)) (node (lf 2056315) (lf 8707709954294892953608) (lf 2056315) (lf 2056315))) (node (node (lf 116558232961156) (lf 107214598045750) (lf 7231970454783723536440) (lf 116558232961156)) (node (lf 94905178124558541550665754) (lf 100067101294636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8929278100447367282850) (lf 134155384815652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1958079) (lf 846777889042399244) (lf 1958079) (lf 1958079))) (node (node (lf 778255) (lf 8043735258429244735504) (lf 118760409989188) (lf 778255)) (node (lf 47834057990151) (lf 136351925076026) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788193594314407980) (lf 1099000916973879352) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3326247) (lf 882786897804951572) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617368583) (lf 3506539) (lf 108862791794726) (lf 2617368583)) (node (lf 12349415560) (lf 94568469331996) (lf 12349415560) (lf 12349415560)) (node (lf 51132995625029) (lf 981902372954128470) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028053) (lf 828737101985251336) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13892968591) (lf 89620667432988) (lf 111063828348996) (lf 13892968591)) (node (lf 1499191) (lf 7895990182247599030312) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 14966128652) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084845) (lf 118756383358984) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 963870385950048390) (lf 138549404860480) (lf 972888582535069752) (lf 963870385950048390)) (node (lf 9224227823600260169882) (lf 8855274919476792344620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449944167) (lf 11409285162) (lf 7449944167) (lf 7449944167)) (node (lf 141304157634800) (lf 1062958370958917644) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 8191210140627507527822) (lf 1134992876326060056) (lf 9002956974950468698186) (lf 8191210140627507527822)) (node (lf 1663051) (lf 14227865684) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 107764958167108) (lf 1957999) (lf 1957999)) (node (lf 3178809) (lf 1098959680724336660) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1677860873) (lf 3342709) (lf 11409260586) (lf 1677860873)) (node (lf 8633913991695816810658) (lf 116558702215196) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 134704738771141) (lf 122604673400840) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712130775) (lf 7305676339897124077576) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 94568939257900) (lf 115462277578826) (lf 1204243)) (node (lf 100617327796375) (lf 819747497601056808) (lf 100617327796375) (lf 100617327796375)) (node (lf 778327) (lf 122609506353172) (lf 778327) (lf 778327)) (node (lf 141304224719037) (lf 101158828146700) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537361547) (lf 79171279847440) (lf 7305793462074738245692) (lf 10537361547)) (node (lf 103916332482716) (lf 1080958476085887020) (lf 103916332482716) (lf 103916332482716)) (node (lf 7047274537) (lf 1704127) (lf 7047274537) (lf 7047274537)) (node (lf 3326221) (lf 129749620686860) (lf 3326221) (lf 3326221))) (node (node (lf 319523) (lf 94562295316504) (lf 129756868477020) (lf 319523)) (node (lf 15906513099) (lf 954863182198341686) (lf 15906513099) (lf 15906513099)) (node (lf 16040714415) (lf 122610043666506) (lf 16040714415) (lf 16040714415)) (node (lf 3227973) (lf 13556596772) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3277139) (lf 891820483057057828) (lf 1335429)) (node (lf 127005338443943) (lf 1116992771199516696) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092566125265038) (lf 117654187327552) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679219) (lf 129756868477023) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624369291) (lf 92369916026920) (lf 115460666966066) (lf 13624369291)) (node (lf 15839232173) (lf 8043708243428550230044) (lf 15839232173) (lf 15839232173)) (node (lf 118211661586583) (lf 1062972116733624328) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554745) (lf 7453313342881852227592) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 46731190542357) (lf 1597536) (lf 16376332404) (lf 46731190542357)) (node (lf 11511308765289750265880) (lf 9298140890235679752232) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1990885) (lf 108858027065380) (lf 1990885) (lf 1990885)) (node (lf 2105591) (lf 12348489740) (lf 2105591) (lf 2105591))) (node (node (lf 846764701413228692) (lf 9150359758868735950864) (lf 118759873118268) (lf 846764701413228692)) (node (lf 614467) (lf 12214337590) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 1004411580500721714) (lf 16040943787) (lf 16040943787)) (node (lf 3490079) (lf 129752305074196) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3408225) (lf 129756331606052) (lf 1409392645)) (node (lf 57728185999399) (lf 136347495694360) (lf 57728185999399) (lf 57728185999399)) (node (lf 118211795902611) (lf 1135020364117311566) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727597867093) (lf 1062924286097981448) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301739535) (lf 107214597963800) (lf 134152767569976) (lf 5301739535)) (node (lf 63225878437907) (lf 6420241649148895789096) (lf 63225878437907) (lf 63225878437907)) (node (lf 67626206978123) (lf 107758515421196) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255135803) (lf 882780299929878536) (lf 8255135803) (lf 8255135803))) (node (node (lf 1677910035) (lf 102265520652346) (lf 9002857885863061717048) (lf 1677910035)) (node (lf 138001394393267) (lf 116559775957036) (lf 138001394393267) (lf 138001394393267)) (node (lf 7047258149) (lf 1004410480183771174) (lf 7047258149) (lf 7047258149)) (node (lf 8658067569) (lf 101161244229644) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319055) (lf 981863890047156240) (lf 1062957271447568452) (lf 1319055)) (node (lf 127008023044231) (lf 14362001472) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175177963) (lf 1004413780195098684) (lf 16175177963) (lf 16175177963)) (node (lf 3326251) (lf 936859783100186644) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11140825126) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 8043555121041219354652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734814781461) (lf 9150666042126304673878) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982863572) (lf 114358336389128) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10035172900632860393480) (lf 11275624488) (lf 13154091076) (lf 10035172900632860393480)) (node (lf 65424767508519) (lf 102265856147496) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725718605853) (lf 81370236092436) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366109) (lf 1062924286098735112) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 31337759285257) (lf 116554675683363) (lf 118761215950904) (lf 31337759285257)) (node (lf 68723839311931) (lf 94564442964012) (lf 68723839311931) (lf 68723839311931)) (node (lf 7986798663) (lf 1099000916034355242) (lf 7986798663) (lf 7986798663)) (node (lf 3219847) (lf 115462680231948) (lf 3219847) (lf 3219847))) (node (node (lf 4362346525) (lf 819747494782369816) (lf 1098989367538188362) (lf 4362346525)) (node (lf 12175328513094792527882) (lf 14362083414) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584210991) (lf 909835982755938374) (lf 7584210991) (lf 7584210991)) (node (lf 3440955) (lf 11408850980) (lf 3440955) (lf 3440955)))) (node (node (node (lf 92918464454789) (lf 3449251) (lf 828755796099006506) (lf 92918464454789)) (node (lf 1417261) (lf 136349911810076) (lf 1417261) (lf 1417261)) (node (lf 1098997070630109380) (lf 1004393985495842824) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577781975) (lf 101164197019656) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570256915) (lf 981879287706239020) (lf 129755928952906) (lf 5570256915)) (node (lf 9076653869361651925158) (lf 8855274917277769089064) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827023) (lf 122605479362580) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345131196) (lf 111055640756236) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14698111123) (lf 85771570872336) (lf 882808888037507132) (lf 14698111123)) (node (lf 1135011022429847708) (lf 116559910174766) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7584161833) (lf 14966997074) (lf 7584161833) (lf 7584161833)) (node (lf 3457297) (lf 114359141695508) (lf 3457297) (lf 3457297))) (node (node (lf 1400995) (lf 11677319192) (lf 134148204068956) (lf 1400995)) (node (lf 15839396042) (lf 1135007169977516086) (lf 15839396042) (lf 15839396042)) (node (lf 13577380161132323242088) (lf 1062960569982378058) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3162439) (lf 753700) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 107759119400996) (lf 1335431)) (node (lf 100617059360903) (lf 6442975256) (lf 100617059360903) (lf 100617059360903)) (node (lf 132505178595473) (lf 1135026961187029056) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577896691) (lf 129749620613212) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944059559941) (lf 13087408144) (lf 129754318340146) (lf 15944059559941)) (node (lf 11142328850567594852366) (lf 8855392004271011168284) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061472918) (lf 12818087948) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641107641) (lf 828737105206640648) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10182981044251920580612) (lf 16644333688) (lf 15838576744) (lf 10182981044251920580612)) (node (lf 16644513974) (lf 9150666016837537234984) (lf 16644513974) (lf 16644513974)) (node (lf 1990887) (lf 13959421988) (lf 1990887) (lf 1990887)) (node (lf 2056439) (lf 13556596748) (lf 2056439) (lf 2056439))) (node (node (lf 103364831715476) (lf 116557896908816) (lf 972886384317087812) (lf 103364831715476)) (node (lf 1663171) (lf 12214599734) (lf 1663171) (lf 1663171)) (node (lf 9224444023324234301610) (lf 1099000916571226162) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227941) (lf 7453313349478921994260) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 14496366628) (lf 4630683653)) (node (lf 57727112224777) (lf 92369446043676) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410953375891) (lf 981901273442500692) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724936103172250681428) (lf 7305577260705321746440) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 9731956875) (lf 136352529055768) (lf 13960183868) (lf 9731956875)) (node (lf 133603213631667) (lf 7822194198753371848744) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003407855819) (lf 13959421964) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 972886380290555912) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691175955) (lf 102265520914490) (lf 882806688208945208) (lf 3691175955)) (node (lf 102816351084699) (lf 131952938975276) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564549) (lf 122609506500646) (lf 7852564549) (lf 7852564549)) (node (lf 8658034785) (lf 114361826246668) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269903) (lf 774704900767711256) (lf 118760544108614) (lf 1269903)) (node (lf 1035945575395639430) (lf 16643981376) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177957) (lf 909834883244310596) (lf 16175177957) (lf 16175177957)) (node (lf 3522863) (lf 114359142252564) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11208417415) (lf 3408241) (lf 97867943788586) (lf 11208417415)) (node (lf 129204361732267) (lf 9297933718055750565916) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327672045589) (lf 9298239996915272777818) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 74773770305544) (lf 2023543) (lf 2023543))) (node (node (lf 1224996691971768328) (lf 92369916264488) (lf 111063962566726) (lf 1224996691971768328)) (node (lf 93694038668630720082395158) (lf 117659019165736) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718556701) (lf 14966489108) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658419804) (lf 828743699054886924) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10330428900450345582600) (lf 119857706958938) (lf 9002956965054864048184) (lf 10330428900450345582600)) (node (lf 35738221912093) (lf 927836087681400876) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040911015) (lf 14966784056) (lf 16040911015) (lf 16040911015)) (node (lf 3293443) (lf 115454895603724) (lf 3293443) (lf 3293443))) (node (node (lf 6509830169) (lf 981877083783626776) (lf 115462680313938) (lf 6509830169)) (node (lf 15772278987) (lf 136354072559706) (lf 15772278987) (lf 15772278987)) (node (lf 16175194347) (lf 122610043633734) (lf 16175194347) (lf 16175194347)) (node (lf 3375425) (lf 114360618139684) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92368641532038) (lf 3219847) (lf 972885283060613162) (lf 92368641532038)) (node (lf 33538124898317) (lf 9150404801462079504412) (lf 33538124898317) (lf 33538124898317)) (node (lf 1098995421161226388) (lf 1004406080123928584) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2039929) (lf 111059801817096) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 12215148598) (lf 1704028) (lf 12013707411)) (node (lf 1515577) (lf 981877083783823400) (lf 1515577) (lf 1515577)) (node (lf 1585337444088922144) (lf 122606686879780) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1153060609204256956) (lf 6174310412) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1286173) (lf 6862945479326081286160) (lf 891816086486958140) (lf 1286173)) (node (lf 516151) (lf 136351119769646) (lf 516151) (lf 516151)) (node (lf 7449976939) (lf 778332) (lf 7449976939) (lf 7449976939)) (node (lf 3277077) (lf 6789167512429386874900) (lf 3277077) (lf 3277077))) (node (node (lf 88255274378863047984037892) (lf 13825064984) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12322920488879339945998) (lf 1116992771199860790) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200706664) (lf 14497218655) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3162443) (lf 846777889042399268) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155655) (lf 3359055) (lf 101162049536036) (lf 155655)) (node (lf 30239724199943) (lf 16107044888) (lf 30239724199943) (lf 30239724199943)) (node (lf 131405666967751) (lf 1135009369000771642) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507124990160) (lf 122610043732050) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 5033271307) (lf 3539325) (lf 1062963872678117418) (lf 5033271307)) (node (lf 59926403915789) (lf 9297996768450533867548) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311441748167) (lf 1004413776705437704) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306077753) (lf 9127657480) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161240211) (lf 548928) (lf 14093615186) (lf 14161240211)) (node (lf 66524279136297) (lf 927833888658145320) (lf 66524279136297) (lf 66524279136297)) (node (lf 942183) (lf 122607492284452) (lf 942183) (lf 942183)) (node (lf 1007735) (lf 846770192460890124) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569877) (lf 9297915697060171284496) (lf 945870283574231100) (lf 51131384569877)) (node (lf 11806208975238779568160) (lf 1116988373153087534) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7181262891) (lf 15839256684) (lf 7181262891) (lf 7181262891)) (node (lf 3490073) (lf 108861583835156) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335443) (lf 3178845) (lf 108858631045156) (lf 1335443)) (node (lf 8486322021408760414342) (lf 981901273039798296) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 50033618214931) (lf 1135039055815114816) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880243) (lf 765686706262343688) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887652997286160605194) (lf 89619862126608) (lf 111063023042616) (lf 9887652997286160605194)) (node (lf 131403384938639) (lf 981870487116922908) (lf 131403384938639) (lf 131403384938639)) (node (lf 136354006221012) (lf 1564684) (lf 136354006221012) (lf 136354006221012)) (node (lf 1121531563521802424) (lf 972880882732335112) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 85771907383428) (lf 16912449603) (lf 828760194950823986) (lf 85771907383428)) (node (lf 33539064422427) (lf 783720899605282860) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925283) (lf 6376095780) (lf 1925283) (lf 1925283)) (node (lf 2023647) (lf 851980) (lf 2023647) (lf 2023647))) (node (node (lf 778267) (lf 138548129792016) (lf 114362363478084) (lf 778267)) (node (lf 1026937276495052932) (lf 116560715481146) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68727060930605) (lf 118760075100216) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211559) (lf 972880883537641492) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3309923) (lf 129749620686884) (lf 1105927)) (node (lf 11342758024) (lf 8855193845887406506012) (lf 11342758024) (lf 11342758024)) (node (lf 8929206032956583854226) (lf 1117009263874277460) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641320661) (lf 747672307484622856) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13892706443) (lf 927831143905607708) (lf 129754989428796) (lf 13892706443)) (node (lf 1089971177395601554) (lf 95668786282536) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1126021967331868826) (lf 14967046156) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16846119099) (lf 118761215557640) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159239) (lf 119857706909760) (lf 972886383511781432) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 9150404810258172526636) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443547845) (lf 1062972118746890278) (lf 16443547845) (lf 16443547845)) (node (lf 17249050873) (lf 107759119400972) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826967) (lf 981870486713761816) (lf 1098987168515031110) (lf 1826967)) (node (lf 7046995977) (lf 136353267253326) (lf 7046995977) (lf 7046995977)) (node (lf 15906676909) (lf 118760409915460) (lf 15906676909) (lf 15906676909)) (node (lf 3359031) (lf 1098997066267262996) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13745036271623) (lf 3178869) (lf 111062083518506) (lf 13745036271623)) (node (lf 129204361715851) (lf 100066027552796) (lf 129204361715851) (lf 129204361715851)) (node (lf 134704470319301) (lf 122608834625599) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986667575) (lf 747672311913824264) (lf 7986667575) (lf 7986667575))) (node (node (lf 114358941237384) (lf 11544059948) (lf 129755660517446) (lf 114358941237384)) (node (lf 135802102669491) (lf 138549740404776) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826911) (lf 909808494965243924) (lf 1826911) (lf 1826911)) (node (lf 139105067245757) (lf 81370034634764) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3959644179) (lf 774698303697911824) (lf 1098979471933538360) (lf 3959644179)) (node (lf 139100906021037) (lf 9150548925446248644652) (lf 139100906021037) (lf 139100906021037)) (node (lf 66528037642343) (lf 14966898758) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244301) (lf 6980075532) (lf 3244301) (lf 3244301))) (node (node (lf 10805805200) (lf 783720896249823256) (lf 118761349414994) (lf 10805805200)) (node (lf 129207314800843) (lf 136355548954736) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 945866978798223434) (lf 16040943791) (lf 16040943791)) (node (lf 3522881) (lf 12616957988) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3539279) (lf 118759872757796) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 954863182198259736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092566125297862) (lf 1135020364117164096) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1990771) (lf 1099000918718709842) (lf 1990771) (lf 1990771))) (node (node (lf 11476787339) (lf 3441023) (lf 103366038880306) (lf 11476787339)) (node (lf 129754989961386) (lf 85768349941788) (lf 129754989961386) (lf 129754989961386)) (node (lf 119311441649815) (lf 122610043125768) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872528070710259417144) (lf 6936804508817045258248) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 15944596496403) (lf 14631067738) (lf 1769564) (lf 15944596496403)) (node (lf 66524816023577) (lf 9298113868637915480104) (lf 66524816023577) (lf 66524816023577)) (node (lf 106994141370981130044981282) (lf 107764957872164) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 909407) (lf 93464662720524) (lf 909407) (lf 909407))) (node (node (lf 85837127663781805736280076) (lf 7895981161854204739600) (lf 1098992670905106492) (lf 85837127663781805736280076)) (node (lf 11806492703664705568800) (lf 8043735274921919152174) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906726091) (lf 1004403883919212594) (lf 15906726091) (lf 15906726091)) (node (lf 3490077) (lf 14496727060) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3342685) (lf 14497218596) (lf 1409359877)) (node (lf 22542605918217) (lf 119853210615832) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438020455122562727954) (lf 963883576398102606) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9224480056519836713138) (lf 891787497707765768) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973579) (lf 1335320) (lf 12348784696) (lf 1140973579)) (node (lf 1071961176664227982) (lf 1080949679992864796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794139) (lf 105015708942348) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 7305793433487435923464) (lf 8389615707) (lf 8389615707))) (node (node (lf 954848892909928580) (lf 100066497658934) (lf 972880885953560632) (lf 954848892909928580)) (node (lf 94905178124558541550600218) (lf 102266124582956) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315726437) (lf 12819152934) (lf 7315726437) (lf 7315726437)) (node (lf 9445859000902036996286) (lf 882806686598234124) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86441664369572614215221262) (lf 954842292282884112) (lf 1062968272469459012) (lf 86441664369572614215221262)) (node (lf 98531217821735768159698950) (lf 138550948364346) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788191944845590572) (lf 882808887433527356) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3162411) (lf 972886381095862292) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4765048839) (lf 3178861) (lf 111061815083046) (lf 4765048839)) (node (lf 1400875) (lf 774704902110019612) (lf 1400875) (lf 1400875)) (node (lf 64327672045651) (lf 1080981565830070358) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641205973) (lf 882780298319003656) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7600842263877932630150) (lf 1134996726765027356) (lf 13960249412) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 783718700582027304) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555816989) (lf 129749620613132) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732084829) (lf 118756383457288) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 13745439023113) (lf 113260637192270) (lf 909828285973217336) (lf 13745439023113)) (node (lf 1548349) (lf 927836086473326636) (lf 1548349) (lf 1548349)) (node (lf 7986815079) (lf 860288695306485802) (lf 7986815079) (lf 7986815079)) (node (lf 3162371) (lf 945866977925742604) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 774711497837576216) (lf 118760812642378) (lf 1318945)) (node (lf 50033081278475) (lf 131955623329876) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211051) (lf 107759119622212) (lf 7584211051) (lf 7584211051)) (node (lf 3309881) (lf 11140382756) (lf 3309881) (lf 3309881)))) (node (node (node (lf 2751602697) (lf 3252619) (lf 11409358890) (lf 2751602697)) (node (lf 8633859947400709554314) (lf 119857237147676) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311307415701) (lf 1004384089891045384) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130743) (lf 765686710423339016) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422724115) (lf 927836092177694764) (lf 14497169482) (lf 3422724115)) (node (lf 135801968418983) (lf 9150404808059149271080) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 1004418175557320724) (lf 778319) (lf 778319)) (node (lf 141304224653501) (lf 103358119837708) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550643867) (lf 1134986279256260624) (lf 936856487249608764) (lf 12550643867)) (node (lf 138551150198956) (lf 1116987273641721900) (lf 138551150198956) (lf 138551150198956)) (node (lf 66528037642341) (lf 1704031) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375377) (lf 134148204068876) (lf 3375377) (lf 3375377))) (node (node (lf 352291) (lf 94564442800152) (lf 134154915053660) (lf 352291)) (node (lf 15906463941) (lf 100062001102902) (lf 15906463941) (lf 15906463941)) (node (lf 8855513644349823500462) (lf 111057050501194) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260741) (lf 1703972) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3293523) (lf 945863679390810148) (lf 1597573)) (node (lf 100616656707719) (lf 1135007169977434136) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092016033906830) (lf 1080981565829988416) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896947) (lf 129757339123820) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624500363) (lf 734172510832263184) (lf 14496972850) (lf 13624500363)) (node (lf 1433647) (lf 927827291588378652) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571270) (lf 1099000913752653832) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775325369) (lf 936849886690082824) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10182728842672787832836) (lf 16107462768) (lf 852060) (lf 10182728842672787832836)) (node (lf 136901614297257) (lf 1080956277062631464) (lf 136901614297257) (lf 136901614297257)) (node (lf 1876163) (lf 122608834625572) (lf 1876163) (lf 1876163)) (node (lf 2105583) (lf 12616957964) (lf 2105583) (lf 2105583))) (node (node (lf 87971467575444) (lf 95667175669776) (lf 1098997068951617596) (lf 87971467575444)) (node (lf 680003) (lf 116560447045686) (lf 680003) (lf 680003)) (node (lf 16846250187) (lf 1004413779524010034) (lf 16846250187) (lf 16846250187)) (node (lf 3522847) (lf 134150351650836) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483134469) (lf 3440993) (lf 115454895603748) (lf 2483134469)) (node (lf 57727112241161) (lf 138546787385368) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605361361107) (lf 9150666037728258162766) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528306045013) (lf 666607514057605128) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5301723147) (lf 10939269144) (lf 107764756545596) (lf 5301723147)) (node (lf 11289920813158002606098) (lf 94569274638376) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51133398212635) (lf 122608700391436) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599027) (lf 8707745983091911983112) (lf 16980599027) (lf 16980599027))) (node (node (lf 1677910023) (lf 927843788759089210) (lf 7305793459875714990136) (lf 1677910023)) (node (lf 103916399583387) (lf 117659287601196) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852630117) (lf 1004411579695415334) (lf 7852630117) (lf 7852630117)) (node (lf 8658067553) (lf 101162049536012) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564833) (lf 9298140877041540218896) (lf 1098986069003403332) (lf 1564833)) (node (lf 1035945575865442498) (lf 14630469696) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16980484331) (lf 103360469106748) (lf 16980484331) (lf 16980484331)) (node (lf 3359023) (lf 945870280889876500) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355786375) (lf 3342701) (lf 11140923430) (lf 13355786375)) (node (lf 90068884532266470469812234) (lf 774704904257503260) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135158293) (lf 1080983764853325914) (lf 64327135158293) (lf 64327135158293)) (node (lf 1117027414004498644) (lf 945830694041714696) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1224988445433233416) (lf 11274838056) (lf 13154189380) (lf 1224988445433233416)) (node (lf 65424767508503) (lf 11274813480) (lf 65424767508503) (lf 65424767508503)) (node (lf 68725987057749) (lf 1004393986301149204) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366077) (lf 1098953083654569992) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10330320810210796666888) (lf 116559172075604) (lf 114361558171704) (lf 10330320810210796666888)) (node (lf 33539064438813) (lf 1080958476085624876) (lf 33539064438813) (lf 33539064438813)) (node (lf 7986798631) (lf 12819251250) (lf 7986798631) (lf 7986798631)) (node (lf 3227907) (lf 14497218572) (lf 3227907) (lf 3227907))) (node (node (lf 6509830173) (lf 92363272028184) (lf 1062960569982451786) (lf 6509830173)) (node (lf 12175328519691862294538) (lf 131955757547606) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449960527) (lf 1004413780866187334) (lf 7449960527) (lf 7449960527)) (node (lf 3506491) (lf 846770192460890148) (lf 3506491) (lf 3506491)))) (node (node (node (lf 756683911430455428) (lf 3506553) (lf 936852087995072554) (lf 756683911430455428)) (node (lf 33538124898341) (lf 138548935098396) (lf 33538124898341) (lf 33538124898341)) (node (lf 972894631594852500) (lf 1004396184519131144) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16577781943) (lf 103363220307976) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570453523) (lf 94568939520044) (lf 134153975529546) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 9150422822457658785832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457348640) (lf 1062930883168428052) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1153060609606975676) (lf 13958938636) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12550627467) (lf 702640713149677584) (lf 8707746011679214305340) (lf 12550627467)) (node (lf 138551150084252) (lf 119858445107246) (lf 138551150084252) (lf 138551150084252)) (node (lf 8121032745) (lf 1769663) (lf 8121032745) (lf 8121032745)) (node (lf 3490065) (lf 81370840072212) (lf 3490065) (lf 3490065))) (node (node (lf 1466531) (lf 12214255640) (lf 1099008059235991656) (lf 1466531)) (node (lf 15839346884) (lf 954863183003811894) (lf 15839346884) (lf 15839346884)) (node (lf 1657386792662171752) (lf 1062972121162809418) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3293511) (lf 852004) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597575) (lf 3359067) (lf 1062957271447273508) (lf 1597575)) (node (lf 127005875364007) (lf 131948912050200) (lf 127005875364007) (lf 127005875364007)) (node (lf 16174948497) (lf 131948912312384) (lf 16174948497) (lf 16174948497)) (node (lf 16846332147) (lf 134155384815708) (lf 16846332147) (lf 16846332147))) (node (node (lf 24740957921293) (lf 837759150552727568) (lf 134152364916786) (lf 24740957921293)) (node (lf 11142328850567594819598) (lf 9150539909450900865052) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798001593970114710) (lf 6375637004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956054201) (lf 8707691939896383438856) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10182981046450943836164) (lf 16643981379) (lf 16375513192) (lf 10182981046450943836164)) (node (lf 136351858475176) (lf 9298239969427482083368) (lf 136351858475176) (lf 136351858475176)) (node (lf 1892547) (lf 115455096930340) (lf 1892547) (lf 1892547)) (node (lf 2056431) (lf 1703948) (lf 2056431) (lf 2056431))) (node (node (lf 270359) (lf 119856431841296) (lf 891820484533469252) (lf 270359)) (node (lf 1728707) (lf 131953610063926) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 1004410481391730744) (lf 1941613) (lf 1941613)) (node (lf 3260709) (lf 7748461254658811691028) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630814725) (lf 3539297) (lf 129756868476964) (lf 4630814725)) (node (lf 57728185999369) (lf 756690503600504860) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605092909203) (lf 8855419056655101018196) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724918087124272316500) (lf 7453151213295266594824) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9731956871) (lf 10940022812) (lf 115461338054716) (lf 9731956871)) (node (lf 133602945163411) (lf 8043555127638289121320) (lf 133602945163411) (lf 133602945163411)) (node (lf 120410684874907) (lf 115461539381260) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 8707754990291166740488) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838659603) (lf 1135009371618508858) (lf 882806689014251576) (lf 5838659603)) (node (lf 138001260109995) (lf 136350985551916) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564517) (lf 1004418176765280294) (lf 7852564517) (lf 7852564517)) (node (lf 8658034753) (lf 118759872757772) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564827) (lf 10469212184) (lf 118760544206918) (lf 1564827)) (node (lf 8486466157489704943750) (lf 16912449600) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980517101) (lf 1004413780731969604) (lf 16980517101) (lf 16980517101)) (node (lf 3162419) (lf 972892978165727252) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355901063) (lf 3457393) (lf 101166478721066) (lf 13355901063)) (node (lf 102815948431499) (lf 95667980976156) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327135043605) (lf 1117024657037197408) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147479) (lf 1062924286098178056) (lf 8121147479) (lf 8121147479))) (node (node (lf 114908697059465) (lf 1080971124227833896) (lf 13960265798) (lf 114908697059465)) (node (lf 93696104730989123407757334) (lf 119858042454056) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839492374438441861204) (lf 846758100181942292) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672658419772) (lf 909808493555515404) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269787) (lf 1117012562409111587) (lf 118759604584504) (lf 1269787)) (node (lf 68723839311917) (lf 9150512896649229615148) (lf 68723839311917) (lf 68723839311917)) (node (lf 16577781959) (lf 13154902084) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 1098993765584617484) (lf 3318163) (lf 3318163))) (node (node (lf 4362346513) (lf 92365419511832) (lf 1098993771758911570) (lf 4362346513)) (node (lf 13893197963) (lf 138553095848026) (lf 13893197963) (lf 13893197963)) (node (lf 16175194343) (lf 108858027245638) (lf 16175194343) (lf 16175194343)) (node (lf 3408193) (lf 118758664650788) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92368641532036) (lf 3391869) (lf 882798992432857130) (lf 92368641532036)) (node (lf 59927477723179) (lf 837755296893321244) (lf 59927477723179) (lf 59927477723179)) (node (lf 1098997070629994644) (lf 882780300131205128) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 66528440393785) (lf 13959757832) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14161191059) (lf 13087719478) (lf 1704040) (lf 14161191059)) (node (lf 35737953558569) (lf 92365419708456) (lf 35737953558569) (lf 35737953558569)) (node (lf 843877) (lf 516132) (lf 843877) (lf 843877)) (node (lf 1056891) (lf 6979616780) (lf 1056891) (lf 1056891))) (node (node (lf 15944730714125) (lf 756683906530738192) (lf 891816087292264508) (lf 15944730714125)) (node (lf 516143) (lf 138550143057966) (lf 516143) (lf 516143)) (node (lf 7315742795) (lf 1826908) (lf 7315742795) (lf 7315742795)) (node (lf 3293461) (lf 97866467393556) (lf 3293461) (lf 3293461))) (node (node (lf 10773348921001831055364) (lf 14227767320) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12322920488879339913230) (lf 9150666024534118629430) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507192107217) (lf 14967046352) (lf 132507192107217) (lf 132507192107217)) (node (lf 3244363) (lf 882806686598234148) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155659) (lf 3440975) (lf 1062950674377408548) (lf 155659)) (node (lf 56628540203047) (lf 16643981336) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912858267791) (lf 963872581281824826) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153054011731837136) (lf 115455097012306) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 2885804043) (lf 3359103) (lf 1062968270724628522) (lf 2885804043)) (node (lf 59927477723149) (lf 927827290380304412) (lf 59927477723149) (lf 59927477723149)) (node (lf 135804250415315) (lf 114358336872456) (lf 135804250415315) (lf 135804250415315)) (node (lf 13872528070710259515496) (lf 129751499767816) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14161436819) (lf 1597504) (lf 14093713490) (lf 14161436819)) (node (lf 66524279136281) (lf 8855364989270316662824) (lf 66524279136281) (lf 66524279136281)) (node (lf 843811) (lf 105015708942372) (lf 843811) (lf 843811)) (node (lf 1007727) (lf 891806189405683724) (lf 1007727) (lf 1007727))) (node (node (lf 51131384569869) (lf 94567664025616) (lf 118761215983676) (lf 51131384569869)) (node (lf 11806492703664705601592) (lf 1135002771931004974) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 109412288176133265261412394) (lf 15838576735) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3375389) (lf 111060607123476) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3244381) (lf 1062958370958917668) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 116554675683352) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020456222141603906) (lf 8043735292514105196622) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315731) (lf 9126903816) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887652997285959254020) (lf 1134996725959720976) (lf 13960151096) (lf 9887652997285959254020)) (node (lf 855780147877691534) (lf 8855419025868775440412) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 136354006221012) (lf 778252) (lf 136354006221012) (lf 136354006221012)) (node (lf 1153058410315055288) (lf 846751502910849032) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 954848892909928580) (lf 16913031292) (lf 8707691962986127622194) (lf 954848892909928580)) (node (lf 67624059232299) (lf 9150368781461153497132) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990851) (lf 12818645028) (lf 1990851) (lf 1990851)) (node (lf 2023615) (lf 15838576652) (lf 2023615) (lf 2023615))) (node (node (lf 188431) (lf 954842291477413904) (lf 972892981386952772) (lf 188431)) (node (lf 1630279) (lf 12483035194) (lf 1630279) (lf 1630279)) (node (lf 110016824881924623630630956) (lf 122610043519032) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3227943) (lf 7305793440084505690132) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617319431) (lf 3342691) (lf 101166210285606) (lf 2617319431)) (node (lf 101166412513416) (lf 9150341751067296202780) (lf 101166412513416) (lf 101166412513416)) (node (lf 8929206034056095482002) (lf 1135023662652194900) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664576213) (lf 765686706262540296) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11745222791) (lf 954852741669879836) (lf 134153036005436) (lf 11745222791)) (node (lf 1089973376418857106) (lf 6715398561528040243240) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1126021967331803290) (lf 6376095756) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 9298289549712696230074) (lf 114358336847880) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642887) (lf 10939531328) (lf 891813888269008952) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 7600896322462261133356) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134156258156740) (lf 1099000915765919782) (lf 134156258156740) (lf 134156258156740)) (node (lf 17249050865) (lf 118760543928332) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564815) (lf 85768349646872) (lf 945870284513755210) (lf 1564815)) (node (lf 180324605132808) (lf 138552290541646) (lf 180324605132808) (lf 180324605132808)) (node (lf 16980484269) (lf 122610043617348) (lf 16980484269) (lf 16980484269)) (node (lf 3424567) (lf 81370840530964) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13745036271621) (lf 3277173) (lf 13960036394) (lf 13745036271621)) (node (lf 129205167022219) (lf 102265050841116) (lf 129205167022219) (lf 129205167022219)) (node (lf 117112149942421) (lf 14967046207) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130803) (lf 93467615510536) (lf 16712130803) (lf 16712130803))) (node (node (lf 114359947894926) (lf 11543273516) (lf 134153707094086) (lf 114359947894926)) (node (lf 101717107859607) (lf 819747495453573160) (lf 101717107859607) (lf 101717107859607)) (node (lf 794719) (lf 1004413777510744084) (lf 794719) (lf 794719)) (node (lf 139105067180221) (lf 81370839941132) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6107389979) (lf 9663873040) (lf 1062950674377801784) (lf 6107389979)) (node (lf 139100906021021) (lf 981879283209945132) (lf 139100906021021) (lf 139100906021021)) (node (lf 7584161895) (lf 13557555274) (lf 7584161895) (lf 7584161895)) (node (lf 3260685) (lf 129749620588556) (lf 3260685) (lf 3260685))) (node (node (lf 1335331) (lf 11543085080) (lf 1098997070428012626) (lf 1335331)) (node (lf 8634058124478159274122) (lf 138554572243056) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 1004418179181199434) (lf 16040911055) (lf 16040911055)) (node (lf 3547567) (lf 13153894436) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3162451) (lf 103360267517988) (lf 1138821)) (node (lf 100617059377319) (lf 100062001020952) (lf 100617059377319) (lf 100617059377319)) (node (lf 8191291231262545068174) (lf 981901273039798336) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7986913395) (lf 14496292956) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624270987) (lf 3506559) (lf 107764085456946) (lf 13624270987)) (node (lf 15839109290) (lf 1080949679992602652) (lf 15839109290) (lf 15839109290)) (node (lf 135804250415255) (lf 74773166784520) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872528070710125199416) (lf 7231952413996934955016) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 46730922074131) (lf 14631329882) (lf 1769576) (lf 46730922074131)) (node (lf 66524279021593) (lf 981877084186689576) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892581) (lf 107758515421220) (lf 1892581) (lf 1892581)) (node (lf 115457138689183988937637950) (lf 1098971775351734284) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103914386186389) (lf 8043555114444149587984) (lf 972892980850081852) (lf 103914386186389)) (node (lf 565315) (lf 1116988373153349678) (lf 565315) (lf 565315)) (node (lf 15906726059) (lf 882803389875388466) (lf 15906726059) (lf 15906726059)) (node (lf 3522845) (lf 9932865556) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 13959397412) (lf 2483101701)) (node (lf 57727112241189) (lf 1117012562409111576) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410953392339) (lf 981897974907617358) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007157) (lf 114358336192520) (lf 2007157) (lf 2007157))) (node (node (lf 1140973575) (lf 548888) (lf 12348883000) (lf 1140973575)) (node (lf 8781505959233624260750) (lf 1134992876326617116) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398278219) (lf 122607894986764) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 936856483759947784) (lf 8389615675) (lf 8389615675))) (node (node (lf 116558702747780) (lf 1080971125167358006) (lf 846777891189915704) (lf 116558702747780)) (node (lf 103916399648939) (lf 11543248940) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852597349) (lf 1004400584578973734) (lf 7852597349) (lf 7852597349)) (node (lf 2105473) (lf 945857082320945164) (lf 2105473) (lf 2105473))) (node (node (lf 1319067) (lf 9298113855443775946768) (lf 1098997069488488516) (lf 1319067)) (node (lf 127008023109831) (lf 13825065024) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314358828) (lf 1004410481660166204) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3244331) (lf 891794097059708948) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9597689991) (lf 3244397) (lf 13960003622) (lf 9597689991)) (node (lf 32438747504683) (lf 7600833263271384809500) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995624981) (lf 1117010363385905238) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664461525) (lf 891787497707962376) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1187857) (lf 774711505823563816) (lf 115461874925636) (lf 1187857)) (node (lf 65424767508531) (lf 8855220874082240544808) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725718605909) (lf 134153237331980) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889558125) (lf 1062968268442927112) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 31337759301653) (lf 981901273039798307) (lf 8707773031077955321912) (lf 31337759301653)) (node (lf 35738222026797) (lf 954857684640202796) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047274567) (lf 882798991828877354) (lf 7047274567) (lf 7047274567)) (node (lf 3187075) (lf 111056849027084) (lf 3187075) (lf 3187075))) (node (node (lf 2214830105) (lf 783718697226534936) (lf 111057654480970) (lf 2214830105)) (node (lf 12175328519692063694914) (lf 136353669906516) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211047) (lf 1062957271447494724) (lf 7584211047) (lf 7584211047)) (node (lf 3359035) (lf 828753594659684388) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2751668233) (lf 3375481) (lf 129753781469226) (lf 2751668233)) (node (lf 8633913990596238000266) (lf 10469769244) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 134704738771093) (lf 74773166325768) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880279) (lf 8707628889501600137224) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570207763) (lf 927848737165393964) (lf 13556744266) (lf 5570207763)) (node (lf 135801968320663) (lf 9297978760649094119464) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827035) (lf 122610043224084) (lf 1827035) (lf 1827035)) (node (lf 139104664527037) (lf 107756703219724) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14698127515) (lf 6198808649475800924176) (lf 972885284268572732) (lf 14698127515)) (node (lf 138551150198940) (lf 1135001672419639340) (lf 138551150198940) (lf 138551150198940)) (node (lf 8121098345) (lf 1827024) (lf 8121098345) (lf 8121098345)) (node (lf 3408145) (lf 9932406804) (lf 3408145) (lf 3408145))) (node (node (lf 417827) (lf 1116987273641295896) (lf 129756868477032) (lf 417827)) (node (lf 15906513093) (lf 1080963973643763766) (lf 15906513093) (lf 15906513093)) (node (lf 1974385) (lf 122609103241290) (lf 1974385) (lf 1974385)) (node (lf 3293509) (lf 14093533220) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3342675) (lf 118760409694244) (lf 1138823)) (node (lf 127005875314855) (lf 113254932676632) (lf 127005875314855) (lf 127005875314855)) (node (lf 16174948559) (lf 119853210615872) (lf 16174948559) (lf 16174948559)) (node (lf 8255332435) (lf 134155385634932) (lf 8255332435) (lf 8255332435))) (node (node (lf 909820593553129611) (lf 774708755769425936) (lf 11946131506) (lf 909820593553129611)) (node (lf 11142112669538808283150) (lf 8043735265026314502172) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8191327264458147414166) (lf 81370235961356) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956283609) (lf 972878683709046792) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 83418980732527781374738436) (lf 16107724912) (lf 15838576732) (lf 83418980732527781374738436)) (node (lf 12416630952) (lf 1116985074618466344) (lf 12416630952) (lf 12416630952)) (node (lf 1876131) (lf 111057050353700) (lf 1876131) (lf 1876131)) (node (lf 2105567) (lf 13153894412) (lf 2105567) (lf 2105567))) (node (node (lf 103364831715482) (lf 100065222246416) (lf 103361073086524) (lf 103364831715482)) (node (lf 1614019) (lf 117659958689846) (lf 1614019) (lf 1614019)) (node (lf 16846250155) (lf 1004418177570586674) (lf 16846250155) (lf 16846250155)) (node (lf 3178789) (lf 6936804515414115024916) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3473761) (lf 1098993765584617508) (lf 4630618117)) (node (lf 31338833158153) (lf 1117024657037197336) (lf 31338833158153) (lf 31338833158153)) (node (lf 133604958691475) (lf 8043744303011894837332) (lf 133604958691475) (lf 133604958691475)) (node (lf 112434676557187077582389332) (lf 81372987424776) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5301723143) (lf 13086752792) (lf 108864268189756) (lf 5301723143)) (node (lf 11289920815357025861650) (lf 6715389554328785485864) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104576584825608357357961242) (lf 122608834625548) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 9002893888271801679880) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691192343) (lf 954865386523361338) (lf 936856486981173304) (lf 3691192343)) (node (lf 138001394393259) (lf 119858310889516) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315693637) (lf 909818390569893926) (lf 7315693637) (lf 7315693637)) (node (lf 8658067521) (lf 1062950674377408524) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826977) (lf 1134986279256850448) (lf 118761216065606) (lf 1826977)) (node (lf 963883583311200390) (lf 786496) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906726061) (lf 891820484734795844) (lf 15906726061) (lf 15906726061)) (node (lf 3408175) (lf 118761215655956) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 129753513033766) (lf 11208351879)) (node (lf 102816082665643) (lf 8855211860285916020764) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327672045637) (lf 1117012562409160794) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135041812513980628) (lf 118756382900232) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1224996691971784716) (lf 13087604776) (lf 129755526299716) (lf 1224996691971784716)) (node (lf 65424633258023) (lf 113260972589096) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555767837) (lf 12819005460) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329235005) (lf 81366276538380) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10330428900450345598996) (lf 116554675683395) (lf 945857082992246840) (lf 10330428900450345598996)) (node (lf 68723570860077) (lf 1116987273641459756) (lf 68723570860077) (lf 68723570860077)) (node (lf 6912794663) (lf 14966734898) (lf 6912794663) (lf 6912794663)) (node (lf 3260675) (lf 13959397388) (lf 3260675) (lf 3260675))) (node (node (lf 2214797329) (lf 927833887449874456) (lf 1098989367538286666) (lf 2214797329)) (node (lf 99740291233317385788735498) (lf 14630518874) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449927727) (lf 114362497622086) (lf 7449927727) (lf 7449927727)) (node (lf 3522875) (lf 891806189405683748) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79174032212100) (lf 3539321) (lf 846770194608521258) (lf 79174032212100)) (node (lf 24741897609229) (lf 7822239228152575868956) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098997070630109332) (lf 12818907144) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577650871) (lf 107761266884616) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 11678277678) (lf 14094565458) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 927833887450071080) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450695200) (lf 1062972117538930708) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606910140) (lf 115454224138252) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14698111115) (lf 6346436645261274316816) (lf 936857586761252924) (lf 14698111115)) (node (lf 532543) (lf 11677728814) (lf 532543) (lf 532543)) (node (lf 108807751488355205487820840) (lf 1827032) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522833) (lf 91269397528596) (lf 3522833) (lf 3522833))) (node (node (lf 10773096719422698307588) (lf 12482723864) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15839396036) (lf 963870382258569270) (lf 15839396036) (lf 15839396036)) (node (lf 1657395039200723052) (lf 1099000918181838922) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3424585) (lf 15838576676) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204363) (lf 3473755) (lf 1098986069003108388) (lf 1204363)) (node (lf 6715398561535624495238) (lf 136347495432216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131955422773392) (lf 136347495694400) (lf 131955422773392) (lf 131955422773392)) (node (lf 16443662547) (lf 129749620686943) (lf 16443662547) (lf 16443662547))) (node (node (lf 80999653353768227677749252) (lf 89619861864464) (lf 103366441533496) (lf 80999653353768227677749252)) (node (lf 96218744414351) (lf 9298113862040845713436) (lf 96218744414351) (lf 96218744414351)) (node (lf 136903762043093) (lf 14965571596) (lf 136903762043093) (lf 136903762043093)) (node (lf 1153058410315284696) (lf 7231970428395444469768) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10182981046451145187332) (lf 16644595832) (lf 134156257230956) (lf 10182981046451145187332)) (node (lf 136351858475176) (lf 9298275998224501112872) (lf 136351858475176) (lf 136351858475176)) (node (lf 1892515) (lf 122609640030244) (lf 1892515) (lf 1892515)) (node (lf 2056415) (lf 14093533196) (lf 2056415) (lf 2056415))) (node (node (lf 270351) (lf 9664462864) (lf 8707755023276515573828) (lf 270351)) (node (lf 1613893) (lf 136351656640566) (lf 1613893) (lf 1613893)) (node (lf 68727060930667) (lf 1004411580903374904) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309861) (lf 828743701471100948) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3162467) (lf 6980075556) (lf 10000343173)) (node (lf 101716168335497) (lf 7822176177757792567324) (lf 101716168335497) (lf 101716168335497)) (node (lf 8929206034056162730178) (lf 9150566961834990714964) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724936101522781798484) (lf 936830095480487944) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11745239183) (lf 13087506460) (lf 14497054780) (lf 11745239183)) (node (lf 133603213598867) (lf 774711501327269928) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003407855771) (lf 115455096930316) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315707) (lf 9002902895471056437256) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838921751) (lf 113260637044800) (lf 8707746009480191049784) (lf 5838921751)) (node (lf 138001260109979) (lf 138550008840236) (lf 138001260109979) (lf 138001260109979)) (node (lf 6778560549) (lf 122610043371558) (lf 6778560549) (lf 6778560549)) (node (lf 8657969249) (lf 103360267517964) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826971) (lf 819740897712504856) (lf 1062968272603676742) (lf 1826971)) (node (lf 7047012421) (lf 116562057658446) (lf 7047012421) (lf 7047012421)) (node (lf 139104396091565) (lf 114362363404356) (lf 139104396091565) (lf 139104396091565)) (node (lf 3277107) (lf 118757188665364) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 103365502009386) (lf 13356032135)) (node (lf 129205167038635) (lf 7600842270470639566876) (lf 129205167038635) (lf 129205167038635)) (node (lf 119311307530437) (lf 1135039055815114848) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147447) (lf 1098953083654012936) (lf 8121147447) (lf 8121147447))) (node (node (lf 114909770817673) (lf 1116985074618228776) (lf 14497136710) (lf 114909770817673)) (node (lf 93696104730988573316399126) (lf 11275075624) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12839366271999406669852) (lf 882786897200971796) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792889672658288700) (lf 114359141564428) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1946378259) (lf 1135026963804553306) (lf 118759604682808) (lf 1946378259)) (node (lf 68723839311901) (lf 9298086849239174463532) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577781927) (lf 13154115652) (lf 16577781927) (lf 16577781927)) (node (lf 3326211) (lf 14496268300) (lf 3326211) (lf 3326211))) (node (node (lf 6509830161) (lf 1080956277062172696) (lf 14497218652) (lf 6509830161)) (node (lf 15772377291) (lf 16107044960) (lf 15772377291) (lf 15772377291)) (node (lf 16175194319) (lf 1062958370959122502) (lf 16175194319) (lf 16175194319)) (node (lf 3440961) (lf 93464662720548) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1138699) (lf 3416479) (lf 891806191687614506) (lf 1138699)) (node (lf 59926403964941) (lf 7600896313666168111132) (lf 59926403964941) (lf 59926403964941)) (node (lf 1761367) (lf 1004410478170505224) (lf 1761367) (lf 1761367)) (node (lf 66528440295481) (lf 115457848393736) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12013723795) (lf 12483584058) (lf 15839395948) (lf 12013723795)) (node (lf 35737953558553) (lf 1080956277062369320) (lf 35737953558553) (lf 35737953558553)) (node (lf 876645) (lf 1564708) (lf 876645) (lf 876645)) (node (lf 1056887) (lf 134148203511820) (lf 1056887) (lf 1056887))) (node (node (lf 51129505521677) (lf 7822176171160722800656) (lf 8707755018878469062716) (lf 51129505521677)) (node (lf 1564859) (lf 927837185984954414) (lf 1564859) (lf 1564859)) (node (lf 7315742763) (lf 852031) (lf 7315742763) (lf 7315742763)) (node (lf 3326229) (lf 101165002326036) (lf 3326229) (lf 3326229))) (node (node (lf 10773348923200854310916) (lf 14362001432) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912858300615) (lf 927843783054721082) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303419347153) (lf 13959422044) (lf 141303419347153) (lf 141303419347153)) (node (lf 3260747) (lf 891813885987192868) (lf 3260747) (lf 3260747)))))))
set_option maxRecDepth 524288 in
private def p36633 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b060f992c0a49f13c4927527983ea49e292fc38124bd4c262f08608a54b03b415a92a502394c1e0ab9305906a1e0e43987828557087c112855b05554c0e07e812ca6030a9c06380bf00e94bfe28d86508f8f21cc3e352fda5ee18f297dc5e10c054be60b68192a5ef1fbc43452f58efa21a2979c55f0d414bc62d885b90a550a9639682a503954bbe02f856107794bb606380c3004d4bae273874309ed4ba67c790c103023c8a8fec17523f94b9e1a892e69f7b3ef422a84511f513ef67de845d234d110e1ce8442a5cf135c97152e5870602fc2d7478f8fce1e3a0c4c18b050e0622971c1e117e14b8635d834489f7139c27d43a580820e9296fc5dd0bb614aa573c83510e321cc4384a0b94162b9c4ea830113a52b9e186830715cd282e18783050616282a96ec03f00e9284e389871b0de1110e315844293c3284c4f052dba1b23e54229910a8887041c2214bf189ce1d0c27b928724212bb61cd85990a550d1e1bf83468f671f643d94a1394260c2417f8aec94272c041818bf093c3284c4f082fd143d4b6607e8444a5af005400e8074a5ab4b3496852d389e21292968c05304494b3e27784f1087d4b362af855b0e590ad60f782b4a5970a1c77452c9873a03f4221527f8d760d1a918c74724fd1ed61ce84428ec300fc03c4615a4621ed22aac0b105390b5e2aa861505ae14341068761108d4b1e0f1836725850d261bf8348a58b0dfc35d8348a58705b40cb52c18b32025413752bf83c6039a156c38305594af615491bd8bd2179429551ab83da020c12a519ba37a46ac1e1919a8f5b09fc3d651bd878a0f048de52bb87ce10041fb4b9fa5764af45c9830d173d4af617f830717754aee50389f5060227e295cc71b256f1c4435352b586fe1874310834aa4570e4c2c2922b255d4ace01b92aaa5630dfc30e862106894abe0f6808b04a94ab6329861f08e94aae29b83a08f5b14dc2bf838f03da020c01b82550f5a0e823f7c82f0fdd1df6417877ca4270c3c31e47af8a821bbc32847a7871e060c92b92770fe21dfe3ec877e8ee7146428d86c68cc3144428986c682bb1584909413b83be1cfc27385d306fa02c41918831106e222442f87910f6a221c3b9885d25520a7406b80d90bee17e41268551008e020c015857f0a5a09543d887af105e21b43ad88410f4e002c286820d027619840d6870f02ba1aac1a452a98ba60df4058829a87171cd41bb81e106ba0e2a953c737071113e6273873f09f1212629a8848a54b03a43bc52a3a52a1d1439652a1873213cc27883bc8f7b022c12940e990f21ef2072c0e903660392071c0c101c54a7e0838446a50b0ddc942529d804e486415e82f4a5371f6c94cc8890f694a5e419878990fe1e2294ac6b70d6a14aa949cfed209e08b473e52918b2217b2111c1f10445484e0f89212a51f068c06b528d82c612e2945c5d30bf1104627980cb082110d635e843509894a2605f80e4a50f1f8c41cc83b10714a160f0838ca5071acc0b3832aa5030dfc361927f8bb61cb293ec4ef06fe1b14396527b8c961bd293cc62b020e0b120cdc61b0a5619a432a4199833206bc0cd526d8a1a49b42d6527788ba03b408e46a98a6607f228ec0910a3e147428c827102e2009a352c6a90e261a9293ac84f0f3549ce35c86f0a2730f1489c5271847607ea937c6d30b59145628a850f077149b64268879107d49ae369845b0c7d49860f4803524c149a62be85a8a4cf15fc13f85a8a4cb0efc89c5263866a072a92ec7eb109f21b442747ada4ba1eb23acc75910ce18fa930c28503fd497e33b814905e91fee3fd925d90f21fa292dc017001e01da92cc7fb10f21e5a92bc53b007611741d052558c521b14163525388aa03bc08e52518a7a07fa927c67702921262926c1d5035a13dc3c888891061492e08e92498f3a1dee42b877aa48f029c922c7fb10f21d8a921c1830151490634688758f0a20ec43a523f88de01f291ec4170bbe181a437c1b303620ab439182f68b5f1784156412f86f604dc32f82dd0d1a1f14444886e82531ae4262407d825e0044094407b80fa003403d45ab8b5e13fc2d5460b81f20492302c6050e2a182a91dc57d0b5948e629585ed0c3a1cb207cc0f901ee072a91bc7bd10f22192208c5eb082148d61c182aa8df713cc2f584148df31be438886faa40f07d490347ab89e610423b0c7610f551fd641787f4a4671c3c2fc88872463222442c47f390f21fea3a7c74f0fe548be43c87aca45b15fc91648498daa16b2409c75910251d4e3a988488f7f1d643df522d909a16b2915c3d324531d743d8487b8b5a20063fd887910991e9643d87a4854f0e0c153475d8eba2002913c46d24491e8e43c87a28f971e8c43c87caa44b0e5c1d2522381fa118c0965221906e487e42f8772a43b078c0ca521b8286051c0135219828a050401352178d7205bc262521581620362909c05f044948461bb838aa41f03ec162465980e201cc01340d1813a0342329c6590a26194a906cf03050a41ba905cee91fee09fc7e95209850a3ca2903c0fb0c420b12902c1b10372065a901c1b30376065a75dc3bf078a3aea900c2e1063507ee0f481faa3ff07c428d82bb044d47f638c871104ba0d228fdc05700b6072a710d1fb1c4200ac0178ed69c4347ec71a80351c4147ee01680330072388a8fcc27d05063f4a8fbc1e10711) (ReplayFast.packedGroup 6 0x1f8c3ed87e10eea4a6442e932b134615cc03685f5050a036a995cbbb17ca1d0459e8bab15c6078c995536997ca0d345398bbb03a61d049a687e3107213ec5f0536787b2131a9b2c6ef08f94d8e29c828524c24d8693a85aca6bf2f941a68be90e662f845dd81e126bb48449adc7e3107213ea99fd33f07f54d6650383210612429a9abc1e326594d561ee8096a6a7075c503535190c217e29a7c3d90e0305e436284c68bf7044c0c545f58bf61c042fa534d83a64ce29a4c833106e219c42e86e10e0e17da99cc74124214cb606080e68c032b8c1a6932d17762f843a181e124221f8c3ba934913464ce42de806d01b220840598b7b178a178420b8600a6734d244d1932d26722eec1a68ae306d22cf45f081e10e8648443f0885d0fb61f3c3f1877506ce2eac5f2934b80da15cc06d80d90bf217ec13f81a30e0e0cb29a4d32d26720da459e8be106ce2eac0f193470b7a10741f992c124154d1e5dd834d03c22b8c59e874324221f8442e87db25322f94995d34701ce10649955347815602fc5bd85d3049e0a6a9a2c7750fc54d0e05f9234a6831d0c908533f87960fd299ec1831f2148f62de923ca6732b8c5039339134601a403d8e48a67702cc1fd533994e62f840ea8ae31fda107420c8be5178a15cc39f85d1265e17e299bc5bd0c094cd642e85f8a6671ae426353318fca218a997d32709f54cb65f48be10e6a2b8c1a68a0703b64cb427d47858f0a1f8a996c83d0fca2eec18487e6a6572f142b985d10bf14ca6986932790722182955d2ab01b14c962f09234a64717ac91a532181b24aac2fc478ba43e1e2a98fc8130fd94c7635684b6a637048c0ca5319a61a1b844338832a62f4c2c98ad22101b14c4e11a8ff48f671ecc3ca5311a162417485087ad1e254b563af8830a597013c02881caa57b06b442352bb81ae17dc955c77710c54a9e2ef841280eb005c03a529d90ae1432946c0b301b149ee7f3853b1ff149de2288f82a4df3c9488d827f20d949ae42e85f6a4a31784154524d8fae20f2921c1070c560b1a918c00d003204b2915c6df0a6a1b8209dc37f02750a961c182a4a42b0e6c95d51f787024a72505c4e724990aae0f882aa85af07ac16b49e187064af2448c1f125a913de39d84f6911f00cc921488d8a6a49aa445c53524dd04be183812e81a3074406848898d6e48c2443c08b245521fe14192ca8aab0df42aa487d9416278243cc377254d21ce1c792aa8f4f00ec3d347bd8b0a1ef2437c4e9251921b60da886e90bf00e492846a983d21aa241dc03b24ed20be3a2927a83ef07a40fb438d86ee0e3214dc37d053509560f6825484a707b412943d787260f5a410c1dd24290b761bd82dc841b07ac106420b83d6082a14ec37d05390a5e1be829687a70e4c1e942df86f60b7a16dc37b05b50a661be829883fb07a40fe41f983d207e20ffc1e903fd0ade0f782b68fcf0ddc8fb438986ee0e221c3c377070d0e161bb838487430e3c1d0442b872a10aa1d6c3910759109e1ca842688530e5421444b989d212e21fdc4ed07f51e463f387908fcb1f9c3f247d78fce1f5a3e4c7e70f911eee3f387ba8eef1f9c3bb41ad907606b23c6c83b0f19202e41d880a8fb320ec410477590761dd23c2c83b0f09002e3ec800a8f431f643d0476b8fb21daa3e1c7d90f851d6e417875a905720bc4154769905e1da240ac82f1029217642f885c9013217c40447f990be1fe240dc87310351fde43987f690cf21fc43e47d190fe1f42421c88910851d7e444875e903b222440e481991122062402c88910091f3e44487ce8f8b22243e2485790ae219a414c8571051209e43688268ffb21b43fe476590da1d9241fc879107d1d3643c874c901f21e4407470f91221c3a425c88b0e1d211e447870e908b22343874843910e1c3a2c3c84b0b0d1436421850c90832104286483f907e14323cac8470a191e4e422850c835b1e4c0d647918f2a06b23afc7910359002e3af800a8eb71d6c00547578eae002a3aac75500151d463a8800a8e9b1d34005530f87ce0ffc1fb432986f20ca2195c37906550cb61bc832c896f13a425b448189d61202241c4eb09050ff627683fc87a30e4c1e843d587260f521e7c393079d10b61ca842ca61b139c27b44f589ce13d2975c1e125d54b861bf92e0874b0e5c1d2412989de04a2968c1f125a12bb60f98aeca4ff0dfc93f52d9873a4b62985c1df09f14a163a19284a55f1614957529f8c564a7a92bc38f24ad498629c92608a2b015428a525583ea4952941c379250510d627784348b5f0e0c2d742a987060aa2157c383055d1056279841484d307cc134426d83e609b2135c1f304d5130627784c087cf0e6c1f3520f83ea483a207c4f3081d1036279840c882713cc20942f387020bca17bc38105ed0be61c082f8887f0e7421f434b86fe0d2a1a2c37f06890d0e1bf8342844b07c4112422183e20882113c1f1044d09be0f9826e858307d416042c583ea0b12223c39d088d11061ce8440843f07c410f43bb87320eea24ec4f10939126e278849a893313c424c42f187020bc217ac38105e90b260fa82c8858707d416142c783ea0b1a138c1f304e10ef61cc83bc87730e641dc43b587320ed21dbc399076d11161ce8444892b13c424a449789e2125a262c4ef0989130e27784c2898f13bc26352ef87324bba967c39d259d)) (q (ReplayFast.packedGroup 6 0x201a9f0c7110e2a131c0dd87aaa7bf1f443db478f8f1e1b7a9eec25924694f6610782a9054e1c8c9ec53db841e0ab49ecc1c105ed4f5e2b0805f07754f560b2832aa7a7095c991c0cb26454f463b587f0a79f095402393cb8eb61ec29e4c7fd0ea94f06031820104914d4e01f92cb004d29ce8ca8fa508ba45ba48fc7830fbe0e3248dc55d0775181e23892248c0303ec095427d8c0e29cc0f1827d0c02247c48d92bf01ca06ec05d80bd032600fc0138121095643e25f4c5e117cb1d1c3044be18a22148432a4bbb84ba4f225d5c81b10692dee35b826e967b01a406c49a3a42206343c687e2923302cc06b46078c0e09f459e860115c5181e4d18be104fa180485d8bbb0c0e2dec48c8bab06a64f2a303c27d1e3a4d4c30093c117ca2fa43a385bf0c0e1c7437b4be984fa3c749a993c117ca180485d8be90b8243fc36c90fa95c742ec7f682811e3929ce300827d217629cc78e818721f509f613e841d15c54f2615c8026a72305a40b586588f7f04d409982b50f7e1d5a9b4c16126d14dbe0b4816b004d2b8e5f08ae3140f076c5034ae395c62f829b4c35927212b8e5f2936927921cfc5dd838d04fa078c300891f1236480c0cb80e102d205ac32c936f15c54f3609b8158a7931cfc9ad536997ca29cc9e48b3d17760d6c9b453c994e618045dd93c927972fa430093c2a79313641af90c0a78f1c2c24153c585d60b12990c57300da4c829ddc16d2589056e27d930502b54ee62e980b1106220dc94c921f10ba4aa49e580d697b71dac42a491984ae0a2a13ec9a317c209f45ed8b3d17761d0c9a9891927720d3c5f48bab0d761d1c30085bd0ded4ee63a193c4a76b19bc39653958bb20fea312c6250e592f6e30093bb04f92f3e2ec829a92334d4c9ae427d84fa2f845f2873f13464d4c9ca427d93464d4c13e8be517c22464300891f12364ed459e93c717d22eec0cc920327924f345d5816d0d760d1c96280fb04c24f3c9e882811fee0fac2638bdb09922f3c09180271fd612bc7f7846924f21bd410d93b8a7a31cfc9ae53cf850a0a1c7f253cd967a1cfc1a7935ca79709fc2fb53c997e20a047f953c7a76a2cf45f08be50e7e268c9a98bbb278b4d6c1c553b597c22f9439f89a326a609f448c860117764ed45f493c38b8e0a4a9dcc71505594ed6300920327122eac1a9935ca71305b49da427d84fa2dea95dc05500ed09f65f289a301622f8439f8bbb2782035c95d93890eda4a64954827d27722cf29e0cbbb0e7e174c9dc8b3d278217dc42c886325321f94954827b26814f06143827f26824a6c95453b98e7e180427d85d3106220dc94c885d255217dc126859d05214aee05885d325754e8e1af873724212f16126828c8baf0d642eb491997c229cc48c89a303a24ee45e2921f106e4efc5f487470b7a4e8c27a53bf89b24ef639a930c978b2f1457153bb8b820a4a9dccbe117ca268c53989190e7e2b8c0e88601140e01a403d934b1cea061c741491d906e217490f8831253202c42e9928b0aaa08d406c491997c2268c5dd874304520744300937917d224643a385bd27464c3448e8bab0d761bda9d1c601099a1bdc35c8bda923b0d440e8883d0fca4d0248ccbe113460744300891d12322f949d1835b06a22cf45d593b916f602c409d930b030e133406b8bdb0eda05e494c92c5049a4aa29dcc5c7276d4e8e4d18be517c21d0c0e893a2a6f307441af9378a76f095c14653b584ae4e049d2c71d06914e46357832ca71f163c1354601a74a4e449c781e30c02247c48d80e501ce01c403981bb0176009c0ca90fb024203f45e790f7089a112c88090cd2767151491253a5a74a10749c753b1a4221b8443387dca71f268c9c78be0a75f083c17b81c10b5d4eb6127832ca71f2eec3a181df271d211642293ab9036120a9d4c06b01b14e9e35c936782de4d9a9d2cbe117ca2eec0f0873f26b62eec1a69338a65f4cbc2fb53a3a6b64ce29d0c59d07e94e7e0ef806b273b13ec9828158a7234e445f0537f8e824dfa9cdc5bd273310743025397854e0ab42f2826e8ee31e0c3b85395940e4d2e035934b01b54e4e94c876ca7232eec3a18a7303a64e3e1a6935ca71b01cc072538b87121e140ac53698e82074c9b4537181720ff29a4c4d90b4a1cd40ea9349261948ae20e93708baf1abc0b0837909b21cd40ea84e7106220cc3e7878910ce0cb4195818b031a1b8436f922b010615fc30980ed0b52213491780e9107e094c15a86630bae210a99dc5d126754e260589387a4224d1406b53858d7e05c415f834aa707174c9bf538184ae48d29bfd34d26fb4cc42fb478f8f1e2212784c2851e114dee0b386b306593c2e7858285210d4d1e96f86028c032f845dd81e10c022b8c1a693410fc61dd49bd89a3268e2f1620b8bc500da4a329bdc41d268d4de626c8bf0a6ef059c25c537584e20a3a9b9c0bf257d4dc62e08604a6df0c24503536b80a6088a9acc0d92697487c41b84faa68f2eec9ac8ae28c032b8c1a68be50c021cbc5f0936b17761d2c0f0921106ce0da43f187db0fc22eac59e87750f9e21749a3934b13454d1e5f0860126d61d2c1b38bab06d2078c9a3536d82de131a9b5cbe10c021cbc5f2834d14e607545dd9369a6b64d329afc06d01b14cae0b184d30d5a12e2300c60115c60d345f2935f26d20d9c1b48bbb167a1d045f081e12422) (q (ReplayFast.packedGroup 6 0x514243dc0850afa21ec1e95557806a00bc715555584ba05d41a1531fa63e0e82aa9c79f0fde554601e853f074121de39e838910ee1a22aa7c53d0c2607f415a80e90f2d268e0e989a2aa9703d4aa5554d8a7e536e01e94daaa97186421642078a82195a102cd2d03d60dfc1c18207040a1e543a6857900fe09c2a6dd4db03fd16b62bf85acaa930d4c59748778fca21daaa3c85710a1551615b87c30f29550e3f2838c810f04743bd87ed0741012e0f580870096002aaa0c4af0859274e0a989d2aa7f1d343bc553d8c7a4bd408e553b8afe16a2a98c03d2a6154cea998d2ca4bb0e8492e85a8aa73536c0fd553786fe0e04a66553586fe0e049fb553384563562a98d4db03f954be342863ca9b7536c3cf552d850a07eaa95c57f111554a604284af07a9547e0fc943da4ea16a2696d43d1b0233fc6968229047654aaa1ecd812a3e54a467f853303f61e5c3cf879b0fe61da4427952f2a3e54b4a948cff1b0214cc6528d6b07d2359c6bc923b0afa50f2a97cd852a5a0fbc6b5552d9b0234b4a778d631ab954aea478c769ac70efc6b1551faa3e33faa94ccff006a3292a93c4610d4d54960538bdb2475548e0299402aa431d8c3f983d28f631ec43b494c6aa3f34b41398d271a9209dc652551d8c3e1ed2a8dc6d329d154661bf83832a25545e2908270aa2b12a4308867b0c79544e149828b0b1e09c23d9c5850f664abaa75d22f04a9372e183830d1681349e1bf8381070609aca7582689a1b349c29985311a19349e6e5853f1a4d54463a98576aa1f03d43a6415790ea055aa86c22700a6092aa85c7ed0c26542642b863ca92b525456855078d0a09f2a82c46f0d4d540e2908650aa03003400c812aa9230e04a4854ff85860b0428d8019044d53f604180a2a9f7166404a8270a9f300bc35454f7a9422232a7ac57f107d53ce2c283d2a9e314f40fe54ef87020e0ca76c56100be089aa5cc03902a652e2a75c519002e089aa74c53903fe49d491d543d810a50f405354e78cf612aaa72c08529b1538e24294e180aa0eeaa6fc08b0b0a0f52a6ec085014d536e3f783a0a9b31e7c3b480a68c731e7442b8638a9af0dfc1c094d5820e18ac16445a7909e169aa69c1f729a3530c0514bef98460c1c5f74b4596ae0bfc5a2521386fe0e0c9c743058c2603b418282b50f8203a43be88652426046a182c303060a046c97a863ca99f107407354cd8c420b0aa65c351175953265ed80a6a98f020c05354c5803e04aaa61c7650f35181e0218606a9831a6c18d54a3a94607f2a5fc381063552f601f94aca97729a4533835314e952e608d92490d5152de33d831aa96b00e408d924903f952ce24292c8a963186407a842aa95f00fc23494ad81fa04aaa55ca031402132c50454a98a8a11ac1d246078a8a181aa53c7190e4e1a82a52c1ff294718f4a50c8570f39527e364817b06dd5246a488318a93b010c912549b8a8a0e92a4cc6130c79525e30f92d8a92b525417e830313f152564e882ff15a9524e1c08316a9231c641c08727062e1a82a47c38107065236029821ea917174c2fb52a788364a9aa44c1b30376064a3e2c7c50fb5521e3a0938783ba4e1aa41c51b0772520aa42c1f303e20aa2a41c43d093952063a486028c4b18a4312547f8d5e1b829eec02725da4f72a3ec6470c9e46f2a3dd235055a096c109852aa72b02e49ca54798e261c8c30153ff83be02cc9ff84faa8ef078c0cb547582f21b142625473817602f40135345a68a0e32a38c1610d5e0caaa37c67505f151b639a84cb261951ae3a194689233077c48c546983be13eaa33c665027e0b72871d0e307824352a32c4d91619518e11b8ff4a8c339cc857823b1fc5517e41a883710e22174346870b0be5517626984d1188d516e20c83b8a8b30c1c09b865f05b9515e79282851fe9515678982851fc53b8e2b78b1496d306140c38ee294a7294c5b484cd14b5294e26584d914a5514e7f89111050a3c82a28c1490939272e26589caa89f1ab498c544d83b60562904cff92412447aa25c65d0d1151260b48192820b041408081caa88f010403c5445885e1252a21c197258605ac1375441801e005c03c543f8e764e760ed939ca87b134c1ea543b86fe05b40e5543982da0d22a1bc16f07be131aa1ac7110c1150ce03593cca78b47fc9e25431a6364fe4013542f8bd6032c209542d84ee33faa15c16b26ab03149aa54299fca3c5413b905ea84f0d3ca12c24f26f5508e0c880f8a683093c1a786b302ce4d04a10c32d0fa21f72a0fc58f04d94eee1b393baa83b07849a053778d664dda9e1c3692785506e0b6927ea833188432a541783ba4aa43a092990fb60e329efc6b327bd505691080d6a827077c9ac5411885e126296ac4e702724b5427d5405a80a05cc160540f8a821942a06c04704194fbe2f593eea817070417c540980d60562a02d279280a0b0aa03c59704dd501631484c4a80700fc03b540182820bc29ffc3fb1013202441b53fd86c64b0a9fdc20104854fe60b4812103294fde07d82c0a7eb052424d47c98f921c3a9e3c44708f520664028819278e0ff29f9c24d26454c6639a931884370ab4108821b06394fc61ce839b09854fbe06582aca7bf093c95493df06594fb60ac93eb834e03629f4c41125824c8a9f3c3e102ee131a9f2c03f00ee4f8e00c8124a7c30f649f053aba756) (ReplayFast.packedGroup 6 0x1c5c2778e05089a12bc6fe83ef0de2570470a494f9c2e1a146d347938cf611b496944259bd60eae23680b6800b35f40058d8307565664212838f0a6200dc00287931bce37dc225861107421fa44a7883f03d234624a7c4f109e615442a78d3925de37523c9cd830a62253c1e28792929f00dc22595290ff60e823c9cd832b321e4a002cd7d00160eac2128d832b3200141e28793991656d41df8dd8800b35f400583ab084a360c00295e1001600146be83ab084a360cada83bf1ba900166be800b0756109401b8d830a62112c1d087e9101e1e8c28485030e2e13c40db81bf0e4a161425795d7085a001407587931aa6366c69583c5192a00fc25486a10b0e04946a38197045e083419782cb05811e4e284800b1afa0eac212844b006e360c29883a10fd2203c257842d01d61fcc04283d12bae16142be87ed1052215c3f8876b0af2253cac886370dae0f1463c8c7b18ea324c3c9832f0512003c137494f810a13c4031803f2b1e1e4e31b86d1024a05ec05084df0ebb02cca094425884a36f2004c4af072654a43ff875d10261e4c004842c8eaf13c427985510a9e1b3669992ef1b7104f622684af0c2214bc1c995290ffe1d7442b88130f2618dc213842d0a9615342a786cd0da204f442244259ba256646e1844d0c22360c29780850e2e1c940bf86a10eae36e41e1854f18fe161c69981eb009a253c6c88a9d0849253e2c38d3303d600fc04281b7037e03ec092817b032e253c1608a97153b00d4688494f8726253a54bc2cb062a01ec0678d11014208bc3b187a30419253e191832f1aa2344413b87b28eaf56646e184af010a13c40db81bf09de13cc97783b5076e34cc28d800d008a006402a81eb18fe00ac11a84251b220b1c9078125062a065c1b1832f157a344413b8d50884b0e4caeb80f50ead0eae6e3872500161c5c34f8d7d1b0614c401b842507421fc43d08e1707561a146d3894f1a4608bc354494f9b06175469f858711070f0c64645d589e213cc69f92ef1bb5161e01f84b1847e566a212c4571c2d108e27884f31a8e4bbc6f043ab9c2e00dc298871f0e2e13bc22b83a10fda215c1d58473187e311426584cd0c6e312454e860d0c26184437a83672ba6365a1d5c4570a6213c427780fd088e183431e417f89e212a2079c043016b150c912400b99b6360caec95db001602dc708400b801602d422580b71b8d02d6acb84f109463812005c0b52b2e002c2578d7281e3163c2e4400bab2e35cc1fa80b5036e06fc27780f10016065c6d78187152d002e27784f1186e253c2798c270a8202141c986ef1a22195c01a851b0c423644aeb80f5102e002c02283ab254236e2078c4f309de309c61d83f50a82167405a80850c5e06dc0df84e50a6200dc1d087e90fe21fb43f9880f0ed620a4a9495d70a12160c21680f101e605fc54b84e30142065c36487350166077c1a686dd0cae220c3108c63035905fe05a858109de30ec1fa859d02f605fc26c8c470b7a30f41fdc73f265d02d6acb8de71bde36f4298803708960e843f4880f274237d42a080b52a96365431086570dde57740c38db2816b37bcacb8de7089637d401b853107421fa41ca84f109e612c4aef8c391852254c2118425016a578c6ea854f075620fc3a685d501060fec4058586abc713c427983b700aa57861e28c84abbf37bc26584cd17a257760db81bf0b8e1bbc0cb8db31a320a0452855db8a8a5272aecc0b719dd5746299803503fd336eae88cdaabaf12bcaa555d58c42574e07d82c6aba311bc6bb55638c42558aae7c27f298e4f444394aa18c2228d49294a93895e2a4c1d48aa08eaf204c3ab55cd95ce1a32ae5c27f298d56662319598ab93184c31f55c789e25716ac7863cab871fec4395247a48e0f52ae0c6d3188156fe22092cf2b7b00442899224ab771194acb55b98d364b4aadbc54508d65272adac4f109e65632ad9c4672b3156c622f83a4aa5709fca954c4789de2a7c62084cd188d56be04a859907cd56b631082c68eff1dfc3f840b789e2128a05ac0b5016e1d32ad5c32f06d956a627884ef2b25569e27884ef09e60ed41db8519002e0f9aad2c32f06d554e601e9538a957010c236812a946b4bd431f4a3189de52aa4e2c9c5146a28b426c8a30946b13342698a34ab471a842544bcf81722f3aad0c5bd083d567e3b2930cab3b16f430153358e7e4c2c3b2d3270bf11d563b28754833b067427d4ccba66a1f8265bccb71995566e0298078ab3313c42779594ab2f187c967559581fa1102ac9c39d253d5646278958f8cf612a2ac6c055076d32de27884f3077e32dc1e283b700aa31aaac5c65d02721cf4186838d0fbe1e0c40d887102b2562624183c30d19561e54f84cb152d5616362817906914ec639b86ad2761497629b925cab0707c412149cb89ce135431984f715ce1a224e2c9c51396271aac0c465074955fe3a486a6aafb037c20f557b809a082aabcc28510bd39be13b8e6eaaef142421646178c2e1864195556b850255aaabac32f258155ce40a87c0aae31e84930556f850207faab6c6b9098155ae0c0924b03fd55a61fc9560aacf02140515565895619ac2515563865e0b1aab0c0850afa0f4aa06c57f04fe46aa8dfc3c3237d1e962a8940c8ea31e943a8555f85c20b123bfc77f02355576215863d08fe19ec253555b812602541a455598cee)))) (q (q (ReplayFast.packedGroup 6 0x56e0ed815aa5df1c74a1a52d583b64b5210dc0c704354b4e0eb934aa42b164490a51f78a4e47da967c52f2a5d4ace20e80e48c6f14d431b52a7806a55aa4e5c73113954a86265944ea53f016c9e25271a8ae446a925c1d72865485e3a09382a37310749964891a91e224268cc1031a3132660ef8c989893133462451a5806a54b28ccc03903f91fd622787f49f8f07a4abc4ec9806e0e8275cc53724753abe266945c9d5b0d8c9c44bf183be2fc227bc4e709ed094e13f82529a7f051469f4cf38cee33ca70ec35b2699038e20c80e2987300bc61c47a5846a1e92708c5452b01383601e95569c130d64a384df788c652ca6fac1d3274537be0ea93be9bcf0e3c95947bd83da1ef242fc1e910bd1f9e3a187e69bc311a4a4b4dd981824a9a6a1c4ef242d10962128d429bab06bc0dd80e69b7307d40f98db386da36be1ba8d9f82da0d2a6cdc53f08b2536a422c4551089094e041857f04a5365e9cb8268825b03e40964d95807e04aa6c9c67727e93646986880907f935de2178d6f82de13126b2c04100ed10e635e84389ac301741db4d53837206c40ca443982de10e42624d518032050ca414d478b220f9a6a2c5590771350602c81ca9a7f085417b4d3d847a518a69dc12b032934e60f180bd039534ce22b845d1f8d34c669c8d311a660f0c8d24d319a623aba69ccd391a623ab269ccd33233134d6076854a9a670f141e091b89a633b241df8eb89a5f34b41168c769a3306fc0de8cfb8c4a0b1a67cc4f30182072a67bc1f10732158494a4cf3a8a20524230849a99db12bcaeb84e319c3209c4084cdb89ae3efa66aca691762044c4fc4ca18bc614aa64cc0b1282a4c2a640c5a50e6617da639c0b30ba20ff2005d5610afa0fe400585a898db1c5438e86f098cb1d1434f40e383c6038a630c5d1266931260b18a96953307540c54a9783aa0632549c30105fe28ca4aec73b2895211601c8aa08f27184c15a40b7875606dc0df80b70f2656ec6628e05000a042c0ca80051c22060c27884ef09e637f41f48a931bd51fd607795408f2702dc63683aa8eaf03bc0768d968d9b13c427786818c3e111a2b5c05300ed153631086508a9700e492581fc8a93561c54c40b78a92358423580b6884b10940028ca0884b0eac212854a89fb12bcabb9528884b109469e84fd1a7e04f42a6846b1a8e350429786111a7632841f483ef1a7235142b4c57d0011153605b8d3e884b34fc1d584250a970efc69944fd89fa35842a4c3bf075513f62a484490a264b3c2a284fc8a9311241d283ab08920f0c05b8c8c89fb13f470e84551c1113f622d844f1c19108e3fa879e87570eac2114441803e0f9a211c4f109e625721d5c54b0756320422084230c223124639802f047614cc27884490baa07f43ce88572b8911066248c730476110463c854d0baa11bc64c824b15b111062a68c4918e608ec2a494b919aa17540bfc69b02fd0eae1d584fd08450eae27884ef073a4a7c1d5856b0d02112422e8441259e56f42b44681989231cc11d94f90f3a215c2ea86130a66571a2b5cc792b3217522b4c4f109e61b322a6c4490a9702dc2ea454981de03b42a48c810c560eaa2a4c4f109de03ac07784471901141622a863c89fb565c23085d489cb1e7c0fd43ab89e213cc670413d8a9e15442a487930baa15a43ab8cdb1a6a12c4639813d075631e2258c041096104f62a7855118ca108c2ea85690eae31842a6854b09fa141427884e509de00b454b856b0f2e1e7c3ce880f0efa215c340813d19011a0607784550856046c216863d0c7e04e434086ad108931962b487570a9e15442ea879308d656e22b5c23b03f915a62a785510ad615a4224845d08a6108cacb8c808ad31e4c2a785510baa15a4211869b0a9e15440bf85d48ad315ac01d8569152d318627884f318ca4bbc630456b8a9e15442ea879318f22a5cacc8c99007a320421184510ad313f428285690ad6528a675d4a103f9339e325837499c700e408d47938a9e15443c985d499c3364c9778d2e990313c42798d3d25de37623c9cce10f26320401c8a9699032a5c2a8854f19aa08e427e81fd0f3e1fbc27e871709e21c9425484a30d42112423583a10ead31ce27884f319024bbc6394ce189e2338423784a299c31c5c27887252b45336e27884f30769335627884f31b3e4bbc6984cb7847653e254bc4f109e62a5a64cc69b08de4b4a63dccb7196931e60028c9898eb0b841614c6d877e371a62dc1ed0a5a53d2558cc5b156118de369863698cf184431e4005800a360c63395a71ac9319e6b783e9077e358262dcc5b099a317a631c0fb02493126ada8d64988f0e849e880a6988b02dc6bb4c3f8aa2011c11a820a987314cc9384c378a6607ea54ec58f04dd2a5e2a8854f12bb33ec9778d148e3f07843a1838d250e4baa005c5ef083d00166c1800b000a33cc673871f19c2257467195b5078a31b24aec3bf19c11e4e27884f30aa2153c66a92ef19c51c7e67c8d8319de14bc2128ced0c221134675879319c6153c38f479389e213cc1da85490e3f00241f7857d19ed109627884ef027b117cadf4005801635f400284250e3e0eacad98d830e2e1c9434f84e509de319c70b8e05095e257454b813c8e3f35f40058005084a56cc6c187930e3e385c2978e050c2211246c1856900122a5e2be8e1507de37f238fce170e3e) (ReplayFast.packedGroup 6 0x2846508830114392fbe5fe8beead5f10cc24c56ad83c207540ed89c0ad57060caf956a9973e42aab53c72b0e52182a752d19322de0f1475256a58b2609c28dbcec523c20f0c8db56a3a4020912a9fc559076947a60d8953e80c3006c00b800d042a4864030492b8e461274495839d194146ee54884cd18353b2e8dd91e907863b2a6e5d19322f20f0c75246ff9b961bfab50c90704fa0c34458569f851e0a4c1b18270ad17286c0e78a8c8a4f07cc14744378e3a1c8c293862d086e009aab5ca7106a22ea2403c72b0e3a1ca438a968a87fb48541fa419d8cba0ea41fe8807100a206c418819d2ad5588e395872905420a8cb1152638e561ca4b44964724c5016602c83b8ad3b164c136569b8122072ab45d2cd044d04fe09f968aad3300942948444ad2f11d423e861f0ca15a5623980fd02495a4e23583f6ad2310c4254568f83e607d44a29241126559b60d8966cab130c34ac4568da4860bd2b45c4cd02c6282ab44c59304d54e5e00b80c7272d5a1e028814aad0b044c56c564d83aa0584b13924d065124aeb26849c916f22dc183892aab9b58cc32e95ccad071c8c0a496832ab20e648de81f103ea0be2b41c5e50bd21c8c1ce964f237a07c417c56818dde195ab3fc36d032d568e2ac95a2acfb0ea427d880926e159ee00d83b8acf3146c29085ecab1304e432e81d90e7a0d7c43c938b0fbe206c438958882af04dc32f815691e30e741cc955911e159de2de8c6caceb292c1a88b2cace70bd41798145044559c659f8b2f2946292ab37c17504d94fe607280e71baa4fe40ca803f28e559b60e080e6acd71c7439182bb2ccb599417c564dac9a126ab34c71d0e2a1bdab33c3b92ab159960dc834aacc3078cb3056638c8e1bc2b30c0c10832039ab2fc5890b9159760f881f505e532862f38ca0acb7135c08984f5260b4c140aa56598292556431582f8814b15bc0525657841e0c54b025655841e0912b29c20f062a0922b28c499092a051c1dc4dcb873a0e6424a4b459b962d12b27c1f5073a18ac295486d841e21b2052c3010149409681283c12035593621884aaac5b07cc0f894b29b2358b44f346ffa436126a347c61f0ca91a2e34786ff0d152e1e1d38d9097032e045c3564b8b764e6254bca9709e959261b386f2ac8f023413653ab8952514a8d1d1e123460efc8db4b85817204fc9d54b81970a18cc5c0564582724e2ab21c30d2a5d4eae1d4866527551d56254875509555906136808d01c158fe09b87352739450e8aa9143077e44dab1ec0ef0a9558ee22f849cac730d7c52a4755885e5562053c755014d055e0ab8688ac6f0cbc135563585f6092ab19c73b09f558c60a482f8890304fc240562f94e2044c5e6562d9496044c599546780c6091294bc20f04852a5e94b8a968f930dec33287c928cd4eae9d583fc97fb0c3417f8bfcac57078c67c54a389b20d7c3f34fc183b6528a7d6c10b08f53ea67d48fad077e3f0269dc01f02d634eab14c4c7098205cc3da56278e7e13ea8cdc245041e0c6c1254eb1a3363ac2097c56f025d404e1e283c3202558960a38226ac473afc0e55621807a0e82b0fc0f90295587639587290e460be4b0dc33b039558669ce81371725585e2b794a2ac2b197c183868ca9471cfca5184faac271d0c9ce56118206072ab07c73f2739583617f8b2aac1757e41225609895610bc25449e596460c344f2560782f205c4222560582920bda097c739025d580e01e81fcac0301042b555ff9b2a470e00c80769ed73dac71983c31e953b4e76991b30782470aafec71d0e2a57ee1b386f68b4f169c3cd557b8aae55eaafcc20f06354cfe41c880b09f6067c99f55f782065772afac0351f9253f2af9c03500023f26a6181fa9f633ec41e18fc886e70dcc26355f1a4b20f52af7c73b02b557b61dc80c7054d4fd676a805f27e957ae0b88658abd31cf49c555e780b608929c5c1d9271557961d18546abc7014424e55e199e612a2ac3c41901c949060bc834a9dab017c1114ecd8cbe490492547c58e7a07643e24ebb9772555c5ef49cb8cbe272a758cecd1d763ac275fc1bb2b0e0a9a75bcebf1daa0efc75b437382f205bc1b955df80ba12341dd55dd86620b1aaedc42f08e53f2e7d58d331f955766222849cab8f510413655c58d36151aae0c05300a20be2adfc73b2b7b076c27d55979ffa565c72555b9826e4e72ad9c44900f9568e202805f0771566634d83208f8b51643e28388ab2f0f047ff5591860227a2ac3c33501224e5aac0c33504dd55e60378ab8aa3f1ceca8f552f83b254baabbc1e12a3d4c1e98384faaad70ea4241555783c254baaa5c27d2a832cbc18689e6aa7f0704070519f87860f148cf47e7a5d64a1c3f3552f8e864d6c3f3552d820a111aa8fd5cd09f553e610782f6a9eb21c434340a98d3612aa052c65f0d190006054800101492b9e57384faa9b701fc05154b9861e27aaa59c0bf054d528e41b885d0be5525e5dc827d29070c34502547b854217b2a38c56f04f9518ea9f811ca8bb06bc0dd80e0a8a303fc162544f83c6064aa25c139273950d602a83b8a867184ca0ac0ed056d4fd62f58d44a7bb10146a253c58892194a9dfcb0306c228f29d1c11d000e029a9d0c1e301c14e260768792a707005c136534b854209aa550c45515414cd629c951e8f670e4c3d9532fa90a4f72996d1bd28f5)) (q (ReplayFast.packedGroup 6 0x116486757518a1e14642e45085a15e42147f1554988b23e42596cb2d2a922cfaba7d0d3078a3a0a6b1cd5d1ac63602ba6d0d3220a114c7c7574b86d2171c37c57498b161722ba3c71d0e22180a549c73915255d1639e935b83c24d6aba1cbcf272a5d0640587b8a6fb02dc6c143878e824df41c3411f8e92182208cc11f00060462acfc73f03aa567ab5ac183030e3e0299ed33d1e4940ce1cc9032941f0c2417e8a0e95e328f4581835915e1302660496b4ae7f0a84b8f573d8e7e1cd46124a8b89ae1324545573b9842134c60b573998aa317c2698aacae6f2c3cb9acb1909a6290a732c4d71cc95cce88a90e1077e434ab98c5730be95cbe792827720d9211629e8844a53f03fc94f534183c24d02a3dc59328f5411629f9044acaf19b4b2b56598cee59629b8c5d926e14d2e2c9934a9aa319bc6a851a58a724692b96c6b926d9581633b96049dab158476a54378d8250daa0dc367283555160f795448f7f04dc3df55e3a15e42841df90a2a7eb0154af15055a0aa08ac7fa53058ab64fd2906d66d05ed482e24e84a8a10b08bc82350338ab214aa7acc1db26093c2e008801900f13c269058fd5241a09dc7934f059e1242147ac827720653bb68fc8f0b1dda09e47824f0b850a3c2ab95c013003601e2b94c0551a895c9e7f8910f045e4142b92c3bf1fd15c8ea508640ae4305643c28384881715642059434ae3f014cb89570d8e3a1c8c24e81b909894b6e26e87eb904e1faa83ac27720e902860c1811d000e028293bd70d24ee4b6ab8ecf25045e3c02b8dd71b1f2a115c7c1571b88b6116486c50879fda43f4117904e9df33be484350859e124212b8cc0bf01c15c5e2ad8220aa872fb41818a1a97ef04dc09c8bf6a6531cfc99485f6a6634cc4b7648638e820764aa18862ae0b5c1457f547b8ab651ea784d71704f23c22b8bcef504fe3f6a7eecab9139a0c345604fd5a41609e49064f0b84fe0a1c7ea4e479d0e08ec7fb4e259c8e389277ccf0b1fba09fc77c4e4784fe0a147235087a10e3d8c13b903c9803156420285ec95032a046005715a6624ce2ac5d0af21420f147394e3188ae0e82716ce2d077e38c28e2c3c507824712a79c1d92b154cc699896eaa0b3022ca794fd195062d527e7cee91ede060c7f94e6589922902731c4572a99398611b8e609c8b14f488f42318462398c72d8e450466392a731ce63047208ac7324e639cc63a6a118cfcf047a08c411b8fd09f9f41647e782352009416611d822d20b1411629b8531208946ce29985390a7e46cab89c55b0445398e1178e62a4f749ecb88c53d0a7e4362b85d11308ba3e32989d3131d0a5c2c7245313ae224c4c7e65711847608b482a570f9d0a08e4724570da5b6115422e90ceae1708ec1178e60ae13184431f5707a1be3a041e1910e952f075454b570595e60d445225703aab212a2b80d0d52a9a3fd2b7fce7d21fa5bf61e290cc9cf3438c7428e79077e39da871d0e307860f1486451559d023fc411d910e93470d444d151378e7e567a751d1371d2a0f148aa4e6f9d46462c1e2916c9c4b389413c8e229cbb38cc7378e5c9e1709e478556fb85425a72b7cc40b25215b4e0fa96d2a6c30a149b056d18c565b42a69c08304ee534ab7bc53903f95bd629f95f49803300454656f3a142428c1e08e72a0bf3fb41428f1c96972d2c82f506fa19a43741df90fc969747e483782751fed271e4e38b4aa0bf417c86282791fc92d165a289ea99971d04665934cad5b20249ca4c0198020d545a949a382c2268aac8cb452b2227bab45c4ab2c7758ec25449c9a2ce0a148024157860e055a4dfc9bf13912d2eb56968a95072d2c52b834f150526fe18689be9527589c2b78764926315bc2fc48bb952624c41868a0e916f22dc45d56f1a1be443c1df90d0addf3c848878ff120d214ccafa56ed8e820e328a2cf250d0a3ca245bd145061a22daaa7c0ed2a9d5bae3a085f6a4ef49dc7c55327a64e17d29add35b25095ba6855910f0d0a444a7a4c3c11e91336e0898cdaa6bb07843a1935c96934a1ca0e4a8196922a041a78a54adcf4cc499c4b4b86b60d445a54b4986b60d445a447058e0a0cb2afac2772be959be970966f24fd5b9612c828e938f5ab40ec81d3138d3026604835306be2a02604cc0906a22abab64c4ab086612a2b60c10708f1493612b8365051929ee38e81712d920d2a4e4ca7b05fe27225fdcdef249a4da2498ca9317f522ee49888ba95cf15042a6495d8e762b9c4ae47298e561ca42c982712d8202340e5432985620ca2b71d25b04895b862e08526adbf07cc14556dda4865562b6dc04d041917ee26d85faadb3092c1738244adaf132c54556d583c213ea36dc8670db55b4eb648026ab9b1cecae656d1820e11120cec0b90e760672b67c27d13320c344b356cd80b21272abbc73d2aed5b2e4d2835f12e5598e921924ea4cb03f423949c18e3a1c54b3149bf93820c044df5145916e0c044594949a28a49948af493192920bfc49855dd8e561ca439182f903965774b64c72b0e5203fcb0856c784ba025aaf5c1752bd55af614785932d795b163a08388ad870bd411f82f8ad830244b5256bf895642aab5ec5ed0ab6090ab5dc1f502061962b5cc51f0a4a17b2b5bc73d07115ad65468c0106b2308216dc13705b50ef62ac83bcad670b8412256b18c420b125fec0c1081d) (q (ReplayFast.packedGroup 6 0x6112c26c28906e9612e20c8e5ab093076c0f08a1cb08f0dbc14958458c461112c21d4fb07e94be61b192f8b083121423d583f8aba19dca7056c782ea5b1ac1ec4d903aa4c62c1dc7450d421a9c32584a2b0731064ac65837aea21064a1a5835a81a0c5ac19c55d0cd65382c18c597066e09c2c17c055288d60b6564937115ed60ae2c4858b0e59513609b8307289960a62a0861f0cad609e2e285b70a5558be8de852b0b1e48d2b0dc2eb2c35336eb178a0496172c5458589df19b62912c12c7110c59608e3a286a6b04316242c79342ad5f2afc55c8a3929462b0aa81c5112a0546ce5ce8a0505fe2ee2822c66b2d5d407639187150d4d406e8d99045203a14b480d581f8c861924295581d8cee0c72c0dc66b09315efe3a497beb027163cc0955738512507a15bd573056d60062909800b033184c15b58178e2660563918608b0272a74135808d05593dd677e81831ee96046921925eb01f49e4848580d8bbe0ef2c05c0bf0559106e06085df08361eaa404c8092ef960260ea84cd2619601ebe1977eac67077cb1958058b7a58c63a392fa92ef21fc7fb82811e4d2596b18897700de2592b18c06d00d62732a06c6772c611ec63d8940cb007447c794827f20e1600612d89e0afff0ffc6b057fd87fe396abfdc77d02315fe610782acafef0bfc99857f582c20d640c656ddadba497a9e6c00f26e94ab617f93cc907f4ab4328479388ae3b22104c0e903d6184c076883f0e9a08243c957f3a6fa5e329dac4f127695fc605f94cf83c6533abf7c42f28e95de6224807d2e3555be0a4867724be0be41078320946f03e4095419f8a7a55ba06dcbef146d035606a819f01b51a3639c87df0fc221c442e97790d195fb61bd81370f21521e0599486afd70c8417b542186a24d340b09420ac53177c20b860887bf0f7cb1457e98162035a09fc73b027d5f9e72d8d928557014c15557e184d209ac00f97e0afcb3a2488e83c521b15a6eb8b8608a64f143c28d8656a08f4c9c985422d84d20234b4d422b845608b47394e619cc2411abf1c5d30ecb1cfc3b2977ca7731cfc9dc977cafc3146429082c72ce55f7eb689558af3b03d4bce561fac3e072aac8c3f12ede0fda5a2d5911689530e9e88000813f00d40ff94c3013d0abe0f982aeafbb364c76a9604ac230e040a096110ea319b417a420b8ea2082abedc539287a4692becc01f001e0492bebc28924255f5607c8d9492d707640ee896a867f0cfc68c4b858bb22e12b5ad6b51db2061478a57d383da020c3a657d188f6128abe7c3c51b0533ae29e8ceb2e115f3607784552f97184421657c99daa032c72d57c7aefa4a1cb7657c58cd61252be1c64d0c8a14aabe0c3830bd21cb2bdfd2df0c1105ce0bb817299bb36d46d6845919b9373ebdc8815098d0f96bdc852b07ca131a3c7c1790d8a0d1a2fdc4db0f1e17ea648cdcf2952324240ac39b0a822052bded78d0c3e186c0e1849882e705cc0134ecd860e3b32bddc4ed09ce2f02bdcc6bd0d8214aabdbc5df0f555ed60608412989713a427584e718955ece27684eb09ce0f6461657b189ce5ec42748bd6af6313b427383d917814aee02092ba9c1f115c70757af807e4aeabd6d7a12f57060c3ff97a99052137a40ac58d0a550f5e40a8868811713b4274808b0b0a0f5a0b2d7a502ca3382bd0c4ed09d25e82670c4e909ce5ea2213c4e909d6184421344dd89d213ac308844d09ba338421344dd89d2139c369844d09b95ea636984dcaf4f00f464e57a589da13a42be83ceaf4708e48cc57a1810a0f42bcfc1830852338426f48258306137a214c4e909d603bc214425587a205963f98824811348bc044825502ca1d32bcec61905695e6e00c821505810f562be83d49757589c5d58482ae8302e4ba057718c86192465051fb870219b4396507d8bc2047a83cc7412ee1396e02f8e5aa04b19ac3505013a3f6089a734d07920fa0f0c7344f479e863d1c1df8f609c9f393c8099024af3325e403589d09cb715841dc4e4f9cb639341df8e4eaf2f01bc0368966a80f0cdca0357958bc216bcbc7d78f05515e4e31282c2a94b14f4a5246278c6609f2311c6270c461cb2bc8c66f0e5a189c24e5015889a405281ac45120695e3e061826eaf1b187430d872caf1708fc03d57898d760d2abc3c35d24214d7e0ee935e9b4f048409192ec9b4b369c6d281caaf0b17641018554af071d049ad524b8cd2199c295438d871a069c3ef87832811247e0ee82ff123e492abc0c74925e2199c32186a0a68b07749a2577f8cd6127c34f5345a68a0362a04c1d728111e163c296ecaefb1cfca34577b8e8a1bc2343c73928d220d441b887110ba1a1cbbcc70b0bf15dde1869284aeeb190c632553387020c7c43e95331a0d5dce335849a907714ec41d861314695dc62e980b126414216740910f078a434282ad0851f9b415411c82331f995dbe2c683e6aedb0ed4a9f976b8aba1cb2bb4c51107cd5d9e1f980b507e15d969eb82ad0bd654faa42d485004e4bb402982acaec715bc57042af83e20aba629c1dd2e2930d662983a918691a0623e868108e95d860ee9210aebf174c2fb8615053924c639c8930ae8317649ca97410539045601c81fd24920452baec51b0ca95d6e30f843eaeb32ec4599834f17495d5eb8590d0acf7147cb3d57558a360162b8dd71b21a6446422e8f8eaea7) (ReplayFast.packedGroup 6 0x5491c5219802a486290dc0152435196600a8658804f0054013452b802a14aa447c1392c25215636985aa8ecf223c36987670ed6215c42a863f0a12222ab6fce9f07320da446056d580725ad630994a4aa8b03b43099544ad430764b905667863e21f4c45565b898a5642b11c91109962432af4c1bd30f14c7e225931eaaef174cc3e54d39a5a5fcaa35c4f12f794f7e0f097c6a0f3077483c535f81664d7a931d62324c54a4e21892929b7336e474f51f78a5247da748c1711d214d6e01e9874a08b127c82253598e865b52697cd2f19fd4c1e2f097f8833f00d40cf47938a761e4a980c5332f4525ae0f0896aa5db0774b7646678cce5dd2974c7432e794b8600a8295055e4bb2050c033014110de2948436a5af073cb2d47bf83de1efa94dc03529a5498e2c99262a527146cb3347c989d61f227e0c5d11f81493618695e88f6707b43d951f78ce247da3e2c2ff0f8941fe83f90669f5b0abc47f824f11c93a7eb6f88e51d3e3eb28a3c16727bd428e06087aa9e073c0c13a8ee89d3f07d40f990a325c223fc481834f1d3d44d6a0e929b053917de2e9873f255218542fb48c9a26a451c46450a3a1463eb474f50a392463a7c13981f503e60d741b090a330ae230a16cc2d903590b5e19582d7065948863f1880b272945ce01b94c6a28f132c465513589b2134c4ad4e9fadbe239216bc25105ad23de17d8384855f23dc0f881f329660aba469c5710bf10abe47b82af11a6451c20f48d391ee234cb16889891a744d446981f1019e3a7c122514783e207cc928513daf120daa89ac8f7045207c40f9801326024a4a871c0b32689367e2e8933092ab1364971495183ea07cc6cf48c7918e256c46584d112a9231e4a888c90992231a4a8c4cd09ae2542851c8eb12960d5c49942af819617ac157507f9e3a09dc7f65075a0ea3cea7d6c1f328510e660fa81f306ca4b820bcc17907313aa60e78e0909b21f5441c93bc90330ea440c4e9f8026006c03b489b913651aa748c2b90695398624293d69cbb127cbb94917940a169450449138d221a5c39649078bfa17fcbc648fd8a7e14c47fa48f18e461c5434f48ef8cd2158a470c4d109b6135c62c48ddad6a4ba245cc5df023d22c61ac8bbc873b3cec8c481831f450e660fa81f30d8a0d2a1cbcbd106be29aa011c0231d3e0f0c8b9402387820efc754401d802a1914326932c802b0054011801c814b1d0448f4023920e0e741cb83992bc6008c1ce80a5072e0e6418a88b111fa076409b96ed0fbe1e0c871815880470e5c1cc90e3120e22c4011839d11fa04dcb0989128f031d2497d4023814a008c18a8015003b0e5c00e807930d1148e3a1935a8047008c29188dd11720e7400e8397002a0e6403c806f11de3a3a291c0230a464b5c47045238046007400a80792565008e052866d073a008c291878104e6245c9d7826d31151e0648b8907003a00543c088e1245601da470c399073a0e5c4709135227a0f0c74748e187320e7447088ef9d220efc74d48e1873a0e641e083c5228d22a673990af0786428a3c0c0a50cda4ebc478824b115204e40ec88e1073a0e6403181590f022014c308dd930fe23ba712c415083d0e761ce88b097fb1d2435048bf8ba622fa5a4c0b326b124be04e824f1e0508ae1158e609217389472e490990424e4c2aa48f9969251aa46bc71d0de922de1e2907e91374884410439d920e0bfc47e890706120bec45b889b11ae2ff494b890907320e74aac890b03b223e448987432cf922fe100829c916f033c00e8397002a0e6403b8e78916719b417b40a5814a0e5c1cc96f090e31c6c37a468b8e7215bc766468983b25bb21cdc5c724990296255827d117e02941cb839b0b7a0fd2052c90707320e747d69559122622dc1cc839d2ab21cec1cb96d5106a21c4344862f08f6042c34588b3014a22e2345c1e107320e74aac873b260e04c409b849d125e196cabb46898d121a2c32f892ea7e3076c9834fad921622c4b50891302720e5c1ce873b03b62574983862f1f594ee60f19718924f0efc7c148bf917e249a975d05d1fc609e4858490f83be4ee245fc8b1120e09f41868913117e20f43f29284917f4bac26594a3121e4fc445f588d861e09f2c45d05d1fc609dc7895889817e5fe2b3ec5d92cf9621e18594a2b10b1db40694bfd87320e6c5fe492f8ade24ba36dc6db1065620e0608414b1031cdc9a2587f87524dc2c3ec7410bf153ae04280350a7e09dc2c283a129d61fa2c3dcff120d209dc7905879837e1cb298fc03d0a7e4c7caeb56038a7e580ac3bc66d05e5615e0b68342a2f345e41df9192aa7314fca9c54cbb0ae532a09dc91d027561d629f81faadb71c6c38886a29f8b155cb6d4fbd9f7a46bc7e2845323cd61ce350871b0de53f562ce8fd497fb10645fe58718946559424e4b3d83ae2cf2c37c2e9044961b639182a88f171e2c624586b89563ac2c34c3991cf160f6357983cb0cf17441fd505ba0b63c4413b8fe0a8ff0d64a3f586583be0364c31d21f106e5df2c30c01d002a01da8f2d1e5235211448f653f182de4fc28cec3c32339617e48c9393179d1bee06586fab0bb56b492181030251616e287851b268d61667ee96aeaf935f2491a585786be52eaa65d4cb2975615620b8e5ab0a7105c3025737a7ae4fbcac64e659cca5cdac28d3ef1a8a0ab2c27c72d0976))))) (q (q (q (ReplayFast.packedGroup 6 0x14bc2998d2a8d5b192c509460f83ae20622fcc7c5026e0804a33924c89671cd49cf44818cca12021e6c5b30b7614aa1ccc5b50b86492a03ac00f00e90b66121807a82f329bc2698bd68093226416c80490732248c48181790e8624420bcc8e51d3e0d34bb087e30fb61e343e783cd117a0dac04e8179121a312448843cd91ca0abc74f836711fe509c9d3890c87330b6449185c70a4d0b6644c83cd2dc20f341cc804904e60abc05883f91d3e0d3448a89030ba61ccc0ee93390fc61f6c3f287d925324aa42aa84b306c623fc35782d9121a0f641f984b58b3a314a16cc2af06fa07d40f884e902ce210c0d682d90cb604c417c88fa89671b2474f836f117a0c8c0bc8887265624321e6c3cd096605e4b1144b39d3e1b241b643cd92063a7c1a692e312210e66024841711320f340ee8398879b245439983cd107251a448843cd9d3e0d343f1933912050b6616c870e8733075c45a42d78ec6531a0f3d40d0635035e0ef80d6831b1cfc2fc40499d3e0d340c68911073220249ae818d03ce0e6449f891103be0abc2e9933b18e6183c35683fb055e02c4024931707863182024c2af079a077c26684b3096a012448c921f106e589a024c39303be0abc058873f09ce174c74f834d06fa5f8cb138b490a5a20c448e802b00924a643e788430f620b5c14e43cd879a077c058873f0ba64aa4c2f87b9253220e43ba885930120364a4585f9005614b4a9246ad92220e640c6890f055d183e1cc818d03ce24fc99d8911055e1cfc2e9860f0f722184954948b0bf214b448785538b5a2004a6f4399913e079c45388a112220abc0c685d31d3e0d34971941d03c25c543f187db0fc2202c94c885d272a2f3cabb83cb0a5a1ecc44a8399099a2274a6f824f0fe648b20f3c8991222077c0c682af0aa6079c2cfc5d307f5079e0f385a50b3a0abc26c80b1262e018c0ef873f1bde24740f8852730f1079e15785d301621cfc49f86ad26a20abc05885d303be1ab43dc829d2552167c2d185a50e7e139c0f8876f101a1ddc06c80d700c608d402381e7048a224a3b7cc730786077c39f8b4883cf1f5474f834d055e0df40f3802b046a1ec4a6386af0ec6211c04482d68d5b167c2d281df10721dd4405946d01b2035c015933b010a491a307c8392ef9154e307891087333a7c1a682af03e6229c1b28897113e3f5490b418d922a1ab43db8899031a24443b7878b127e24cc1cc85528f173a7c1a682af25c6507426c84cd09ae1f8c405878b126a24f449c8937272a1d1c2df86b924e60f2c1fa846509811e2e0bc839912bd1dbe74f834d11825b7c0bc88cd11862324971418d91321edc35689151d3e0d340c6876f26ba230a3b7c1df1d3e0d34157876f0fba0274bf4921f106e1f846f7941d129624cc35d968e8edf3a7c1a684cd0f164b8c475418d855e02c474f834d11ea24ec4658947013a05e40e893872fd2256c39787370e7a1dbc0b1896312c21e2435d818d0b7a231c32586f08fbb23a40bc88f28f17077c74f834d055e02743c597e88f6f1edcb7089148f6f1f743568e9f069a0abc44a88a1114a225c0ea8161049e2f3c3dc87b710721f449d686fd09f51f7635682af0fba253447a88cb049e074404e8bcf27265fa23eec6ad06460abc3ee88bd1f5a239404e985e8fbb0abc0f988c5125e23b2356c9151d3e0d3435688a526ba227a3d9ce9f055e0d9c1b4972d113a225c9a088a28d5b3a7c15786ad0f66183c4b1894d06ce0da449d88f5049e5d0c5e783cb0f6e5cb43e8942712b51ece74f834d055e24fc4a5836706d224cc475824f2e862f3c1e587b72e5a1f44a1289448d5b0abc0fa81f10d5a1ecc0ef87350c1e24fc494940d2cfa250a3d9ce9f069a0abc0fa81f1128e25344968737281a5d844ac87e3101661fa356ce9f069a0abc3568947129a1cdcbb087e30fb61dd494c88212f0a018c46d81f104891ab674f834d26ba077c74f834d055e24fc356893306c605e4475894528da4a8441888372532487c5e7827f12311ab619186c91d3e5b841b6460f9d3e0d349ae4553855e176427688bd03a2248c74f834d06fa0dd41b7890304e60c8c0bc87371bea24343f187db0fba1ab426993b10fb2202c94c884310ce1b7c29a932b26e22f3c2a9860f0f6561e612288cead031504b40587582de48726a0c2070d3d017602e8d40a70f02749c35869a6a60652c30c1e330b74dbc0ca5857812a166413658278192009ac0fc35b25c54c5e0ef9316b00f14f411c92cf294207e2c00c0ef08595fe619c836eafe72dc45d78b93170a2ecabe3d6dd1cb65812be1c7230e2a1a8240cc0b3027201ac40c9884a557075c03592ab12615efe1b48198af7b010c07e846702555dae2ac976a802b0054bdf562f802a58babdcc015303d5e8e00a9826af130054c2d5781802a6002bbac015300d5dc600a97c29b9f00546e743e5802a0f92b9ec0152f714d1e00a934682e700540b95485802a52126d3c0151b4d4dbe00a936eae430054bc0524b802a492ab69c0152ee15aee00a96d2977700545dd55eb802a57aa9c8c0152721018600a8060ac270054b5d4ca1802a32829fcc01527f151f600a947ca65f00549975473802a51ca996c015265950c600a9430a37b00548de5353802a4d4a978c01525e14b7e00a92de93c300544f052a3802a4a8a0cdc01503354a5600a9294a473) (ReplayFast.packedGroup 6 0x4f7249ec05b00ae072a49dc1070c56557a49cc0330306494a49bd46f0282111a49ad3052f923b52499c03f0c1524be76a94ed062a497a208c5df082e1eac208964690eb1cecb0a8875289924b604881ca92533fe488e823b1d11248e144963692330a84b52491383964dbc305491188d260a2486d11b21ae0f141df8e872e52439202ecf251e2e0f141df8e272e523c62002c00500b9241e002976a91ff0014c3448f3800a241a476c005122523a60029792919b0014c1548cb800a613a464c0053089231e002961a918b0014b0f48c3800a28da116c0050459230600297c0916b0014bea48a7800a5842451c0052f21227e0028cfa8c4700143114897800a5e3244ac0052ed922460029012911300148fd412d800a04b2443c0051a711896002862491070014a114819800a50ea082c00502091f9e00293528f6f001496542a5800a0a923d9c00511111dbe00292cc8eaf0014448472d800a4a8a392c00525011c5e00292388c17001430540f9800a03e2366c0050e59072e00281ca8ad334f4b8744f383c64fe2278c0050c4654b2277c00500ba0ee2212c00503e21b8c37485b5259a14aa210c58f051209acc2b8700846b4f4492b41c9a9a2574204fc1810502027a0e2d261006a53420dfcb2f0fce2ce20dbc613059a4e2491b92ce82ff184462d4005800a35f208bc541113d02de00693e2800b0014622811708e24df46c180b7089205fc6848d9d0a6622520bfc11726fa0014622846f1b0608cc2124117800a108427884a9000a108405b81c91b050016002811711061c9405b87170d421edc6c18c4508921dbcc46827d0d0a253c695845f2a62374208bc00518f21edc0a98d83188a11249be8233022e11ac230817f2b6a06dc6888dc30a6603bc2a58183196906de6c18c45089214c4a9888a282ff360c622844918fe31c42989530827b2ed45db84cb1779045e3db8d8326fa08cc63c8005016e311422484f109e604f408b8dc7046a224c16687e90f463f14ac68dda822f02dc39281c526fa080417b95bb1bfa02dc38b87250d4e31e400287b7036e06fc27783e9032a33143d9818315520c1c53c4005822e4df46c18005045e31142b48c7908e211bc0bf4569816e1c940e2811726fa080417b8d83000a08bc2998c4508924664a5a879f01d61df436687570c4215a208bcd83000a1edc11c81170e4a02dc38b86a10a66311422495312a0e37423dbc0b71ab5045e00280b7103231e43db8dab195e045c3bd8da10f3a0fbc7e38da88f6f206463c8c451b060014299844904724c043cf877d0232060c3db8cd09033311439280b70e2e1a846c1846d0393253c13e4117816e311422484f109de060c0198117110e03bc40c8d8c800b229c0e48d83016e31142248c711a12344445a8d2b112e327c0028183259e5fec43448b5a952348a453cd83039231c4ada88a3877e3452443cc45089203b408d4235988a11d4ad48d988393072463c842109e212a40e48d8318f208d43b78421016e311422484ef129e28bc5198d231c2e132cb918cb6846b360c622937d08de08d42124421816e311438b87252a0a1a820e4c0b7188a1c5c392810b0842221c0e495270d4107260858421110e56a40db81c5016e00b46c18c450892072427881bf095236646d280ed02360f143be8dc710d256ec70b8613259d221e62288832f9e370c2358e048843018c05b810b1b0613c4392842111064df411a8887095e228c453983b1461229e6c184f10952569c1e18dda91473114be78dbd08d61eca443c0b726fa0804277824913b5220e05b8c450e2e13c439286a1095211da3eec7f3101e13f20bcc17909b2132c53645d5a4ae1fa407480ed0c264e2429d92570efe1fb418395088ad3338c07582c50ead12c6149828f04be0dba212cd23188a11c40bfcc45089221646e3413d839207140db81bf110d02de0bf8201027a02dc2ea43ab807e049205bc13d02fe02dc2c388831b0502de6c1817f027a080462280b708ee56a41d58d830ede31e409e8c450892366466287dd01da060c2ba854a8757348c09ec17f188a06dc0df84ef09e6360c09e823f0962014cbc58587288201e463c95912636107463d818314e215cc51d413d82fe08046c183ab084a3114451845f078604f46228449192a322c297861118d632241f783e9192615a464248a382fe08046c183ab07860efc63f442584024df20bfc42502fe348a212cd83084a311405b822f114611acadd8e051bfa0fbc1f48e15198a37ac2be91a524b254a20bfc17f0849228e21280b7045e13c4451869b0951229616582c4914714cc62284492a62371a450c4cb1481227e2c786ef0512172244ecb371672132c59f47dd988a11dcad48cef198a060c3ee400787aa001cbe548998a7a572244bc6110c26225c68f47b7988a042c01c81fd0f3a215c3db845f19891ede622844909e211dca8a8cc0884b1edc2124897ab52341244ac22f2a611ede6c1876f188a112427884ef1a0632a411780050306152c07680ef0f6e355a449c53100760e823bfd25700761dfa443cda5191a054c6774859aaa6580a421c4cf17ad2066ac98da2901b132c5e448018a764bf4b1047dd9c2e348c6cc845b0a7a00e407686132a791f66a4e83f48f8b26ac26a89b48f6f564c6b947b39bd612bc702478d82724fc23c5c1e12e291dde0bc8be28edf)) (q (ReplayFast.packedGroup 6 0x4566295938528e51cc639d873118bd2e765bc8b9d17862e145ea46c386961afc361515785420902558c0bb28612a9e55884d909962a9a8a8d80b22531c8c38a86a2a24f31b4396512386fe1b34392920aa2431afc1a54817a46e22323e1c71b27a10ade3e1912922a245948ad80ed2bae186415b47c3a24203bc308842b102e203c3e188653032449c4469122a2434564890915701da184c4469237303144fe89f8e9d07824522736ce6d04595156a0f8eb5242602ec0e5544da4961a7a337c7470cde1b32a1dd25b2d39509e3a3959ca84b1364b6b5423895658ec1f853f99d2251ca9f8c8cd0b914f8eb309434a5e74bcc350866d044d4df62cb937ca7a3166c89652418d8a49029dfc8cd0d8d4656254919509554ec63a38602a75b15044798656a74b1504a8185c8a747170c2da912ca72b05c40e580ff06954e4e44b940ea5e3149428b85c89f5b005c7d6466f920e0eec33792f0a70f497c9eb537d866e09aa9a9c6230f694d461ee87aaa68306d40e380e0a6576044927531bb0ea1b1a97ec00507754b3638d833305f14b2e3b788909a4f349c0d996470a32224208ac53302294a8e2f08295055e0e0c2d887470b721b9c943d12d0d993d261b682bb068938b61c182a9246a015c7a04d99802e3662715ce2b1c5a0f147a45281800a0eda93ac053272d49663a28888a44f010c913524d890a54fa923c75720a948e614f82f89e8b178414a82af07061d2492586cc95df0bfc5774f418ede089267dc53f19f538ae7a08f45078638aa916c58b24171afc2954d99801a36628fdd3b50ce614aa4cbc99912ce0bfc4cb519f8a4209ba8cac48708f5464ea678374a04b12ac81284a2a3171c4c3a496c3063545f6224956511923ef2702c33706d92fb65f68e05183d306e24981ca935f132426a8c1a8f8b1f1426484cb135d45de311847aa2d75ee4be146c38d8614aa6d1cda31d9d45063a292729f5f04143da4fab9f56116422d91409f5744ec22e91649f4f115c7cf4e4188ba116c8d44e3b920e0ee271cce391f5639041e08fae9c7338e41e283bf1c7538e671c83c31f4d44b633a86710a55420614a82af0bd21794bb888f0a0c71d1414a82af0d262304bdc505f8b2a1b327accf592b794146130836aa04f12243164fff8d261a643664ffd9ffa40141df8ffea04740ec80b83bf2045404ec0982a89faf163c2954fc9ad7604143164fad803e052a7a5c3ef01c93c1e24784a89da70a54157838304de486c7364ebd910606440c78d3c9d6b0cd4750c091153939b619a81ca9cd71b9c37686cc9cd30c6c70bc6950d3a1b3270ad25f095138161838a1a9bfb0234066451d876e50d4246851d039537ae32c9473012d300e54783551805376e89691930d0a4652395c7190e56180a6e8c4a9308212aa51ad16d23160efc8bb411d946a04726e3ce9f2bd60d226e1ced3233e3ad41df8ebc916f39a46e188b71cd5370e1df83c11cd936f6b64920a9a73492c3504023804634e48b54daf8ac64a526d5d7c3290136a62af986e9b4b347c2e44da382a63f0a6d0c2011a5a189417688cd0a5536761008d2d0396486444846f38e8a1bca6ccc0192909363624f93d69b071c6c6bec7110d412a7e6be835d06b62a7a6becc1106c22a226b9c0551cb661426add3bf06b60d745244d57a7de107a69ec14b039534e68be83c51d4134ae2088e5a99a316e43a388f30dc63342691c2bf0a55347e925872c9a2b12341db4d11882e0ed2684c2e129d9341623786529a075104a0f4cfb88b254c2677d25b283d338e3b7822699a31dbc2954cc5aafe1a942a0924a9983496c1254cb59dfa1a1477f4caf81f6009a654c41d0b76005236cc6d30db2431a64fc99b12ce044c4b94c9583c605b40ca4c93a52a1bc2646cfeb1fe63fbc3bc8ee89917445c8798f270ef24422644d05f21fd321687f8fed21f63c748d2818318ff31843cf4c7b8126072a63cc173098931c60da81c701cd31aeb9e84c094230144508450d8a1a5352630c0330efa1da49d14c5b883e0fca624c51904e107dea6c81f697df010422f84a9093a4fd4508d66d00ed036e5f78a1101b5311629e9198972f51548584a2f84e63c2451792c090ab49d442a4b49806a3f2454c4aa9976627fc17f8b969247163c4914a99806a559a53cc285038929063359650946f0a142be97da908315f4af84557a1be41442ab884094673fa483182771e3128c61d490de945f51d4ad7494f806a5ad213cc94f04f23d2c13b908084f309e41428f06941716541f344bf897e57a24edd73d098d26d688894531e4243b48868ff1222600d4a8d49ab8e020dba3bcc0ef030600cc3ee877902392106888910321da414488688412225071604281c4908307ac00347fda48614363809592800f14d42be8393095e1844420850d0ffa204c0034963967e292c5978b39310e2ad24b0d473004e111c4afc17307c2025a4acd02f03063bd24a7cef1204e09fc7eb494d82ea252e0b88026928f41bcb9496fe8283050408446278cf6189c26a91ec90df0d3c9ae43459b5e0d1230bd5bf250e5dda27bc0c50176107a25bc1e31031012e35981d509ee20c440e886f0726058c25b88330f121f3c41a87c706f21cec6248a99065a0cac30b8085022204343df94b11416205c02587c328b25e724a2c26102ea4e9491a4943865e490a49fc6cd000a) (q (ReplayFast.packedGroup 6 0x21d28fdd1fb0d9945663a4978890eb21d48ac823f01c946e659f9615165d293652689ec90eb21d412291589b730d64c1e487590ea037c0f186050b7a0bec4a88ca8949b27ac4f894a3137521d620e86050b7a29348dc82fb22b2254459c895104fa279c97786050b664b9403988751b72018cb3895ef2722042ca274abbac362aea8dcc31522b3080c4a88ab4949b10745264ca9ace22ce2526ca4d06352d0e5a98b6d16864efc2fc4a4da5ca46e403980711172047c2ee85db25de375407380bb2c8e592c8ac92ef0c0a16f46dc8027195235441b6895105f6080c06796ef0d36128c21b961b27ee2374526852314a946e620e92ef18e237548dc87b7063a1d2403c8e3b008241ba115c22b1fc545668ac81f506954efe9df8b52ac431784b8b561fa496513437186cca8c30ccc1614203883a080a99bc93d0445080e99b8202a01b4034aa6916ea7f33f94aa690b4a6134344aa68ff0840710741014dd9895212ac23195588407039420e820292c70ccc44f42038452080c984981712c6510428c966d27f2566c2b080411bb2468ca11875507cd258e4a8930904524fe49b580bf01ce078c4b153f984524c241909054a6131074984513182de44c225bc375096e0db2984c0e50e92182498482292e3e421a43acdb906ea0db495f964727f1080e101962112a208a44f58b4116ae2d4ca30857510e92fbe2a18bef0749080e20e82292c3e58844a892e516462d04101904eac435884114831f12a227a429190af0aea2db2b10c41d0452587c114831720a9587e3a493092d3527a618482fd13d1586e20e84f2ac2b0d7c52556118a462db2af4c52316714efeb1c8b6ea26306f4af4816d277d3a368988ffb04763a324b1c96304f944f689e8374ac070f8c2955579895219dcb4554cfa002457c11d8e96a97300d40e4430b86162d5c18489ee86170c2ca5c4127807e3c2c09354659572273417f8ab684430804110876f9a5a1dba97ec90725f95186abc89eaa73332541b64e6781765642515d061078a399a4a8d2b327361074a32939914563c0c2c7895104e63754a6792ef0e9251846ad8a7d068e571c972959b2c0601040ae906eac070b8418794d0a99f4e644a882732612340aa32ca2b083a42eaa30d7f12c8e533a729c3c31ca5463e74f8197033200fc9b74fdf82e6130a786cefb04f63f7a13ac28104ea3c328c1cfa52322463c79e91830ef3113c3bc5455a8ca28fa8c9c1b9012e486283bca6906ba29d2807c35514d1299e1a7835b14cd3cfe83b8f3f04ee403a5f9c3812432009c0e5810305f12c0e581830317e528ae51592b29563221c5584a2ba73216ec2d985bd28c21d244a8827328aa28acb9594411a720dd41b681e302da0dfc3db92b52862081a515c749083a4c249cc85b30b7a09ccb239192944b289451384cb14555156a308749083a4c249cc85bd12a209cc97786092cda5c7c1ba836d1b720c5ca2a966b195100563a49817002a150435050e1a1c24452af8c2c51b652bae4ee8afd05fe2baa574caf905fe2ba269ec7b71a79545626b84d51491518620e951501c915a62b49460aba3005ca0f50e19d060f0c870441b87ba106a187c30f04f957263398562861f0c3c18589f8aa3704e4b50531fa1424294856908b21524c7c7f150719e523fe413b9070aa2b4e642de82732a2a59841ba551592a257241908951083a59b4c0b97eb00a651046ea92ef2732574410e951b2a2a5dbcc3d9609098957469cc85bd12a209cc9b597f106e957264a8841d2cda4e642de966728aa6132addc37f03954c6e44f862501f64c6aadacf171fce09dc8305455a73209cc0f197f128a92aae2648aaaab531a84a5486a6a26b02e489a55a788d6194aacec09302e60f9a602d40d09512a162cb826a94fb30145428a7d06ae2a42ac0ce291c960a1474e4283a13e3f8c14190b0aa5f2c649ae8b029a2b001468a81ca947b32946c2828519fd26e64dc8a3d2a5e290aabbce5b076a3584a375567afce503272bc27d15aa2b7cb2189d0847b40ec11e8e56aaa70f147434e75a18639d41e290b4950b0d3c1ae8a84980b0d6c1b08355180954fe7928f17077e3c62a9ed11105063fc2a98cff51fd20efc7f3542984ea419a4a8c41d12a22b8a781d4291e060a0413d8fd2aa5b32347b7542d84e6484ca1654d1a13e3c4c1408fe2a31725dc7f28f15050a43124a8d2b323164e644a8827300e61074977811f0bba1624b2585bd06da0dd46dc9159299d462e9cc895104e61074b36811f24c6078ca6849279f22249c7c24be988f612aa4a8cbe92a5a1074977918b04e616f41ba84f312a20db2a96c4ab30f550b66a4942d1949549e298852d21ad462e7848be9a56609cc9cc8be90b1e08fc9729637083a59b418d918b302a0be2a92c03b1edd2fa695993992a4a02fc20e8be901ce078cc26552580e24e6412195158b1e09ccc2b841b2c6e5454b3695252a36089aa92d81705e9546e72d855f284643e2a8ad37d242617fc2fe80df19c61b341779454aa133c44142909aaa0b079c2544e458a7239123d5cceb1132424a2c6c58d0f55536689682f4a9a316f4c26548b8b161b1aa33c0912b01516604a83f4a817607425453d1a81616ba759c45b1d65098e131832f270b44b417c477f88ba1dfa8bbc89722ed48de33b831aa41705b41b651658b3614aa8adc09104dd) (ReplayFast.packedGroup 6 0xeaac10cbcb179a5e0c5d8581d8d361bbc8508fe31e2642947bf909f11fa021404f5819a0aa22cca4a4b0d8b0e2c3417c50a3ab1a53842f390a2b02b2264845430f861e274456a9811861a09f2c03c25706dd199e33391bd2c3d5fee3968e6b1d3d2c3601f8b0d18c55fde1b0835b17795fc607e83aaad8303ecb6057ebac2a0b1abf4d41f1e055f9e2cb85931ffd5f76b0a95acae3f0e0433688ccad1f1a64b47550ba4f6542ab6acc8b1f254a1e28c982126d547ce2ba971f18453ee6b8f8afe9a673f2c699845923e52a6e3a28d388deb1d1437a4a7787024a1a530d1891eae06047dc4a1586120bf450a49c394ee2a244e18a9b03da29827afcf5f03023efa7dec7b51f79175686a911d1f22175484c4aef95de2c0aa8bc45d0ba90b2619d95170591586e25e847aa8cb096cb6a4127a6464b0437d4001a1423c4c01b90b10a6e01ec0678b972c363f8c22481ff0f3e1da4000817b024e3dfc0c190ac93d327a4a325729807a5ca2bedc041243255e2bead5af2fde53eabe7c0551ae65f741db4b41812a2d2a4f4c9e916820c0c4f5571d8d9a602cc18434184e20dfc3668341256541360b689ca838b5c74be7822f2e3a0714826550ba31a55341d08ff92a163f82be7c1c521e15f2eb9397c9abd22ae2be0cf8908b64402a84d27b1fba482491592570fda215ca4c95091fc15e7602a93dcaf275d5cbc8d45326115e3638d87110d3d5e2e57683f4af1356bc1fa5725a18e3e0422e90b483933c240e451e7b0ae3c225f5d54d2e492ba62cc83f4941b112c8f3423595d228345f5830313f90726b8082351e2e418404181c8af0b430c85a83bf216d5e062a183a4961b078c3f34a3f95f22c341af8a3eaefb14ccaf94fd3a20e1de48784235aa9a3ba47fc8fd31ede00dc11a94fcaeef42847bf845321515dbe78990af1fc652e4852576da226434422b910ca9730214a5c561f8e8a587abb5c1f3020e535412e8026adc323bcbd14db9a85a39ac7814b1f8a26172258ed6e121a92bce7fa90d5223a42643098800948b291458e8b151b722bca57aca47162e2c7c5fd8af4aec346f4156572d9e2e00cc7c15729806e3ba2b91d7a30e361c742b1572189760fc2b8fc5730ade2c028d8d1b508b646c20e4cf171f063f9c01981c8ae1f2a747814a598332237452b8a590ae228e2b70d049045e3f9ab6fd09921aa3e4479287a722395b5e7fc8ee90f4e3f82b22c73d2c895b5610e852aad9342a478990a5215a1de47bf56bba566468ab5acff11e420a0485f56af840601ea3dec7bd2452537ab4dd72715695a3e34988cd2ee141960429064aceb06c40c944258b861092b22c30d2c890076b16801cac5f58b4b1741ed83b207b2533ca672ce9349e14f8d26ab9f1444bc05533845254ca41dc45d1075518601b95cea65b58b499649e1ac5a27824a8c62928c11cc639c8730928b030c4a243cd92a20f3275ac2891d6941160a1904492a32544024562dac5a0122a2fc5b90b62080c024852a8edf08043b7420b83d6082a2fdc1cf0bf5231e39c945e83db174cbfb408983da02223d8c381118d0dee13f87b0827f0dec09f5671850a5f6a5ddc1f51775599e7b78f7904ee3b62b28d25f043a593aa9ed53d217d592e15f8346a4573f9c86b82851e2d3f767b78f93050a3b62185c30b1fb92bc6013817182e22bc255dc20300922aea3d6d11121a241a43d68f20a31b43648478fe72daa3e0a7d1d18d22da11747d14203a456080ab21cbe3176e0d7c537563b976e58e6501830915bd536617a965d24310bc6a6c81f105e10ce619c828aac470a3cb0a8270ac374284aa68fe2ac2b0a3c1978292ac0f08742d755ef8c56581c921558984fa29bc5e98be3140656245db548d89524a4c25553bf8c22601a5f6c365248611d245dc8bb17d94e6e12e834aa61b2edc972ca0305fe2e6a906c2ff17e945961b2827095e33a7c5788348a287040c0e54ae995d22762506c30905fa2832691cadf2aae2b52668c2073052128c28d943509392c0e5818a2095df2bbc4f14bef858235441614b43abd6272a578c25f1a460d1a458c8b1174522e645c8ea69583486c24c4abba5be459255bc0730cb2486c082849c949b1d1cbc486030bb65ee447849cb812209c2340c475020a1a024a8d6e10405233ea658af09173465c1e1917a8f670414464472bb0620a3a36dc7350db64c3220ec66b3045106e20d95830e561074121472bab061d1c39587b288371d1c304841b0c09080e9cd82028f6751e4bc48dab0f665ee220ec2011a5a1d1c2dc85b119a234e220dc5dd2f865c843778e9e8407080c4a8841b25ca5fc420e88b9041e616245cc95108365fc420e8b4504065abc52696711685107620e907d083521d64f68b6d061a2d4a20dc41d10ea2adc1258605119e07c44e58ab7042e0f342d9964b042a605c45c887500e647dc00f841b077259b46ea96c32c9e47fc24e938f095237ac1f691a2956f22e43029817119e21d410189511572273476a8ac1061a450c1f6966d2846454a4e5c8cf10ea272c12588cf117253b44a88875168a605c302915317de450a4e5d48d01c9233e20e88750486233a025c4cd0095233ec0b88b910ea080c4a888cf157227345618ac103b20c3455f96af241a2adc4e58abaa567037c06e81ca917310743a48875302e182445c89470e9256a49594875883a)))) (q (q (ReplayFast.packedGroup 6 0x5c045f58b1c838b000478583ab013e01ec06e80df007e01e402888190256112402a959b06420c5c33695c12baa490c23983ef07d2155a000c5d500020104a23959b00a2071482a88b3292a0aae56a852315bd0726a4a888e838b0c5c2ea81c90d3a1a5404f807b08320004a2380df070257043db81c5067e128a0e2c09f00f6037c000944707021edc2ea81c90d2a570434e94a907d20bec0288f0b0082566c1f7982f01ba033c03184491cba117c1558273111e5b540e2952c85570aac1b981990df232a21b9c3312bee12dc4e0889e85573c248c592632e39072618b8001305e175404f944700a25dcc1f482fb1e160104acd83ef0cda57043fe81c92b5a5f7440097ca8393027ca23866d2b823c2c020959b07de23c423b9485074a14442899623058e2004b4d40018baa027c03d80dd000212fc1b984191e16072434d8697094613c44dd8d632bc635ac7e6820125a20aac3ab973f29a6143c4dc8656937701ec04f8f0b06e600040e485d50d36128c27884bf02ba3f4a0e4c07b013e106425f80dd0392443a4dcc6b914160fd20e4c07b013e106400081c9062d218e7c1844b1f1513c61c081492c0a497c95995ad2bde0cec49a9558867f0e04af793f52ab24f7419f8e3a897f00042ea807b019e027c1b984f10d361a5c348972b07d610642518863097e1bbc37185c70b6a6074bdc89e911825fa225fd6af0b3a12fcb9585413052081c668974d0a36579c6a98c6b20aa3992431c5412e3e581472d89b926d513c62ce80012d5e13c425f87b3a1a23e3422c910c89e3027c03d80010832072225fcad913fa2f345d8823510c65cc21b9c0012d5e5c6c56c89fd17620c24c104341897e1eca19cc30913f907261a083810292493cab395ef256500062ea807b019e027cb5784490672127c000869b08c2192c34b86910392421c20c83f52b1a28bc1b992151416358c3664373b0ea51d41b7829311ba295c2b98a38839319343258449013e033cb5783eb083256346b188cd0b9209ccbb7970117d65ccc78b8fe71f06060c29982392be5000604f807b06e60ce478585d5093e112433d80df01ba033c4dd800105820dfc69e833b039100062ea867b08920dcc4dd809f00f6106419c849f019e19b4278983b0392000457998752f112bce57982932c2a0dba579c375231620be59789e706122ad2278c3810cf611244dd84190d3a0b8c95983f52c365cb21b9c09f06723c2c2ea849f08924be433d807b2d5e0fac20c847b2b1a1ff4a858af309e2578c6c197c306e646cc2b9949486e71ff433682f324b24a1c1b944f18baa0ce424f809f00f61064ac683eb1e16037c06e96af00c60c5c34e8695093e11ec3fe8d63119a0bec22492f909e2223c38e847b08924be433d950b15e60dcc417834d0ae62ee49ae8bde86e709cc2e48513088e1c041b9970e89e30e0434e867b1c2e13c4c3a86b924aa1b14a85836f14fa5e124ddd2f92a12542a19cc07b013e10641a0809f00f6106419c80dd1376443eb7897cf1cb63f4e82a8d6ba92a00024ddc5d50cd6027c03d841913760ce4a4986991ad650d428c847507ea10bc98749bbaf260ce604f807b08320ce41a0d58d2de10ce604f807b0baa11f420c83eb0c960ce4b78809f01ba033cb5797cf1cb660dc82a8273292a5dba19cc09f00f6175423e8475085e19ac20c864b2e565abca4986992d1e2334ba896f101be037402a93dd1ae6124c483834103960ce43b945d58baa12ac88745d5ad5e17547e994a913753f4e2ea84492d5e01ec067910f08c23f4c7e090869fa7027cb5783eb1f823c947c88fd32229443eb5789baa10f406c97c90d51e4a49c47c8911529860e82568d6b10c42296608180ff2b760b0a2ead6af0baa0104acd8a59063a415413e8fc113a22b4418390ae94b31754b95982f2d5e5f6c4ddcfc1221d1756b5789bb063a112423d92791f82175485749bb93761124b578a591f83421c13e4a59a4e25c024ddc47d00f6167404f83812d5e037c06e841908f612a424484850862072ca2292432bee0cec64a88dd05163c0c52a8a4f1376295c52c8fc0a88b09f4b9996df210f15d4bb14d6ba88a0fd42c883e6990b518482e48019e120cbc8c54761ae36542a04fd0f9100243ec04f807b2cda37546b58c89008252a43b0959b22023e24843845b1909027e40083ed013d46c63a286a09003200403d966d1baa033c7f690fd0472433429f8f1d236243fc64491a52be61e7c0bd87ef1e1655441d58f89022627428d8d0cd1fda14fc87e82391e3a57d48338d6b2d5e46c4880811715c642ecaf981810ec23e228d8c85908ae43ea400c07b2cda429c1908dd5219a43e47f6867b1ad6027c34d91010ec23e2422e88012a9a184c1398ae320fe55d48484fcb8b8e0a3c149836529f534ce7e58d3323614daea47936b0a36109410354c38306530ac20c30f2155417eb3c88968b23164482f443b8876606ac15c2bd05f1479e13991e6b0331a6c8d1572d9416351c4444b0d87022c323b3c45b0ecd16562c885951c2d4be6b96803b006e3b6256dc1e325f11d86785876100f526e6b289558911f2b6c56f89d1111e2b5204fc3f307e201ec020966d2b36027c17d8887b0320c3a04fd0f907e201ec020972b0a86033c1d284f308da566c7f690fd1e3a43a47c4908721f614cc042809f030626e23b0c761110e) (q (ReplayFast.packedGroup 6 0xa9ab87cae72dbf540c9c2831aa5c361b497056d5840234b2b65c245062a2242b57d75718350cc60dc833105f15a6e7f690fd047639f2b47cff3222a08ec74152e193c20a9c0e0982b25c159e61bf88b0aceb5c44afa54bb9daa087cb8b8057082922c6a6588b129750ec6254846307621272423c5d3108d586e52f83faaaa3554436640c5818a609aaf7c8cd18021b32af3c057082556ee65095ba91af1c5446b54c39c1a14f40ff94a1113125ee2918bdf29862dda438c71310e125be4bd896eab770ebcae4559b8ba60e1aa62c00f298955463b785eca91f025c90d4ccf8a7a18e40ff4cbd997a11446674c1b93362ec45b98bcd03ba530a248c9fd1762185c5e5434186821c8c24893528683233460093530682306a92ac99b17622f349ef9042a3cb4fdc90786292871410e5db8b9b16ee280c0f68bdea06b486417c443f890a10fa80cc1872ef9405680a8c2107f6309280ac523291d261680c89852029407e31192c89d4f3a9c8b883c5232d283650691e4a02b405480f5019a08640d480c51afa4aa35ba406c80d17a1469e5e58a6b09b2171c5e84a0d941a115c8d34a0d941a46ba5eec4c909aa2f72a2ad455161154963899446aa133c2c5db54f5a9ea135c26a85c714e953d653784db0b8e2f8aa67c1d92987174c99854958ae217d2a49c16f0985523e9988c5ea8db2abc2678aa49c4b0fac71254619612148c57c54478e361c8c8fd5037883e56424c2c457089640da4bdc98506b225eaa22c5410b8e20fa7ecc0851fb150f638d87230e4e47ea52cca590589469e22691a6a86f2b4c51d835115a946868d08ad4a38b2b4c56a8ae515be46d61a9935c90df2b544378adea3434d7456f4eb79d6e47148d083c32369500600b8a9ca2ff136c5214439a86e10e42954eab9d560f048bf44ef800a072c27780c5004d24b6046892c951303ec44f48cb9512303c2698c10890f121c4654981894638ec24e46a193025004c3b87490cda1a8431088b303821a9c0d881b92c0a0e041018049287a5c7c2a0801525be14ac47784171a2950f63a4866d0d421884353820300924d1c32684a2a803092417e958aa5cb4d7497253f5803203344e04ad78cd22b5a9c1c6e511d94dae10180490bb617748b5533f826e12ca8fad1f515694cde1d784a2a63b01ac0ef93152b792d665ac852316dd1b1e19e86c6a633615c1fa422b8456348a8c6d0c7218a1b4c86041bf965a22740df4fab8afe463255dc49f22ee4f1a4c0c9810b82562c124887d2c0a12a455d4fa79e4a0f1471349818482562c1c584a92c0a21f24bec97d2aae26027d0d6cb13313e667d58f991f4e3e824dfc9bf14d14bfe4c585231321497601b925ca5a315fc92e51938382464a6d3c1b31b4e06528fad1f515c94a1e35d836aa4eb158c891526384fa2edc1868a02a3eb0d7456a4d6195724d7455f48a189b2228255dc605157661547584abba8f255fc3028abb10fa581417b8eb1082e35828f9c6470c9e14aa8dfd87705f9463629c943d03fd10fe311843ea287093456f8ae514762fec5694b0388060332577c121265d215629c885503f50bf617e94948b4f169c0fd4a159606285457746c78b2e1b1a79ac76f266d27264e48f349d8b396c762513993820b12887c47107e9421e1dd97652705415605893149d9f4cfc4304ec5ac0a0ed46b0855d05ed3a5e896912295af19ac1dd4abb9d2e44e48af423d847a533a4fad1ef237e3b3a33cc3e31575190636689070cf118ee7438e49050a389a280c6410a0218ea249c4cb28da4c5c41881a3103a4c72181c49312250bf618189f905fa27d2181c30906062e4a1c5c38b20aa15a4843820304fa2b7c4e889790e7601ac3ae8ec5082e2b5a843c62f04fa2b7c4e88fc115c21cec0ed95bd152620d438594f487170e2c8554fd387de3a721c5c569071508f611e82371d010e2e1c58fd2a10316942fa438b84062ad456f89d115c2076cb13883d0fca407495c838b15ca4964a4a438b87162b5282ad0ab0d4a0c3a7e9c97913a201ac7404fd187de42127e6c9c1058d3ee6650840c9557238426a8aaa9e172e9c1a98be2872f0e5c5d84ee38f6e03325b1c66d16c52a7e34c8897153d39962918b5496c746f45b14b1f8a422c7a6d7cee3162d1dce3b983ba983330942658c1898c3060c6304d6b86ae4c6268cd77b19a331b46d74ca9ad8e009a601c53d23e9297e2e985d114bd2d8e04f872c953f1b1c7ff4a51953e2d8c5a7835f14a11dce3b9890697d71ba43718a76877b17ac1de4b1d837259d2586d18d2a165534a924af3ae7a1312541c7270e321a7a52bd6e904f928e61c089c128011f0e39187c293ef143c97f49e9858e59e444f49c181fe450a4ddca8318063f42447c3cd0bab17742b14557a102602a278d51306760a2a25fca09137a2fec4fb4477994210521b9d7e72ee10cfe8f98fb88393066452541c58a82233437185c8813f08744774079851e601c1494001a8820004785803f00f20144acd809f038a22cc09580551cba018c82a81c8838b000401f807900aa3c2c04f81c529560c3caf141c5813e000401f807900aa3c2c09581c50d4a11c4b7841c5b082027e000803f1e1604ac0e294ab05f60eac04f807b01ba037c03c80511032112402a959b2e565abc0318321062e19b472e869d2b822c3468c95d3083259e493a8273111e) (ReplayFast.packedGroup 6 0x51dc95982891aba343421d953919f2326a34fc2fb0c7301f493b83972e2110ee6ae8cbd2be626121a0c1c3063a0c0c254848d090a122c000807309560d0421d46299eae40bc94d908288770c740008073047e0c6c17c81f509e6318c23d434180aa037c06e841908f659ec5394303863a070c000823f045201542e382730b3a0bec03b803f068218a434d83150876121424f830324ee306a181c2730872614412b8289291222c47d18302887719ec21d462983860c741a08001045209cc2558449087911e67f9953921a510f686695391fd90d0618e81c30092000411f85c70b8a0d0434d84a9091a5c3a1a0c31d00aa070c03b803f000208fc139859d05f60d0433d83150876121424f9277083e4fbc92a443b80aa01dc01f802900225634a70851b266e0b14224950a86830c7402a81c300ee00fc6e841c383860c74bce90f88387070c87c4303a2da54e480541c386060c74000847900e608a402a85c704e603742db83eb083250d4b3d958d13ee4c9c82284490cb25b1c0e1986108ea0dbc458842f153e3574a9c8d0a838724441d5981b2926070c54f4303863a000411f8479301601cc1818341142210ec21e981b2bb611f4bf892bf26ae399a21ed0a32b1a53841ec851b0c5110ee23c831d000208fcc05830300aa01cc1a08a110b6e1714c19869f150618e4c0d843d286a146cb3d981b07e21dcc00f843a8ee719641f08444887b0ebc9f096990a5610f4062443b8876564231ccdd50e62078c31c434188f20c74000823f30160c0c2e38c71000201cc508834100aa000418d874b307e5b0c36696c1113e258c5dd828a868331c40008073142201cc18d874b307e5b0c3668341249e5c84b68434183ea0154851958d07b2031415c877286070c74000807300aa171c06f80dd083259ecac68341150634c423e830308e534c618e8001045222d4c2d8d3086830c7406e80df000201cc02a834108fa29ce539831a868335d41a04d31936e3efc8f690392352390442c4a7387020524489434186361d2c1a0924e907f405c7a1967520f50d060828340818b009c062935088f30c7402a85c704e60bec000823f107e0c5423c86991a624c9c103946b077511e602a8077007e00a433d82730b3a29cc73796af08f249e4a854a7380aa09cc21c985104ae0a24a4488b114e64032737c4492d5d20fe18e80550b8e39bc2a08077007e20fa737c31d00aa01dc01f82fb063639bc23e859d2d5d39beb9b843904ae598cab7496f86de0dfc4b74a45948a29c2698c4492611246e38994471235348e30981f899f300dc1d087f10ed61e8405194fd26b63f6231cc9b723bd07e631c81f895eb02fcb16823f00e601c4a59831b04b22fca52ec533254d233e1a692168e6333e4940431d9cf21cc4144843915ea5cfc76a96ff210a1a5434e831d2682233460095ef0b8e47a44668a5c8e6330642e3831d28ba5bfc73c8e7507d6106446394771cb6061c3989313119d1cc673c87312dfd30667d38f1695eb0c7473c96ff30962bbe122832094bb0c5c96682f926360dba522ca5d14d226f40f68a6493c310e4a7649afab925964bd14731863a612c12244ef9ede55347c1431dadfe39e439884ef063a5cfc76a834d26260bec69144ef9cf21714277496f83965fe436644ef86421cc42db8c010b8e0c7402482451cb653b4a77856105ce0ba4203852b0e96188c3669731245a12ac1b791771106063c0c884ee8e630c7414487308c5311cc932844688734c8c31440c7aeca031c06583b6863b0c74b7f43b1ac160c8218ec31d0092107c0cc85c50b6e48141d8924b087239e484284050d3a1a6cb9f94911daa0c5c1458e1705f20cf45444439863a480c0cc85c50b8e107c02482fb1d5a5dbc9f785eb2eca017c2b08aef087239d446395090a4626bc40643b1863a48141f585c70332107c024859d05f639e473a9085118e101425584a9090a122c09081230762524c997936f004e065c9aa825d039a306218ec31d0515231eba791148e634c8c20f8d310c53278472d850f2bd90c7618e8629049a0bec73c973f1daa4c4cb12431dadfe0bec2ce824d0b8e18a45228e6f26261cc420f80491cf2421418e84a9075e503415d97a28e632bd473a873115be231c4b74e6f9daa39e2522c6290b8a171c12296ff1cf21d2c522858f18025d52522c8b11ce918a62e38257116218a47528e6f00461a7434d841f1d4e4fbc9eb977f136d231ea348a450ade231a314c257070617142e3858f009222c43a58e6f0046107c20393ef0bd65d942b091fb2f4618a4ab7831aafcf0dbc18d9515a45a0cc415d834a9dbf06140c38ede95e33a7ca7d809515e14996932847ca9eb28ec56f8ae5307a2b4a383c7072651469ea8a9454936f53d48d344cf935a26dc26789b2afb7517444844ef824613babe7c81904e15f2e0cb92c313955e4e86790d9089a434aba9d74d089e5d4a49bc51b2b2624dabc4c1f304260a8468f576f883e0fac37d57638b3e2ee2baac58f03e61584a76922d14ed5cfe122831529d95cf67f390d5047639da467c8cf1486292438088a0ac4b2b8456a8979282e2b1260cc97b2a122dc42cf8c1895df048c57748a3840234b428d962511455cc69eb924f29d91e364fc878d17655cb6174831aae574b24aca851b13b55c762428442ae232ec4aab8bca93c34c8c72d89e12eaa))) (q (ReplayFast.packedGroup 6 0x240c13e496f92f62dc4bb18bb692b31c4ca1e491583be2662489d22d06912446aaa88b11bb609f2481cb71061a27ca47dca69061a26f245ed483177122b64e082c0907f3edc8ec80ef205a3d5452e91e08f8b05ac04b41ed97b22ed45cc8a0103da2dd23d7c84521ed1e3e18a82450542201a3c6cf151f0242e4860877921791d867c6911308b6443237fc15d0df652ea34fd7c121f51a067c490fb21d23c743bc90f68c7338dc7c883c31f0913ce8fe8026899f444c7c68ff12a9e425225fc533030658f21cecedf07390f1e8828f8f08aa4462199d59502de5caa198ce891d06113473f431d9cfa43741e190fc83871f142674169a20243ec22690f6804b0c74012800082b745e48b7402582b60c7411f82290386171c139816906620f1c14494b32cc20ccc01285292d72503c103869b062a1a6434984492262487448897c52d0e468c9598d5d2a72408a199c33102d2171c0ad83c72cc216dc18e823f051252cc199869b0d3212fc63884f320be081a25fd39103c601c403980dd07d648746f580f71aea244a1e3c1e312b20c72198c16902b6070c2e383c705120dbc1988dd5256a6064a0743318b8e056c1e3836f0b6e05a418e823f051252cc1a681c30b3a037c06e83eb08325b1c45e836f06fe150411f83310cb21a643498a7b11de1c5a1e3ce9f063a05a4039815b0386171c139828b0b1e0ccc34d83150d321a4c8d180df01ba106431c8761078e59e4458825704ba1e3c82f86ff0d02081a199c541063a08fc18d970f281e0e0489681b12cda2bd420c874b20bd05a60ad8541063a08fc0e185c7009205a4199925b23461a6c2a685410636540cb878653225a57040dc81b128610cce0b4804902b6150418e823f0386171c8d1869b0636540c2a6970f281e27dc89681b90c3a0ccc1a3869e866315043d789f70c365f9a0b4c31d0b8e070c0ad823f02d20cc423bc69b2de10f1e314900d1f4a11648b743318b8e056c0e1831b0ca65784a22416980921504a01843b00a2013c6ca970f0c8a107c1f5847682b71e3418e8331047e070c13984bf12de0a240ad8315078e354c1c080dd01be033c93d822925664e440b7816903ea14a4b6195dd07d61c4c8ca917d107e33e47a343c7862a0e040bd80cf0452063c959814924f612a44d7902282b70c7419884bf01be01c4039859d02b6616c1578903115a23ec0f6891482b70c742e383c712de0d340ad49afabe63d1a0adc10b00c6167417d904325d2555c0ad89f892df12fc18e833101be2566038918e897f0c7419885c7097e0d34144836f12b20dfc039859d12de22f64d788bc92b3171c25f831d06620f1c11f81c306de0dfc144834d00e6167452289af2bd64acc51a80ff12b128d62ce834d148a26bc1b7828906964484b9149af855e240c90b891492df57ac95983eb232525661f58dea897f171c18e833101be03741e3823f03860bec74f828b0b1e2d0c4ac8315097e1d861458e9f0ec112fe74f828b0b1e2d0c031824d1d3e167482192e9097e0d1c38e86bf2dc112fe45884bf2b72555c5c949598516093474f807300c60bec18d8381256604c40a4921904ba09f4ac4943f097d1d863b0801f2a3227023b0c65904ba0b0231cc12501ee182cb53801f0e4e1c644b7951886630cc418e8273087618e44ac867b062a06641b182c125f21d824acc639063a0cc411f81c306365bc40cc8363095611ec9218c048c730c7421d8331078e08a40e185c704e6167417d803f280604ac0278449083e16dc1f58d632e6610544ac85cb05165f2c0e69015135e1b5c31c90b4935f436487383bf22392616231970292b3500c3fbc191031e1eda198c3c70386171c17d8331062a1fdc1b7859d083e271c9a7973312f604f23fbc31d27ca1674278c8dd14890cc618e83c7047e1fdc278828906fe0c740e185c724b60c6cb78874b130a1c8c38e966b0662599417189592afa3b8caee498586fe0c0c60244f18fee0dfc18e83c7047e070c92d831b2de20a2c4c284a92cb250340a484f112b255f43db8dfd2c3925660248958930b12a402489ae92b3179cbd147f7863a0f1c2e3836f24b6544a1e3c3c70f1b070c83743c7863a08fc1e382890ee752cc6ab43c7863a070c2e3828b04b2095c1e3869f26e6468c11f93ef08760664901803f02560ab423187318e3a35bcac8469f916228d21e3c31d0516096411f93ef2c5a573c2e283c72496107c1c18073301601c406f80dd0cb21c747e491bc8c7354e480483bf202118a68bd9197077e45c21e3c28b04b208fcb1686290c7201cc03880df078e196231cc23f1aad18a611f93ef3016107a21dc01123850f1e00f872305160a8c5f9831a86830dfc9168e1686670a24a8a836e86070b9419986cc8387070c18e840b2f3a0fc20e1c1c30b8e0c0c18e869b095212342a08001047e503c2a685292dbd0c0e18e81c300020d0418a823f0606602c03980cf045201542e380630b3a0bec21d83c7090a127c31c967b0d3e078c95f920330b60d34144810b20865c4431492e92aae13540ad8a208c730becb308638878f37546388a11074e018cac684a30e62598422481cd04e616743b99043148a4ba427d8959106a54e43fb83c68ee716748218a4525d21e340ad94a3141110ee181831d038600041a080cf0452171c139983907d61064242848d093e59ec34f817b2722) (q (ReplayFast.packedGroup 6 0x27e24a8c2e114b1232ebed8244917347bc6658f608f930b8c7ec81ca8ec358445ab47298da65c22248c49123160914149945d289e17c4394821104261d84bc686f3135a516c6e54761a8b61be44d6802307d222e452a8b3308be130c50d47298be25cfc37c89ad17e622e22f8ca0104f912468f482450922480417089510be21d8405f87288ec30914248920105c225442f8973f23d25174b83869d259606cc394d77b096d17c61229201051e1ca4b0a836f2f3631d43a2878f0c4912468f4945d092217c43b080bf274212dc1b5913d066e5dea3b0c5f1062a124412291e905f6300c784937d1a4e12dc3a28ce3002e5bec70b94528be31244101827d140249c42b78bb917be185c5024491892247a43b0872911225cfc72e8315051e0d3412282010406271c20c947b2e0e0bec70b97f312de2e744b586ab26ba1d042f88b9b0f922f4a448c28f048a096c12b836f2bca5e223b0c761048a0c6c10b8215059638848f48229099e516cabc4761848a0c6c10b8215051e151c20c8e5b1d625234bc544918e520a3c1a6945d048a0bec527849104ae0dbc20c83e92666396cb8890e1151618e435aca6f0226280a248c4912e7e1ca4527828f069a47a4a2e82450402080c20c83e921c21ad44d588ca8d6b4ccc509977b18ca60c435a84a3003e5762248c27d09561d842484729851e47a4a2e82450406078c9d0836927722b6c05d872b0e52405428c88912d960ba43a586cc949f151c147824503e2293c18a8a7f0426096c12b82a11a3e0dba53fd4ed1cf1293e14782450406293c20c947a949f091418d9655051e610c18d854703e2080c1b2825f066e1d2c53b4355949e0d5453f834f150d0d561aa835b17fd276e999975113b53ebe2448fae8db31b5c36c911e8dab445c36a91188d8f189436386cc99a31bc45098cd0a02f282c1fa420d8aa20832752c9ad1d49282e9398a0b0de1405656d9374a023151ca264fcb8a724d848d24ccb999640ea750d18b1d423c0a7a5c9070775332e53c91cc8e5702ec3954b1183c2167a523cb11148d30f61a69710984f171c7e583f492d75fcc9ae896a87ab02141ea4575867e15d46654b8d9e9600925b7d7df24bd296e4d6802294ab295426b84d514b529565b784db14a9232e2a48eaf11c22e3461e8c271876232c2e99134a01f47041e191f092273a7c489500b87ce1484ae94b478de24a1c37c4a4f969a293c1a88b46a013143cbae4b619d3e4a5437a4b4f96c24d745a74fdb935a2ce45f992e3165d3f66048833b233e3f327ebcbb925c62f7a7e4c95909392a2e2918a8a9f7f192c37c4fb7a7ba39e27d3d5732279391653d80f0935b26b48dc4daf87c20fd245bce4f116e09dc7154b85804a0a3a0e2c71b0e220712598cb31166a2cac5c28b2084f349bc48583c304f125ee7228ff70a5a3fd2360d475258209bc36084c092d72ddc5db8bdf12d629ba346c56f0d1915d62ba857312f51d9e29a87669997148c6d74c03abd22cba561c1fd2dee300a529c37506d61aecbbd42c9839627041644a1b94a635ba4b5c5d3199524564b58914935325ac50d81d713512afe56a92e315bd286e4b5891514352af655e8abf09962b0a4b8d425237504fe09f89709f472c7c10348fd91fa3f9c29990d49f2f5cbc7fa4433803e10cc5604f8594f63c0a7abc20f27dd0e1e1c38bb9176e399c1fd43878a460e1c5ef49adafee41da4c7c5b523f5263622b844b22152626597871f16710516391940d05f20514c06413f9312263c4c8898d027e264a4d3c9a70a4626b279fcf3f21b135ae3578d6a8c83188c32048c18cea23027a3cb4f2aae2d827a1d66709dd3cfe7c1908f2a9e3f9a795c217063530b627384eb09da30b2786d0fd1fda08e48534b19a34e45fc58c4ef587de0092771d2b506dd3b7e6ab97729da70fbc756c5c100493a9ebdc924b118139be3b7822682e3007c0b8827081a7075c0694e67922a2eda4a5c3432aaa252a47dc8fb04f903de09594ad01ed2f768828451223120fe41f9186941f0fac2614843941e550a406c0ef089e152a279c2b909e517a64068bdd10862f8a164c0910591027e2f4809e9ccb58b4bb049638e22258a720c7372f0d28f6a168a3c9a4f06ec6934dfd8a3e45626f5d62d2b9d0a8e2c982a2995f07d46574ddb83e63f5a28ec0550a3904ee39f813a9ba33b4c1364dcf80e637aa00ac0150c09098e0f982629b3b07c46ce4007889a001a6d0c1f51b412c5e2a08dce95575944b0249638e3a258a2a4c549155651b2406c80d17952c4658884cd162d35be5b78b6709a6295267cccf91fcd358e38086b927ce2a72199c3330a264b225c4c5d1171109d613a8f0d1e7d355e0dc81c1291d34c646b965e9a1b2dd40c381851db5342e1569013037649fa4dfc8dd137d07de01a81f699f342d41408f16997b39945b54c9b9646148c5924c23aea22c7cb174c1ba6de065a602c09d14dd2fce59f8a4b09b22ce2530c1230242009a1cec39d14c12dd67cb912f03063caa07bc0f709392bd68c982f494f7163cb37938e94e727ac29189ec94cf28ec55a835515a529762c7938f2c8e44e4b374103858a0b0c08192c484f709eca149074946b299c5d1900f165d0a8e151964684eb09d479f4a0193ce2ce430b8b2e935f083cb02427b9dea3f6c13d900a8ce3146c338967292f731742918c229207) (ReplayFast.packedGroup 6 0x4669248118a42f08fc000520f830645fa281d1a52ce21e642819510a3fb28ec1af8ad4a3f747ec7a54b2b96562cfc59c8987267e279a52dd84d14b547b62c79640a3b31b344768be10335470eb028ed52db947064fe827d061a2ec24ddc30f137546ee8dd97bea37f46f4b5251bb8c0e5d2a2d3c5390b4d324e35d95fa8a2314642888be11925018618d8061064146e6000958aa353519c0ca51a7a646451e599899b16e62f245eecbcd228e2e923f5c7eb07412f6e5ed9172931b5e4c4c68bdc990b42c47898c852141467e1218000a32f09bc13485190b260e0c39651959b061bc28c8cec52ab145fe01a94e5088d45f601a802f1c4d45eea0382a30d993a9611480010ad13a8634d94189757531c5ed85ac8cbb279c0ed873b0cba04e47508b3b2a822eaca2583c32b993a8639d89e70cf604e4101898713ce552c9cf4cad9e06237452545158a2a170c5c5c375135a42fa52ec27d13ce2cec590873d130d270e2e885d31715233e52e85f78f9229ea267c5410bee133c1c08a830635133e26785f70a2a150c2a0889106420c5cbc688f124b20dd475244cf8bee033c28a85bb0a86150428b85130b3a037c06e8001195a24cc114823f08fa5db497c88cf0636133c7e682e32bd64aca267c2cb099d233e4788315055a270c46e8bb1179a233c5b945159d4210642a190850a2a5bc2656c5430a820e0454192132a662e7c18d8caca2f34e440004ea1a2f245ec2e18ea1037a06d41bf967ea2f706ec0d9804f28060652750c5bb0bee144c2a09179083e0fac2e180010876496c11f93ef283e3a8418d82c52f1a23c46d984152f5e0662750c5f722f200042dd85430a26145c20f925b08760fac2e183150e963a840d8917b2d860b1cb78979d00aa0c0ca018198a2f71c8cc1f84149d4323fc0b6836d1d4219040cc51798a8642122fbc54122dd093e12785f6a2e300fcaff456b807e00042b58242a2df1a9452b516d84960e2a8acc19916d2292a89dd27928ea50120bfc39502fd44e637c94072ef544d68568f7f1e26428484587a721650e263f18388a2271a3497644b38e6a12cc0d39412823b184c076811c86130c2429150bd8fbe1e0c09c9408a17300041c5473d8162174c955438d83ae01ac39e830d071a4d12851c07d1f1931ce1e18c72a1330bec60141bf9e0606fa84ac00101c9420e23194aca0f7000484245978b2e1b32292c52500420f9a83bd1bf061d35368c5880106d9341e14480f083f314f40fc4cad9aba32b468396f51a9910de21b84a2a0eb117442c503b851e0a4c12e836ea0734284a9c8fe2a007400ca9c913a9d6b42847f190ad2166372e22b953896334364a9c8ff892372c64a2a466f87964cea320cff121a200f46ba9085007e161c000972726b61e7cb7890f90ed2015403b80cf01be0374b7780f91e4207cca6d86588c471b3417288e8888f00d40fd43878bd60a2481c8eb52d12248c1f783671b960c1614497d720721b9c37684470dde09342ce8305070e17ac1f884192e362dcc5e6899b0bee2f2a1c3c2892fae40e40f9898f1cd60e1c2c781f3283e591c00b891b0829111e2c781f30bbe47ec1c3941f2c8e005c3378414870f031c37d4305851240e475a93330dda1b9c377858f2fae07cc23d83050bbe188c223945f003e241c1c34305851240e4377847b08921b240f98641194217acb4483050c1a18ac191972924f60e843f487ed01d2215c31f909d282a3e52320c28920723ad499986ed0dce163cbeb81f3131e39ac53b84470732190400f83878df6507a182c28920721bbc23d844903e60d342ce85cb194218ac1f88419070e434c78b90d924f63e0c97c908f1fce060c07683050a95111e31191fb088d40e62c7841101e14056a7695e7044d3f662df80249e873d0cada8fa790b25b5c7f94fa5809e03327b0c4852b913d7ea068e5b19e5126e1d7849a9e7b4264738823b1fc139760358a729a4f3ba4713823b1e491e3e3c78b6a989347a407080bf04592ac636985012a8e48ea465cff3222e43bc53c8f2291230394071841907de26ac12240e381c60bec14987d9a316300a3c7d55716a9124607b84a281c71cac44887450f1e078cb8c8491031e038c18a93a111965b2c05d8ab10a1e282c3ec489191221cac1b684910f1e063c0f1971901c60c549d088cb048a5b2c05d8d271562143c28c851b293a483c1fa924107cd224639584910f1e078cb8c818f27420d8c05d828f18925b2a3c7c72b092201f452980e5083202dcbec8245051e224472d98310f1e385cb834dcbafb23e9a21bc0bf301610dc7324ccb8e2660924ddc20312de25ae4b58a0303b22eda1aac9bb1502619c1aa472b8e561244072841907de091472d986b01ca10641228e5b07de0c6c4c28eb0956347a4a2e81e315624e82465c51f119532f6aa990d698eb11b41fa472b85f631d42559453180631d42488203052601f4a6295012e964e841b193b90e961caa63ac0e50832091472d849106362614b834919997a15bc3b045978b2e09b245cc56f11711cae122828f0e5624645ffc6cd05d2338a5b4cbff16d23d7a5ffcfa51e7a060c8c84a8b8e16547a379ce9f18ca5e341cc86f294ff174cb8a449189220392527c5430049263e37686e7131d15662ac96f894370f0c86e449189220914500c4191357396c73c449187de12424b5c1db03c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26fe0f384310b86163c1369441271e007c00b81f314f6467c3d8d1ff0a56085c16241e78bee10c4254858f04da510411f81e708411cae1ce8ae31495108617d831b0842037c5718c0283cf58dc0f345f78b86163c278813d03e6167454d82fb138e25ba218c58f04da04f43d884312fb217dc9c784f10d761bd42c7963704da005c909874519c607cc3958d3920ee24de2a19134886310c407248cf9a1a2dd479981811f3d1cae35d86ed19c6091a218c7b1271e1aec2c7826d002e484c2ce84310dda338c18d8249137510c609e858f04da007c007812509e2235c09e92130b1e1ec41f784a9095609b400b81f308f626fc24284310b8614ac7b0821f0e565bca3d8c59d09e217dc91689bb24264aaa2fbc59d05f647b40e6c1cd12dd10862c7938f14f6591c1c085f70f62467a0a3c959249612a209ec13d0b8e051c963938e828f051c05f813d0b8e484c0f184f10b1e1084373946706ce072c0a484a924b2312400083152f85051e09e80bf0b8e484c0f1858f028e10841b388ad062e0bf49608a9d2352003ca62846d21064c7a210c13d0b8e078c2c79442828f02fc2e3921303c6163c0f99719288645e403980710396487475e88c3091e127c735831b0542467a09ec58f027a051c1449467017e4e8405f8383243a220c0f181f30fce09841b64147827a078c2c79443017e0e0c0f181f327420964000865901f2512209ec58f209a51dc144813d2c8e4e8209ec1470892163c2ce834d0512341cae38543084208a44b59373027a4d745ef871794fe2dda0a3c8cf0b1e128c0a38716919f163c007803f283e2b6c138414783c6005c05e81472f9d1c5e0f9936f03c6163c38b82892fae591c461921c907f619c5d7471783c6163cbe544f18b1e07cc2a081171486000441f87170c3a376c1098b4328ee290c08b8001119e150441f823f0e2e18746ed8217042624dc56084f0a7cf07cca3a94fb1fbd2b062a0861d1bb64c9c30e849f281d13c62ce84a308de13c249bc61d2572503a41fc541119e03c45218117107e50f238bca43022e1c5c41fd49b07de52a43038e11089220fa38bc117148600041008d2d0a82233c2c7807103e61c5c6ed82130ab615845a18ac1281e23b449b82011a5a22c41a3929f2d752b062a087171bb6156c08b82011a5a233c0788273040e503c22488ed20191c5e08b8a43000208046968541119e03c403981f30c3e186c38b825704b20a8444b874b0d2e2b040638a1118f722c40ad4a1180e224de0f1918e8e2f186c30f86210a36045c5218001040234b42a088cf0b1e03c4038807303e605c45a1822715e251cc1a396c30362284420c871728ee1d2c34b860b1162460a467ca43022e15042c781f30dd2233c29591f30c420e9449b820129a60a846138e44926f290c2a081f30b1e233c8f983a50a561884bdc800100e2045ca1e8a7b017e614425596f0919f171c2a0851b0dd21b8c3b78b0b1486045c2c781f32426233c4838e4504da4e3cc2b9647003e4f9c963919f2d6231eca0c93a305c633cc06f84492fb2508c49b883e9487511452181170a8203c446781170a820c6c19096552d463912a23c249061d290e5219445849603941f784192372358e17e8ec51cf12c2e05f8e6494873b4c07248cf8c9607cc2a087450b1e1b8c75397b90ede511492586430b3a484c722826d271e615cb2386cd120e358cb68801f298a4b1cb6996b12ab260ec46783150d36073498988dd1616586c52154458a82163ca4d943d1c8a09b400f94412d620c548cf543d804a467aa16cce3233d17b62c485eca853396c8cf5425817e4cb2a0ace5b048532bebec8cae94a30d340cc8a50a80b0bec4cf85231331397672e92fea4cb11549324fbd88923ef28b2c29322ca0a3a16cc2d904914f8e9f78561285d4f861429538a7ab0ffca1a4841810a4694420857d050a45fc2698fcaa07f08a40004a33ab6a3e5c1df8a32928f18242ef89469eeb3dd481f4cad833232b29dacf0316554dd686688591fd94dce86988591fe54d860dd81b303294d5e92f8da12c0924be2a0805f0ac20eec24583b929de07c434b88cd0a56187431093b50bd624ba9aac46f01513ebe30f8faea31b486c7e44aa7954e5ce236cc245062d07be0f7950e8dab463436c86d4a6a30d3c011533f88661c6c391859b12b1440e868844b22054cbead995389a5f08a40008d2ea63711b425551e5a3ca4aca96ccff31e460a1488b51e5adaa467a623c46d00f903de623846d074a143cab284a3007e4f8c07b4c47887652aa358cbbd06d229a2159c6b105664f525d6d1e905f12cfe5ef8203133d2cb601b8c4688b306141abc459010f00ec043434f86ae2ef459f834f17590d5e3648b2d06ae0d745d1517b811a45ea890c085299139b696c96d12241103e0b691e50685103620682a3081d06f60dc81bd1cd9038e0718320a59b091c1c54af784062bdc4ea52bf8b1e24b413752ab9122092a654d69508f92586082896098f7233c0784b3583e2270459a8ca91f992cd60f889c105d631ec013465d84fa2ce432e8b34a54f5a1451d478b8ba21e2a57bcaff15fa2bdc0ed98669f5b3eb449645058c22141294ac2012c094a1ea928494a50311ac054527f88c64b22937c04308da1802932c02d047633aa92ac5412e92597c7ff93a4a4930a14b555223807e488a916c66d2361) (ReplayFast.packedGroup 6 0xe947c784491db200d40fe8ceb0f2e1e7436986d7101e215c7c98f810c7a0fb44df8f87000e575c7be40079eee154429e86110082001c7c983ed1f0e00242c28f7900460cbc4918289272e01da003c1e9000e3e1c1f48f88939756c428794e2937f1a1490b8f7e8de71a643a5402180421bca0f7c39503dd210629c88409377071c8bd41bd837606f24dcc1f3237d26a61bf9394930309cc51a4433802210ca339c3150001126e339849a92c705d49cd4915922a26a2390c72112c5008e101802292bf55944c04911ad96092a467cabb08f904ee0ef813a91470e045b146678706199a3fed65d15e9121e24393528f1b5cfc12547778dc626e2379c01712bd1a266dc8f088d033a7c60d46618a7a348a316c1f3168518a6a7688a28c2b07cca3245f78a822faa278d7b92ef5133e325977a88e7080c1498023051510869c8945c87e30a4c4d643abae8e080c02487470de2191c9a343978086119c98142bf87da41ba0f3d0311ca64082080d2c1153a003cbb34023804613c48b78101057e03c40f3802309e20e5c3798001047e34c4c058420872f484c37386ed000201c487c841907de38ecb7842bf8202008c26790f883cf008c7e880e4825f224418b4101804613c42c782890b8e171409780e528ba47a420c83ef07d63b4ca3b81011d8a364c17887fd08e6283403e839723050406144812f01ca3b4c1f585c709e21674a2e9477027a040417e82570e02291482181ed099a42b209ed341255504be2e285c70512008c278800100e601c409e841907de3bd406f80dd287a463c352820128f61d2c69681e70c1604ba0f3c2890d4a0004039858f03e64a5c10b8da1168624446ce413d800208a414482730046033c8168f5523c2461c80c91de820322c4a7a82fd1d19008e08083ab0002079c90b8023041e0a8410082bf01be02fc1c1813d1266008c1c1813d09e2163c0f985c31536051c735812e83cf0afc1d5800100e20fbc0808023017e04f4278980b30a21c8c0f383f089e715d485743ab857e0eac21bc3ef14010eae011980b020204f427883ab07e3171c1b588d68757008cc05871d0e46040415f84f107de170c58588d7065e39e43168355890a031a15fc0230202171c09e859d138e0afc13093e906aa0dac85d42bf8046040427885c3212a07cc07286590b8e2a7403880732cda375405f83830b1e051c1d58d731b7a5e2458582bf1aa210da1d5c6bb070617ac9f18e6b2c9658ba080c023027a13c4080828904ae0fc494483ab0a860fb4623868087e304f4080828907de13c40118257075709ccbbc88b127f1040601180f10a86040487d8419118e02fc6b997328203040407885432ea213c4b7f906f0002538c114898d26e9056642c90cc82035d4401180bf070604f4278859d083204040638d731cb60ee424292ab2626602c9cb9475138e2af457b85cb154e356cb8a410181e2150c01180bf070613c40f9815904c239e400080df2bd619640f381cb020203e423d956482b3056417d80f10a86163c011838309e2456c54e83ab0cc239e400080df23ca467c94b8fad0542123c366874b093e17a21d5c3eb098e283c6c1960882b30fac07885430b1e008c27881590e02456c2638a0f0e3a58248098d83242e39e20acc0f10a86008c1c1813d09e2167455389c51cf2578c031800101be08fcc0587230b96079c95f8131138e0564b0793311519079e06f80bf070607cc13095eb0cb22adc959810101f25f42011c13d0b1e09340f38023242603c4ba8826d271e615c2a1801701220fc4380841907720eac17d84f300c64acc0989733154e2714b078d6f02b22a545578a5f14c6320430a8bce82b3583c0e781590f061f7c344973a89e703c42a18e788757163c011826d002e079cba8985701e2150c1f8841907724e3c3808091003e2c7c09e84f12fb2296c8f2919f044e05249e384a282f32b1451d89d115c22b7c2e981cf07f5008e0f38179212a0fbc00091e905121e3409e859d1d4a26ec1d588b30862008a1d5c4f1027a079c144878d02f242541f782fd1d4a09cc1d58431a3fa2b921d5d12f225644cc6e58ffa80473b5401141798f1a0a240f3813d09e2163c2ce83ab07de10c4a7d827113965f64125919f23ca08040bc812f029212a20bcc8b11b065f0c26389c709e6577cc41862902f22a9c3bb9867178d13ce2b082170c5207b452284cd208510c63c683ab051204f4278858f03e60dfc12e824b233e2d0c03980dd01be479432c82011b3a24cc4e092190abe0d1c6be812e875703943c6919f271a59b46ea8289027a13c42c784f307565f646318271068e1c6c6c194d9086113ce0f380e50f1a467c1008071271a59b4144813d0b1e13cc2e2812f042e0bc45dd964f29f617da097c27d173e233c4de8a65025e29c2279c4f10f1a03948cf92f32f86360c6ea828903e617144df83ed29f6556c578834709e61584bb597b52cb526fe07283f10d0356c4340478d83ce293c01283ef212a4e341f681f301ca01c4ad88fdf027a0a24623966d18e216743c6871b0e221c7436396c3073a29123c6ca4f004a079c1f780e5212a01c4ad8813d0512311c031938d1baa0fb417d85f7068e2eec1ce8a75137a2994b1f8a6e8bef22c43c641e78b8e079a218d4ed1b79079e2c7921304da4e3c00b86bb086217dc25481e7137e1bb4b1b925f2859)) (q (ReplayFast.packedGroup 6 0x11347ca4ac38d522b0a541c213150535be0248245257633426b3c24b1abb580412148c988be23220bece4302fa38ca195c1610655356e7398fe3216600bc29e8ceb03fa42a43ce927910ae6052104cf7b1f3e3e7476d82091f3502965d8899b179a27f40528b949317292c0e981d11315356649694069aab047479e4d51878e113c22d910a8663266c5e68bb1290e2efa0dac3311d0504be0da812e9a9306d47d74d3d836a58aa697c1b51f5925860da8960966b06d459a40e3836a038a3fbc1b50fed24b60da892c9a5b06d48ec4d23836a47ea68fc1b524a934560da9286931f06d44c74891836a2242311c1b50c4534360da8f4a8f9306d43e44c49836a31225ffc1b517fd1b1e0da86c69a0f06d48934373836a0dca456c1b511590c0e0da8302859306d41644cff836a407a671c1b52aa110fe0da843e890f06d42434cd7836a57ba488c1b512212a260da8a88994b06d49c148cf836a233a4afc1b512bd31de0da8f34953f06d454f4c71836a3f324e0c1b51381318e0da93f08b2b06d42ca41c5836a07122c8c1b50b2131060da97fa987f06d482f4c3b836a39aa55bc1b5156d306e0da92b297d706d49d64bdd836a587a5edc1b51a792f3e0da92fc977706d468a4b81836a45da5bac1b527252dbe0da8e6896c706d471d4b5f836a4b2a5a1c1b51e812cde0da8ffe965306d470b4b01836a347a57ac1b51b4924f60da893c927f06d449f451d836a1472499c1b5126500160da8004920f06d448348ff836a23fa479c1b511e523b60da88ec91d306d447448cd836a2332464c1b5119123160da88c4918706d4461422d836a08b245ac1b51169227e0da889e912f06d444b4895836a2252096c1b5025918960da8624910706d44414105836a04123f3c1b50fcd1ede0da87b68e5b06d4396460b836a182a07cc1b501f11b360da86cc839706d40e54af1a3ee14aa573cf81218242d467d8fe48a93152475788e11882136461d4ac1ae9a4dca55dc46b276527a60da89e9003e4fd2558cb7317ba266a557c0011cf12a9e0e096cc9517075c9d44a83af1e3992212c1b5084929960ec92ac94c746f49a14a5f940a280cbc189f8947b2a4c2b78a8a861b0c34b5b4a39840617aca3d82428e0b1f7c3ed87c70f9e1c1416e4a0d8c92190ca1249d3817e58b49ec820f14720964c05865922ad262624f8b6e8b7f16fc9d841c9a31623740e4435781da0d5a4c1cb331672135c2648a4b1a862cda198ce890662116c22b8e811c6e39dc0219082928315040f8862115ce14ac37186e90edd237ebfe8e7882130424263975a909753ec1484849845200049894847850e21223e9c6210ca21f4696f9480881b50bcc2b840c82e33a7c29582710d7e05c23ccc04318c51e56504835f13791e164d6877f869a11ca3a9ca6517260d7c5d047199e1243fc78e8fed20ce1b2e01a853917551156308845501de5572330c1d70f0a502231ec49f2f8917e61be88468b2f0f0c87245778a7214cc88d438384960914684913c870306d4151859686ff09cc18fd43b1e110946980879d10ae1a1422d86d30a0108163428f9483d71e7442b8504838f52742898df6836b34b467f81b5045e36020dac1b50cf61c620dacd751a5a36042a88cff0a66198466b837f1ab207ac6c495371aaa00e435487990ea615dc3cb87a301da1b2c10081c7036a52a434d8c77048a03846528047187e237c58089832fa6505a0f5ccff0cc2335c01c8d2d0a7a360411786a90f3a215c3bf8d7129ae355430981eb040a18f20f5c66119ae07ac102c45b1af107ae33d866119ae34b467f8d81045e00e4354879701d21dfc6b894d71aaa4e24a19861301da35d4365845f0f3a215c3d085510a7a0dfc6ac81eb07020e0c44c854b296a1b241ac831f0bf225045c08795040a09446a4477f9a5a33fc6c0822f0cc2335c01c86a90f3e1df43cb880f0c221154675980124a6134c6bc466199fe34bc51e866106fe35646ba86cb1a5a08041c0831f048a1c9e07b8c468cc354d46aa86cb0cf6181c6c48a830cc211b40798d850da635e238cc37f297e35621bfcd8106fe0e0438c8d55299a1c9a38cc6cb0e32181c393c2fb0efd1c6669682cd05f61b2c38c87270fa256a43e995071b111f4666b8d2d04660bec3e847d38d9652a46ba47d184020e0412489d318ed1dfe3bf8d888d9734b43658201233e1f42365c6cb05f634b46c08d5d070233fc01e822f194a28f461b879f0fde0c6c6ba869b1b121e4c4c446cb84e61b2c01285ef1a5a36042a88d5d0a620e0467f822f26b61e643a994b70aed1b2e6c28d5d194a09cc6c085311a5a0dfc1c18cff051e0a4c117935b29f61e6c6b3884f0d951f466c08d5d078a31da3bfd4a72a0d1b3e29b827f17b654ea365d17f293e3ae2347c57f1f95197e30f8df68af71214a8e4395931a2d3a1c7c4650d1d08262c292af245254a20bec1831da1021e34d95a681030e5407794628077117401d838f0c2603b45068de70efe021c36786cb0fd21fb40e7817d01d2215c9c49433293204dc9b4865f0fa61f543e887c7035a212c16e80810af6082252dc6132549293e29a8ab0948b0fdc1fa84172b5d290e0c281811ed1283629a863f25ee379a500cb5f2e822ca2469c5d305391ce639c88d2937f3e447b782290476000471b40079ede40fc7c894a91f2a14f4ad88f8b0c22) (q (ReplayFast.packedGroup 6 0x387c1e08d28845f0f946508519093610547e48461095612ec4764165af424914a6e408b845e331c1178427192e022c666842304aa362c22d816507d232e2213c22f084e32fc0458ccd1b1613746634427884608bc0458ccd04aa362c27484e7193a109c63483e9198e32e436997a519861ffc911882902f61382213c22f08460954664808b199a0fa465c97a510061e8465b4423845e32cc6c5822f198e115cbd38d8b0a7608bc0458ccd198e1fac67043cfab865e9212accbb045f022c6c5822f1c0637fc68d828504aa33a422d818318fe3f1a12acdfb0da61fec6df82551bf2119c1e781c71bad0f3e12a8df90da61fec6df8467297a38041e18c86878313b41e7425589ba37fa117c255045e362c1e080370a6a0e843f6882919c21fc43d092611a4908be12a83c11b16108c25083e9045e042c28b422f884612841f48ded084e3394233822f1bd1145e68b8ded19ca33842f28fc6884f108c12a83c11b16145c6f284271022209c6708dec8a2f0fa4250442f89da139c616842f1851128612a83c11b16343c2508dc109ba3722250cdc90da63384416882910561e844288869033e54ac44c8dad1a9e250c6c7442384aa362c1e085350e1a13b40d081ab0e0615f4ab088030fe61dac3d0884d0846343c1428a99234a4c842d4442389da55843ff882919c2204c2138e071a4a13b4ab088030f421dac01a82851f8e5374678817b072d0f3eab095711005095612a8d7a866737741df8e1884ab11246c583c10a6a13b43698457089a116c199822f1b820fa468e82551bc90cce22b86d30a6a13b46e283e91a4209546f4422f8782362c369853509da08bc199842319a60fa41e7442389da0fa4a4e85131bee344c12a8dd28667022c6db833307e908be36985351abe0fa4276822f19a60f3e6728255850a21ea117c043293a144c28b927f091234042768035050a21ec6f8822f1a6e09541e18c8284ab488c02985872a464dbc8f24185810a13b4274825503090f060458d86866712141ff8c2c81fb0a1461c408b92a60ccc6c585a10ee22094659808b19be3724bd087ff102603f46e0844d084d03f66df846301fa0eec6db8dcd0786198a1ddc4631bee12141e7851b0a42144c29483b5080a2c042504333904a1dc44a28d8b0a76329c3bf844908a2115c2118e0701fa0f046ee8df7090a146c29483bb066648c21e0c3c11b2a323a412c77112a6362c6e2853b1c1e1dfc66147718116254c4a285a11b1632e46dd8ce51bda13a4273879308ae1fa43f6880f1052109c26f8de502f620946e983c11906488c3b848258ff6115c3c987e9101e109c6f286c91bc637a41e7cdf7090a146c6888b1e8117254c4a285a11b1613a4273808b079e36ec22e8a26879f362c2d0894512a6022c51c852f136a2a2c51c852f011626d4514418589d2139c412408b89da13a42738cb31972117492b8cc70fd21fb407487f31052022c1e883cf09be328c03f8579030a09bc6588323065e50cc6554a3999922fd427484e7147236ec513d2571bda289c3f64bf588ba2a2e22d8dc8947328a429d877e945313a427397a12f563722513c1832f5126d622e877e92a725146c583ef12a5255e27484e719065eb464749538a8632ec6f18dff09d2139cbd087ff102620a44a98ce908b620924a9d49d08ce11242138df8928b0fac6b647fb89d2139c3c9845725b51dfebd087fb1d911dc629d803707421fa43f997a11bd1198e6ca8c7c8b4316846c545e58f4220b22d0c2731ada34041f78d7b1cc6357a211c45708ba33c2117c54f09da13ac117804d03f6108c1d6415580d62a2c3b88154870b0bf43a8830e86732c743a842dd8106419216dc06b03ae20d441b8783243e4fb2012c02505250a9e2dc85b117b903861018bb1054e038456c42a7854e28a41848c42854f2ec416d8339054d0b6e0f081d9144d0a9e5d896ed0fc620e49ac8bca81c32ec45b980e1054e092c12280a92e0e561c72d42a7854e02fc90b807130a2526c05496f0854f0a9ca4d80bf2bc6429c20c8d72854f0bec6c28261841e28e2070c77f16e62ec4157894501c2098417d8da51b09098605f8261054e008c6448b4e84c3039490b90a681c3251407080bf05b62244039921701be4fbcc0582a70bca008c5a7918b06d6098432c8dd1020a128c51789b485b7271c1018d811e8e555c4ab8953144e310c859838521561f7c34684ab09461f1cb2b8bf52f8604dc9a1980b0046080485882db05ba14d42d094990c26198c94e4d819b0236964d7820f2382128c8a84d81a6ba3602070c0bf27424e440f180bf01c2072a6d0c0230f8b0fac3e240e183c602fc0708d52929b22441204945aeb225341a689451b422ccc1ae8bd09b43078c05f941b2742270432c494d94d60d6c599477f8efe25326c4d16b160125365b980bf055e25340f1842101c248726c2c9fd05fe2e524a6cb731b1208441098d85017e0abc6d08073242e3694239894d06dd369650691b12aca1a924a6d38104ae2534be1828f256a5e8a6d0cd8516e604f4506945d08e60dbc12b92b5040e0a3a6c4cb7314720becb884d85a3825c4251cc0bf301628e41534d81a41a289a6bec83926b135e649e8b4281c3230c01f80e09aeb16949944b1ba316456243bd705163621dc57f4d719fe24444790910d108243b26a8cd911f190f1e1e38d511f16) (ReplayFast.packedGroup 6 0x6540d48a6107de181c7848043142604f46b0884922aa3b5424841a9830a078c060816b23760d9c62480e507de3c244724185818246ec07283ef000206140f99583032f3c2417d80e6830b039406e800100e201cc06083ef237605ac0f1917930b60614bde8883142652ac6328419032e467c72d84950343514c32e4197a8a642620b5c1e31d3e480c0cb9179274103060f1816b2742030405f80bd24060da41b38c4903421bb43738b631cf106861a6820307ea0f2c78481a1164a27b45b58b5316b60764910933883434d745918b5513d62d3439f96ad2b7905ae0b581e3000201c48c7818f01ca0374441836900e604ac0d090992b061f9c1b3817b1b420fd49608449190a552c0d2c6ad0c9646c20d0c00100e2078c8c7816b01ca0374441818f03960d9c1b481a10fce36841fa92c11e1106861148203019e07ccb1695831e121b9c20c96ef2d721a245948f0682d748740cc97bf28ba05ac00091790452584c0f9958305f6039c78496672b6a1bbcb8d8fa681cf23d429188ea81cb078c6ea819503c6039c05d909501ca01cc6ea87b7034203040d294ad1a8656420d2ca612cf641ba0d0c1e301ce02ec05f80c1212a03940398dd50f6e59b48dd9203243a0d9cbde822d1a8641fc0d088e514c1068607992252ed20fca0c2c6070329059638887471b6505562a7904a828711842bd411382a603bc22794b481fb4e1c4f0408baf62139c274811302aa2a946538d6d09da30bc07e808b083226cc04e8b67073e0fd42e388e11af5022e27484e70226055455284ed185e050c6b680fd194e1c340d081ab0e06106420b89b318aa02749909539011605940c18cd2811703f408984e909ce05545528ca71ada13b46178419136602740d081ab0e1a1c0c20b8c55264254e40a1808b19a505966b684e909ce13b40898c2f07fe0ccc07e408b89d2139c0aa8113154a329c0c0818301161c243818165034a16740c28db510b61bbc43386e118b1069607e839f07e9061627484e702aa044c55284ed185e35b465380fd006e1c340d081ab0e06106420b89b318aa027499085f32a720f3c68b416581fa329c298877f1bd9044e1e081551ada03f41cf808b02ca09cc089934f07b210641fa80490a8207144ed84c10376187c6508415030e29f41b88184830f150437485b5120e14aa089c16504e605546b68ca709da139c54a8a23030e0fac1f081a904fe044c21786c11a95061e27684e702ca055454a8a23030e09cc07e839f011618bc38481a50e060fd40c281c50dde130461985fb085d044e0a1811319b105960b28d6d09da139c20c8bc0830b050c07e839f194e36c47c08cdd030a36d20c3c143194e06040c38cf082cb055407e839f0e1a13b4273816516b62dac5a98991269e0f6454084b507e906a60a181a9194d05966b6816507b2107a0d4ccf50306386a0b2c15501fa0e7c045862f0e121c0c27383f50e0216742e38c0902ca06a462f8c1d0dba22143f28df483531c349bf808b0c5e1c34384870309ce308436e926b1101059638684e712ea2ab46298a8c82ab35b465380fd006e022c0bd97bb0832105c02481550a820fac0d4816f13b609cc0b28d68835305540a18d6d03320d342ce97bb082e106438684e909ce31544d98c53182d05566b697bb0832105c0a180fd073e13a438184e71aa60fd41ff83d907ca31544d981552ee6364c62b8bf90ade3b3451641559ada5eec1ec83e507fe13a46b697bb0832139c4d9814303320d340d48703145a305c035838d123e5a8462b8bf905f626220a1c1550846050c07e839f0116187c1ac92c92f7635b420c8049045e01f212ad403049508be30f816f07ea150412a8b17240a480c1d7822e8847050c0aa835901fa0e7c045956d09820fd430e820686b305540a18d6d01161c3427584e708d211bc380956d0982130ca49871b037250446168aa318a2301c20c8417221e0d644d88c4d0b3a314c609415589d2139c51684ed185e042c6b681a1035206ac20c81551365050e0a197ba82af396caac414387ca35b404584e909ce0ffc0a183d91bc255645fc41438116050c1ec8de0828735b41ff83e50216055c1ec8d6d07fe0f94211808b0e1a13a40d081ab0e06139c4ad8419082e0f749aa89b318aa4c845879565093a06e40d881430fce092a0abc08b0c5e13a40d0870309ce1254be284970e3606e426281568847042c6b6808b0c5e13a40d0870309ce11a423783e5249e5eec1ff863d092a125c38d81b9098a2fe40abcc5702ae28b21f2d7b318950f066b684172f750956234861f2d0103f6653808b1abe181c2a280fd19d2380412a949b244a321c68d8011078637ec11d8dd70af637e46ff844f030613a4273818509be378c41683ed0f4246947014255811613a4273844908ca37fcbcf8df881fb022c30383e907de095407e949b1c2211241e084e909ce37b4672979f1bc90f06bd087ff102633640c284291c0d03f6045860701fa339467a83c119a503f61f28957084603f469281851a2d108e70d81851be503f627484e7078203f46f6879f030620ac26f43e581161514224922500220f946f68d250782386a1f2c4490116113c1f284270c3e1ed4233848508460f0c64883c11905119e6f483c11c25109e6f283c11c15108e6ef83c11ba50f960458c6f1a4234741e1861f0f6a121468942559be2)))) (q (q (ReplayFast.packedGroup 6 0x8fc0909361246904863a286c9258244e4710807f003e23241e3952d15861e7442b87ab1e5248240fb40f398da030c8dd805b0d2a1d1403082fb16522a143448c0281875d2c02d95c50d2a01d405e80490186023c064c2131a0d030e3a2806100ea001405e83150e8a0bec636977b2e36520435c8a8514be02944679405180610ec035890a811f31b415482ad018644e2030c6bb2c91016e5098c64800b016c509800518ca016c37c818f032201d405e831b00c20fd41fb80f3011e24f4122406180b60c6c00297bd249e5d2c0d0400582424c6c02d812106361be40c7819106ce284c05e804907ea03cc0a5800d002e001449e8061210640d40648d432015052e05e805b0df20fdc07983f502420c6c0c7819100ea023e8cd96d90396023c581412180b61be405e80f300ea016c63694810df202f43a2818f03220484a55846d003e220c0a58a0b18b5052e06589110a1e5272090cc6d29020fd41fb841f01f70ffc73c40f38fee500a046c0512805016e05e859d05f601d42de85c3122a016c04680f316c2084c4b740f380ea023411f805b10e2235c07d85c30b6a03cc7ec80bd0092480418d919b14f6085410b8a610a5650ac94986890cb9023602d887111ae03ec2e185b501e602f47ec808d00ea0ab4090831b048a496cbd7826d130a1a24320412190e2235c5b082452f5e158a02dc0fb0242170c2da80bd011a01d41b38191031e1bb437381cb02961edc02d824482970124a01814a81f7170c2da80bd011a01d402480fb06ce06440c786ed0dce220c45a81cb2a02052e12282e70ede4fdc18d814b0a56492c813944c81f7170c07980bd011a01d446b80fb07d6568420a97af048a33dc37a84ab2d6a190207dc0f3017a5404a0196fe81e703cc1f7846d21f1023607d91bb05f6480c1b3808c835341fc8808fed1e3a43a429e917e811b02341f7907f180503ee07d8fd924060d9c046907f0dce1bb42e185b5017a0124ad08409187629dc925831a81f7170c2de80bd1fb201d4114804924060d3437680fb2b4213dc064840914c2263c67f839481f7433488090fb08ae10f203ad3c300ea20bc60140f992ca39ca03ac1ab278601d407d80f903520d9c0c8818f0dda1b9c61d8a89044200040e5838b091e08ac54e981305de34ba115d88b246a31dc83b422183520d9c07c807503561bb454480fb278607040468385311502360468a9c835303eca688871035103e646b81ab0e4603ec9e18075017a0d341b38191031e088407c822b00020e2ca55822f0352622a117c0010b121c8cbf08a9d26965e549f794c50462112420f937484571c7438a8d7905fa622c54e801725ba08aa110c075031e064438e87150e4603ec9e181c105460a94c4582f705f903ee0d593c300ea02f411087230e2a1c7411783670322063c12781c1054a0a8c0e0872300020c5c19082f901f6574c921851305661c7438a872318ca52acb7f88b70bfa335a159c2a30e3a4fbc97080c300865684b2d42a5854a31da127c075031e064438e87150e46000407c81cb062e0c840a48c6529562f3c73c422f91ae08860d585c306421d1403a831724b21aec54481ab0cda30ec9e18b610442342c7c24221843a3e120dac0bd00924e8a0d5d3c300ea06ac37c819118da06d47848317064249643a28d5905ce08ba0dac0750df231b40d58001278602f40da844902420c5c19092590cf61c844b28e891c9239c44a78e26836b00049e180bd166625940da41ab8df24f0c364817b06ce06ac110874506163f8c85990b11e2600d429e86cb20ba4b04852822da24248ea110c1ab278620bc9e1807500020e2c8dc846d204906ae5098b97035346c41874075833201d437681a90e8a4824938950706422e5a03ac1ab03320d9c9e180bd00921b240bd822d1aa601d49c792a304421c8c9a585eb05f2490c20f816a84432a7400f80170b1e1b9c61d9259302629dc44f8da9061e24da03ac0011c4201d40d582cb035248241108fdc845b01d40d580010352599c83882cb1c4208860cc8367069a1b240bd8ad515be2b4ca0e87db0f9e08841168a5b08b62afa03ac1ab059606a40cc8367278605ec4248075269641c4b3380011c425a3c22d8a5b0ad20b8479e40758356212403a82e91d4901d69e1819906ce06a40d58849049e02f4364817b18761b34344897b25b248247ee86b704de116c03a8e211aa9093e176889f0d9a1a2400f8b7a845b42747be8fe1212e14f422d8c450a961e74159875884430d9c569834d0562490c9418d4315b906ae9e1819903561c740d483670d9205ec110822d0eae2d0c9a58e21003241c47cb9667058214bc22d811d20b508b63648849062e000417e8d5b2166116c7bf422182f63e3c7f991191e46211413b910520d6490c9a5831720ee42b20d5c1a903320d9c9e180bd009206ac110822c845f1c6c9be89bb055908b60d4831705fa2e5a110c59d0dce30ec110884920262b7c4bc8ae115a6093c56242218442157c11294011c5906ae30186e7187616c42dc924b10fa0c6415592470ad106a69e181a904fa20bc59c9745165d06a69e180bd130e2ad4364867b0002279c0348e371d123924741845b0a02528442f4185a48649da0b5cfed1f121ebc88040e5aea6218cba640c18072047205ec16b06ce0d3406091bb01ca078c0c293a128ba312405f80bd0176) (q (ReplayFast.packedGroup 6 0x66408093bb2baa48140a58541017a0124295855b04860914a37831b0d3652bc325816a8203001403f86ef0332150437186e9278602f402481008297001403f85410dde1b8c37493c3017a01240cc8f030203163c0808621240e376c2fb855b11825b8cb4e410180fe163c00286ef0dc61ba49e180bd0092506c53d826f02021b34a3e94c48203163c2a087230c362a0c6ed407f8296040403f80050c9606aca29918b173e093e25486770351022e04585f88077022c01d424181164af2117c08b246508ae04597ec835b022c0d6422181161d7a0fbc08b0f2106d6045870e8357514c8c58b97095248dc0d4c6eb0dca1b320a5c0050202192c0d54127871a2d4a084d54b2071040603f93b100fe4f0c002814b0352042409381b50dd61b34080831b0cee19720dac14b033106ae9e185f0824f049c00241098296001408481278dca0662084c74519260014324807f017a01243668b371112066c334866b0486092c4748053044e052c03f93c3000a02f40248d53024e4dbcc2d81b3246a4b0413281092909049e9e18005017a003c00880412a3a53846a18127206d06a60a5807f000a02f40d481990dd61b94366925b018106a678481a900fe4f0c002826f0d6e2f84476945283532004a0d414b8296540400280bd0c0e4d54a01908482d7260c886414b817a540412a4101aa965afa060c24b048a2cdcb96407f800a02f4024807f0bce178c8f980c1298a04046a1860707f9030603f80c10203001405e80490c3e32842f593c301e6506cb44854528564e9c1fe40f3abfa490a060c0bd0092001403f96d3278603040809201049603cc92d96fa820301fc06085e30bd64f0c12280f32c6e0662079c0050c4202f49dd843b058d030600280bd009201fc2f385e323e65b4c2f593c302f6506cb4481011e12552c07980c082033c246b380f3863602a4927865c8193467c966407f80fe4f0c38e8715000a02f402486c902f6090c125876f00a657f49a58f091aca406c064954b0c86106c32491bd25220fd2064cf09214242c482e8f132e522eaa060d777190901feafe93c3000a02f403f864f075603ca03fd5fd27861b240bd816b000a01fc05e80c908764ecc06040c9800a01fcafe8723025656b46a980c901825e74b618477063503269d980048183091446f83f480ff59a4afe93c3001e01fc784909880ff1c5439189bb2696365a002d74b000901d69dd94c5283d01867c2918a800b03042de807f00c20304064938f00ea08a40bd800507da0fbc0d4400580fe02f403080c92e3600149218d4308f62ccc5e497591561001603f80bd00c2001406080490d9205ec080814b0e8a16d42e18d388297167413e8915120622f42cf9262818301fc00286f914260d9c060814b248606866a982f48297284c03a8005018234fc03f80bd00c231b437c93b106ce0d346a183c7228e11ec6b2824a8183018403a86f906ce001406094ff0485030603f8005011e1b240bd8b9f215a42cc7f18f7f211614f422d80c0820342848598f7f1076422a064c367033101fe064807f0df20d9c05e810101e71b240bd841f02d5032603f86f90322063c05e8075000a092c02480c9087623fa064d42b011a24b203fc0bd00c2001403a804900fe03249c780f30dda063c0c886e70486092c5af893d0ede00fc0da88cd0b8650ac57840f390e20184064938f000a46c478185f0819301840028075017a4eec660941e80ff02f4030810100ea08a40bd80c927760d9ca0f807f083e3fb457181f71e3903260648061271e02f4080800500ea01240a581a101e645c412041a18b3a09ec59d8b2116722c44597414b817a040420f40f38b6a1bb40c781910dce338c9d18b5e819301849c780bd020201d4114817b0892107c9ba83ed035101860028075252e018400280bd2f862e7c85385eb0bc2107a030d3c30192018407993c3019216f403040c9800a01d49ed820f142621c41b3901280c300149e18075017a01841b380c9173e052c0d09323024e4b041fa92bb0495068620f90a6829703245cf8061000a02f40248c3b0b8616d40a390aa8193018400280bd0092023c1cc8c3a811f1d148ca406190e2001403a80bd23622e7c853841f03324fbc1088254800b052c04780c906d20184002807518da06840d995f9055906860ca95f91d7d05ae1f992c10e31052e064806106360da40478367000a01d4364817b0be23c247ee920904d609a4290801f058e052c4bd8a131aa64c6496c96c305f2116c710968b023a2a8473090928297514c047c10105f602f42ce808f024324544b7408f811e1c8c064836706d2018403a95f92025023e08080c9017a0da461d800506ce0d340308049011e0fbcb8d841f0b860fac1828ca1274e469c9b2969108f5023e06480bd06d230ec1b38075045205ec047844926ea0fb411481a92d120a84b718a9c811f03241b4800506ce01d4114812102f608a40474121ae364dd2080c5bd01e759dc9d840c9800a0662061d3a30635018603085c30b7a01d42ce80bd122a0c5400282fb0d9205ec06183ef07d6107c0cc8305264625ba061c69f02d643f48808fed1f1249e42978039023a4242047c3ef07da04040d4406180ea02f402d8695018603cc0308745009203246b7406198da01d418a874500c2144c16180f3018646ec02d8005045205ec59486b9011e) (ReplayFast.packedGroup 6 0x1e64055847314961f241c0874501f1040605582fb051a300a07cc0ab0c4219542358b6881e7007c15c8270815702ac32486eb0dca03cc44481070dde03e477c80f90dde02ac32486eb0dca03cc4448107000a133c08041078c420cbcab1801f137104061478d91214503ce0558649000a1b9437784cf01f21884375920728a25334162927930360d941978011003234349128ef9019336447d440ab81f202ac18d96a8815703e408081a905ca0bb406486212bee03cc055864f088604a408081a905da0b9432d80f90dd61b94317836906ca0b1c00c8d0d029610eca2390aa815704040d482ed05ca196c07980f90c4257dc37586ef0dca18bc08380ab071e04a4064836906ca0b1c00c8d0d0297080c8cf89c7048e08f4765830f148e457c2b78876820f0404310865503520bb417280f902960322080c0f301f21bac37786e50c4207d408380ab0202328444a96f082031bbc05580f90c4257dc32784430252082431082c7003e04041fa4209865e0c8c221910d22061eb20a5c0f906ca57545f6410781f2041c1909840820f03e431095f7020e052c1718c1b21f1052e083807301e603e4377862103ea4a5c0a58ca10c9e1514b5f84430c0203948e0414ba156080cb5e954b1df20cbcb444107ad66092a079c677035203e46c9924f2486188408380f3088a1c0420586550a8a4212079c0f9249e490c1b286210dd61b946c989070cee06a40fa86ef01e6250cafb864f28fa3284a1a8ec507060c8209fc4a9099e128a07cc0f9040604fc37586ef0dca0d3431081f502961514a54846b23d23a8432a8d2d11665b4ca3d856904963c241478d60829703e4101813f0dd61bbc372862107ee10641fa814b0c9219b4444869b30765a0c2c88ce32c09052e375813f0c4207d425484ab0cee33cc32781a90b2240ca09fc13f0dde5a4c25594cd2982188416283650dde0cbc0a592eb003e0d9c191913b24f2481c37284cf11da3644080820882971bac31082c5003249e4a2886ef0dca07d45cf84cf0c9223b4650895e827f533419786ef1e1204fc235864b089253341b2832f06461bbc5a2831b262104fe31082c5003249e4a2886eb0dca03e420c895e81f31bbc07c864f0c9212aa07cc0ab07ee0fd437586e50c4207d407c814b027e0894444413f83ea188437286eb01560fd407c814b07ee04fc112d2df083d04fe12780f981560fd431086eb0dca07d43649207299a0b1489d832f003e48540d488ed01f20f6c0a340f987ea007c00c83f716c60f9c2bc8519063610ec5cf841f0d42388497585ef044a565c89f82290b4d02ae31080ab058e004455d80f90c4202ac161825503520bb437586e50c4622240028269048e08c40f2830f18e2454c201813e84d3188405582c304aa06a417686eb0dca188c8cf40f98c4202ac161825503520bb42a286eb0dca07d453b80f9000a09a46f5836a84d307944f4425581f2188405582c7003e6174134413fa00245748b08f311082452a07cc6210a8a1bac0fa9346815702ac310854503ea4b7c9d840ab84aa00442a2922505061884afb8255020e04a415c8365065e151437586e5069a00140fa862f0c9611ac87c801900220fa420f859b267e348c20a8f090156262c5a2813f0ec21e3c88980f885071884afb8255020e04a400f82698a8a07d46508d4718b5095614186210a8a07d41348ca1083e0952134c2550c420b14197854503ea09a2141c2550c420b14197854503ea4b7c134c1a907d21f0a12ac621058a0fcc12a8365065e57dc0028283020204a4784839708ca09a2141c621058a151437586e503ea222453b851108d643e213dc1831f1109562a286210dd61b940fa82550ede0bb429581a90e4a328420f827a84ab0cbc2a286eb0dca18840fa8255120e19d42b192df1942107c42486c91e3a43fc7f6868f20cd0956310854503ea14ac12a827b87c60fca12ac1f50c421b942a2832f04f614ac1f182550b3509ee33c852a84d336447c442659cee54e472442238ede088a12acca1083d052e65083db14ed040631081f5242a351c2a28ca081f32d445a9895d16ad02f6101804925bd01fe14a82af237901d60078d3a800b4f0c03f8075000203e4002838b05f64554a9e97c8800b01fc05e93c3000203e41c58321000a01d40248a4d0d2606a4b69841f21f103e603a807f2786001405e80492b3203e41a683670202052c20f81ab2da632920d5c30f09e5052eacc80010ad2052c18790a682970d3402486490c8632948de96891e0a3582080c0010ad258c49d8968926d60c3c9758d6081f3001403f9599000201d49e180bd02020c3c14180f8820301d43a28c9300fe000400295990ad24f0c55a886f15a501d600286ef0dc61ba403f93c3017a01240cc920502020c5c19092592e3e192c83197b92a0201d4b8995d528dd040600286ef033201fc00085410dc61ba49e180bd00920e2c2378d2d298a16240808ea71d4a507c7818ab482030014377807f27860c3c75294d11569030e212824280ff001403f86ef240604040d58723246a02f4002807f0dde06640d5814b2786030a084c2430496014c73740c38c361c8c2a086e30dd2030c08486552a02090c4448e6e821308a4224864b08e20422061c0490d26030a0d5c00502964f0c0d5861f0c86191c255816a83574f0c002807f0dc61ba436688cd0dde))) (q (ReplayFast.packedGroup 6 0x1ed21cac8572b1e18da1c1c1c50dd2225c0c3437fb11640e21afc0f700f90cb60b081ad0faa0cb2177cd911f010a5e3a492fb0b8217841018049052e2e2c1bf820300921d2497d8cc50b7651341af977105de16bcb03838184260c5a1bfc7490b664bea1afc74925f617842d9820300920a5c08f87490b762faca2642ef8376369a176c35f12a90b6629c828522fd0ace07782b2845b08b48598e1107d25b22116c62f07de2e5c1f483ef21663dfc1168f37229e00cc8b1818329ba1da43cf885f200d08b685985351efe3c4c85690a50066060c369822c858f1ba436642a7800a2d1a14bc2a7149906ce34981a90c8619248de403d806e00c401e8e22802b0b1c00a41a1ac0a085c9ab401585f60e0c12581b3034200541c182fb040610ec12180530526500c03b8363173e0104b6e932b24be121425597dd08f506ce17d8383052e068400a84a92e0e170417d838328f206cc69f93af040610ec92d801509520bec1c18297034209cc11485ef000a500c03b969f008215e4290950320463ef417642c78b82068214bd3d705dd0686002801503420a5c1b6834f218e541c861429787060a5c10182fb05b10a5e100801505f606cc14b838328f24ebc48182c704950a5e14b81b3070617fc2fe820300920bec12182170b6616ec74b429783660e0c17d860525de090c10b8201002a080cb679817275e240c058816d122a0f3415d834b049a0a5c3dc87750496018c06c41b3802a2e7a0d0c2fb002a2e7c0d98383000a090c12592970402240c1bf82c716ea1c4c0d042c784065b3c05880632a96245406c876d25320a5c1268f088343540c0d041b38bc20bec00a890304065b3c1c185cb0162080c121824b0402018c14e87b90eea245406c41a19282068200ac38305f6080c0248749058e0dfc00a85210a2634e447986210c3a0e0483e874905f6042200ac2c70b820e5417d837f0706354c00a821711650056163837f0406012417d80150bfa00143a483950cd244c40ca81b30332105c28c850f1a7233141a687490cd21b349938e05093e4c941cbd2e52fe50e561e682c686ff0bec1bf83828717548c121437f84060ce6121952304950b1e3a4820300920bec6fe8dab25f6180c2ed9771058e0ce4a62969e86730beca3c8383067234fc1638dfd1b56080c02487490c06176cbb8957f0bbe5d1c0cc8d5306c61d44921895e86730bec3a492fb2e8e04241c142c78e924bec17d9747070604246fe82fb1b56080c02487490c06176cbb894792afe001416387d324be128a163c2fb28f20e0c69f8dfd1b56080c02487490c06176cbb892fb2e8e001428985450486092c21d940324b60dfcb7d82c71b660ce2163c6032df61814ad182010bbe4becba38005058e50e41a68b4f07ea0f2c500973309aa2ce21c1c2fb04060124000830f0e920e0ca3c97471bfa36ac97d860305fa176cb39862125be15143508223002e0064b4f82c7100220ba1c1c5c100020bec1c5859d061e1d24101800505fa19b4b8f8ea517fa47d42a089152c760e0c5f583eb2a5e4d74950846129262bea1c1c66d17fa080c02492ef002a3d1431086708703354c3a8437190862baa091c1e30332048c340426b8b8616d46c44091a83e005c2c7826b0d7602441118849000a008c51d8979156a0fbc92d809d18310246a0f809100463302048d41f002e008c007858f07060fbc03b809104d61bb41c086bb06e22ffc6008e788707024437683810046163ca0f826b0d76005c2fe8bff06e102462c7941f012209ac35d834707060e04011941f003e144caaf83708707008ca0f801f0b1e09ac35d8091068e005c1c081f30f620dc21c0cd03283e008c2c7809104d61aec1f78005062e0c840f2866d0e8a24fc73c4371adc6507a1b4c02326850d9e2268c6686b300047424349806e14dc3cf879b0ed21fbc427917310e6136c2d6433b906220dc3e7921f065a068c06c42dd883250a2051c0cf05ba028a199c48909450c6695389d08617351430143058aba0ecc219802685df080c16c42edaa724cd48d642e9851e0d8cc2140c58406012420b80c485cf0dbcb0a837485cb02ac2a642e385262c6a164c6d30b4d0b165c084aa85871e7428487588583433c42c8fee855f00e415742b987ae1fd2159c7dd0ec65372157cc450f3e1df43cb880f19d65f34269925285531894bf542a5807e500c3fb8124850742847f190b320ea3dfa134c49d080e2a9a12acb972071093e4c38b391642077c11ed0552c65089629d8e30841302148bf94dd09fe54820a5c6490c8646f492c40f98156001407c864f0a8201f4054918b08e63542083c1f51836037406f95eb18e103e605580f905f6462c2398c028207480457740f981f206bc05586e300460d24aea810188e632b207cc0ab0c4203e4371802302020d24aea80230b8e32b2080c023037631c4081945c81f3188405580f915a231c417186bb03960cec08081039b8e0002080c0f915a20b8ca2e81ca81f303e4055847281f306ec08380f9000a02ac310810102064b1417095d50296192c18a8d911092299c7c0414b85c20c840e081bb07ee306c122410181f218840809318820f03e43108101015609cc98c8b4a81f3188408080ab231603e2080cb0b017e254207cc0ab0c42040407c945106360b2449687450d260a4c1c040f982020b8c49682e5000a) (q (ReplayFast.packedGroup 6 0xfc219825b00261d14808443385260d9414798312d4a2ca4842441b8836028a217c03f0086028c9aa9084814700fc125803f0ad2028c1498209869a46820bccfb72dfd028e021803f085217040148043007e09cc2b48c192dfe0fac051841f07f205e40bd8209219639ec1e290f082f300fc02196ff1cf217040148273049615a460c83eb0146003420f84070b8e4f742ce8179246a4e048a140a391fa008c051876909ca10a2215c897040d10a67f38e49078a3fd2213c1c124710ca636693d106524942211d7eb0a42588a20dc0431d59105624f807c88271d1437286491d4d103620c95ae87e30d341f8440b93322ee45da8bbd09262eda204c25324525582201c03d1c1a39340158eee87b70f6c20a43fd8e8a0e6436643dd968e0dd21e0c293077b26b41ba80b4875b151431080bc8753500c122439d895242aa1cac2db28d10e3e16e89488713273c9b889d686ff080c5ef43779c920f0c7f4435b9daa5c5c209424f88e252a417140b5816a093c23690be863b357403d424f849e0722159c5390a05093e18e80b5049e11241f783ed04e611b422f8f8123123cec8c0839d230a00cc159424f816a42fc23683ef049d0c761f79186849f066439541eb84fa28145dc964517a905a680e88ee82b3462c6c840b5808207ac0ac949b1f0202d437c90c702d243020f5c041016a43120b4c6d308b62f420acc07d0002284402095fe827307ac622411b849e09f2026c41f07ba1052016c02d21f100c62a2838e805b00b408d81390d3e0134018814300222aecb7f4139809a0c72016c02d1f12046e1ad8043210600c2016c04d1cfa43f450d811b212200c424290fd009a39f40168153214e3fb409c853310ae5bfc22f84a70cf61a6ca4c9100823700c4242804d0886117cb7f402d809a39f4016803102721dec08d80ed212243f4b7f83c308be5c7486e41398f3a01341bb8e7c8063013409c8031220211ac224969b26e900c609c804d00623fb41ad846d02d23e22018d0f70c2204e422487970f3a203c018846d1f1243ec07787f5085643a423f83ed072a43fa018c79f0fde04e4224804d1cfa4334018853b074104e687b813922023fb429e81591f120dfc3cb879d101e215c22a437f82b23e247f68139220201340b4d69b188905660268e7d1fda43f465b90fd009a39f43cb96fd101e43dc09c804d2d3639f47f6802f220249bc84890fb02d2575c67590e90da60fb487f4139871204e47c481590c0e433209cc13906fe43da1c4c13921ee4d547c4837f889e43ea09cc04d2d3604e47c4860706b50dde87e8cb71fd904e687b90fd1fda14cc09c963c86b75bfc026d03f009a4dd402690cd06ee0dfc7c4844908ba440434d84a706fe3e2402690cd08a643dc242906e809b0dfca54869f06ee40fc1bf8f891fda52a48808c450f36213c3cb87a30e9e43f42998039242e413c2a883892b62117c4e5854321ba43fc0268fc52af60b2c644835b0cf6129c23f83ad0ade3eac9349742871340fc1bf94a9078243ea1bbc377295244047f6853d06fe3e2485390fd26021a143ce88570a0a43dcad8854321fe094487d437f807e0dfc8808727219a0e24228908321ed0e267f680010e4e4334114885886ff4d5455d8377a19a05667f6853f073e3c340ac8377233e014c83794030ac2396caef80cf1e3a3754afa8d3d20ce008c644932e86ef0e7cb7f41599e1a05647c4435b8d521e7442b94990a0a603c87b4139821604e487d4159adfe0d6c7f690cd21f2056422990f729c641ba1add06f0ac2467a15fc0c72c8e421a0b5c4a92de1024615f83eb0df61bbc00286e9012205ac15f83eb0df61ba404883ef0b8616d40248ca10a5610942fb88ef06360d6a15fc5c300920ddc15f8fb886ef1034377800502d7190c323861f256212ac0b58981217d0d6e42486550486112443e837e86a73894209432d912e1092163c6e3058d0bce5e08d9f17bd09ee03e8cd51efd09869c8947682cf063c0c881ca827309ec78e40ff97720ddc4d78bd5041e28140ec813902ce29c413089a105e62cec9f780ff27b22f0c126825701662ea4ab58161065a06b437e838885e728144d78bd517720bcca79827c85e7059c53882611342027450289af17aa19b49ed85eb0c1e2f0a130c16714e226bc5ea8bb9041e62249ec83f31eae1c8c59d8bc31a7e0bcc1ad83bd2b4a0ea485b416784c2059c59d89a1140a2ee40ec800517ce1cdc72087e3107251a45ef43298d8e1b1444f416781fe2ee450281d9135e2f549e183f327b22f9c4d0825717520d4c85e887881ff26847ab8bc301662ee40ee93d904ae2ea44d78bd5049a083c1fe800517ce0d4c45e832904fa059cc3b88b317b2490c07f91ae87fb26847ab8bc301662ee40ee93d904ae2ea44d78bd5049a083c538956b02c20ca65dc8377140a22f409c827d035a61dc3ea832887e721b44e943e7a73206621f2c9e5164d072614981c887c35e5cbcc42c980023c647928ee907de3c9c114823f1e423c04a548f291e460b24788861307c21c9c76c43e1a9ee3112164cf270da63ba49378ed9188a1e5c3ce87a310ae3f14165845b059215bc28042c99dd231143ce885700723c9c22d888d055e142478f82c9100253521ebc2851fd5088e1118848879f3ccc7978f39055e3baa1e0d0f722023fb41578f8887671a743a543ab8032) (ReplayFast.packedGroup 6 0x67e45880b482eb117c24283aa824300b400d819f02ea107c11f93ef05f6167409041778d8205dc507419f82ea3b4c20f81f507de006c114819f1d1239dc7138427006e1fc43d094f11c91067e0ba8ed30806107c0fa83eb07de006c17d819f019617ac99193ef1eae1bec0638c230a2a39844c681cd134e5f9460c88c7085201ac15f8e750dae0a044f842bf9c0a2dba0e6c49f0761067e1f78c19033e1fcc0ba8ed308065d4420f83f907d60fbc0e68e79210a231c1e290f1010a41641e983d120da15e425782bf090a441a0e6c1751da6100cba8841f07f20fac1f790cb21a6021482c83d307a239e484290610af212bc15f8485219d067e0ba8ed308065d4420f81f507de0bec2ce87970fd210dc25090d91cf2101c84295df039a42d40cf8fe6839b0dd404f81cd103112861e2911d0f26445221bcf2508670f1478b440387de100c73c44279d123a0c3c98e768807006c1228175083e101476981f50b8601249eb856108662d841d881751da6107c202804927ae10cc2e181f50ac22d84684806114b907d60ba804909d6347a0bac01b084e2244011802d01ba037c03983eb07de3b4c20182fb0c1610dc0fa89c10cb2373c0ba836b08a110de1148437227a027caf580e72ef23d0a213c02d1da6008c17d84270dde10de7818c02884f00b47698d1e880700b4011801b000a3b4c1f592f1067a347c448433d80e201cc8bc80dd142261844418dce84ef34cc75b8e3908ba116c8ce8eb71d6638e211dc51b042e109a00dc01b044b3b4c016401b867a09dc21b802d02f20fbc1f586ff05c2140c37d93d7044a006cab74225867a00b421b827707d605e428186fb27ae11fc37f93230b1e01242f584a105c20fbc0008e6108062634155973d2d1e3cf449482250fd2203ca588fef1cfe08ec88342ab85f60aaa281c33d005a0fbc76a8aae867b09dc21b802d1da62124570841f27de0fbc17d859d00025f2460c8429050225f428b8523121e2b2213bc02d0a761704290853f119a0fbc13b8aaf2ffa34ac49a4277882e0fbc2dd85c10a4214c421b88490a7614fc3668ab50002012413b850330260cf4c1a427784ee604c93a80c72ba20eda29fc695281514ee0008fd08a6317f401645218bfe00b2243c0551a19110624384bb088110de101843700022e3228bcafd2b362b32288ca350d7626b221bc203086e4252281c00104ed10de21b800100460bec2ce94b310922b8428183ef04ed140e4e68ab9299e2aca21bc001086d13fe9328f1e89e750dc55f44ed8e8a61ca05dc0bb2d3d0d6e1ad806f00da25a21adc97f00d627620cac1952416066210fc3ef1ce9015e10f805706b5006eb788ead20f60c5428a84ed09e61dcc00d85190a42162c2da84ff07721064842843b280657c465644ff80aa091200dc5150b9230045ee851f00362b5c62044f383e6163c01180f12dc6199c13644ed83e21584ad189e10b1e2bd2275c091080a0e0a274ced502ba4f5c555924e89cf50d4b7844e58a2a43e213bcf97183210a413b8a2a89c3174439f93fe89bb0fbc01644dba952092a152c43b0549134e95d968a890757ac4d48bda874f0c5425443898406008c21c8389159e2bfc4ef83a7162a1d0cade8831100a4dc420c8b068713008c21c8483074e2bf439f859d071256f44188805083260b2241c59d074e008c21c8ed50712120c0ec8acd0ba658e4998448383b24d6430b859f0a460fec41a827d05fe1c2c40d8ac711665814098848315950e264e789d50ba65bac430880b08320e22262c2fd215512d61018bb887570ed41db851b0755129e00282030e462e7c1879497138e498cb139889106e240c42e85d3126209f2250c5410bee172224ed3eb287d126e0d39314892f19ac6bb849f256d0a6e2aa93cf0535125641792ec89274b5c0d3931684733bec7b48ee51eb608e409c4491895a0f52247d0d51f06436482481b7211d12363fb9230865b1ba419642af889a0aba1a4c27f069103162ef80c488ef26246c94471ac5a298a213c51f084d008600780208717192c8a041c788be071a186c1d9061906f6230838a835f06bc0de446f83e21ec2234cb3514b1119e97c8f3e88cb339c529445583e6465a228c28b1959110e13f8baa887b0bec83b44338b86263a1c3c401070d10be74f894a884f143cadd438b838235221b9c1f306e502de000838b0092106c01f800105f6485ca0180170032014402a804f1b2a420c05b8449000a1fdc75684270b5e16cc2dd941f1f923c0c25486731655109e002822902f24fbca0f8f0308f200b41f594931139106e2369780882b225c32b4381a28a3c4a1b0d09d27ee3e52174c0b7002232ba154c73528d1028e1b09348813f0db4002836a802309cc01f8043014610bc008841b013e0aa4bbc8b1908f20e0408182e8870354e421442e99fce435c36994c3211d0aa61148320813f028c20d8011007e0ec404f40118146010c756803f00860044842418fa7de05e620f802c813f0a4c02182e88023028c149828f007e010c007800d0d3a1a54008983102f21b32008c03f008600340bc82930146027c03c8191031e1a7434a828f007e00441548381018e12340e5829f084e1b621c0c03f008639e204fc0a3051e10bc01f80430026003c002843304b610f4ae284150d2a31b458080c7013e0e0468c443d814610bc147800f0086))))) (q (q (q (ReplayFast.packedGroup 6 0x86c000807307de15149128607033e08641b9828f07ce0ef210cc00100e6151420c83ef244a067c127921707d2181c03880df04061534328831b0e9614a430d90352d86464c61f985b04b241420cfc21b033e00042a284191c2252a4ac182191a2a2904a814219800201cc303822d0a8a489406e8219043e0fcc00e8b9e8433000403980712b06086210fc00100e601c406f86072b06616c10f83ef0781086e0cf80010a8a0fbc70894a90c0e037428c851b0a3e345410d932d0526087e000807300e2037cc2d841907d203740318203069a0dbcaf596c718364864098821f05f65fcc5ce95570e824e2c501421f869a0e5c116421b800201cc038851f0433037c303985b0779067e00080730832181c03880df2cf6616c1de800100e6151491284192b1a59eca54807107720c1406f860730b60fa406e96c706de067a0f4c4192b1a15740dc81e92952384424c41e98832147c000805500e61464ace856107ea006c8cf41e7802252b2001c3ef0a86006c0f3841b074a56c422482190006086c01a821f03d23dfc7dd853d03fa1e7442b92cf0c223ed20f4c1e70436087c20d85432b620e94224821907de000c04283930082006c622879f0efa1da40f491db0142033c18e41e9988a1e7442b8797006a07a400d8611055e03bc3a6804500ee033c011929b20e64b3c844421f8836150cad883a5089208641f780031f2a478c3bc91dc8437086420d85432b620e94224800307de106c7b983ef205e0fbc2a195b10ef240aa001c01b00063bf47758ed7196a3bec77f8ef70a5e141430882b88007006c0018f691f2a3ce47ae8f6d095e03bc29993010a961e5c52187f3101e02d4a6f95d71e1e4274011858f05120cbc92d826e8007006c29e821b1dce3dfc7728ee10d0a1844257836710ca21ac40787a1085a000c354421b8a7a006c1e7821b1eca1a1411c421b87de0abc7a942198a8656c420d83ed04323d447a78ef31e9a0abc76e42198a860e9422495b108360fb41f7801b205208647d9853d188a1e7442b821b239245348e786850a09086e15791c684333e548e991d7097e472a10ad1c9229a4efc8e741e79d1208640f38e3708b63a0a0f3c21903ce08541f683ef0436087c71f8ec70ef239fa10fcec31c7a0abc760421b8432079c10a83ed07de117c73d8ec71c6e0214710853d03fa1e7c41587690efa1e5c3f98183014234d474596d1095a0f4427184df0da21d720f3c219042a0fb47288e351cbe39643bc8e5508be396471a845b07de006c0f38e61048e2b6210cc543244d08561f78e2e819b1d1406642118f664c220d6c1ad0f72234a0fad6d30e590706321807f0e5906fe7b795391f05064600d829282cb4f9cad74147829a0882090d6d30351047e9e98178819b44a435196db07fa284a062c1df2b7a126c7ac401b805a048400d841707de031411f89aa818b06fc0b28121028e105c2fe85ff0b7616cc1018049018a0c0c896940d076e49d2062c0c50242080c20b81470b76006cb7180cd0bfe07d40df816d064605941f580050b660fbc2fe811f00920c6c92586cd224649d435f83b70322350422490691e4243b486894eb1fe1064618d834d05f6530424f8f611776064493b9710837f0594112809e82cb04840a381f5000a08941f784170406047c2dd801b0332500c1228e5b26a205b44898217081d047e09085b3018a0894101801b30ae507c208811f07de496c4d596e2823f048411280c5283e006c10181650bba047c79596e282cb0314112941f0036048497780170b66615c2088203079a0ee40b28d652dc6087c113948d236d059609082250b660314c2b8411283e005c1dc906e818b03140b281210bc208940fa80050406012400d85bb028e06fc14b81c1047e084c72d8341013e4d420e0c5e104060ab41d49360837f04840e085ff0b7616cc2f081f5000a080c024801b23360c6c0df823f225a0ca20e0c121003641f40e095f924a10706090801b20fa178411281c12bf2604a0e0c12103ea051c00d907d0b76080c18d919b260e083ca0181c104c652220dfc43b233503161128121082e03120b2c1210bc2059410d801b040635948cd416582420fbc83e40c58242177c08f801b018a3d5c18d40c58242080c0a380c5280605942ef811f00364bbc0fa8005063643e4254819904763d241e641658b1e615cb2397b6818b048400d85df0c12047c97781f5000a4d9c062800f283e0c6c12292ef05f60b840b28345037d0316090801b048a177c304811f25de051c0fa8005018a007ca0f831b05c23a440b2834f2175051e090801b028e091410c8211042a0a042ef841720290a0600b81210b82006c0a382450422507c10c83cd042a017c01685ff0bfa0fbc31488b71661051e00d812100aa08fc1018049002e07d42d985bb09ba013c2d785c104da0a0415f8147111e175400282fb06361d241d5816d0d86448c31585df0bfa1cc21d5c09f27690afe09085bb0b66080c024831b0e92492ca26888f11e6251a140c121003608fc2e085b303ea16ec26e8055040601240028315225a570444782bb2cb2027c1a784a902b507d609085c103e9087e83e8749062a39ba0fac1210b7a07d41f78121135a0dd410f90bf11e61a6ca07421f8242080c0fa89ad06ea006c11490b5043e4f947f2972510b107d64d6837521750736380936d06d5) (ReplayFast.packedGroup 6 0x1e011801d000201cc06e80df01420bec070800711860f1c61e81c8800f009405080df01ba000403984190202009c16480e1003a008c4bd83e90452033c22483a318ea001c465952d2492322a070c001004a0fa401181f30452037406f80e0814300941f4802303e6000411480dd01be0284070c1050cb224b46b8845f066502868cf80250832008c00e800100e201cc11480dd01be033c08080a1244a128c2879191044e0a5407083c701ee04b2050c97b07d211241d18c75045a001ca968c8b23321e7c3be876902460a1453c80a1042a43d2091cf231e5209447924101804a0fa40118001045235c204bcf8f20a6025c88c40c38daa237453a4097836e425a012c01d000201c403980dd01be0092013cd730a39009620c802303e60fd401380952b5e1af425d86c127ce151ca12401d800201c403980dd01be030c0cf8101003a194c4fb9503004a07c404b841907ea009c04a95af2b3a12eca188d9d00f21b02013c41907ea0254ad78027020a31e204bc0c3033e04040129217003a194c224800104523c24147954b04a90096061801d0ca627dc0008229019e467c18d8025083250d467984a92ddd009600e80c30ca604040cf800100e201cc06f81f3004a616ca2c8a60804b0404061819f000208a406e80df12660fc4012837515cd009606e80df126607cc8cf801d0636030ca818101000201c40398473207601e417380270c5a04140a0401d8202030c0cf83f5012e000403980dd01be007446180250d36560c038986101864c9c348810127aa048c1b795eb183606f4a3a84192b5e0a3a091c00101ba037c1488095156e128a04bc00100e6037406f801d1186009434d958300e2618434881010186067c1ba89ad04320fd47c084a31b222d0455b401d8002009434d95830d221a5c08080c3033e127c230841907ea1644bb8801d048628bc109821716610076061819f004a04041fa841908c20004038807301ba00740b2828e8127280c4ff89f32cfa27ea012c0c3004a4c9c0cf8096804b1914326809303e6000408080c3033e01c4039812315da5dc420c910f286a6184012865904ce04a2012c00100e6024c0f98025024619343228aed2ee201c4080910f30c21064a1a92b90186067c06e80df138204a4af5825f08ca0d1a094c36f18f5048e0918025203a04a420c85190126000408080c301be56344778169042634bc136969f07e20e5a094c09303e60404061819f00024114a2c865882470094061819f071d009604981f30202030c0cf800100e201cc10182fb242e155c091802502520d8ca7d910f30c104a6061819f0406024c17d92170aae048c01283730d320dbc19b89072de1048e06f81010186615c887819508ca1f62049c0010202024cac18527032d024e061819f01264c9c04bc41909cd024e080828f0002025c82286590252024c1f18c1b0292056c09180dd01be2b4408080c31b663c2484c92b882470004038812282b7037406f8ad10202030c0cf81e90686056cbce82dd1b5e2a7a0f4c28f19cd056e14889ad02b504a608080c3033e0fd204bc00100e2037406f8129272207a404b943083d300049c88c1b00e201cc06e80df2ffe07a4bb88169118a61820b4c315042e05a20f4c3e300024e4403880df286104a6322864d08920004061807100e6037406f8129062a229c336901d257219640f4836f19ce57ac4b196c7183611a4bff85632c0507a608080c3033e0a445a589ad201904a608080c3033e080c09482fb170a05667848c0282530004061819f01ba037c95c848306de22c416e815a82030404061854107d6000400d95830046067c038807301ba037c32989f72a06503c30f8419067a0ee449996970952355c7e44101818604a410383eb0002006cac1802300e201cc06e80df08320404230810512c2373c76f81e92869040606e80df0002080c061854107d6008c00d9583067a24cc094820708920404568819f00e201cc11484751fbe1a5c3488c6304e60564a45842f069a4c7c23c930d25ca25c20acc5410d2e04a40008023003611c408081088253000400d95830186067c038807301ba037c28d861f0c3a191463c88c30832616c2a483b92e6504061f580010036560c01180730cda464c3fe8621020d030e06e80df000a24cc08080c281931d1408440c3800201cc061864b2766190c32480dd01be001449980c90252144437281591f0104a606e800100e6030c32586490c864ecc0648419000201cc061864b27661d1400283f50dee02ac04f812903e6615c2cc8412825344f492085252bd503269968c268187030c064812905f6485c07c831b281a086c10f828f0c8e193c585836529f60d340318203019e12a413e88b903d5087ea0684a928a6300a10dc0dd01be001449984a905c504a606180c90c9e191c06e80df000a24cc0008203083204a49968473051e090c613947b045a129c0d441298186032432784490436552c09482e52315086e00080dd01be00144998229045a0952094cb9f2a96497c9d540c38192191c000801b0185032606e80df000a24cc064810180461bbc08040c988320014064852717c2000403993b300e2037406f83f52b3a309c14796e52b5e009c08281288193402400080732766037406f893300e2106425583b928a612ac06442198832000403880dd01be0ee40f48bba833f)) (q (ReplayFast.packedGroup 6 0x1a5c2a2841504e6001c38e82a327420412007c0f708d612ac34b95651576004c007800d0a8a09cc06d83ef0832001c32180bf08aa1aec696807f2d3902fe77682791a8a06a204fc0cf07de04c47848007024602fc9d08101019e09cc1f780c9013e1c441ee409f87de001c07b841904065dec09f84ab08be4644125887d013d048e08080cf04e603dc1f483ef083206bc90e937d01925dec09f84ab08fe112422f91912b4a0dac5cf8323056e3dfa080c0cf04e603dc06d83e907de001c9408101024604a4a2e92d9231621fc31d92091faa4874369937d2ef6131c4e2806f2a5d04a607b928102021a7406783ef000e02fc139918b27420f72091c0f7000e048a067c0cf02620d3409681291ac104c61f781c8825b11cc09680cf81ee036c1f48007019e3a94b479281020224a433d89bf08b61d9c5278f1a825b0d348d0812981ee001c1258123a50204f2083c4ad2e6a22842668a48820b0fa41f78007019e51742638549119504060038891064103de7908ff101b60fa40678a7921d9037e501955713f1036e1f78419000e036c17d80df01ee2e7c76289f481ef037c06d82fb083212a4255845f23222e7a06fc00701be0fbc06d82fb0d4a181c6d1901d25720fa4a2e84c7243a47ac4e2982324b2030417e40df81b60bec1f483ef0832001c08080df0a8a0e8c6c184a328ba092c26380f7019e08d41b88a1509aa3d9c8f891d125b252e4820410181b60bec1f483ef0832001c047846b09460beca2e824b26660bf407bcec508ed03ce2cf986716fd03ae53f8b892e29037e91380db000e58d4003945d243a037c06d82fb07de106451d80eb1d8a0bf2075cf6b02fa403c0c18fb081cf001c12540db81b6037c1018ae1083203ac0738af726625bb42e887e31afa2c12075c9dd2f062752073c1d915ed037e1f78007018903768f4828f16164e1407997ea81b70fbc003822901b6181c12592811ec647ac06e81831f85037694083ef23de3d8c067903d28a65df206dc3ef0832001c4488e9d22ce0f0c4a68e5b229103261f38374818b391c88d40b58c2a602a050c1b905d644f204fc5751391024e03580c480eb14e40ff407381d6050a038c6d31131009e33e86830d0a08ba010c0832796094a00ec0b1262d001e003801d05f6006c1478158803b080c0108a050002009c4fc80dd000e0074be1923513e6560c4b58a0326ba167c1a6859d23f2098414884ed1fb50086013801d0002560c03980dd01be008404988ad00e2027c130860b146a3e0484f90c7016a4234a8b90b480e3009c01080dd000e0074be192351b0600040648001004e25ac010809301ba001c00e97c3246a1a94ac1807100e6037c031820301c202840b98c1b0262039c9ce84fb236620d441c878301b603dc5d18b7117261abc0458665059e2aa4754849f243601d453440f785fe46d45c840e7976e542407340e18406033c9748bb70e822cfa050c001004e25ac010809301ba001c00e97c3246a560c03180e1183610841b788b101420a4409b859d17362e849508b9881c3009c010809301ba001c00e97c3246a0004ac1806302620284130834d01c22edc073d30d271503860009583026201c403980631eb2042cc3040db974229945de40a192d6080c1b788b1052216740f6904325424e745d082ff1779024e06e8007003a5f0c91a8d830002560caf5834b18364a7c8cf402181ba001c00e80272f8648d46c180012b06037c03180cf114e222492c86590e5e25ac050841900423b1407095eb1b8e036c60d8375069a0fac1f48131192a5ccc085889d1eb2600c5f186d30125038604f834f016a5e12050c02701420004ac1801d1b06001caf5834b18360bac8cf40a1804e11cc000801d1b065f0cac180df01ba229c32c9259000e0a3c06e80070f8a0dba049cbb70e2e2cfa013c0270832001c00080e101ee04043a181e101422e7c9ec80e7012502860708101014200040139583000e555c1a6829104c2171c3c24101940603de07080a10002009cac1841900c6080c0ec9811073a039c07b8b9b14ca1e0c3ef81012d8a0c3462e4101800e00041a6829104c2171cb2140f78832009c05080e130220e7407380012b06001c03187432aae56e41a6829104c2171c3a940e184062ee40138419000e000407093d901ce0e7493189030e7e174c07b81db175e59f45d940f7943e285c0ce8a1881cf3b1400080711b26497c0a4948d020d03864fc8b9f00c62edc39f961881b7001c00080dd01be57ac4d48dce8143080c00380270142106400e80e11676036c76280e72dd2437c6c98c3481cf3b1425484ab2322117c51940e18406001c01380a108320074000807100e6037c07080e70ade3e5a073c0df000201cc038801d000e106401382030142038407b8a0701cd03de60f88bb18621d049ec8ec5171e02e407b960504023f54baf40f7895228c462740e781be00040398071003a001c20c8027040602840708b9f27b2270c7ea83fa81c3560c5a2887527b23b1439f83e50ba603844f78b5d2b7a076c05c967d10622d9494c88bf2c090386b748a931bb2616c4e340a1b11624648574027800e007400082290406033c17d801b051e3c2459d802724f629cc3b080250ade073c79295f31fe9009e00d800700020a3c17d8f0901ce080c59d83e9067a271c012c761147a2d4cb76868d0ec1) (q (ReplayFast.packedGroup 6 0x8c06440e7816a03dc255802500de02d400f83210636039c10b81f1001e080c8f985931709039e03780b50642001c12240b580de007c01286490c8602d4011800f07ea039c00f806f0d2606a434d800f000e080c2ac8eb081cf1d14012802301b61bdc35d884a81b7008c00783f4816b2834238807f016a0c5a064c1a9052501be073806f061e003c003958a8147048c291827a80df00949e1801f0c96028c391806f003e190c32480a300fe1c8c07380250046001c10182fd0172597405596d323d20a34a3d888681730bf439196730ab610f2051c01f01ce028c33686910989028e01293c3003e192c32186490e8a039c011800f03521b3414686bb308602d417e806f8172148c091401f800e009403780a3061e0bec00f91e901920014011800f0df2036c509847b06ca5a3200fc0c900de001400f8b9e819303242398024819301bc0518025173e0bec00391e923820d94002807d001e032433b84a52ead03260c282f4814701bc17d8023011d01be20c80a30d920094011800f000e080c067974b01f20d341b2806f0892007c071839d2f8e2fbc0649557067d01be07c834d004a5d2c06780a300fa555c66a810515f201bc4fe410581460094ba58023000e03e41a6810501c604bc336807d001e1d1463683f52ef649dcbab859108810416aab827a81f3008c37c40cf800e04f2051c6c9004a008c00780050146048c20c801f0df20e741b297c717de033c89a80db800e00948f480231426003c1fa801f002204946548dbd2ffa0922067c12308920094007800704063f04064c27322d24494a6190048147280c0028023000e038c448801f01c201f456f806f800e01bc71b401f80460e2c3a2800f0832405c636801f2fb2233a012c025020a028c054c2fb0a45028e0648419001e001c0738d62804b080c5ef84190146009405480cf0e8a036c251956501f25f0c36686bb2f8e4c34002812380fa03847bf40f9804a02a406d84a3019e10640518203000a48fc07c80e11efe4c3476297c72c0a497c23b947b0156561207cc0250152036c05180cf000a48fcab287450d9a3294288812281b7028c067841d21564c34336983a819f498cb5f40a9804a10640518023001e001c05484ab01c60c6c07c956701b502a601280cf015203da067c0cf0145048e7c080e18d6a2f2a012c0a30046009409484190146008c007800701c60c6c07c8f5f0952036eabb8eb0804b028c20c8023001e048c06d80e1138e00941ce83f5311604b4bf792c0825b0fd4ad7988a82531d1432582a6824706949314105976e27e410181db17722cbc39f80e114d204145d8807d19aa56f4419878909ae080c5dc873f001e001c20c8baf0ba2619c0c48e3903462e1a082c0e104062ee40ed80a3004610645d785d1152609f4079c4651f7d038600280a281b7028c32580cf8e8a008c15340b9a362192c002827a8147008c00780070406032417d80a3019e036c5de80b9261a307420c8ec50b4a370a05cc41904064ba45de81e305f6001c10180e123662874c248c0b2b7a5c644188b83253202e42ec967d053a4a5460a40e18046003c2d280e1142e17447678c8081c3076c003971901e5036e06780c905f6003c0038203020a0bfc0ec80db17c62f9c5d084191d8a2f1cc33935d050e38aa06dc10503b2033c1ae80e106fe106406d40e1819e04140ec8e410fc620e407095bc820b033c10184191412245c5018a0513f60d743c540cf965e2ce405181e326ba0d34961834e8147028c59780a3019e2ce2051c9ad138e028c082841906fe036c5f141058146033e4d6935c814726b41ba80c905f6008c00780070406028c9868c21183a10642d28ec51d5645d2051c4b5019e028c5de40cf84062a3c0678a9081b7169406d40c98192300c007800718320a142144101935a05b41a740c992d6080c20c80c905e62eda064c41912d6080c291883f1771027e003800f1cf1008e011801b001e001c8f48129013e0c3c44390851b1a39e204fc0070036003cac54023820a128cab2801b0202008c0038203013e04b47d1975107d647a4a2e8d83098e048c25b836d019239b41344123800e5174a3b812300fa26b4177412d8036003c00382030e8a46c432185410dc60b1c03f8cd71cf1027e2e38101003604b404f87110856360a096c1050202008c00d800704065f0c9939829083217b48f4843930e1027e0948105020223b41b484a30036003c0038ea5025a470cb028ed52ab2079c56d891b04ee027a096c01b001e001c17e83892de504a600d80e6820b006c003824b0209048ea3b854904e90416007907a8203006c25590ab061e006c25590ab00462e7c9ec8101003612ac855859d0406525c8e092631206041409181db03c228843138a1e8247174cb0b827c820b0404255800f000a01f4bab4101803612ac8558023001e001c10186530a821bbc37186e917c23a7c5cf819b061e4f6466b8eb081ef003c003908481d75b9c2fa40cf8b4a033a06dc00f000e1d0407592112e2a1f842e5885d06d232f42fa40cf938e106406780db0146619c60640dbb0ce2d32067d867150d02fe24f9592813f2c2451f92e315f1004e46d852311b1003e07b800f0086420c00391e901ee0fbc1f4800f18ea128cab292270a1e1064c388aa707724e84918400f87de033c78480cf013e003c07b846b0956) (ReplayFast.packedGroup 6 0x1f42009c013020503ae00980ea82430124090422f80260c720c7c013031d00a60098028838301240e041f5809207d2116c01306a5047e009811e819b0124066422780260a9205bc013016d089600984d282f3004c0bc42238026102a026c0130099046e009811a843f004c1f0421d80920e0a048c013012106ce02481b284370124135421980260ce20a5c04902950236009808c814b004c05242178092334210ac0130661061e0248186840f004c1ad4203809213c20fdc0131ac907ce024918c83e3012481a41ed80922a6a0f5c049073107a60098e668387004c0e141e5802610ea0f1c04912b107760098fa083b7004c97f41d98092228a0e7c04914ed072e02493a2837f004c4cb41bd809231aa0dcc013193d06de02497a2836b0124bba41af809220520d4c0492495067e024892a833b0124650419b8026496a0cbc0490e590656024921a8313004c20f4185802607920bec013133505ce00989a482db004c4cc41698026267a0b2c01312cd056e009897882b3004c4c34157809214aa0a4c0131329050e009896c8283004c4d0413f802625ca09ec0131339012600980488273184c40b9388820f041c58988a1161d04de7f08ee91ede3f9c3d38ff8826b004c2b540e5a22a43547fa911b20da3c941a4935a807f010401f82290026012407281c9037e36449e6841300f104ce34d82428263581445984a8825f1124c1480e4825b008ca404097812e4452094c0132575049e02a81258026500a091c54508d6195208cc0232e8e088a081c9150245037618a8023275603740a48677062a5b0cab382f90956055c72d845f1cf1037606e83150046080c2f0831f0205037618a802304060014301872f1a9a0bec48a876125fe29cc72e811901b9048e3b092ff14e639740938119ab7e20dc90f849c820b466c18d801481f3008ca3c40f7802a092a02bc6ff07d6015a075c02306a5039e0ee80ea81b7021407793c92a51033e13e8301172101ee0118daa80ef008c9384029922a21d41f28987047a036a00ac023040651e4014957f018201246d58dfd2902176cbb884a324b6105c3c08fa5286a033c1fa92152e1a122425e81cb03ca0054af14029840601ec12180c130aa080c03d8229063a090c02980770052500c01180e7173e4a5c1fa91e72a960a3c52287552de1039e80d8f7f12923ff45cb84ab03f611243cf90032a72318479640e3b0aa030206ecb531322438c5ad40db96ae264c5b6889b164d033e3a495a880631a6c01840c18046181205fc02330a501be05881b504821eec1688554804701bc01180bf0182000c83740c18036080c01180bf23460c7403740bf817e0fbc01196f0817f01bc2e080bf07de080c05b801b0002090c1f58229004616cc060821319de56d4064c9272a7e5ccc86588fd241e3f9a05fc01b0002090c10180b707de008c2d980c1042633bc51980be818317fc2fe82030092006c2dd83cd11e634e416240bf8406000405b83ef018202fa061c92719f654c2060c2290046006c2de80c3149629540609539077e3bc40c18f70818700547fe8d9b1efd03065258a552a723dd205fc0232e6501be26e806e8177060c22d81191889027e371876e80df39e4011c06f0002008c00d84dd1cb61a82037c02300365052001c0010452018c00140258d9a122c24340238bbe105c2908608803f14f409c4003a952000a005c133026a1d6a003c0070015004e003802c801f1c1c36d400780de1c8c38d8007001e030409e400f80de1c8c38d80070026003c04f801f0cda23b4262401f803e02ec009c0250046001c9dc8473051e0d8ca7d80da801f008c007854700de007c0128007017e19b409782fd1d4a004c258924a817f007c05dc007064215a42188e56813f1c8c38d869301820c82037c023001e0fd40378023004a001c04f93a1277202ea04fc09f017e008c0078546817f01bc00f80250046001c1018473051e01e481d836f3062103405f824b048a1bcc067927c817f0094011828f003e11cc1738007207601e4c188203017e0c8418b8b37175a1004a3d40bf8046007c012847305ce001c8f4800f1d4a0e14856891b0892095204fc06f003e009401180c90a3602fc04a840d0186195c07180dd013e0bf4c23947508c242aa04fc00723d20bdc2b0809e81bb007c28d8651081a025401180250a4e001c34c831701ba156c10e927d04e1038e28d801f0ca201bc0038025284a09c4362824b048a156c59b40c3800e04f405f840d012a03240378023000e007c0078203018604bc07180f7043a158413886c501ce3ac207bc023000e032405f8095018604bc28d806f004a149c06e40c3804a09cc00780c305fa3a9475a40c380de001c8f4801f004a008c17882f705d20874138832f018502fe05f8024819301bc01180250a4e001ca2e801f0a56032430f8af3081a3b8c14840c980de008c01285270a56001ca2e801f001e032421a840d05220dbc361964f05d211ea064c06f000e47a400f802504e6008c007820300fa11cc14782e700f240ecc1880c9025e038c17c867b01ce5d5c58640e787662ca4067c40119c5032600391e9001e0bd40648f99019e0bf2064c00f176227f45ca82ff226902fe011828e816b11f405f847a80df008c012800f15d20a3a00fc007001e421403780b506420c6c00f8677074d007e00f802501ce)))) (q (q (ReplayFast.packedGroup 6 0x1a6c321864b0e8a00040f2819b266e60ec44f8445014607cc030803e8143190c324819d017a062438e80c32952028483740c38c92192c1d280050c9601f43d980c281431d14483943530660282064c0050c9601f2061c0c30e8a03241a680030ded03263258bb1000a29ac0e9817d0186190c32487450d92000c5e58049179a2fc49a684cd0fc61f6c3f086f71792202c94c885d01921b3409085cb00fe2efc10a9715031a2dcc99d809d0a5a154c95440c98cd60f7c0d440498c86192402440c38c962f2c3258bb1000a29ac35d8ba506a21ae45e4817d099a2fc205bc12102f102d60b48bb717ee1982024c0230091028632481f4813f008c301409780461e02048c0232e8d02160118dfc80e307a4111403b8a6a00ea030c27300c1017e11b811280b301ac25940579e2201c479140558a7249841619362809b038c122402989ee0132013c14300da278a012c37d05a60b540d6401fb0c6035a008c48d0249000e008802500aa049401480030046009c00f85412cbe071447684dd0f665d440788b1f035e41ec2288229039a61ec44e8478804b000c01380290046007c2a0965f038a23b4109401f803e00440118179005a101c001802707d65d4400d80290d4a577c6c184dd004a0eec4c684c10ad24dcc1258569010a2af40b38cf910b210a2012c01f0006009c01683eb00465d44008801b00521a94aef8d8309ba5c6c0128e61090a2124459850d226a025c2478859026d0096b8d847b098229445e5935d181e304426588c6803f000c013802d07d6008c00d80290d4a5f0c6c184dd0cf60044ba88001016e538401294e3045249dc24f8ac10e5e13045e582c12a5a070c51288590126007c86c4029802200a40018023004e5d4402c8407005900a60088003004e008c00d80290486396c02b874b013e017c048409f8036090c01195a30a2a308c05a409180461724b2f858c80af000c01384dd0022006c01482431cc2015c05b8be900464e9202bc01b049600a60088003004e008c00d81790052063c99180c70bd6308c02b867724be017c730802d02ee1d2c3634085820e231a02fc00309c900a6001801b2172000c013802300223b5426e975100360004aef813110fa562a008c08507de2abc0018027010a008c0c48011163e5d4400d802900be08b411c85412f85017e00d821926c100a604283ef2de2008c04281890036090c02f8011000608a406583ef1bb212a4255819919e6497c491824b0506018c5198028810b13748374011804602140bc80cb0006009cba8801b005a0fbcb7897331cf22abc05b8229048600440618a33059633e408b892308cd02160018a4b005a0fbcb7897331cf254fc0c180b7124d017e0658003004e008cba88010804f006c0138243012216d42e180850006008c0bc805f0196027c03180a11a6221c411696470d12046a050c01b004e008c0bc805f019616d42e18085000a000c37386ed0212073c26e80c9070e090c050819f02d5032602f906e813f017c26e8e7880bf008c0bc801b004e090c04885b50b8602149eb856119ee078c0ab809f0d9a017c6658e6114ad017e2da85c30036009c12193d703c602440118179013e30ec2b0964f005a0fbc125805f024a263400288dd08f629aa04fc405005902462e180030046006c3778425065a18840bc85eb0122391407e4085804e006c3a282430b8616d410d809f03d9009e0018023003605e401381eb2362190c37181870121009e01180030b6a170c0bc80050036009c4248057039600b41f78aaf080a13a42b08c3b000238540ab82bb146a39d2013c023000605e4570827d005a0fbc1f583f90036008ca388aaf215e35fc86a911521e23c942028085043a44743c987e90fe60f4c2c08583004d015e0ae824e8023006ca868056800700b401180030b8e1d2c2e28179002208a4108827300360fac1f780c9031e047c06593230bd63d5c73088e90496040c5ba898d263e04ac58c86852e01032601185c50b6e05e400880030422006c0648723033a300412180eb1c2a34fc15e846f2dba12a2075c01b0022008c06482430b6e30041f7880700a639e2064c0230006171c3a585c50022084406480230b3a25ac5cf896e8193006c0d084a8816b006c12181d929d900460018023003606aa001c0230006084400085c5016a00b41f785b702f2171c10491c5051609cc9a780c90022112410f82648193041c2188abe8023097412b8199240a00440f3987109460ebc0b840b5803615a2001c0b5042203ac00140b58422171c001801b049602dc26d812f07d6084400d8003049602dc099892f09b6171411485c704e611e405a9327305206f42f440b588c254b4a9c80c88007008c0bc82290cf60844139801b0486092c6c197c3000602dc09581b70ac200b411683eb03764d84b8d8479098e2c3405a89b6825718341088273000602dc97c802d07d65c6c58c84ef161a52943158c8c8023004409542118492006c125801b045e090c029812504e60842127c0cb00ad092600082139fa200b20ecc01b048606849eb40eb8036090c26d892f20dd032e2f580cb01d50706bbf88948147190c0ec81c100fe158c10982fd0145090634d8928847b40743538e2d04b606a211dc3e90df60622102c2051efd08e60ab819d07b507de1be80b103ed08d62e6926c82070a7c99640498092) (q (ReplayFast.packedGroup 6 0xdc79285ef0452446c878857d2ce23fd201bc0bf006e020401190d5222a01fc792822905263fd4113954927c101fe060807f1cf100de0119271010208a401185ef1e4a435488a8037011208fc0728ff52b5e0254c2b93e110aa1b04c0285af223a52bc9b08a548113445486a80810bde421473c808920da56bc04a985706aa1b02044cf25006e1b3c968817b2b664cf2040c023223501febfe824480e301244d6406d833601040ca822480cf00040104065ade250d484240618da60182010c0211d1e3a547e98e4b0ad238a40328e9310823a62032ce9500420fa4747406188b60152025c1830066572a010c02100063a72010c39f00420e7c7148e4b0d4208c48d287971d465bcc3f9818907f20ffcab08e92804338a42ce8e4b2b023a3c01b8e9b0ad230dc3cb87f32de63a8cbfe8e5b2ad23a4a005c5d301620df40ef962730ca243c2cf97e3003e20c441e806500ce4a6495485550afe020c005808900420b5a005c22b04421e9400587a8804302c40b0815f0535003e4fc806d00fe012c5dc80610ace15cc56a816d13f201ac0258bb900362ef4399867b12022edca34809325a661941ca88350216008401980af016202b417d881b02f62dc40078bb1010201c424b8bb31aa612045c9820f1165003e0b68bb7009601ac5dc986501621ccca3488350f8e02b4057809325a600cc1ca814f03ae240448284d5021e082c3ad87c10f9a0c4404d8b2f0b4a35d46b5800f0e1650cc16f409b84e6029a030c16d13f201ac0258bb900362ef43998901120a026c3fc885d251642045b88bb701264b4cc3285f50792018401b80af015a168c0bd80a7021e2cb204dc16d00962ee400d8bbd0e6620dca348bb680ff2ebc0258bb904fa15bc0b689f90e7a1a2c0358b7117263d5c1ac404b809627e4036c16d00d62edc036875d02d901b639d873504fa006c5de406193f201840368bbd2b7e006c13e406d855205b2030c061004229a44e39805177a05b441b921f01a22cbc2f78901120a175c5d1825726464a345d74061804205b4059804b817e2eba010ca6913f2271c5dc804b00c2068c010809a80c3000c39f95bf1bde602413e8bbd00fe2ed2025cbb902da012c5de806109b200745b8404b97721cfc4fc89c700da2e8c02595bc80c3271c0308bbd09b24ef402580a1174500860b681a7106e487c5dc873f13f24e7c0b680b3175e2ee40b68cd501aa02740c08b2f014602641b7802081470bec00180a3061e192c01480cc81470bec7ab81a5173d012e41b921f1062201441e837902c2026c14a8bb90e7e05b44fc8cd508924b54110822b167a2ecc0a68b9315aa595c06980d1041e09f4ab7818127de012c1588baf2c9a1ef499d409b97721cfc0b689f916e202c4a09814d09f607dc41e406d976e2ee439f816d13f2271c0368b7106fa02c4404809b176a13340b19809003a051c418406d8d762edc0b68bb919aa271c00184cf04fa58cc418880501362ed426680a300da0e6c59740a3977205b44fc873f03024b4a050c099165d026e0b6934f0e0219bc5d7409984ae000c1474021938e2edc4fc816d120a24045de8111021a00845d184d926160184597800302764edc5b8402189b24c2c41988670f1220c43e7883d0e6a0de4a3f8e0902c25fd43578bfb01321b7c30987bf03ee00841104061976e27e40b68bbd013a1cd4969405b807e5dea00dc061003600fc014805a804302bc010408fa6ba2f2a03fc03f228100a60148745000600fc13982a680db13d4c0f883702da487c04e928f152d0186001803f011d00a6024834d00520184002800300920d3401f874500fe29bc0b48bb715be01b404d86f10d722f5c2688bcb093e280cb1d951b17a5026e03f8003007e1d1404d927317ad026e03f8adf00920d945d38bb702d2001453789c700060d3401f86b301364ddc050935f243e1f8447b808e81432edc0b48049069a2f040508fd720f215cc3a080e7284210244d140a18e8a48f204dc16900da207c411921f0fae4d7c410937b17824fcc5bb407f809200141b28003069a00fc36480a12ef6271c35586b900fe13340b184f325c624140b68901174601b427a8a97067620c441988370132026c3e7881d0f12487c19584b90316036494680ed0b0a0f4c05793c881430d3435888f9027d01fe09e88f9176900a603f803f0006023c18a87450de21ae405180a1000a01241a680290a8e029410b823f1cf1029617d8ebb01be271c052849f016a589caab82db02d90296052807d087e49da014c03f0006023c024834d05f600143a28c47005202dc0638485078e5dfcb8840b782521e32014c03f00061d1437886b70146028405b802d0052459205bc23b0059028e001803f18d90286001803f18da16fa03fc049069a018659c935d165d012601f80030df100fe001803f00921a6c12585690192190c324864b000a1d1403086f711da02ac03f831901723dfa024c04900c31b9400180c90391012601f800300921d1437b8061014208a412582450d262cdc3b78121252235c2050c0030e8a1bdc02480a10d2602da050c03f0192192c002856906323e32030c03f00061d1437b8649029606cc125823d22d900fe06194a9014223b401f8be5082e066c3bb403f818600fc0508691058e52a41fb403f8312030c00280a111da1adc35c86bb0c921a440cb8ca5058e) (ReplayFast.packedGroup 6 0xbe0068a04804700345ef4021801a3092003c22f004645bc003802109ba004a010d11d0b3a3c9400b911500c23e42003c02322de00b401084dd0026005c00386850702081403090ac800f008c016916f0042167400b80071e263c8c1288ed8800f008c2998569005a45f40fe879b109e1e5c3f98021050a00bc1f4800721dd00be14286d3111614240fc4021804615a4794911909ba0fa40108012804700b47f88ff51fc63fe4342852f1dd23fcc0118fef08be0fbc00986d307d23fac0178f6f1f9e00cc22d811d0a023f8443296d10fe61242017c1c7026a0dda011cff51fe63ba47f18ff90d0a14bc2268023043211b409a82071c91008e7fc8f6f0a0a4bd449c4021908243d200cc00d02f1005e00b80190026008401197e5125200b41f490f510824462011d3550c0e5bfc2b48017004639dc1328e790cbe39fc2258e828047004c2b4802327c20f1473c865f220e112c88a4023802646943cb8023219621048694023a1aa42843d183c321925ff41ff8ec52092481c023820d059a423a010c0211e51005e0098285002e4824010d5b71831005e00994570c760a1496c8021196e005c3ce97bd10ae3c7c2268056804349bc2194019805a004c8be80170086042c1f480190da653a478d8055089a420c87540198a6a45f40ff879b109e1e5c3f98e832d1e44548778f2305b22d2451b857d07aa558442381d102c6062c3c3880518e5005e009801921a61b4c73b802f002e3c5c91593630a12539c6674019807a004c29a8019074255341fa87ed04e60a147ea918b10ae4b0419780568033115c4634017889211b42318017003200f40098535074255343f6828525b2215c3948f1e8033004c29a8e7721a6433c01786d30c2218fc43587a1245601d200bc46308da112400980010452216486990cf0da633ac01a8f168027004c00b8e871fee4444000822900321124236885921ad006688d80171d0e004c888812721ca0d7c1df90d6802f3c9c009801721ae181c88f80431fee4444236911b078600b487283e9038e445c87991090032180484d4019889a32dc07a87dd0f2d005e1e2911a8027446c00b80131979005e7c980132222445c79381831fee03142bb8017101a442422f801908b600c488f4019802603147fb8577002e3a1c7c98d35040e426c49d8244802f44447c980131d0e42c40a98ff7046e446c2bb83c321ca3c9c88b805f0176060c884911f00e60452009d111000208a47c9911b1fee00e400987f10f421aa2009c0131fee15dc0f2800104523e4c09481fb29524394029911f222e3c9c82b8c4508b60abc0c18797221234d43d195b121363f1428988a48027003486b8f9322360f144498e870892114c1df9109005a4394a7193370311003600b8013043e004c0068001061e008200bc00d00260c82006c749013e004c00080130046012c2f080410e9200342148e79121a30641428e5b156a1a8400b8316801b012c2ed85dd0e3a01040098749009a2d8c1da800d003206d49d988f12f8605d417d94ab078e5182026c0130bc2013403d88a9075a02e2026c04b00260aaa025c5e10082004c3a48023018a212408c85691cb65884170801905963cf473c97072956090487081390c7101063a49628802f008c00993050616051400b8019084500de1a68070802b28240b9806915c9004e01b80130496025cb054013806e17846cc8013002a08fc2d7812526c1004e01b8097300a008c00a82fb0082004c03f918a808300dc011980500f100de01b80230082012c743804d0b2d012e02e80370096010411485ef00b201941e190db146e3fa2032ce7b146e392202ec041006e389c1e1804d1e3101462a88154809703041f4805d008202440608037004617bca938065079601dc4638c191cf2421465e97fd0102020c04285950d36080c02897e5131a2dcc369804b2e8630aa041c4ab0952112402597d51455012e13f80830afe499c92e884d10a639dc8679049245e1e8c3b4802b008e1e940f785512356012c165908f02fe0c8ca66836081034934242812d095101de07d80c080cb008c1fa405d8082092a02cc04100990146048874903810106060805d002a0bec0fd8051033604a4020806301f2024401182c900ca52a4112977b025a5a7478481db14e62d6464d80b100b262045a94065818200dc11480230bde514c8888ff10a5a111c3cd884f24d20fa4876405d802a0bec0cd80770082030401b82290046105c02e94270026462c784922b044e09b41df8fdd0a32540ca1a90e720ea54c202ec0c1082e066c03b80410452008c2f785dd2f3a2434b4e805d00ca54c4b3884ab0afe11249f0906080ef030401b8229004617bc33d812d0bbe5e74486805d056654c2020c02300ee0a4c096942701f200540cd81e5044e08fc21180412a0a4344bc884490ca65c2a020c1e50336108c02081f1063501de03b802301825e7407c8015242e066c0f2831508465034ae084a903f65bc203bc023051e0a4c2ed8077033607ecb52969f066a06143db407781821c5404881092f3a177c01b8229004617bc486805d2a6252dc159400981b6113c283850b001100de07b80230bde08a47fa8f25006e28dc88d40379fea3c9401a80370452008c2f7807701820fa48e791d510aa46948eb879b109e16ac3648087239901fe04b80bf06ea037408240378046))) (q (ReplayFast.packedGroup 6 0x4004834d17e2003a004c00f00020044006800700320564985883d0fca0024590801514961cfc5f892ed05f6550413e80490202279cb06866d29f206c40c9801b8216024a00cc0110002003400781e109f220f43f2801b0025004600084c909aa0054224800d0006003c008813f14ea29b49ef86b900b623ea008c001001a003c001800502e617a49ae834d00220f2c1ec84e1178d0026000800909aa0054006800f003202c40f085d326b261943b2859f003e20c4015852d2532110c9544019807204fa004c00d0ba600540008003001e078438f92e3226e13e41a688312532005c004813f00322f1414c40198002003c0f0800d0ba60804119815b00320074549827c803b0d3417d81bf1166023458e401985f6091a004c4f910624a6441c883d0ba64ca489b873f1932007448e92a90aaa00ac1bd8325064e07dc045800902a219fc18987cb0f49005e000800d001e078427c883125321c7c17d800702b2008c41740158002135c00b827d002a00040ea800d09f205ec003800f25c60bb41a6804903ba2494490813b2995005600081d5001a135c27c883d0fca0054942800e802b0064010800f002e09f400081d5001a135c27c883d0fca05ec0128bf11bea1e5424982ff00c60054b298ba0804b003c6fa81728043005c13e8049069a00040ea800d09ae13e441e87e5283a003a00cc01704fa00040ea800d09ae13e441e87e500320124007801b869a507200cc14900022df49bc800e802f00040ea800d09ae13e441e87e5001e50741a680210036006400b82fb0cf620c494c8003051a093448185d327f60a62011c5d3003a4f042aa4021801e006400d801700ae000433d800326ba4b9c067834d276d006e00b867b0036056cc4681648037000400684d70046006c010856d0c6a1a1a011c5650b9e567a00dc00103aa003426b84f9002e006c0bd8054804300040ea800d09ae13e400b801b11aa234433d80070042011c343402189ae18c43429047046a567a00dc0010cf620dc42e800d000e62342b894950e721a1c2e785cd0c6618c431a88af115649b200cc017000e550200bc001001a075451e400d801a003a009c00305250036017800106120034291874300620bec01e804d006a02c498e401182de066426197bd07e9000600082fb0021000600b80130001005e00b801300462b7c2b98e848027004c00b8011004605a4007874125da438c9a28bc10346069c0588b7701324fbc02c8f57174e08040c8824d17360d34382401782d201ac501401194060044009c007167100460b4800f00461d04008891f1735004600780110026015c5bb401382d2008c007838d04fa006c03581d70ba62084484921f04021f8445993390362590c9fe8f0a802305a456f963900d2019a004c5d301620df4012806e800f000c8c5800724563c2412680130066000411480192412004417d8021002e00247ee90751dd233f401d4011972e00443f68857004e004c00c92090da64b62008c0112316001c915972910e6004a013c01100324824280801924121a14938401180324824019918b000e1124008802c803300cc00c8029278a00a400c80010452194c8c58029003201946828fdd000e48acb9480130a6e3c24139846125b221cc42c87e91dd23f3c7f787f3101e0d5c07784fd001255d40134017a316001c00b40338c76462c003803324550086784918b005209ccad54017802e004a00cc019007e019434d827323163c245cb8e052b5623b4010824b0486066cb7d4021887a0a8405c4019805248244bb918b002609cc1ba804100421694369804a802f0fd42ce9453003216747ea80950b32089c98780171c9d00661ec801880670f14938402d9fba117491540099fc20a1478840078026001c016945325b200a404392090da600241f48027006611b40218601002e5ef403e8fe11fde05ec2268cec8067004c003802d07d249c4a2992d90052021c90486d3001218ec7ee845b0066117c0294033800e3f74a2992d9069a00a4940920908b6023c6084009801200b2013c3d71e3500260948273000e49c490b80511e12004c164822703f6066c1428fdd008a013c7f48d9707220c8c4008fe107d23fac96c803300260a14938852d0afa0024aa28fef1c224822003c22f000e004c3038b970c763f740a9802904963a9400685a5004d014ea96828509fd00a60148165000a26f40e8802f1406589c41e87e51c3a003a014c061000a00a403e805d1f1a06e407080530e7e4b4a02ec05f00530014038802900da191c91f812308c2191c327827d0892018400180131e463b6497c8f251e2e3c7c439852d01de1fa422c80e9101e3c5437580ab0dca3c4430c82b52bae0c1c78d805d1e2501b6038802900c2000c0028a131e463ca40398c4708be3ba47ee8f1f09520abc0368d2680e7018400183f707ea00641ff953e80e3018479040658006514a030c0050006004c143806126ba003a030cc0502d1017e01484aa80bb3c248f38aed11820c6a02cd3230031015e7ab80188043008401cc00502e50086002805700ba00e401080930216016202ec0570e7e024c085800f00b34d741a6819880af00145f1405595aa0bb451d400d801a2b82029c00d19b5013600680fe809700347eb4047801a3f02020c00d122d00f600691b2807300349744035801a2de2018c00d0281) (q (ReplayFast.packedGroup 2 0x4447188e700024f7c9ae800b2c1a0d34590866d240a53e2002c00d000e05644f380010e7e006c000800713ce05642f88011002e2c8438f960d0cda0beca7c81b117e200dc0028101069a064a008c001000e20bc2914009801a001c000801100320564985883d0fca002424a800e8013001c00c81590022) (ReplayFast.packedGroup 1 0x834d0026000a000c00f26ba0002001c00f0012001c59980030be2001400580f317e5002e00080a9001a001c0ac85f113ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36633 : (runProg 6 (evenMask 217) (s36633,get4 s36633 0) p36633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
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
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h40 h44 h70 h76 h82 h88 h90 h96 h100 h102 h110 h112 h116
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36633 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,(R (R Z7233 u44 44) u82 82),(R u1 Z4 1)⟩,⟨Z917,(R (R (R Z4974 u26 26) u76 76) u90 90),Z917,Z917⟩,⟨Z2006,(R (R Z5659 u96 96) u112 112),Z2006,Z2006⟩,⟨(R Z2906 u116 116),(R (R Z6643 u40 40) u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u1 Z195 1),Z3877,Z7459,(R u1 Z195 1)⟩,⟨Z1093,(R Z5134 u112 112),Z1093,Z1093⟩,⟨(R Z2212 u44 44),Z5996,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3082,(R (R (R Z6801 u24 24) u44 44) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4377 u26 26) u90 90) u96 96),(R (R (R Z7551 u24 24) u40 40) u88 88),(R u65 Z447 65)⟩,⟨Z1401,(R Z5266 u96 96),Z1401,Z1401⟩,⟨(R u49 Z2511 49),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3234 63),(R (R (R Z6918 u24 24) u70 70) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z688,(R Z4780 u112 112),(R Z7705 u40 40),Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5457 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2712 49),(R (R (R Z6390 u24 24) u88 88) u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3432,(R (R Z7084 u24 24) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,(R (R Z7258 u40 40) u82 82),(R u65 Z29 65)⟩,⟨Z965,(R (R Z5011 u76 76) u96 96),Z965,Z965⟩,⟨Z2083,(R (R Z5749 u96 96) u112 112),Z2083,Z2083⟩,⟨(R u113 Z2947 113),(R Z6713 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z269 u38 38),Z4018,(R (R Z7502 u24 24) u88 88),(R Z269 u38 38)⟩,⟨Z1168,Z5178,Z1168,Z1168⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z6040 u70 70),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R Z3119 u116 116),Z6830,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z492,(R (R Z4417 u26 26) u90 90),Z7572,Z492⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5313 u26 26) u90 90),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2534 113),(R (R Z6215 u44 44) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3256 127),(R (R (R (R Z6954 u24 24) u44 44) u70 70) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4823 u26 26) u90 90),Z7740,(R u15 Z730 15)⟩,⟨(R Z1737 u38 38),(R (R Z5520 u26 26) u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2757,(R Z6468 u40 40),Z2757,Z2757⟩,⟨Z3496,Z7117,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3769,(R (R Z7288 u82 82) u110 110),(R u65 Z65 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5068,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2131,Z5846,Z2131,Z2131⟩,⟨(R Z2991 u26 26),(R Z6745 u116 116),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z335 79),Z4142,(R (R (R Z7518 u24 24) u88 88) u110 110),(R u79 Z335 79)⟩,⟨(R Z1282 u90 90),Z5206,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2342 u110 110),(R Z6080 u70 70),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3164 127),Z6857,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4527 u96 96),Z7651,(R u79 Z550 79)⟩,⟨Z1493,(R Z5341 u96 96),Z1493,Z1493⟩,⟨(R u113 Z2572 113),(R Z6280 u110 110),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3273 63),(R Z6992 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4910 u76 76) u96 96),(R Z7792 u110 110),(R u79 Z751 79)⟩,⟨(R u36 Z1822 36),(R (R (R Z5562 u26 26) u90 90) u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u102 Z2795 102),Z6547,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3560,(R (R Z7164 u44 44) u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z139,Z3831,(R (R Z7401 u24 24) u88 88),Z139⟩,⟨Z1063,Z5095,Z1063,Z1063⟩,⟨Z2165,Z5890,Z2165,Z2165⟩,⟨(R u63 Z3031 63),(R (R Z6765 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4256,(R (R (R Z7535 u24 24) u88 88) u110 110),(R (R Z400 u70 70) u88 88)⟩,⟨Z1369,(R (R Z5232 u26 26) u90 90),Z1369,Z1369⟩,⟨(R Z2372 u38 38),Z6132,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3201,(R Z6895 u70 70),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z621 15),(R Z4714 u112 112),(R Z7680 u44 44),(R u15 Z621 15)⟩,⟨Z1520,(R Z5399 u112 112),Z1520,Z1520⟩,⟨(R u113 Z2636 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3328,(R (R (R Z7028 u44 44) u70 70) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z768 15),(R Z4935 u76 76),(R (R (R Z7824 u40 40) u44 44) u116 116),(R u15 Z768 15)⟩,⟨(R u102 Z1906 102),(R (R (R Z5582 u26 26) u90 90) u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2841 127),Z6600,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3617,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3684,(R Z7239 u82 82),(R u1 Z15 1)⟩,⟨Z937,(R (R (R Z4978 u26 26) u76 76) u90 90),Z937,Z937⟩,⟨Z2013,(R Z5704 u112 112),Z2013,Z2013⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6660 u110 110),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u1 Z211 1),Z3881,(R (R Z7483 u110 110) u116 116),(R u1 Z211 1)⟩,⟨Z1111,(R Z5141 u96 96),Z1111,Z1111⟩,⟨Z2219,(R Z6004 u40 40),Z2219,Z2219⟩,⟨(R Z3094 u44 44),(R (R Z6805 u24 24) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z455,(R (R Z4392 u26 26) u90 90),(R (R Z7555 u24 24) u88 88),Z455⟩,⟨Z1411,(R Z5294 u112 112),Z1411,Z1411⟩,⟨(R u49 Z2518 49),(R Z6188 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3239 63),(R (R Z6939 u40 40) u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z693,Z4786,(R (R Z7714 u40 40) u110 110),Z693⟩,⟨Z1629,(R Z5484 u112 112),Z1629,Z1629⟩,⟨(R u113 Z2727 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3452,(R (R (R Z7088 u24 24) u40 40) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3746,(R (R Z7265 u40 40) u82 82),Z35⟩,⟨Z970,(R Z5039 u76 76),Z970,Z970⟩,⟨Z2105,(R Z5819 u112 112),Z2105,Z2105⟩,⟨(R u113 Z2956 113),(R Z6719 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4060 u76 76),(R (R Z7506 u24 24) u88 88),(R Z273 u38 38)⟩,⟨(R Z1177 u88 88),Z5185,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z6048 u24 24) u70 70) u88 88),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R Z3123 u116 116),(R Z6836 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4426 u96 96),Z7577,(R (R Z508 u76 76) u90 90)⟩,⟨Z1468,Z5326,Z1468,Z1468⟩,⟨(R u113 Z2538 113),(R (R Z6223 u82 82) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3260 127),(R (R (R Z6958 u24 24) u70 70) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4855 u96 96) u112 112),(R (R Z7759 u44 44) u110 110),(R u15 Z737 15)⟩,⟨(R u36 Z1770 36),(R (R Z5529 u26 26) u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2776 u38 38),Z6488,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3505,(R Z7132 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,(R (R Z7310 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5072,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2136,Z5852,Z2136,Z2136⟩,⟨Z3002,(R (R (R Z6750 u24 24) u82 82) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z344 79),Z4170,(R (R Z7522 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1287,(R Z5211 u96 96),Z1287,Z1287⟩,⟨Z2349,(R (R Z6091 u70 70) u116 116),Z2349,Z2349⟩,⟨Z3177,(R (R Z6866 u40 40) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z557 79),(R Z4548 u96 96),Z7658,(R u79 Z557 79)⟩,⟨Z1497,(R Z5359 u112 112),Z1497,Z1497⟩,⟨Z2594,(R (R Z6294 u24 24) u88 88),Z2594,Z2594⟩,⟨(R u127 Z3295 127),(R (R Z7006 u70 70) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4919 u76 76),(R Z7804 u110 110),(R u79 Z755 79)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R Z5567 u26 26) u90 90),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨Z2801,(R Z6555 u110 110),Z2801,Z2801⟩,⟨Z3579,(R Z7170 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z158,Z3848,(R (R (R Z7406 u24 24) u44 44) u88 88),Z158⟩,⟨Z1070,(R (R (R Z5104 u26 26) u90 90) u96 96),Z1070,Z1070⟩,⟨Z2172,(R Z5955 u70 70),Z2172,Z2172⟩,⟨(R u127 Z3049 127),Z6783,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4266,(R (R (R Z7539 u24 24) u40 40) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1376,Z5240,Z1376,Z1376⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6143 u40 40),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3214,(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z645 79),(R Z4744 u76 76),(R Z7686 u116 116),(R u79 Z645 79)⟩,⟨Z1546,Z5411,Z1546,Z1546⟩,⟨(R u36 Z2655 36),(R (R Z6371 u24 24) u88 88),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3378,(R (R Z7033 u70 70) u110 110),Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4939 u76 76),(R (R (R Z7843 u44 44) u110 110) u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1951 102),(R (R Z5586 u26 26) u90 90),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z2850 127),(R Z6611 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3632,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3701,(R (R Z7245 u82 82) u116 116),(R u65 Z21 65)⟩,⟨Z949,(R Z4988 u76 76),Z949,Z949⟩,⟨Z2027,(R Z5737 u96 96),Z2027,Z2027⟩,⟨(R u49 Z2920 49),(R (R Z6676 u44 44) u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3886,(R (R (R Z7494 u24 24) u40 40) u88 88),(R u65 Z237 65)⟩,⟨(R (R Z1126 u70 70) u88 88),(R Z5147 u96 96),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2229,Z6023,Z2229,Z2229⟩,⟨Z3100,Z6820,Z3100,Z3100⟩⟩,⟨⟨Z470,(R (R (R Z4406 u26 26) u90 90) u112 112),(R (R (R Z7559 u24 24) u44 44) u88 88),Z470⟩,⟨(R Z1416 u26 26),Z5305,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u113 Z2526 113),(R Z6196 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3248 127),(R (R (R Z6946 u24 24) u70 70) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z709,(R Z4795 u112 112),(R (R Z7723 u44 44) u110 110),Z709⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5509 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2738 113),Z6412,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3460,(R (R (R Z7092 u24 24) u88 88) u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R (R (R Z7275 u40 40) u82 82) u116 116),(R u1 Z39 1)⟩,⟨Z978,(R Z5050 u76 76),Z978,Z978⟩,⟨Z2112,(R Z5833 u112 112),Z2112,Z2112⟩,⟨Z2968,(R (R Z6728 u70 70) u116 116),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4068 u26 26) u76 76) u90 90),(R (R Z7510 u24 24) u88 88),(R u15 Z308 15)⟩,⟨Z1235,Z5191,Z1235,Z1235⟩,⟨Z2301,(R Z6059 u70 70),Z2301,Z2301⟩,⟨(R u63 Z3137 63),(R Z6843 u44 44),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z512,Z4464,(R Z7640 u116 116),Z512⟩,⟨Z1479,(R (R Z5332 u26 26) u90 90),Z1479,Z1479⟩,⟨(R u49 Z2544 49),Z6248,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3265 63),(R (R Z6977 u44 44) u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4890 u112 112),(R (R Z7763 u110 110) u116 116),(R u79 Z743 79)⟩,⟨Z1809,(R (R (R Z5535 u26 26) u90 90) u96 96),Z1809,Z1809⟩,⟨Z2781,Z6503,Z2781,Z2781⟩,⟨Z3524,Z7143,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3814,(R (R (R Z7315 u24 24) u44 44) u88 88),(R u65 Z116 65)⟩,⟨Z1038,Z5081,Z1038,Z1038⟩,⟨Z2144,(R Z5859 u112 112),Z2144,Z2144⟩,⟨(R Z3013 u90 90),(R Z6756 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4197 u26 26) u90 90),(R (R (R Z7526 u24 24) u44 44) u88 88),(R Z374 u24 24)⟩,⟨Z1349,(R (R Z5222 u26 26) u90 90),Z1349,Z1349⟩,⟨Z2355,(R Z6100 u70 70),Z2355,Z2355⟩,⟨Z3189,(R Z6879 u110 110),Z3189,Z3189⟩⟩,⟨⟨Z573,Z4654,Z7666,Z573⟩,⟨Z1503,(R Z5367 u96 96),Z1503,Z1503⟩,⟨(R u49 Z2598 49),Z6312,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3319,(R Z7015 u70 70),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4923 u26 26) u76 76) u90 90),(R Z7813 u110 110),(R u15 Z760 15)⟩,⟨(R Z1893 u38 38),(R (R Z5571 u26 26) u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2814 63),Z6568,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3591,(R (R Z7185 u82 82) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z173,Z3860,(R (R Z7410 u24 24) u88 88),Z173⟩,⟨Z1075,(R (R Z5112 u26 26) u90 90),Z1075,Z1075⟩,⟨Z2182,(R Z5964 u82 82),Z2182,Z2182⟩,⟨(R u127 Z3057 127),(R (R Z6793 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4292,(R (R (R Z7543 u24 24) u88 88) u116 116),(R u1 Z421 1)⟩,⟨Z1388,(R Z5247 u96 96),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6155 u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3224 u110 110),(R (R Z6908 u70 70) u82 82),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z656 79),Z4752,(R Z7693 u110 110),(R u79 Z656 79)⟩,⟨(R Z1550 u96 96),(R (R (R Z5420 u26 26) u90 90) u96 96),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2665,(R (R Z6378 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3394,(R Z7044 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4951 u76 76),(R (R Z7849 u110 110) u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u110 110),(R Z5606 u96 96),(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110)⟩,⟨Z2860,(R Z6619 u116 116),Z2860,Z2860⟩,⟨Z3641,(R (R (R (R Z7210 u24 24) u44 44) u82 82) u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R (R Z7253 u82 82) u110 110),(R u65 Z25 65)⟩,⟨Z953,(R (R Z5006 u76 76) u96 96),Z953,Z953⟩,⟨(R u102 Z2060 102),(R Z5744 u96 96),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u49 Z2932 49),(R (R Z6691 u110 110) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z249,(R (R Z3994 u26 26) u90 90),(R (R (R Z7498 u24 24) u88 88) u116 116),Z249⟩,⟨(R Z1151 u24 24),(R Z5174 u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2238,(R Z6032 u70 70),Z2238,Z2238⟩,⟨Z3110,(R Z6825 u110 110),Z3110,Z3110⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4413 u26 26) u90 90),(R (R (R Z7563 u24 24) u88 88) u110 110),(R Z482 u26 26)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5309 u112 112),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u113 Z2530 113),(R Z6204 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3252 127),(R (R (R Z6950 u24 24) u70 70) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R (R (R Z4815 u26 26) u90 90) u96 96),(R Z7734 u40 40),(R (R Z722 u70 70) u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5516 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2745 113),(R Z6432 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3489,Z7108,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,(R (R (R Z7283 u44 44) u82 82) u110 110),(R u1 Z43 1)⟩,⟨Z985,Z5057,Z985,Z985⟩,⟨Z2121,(R Z5839 u112 112),Z2121,Z2121⟩,⟨(R Z2987 u26 26),Z6738,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4112 u76 76),(R (R Z7514 u24 24) u88 88),(R u15 Z320 15)⟩,⟨Z1273,(R Z5197 u96 96),Z1273,Z1273⟩,⟨Z2319,(R Z6071 u70 70),Z2319,Z2319⟩,⟨(R u127 Z3153 127),(R Z6849 u40 40),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4494,(R Z7647 u44 44),(R u15 Z519 15)⟩,⟨Z1483,(R (R (R Z5336 u26 26) u90 90) u112 112),Z1483,Z1483⟩,⟨(R u49 Z2548 49),Z6264,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3269 63),(R Z6981 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4904 u76 76),(R (R Z7779 u40 40) u116 116),(R u79 Z747 79)⟩,⟨(R Z1814 u100 100),(R (R (R Z5539 u26 26) u90 90) u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2790,Z6536,Z2790,Z2790⟩,⟨Z3542,(R (R Z7154 u40 40) u110 110),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R Z7340 u116 116),(R u65 Z127 65)⟩,⟨Z1052,Z5086,Z1052,Z1052⟩,⟨Z2154,(R Z5865 u112 112),Z2154,Z2154⟩,⟨(R Z3017 u90 90),(R (R Z6760 u82 82) u110 110),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4210 u96 96),(R (R Z7530 u24 24) u88 88),(R (R Z378 u24 24) u40 40)⟩,⟨Z1361,(R (R Z5228 u26 26) u90 90),Z1361,Z1361⟩,⟨Z2364,(R (R Z6115 u24 24) u88 88),Z2364,Z2364⟩,⟨Z3197,(R (R (R Z6887 u24 24) u70 70) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R Z590 u44 44),(R Z4678 u112 112),Z7676,(R Z590 u44 44)⟩,⟨Z1510,(R Z5372 u96 96),Z1510,Z1510⟩,⟨(R u113 Z2632 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3324,(R (R Z7020 u40 40) u70 70),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z764 15),(R Z4930 u76 76),(R (R Z7818 u40 40) u44 44),(R u15 Z764 15)⟩,⟨(R u102 Z1899 102),(R (R Z5578 u26 26) u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2826 63),Z6580,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3613,(R Z7194 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3866,Z7444,(R (R Z191 u76 76) u100 100)⟩,⟨Z1083,Z5122,Z1083,Z1083⟩,⟨Z2186,Z5980,Z2186,Z2186⟩,⟨Z3068,(R (R Z6797 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4316 u26 26) u90 90),(R (R (R (R Z7547 u24 24) u40 40) u44 44) u88 88),(R u65 Z437 65)⟩,⟨Z1393,(R Z5261 u96 96),Z1393,Z1393⟩,⟨(R Z2478 u40 40),Z6168,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3228 u110 110),(R (R (R Z6912 u44 44) u70 70) u82 82),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4770 u26 26) u90 90),(R Z7700 u44 44),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5428 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2700,(R (R (R Z6386 u24 24) u88 88) u110 110),Z2700,Z2700⟩,⟨Z3412,(R (R Z7068 u24 24) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R Z886 u26 26),(R (R (R (R Z4968 u26 26) u76 76) u90 90) u96 96),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1977,(R Z5643 u112 112),Z1977,Z1977⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6631 u40 40),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3656,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R (R Z7234 u82 82) u110 110),(R u1 Z5 1)⟩,⟨Z922,(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),Z922,Z922⟩,⟨Z2007,(R Z5660 u96 96),Z2007,Z2007⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6647 u40 40),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u1 Z200 1),Z3878,(R (R Z7470 u40 40) u110 110),(R u1 Z200 1)⟩,⟨Z1094,Z5135,Z1094,Z1094⟩,⟨(R Z2214 u44 44),Z5999,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3084,(R (R (R Z6802 u24 24) u88 88) u110 110),Z3084,Z3084⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4378 u26 26) u90 90) u96 96),(R (R (R Z7552 u24 24) u44 44) u88 88),(R u65 Z449 65)⟩,⟨Z1402,(R Z5267 u96 96),Z1402,Z1402⟩,⟨(R u49 Z2514 49),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3235 63),(R (R (R Z6932 u24 24) u70 70) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z689,Z4782,(R Z7707 u44 44),Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5461 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2717 49),(R (R (R Z6392 u24 24) u88 88) u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3434,(R (R Z7085 u24 24) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R (R Z7260 u44 44) u82 82),(R u65 Z30 65)⟩,⟨Z966,(R (R Z5032 u76 76) u112 112),Z966,Z966⟩,⟨Z2095,(R Z5750 u96 96),Z2095,Z2095⟩,⟨(R u113 Z2952 113),(R (R Z6714 u70 70) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4030,(R (R Z7503 u24 24) u88 88),(R Z270 u38 38)⟩,⟨Z1171,(R Z5179 u112 112),Z1171,Z1171⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6043 u70 70),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3120,(R Z6832 u40 40),Z3120,Z3120⟩⟩,⟨⟨Z503,(R (R Z4418 u26 26) u90 90),(R Z7574 u110 110),Z503⟩,⟨Z1447,(R Z5316 u96 96),Z1447,Z1447⟩,⟨(R u113 Z2535 113),(R (R Z6216 u44 44) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3257 127),(R (R (R (R Z6955 u24 24) u70 70) u88 88) u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4824 u26 26) u90 90),(R (R Z7749 u40 40) u44 44),(R u15 Z732 15)⟩,⟨(R u102 Z1755 102),(R (R (R Z5521 u26 26) u90 90) u96 96),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2764,Z6472,Z2764,Z2764⟩,⟨Z3498,(R Z7121 u40 40),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3771,(R (R Z7289 u82 82) u110 110),(R u65 Z70 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5069 u112 112),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2133,(R Z5847 u112 112),Z2133,Z2133⟩,⟨Z2992,Z6746,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z340 79),(R Z4146 u96 96),(R (R (R Z7519 u24 24) u88 88) u116 116),(R u79 Z340 79)⟩,⟨(R Z1283 u90 90),Z5207,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2343 u110 110),(R (R Z6083 u44 44) u70 70),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3165 127),(R Z6859 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4530 u96 96),(R Z7653 u40 40),(R u79 Z551 79)⟩,⟨Z1494,(R Z5348 u112 112),Z1494,Z1494⟩,⟨(R u113 Z2573 113),(R Z6284 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3274 63),(R (R Z6996 u44 44) u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4914 u76 76),(R Z7794 u116 116),(R u79 Z752 79)⟩,⟨(R u36 Z1828 36),(R (R Z5563 u26 26) u90 90),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u102 Z2796 102),Z6548,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3561,(R Z7165 u44 44),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z141,Z3832,(R (R Z7402 u24 24) u88 88),Z141⟩,⟨Z1064,(R Z5098 u112 112),Z1064,Z1064⟩,⟨Z2166,Z5902,Z2166,Z2166⟩,⟨(R u63 Z3036 63),Z6767,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z401 u70 70),(R (R Z4257 u26 26) u90 90),(R (R (R Z7536 u24 24) u88 88) u116 116),(R Z401 u70 70)⟩,⟨Z1370,(R (R Z5233 u26 26) u90 90),Z1370,Z1370⟩,⟨(R Z2373 u38 38),Z6136,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3208,(R (R Z6896 u44 44) u70 70),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z622 15),(R Z4718 u112 112),(R Z7683 u110 110),(R u15 Z622 15)⟩,⟨Z1534,Z5402,Z1534,Z1534⟩,⟨(R Z2645 u116 116),(R (R Z6366 u24 24) u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3372,(R (R Z7029 u44 44) u70 70),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z786 79),(R Z4936 u76 76),(R (R Z7829 u40 40) u110 110),(R u79 Z786 79)⟩,⟨(R u102 Z1907 102),(R (R (R Z5583 u26 26) u90 90) u112 112),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2846 127),(R Z6603 u40 40),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3618,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R (R Z7241 u40 40) u82 82),(R u1 Z18 1)⟩,⟨Z940,(R (R Z4980 u76 76) u96 96),Z940,Z940⟩,⟨Z2015,(R Z5729 u96 96),Z2015,Z2015⟩,⟨(R (R Z2911 u88 88) u116 116),Z6667,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R u1 Z213 1),Z3882,(R (R Z7489 u24 24) u88 88),(R u1 Z213 1)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z5143 u96 96),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2223,Z6008,Z2223,Z2223⟩,⟨(R Z3095 u44 44),(R Z6811 u40 40),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z459,(R (R Z4400 u26 26) u90 90),(R (R Z7556 u24 24) u88 88),Z459⟩,⟨Z1412,Z5295,Z1412,Z1412⟩,⟨(R u49 Z2522 49),(R Z6190 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3241 63),(R (R Z6941 u44 44) u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z694,(R Z4788 u96 96),(R (R Z7715 u40 40) u116 116),Z694⟩,⟨(R Z1630 u24 24),Z5486,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2731 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3455,(R (R Z7089 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3747,(R (R Z7272 u40 40) u82 82),(R u1 Z36 1)⟩,⟨Z972,(R Z5041 u76 76),Z972,Z972⟩,⟨Z2107,Z5822,Z2107,Z2107⟩,⟨(R u113 Z2958 113),(R Z6721 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z300,(R (R (R Z4065 u26 26) u76 76) u90 90),(R (R (R Z7507 u24 24) u44 44) u88 88),Z300⟩,⟨(R Z1179 u88 88),Z5186,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6051 u70 70),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3124,Z6837,Z3124,Z3124⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4428 u96 96),Z7633,(R (R Z509 u76 76) u90 90)⟩,⟨Z1470,(R (R Z5327 u26 26) u90 90),Z1470,Z1470⟩,⟨(R u113 Z2540 113),(R Z6232 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3261 127),(R Z6971 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4884,(R (R Z7760 u44 44) u116 116),(R u15 Z739 15)⟩,⟨Z1783,(R (R Z5530 u26 26) u90 90),Z1783,Z1783⟩,⟨(R Z2777 u38 38),Z6492,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3506,(R Z7134 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3808,(R (R Z7311 u24 24) u88 88),(R u1 Z100 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R Z5074 u26 26) u90 90),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2141,(R Z5853 u112 112),Z2141,Z2141⟩,⟨Z3003,(R Z6752 u82 82),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z346 79),(R Z4174 u112 112),(R (R Z7523 u24 24) u88 88),(R u79 Z346 79)⟩,⟨Z1341,Z5216,Z1341,Z1341⟩,⟨Z2351,(R (R Z6092 u70 70) u116 116),Z2351,Z2351⟩,⟨Z3182,(R (R Z6874 u44 44) u110 110),Z3182,Z3182⟩⟩,⟨⟨(R Z562 u76 76),(R Z4550 u96 96),(R Z7662 u44 44),(R Z562 u76 76)⟩,⟨Z1499,Z5360,Z1499,Z1499⟩,⟨(R u49 Z2595 49),(R (R Z6295 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z7007 u70 70),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4920 u76 76),Z7807,(R u79 Z757 79)⟩,⟨Z1871,(R (R (R Z5568 u26 26) u90 90) u112 112),Z1871,Z1871⟩,⟨Z2806,(R Z6558 u116 116),Z2806,Z2806⟩,⟨Z3581,(R Z7171 u116 116),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3849,(R (R (R Z7407 u24 24) u88 88) u110 110),(R u36 Z159 36)⟩,⟨Z1071,(R (R Z5108 u26 26) u90 90),Z1071,Z1071⟩,⟨Z2176,(R Z5956 u70 70),Z2176,Z2176⟩,⟨(R u127 Z3050 127),Z6784,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z406,(R Z4270 u96 96),(R (R Z7540 u24 24) u88 88),Z406⟩,⟨Z1381,(R Z5243 u112 112),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6144 u40 40),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3216,(R (R Z6905 u70 70) u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4747 u76 76) u112 112),Z7688,(R u79 Z646 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5412 u112 112),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u36 Z2657 36),(R (R (R Z6374 u24 24) u40 40) u88 88),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3380,(R (R Z7034 u70 70) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4941 u76 76) u96 96),(R (R Z7844 u44 44) u110 110),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1953 102),(R Z5601 u96 96),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u127 Z2852 127),(R Z6612 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3635,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3703,(R Z7248 u82 82),(R u65 Z22 65)⟩,⟨Z950,(R Z4989 u76 76),Z950,Z950⟩,⟨Z2028,(R (R Z5739 u96 96) u112 112),Z2028,Z2028⟩,⟨(R u49 Z2921 49),(R Z6683 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3907,(R (R Z7495 u24 24) u88 88),(R u65 Z238 65)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),Z5167,(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2230,Z6024,Z2230,Z2230⟩,⟨Z3101,Z6821,Z3101,Z3101⟩⟩,⟨⟨Z472,(R (R (R Z4408 u26 26) u90 90) u112 112),(R (R (R Z7560 u24 24) u44 44) u88 88),Z472⟩,⟨(R Z1418 u26 26),Z5306,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2527 113),(R Z6199 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3249 127),(R (R (R Z6947 u24 24) u70 70) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z718 u70 70),Z4797,(R (R Z7724 u44 44) u116 116),(R Z718 u70 70)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5510 u26 26) u90 90) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),Z6416,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3465,(R (R Z7093 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R (R Z7276 u40 40) u82 82),(R u1 Z40 1)⟩,⟨Z979,(R (R Z5052 u76 76) u112 112),Z979,Z979⟩,⟨Z2113,(R Z5834 u112 112),Z2113,Z2113⟩,⟨Z2977,(R Z6729 u70 70),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z309 15),(R Z4072 u76 76),(R (R Z7511 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1254,Z5193,Z1254,Z1254⟩,⟨Z2303,(R Z6063 u70 70),Z2303,Z2303⟩,⟨(R u63 Z3140 63),(R Z6844 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4470 u96 96),Z7642,(R u15 Z513 15)⟩,⟨Z1480,(R (R Z5333 u26 26) u90 90),Z1480,Z1480⟩,⟨(R u49 Z2545 49),Z6256,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3266 63),(R (R Z6978 u70 70) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4894 u112 112),(R Z7766 u116 116),(R u79 Z744 79)⟩,⟨Z1811,(R (R (R Z5536 u26 26) u90 90) u96 96),Z1811,Z1811⟩,⟨(R u102 Z2782 102),Z6504,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3525,(R Z7145 u40 40),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R (R (R Z7316 u24 24) u88 88) u110 110),(R u65 Z117 65)⟩,⟨Z1046,Z5083,Z1046,Z1046⟩,⟨Z2145,Z5860,Z2145,Z2145⟩,⟨(R Z3014 u90 90),(R (R Z6757 u40 40) u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4198 u26 26) u90 90),(R (R (R Z7527 u24 24) u88 88) u110 110),(R Z375 u40 40)⟩,⟨Z1350,(R (R Z5223 u26 26) u90 90),Z1350,Z1350⟩,⟨Z2358,(R Z6103 u82 82),Z2358,Z2358⟩,⟨Z3194,(R Z6881 u116 116),Z3194,Z3194⟩⟩,⟨⟨Z579,(R Z4657 u112 112),(R (R Z7668 u40 40) u44 44),Z579⟩,⟨Z1504,(R (R Z5369 u96 96) u112 112),Z1504,Z1504⟩,⟨(R u49 Z2608 49),Z6348,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3320,(R (R Z7016 u40 40) u70 70),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z761 15),(R Z4924 u76 76),(R Z7814 u110 110),(R u15 Z761 15)⟩,⟨(R Z1894 u38 38),(R (R (R Z5573 u26 26) u90 90) u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2815 63),Z6571,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3593,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z179,Z3861,(R Z7430 u110 110),Z179⟩,⟨Z1076,(R (R Z5113 u26 26) u90 90),Z1076,Z1076⟩,⟨(R Z2183 u110 110),Z5968,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u127 Z3061 127),(R (R Z6794 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4294,(R (R Z7544 u24 24) u88 88),(R u1 Z424 1)⟩,⟨Z1389,Z5255,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6156 u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3225,(R (R Z6909 u70 70) u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4754 u26 26) u90 90),(R Z7694 u116 116),(R u79 Z657 79)⟩,⟨(R Z1551 u90 90),(R (R Z5424 u26 26) u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u36 Z2666 36),(R (R Z6380 u24 24) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3395,(R (R Z7046 u40 40) u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4952 u26 26) u76 76) u90 90),(R (R Z7850 u110 110) u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u110 110),(R Z5607 u96 96),(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R u102 (R Z1974 u70 70) 102) u110 110)⟩,⟨(R Z2880 u40 40),Z6623,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3642,(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R (R Z7254 u82 82) u116 116),(R u65 Z26 65)⟩,⟨Z960,(R (R (R Z5008 u76 76) u96 96) u112 112),Z960,Z960⟩,⟨Z2066,(R Z5746 u96 96),Z2066,Z2066⟩,⟨(R u113 Z2940 113),(R Z6695 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z258,(R (R Z3996 u26 26) u90 90),(R (R Z7499 u24 24) u88 88),Z258⟩,⟨(R Z1153 u24 24),Z5175,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2240,(R (R Z6034 u70 70) u82 82),Z2240,Z2240⟩,⟨Z3113,(R Z6826 u116 116),Z3113,Z3113⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4414 u26 26) u90 90),(R (R (R Z7564 u24 24) u88 88) u116 116),(R Z483 u26 26)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5310,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2531 113),(R (R Z6207 u40 40) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3253 127),(R (R (R Z6951 u24 24) u70 70) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R (R Z4819 u26 26) u90 90),(R Z7736 u44 44),(R (R Z723 u70 70) u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5517 u26 26) u90 90) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2750,Z6448,Z2750,Z2750⟩,⟨Z3491,Z7110,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R (R (R Z7284 u44 44) u82 82) u116 116),(R u1 Z44 1)⟩,⟨Z986,(R (R Z5059 u26 26) u90 90),Z986,Z986⟩,⟨Z2122,(R Z5843 u112 112),Z2122,Z2122⟩,⟨(R Z2988 u26 26),Z6739,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4116 u76 76),(R (R (R Z7515 u24 24) u40 40) u88 88),(R u79 Z328 79)⟩,⟨Z1274,Z5201,Z1274,Z1274⟩,⟨Z2338,(R (R Z6075 u40 40) u70 70),Z2338,Z2338⟩,⟨(R u127 Z3154 127),(R Z6851 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4498 u112 112),(R Z7648 u110 110),(R u15 Z524 15)⟩,⟨Z1490,(R (R Z5337 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u49 Z2549 49),(R Z6268 u40 40),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3270 63),(R (R Z6985 u40 40) u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4905 u76 76),(R (R Z7787 u44 44) u110 110),(R u79 Z748 79)⟩,⟨(R Z1815 u100 100),(R (R (R Z5540 u26 26) u90 90) u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2791 102),Z6539,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3543,(R (R Z7155 u40 40) u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,(R (R Z7398 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1053,Z5087,Z1053,Z1053⟩,⟨Z2155,Z5867,Z2155,Z2155⟩,⟨Z3018,(R (R Z6761 u82 82) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4238 u112 112),(R (R Z7531 u24 24) u88 88),(R (R Z379 u24 24) u40 40)⟩,⟨Z1362,(R (R Z5229 u26 26) u90 90),Z1362,Z1362⟩,⟨Z2367,(R (R Z6116 u24 24) u88 88),Z2367,Z2367⟩,⟨Z3198,(R Z6889 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R Z591 u44 44),(R Z4694 u112 112),Z7677,(R Z591 u44 44)⟩,⟨Z1514,(R Z5393 u112 112),Z1514,Z1514⟩,⟨(R u113 Z2633 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3325,(R (R Z7023 u70 70) u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z765 15),(R Z4932 u76 76),(R (R Z7819 u40 40) u110 110),(R u15 Z765 15)⟩,⟨(R u102 Z1900 102),(R (R Z5579 u26 26) u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2834 127),(R Z6584 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3614,(R (R Z7195 u40 40) u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3868,(R Z7448 u44 44),(R (R Z192 u76 76) u100 100)⟩,⟨Z1084,Z5125,Z1084,Z1084⟩,⟨(R Z2187 u110 110),Z5988,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3071,(R (R Z6798 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4370 u26 26) u90 90),(R (R (R (R Z7548 u24 24) u40 40) u88 88) u110 110),(R u65 Z440 65)⟩,⟨Z1394,(R Z5263 u96 96),Z1394,Z1394⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6172 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R Z3229 u110 110),(R (R (R Z6913 u70 70) u82 82) u110 110),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z671,Z4772,(R Z7701 u110 110),Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5429 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2701 49),(R (R (R Z6387 u24 24) u88 88) u110 110),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3417,Z7070,Z3417,Z3417⟩⟩,⟨⟨Z887,(R (R (R Z4971 u26 26) u76 76) u90 90),Z887,Z887⟩,⟨(R Z2001 u40 40),(R Z5648 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6635 u40 40) u44 44),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3661,(R Z7227 u82 82),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3680,(R (R Z7235 u82 82) u116 116),(R u1 Z9 1)⟩,⟨Z934,(R (R (R Z4976 u26 26) u76 76) u90 90),Z934,Z934⟩,⟨Z2009,(R Z5662 u96 96),Z2009,Z2009⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z6656 u44 44),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R u1 Z201 1),Z3879,(R Z7472 u40 40),(R u1 Z201 1)⟩,⟨Z1095,Z5137,Z1095,Z1095⟩,⟨Z2217,Z6000,Z2217,Z2217⟩,⟨Z3086,(R (R (R Z6803 u24 24) u88 88) u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4379 u26 26) u90 90) u96 96),(R (R (R Z7553 u24 24) u88 88) u110 110),(R u65 Z450 65)⟩,⟨Z1403,(R Z5288 u112 112),Z1403,Z1403⟩,⟨(R u49 Z2515 49),(R Z6184 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3237 63),(R Z6935 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z690,Z4783,(R Z7712 u40 40),Z690⟩,⟨(R Z1627 u24 24),(R Z5462 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2719 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3437,(R (R Z7086 u24 24) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3742,(R (R Z7262 u82 82) u116 116),(R u65 Z31 65)⟩,⟨Z967,(R Z5037 u76 76),Z967,Z967⟩,⟨Z2096,(R Z5751 u96 96),Z2096,Z2096⟩,⟨(R u113 Z2953 113),(R Z6716 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4034 u112 112),(R (R Z7504 u24 24) u88 88),(R Z271 u38 38)⟩,⟨Z1174,(R Z5183 u112 112),Z1174,Z1174⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R (R Z6046 u24 24) u70 70) u88 88),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R Z3121 u116 116),(R Z6834 u44 44),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4419 u26 26) u90 90),(R Z7575 u116 116),(R (R Z506 u76 76) u90 90)⟩,⟨Z1455,(R Z5323 u112 112),Z1455,Z1455⟩,⟨(R u113 Z2536 113),(R (R Z6219 u82 82) u110 110),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3258 127),(R (R (R (R Z6956 u24 24) u70 70) u88 88) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4825 u26 26) u90 90),(R (R Z7751 u40 40) u116 116),(R u15 Z734 15)⟩,⟨(R Z1762 u100 100),(R (R Z5525 u26 26) u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2768,(R Z6474 u44 44),Z2768,Z2768⟩,⟨Z3500,(R Z7123 u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3773,(R (R Z7290 u82 82) u116 116),Z88⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z5070,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2134,(R Z5848 u112 112),Z2134,Z2134⟩,⟨Z2994,(R Z6748 u82 82),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z341 79),Z4158,(R (R Z7520 u24 24) u88 88),(R u79 Z341 79)⟩,⟨(R Z1285 u90 90),(R (R Z5208 u26 26) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2344 u110 110),(R (R Z6084 u44 44) u70 70),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3166 127),(R (R Z6864 u40 40) u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4534 u96 96),(R Z7655 u44 44),(R u79 Z555 79)⟩,⟨Z1495,Z5350,Z1495,Z1495⟩,⟨(R u113 Z2575 113),Z6288,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3291 127),(R (R Z6998 u70 70) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4916 u76 76),(R Z7795 u116 116),(R u79 Z753 79)⟩,⟨(R u36 Z1834 36),(R (R Z5564 u26 26) u90 90),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u102 Z2798 102),(R Z6551 u44 44),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3572,(R Z7166 u44 44),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z146,Z3842,(R (R Z7403 u24 24) u88 88),Z146⟩,⟨Z1065,(R (R Z5102 u26 26) u90 90),Z1065,Z1065⟩,⟨Z2170,Z5918,Z2170,Z2170⟩,⟨(R u63 Z3037 63),(R Z6776 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z4258 u26 26) u90 90),(R (R Z7537 u24 24) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1371,(R (R Z5234 u26 26) u90 90),Z1371,Z1371⟩,⟨Z2401,Z6139,Z2401,Z2401⟩,⟨Z3210,(R (R Z6897 u70 70) u110 110),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z630 15),(R Z4735 u76 76),(R Z7684 u110 110),(R u15 Z630 15)⟩,⟨Z1535,Z5406,Z1535,Z1535⟩,⟨Z2652,(R (R Z6368 u24 24) u88 88),Z2652,Z2652⟩,⟨Z3375,(R (R (R Z7031 u70 70) u110 110) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4937 u76 76),(R (R Z7833 u44 44) u110 110),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1911,(R (R Z5584 u26 26) u90 90),Z1911,Z1911⟩,⟨(R u127 Z2847 127),Z6607,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3619,(R (R (R Z7204 u24 24) u82 82) u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3688,(R (R Z7243 u44 44) u82 82),(R u65 Z19 65)⟩,⟨Z941,(R Z4984 u76 76),Z941,Z941⟩,⟨Z2024,(R Z5731 u96 96),Z2024,Z2024⟩,⟨Z2912,Z6672,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z232 65),Z3883,(R (R Z7490 u24 24) u88 88),(R u65 Z232 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5144 u96 96) u112 112),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2224,(R Z6012 u44 44),Z2224,Z2224⟩,⟨(R Z3096 u44 44),Z6818,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z460,(R (R Z4402 u26 26) u90 90),(R (R (R (R Z7557 u24 24) u44 44) u88 88) u110 110),Z460⟩,⟨Z1413,Z5297,Z1413,Z1413⟩,⟨(R u49 Z2524 49),(R Z6194 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3244 63),(R (R Z6942 u70 70) u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z695,Z4793,(R Z7717 u40 40),Z695⟩,⟨(R Z1631 u24 24),Z5489,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2732 113),Z6404,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3456,(R (R (R Z7090 u24 24) u44 44) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3749,(R (R (R Z7273 u40 40) u44 44) u82 82),(R u1 Z37 1)⟩,⟨Z973,(R (R Z5047 u76 76) u112 112),Z973,Z973⟩,⟨Z2108,(R Z5824 u112 112),Z2108,Z2108⟩,⟨Z2961,(R Z6722 u70 70),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z302 15),(R (R (R Z4066 u26 26) u76 76) u90 90),(R (R (R Z7508 u24 24) u88 88) u110 110),(R u15 Z302 15)⟩,⟨(R Z1180 u88 88),(R Z5187 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2295,(R Z6054 u70 70),Z2295,Z2295⟩,⟨(R u63 Z3127 63),Z6839,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4454 u112 112),(R Z7638 u44 44),(R Z510 u90 90)⟩,⟨Z1471,(R (R Z5328 u26 26) u90 90),Z1471,Z1471⟩,⟨(R u49 Z2542 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3263 127),(R Z6972 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4885 u112 112),(R Z7761 u44 44),(R u15 Z741 15)⟩,⟨Z1791,(R (R Z5531 u26 26) u90 90),Z1791,Z1791⟩,⟨(R Z2778 u38 38),Z6495,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3517,(R Z7140 u44 44),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R (R Z7312 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z1023,(R Z5077 u96 96),Z1023,Z1023⟩,⟨Z2142,(R Z5857 u112 112),Z2142,Z2142⟩,⟨Z3005,(R Z6754 u82 82),Z3005,Z3005⟩⟩,⟨⟨Z349,Z4186,(R (R (R Z7524 u24 24) u40 40) u88 88),Z349⟩,⟨Z1343,(R Z5218 u112 112),Z1343,Z1343⟩,⟨Z2352,(R Z6095 u70 70),Z2352,Z2352⟩,⟨Z3183,(R (R Z6875 u44 44) u116 116),Z3183,Z3183⟩⟩,⟨⟨Z567,(R Z4634 u112 112),(R Z7663 u110 110),Z567⟩,⟨Z1500,(R Z5365 u96 96),Z1500,Z1500⟩,⟨(R u49 Z2596 49),Z6302,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3317,(R Z7010 u70 70),Z3317,Z3317⟩⟩,⟨⟨Z758,(R Z4921 u76 76),(R (R Z7809 u44 44) u116 116),Z758⟩,⟨Z1886,(R (R Z5569 u26 26) u90 90),Z1886,Z1886⟩,⟨(R u63 Z2808 63),(R Z6559 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3586,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3854,(R (R (R Z7408 u24 24) u88 88) u116 116),(R u36 Z160 36)⟩,⟨Z1072,(R (R Z5110 u26 26) u90 90),Z1072,Z1072⟩,⟨Z2177,Z5960,Z2177,Z2177⟩,⟨(R u127 Z3051 127),(R Z6790 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4282,(R (R (R Z7541 u24 24) u44 44) u88 88),(R u1 Z414 1)⟩,⟨Z1382,Z5245,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6148,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3218,(R (R Z6906 u70 70) u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z647 79),(R Z4750 u76 76),(R Z7690 u40 40),(R u79 Z647 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5413 u112 112),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2658,(R (R (R Z6375 u24 24) u40 40) u88 88),Z2658,Z2658⟩,⟨Z3392,(R (R Z7035 u70 70) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4948 u76 76) u112 112),(R (R Z7845 u44 44) u110 110),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1956 102),(R (R Z5604 u96 96) u112 112),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2855,(R Z6615 u110 110),Z2855,Z2855⟩,⟨Z3637,(R (R (R (R Z7208 u24 24) u40 40) u82 82) u88 88),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3704,(R Z7251 u82 82),(R u65 Z23 65)⟩,⟨Z951,(R Z4990 u76 76),Z951,Z951⟩,⟨Z2029,(R Z5740 u96 96),Z2029,Z2029⟩,⟨(R u49 Z2927 49),(R Z6684 u44 44),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3978,(R (R (R Z7496 u24 24) u44 44) u88 88),(R u65 Z239 65)⟩,⟨Z1129,(R Z5168 u112 112),Z1129,Z1129⟩,⟨Z2236,Z6028,Z2236,Z2236⟩,⟨Z3107,(R Z6822 u40 40),Z3107,Z3107⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4410 u26 26) u90 90),(R (R (R (R Z7561 u24 24) u88 88) u110 110) u116 116),(R Z480 u26 26)⟩,⟨Z1429,(R Z5307 u112 112),Z1429,Z1429⟩,⟨(R u113 Z2528 113),(R Z6200 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3250 127),(R (R (R Z6948 u24 24) u70 70) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z4799 u26 26) u90 90),(R Z7726 u44 44),(R (R Z719 u70 70) u110 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5514 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2743 113),Z6420,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3467,(R (R Z7094 u24 24) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R (R Z7279 u82 82) u110 110),(R u1 Z41 1)⟩,⟨Z980,(R (R Z5053 u76 76) u112 112),Z980,Z980⟩,⟨Z2115,Z5835,Z2115,Z2115⟩,⟨Z2979,(R Z6731 u82 82),Z2979,Z2979⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4078 u76 76) u96 96),(R (R Z7512 u24 24) u88 88),(R u15 Z315 15)⟩,⟨(R Z1259 u26 26),(R (R Z5194 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2304,(R Z6064 u70 70),Z2304,Z2304⟩,⟨(R u127 Z3151 127),Z6846,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4482,Z7643,(R u15 Z517 15)⟩,⟨Z1481,(R (R Z5334 u26 26) u90 90),Z1481,Z1481⟩,⟨(R u49 Z2546 49),Z6260,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3267 63),(R (R Z6979 u70 70) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4897,(R Z7767 u116 116),(R u79 Z745 79)⟩,⟨(R Z1812 u100 100),(R (R (R Z5537 u26 26) u90 90) u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u102 Z2787 102),(R Z6519 u110 110),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3536,(R Z7152 u40 40),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R (R (R Z7317 u24 24) u88 88) u116 116),(R u65 Z118 65)⟩,⟨Z1048,(R Z5084 u112 112),Z1048,Z1048⟩,⟨Z2146,(R Z5863 u112 112),Z2146,Z2146⟩,⟨(R Z3015 u90 90),(R Z6758 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4199 u26 26) u90 90),(R (R (R Z7528 u24 24) u88 88) u116 116),(R (R Z376 u24 24) u40 40)⟩,⟨Z1351,(R (R (R Z5224 u26 26) u90 90) u96 96),Z1351,Z1351⟩,⟨Z2360,Z6108,Z2360,Z2360⟩,⟨Z3195,(R Z6882 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R Z587 u44 44),(R Z4658 u112 112),(R (R Z7670 u40 40) u116 116),(R Z587 u44 44)⟩,⟨Z1508,(R Z5370 u96 96),Z1508,Z1508⟩,⟨(R u49 Z2609 49),(R (R Z6350 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3321,(R (R (R Z7017 u40 40) u44 44) u70 70),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4926 u76 76) u96 96),(R Z7815 u116 116),(R u15 Z762 15)⟩,⟨(R Z1896 u38 38),(R (R Z5574 u26 26) u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2820 63),Z6572,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3595,(R Z7191 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3863,(R Z7437 u40 40),(R Z188 u76 76)⟩,⟨Z1081,(R (R Z5114 u26 26) u90 90),Z1081,Z1081⟩,⟨(R Z2184 u110 110),Z5972,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u127 Z3062 127),(R (R Z6795 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4298 u112 112),(R (R Z7545 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1390,Z5256,Z1390,Z1390⟩,⟨(R (R Z2476 u40 40) u44 44),Z6163,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R Z3226 u110 110),(R (R (R Z6910 u40 40) u70 70) u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4764 u112 112),Z7695,(R u79 Z658 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5426 u26 26) u90 90),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u36 Z2667 36),(R (R (R Z6382 u24 24) u44 44) u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3397,(R (R Z7050 u82 82) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4966 u26 26) u76 76) u90 90),(R Z7852 u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),(R Z5634 u112 112),(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6624,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3649,(R (R (R (R Z7212 u24 24) u82 82) u88 88) u116 116),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3733,(R Z7255 u82 82),(R u65 Z27 65)⟩,⟨Z961,(R (R Z5009 u76 76) u96 96),Z961,Z961⟩,⟨(R u102 Z2072 102),(R (R Z5747 u96 96) u112 112),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u113 Z2943 113),(R Z6700 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z261,Z4002,(R (R Z7500 u24 24) u88 88),Z261⟩,⟨(R Z1154 u24 24),Z5176,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2241,(R (R Z6035 u70 70) u82 82),Z2241,Z2241⟩,⟨Z3116,Z6827,Z3116,Z3116⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4415 u26 26) u90 90),(R (R (R Z7565 u24 24) u88 88) u116 116),(R Z484 u26 26)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5311,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2532 113),(R Z6211 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3254 127),(R (R (R (R Z6952 u24 24) u40 40) u70 70) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4821 u26 26) u90 90),(R Z7737 u110 110),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5518 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2753,Z6456,Z2753,Z2753⟩,⟨Z3493,Z7112,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,(R (R Z7285 u44 44) u82 82),(R u1 Z45 1)⟩,⟨Z990,(R Z5062 u96 96),Z990,Z990⟩,⟨Z2125,Z5844,Z2125,Z2125⟩,⟨(R Z2989 u26 26),Z6740,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4134 u26 26) u90 90),(R (R Z7516 u24 24) u88 88),(R u79 Z331 79)⟩,⟨Z1277,Z5203,Z1277,Z1277⟩,⟨Z2339,(R Z6078 u70 70),Z2339,Z2339⟩,⟨(R u127 Z3162 127),Z6854,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4510,(R Z7649 u116 116),(R u15 Z525 15)⟩,⟨Z1491,(R (R Z5338 u26 26) u90 90),Z1491,Z1491⟩,⟨(R u49 Z2550 49),Z6272,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3271 63),(R (R Z6987 u44 44) u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4907 u26 26) u76 76) u90 90),(R (R Z7788 u44 44) u116 116),(R u79 Z749 79)⟩,⟨Z1817,(R (R (R Z5541 u26 26) u90 90) u96 96),Z1817,Z1817⟩,⟨(R u102 Z2793 102),Z6540,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3553,(R Z7158 u44 44),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R (R Z7399 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1057,(R (R Z5088 u26 26) u90 90),Z1057,Z1057⟩,⟨Z2156,(R Z5869 u112 112),Z2156,Z2156⟩,⟨(R u63 Z3024 63),(R Z6762 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z386,Z4244,(R (R (R Z7532 u24 24) u40 40) u88 88),Z386⟩,⟨Z1366,(R (R Z5230 u26 26) u90 90),Z1366,Z1366⟩,⟨(R Z2369 u38 38),Z6127,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3199,(R Z6893 u70 70),Z3199,Z3199⟩⟩,⟨⟨Z618,Z4701,(R (R Z7678 u44 44) u110 110),Z618⟩,⟨Z1515,Z5395,Z1515,Z1515⟩,⟨(R u113 Z2634 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3326,(R Z7026 u70 70),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4933 u76 76) u112 112),(R Z7822 u40 40),(R u15 Z766 15)⟩,⟨(R u102 Z1901 102),(R (R Z5580 u26 26) u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2837 127),(R Z6587 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3615,(R (R Z7197 u44 44) u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3874,(R Z7450 u116 116),(R (R Z193 u76 76) u100 100)⟩,⟨Z1085,(R Z5127 u96 96),Z1085,Z1085⟩,⟨(R Z2188 u110 110),Z5991,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3075,(R (R (R Z6799 u24 24) u40 40) u88 88),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4372 u26 26) u90 90),(R (R (R (R Z7549 u24 24) u40 40) u88 88) u116 116),(R u65 Z441 65)⟩,⟨Z1399,(R (R Z5264 u96 96) u112 112),Z1399,Z1399⟩,⟨(R u49 Z2509 49),(R (R (R Z6177 u24 24) u82 82) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3232 63),(R (R (R Z6914 u70 70) u82 82) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z676,(R Z4773 u96 96),(R Z7702 u116 116),Z676⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5430 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2706 49),(R (R (R Z6388 u24 24) u88 88) u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3418,(R (R Z7082 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R Z888 u26 26),(R (R (R Z4972 u26 26) u76 76) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2002 u40 40),Z5650,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2888,(R (R Z6636 u40 40) u44 44),Z2888,Z2888⟩,⟨Z3665,(R Z7228 u82 82),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3683,(R Z7236 u82 82),(R u1 Z12 1)⟩,⟨Z935,(R (R (R Z4977 u26 26) u76 76) u90 90),Z935,Z935⟩,⟨Z2010,(R Z5694 u112 112),Z2010,Z2010⟩,⟨(R Z2909 u88 88),(R Z6659 u110 110),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u1 Z206 1),Z3880,(R Z7481 u44 44),(R u1 Z206 1)⟩,⟨Z1096,(R Z5140 u96 96),Z1096,Z1096⟩,⟨Z2218,(R Z6003 u40 40),Z2218,Z2218⟩,⟨(R Z3092 u44 44),(R (R Z6804 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4380 u26 26) u90 90) u96 96),(R (R (R Z7554 u24 24) u88 88) u116 116),(R u65 Z452 65)⟩,⟨Z1404,Z5289,Z1404,Z1404⟩,⟨(R u49 Z2517 49),(R Z6186 u82 82),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3238 63),(R Z6937 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z691,(R (R Z4785 u26 26) u90 90),(R (R Z7713 u40 40) u44 44),Z691⟩,⟨(R Z1628 u24 24),(R Z5463 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2724,(R (R Z6395 u24 24) u88 88),Z2724,Z2724⟩,⟨Z3451,(R (R Z7087 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3745,(R Z7263 u82 82),(R u65 Z34 65)⟩,⟨Z969,(R (R Z5038 u76 76) u112 112),Z969,Z969⟩,⟨Z2104,Z5818,Z2104,Z2104⟩,⟨(R u113 Z2955 113),(R (R (R Z6717 u24 24) u70 70) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z272 u38 38),Z4046,(R (R (R Z7505 u24 24) u40 40) u88 88),(R Z272 u38 38)⟩,⟨(R Z1176 u88 88),Z5184,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R (R Z6047 u24 24) u70 70) u88 88),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R Z3122 u116 116),(R Z6835 u110 110),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4420 u26 26) u90 90),Z7576,(R Z507 u76 76)⟩,⟨Z1456,Z5325,Z1456,Z1456⟩,⟨(R u113 Z2537 113),(R (R Z6222 u82 82) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3259 127),(R (R (R Z6957 u24 24) u70 70) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4852 u96 96),(R Z7754 u44 44),(R u15 Z735 15)⟩,⟨Z1765,(R (R (R Z5528 u26 26) u90 90) u112 112),Z1765,Z1765⟩,⟨Z2775,(R Z6476 u44 44),Z2775,Z2775⟩,⟨Z3501,Z7128,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R (R Z7308 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R (R Z1020 u82 82) u116 116),Z5071,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2135,(R Z5849 u112 112),Z2135,Z2135⟩,⟨Z2997,(R Z6749 u82 82),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z343 79),Z4162,(R (R Z7521 u24 24) u88 88),(R u79 Z343 79)⟩,⟨(R Z1286 u90 90),Z5209,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2345 u110 110),(R (R Z6087 u70 70) u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3175,(R (R Z6865 u40 40) u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4538 u96 96) u112 112),(R Z7657 u116 116),(R u79 Z556 79)⟩,⟨Z1496,Z5355,Z1496,Z1496⟩,⟨(R (R Z2593 u82 82) u116 116),Z6292,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨(R u127 Z3292 127),(R (R Z7004 u44 44) u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4917 u76 76) u112 112),(R Z7797 u40 40),(R u79 Z754 79)⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R Z5565 u26 26) u90 90),(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R u102 Z2799 102),(R Z6552 u44 44),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3575,(R (R Z7167 u110 110) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z152,Z3847,(R (R (R Z7404 u24 24) u40 40) u88 88),Z152⟩,⟨Z1069,(R (R Z5103 u26 26) u90 90),Z1069,Z1069⟩,⟨Z2171,(R Z5934 u44 44),Z2171,Z2171⟩,⟨(R u127 Z3045 127),(R (R Z6779 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z4259 u26 26) u90 90),(R (R Z7538 u24 24) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1375,(R Z5236 u96 96),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6140,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3212,(R (R Z6898 u70 70) u116 116),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4737 u26 26) u76 76) u90 90),(R Z7685 u116 116),(R u15 Z634 15)⟩,⟨Z1536,(R Z5408 u112 112),Z1536,Z1536⟩,⟨(R u36 Z2653 36),(R (R Z6370 u24 24) u88 88),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3376,(R (R Z7032 u70 70) u110 110),Z3376,Z3376⟩⟩,⟨⟨Z811,(R (R (R Z4938 u26 26) u76 76) u90 90),(R Z7836 u44 44),Z811⟩,⟨Z1923,(R (R Z5585 u26 26) u90 90),Z1923,Z1923⟩,⟨(R u127 Z2849 127),Z6608,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3620,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3697,(R (R Z7244 u82 82) u110 110),(R u65 Z20 65)⟩,⟨Z948,(R (R Z4987 u76 76) u112 112),Z948,Z948⟩,⟨Z2025,(R Z5733 u96 96),Z2025,Z2025⟩,⟨(R u49 Z2914 49),(R (R Z6675 u44 44) u110 110),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3885,(R (R Z7491 u24 24) u88 88),(R u65 Z233 65)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R Z5145 u96 96),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2225,(R Z6015 u110 110),Z2225,Z2225⟩,⟨(R Z3097 u44 44),Z6819,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z463,(R (R Z4404 u26 26) u90 90),(R (R (R (R Z7558 u24 24) u44 44) u88 88) u116 116),Z463⟩,⟨Z1414,(R Z5303 u112 112),Z1414,Z1414⟩,⟨(R u113 Z2525 113),(R Z6195 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3247 63),(R Z6945 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z703,Z4794,(R Z7718 u44 44),Z703⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5504 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2733 113),Z6411,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3458,(R (R (R Z7091 u24 24) u88 88) u110 110),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R (R (R Z7274 u40 40) u82 82) u110 110),(R u1 Z38 1)⟩,⟨Z974,(R Z5049 u76 76),Z974,Z974⟩,⟨Z2110,(R Z5828 u112 112),Z2110,Z2110⟩,⟨Z2965,(R (R Z6724 u40 40) u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z4067 u26 26) u76 76) u90 90),(R (R (R Z7509 u24 24) u88 88) u116 116),(R u15 Z305 15)⟩,⟨Z1181,(R Z5189 u112 112),Z1181,Z1181⟩,⟨Z2300,(R Z6056 u70 70),Z2300,Z2300⟩,⟨(R u63 Z3128 63),(R Z6841 u40 40),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4460,(R Z7639 u110 110),(R (R Z511 u76 76) u90 90)⟩,⟨Z1478,(R (R (R Z5329 u26 26) u90 90) u96 96),Z1478,Z1478⟩,⟨(R u49 Z2543 49),Z6244,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3264,(R Z6976 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z742 79),Z4888,(R Z7762 u44 44),(R u79 Z742 79)⟩,⟨Z1808,(R (R (R Z5534 u26 26) u90 90) u96 96),Z1808,Z1808⟩,⟨(R Z2779 u38 38),Z6496,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3521,(R Z7142 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R (R (R Z7313 u24 24) u40 40) u88 88),(R u65 Z115 65)⟩,⟨Z1025,Z5080,Z1025,Z1025⟩,⟨Z2143,(R Z5858 u112 112),Z2143,Z2143⟩,⟨Z3008,(R Z6755 u82 82),Z3008,Z3008⟩⟩,⟨⟨Z353,Z4190,(R (R Z7525 u24 24) u88 88),Z353⟩,⟨Z1345,Z5219,Z1345,Z1345⟩,⟨Z2354,(R Z6098 u70 70),Z2354,Z2354⟩,⟨Z3188,(R Z6876 u44 44),Z3188,Z3188⟩⟩,⟨⟨Z568,Z4653,Z7665,Z568⟩,⟨Z1502,(R Z5366 u96 96),Z1502,Z1502⟩,⟨(R u49 Z2597 49),Z6311,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3318,(R (R Z7012 u70 70) u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z759 15),(R Z4922 u76 76),(R (R Z7812 u110 110) u116 116),(R u15 Z759 15)⟩,⟨(R Z1892 u38 38),(R (R Z5570 u26 26) u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2811 63),Z6563,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3589,(R Z7176 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3858,(R (R Z7409 u24 24) u88 88),(R u36 Z161 36)⟩,⟨Z1074,(R (R (R Z5111 u26 26) u90 90) u112 112),Z1074,Z1074⟩,⟨Z2178,(R Z5963 u82 82),Z2178,Z2178⟩,⟨(R u127 Z3056 127),Z6791,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4284,(R (R (R Z7542 u24 24) u88 88) u110 110),(R u1 Z415 1)⟩,⟨Z1387,Z5246,Z1387,Z1387⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6152 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3221,(R (R Z6907 u70 70) u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z648 79),Z4751,(R Z7692 u44 44),(R u79 Z648 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5414 u112 112),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u36 Z2664 36),(R (R (R Z6376 u24 24) u40 40) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3393,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4950 u76 76),(R (R Z7846 u44 44) u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1962 102),(R Z5605 u96 96),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2859,(R Z6616 u110 110),Z2859,Z2859⟩,⟨Z3639,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3706,(R (R Z7252 u44 44) u82 82),(R u65 Z24 65)⟩,⟨Z952,(R (R Z5004 u76 76) u96 96),Z952,Z952⟩,⟨(R u102 Z2059 102),(R (R Z5743 u96 96) u112 112),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u49 Z2929 49),(R Z6688 u44 44),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3986,(R (R (R Z7497 u24 24) u88 88) u110 110),(R Z244 u70 70)⟩,⟨(R Z1150 u24 24),Z5173,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2237,(R Z6031 u70 70),Z2237,Z2237⟩,⟨Z3109,(R Z6824 u44 44),Z3109,Z3109⟩⟩,⟨⟨Z481,(R (R Z4412 u26 26) u90 90),(R (R (R Z7562 u24 24) u88 88) u110 110),Z481⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5308 u112 112),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2529 113),(R Z6203 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3251 127),(R (R (R Z6949 u24 24) u70 70) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R (R Z4813 u26 26) u90 90),(R (R Z7727 u110 110) u116 116),(R (R Z721 u70 70) u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5515 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2744 113),Z6428,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3488,Z7107,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3761,(R Z7282 u82 82),(R u1 Z42 1)⟩,⟨Z984,(R Z5054 u76 76),Z984,Z984⟩,⟨Z2119,Z5838,Z2119,Z2119⟩,⟨Z2986,(R (R Z6734 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4080 u76 76) u96 96),(R (R Z7513 u24 24) u88 88),(R u15 Z318 15)⟩,⟨(R Z1260 u26 26),Z5195,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2318,(R Z6068 u70 70),Z2318,Z2318⟩,⟨(R u127 Z3152 127),Z6847,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4486,(R Z7645 u40 40),(R u15 Z518 15)⟩,⟨Z1482,(R (R Z5335 u26 26) u90 90),Z1482,Z1482⟩,⟨(R u49 Z2547 49),Z6263,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3268 63),(R Z6980 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4900 u112 112),(R (R Z7777 u40 40) u44 44),(R u79 Z746 79)⟩,⟨(R Z1813 u100 100),(R (R (R (R Z5538 u26 26) u90 90) u96 96) u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2789 102),Z6535,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3538,(R (R Z7153 u40 40) u44 44),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R (R Z7318 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1051,Z5085,Z1051,Z1051⟩,⟨Z2153,(R Z5864 u112 112),Z2153,Z2153⟩,⟨(R Z3016 u90 90),(R (R Z6759 u44 44) u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4200 u26 26) u90 90),(R (R Z7529 u24 24) u88 88),(R (R Z377 u24 24) u40 40)⟩,⟨Z1356,(R (R Z5227 u26 26) u90 90),Z1356,Z1356⟩,⟨Z2361,(R (R Z6114 u24 24) u88 88),Z2361,Z2361⟩,⟨Z3196,(R (R Z6884 u70 70) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R Z588 u44 44),(R Z4659 u112 112),(R Z7674 u110 110),(R Z588 u44 44)⟩,⟨Z1509,(R Z5371 u96 96),Z1509,Z1509⟩,⟨(R u49 Z2610 49),(R (R Z6352 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3323,(R (R (R Z7018 u40 40) u70 70) u110 110),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z763 15),(R Z4929 u76 76),(R Z7816 u116 116),(R u15 Z763 15)⟩,⟨Z1897,(R (R (R Z5577 u26 26) u90 90) u112 112),Z1897,Z1897⟩,⟨(R u63 Z2824 63),(R Z6575 u40 40),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3596,(R Z7193 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3864,(R Z7440 u110 110),(R (R Z189 u76 76) u100 100)⟩,⟨Z1082,Z5120,Z1082,Z1082⟩,⟨(R Z2185 u110 110),(R (R Z5974 u24 24) u88 88),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u127 Z3063 127),(R (R Z6796 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4314 u26 26) u90 90),(R (R (R Z7546 u24 24) u40 40) u88 88),(R u65 Z434 65)⟩,⟨Z1392,(R Z5260 u96 96),Z1392,Z1392⟩,⟨(R Z2477 u44 44),Z6164,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R Z3227 u110 110),(R (R Z6911 u70 70) u82 82),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u79 Z659 79),Z4768,(R Z7698 u40 40),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5427 u26 26) u90 90) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2669,(R (R (R Z6384 u24 24) u44 44) u88 88),Z2669,Z2669⟩,⟨Z3399,(R (R Z7054 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R Z885 u26 26),(R (R (R Z4967 u26 26) u76 76) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u110 110),(R Z5639 u112 112),(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R u102 (R Z1976 u70 70) 102) u110 110)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6628,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3654,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3738,(R Z7256 u82 82),(R u65 Z28 65)⟩,⟨Z964,(R (R Z5010 u76 76) u96 96),Z964,Z964⟩,⟨(R (R Z2081 u100 100) u112 112),(R (R Z5748 u96 96) u112 112),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u113 Z2946 113),(R Z6703 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z268,(R Z4006 u96 96),(R (R Z7501 u24 24) u88 88),Z268⟩,⟨Z1167,Z5177,Z1167,Z1167⟩,⟨Z2271,(R (R Z6036 u70 70) u82 82),Z2271,Z2271⟩,⟨(R Z3118 u116 116),Z6829,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4416 u26 26) u90 90),(R (R Z7566 u24 24) u88 88),(R Z485 u26 26)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5312,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u113 Z2533 113),(R Z6212 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3255 127),(R (R (R Z6953 u24 24) u70 70) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4822 u26 26) u90 90) u112 112),Z7739,(R u15 Z728 15)⟩,⟨Z1712,(R (R Z5519 u26 26) u90 90),Z1712,Z1712⟩,⟨Z2755,Z6460,Z2755,Z2755⟩,⟨Z3495,(R Z7114 u110 110),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,(R (R (R Z7287 u82 82) u110 110) u116 116),(R u65 Z63 65)⟩,⟨Z1004,Z5066,Z1004,Z1004⟩,⟨Z2130,Z5845,Z2130,Z2130⟩,⟨(R Z2990 u26 26),(R Z6741 u40 40),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4136 u26 26) u90 90),(R (R (R Z7517 u24 24) u44 44) u88 88),(R u79 Z334 79)⟩,⟨Z1280,(R Z5204 u112 112),Z1280,Z1280⟩,⟨Z2340,(R Z6079 u70 70),Z2340,Z2340⟩,⟨(R u127 Z3163 127),Z6855,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4522 u96 96),Z7650,(R u15 Z531 15)⟩,⟨Z1492,(R (R Z5339 u26 26) u90 90),Z1492,Z1492⟩,⟨(R u49 Z2551 49),(R Z6276 u44 44),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3272 63),(R (R Z6988 u70 70) u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4908 u76 76),(R Z7789 u44 44),(R u79 Z750 79)⟩,⟨(R u36 Z1821 36),(R (R Z5559 u26 26) u90 90),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2794,(R Z6543 u40 40),Z2794,Z2794⟩,⟨Z3559,(R (R Z7163 u44 44) u110 110),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R (R Z7400 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z1058,Z5094,Z1058,Z1058⟩,⟨Z2164,(R Z5870 u112 112),Z2164,Z2164⟩,⟨(R u63 Z3025 63),(R Z6763 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z397,Z4247,(R (R (R Z7534 u24 24) u44 44) u88 88),Z397⟩,⟨Z1367,(R (R (R Z5231 u26 26) u90 90) u112 112),Z1367,Z1367⟩,⟨(R Z2370 u38 38),Z6131,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3200,(R (R Z6894 u40 40) u70 70),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z619 15),Z4706,(R (R Z7679 u44 44) u116 116),(R u15 Z619 15)⟩,⟨Z1516,Z5396,Z1516,Z1516⟩,⟨(R u113 Z2635 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3327,(R (R (R Z7027 u44 44) u70 70) u110 110),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z767 15),(R Z4934 u76 76),(R (R (R Z7823 u40 40) u44 44) u110 110),(R u15 Z767 15)⟩,⟨(R u102 Z1905 102),(R (R (R Z5581 u26 26) u90 90) u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2840 127),Z6595,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3616,(R (R Z7198 u82 82) u110 110),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z194,Z3875,(R Z7458 u116 116),Z194⟩,⟨Z1086,Z5130,Z1086,Z1086⟩,⟨Z2189,Z5992,Z2189,Z2189⟩,⟨Z3080,(R (R Z6800 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4374 u26 26) u90 90),(R (R (R Z7550 u24 24) u40 40) u88 88),(R u65 Z446 65)⟩,⟨Z1400,(R Z5265 u96 96),Z1400,Z1400⟩,⟨(R u49 Z2510 49),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3233 63),(R (R Z6916 u70 70) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z686,Z4777,Z7703,Z686⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5456 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2707 49),(R (R (R Z6389 u24 24) u88 88) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3420,(R (R Z7083 u24 24) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R Z889 u26 26),(R (R (R Z4973 u26 26) u76 76) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2004,(R Z5655 u96 96),Z2004,Z2004⟩,⟨Z2899,(R (R Z6639 u40 40) u110 110),Z2899,Z2899⟩,⟨Z3666,(R Z7229 u82 82),Z3666,Z3666⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36633 ok36633)
