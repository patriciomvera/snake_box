import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s24308 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 88859811120682653817520134) (lf 9298275985030361579536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062970471896088716) (lf 778296) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7852679251) (lf 8560172059089269456956) (lf 7852679251) (lf 7852679251))) (node (node (lf 92368641532038) (lf 95662008287256) (lf 92368641532038) (lf 92368641532038)) (node (lf 61026184060967) (lf 6420223628153316507676) (lf 61026184060967) (lf 61026184060967)) (node (lf 1794139) (lf 103363220307976) (lf 1794139) (lf 1794139)) (lf 8389615707)) (node (node (lf 1204243) (lf 1116999921649516590) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 9150666016837537234984) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990887) (lf 846770192460890148) (lf 1990887) (lf 1990887)) (lf 3162371)) (node (node (lf 51131384569877) (lf 1117015865977405536) (lf 51131384569877) (lf 51131384569877)) (node (lf 140750441922748) (lf 9150593986731289870426) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040960235) (lf 11408900138) (lf 16040960235) (lf 16040960235)) (lf 3506491))) (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 927833887449874456) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698602707) (lf 13556768842) (lf 14698602707) (lf 14698602707)) (node (lf 1675407239156768882) (lf 127556503011396) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 15944059559947) (lf 136350381572120) (lf 15944059559947) (lf 15944059559947)) (node (lf 62126769446959) (lf 9297942725255005323292) (lf 62126769446959) (lf 62126769446959)) (node (lf 68725718605853) (lf 76969035464716) (lf 68725718605853) (lf 68725718605853)) (lf 68727329366109)) (node (node (lf 1220629) (lf 927843788759089210) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665770) (lf 9150512897748741242926) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7315693605) (lf 12616957988) (lf 7315693605) (lf 7315693605)) (lf 3457297)) (node (node (lf 1319067) (lf 1116971880478343184) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 860280996711710732) (lf 1630279) (lf 1630279)) (node (lf 1639378441600868452) (lf 458800) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3342661))) (node (node (node (lf 9463472261) (lf 107212047581200) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 1008906378532012056) (lf 57727649128457) (lf 57727649128457)) (node (lf 14832672917) (lf 1099008064269221996) (lf 14832672917) (lf 14832672917)) (node (lf 2072821) (lf 134153975529546) (lf 2072821) (lf 2072821))) (node (node (lf 1171471) (lf 1080953531236483100) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 9298239962830412316700) (lf 16308953267) (lf 16308953267)) (node (lf 15101304989) (lf 127552744914956) (lf 15101304989) (lf 15101304989)) (lf 2105567)) (node (node (lf 1677910023) (lf 981890282822516800) (lf 1677910023) (lf 1677910023)) (node (lf 1423205656265465884) (lf 9150449851752004452406) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 16577798375) (lf 990907372917112868) (lf 16577798375) (lf 16577798375)) (lf 3490079)) (node (node (lf 6509830173) (lf 6715398548333900709904) (lf 6509830173) (lf 6509830173)) (node (lf 565257) (lf 105015977410596) (lf 565257) (lf 565257)) (node (lf 7584211047) (lf 15570108464) (lf 7584211047) (lf 7584211047)) (lf 3490135))) (node (node (node (lf 13355835527) (lf 981874338628845584) (lf 13355835527) (lf 13355835527)) (node (lf 12550758539) (lf 1080977167783411736) (lf 12550758539) (lf 12550758539)) (node (lf 118211661586583) (lf 765686706665242632) (lf 118211661586583) (lf 118211661586583)) (lf 16577650871)) (node (node (lf 1187857) (lf 837765199141748782) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 8855301938875533361192) (lf 1499191) (lf 1499191)) (node (lf 1153045214564941984) (lf 107762072190996) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 8658034785)) (node (node (lf 3959660571) (lf 1117005970372755534) (lf 3959660571) (lf 3959660571)) (node (lf 16980091037) (lf 8265105220901695832128) (lf 16980091037) (lf 16980091037)) (node (lf 132506789404841) (lf 103365233573926) (lf 132506789404841) (lf 132506789404841)) (lf 3309867)) (node (node (lf 319523) (lf 7896071233846752313360) (lf 319523) (lf 319523)) (node (lf 129206509461643) (lf 12819185706) (lf 129206509461643) (lf 129206509461643)) (node (lf 1974385) (lf 12616958008) (lf 1974385) (lf 1974385)) (lf 3162467)))) (node (node (node (node (lf 155659) (lf 3178869) (lf 155659) (lf 155659)) (node (lf 100616656707719) (lf 837755296490422296) (lf 100616656707719) (lf 100616656707719)) (node (lf 12322920488879339945998) (lf 909834889686761540) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 111830139851395719213236274) (lf 9002902924058358759484) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 2885787659) (lf 107214866432024) (lf 2885787659) (lf 2885787659)) (node (lf 91277957943850287122137102) (lf 8043537106642709839900) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 104576584825608357357961242) (lf 8117450172732132589576) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16980599019)) (node (node (lf 5570207763) (lf 864791194952532022) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136297) (lf 8264961095818015064110) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925315) (lf 97859890708516) (lf 1925315) (lf 1925315)) (lf 3293443)) (node (node (lf 85837127663781805736280084) (lf 1135039060579942512) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 9298276029010826690656) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 107763548586026) (lf 16040943819) (lf 16040943819)) (lf 3375425))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 57727649128487) (lf 1116985074618007576) (lf 57727649128487) (lf 57727649128487)) (node (lf 14698569875) (lf 14765514844) (lf 14698569875) (lf 14698569875)) (node (lf 16712114419) (lf 111063962566726) (lf 16712114419) (lf 16712114419))) (node (node (lf 1206980094371930116) (lf 756694358065217564) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 62125695639569) (lf 8043645193033766928412) (lf 62125695639569) (lf 62125695639569)) (node (lf 1567320846287716380) (lf 93467883945996) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 114852675792889672658419804)) (node (node (lf 1243006692703223812) (lf 981891933633462330) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 102816351084699) (lf 9298122879135705120814) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906709733) (lf 13153894436) (lf 15906709733) (lf 15906709733)) (lf 3277077)) (node (node (lf 1826977) (lf 6862891436130552741904) (lf 1826977) (lf 1826977)) (node (lf 1035945575865442498) (lf 9396019212) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1941739) (lf 990895278289027120) (lf 1941739) (lf 1941739)) (lf 3260747))) (node (node (node (lf 13221601413) (lf 783715955024183312) (lf 13221601413) (lf 13221601413)) (node (lf 11342758024) (lf 981886979388424216) (lf 11342758024) (lf 11342758024)) (node (lf 120960373522580) (lf 6936642379230459625480) (lf 120960373522580) (lf 120960373522580)) (node (lf 7986896951) (lf 127558113624156) (lf 7986896951) (lf 7986896951))) (node (node (lf 5301723147) (lf 819747502097350696) (lf 5301723147) (lf 5301723147)) (node (lf 133603213598867) (lf 8855220874082240544808) (lf 133603213598867) (lf 133603213598867)) (node (lf 794719) (lf 81367081975828) (lf 794719) (lf 794719)) (lf 2023663)) (node (node (lf 5838921751) (lf 1080969474624847936) (lf 5838921751) (lf 5838921751)) (node (lf 1548475) (lf 9150593966940080570422) (lf 1548475) (lf 1548475)) (node (lf 16040911015) (lf 6936741474914936373286) (lf 16040911015) (lf 16040911015)) (lf 3227941)) (node (node (lf 4362346513) (lf 8264925050528321617936) (lf 4362346513) (lf 4362346513)) (node (lf 50033081278475) (lf 1564708) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449927727) (lf 1098999263142838320) (lf 7449927727) (lf 7449927727)) (lf 3178845))) (node (node (node (lf 1122313) (lf 1080953530431176720) (lf 1122313) (lf 1122313)) (node (lf 8633913991695749628042) (lf 1117010363385823256) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1108007568553853078) (lf 846751500763267080) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8121131065)) (node (node (lf 26940249612301) (lf 878307492130979886) (lf 26940249612301) (lf 26940249612301)) (node (lf 65424767508519) (lf 8855364989270316662824) (lf 65424767508519) (lf 65424767508519)) (node (lf 942181) (lf 120956211920916) (lf 942181) (lf 942181)) (lf 8657838145)) (node (node (lf 10537361547) (lf 1008923977362178134) (lf 10537361547) (lf 10537361547)) (node (lf 516143) (lf 9298140903429819285568) (lf 516143) (lf 516143)) (node (lf 136904835899561) (lf 107763280150566) (lf 136904835899561) (lf 136904835899561)) (lf 3211569)) (node (node (lf 1400995) (lf 9298023783451228373008) (lf 1400995) (lf 1400995)) (node (lf 13624713357) (lf 105015977410608) (lf 13624713357) (lf 13624713357)) (node (lf 13577380161132323242032) (lf 1098981670956531768) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3309923)))) (node (node (node (node (lf 1138821) (lf 3342709) (lf 1138821) (lf 1138821)) (node (lf 6715398561535624495238) (lf 1008892084880637976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1071978770998050958) (lf 990899682979577924) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662515) (lf 127555966140476) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403029131) (lf 107215269134360) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260774) (lf 6715398554930970476572) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029675210) (lf 120955406614536) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 16846315707)) (node (node (lf 10134659219) (lf 981884785264377910) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023577) (lf 8264979110216524578862) (lf 66524816023577) (lf 66524816023577)) (node (lf 8929278100447367282850) (lf 393252) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211529)) (node (node (lf 6936696433977169445004) (lf 819734300642705424) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1614019) (lf 105012487651336) (lf 1614019) (lf 1614019)) (node (lf 15772246187) (lf 120957688315946) (lf 15772246187) (lf 15772246187)) (lf 3506497))) (node (node (node (lf 1409359877) (lf 3539327) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061861) (lf 963865983540641816) (lf 31339370061861) (lf 31339370061861)) (node (lf 8929206034056095482002) (lf 15570108511) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007283) (lf 129755660517446) (lf 2007283) (lf 2007283))) (node (node (lf 1155211) (lf 864780749122306076) (lf 1155211) (lf 1155211)) (node (lf 11216124826914795094032) (lf 9298023790048298139676) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709890977949) (lf 9395699724) (lf 123709890977949) (lf 123709890977949)) (lf 9445872513900345131196)) (node (node (lf 10537312403) (lf 1080971125435793466) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150620029082) (lf 9150593962542034059310) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906676933) (lf 1062958370958917668) (lf 15906676933) (lf 15906676933)) (lf 3375389)) (node (node (lf 1237135) (lf 6420223621556246741008) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 882810540257738772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980517101) (lf 990899676335603760) (lf 16980517101) (lf 16980517101)) (lf 3490127))) (node (node (node (lf 2617319431) (lf 837759150552727568) (lf 2617319431) (lf 2617319431)) (node (lf 15570641032) (lf 963875879145439256) (lf 15570641032) (lf 15570641032)) (node (lf 134155184144532) (lf 74770549080072) (lf 134155184144532) (lf 134155184144532)) (node (lf 16712130803) (lf 134155988795496) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956871) (lf 927848736896958504) (lf 9731956871) (lf 9731956871)) (node (lf 16443138197) (lf 8855256902879259574312) (lf 16443138197) (lf 16443138197)) (node (lf 1843423) (lf 91269397528596) (lf 1843423) (lf 1843423)) (lf 1958079)) (node (node (lf 14429642887) (lf 1135012670153392192) (lf 14429642887) (lf 14429642887)) (node (lf 1581245) (lf 9150449853951027707962) (lf 1581245) (lf 1581245)) (node (lf 9076870068535266164902) (lf 846767993437683750) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162407)) (node (node (lf 12953329821) (lf 7084369458605781860368) (lf 12953329821) (lf 12953329821)) (node (lf 12175328519691862294538) (lf 127556167467044) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194319) (lf 107764085456946) (lf 16175194319) (lf 16175194319)) (lf 3342685))) (node (node (node (lf 2751668233) (lf 1134996725959720976) (lf 2751668233) (lf 2751668233)) (node (lf 15906349197) (lf 1117012562409111576) (lf 15906349197) (lf 15906349197)) (node (lf 6510272537) (lf 97865662087176) (lf 6510272537) (lf 6510272537)) (lf 1153058410315284712)) (node (node (lf 10035244966473436872712) (lf 981880387217866798) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 65424633159703) (lf 9150548923247225389096) (lf 65424633159703) (lf 65424633159703)) (node (lf 942187) (lf 91263223513124) (lf 942187) (lf 942187)) (lf 17249050817)) (node (node (lf 14698111115) (lf 1008926174237950042) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 9150666030031676768320) (lf 1564847) (lf 1564847)) (node (lf 1080992019110461608) (lf 115459861659686) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3277107)) (node (node (lf 10773348921001831055364) (lf 8855401004873196158992) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15906611397) (lf 1564720) (lf 15906611397) (lf 15906611397)) (node (lf 1153054011731837160) (lf 13556596792) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3244397)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 783718697226534936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12470512453668972421186) (lf 13289119814) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16309182643) (lf 9003056046445689634876) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476885643) (lf 123156241842200) (lf 11476885643) (lf 11476885643)) (node (lf 35737416622121) (lf 8043564128240474112028) (lf 35737416622121) (lf 35737416622121)) (node (lf 9224371956382669815962) (lf 8560235080896750436360) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9298289549712696230074)) (node (node (lf 12013723795) (lf 1135007172595253302) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 8855301942174068244526) (lf 1531963) (lf 1531963)) (node (lf 7047258181) (lf 11945787428) (lf 7047258181) (lf 7047258181)) (lf 3260685)) (node (node (lf 8117414155484147122316) (lf 963849490866044944) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 1004411577682149384) (lf 1613893) (lf 1613893)) (node (lf 68727060930661) (lf 846774590507466800) (lf 68727060930661) (lf 68727060930661)) (lf 3195205))) (node (node (node (lf 4630618117) (lf 105564055560256) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999397) (lf 1135002771930857496) (lf 57728185999397) (lf 57728185999397)) (node (lf 16443400389) (lf 16376127604) (lf 16443400389) (lf 16443400389)) (node (lf 16712114405) (lf 115462277578826) (lf 16712114405) (lf 16712114405))) (node (node (lf 1187981) (lf 981874339434151964) (lf 1187981) (lf 1187981)) (node (lf 11289920813158002606098) (lf 9298140883638609985564) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16980353243) (lf 108861046964236) (lf 16980353243) (lf 16980353243)) (lf 115457138689183988937637950)) (node (node (lf 1286293) (lf 927847087293972544) (lf 1286293) (lf 1286293)) (node (lf 35738222026781) (lf 9298276001523035996206) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274567) (lf 14764703780) (lf 7047274567) (lf 7047274567)) (lf 3522845)) (node (node (lf 1318945) (lf 8264898028930557345808) (lf 1318945) (lf 1318945)) (node (lf 860231) (lf 105014769303588) (lf 860231) (lf 860231)) (node (lf 1941733) (lf 13288128560) (lf 1941733) (lf 1941733)) (lf 3227987))) (node (node (node (lf 10134560903) (lf 927831143100301328) (lf 10134560903) (lf 10134560903)) (node (lf 90068884532267569981440010) (lf 1116998268757737496) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7986667591) (lf 1044909887320260616) (lf 7986667591) (lf 7986667591)) (lf 16577880279)) (node (node (lf 13892706443) (lf 1080956277062172707) (lf 13892706443) (lf 13892706443)) (node (lf 134153036513428) (lf 8855274917277769089064) (lf 134153036513428) (lf 134153036513428)) (node (lf 1843297) (lf 9932505108) (lf 1843297) (lf 1843297)) (lf 8658067569)) (node (node (lf 3825410069) (lf 1008919577168183374) (lf 3825410069) (lf 3825410069)) (node (lf 16980123837) (lf 9298167921729048674362) (lf 16980123837) (lf 16980123837)) (node (lf 7584161833) (lf 11140530214) (lf 7584161833) (lf 7584161833)) (lf 3408169)) (node (node (lf 15101075617) (lf 7084387473004291375120) (lf 15101075617) (lf 15101075617)) (node (lf 13893197963) (lf 12819152934) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 129754318340146) (lf 16040911055) (lf 16040911055)) (lf 3473761))) (node (node (node (lf 756683911430455428) (lf 92361661374488) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129754989936780) (lf 1135030259721961496) (lf 129754989936780) (lf 129754989936780)) (node (lf 991329) (lf 9127264264) (lf 991329) (lf 991329)) (lf 140754200477928)) (node (node (lf 79724123619464) (lf 1080959575597277230) (lf 79724123619464) (lf 79724123619464)) (node (lf 1107989974220161190) (lf 9298140890235679752232) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1990885) (lf 990883183660941348) (lf 1990885) (lf 1990885)) (lf 17248952545)) (node (node (lf 51129237069837) (lf 1135026965952036954) (lf 51129237069837) (lf 51129237069837)) (node (lf 96718788228421268288241696) (lf 8855446079352376918102) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925227) (lf 134151559610406) (lf 1925227) (lf 1925227)) (lf 3277113)) (node (node (lf 30239724216359) (lf 9150593946049359642640) (lf 30239724216359) (lf 30239724216359)) (node (lf 129757137682628) (lf 134153237332016) (lf 129757137682628) (lf 129757137682628)) (node (lf 140753663525096) (lf 15838576696) (lf 140753663525096) (lf 140753663525096)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3506545) (lf 155653) (lf 155653)) (node (lf 100617059377319) (lf 756690501989793816) (lf 100617059377319) (lf 100617059377319)) (node (lf 129757137633420) (lf 882810542942093372) (lf 129757137633420) (lf 129757137633420)) (node (lf 7852679219) (lf 108864268189756) (lf 7852679219) (lf 7852679219))) (node (node (lf 92368641532036) (lf 107214061027352) (lf 92368641532036) (lf 92368641532036)) (node (lf 25841409253391) (lf 6862945485923151052828) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133398278219) (lf 8560136001704948105224) (lf 51133398278219) (lf 51133398278219)) (lf 8389615675)) (node (node (lf 1543675923) (lf 1135002774548742190) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558553) (lf 9298239969427482083368) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892547) (lf 909820588183601188) (lf 1892547) (lf 1892547)) (lf 3219847)) (node (node (lf 51131384569869) (lf 1135030262339436640) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231151776) (lf 9298276025712291807322) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16846266603) (lf 97867943788586) (lf 16846266603) (lf 16846266603)) (lf 3522875))) (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 963862685005709336) (lf 57727112241189) (lf 57727112241189)) (node (lf 16309215443) (lf 14093533247) (lf 16309215443) (lf 16309215443)) (node (lf 1675405039932162148) (lf 129755526299716) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1206973497100812292) (lf 136347495456792) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 62125695688721) (lf 9150404801462079504412) (lf 62125695688721) (lf 62125695688721)) (node (lf 68725987057693) (lf 846753699786424332) (lf 68725987057693) (lf 68725987057693)) (lf 68727329366077)) (node (node (lf 15944596496403) (lf 927848738104918074) (lf 15944596496403) (lf 15944596496403)) (node (lf 94905178124558541550665754) (lf 8265105211006091182126) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564549) (lf 990895278289027108) (lf 7852564549) (lf 7852564549)) (lf 3490065)) (node (node (lf 1319063) (lf 1134986279256260624) (lf 1319063) (lf 1319063)) (node (lf 5839118407) (lf 882810539720867852) (lf 5839118407) (lf 5839118407)) (node (lf 16175177963) (lf 127550328602672) (lf 16175177963) (lf 16175177963)) (lf 3211591))) (node (node (node (lf 10000343173) (lf 734172510832263184) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999369) (lf 1080963973643681816) (lf 57728185999369) (lf 57728185999369)) (node (lf 16443482261) (lf 630578717038575624) (lf 16443482261) (lf 16443482261)) (node (lf 2023543) (lf 120960372670546) (lf 2023543) (lf 2023543))) (node (node (lf 1140973575) (lf 1116999920441557020) (lf 1140973575) (lf 1140973575)) (node (lf 12550824083) (lf 9298275991627431346204) (lf 12550824083) (lf 12550824083)) (node (lf 2072797) (lf 129751768203276) (lf 2072797) (lf 2072797)) (lf 2105535)) (node (node (lf 3691192343) (lf 981891934036115520) (lf 3691192343) (lf 3691192343)) (node (lf 12953559227) (lf 8265069186607118663734) (lf 12953559227) (lf 12953559227)) (node (lf 15638257863) (lf 1062964968028782628) (lf 15638257863) (lf 15638257863)) (lf 3522847)) (node (node (lf 2214797329) (lf 7084333429808762830864) (lf 2214797329) (lf 2214797329)) (node (lf 7046995977) (lf 107764957872164) (lf 7046995977) (lf 7046995977)) (node (lf 7584211023) (lf 15838576688) (lf 7584211023) (lf 7584211023)) (lf 3359067))) (node (node (node (lf 11208417415) (lf 981891930814890000) (lf 11208417415) (lf 11208417415)) (node (lf 15772115115) (lf 1117005965339246616) (lf 15772115115) (lf 15772115115)) (node (lf 1108007568553951430) (lf 93467615510536) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2039929)) (node (node (lf 9346855575561) (lf 864786790262095907) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772796967) (lf 9150449844055423057960) (lf 31339772796967) (lf 31339772796967)) (node (lf 140752589668512) (lf 108861583835156) (lf 140752589668512) (lf 140752589668512)) (lf 8658034753)) (node (node (lf 6107144219) (lf 1135020366734786638) (lf 6107144219) (lf 6107144219)) (node (lf 532543) (lf 8855401031261475225664) (lf 532543) (lf 532543)) (node (lf 136904835915945) (lf 8117414160427787976742) (lf 136904835915945) (lf 136904835915945)) (lf 3326251)) (node (node (lf 352291) (lf 8265006115321614434320) (lf 352291) (lf 352291)) (node (lf 8634058124478159274122) (lf 11409285162) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722695729) (lf 945859281344233528) (lf 62129722695729) (lf 62129722695729)) (lf 3195235)))) (node (node (node (node (lf 286739) (lf 3228021) (lf 286739) (lf 286739)) (node (lf 127005875314855) (lf 864776894657298456) (lf 127005875314855) (lf 127005875314855)) (node (lf 12322920488879339913230) (lf 13154902084) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577896691) (lf 111063291478076) (lf 16577896691) (lf 16577896691))) (node (node (lf 5033271307) (lf 105557411520536) (lf 5033271307) (lf 5033271307)) (node (lf 96218744414351) (lf 8264898035527627112476) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357895706) (lf 108860778528776) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16980599003)) (node (node (lf 5570224147) (lf 878307492667850806) (lf 5570224147) (lf 5570224147)) (node (lf 66524279136281) (lf 8855256906177794457646) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925283) (lf 3758489636) (lf 1925283) (lf 1925283)) (lf 3318163)) (node (node (lf 85837127663781805736280076) (lf 702640708586242064) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 105012487553032) (lf 581699) (lf 581699)) (node (lf 16040943787) (lf 108863060230186) (lf 16040943787) (lf 16040943787)) (lf 3408193))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 1134999473395925016) (lf 31338833174537) (lf 31338833174537)) (node (lf 16309182611) (lf 14764728412) (lf 16309182611) (lf 16309182611)) (node (lf 16712114419) (lf 115462009143366) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731940491) (lf 783715955829489692) (lf 9731940491) (lf 9731940491)) (node (lf 62126769446929) (lf 8265006121918684200988) (lf 62126769446929) (lf 62126769446929)) (node (lf 1567320846489067548) (lf 76969572433932) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 114852675792889672658288700)) (node (node (lf 1243008891726479364) (lf 1008908582051905594) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 138001260109995) (lf 9150566940944269787182) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443580645) (lf 13288128548) (lf 16443580645) (lf 16443580645)) (lf 3293461)) (node (node (lf 1269911) (lf 7084252365015470014480) (lf 1269911) (lf 1269911)) (node (lf 963883583311200390) (lf 1062954524816015372) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175177957) (lf 1062952873400696880) (lf 16175177957) (lf 16175177957)) (lf 3293515))) (node (node (node (lf 13221666949) (lf 878297594512916496) (lf 13221666949) (lf 13221666949)) (node (lf 15570641062) (lf 1080966172666970136) (lf 15570641062) (lf 15570641062)) (node (lf 134155184259220) (lf 81372987424776) (lf 134155184259220) (lf 134155184259220)) (node (lf 7986798679) (lf 129757136912476) (lf 7986798679) (lf 7986798679))) (node (node (lf 5301723143) (lf 837761900606865448) (lf 5301723143) (lf 5301723143)) (node (lf 8929061901273685835922) (lf 9150368779262130241576) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778331) (lf 81367618846740) (lf 778331) (lf 778331)) (lf 2023647)) (node (node (lf 12282159251) (lf 1080971125838446656) (lf 12282159251) (lf 12282159251)) (node (lf 16980091067) (lf 9298239977124063477814) (lf 16980091067) (lf 16980091067)) (node (lf 16577781959) (lf 8707628905994274553894) (lf 16577781959) (lf 16577781959)) (lf 3260709)) (node (node (lf 6509830161) (lf 8855220860888101011472) (lf 6509830161) (lf 6509830161)) (node (lf 12175328519692063694914) (lf 778276) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449731119) (lf 1099008059235991600) (lf 7449731119) (lf 7449731119)) (lf 3244381))) (node (node (node (lf 22541666230281) (lf 1080971122617221136) (lf 22541666230281) (lf 22541666230281)) (node (lf 12684976269) (lf 1135024762163740696) (lf 12684976269) (lf 12684976269)) (node (lf 9076798001593970114710) (lf 9127198728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8121032761)) (node (node (lf 82208726765350394861289480) (lf 927837191689322542) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 30239992635415) (lf 9150512894450206359592) (lf 30239992635415) (lf 30239992635415)) (node (lf 827459) (lf 127553281785876) (lf 827459) (lf 827459)) (lf 17249050873)) (node (node (lf 12550643867) (lf 1080981569252753494) (lf 12550643867) (lf 12550643867)) (node (lf 1581247) (lf 8855446067257749012544) (lf 1581247) (lf 1581247)) (node (lf 136905372803241) (lf 8707745999584586399782) (lf 136905372803241) (lf 136905372803241)) (lf 3244337)) (node (node (lf 1466531) (lf 8265069165716397735952) (lf 1466531) (lf 1466531)) (node (lf 15906611403) (lf 103360468844592) (lf 15906611403) (lf 15906611403)) (node (lf 13577380161132323209264) (lf 891820483057057848) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3342691)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 8486322024707362447522) (lf 1080949679992307736) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1071978770998018190) (lf 1044942872669577284) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880243) (lf 129754989428796) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476770955) (lf 113262784528408) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260750) (lf 7084333436405832597532) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8191345281055680184474) (lf 127552476479496) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 16846250203)) (node (node (lf 10403094675) (lf 1008906383028650038) (lf 10403094675) (lf 10403094675)) (node (lf 66524279021593) (lf 9150422825756193669166) (lf 66524279021593) (lf 66524279021593)) (node (lf 1876069) (lf 120952453464100) (lf 1876069) (lf 1876069)) (lf 3178765)) (node (node (lf 8117288054694580748428) (lf 837748699420622864) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630403) (lf 860285394489851912) (lf 1630403) (lf 1630403)) (node (lf 9224444023324234301610) (lf 127554758180906) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522881))) (node (node (node (lf 2483101701) (lf 92369916026920) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 1008901980485435416) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832787653) (lf 15571083368) (lf 14832787653) (lf 14832787653)) (node (lf 16980582645) (lf 134153707094086) (lf 16980582645) (lf 16980582645))) (node (node (lf 9731940485) (lf 878307490923020316) (lf 9731940485) (lf 9731940485)) (node (lf 11216124835161333678096) (lf 8265105201110486532124) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1810651) (lf 103363488743436) (lf 1810651) (lf 1810651)) (lf 9445872513899808129212)) (node (node (lf 1220755) (lf 1116994973108994106) (lf 1220755) (lf 1220755)) (node (lf 9224227824150619963546) (lf 9298167915131978907694) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443547845) (lf 13556596772) (lf 16443547845) (lf 16443547845)) (lf 3391773)) (node (node (lf 1564823) (lf 6715371526736136437776) (lf 1564823) (lf 1564823)) (node (lf 581701) (lf 12819005460) (lf 581701) (lf 581701)) (node (lf 1974509) (lf 1044942872669356080) (lf 1974509) (lf 1974509)) (lf 3539279))) (node (node (node (lf 4764803079) (lf 878304191582781456) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 981890277923356696) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 882780298319003656) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 134156257230956) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745239183) (lf 981877088682983464) (lf 11745239183) (lf 11745239183)) (node (lf 16443220117) (lf 9150404808059149271080) (lf 16443220117) (lf 16443220117)) (node (lf 1827035) (lf 93468420816916) (lf 1827035) (lf 1827035)) (lf 9445859000902036996286)) (node (node (lf 14429905047) (lf 1135014321366990912) (lf 14429905047) (lf 14429905047)) (node (lf 12953559197) (lf 8265123232001670463546) (lf 12953559197) (lf 12953559197)) (node (lf 1908841) (lf 11140464678) (lf 1908841) (lf 1908841)) (lf 3211559)) (node (node (lf 15100813469) (lf 8264961079325340647440) (lf 15100813469) (lf 15100813469)) (node (lf 99740291233317385788735498) (lf 129755190755364) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194287) (lf 108863597101106) (lf 16175194287) (lf 16175194287)) (lf 3318163))) (node (node (node (lf 79790579942186610048679940) (lf 1135014318145765392) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12617859212) (lf 1135026961187029016) (lf 12617859212) (lf 12617859212)) (node (lf 991319) (lf 846751500763332616) (lf 991319) (lf 991319)) (lf 1153058410315284712)) (node (node (lf 79724190736521) (lf 1008901984982138926) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730988573316399126) (lf 9298122875837170237480) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 106994141370981130044981282) (lf 846767993437601828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17249018097)) (node (node (lf 14698373275) (lf 1008926176385433690) (lf 14698373275) (lf 14698373275)) (node (lf 1581121) (lf 9298239982621621616704) (lf 1581121) (lf 1581121)) (node (lf 1117020816129425576) (lf 120957419880486) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3424567)) (node (node (lf 10773348921001831055364) (lf 9150548910053085855760) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14832672909) (lf 778288) (lf 14832672909) (lf 14832672909)) (node (lf 132507124990184) (lf 14093533240) (lf 132507124990184) (lf 132507124990184)) (lf 3260781)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 819747494782369816) (lf 1384489) (lf 1384489)) (node (lf 12470404365078690807826) (lf 13288333382) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9224480056519836713138) (lf 108864805060676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624500363) (lf 123158389325848) (lf 13624500363) (lf 13624500363)) (node (lf 26941189333009) (lf 8264925057125391384604) (lf 26941189333009) (lf 26941189333009)) (node (lf 1810525) (lf 8560280116893024223240) (lf 1810525) (lf 1810525)) (lf 2072701)) (node (node (lf 12013756563) (lf 1135014320695902262) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 9150449847353957941294) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258149) (lf 103358120001572) (lf 7047258149) (lf 7047258149)) (lf 3293453)) (node (node (lf 8117414157133615890572) (lf 981863889643962384) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1459221259480481796) (lf 12818907144) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1639371844329750628) (lf 11945787440) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3227973))) (node (node (node (lf 2483200005) (lf 79167186206736) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 837769590141796376) (lf 57727112224777) (lf 57727112224777)) (node (lf 14161584277) (lf 16375513183) (lf 14161584277) (lf 14161584277)) (node (lf 2040053) (lf 120959835799626) (lf 2040053) (lf 2040053))) (node (node (lf 10537246853) (lf 981891931620196380) (lf 10537246853) (lf 10537246853)) (node (lf 11289920815357025861650) (lf 8855446047466539712540) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1843421) (lf 111060070252556) (lf 1843421) (lf 1843421)) (lf 2105595)) (node (node (lf 1220741) (lf 927848738507571264) (lf 1220741) (lf 1220741)) (node (lf 68723839311931) (lf 7084387493895012302902) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274535) (lf 15570108452) (lf 7047274535) (lf 7047274535)) (lf 3359007)) (node (node (lf 2214830105) (lf 8855193839290336739344) (lf 2214830105) (lf 2214830105)) (node (lf 581641) (lf 12818186276) (lf 581641) (lf 581641)) (node (lf 2072813) (lf 13556596784) (lf 2072813) (lf 2072813)) (lf 3277139))) (node (node (node (lf 11208302727) (lf 927848735286345744) (lf 11208302727) (lf 11208302727)) (node (lf 12550791339) (lf 1135012667535654936) (lf 12550791339) (lf 12550791339)) (node (lf 5839052823) (lf 747672308692598792) (lf 5839052823) (lf 5839052823)) (lf 16577880247)) (node (node (lf 11745222791) (lf 1080956280485314600) (lf 11745222791) (lf 11745222791)) (node (lf 16376021140) (lf 9297996775047603634216) (lf 16376021140) (lf 16376021140)) (node (lf 12987084341976450695200) (lf 846758097833099284) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8658067553)) (node (node (lf 3825410057) (lf 1008919579315667022) (lf 3825410057) (lf 3825410057)) (node (lf 139101174472861) (lf 9298239979323086733370) (lf 139101174472861) (lf 139101174472861)) (node (lf 8121032745) (lf 1044926379994841126) (lf 8121032745) (lf 8121032745)) (lf 3457321)) (node (node (lf 1008911880453062800) (lf 8264979093723850162192) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15772377291) (lf 11140849702) (lf 15772377291) (lf 15772377291)) (node (lf 16040911023) (lf 134152364916786) (lf 16040911023) (lf 16040911023)) (lf 3490145))) (node (node (node (lf 79174032212100) (lf 92363473354776) (lf 79174032212100) (lf 79174032212100)) (node (lf 15839232140) (lf 1117024657037197336) (lf 15839232140) (lf 15839232140)) (node (lf 794649) (lf 1044909887320424456) (lf 794649) (lf 794649)) (lf 140754200461544)) (node (node (lf 87970662170764) (lf 1080971124630487086) (lf 87970662170764) (lf 87970662170764)) (node (lf 1107989974220161174) (lf 8855446054063609479208) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1876163) (lf 1044926379994693668) (lf 1876163) (lf 1876163)) (lf 17248952513)) (node (node (lf 51129505521685) (lf 1080987066810892384) (lf 51129505521685) (lf 51129505521685)) (node (lf 96718788228421268288176160) (lf 9150593984532266614870) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315742795) (lf 8707854085975643488294) (lf 7315742795) (lf 7315742795)) (lf 3326265)) (node (node (lf 88858040197222780681601030) (lf 9298167898639304491024) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120959836651660) (lf 882810542271004722) (lf 120959836651660) (lf 120959836651660)) (node (lf 1990771) (lf 16375513144) (lf 1990771) (lf 1990771)) (lf 3375473))))) (node (node (node (node (node (lf 548869) (lf 3539313) (lf 548869) (lf 548869)) (node (lf 96218610196615) (lf 783712100156669976) (lf 96218610196615) (lf 96218610196615)) (node (lf 1695823) (lf 12819333180) (lf 1695823) (lf 1695823)) (node (lf 7986896947) (lf 8117459208518689669180) (lf 7986896947) (lf 7986896947))) (node (node (lf 1138699) (lf 107214597963800) (lf 1138699) (lf 1138699)) (node (lf 61026049810471) (lf 7084306414808068325404) (lf 61026049810471) (lf 61026049810471)) (node (lf 67626206978123) (lf 7305793433487435923464) (lf 67626206978123) (lf 67626206978123)) (lf 8255135803)) (node (node (lf 1812111379) (lf 837769597188259894) (lf 1812111379) (lf 1812111379)) (node (lf 66524816023607) (lf 9298275998224501112872) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892515) (lf 11408850980) (lf 1892515) (lf 1892515)) (lf 3260675)) (node (node (lf 85835946946058649289785356) (lf 1135030264486920288) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 140750441922720) (lf 9150666047623862812768) (lf 140750441922720) (lf 140750441922720)) (node (lf 15906726091) (lf 11408965674) (lf 15906726091) (lf 15906726091)) (lf 3326269))) (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 31339370061863) (lf 1008898681950502936) (lf 31339370061863) (lf 31339370061863)) (node (lf 14430134419) (lf 14094426194) (lf 14430134419) (lf 14430134419)) (node (lf 1675407238955417700) (lf 134153572876356) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1206980094371930122) (lf 136352529055768) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 35737416572945) (lf 8264979100320919928860) (lf 35737416572945) (lf 35737416572945)) (node (lf 1567320846489067610) (lf 909804095509135372) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 68727329235005)) (node (node (lf 15944596496389) (lf 963872585778118714) (lf 15944596496389) (lf 15944596496389)) (node (lf 94905178124558541550600218) (lf 8855401021365870575662) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564517) (lf 1044938474622779428) (lf 7852564517) (lf 7852564517)) (lf 3522833)) (node (node (lf 1319055) (lf 6198808649475800924176) (lf 1319055) (lf 1319055)) (node (lf 98531217821735768159698950) (lf 909832137485139980) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177963) (lf 129749620293680) (lf 16175177963) (lf 16175177963)) (lf 3162443))) (node (node (node (lf 13221568645) (lf 878287698908119056) (lf 13221568645) (lf 13221568645)) (node (lf 89464347826474012186542088) (lf 1116992771199516696) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 16443285653) (lf 76974940848136) (lf 16443285653) (lf 16443285653)) (node (lf 8121147479) (lf 129756465823826) (lf 8121147479) (lf 8121147479))) (node (node (lf 3154255887) (lf 1134996726765027356) (lf 3154255887) (lf 3154255887)) (node (lf 16308986035) (lf 7084333443002902364200) (lf 16308986035) (lf 16308986035)) (node (lf 1810589) (lf 134149814779916) (lf 1810589) (lf 1810589)) (lf 2056439)) (node (node (lf 5838675991) (lf 1008911880586788928) (lf 5838675991) (lf 5838675991)) (node (lf 12953559227) (lf 8265105215404137693238) (lf 12953559227) (lf 12953559227)) (node (lf 15638257831) (lf 1062970465587003428) (lf 15638257831) (lf 15638257831)) (lf 3178789)) (node (node (lf 4362346521) (lf 7895990169053459496976) (lf 4362346521) (lf 4362346521)) (node (lf 860169) (lf 108864469516324) (lf 860169) (lf 860169)) (node (lf 7584210991) (lf 16375513136) (lf 7584210991) (lf 7584210991)) (lf 3391835))) (node (node (node (lf 13355901063) (lf 1008895936393117712) (lf 13355901063) (lf 13355901063)) (node (lf 15771984011) (lf 1008923970718318616) (lf 15771984011) (lf 15771984011)) (node (lf 999917328870719638) (lf 801715503818473480) (lf 999917328870719638) (lf 999917328870719638)) (lf 8121131113)) (node (node (lf 26939175854093) (lf 864786796906020910) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339772796951) (lf 9298023796645367906344) (lf 31339772796951) (lf 31339772796951)) (node (lf 843877) (lf 111060607123476) (lf 843877) (lf 843877)) (lf 8657969249)) (node (node (lf 6107389979) (lf 1135020368882270286) (lf 6107389979) (lf 6107389979)) (node (lf 516155) (lf 8265123235300205346880) (lf 516155) (lf 516155)) (node (lf 136905372803301) (lf 8560136018197622521894) (lf 136905372803301) (lf 136905372803301)) (lf 3359023)) (node (node (lf 417827) (lf 8855301925681393827856) (lf 417827) (lf 417827)) (node (lf 14832722117) (lf 105015306240048) (lf 14832722117) (lf 14832722117)) (node (lf 13577380161132323242088) (lf 990895278289027128) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3228003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 963856087935844376) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071978770998051014) (lf 13154115652) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846332147) (lf 115461338054716) (lf 16846332147) (lf 16846332147))) (node (node (lf 5033517067) (lf 105564055535640) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971431) (lf 8855193845887406506012) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510733439179) (lf 111059801817096) (lf 121510733439179) (lf 121510733439179)) (lf 16980598971)) (node (node (lf 3422773267) (lf 927841589735833654) (lf 3422773267) (lf 3422773267)) (node (lf 35737953443865) (lf 9297978763947629002798) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990851) (lf 103358119936036) (lf 1990851) (lf 1990851)) (lf 3326211)) (node (node (lf 86322065875085) (lf 756683904919994384) (lf 86322065875085) (lf 86322065875085)) (node (lf 614467) (lf 1004393985495842824) (lf 614467) (lf 614467)) (node (lf 16846250187) (lf 111062083518506) (lf 16846250187) (lf 16846250187)) (lf 3440961))) (node (node (node (lf 1089541) (lf 3441023) (lf 1089541) (lf 1089541)) (node (lf 57728185999399) (lf 837765192095219736) (lf 57728185999399) (lf 57728185999399)) (node (lf 133605361377491) (lf 14967079004) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980549875) (lf 120959567364166) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731940491) (lf 819744752848519196) (lf 9731940491) (lf 9731940491)) (node (lf 11215908654132681310224) (lf 8855301932278463594524) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15101305051) (lf 882782497342357516) (lf 15101305051) (lf 15101305051)) (lf 114852675792889672121417788)) (node (node (lf 1243008891927830532) (lf 1008913531397734458) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 7010609527555859234970) (lf 9298140893534214635566) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15638241477) (lf 945864778902454308) (lf 15638241477) (lf 15638241477)) (lf 3326229)) (node (node (lf 1269903) (lf 8264843985735028801552) (lf 1269903) (lf 1269903)) (node (lf 1035941177349128326) (lf 105013292859412) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177957) (lf 1098981670956531760) (lf 16175177957) (lf 16175177957)) (lf 3359055))) (node (node (node (lf 882786900221427845) (lf 819744752043212816) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 127554691580040) (lf 1116994970222805016) (lf 127554691580040) (lf 127554691580040)) (node (lf 134154513055892) (lf 747672307484622856) (lf 134154513055892) (lf 134154513055892)) (node (lf 7986798647) (lf 134155183489116) (lf 7986798647) (lf 7986798647))) (node (node (lf 5301985295) (lf 878304193193394216) (lf 5301985295) (lf 5301985295)) (node (lf 12685041813) (lf 7084369471799921393704) (lf 12685041813) (lf 12685041813)) (node (lf 778327) (lf 846758097832935444) (lf 778327) (lf 778327)) (lf 2023615)) (node (node (lf 14429642899) (lf 1116998271643877440) (lf 14429642899) (lf 14429642899)) (node (lf 12685107357) (lf 8265006138411358617658) (lf 12685107357) (lf 12685107357)) (node (lf 16577781927) (lf 801731996492890150) (lf 16577781927) (lf 16577781927)) (lf 3309861)) (node (node (lf 6510092321) (lf 9150368766067990708240) (lf 6510092321) (lf 6510092321)) (node (lf 12175256455500754599946) (lf 115461539381284) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194347) (lf 846774590507515954) (lf 16175194347) (lf 16175194347)) (lf 3277149))) (node (node (node (lf 1677860873) (lf 1116982327450206224) (lf 1677860873) (lf 1677860873)) (node (lf 15906349227) (lf 1008926169741606936) (lf 15906349227) (lf 15906349227)) (node (lf 794711) (lf 990866690986606600) (lf 794711) (lf 794711)) (lf 136905775554793)) (node (node (lf 10035172900632860393480) (lf 963865988708352046) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 65424633258023) (lf 8265105207707556298792) (lf 65424633258023) (lf 65424633258023)) (node (lf 876647) (lf 129752305074196) (lf 876647) (lf 876647)) (lf 17249050865)) (node (node (lf 14698127515) (lf 1117010368419266646) (lf 14698127515) (lf 14698127515)) (node (lf 1564859) (lf 9150593972437638709312) (lf 1564859) (lf 1564859)) (node (lf 1117024664621465828) (lf 108862791794726) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3162419)) (node (node (lf 1315073083908046852) (lf 9150512881256066826256) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 14832722061) (lf 107764957872176) (lf 14832722061) (lf 14832722061)) (node (lf 132507192107241) (lf 13153894456) (lf 132507192107241) (lf 132507192107241)) (lf 3211625)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1116978477548142616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092016033906830) (lf 1062957277017636932) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 134153036005436) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624254603) (lf 117658683621400) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664227982) (lf 7600842270470639566876) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956933029675162) (lf 129751499767816) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16846250171)) (node (node (lf 12013707411) (lf 1008913531129298998) (lf 12013707411) (lf 12013707411)) (node (lf 11511308765289750265880) (lf 7896071250339426730030) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 7315726437) (lf 127550328537124) (lf 7315726437) (lf 7315726437)) (lf 3195149)) (node (node (lf 8117414157133615939732) (lf 864770297587499024) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663171) (lf 882780300131205128) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 129753781469226) (lf 1941613) (lf 1941613)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 95668450910254) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128485) (lf 1080959575597105176) (lf 57727649128485) (lf 57727649128485)) (node (lf 16443482323) (lf 15839256684) (lf 16443482323) (lf 16443482323)) (node (lf 16980582645) (lf 8560280150977884684358) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537279629) (lf 927831143905607708) (lf 10537279629) (lf 10537279629)) (node (lf 1466419) (lf 9150548916650155622428) (lf 1466419) (lf 1466419)) (node (lf 16980353243) (lf 8560136003903971360780) (lf 16980353243) (lf 16980353243)) (lf 9335178535360133824700)) (node (node (lf 10537312389) (lf 1135009371618508858) (lf 10537312389) (lf 10537312389)) (node (lf 9224227823600260169882) (lf 9150666020136072118318) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1099008067021611204) (lf 1062960569982205988) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3473693)) (node (node (lf 1564815) (lf 6862945479326081286160) (lf 1564815) (lf 1564815)) (node (lf 7047012421) (lf 9932890132) (lf 7047012421) (lf 7047012421)) (node (lf 16980484325) (lf 1062957271447273520) (lf 16980484325) (lf 16980484325)) (lf 3162451))) (node (node (node (lf 4765048839) (lf 864780748316999696) (lf 4765048839) (lf 4765048839)) (node (lf 10994736874783047434250) (lf 1008911876090232856) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5839151175) (lf 891787497707962376) (lf 5839151175) (lf 5839151175)) (lf 16712130775)) (node (node (lf 13892722831) (lf 1008898686447255592) (lf 13892722831) (lf 13892722831)) (node (lf 12617924756) (lf 7084387486198430908456) (lf 12617924756) (lf 12617924756)) (node (lf 1827031) (lf 882786895388868628) (lf 1827031) (lf 1827031)) (lf 2105473)) (node (node (lf 31337759285257) (lf 963883583041880142) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980123837) (lf 9150566947541339553850) (lf 16980123837) (lf 16980123837)) (node (lf 8121098345) (lf 990883183661023270) (lf 8121098345) (lf 8121098345)) (lf 3227943)) (node (node (lf 12953329809) (lf 8855256889685120040976) (lf 12953329809) (lf 12953329809)) (node (lf 14698537163) (lf 134153237332004) (lf 14698537163) (lf 14698537163)) (node (lf 16040943823) (lf 115460666966066) (lf 16040943823) (lf 16040943823)) (lf 3375457))) (node (node (node (lf 92918464454791) (lf 89620666875928) (lf 92918464454791) (lf 92918464454791)) (node (lf 15839232170) (lf 1080987063388209176) (lf 15839232170) (lf 15839232170)) (node (lf 712729) (lf 882780298319167496) (lf 712729) (lf 712729)) (lf 140754200477940)) (node (node (lf 88520417976457) (lf 1080959575597105187) (lf 88520417976457) (lf 88520417976457)) (node (lf 135801968418983) (lf 8265123222106065813544) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892581) (lf 909818389160312868) (lf 1892581) (lf 1892581)) (lf 17249018081)) (node (node (lf 8043618171440365453450) (lf 1080983768276009050) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222010417) (lf 9298276011418640646208) (lf 35738222010417) (lf 35738222010417)) (node (lf 1117024664621465768) (lf 127554489745446) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3178809)) (node (node (lf 1315106069256880132) (lf 9150566924451595370512) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15906414733) (lf 115461539381296) (lf 15906414733) (lf 15906414733)) (node (lf 140753663541484) (lf 14764703800) (lf 140753663541484) (lf 140753663541484)) (lf 3309933)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 837761893560287256) (lf 26940786663461) (lf 26940786663461)) (node (lf 12470512451469747699730) (lf 14966898758) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2007157) (lf 115461874925636) (lf 2007157) (lf 2007157))) (node (node (lf 7453250302387237781643) (lf 131952334995480) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688745) (lf 8855220867485170778140) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725987057755) (lf 666609713886167052) (lf 68725987057755) (lf 68725987057755)) (lf 68727732019293)) (node (node (lf 14161436819) (lf 864793393975787578) (lf 14161436819) (lf 14161436819)) (node (lf 32439015923739) (lf 9298023799943902789678) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852630117) (lf 458788) (lf 7852630117) (lf 7852630117)) (lf 3326221)) (node (node (lf 270363) (lf 1008885487810838544) (lf 270363) (lf 270363)) (node (lf 1876165) (lf 9127583752) (lf 1876165) (lf 1876165)) (node (lf 1639378441600868458) (lf 107756703383600) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3260741))) (node (node (node (lf 4630683653) (lf 89619861536784) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061833) (lf 864791188308672536) (lf 31339370061833) (lf 31339370061833)) (node (lf 16443400341) (lf 1062964973599031378) (lf 16443400341) (lf 16443400341)) (node (lf 16980549861) (lf 127556905664586) (lf 16980549861) (lf 16980549861))) (node (node (lf 1155205) (lf 1008895937198424092) (lf 1155205) (lf 1155205)) (node (lf 12550856883) (lf 9150593952646429409308) (lf 12550856883) (lf 12550856883)) (node (lf 16980386013) (lf 115458116829196) (lf 16980386013) (lf 16980386013)) (lf 2105591)) (node (node (lf 1237015) (lf 963875884313002048) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 8265006136212335362102) (lf 68723570860061) (lf 68723570860061)) (node (lf 6912794663) (lf 15838576676) (lf 6912794663) (lf 6912794663)) (lf 3408159)) (node (node (lf 2214830097) (lf 9150341744470226436112) (lf 2214830097) (lf 2214830097)) (node (lf 7047012361) (lf 105015306240036) (lf 7047012361) (lf 7047012361)) (node (lf 1957999) (lf 14093533232) (lf 1957999) (lf 1957999)) (lf 3293523))) (node (node (node (lf 13355786375) (lf 963859940119330832) (lf 13355786375) (lf 13355786375)) (node (lf 11745452171) (lf 963883575726948376) (lf 11745452171) (lf 11745452171)) (node (lf 65426781003847) (lf 91268592222216) (lf 65426781003847) (lf 65426781003847)) (lf 16577781975)) (node (node (lf 13892706439) (lf 1134999476013858856) (lf 13892706439) (lf 13892706439)) (node (lf 134153036513428) (lf 7600923341861002149928) (lf 134153036513428) (lf 134153036513428)) (node (lf 140752589668572) (lf 9932570644) (lf 140752589668572) (lf 140752589668572)) (lf 8658067521)) (node (node (lf 84626873552489231146975240) (lf 1080977171206242382) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1548445) (lf 8265069192104676802624) (lf 1548445) (lf 1548445)) (node (lf 108807751488355205487820840) (lf 7231970444888118886438) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3162411)) (node (node (lf 1335331) (lf 8855274904083629555728) (lf 1335331) (lf 1335331)) (node (lf 14698504331) (lf 882810541734133802) (lf 14698504331) (lf 14698504331)) (node (lf 16040714415) (lf 882808885621522488) (lf 16040714415) (lf 16040714415)) (lf 3514795))) (node (node (node (lf 756683911430455428) (lf 95660598911000) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1433647) (lf 1135039055815114776) (lf 1433647) (lf 1433647)) (node (lf 8120967193) (lf 7231970428395444469768) (lf 8120967193) (lf 8120967193)) (lf 2056315)) (node (node (lf 87970662170760) (lf 1116988373152940067) (lf 87970662170760) (lf 87970662170760)) (node (lf 1107989974220062870) (lf 9150593959243499175976) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1876131) (lf 1062940778772611108) (lf 1876131) (lf 1876131)) (lf 17248821441)) (node (node (lf 33537050976269) (lf 1080987068958376032) (lf 33537050976269) (lf 33537050976269)) (node (lf 96718788228421268019740704) (lf 9298167937122211463254) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315742763) (lf 846770192460939306) (lf 7315742763) (lf 7315742763)) (lf 3359035)) (node (node (lf 88859811120685952419553314) (lf 9150666003643397701648) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 129755929673868) (lf 12819251250) (lf 129755929673868) (lf 129755929673868)) (node (lf 7986913395) (lf 7305793462074738245692) (lf 7986913395) (lf 7986913395)) (lf 3408241))))) (node (node (node (node (node (lf 155655) (lf 3424627) (lf 155655) (lf 155655)) (node (lf 127005338443943) (lf 819740897712504856) (lf 127005338443943) (lf 127005338443943)) (node (lf 12322920488879339946054) (lf 12617244732) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7718199347) (lf 8707755018878469062716) (lf 7718199347) (lf 7718199347))) (node (node (lf 1006739467) (lf 102265520603160) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 7895963154052764991516) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51133398212635) (lf 107761266884616) (lf 51133398212635) (lf 51133398212635)) (lf 16980599027)) (node (node (lf 3422724115) (lf 878304194132918326) (lf 3422724115) (lf 3422724115)) (node (lf 31339772715033) (lf 7084369475098456277038) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990891) (lf 990885382684229668) (lf 1990891) (lf 1990891)) (lf 3285391)) (node (node (lf 85837127537679366701088780) (lf 1135039058432458864) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1597507) (lf 9298240000213807661152) (lf 1597507) (lf 1597507)) (node (lf 15906726059) (lf 103365502009386) (lf 15906726059) (lf 15906726059)) (lf 3350935))) (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 1080956277062172696) (lf 26940786663433) (lf 26940786663433)) (node (lf 16309248211) (lf 14093639762) (lf 16309248211) (lf 16309248211)) (node (lf 1675407239156768868) (lf 8707854102468317904964) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 1206980094170578948) (lf 138551552344088) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 62126769446953) (lf 8855274910680699322396) (lf 62126769446953) (lf 62126769446953)) (node (lf 1567305453124927516) (lf 9395535884) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 68726792364093)) (node (node (lf 1243008891927830546) (lf 981886984287633466) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 103916399648939) (lf 9150548926545760272430) (lf 103916399648939) (lf 103916399648939)) (node (lf 6778560549) (lf 891820483057057828) (lf 6778560549) (lf 6778560549)) (lf 3178773)) (node (node (lf 1564833) (lf 6420169578360718196752) (lf 1564833) (lf 1564833)) (node (lf 118211393151111) (lf 12818939916) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980484331) (lf 12616958000) (lf 16980484331) (lf 16980484331)) (lf 3244363))) (node (node (node (lf 10000375941) (lf 756694357259911184) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402121) (lf 864793387331960856) (lf 128104447402121) (lf 128104447402121)) (node (lf 134155184259268) (lf 666607514057605128) (lf 134155184259268) (lf 134155184259268)) (node (lf 8121147447) (lf 134154512400466) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301739535) (lf 783718705078321192) (lf 5301739535) (lf 5301739535)) (node (lf 16308920467) (lf 8264925063722461151272) (lf 16308920467) (lf 16308920467)) (node (lf 16980353181) (lf 8560280119092047478796) (lf 16980353181) (lf 16980353181)) (lf 2056431)) (node (node (lf 3691175955) (lf 1008913531800387648) (lf 3691175955) (lf 3691175955)) (node (lf 106115557187741) (lf 8855446061760190873654) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040911047) (lf 765703199339659302) (lf 16040911047) (lf 16040911047)) (lf 3195173)) (node (node (lf 6509830169) (lf 8043564121643404345360) (lf 6509830169) (lf 6509830169)) (node (lf 1663051) (lf 111063492804644) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 1062970465587003440) (lf 7449927759) (lf 7449927759)) (lf 3490139))) (node (node (node (lf 13356032135) (lf 1008913528579162128) (lf 13356032135) (lf 13356032135)) (node (lf 129205167022219) (lf 1080981565829988376) (lf 129205167022219) (lf 129205167022219)) (node (lf 1108007568553951382) (lf 74770549178376) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 66528306077753)) (node (node (lf 26939175837705) (lf 864786790463569966) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772698647) (lf 8265069178910537269288) (lf 31339772698647) (lf 31339772698647)) (node (lf 876645) (lf 115458653700116) (lf 876645) (lf 876645)) (lf 8657969217)) (node (node (lf 10537361555) (lf 1008923975214694486) (lf 10537361555) (lf 10537361555)) (node (lf 516151) (lf 9150566950839874437184) (lf 516151) (lf 516151)) (node (lf 132506789388457) (lf 8707709970787567370278) (lf 132506789388457) (lf 132506789388457)) (lf 3178801)) (node (node (lf 1368227) (lf 9150449830861283524624) (lf 1368227) (lf 1368227)) (node (lf 15906463941) (lf 12818251824) (lf 15906463941) (lf 15906463941)) (node (lf 111225898279995991999184944) (lf 1044938474622779448) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3260771)))) (node (node (node (node (lf 1106053) (lf 3309941) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 981870486713761816) (lf 127005875364007) (lf 127005875364007)) (node (lf 999912930287337614) (lf 945863686705791044) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662547) (lf 120958896275516) (lf 16443662547) (lf 16443662547))) (node (node (lf 9597722763) (lf 105557613084696) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 9297915703657241051164) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 138003542139083) (lf 115457848393736) (lf 138003542139083) (lf 138003542139083)) (lf 16846315739)) (node (node (lf 5570453523) (lf 927848737836482614) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023593) (lf 7084387489496965791790) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990819) (lf 107756703318052) (lf 1990819) (lf 1990819)) (lf 3350935)) (node (node (lf 88521223348365) (lf 783705503086870544) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 860280996443275272) (lf 680003) (lf 680003)) (node (lf 16846250155) (lf 115460130095146) (lf 16846250155) (lf 16846250155)) (lf 3473729))) (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 864786790262095896) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605092909203) (lf 15570821224) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980549875) (lf 127556637229126) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537246859) (lf 837759151358033948) (lf 10537246859) (lf 10537246859)) (node (lf 11216124835161333678120) (lf 9150449837458353291292) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 15101305051) (lf 9395634188) (lf 15101305051) (lf 15101305051)) (lf 9445872513900345131228)) (node (node (lf 10537312403) (lf 1080966176089964602) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150620029098) (lf 8855446057362144362542) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443613413) (lf 990900775847247908) (lf 16443613413) (lf 16443613413)) (lf 3424537)) (node (node (lf 1564827) (lf 9150287701274697891856) (lf 1564827) (lf 1564827)) (node (lf 1035945575395639430) (lf 105013292957716) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980517101) (lf 13153894448) (lf 16980517101) (lf 16980517101)) (lf 3457359))) (node (node (node (lf 1105927) (lf 878301992559493136) (lf 1105927) (lf 1105927)) (node (lf 127554691580040) (lf 1135009369000722456) (lf 127554691580040) (lf 127554691580040)) (node (lf 1098999269451923604) (lf 74770012209160) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986667575) (lf 129757942218856) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956875) (lf 864783498371137576) (lf 9731956875) (lf 9731956875)) (node (lf 16443220147) (lf 7600878305864728363048) (lf 16443220147) (lf 16443220147)) (node (lf 778319) (lf 9932406804) (lf 778319) (lf 778319)) (lf 1958111)) (node (node (lf 12282159239) (lf 1116999922857476160) (lf 12282159239) (lf 12282159239)) (node (lf 16980091067) (lf 8855301948771138011194) (lf 16980091067) (lf 16980091067)) (node (lf 15503777959) (lf 91263223595046) (lf 15503777959) (lf 15503777959)) (lf 3326245)) (node (node (lf 10805813393) (lf 9297942718657935556624) (lf 10805813393) (lf 10805813393)) (node (lf 12175328513094792527882) (lf 120959097602084) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194343) (lf 103366038880306) (lf 16175194343) (lf 16175194343)) (lf 3293533))) (node (node (node (lf 2751602697) (lf 1116999919636250640) (lf 2751602697) (lf 2751602697)) (node (lf 15906201741) (lf 1080983764853276696) (lf 15906201741) (lf 15906201741)) (node (lf 8120967255) (lf 1044909887320358920) (lf 8120967255) (lf 8120967255)) (lf 141303956283625)) (node (node (lf 10035244966473436872716) (lf 963877534318641198) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 65424633258007) (lf 8855401018067335692328) (lf 65424633258007) (lf 65424633258007)) (node (lf 942183) (lf 134150351650836) (lf 942183) (lf 942183)) (lf 17249050849)) (node (node (lf 12550627475) (lf 1135024766928781398) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 9298167925027583557696) (lf 1564855) (lf 1564855)) (node (lf 9150666052579048063144) (lf 8707773021182350671910) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3195187)) (node (node (lf 1315106069458231330) (lf 8265105194513416765456) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 15906463885) (lf 516144) (lf 15906463885) (lf 15906463885)) (node (lf 141303419347177) (lf 13288128568) (lf 141303419347177) (lf 141303419347177)) (lf 3178861)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 8486322021408760414342) (lf 1134992876326060056) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728595) (lf 1098986074036666436) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 8560280145480326545468) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476787339) (lf 117660831105048) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 7895990175650529263644) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029609626) (lf 134149546344456) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 16846119099)) (node (node (lf 14161191059) (lf 1080963977066709046) (lf 14161191059) (lf 14161191059)) (node (lf 11511308769138242289688) (lf 8265006131814288850990) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 7852597349) (lf 134148203610148) (lf 7852597349) (lf 7852597349)) (lf 3244301)) (node (node (lf 8117414157133615939724) (lf 927820693310210064) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1728707) (lf 891817738707189768) (lf 1728707) (lf 1728707)) (node (lf 68727060930667) (lf 134151828045866) (lf 68727060930667) (lf 68727060930667)) (lf 3178821))) (node (node (node (lf 2483134469) (lf 107215269134371) (lf 2483134469) (lf 2483134469)) (node (lf 31338833158153) (lf 1116988373152940056) (lf 31338833158153) (lf 31338833158153)) (node (lf 14832787605) (lf 15838576735) (lf 14832787605) (lf 14832787605)) (node (lf 16712114405) (lf 9003056051943247773766) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537279629) (lf 963877533110681628) (lf 10537279629) (lf 10537279629)) (node (lf 32439284424723) (lf 9150566931048665137180) (lf 32439284424723) (lf 32439284424723)) (node (lf 14832853149) (lf 107761535320076) (lf 14832853149) (lf 14832853149)) (lf 9445872510601273245884)) (node (node (lf 10537312389) (lf 1135014320964337722) (lf 10537312389) (lf 10537312389)) (node (lf 1548349) (lf 9298239972726016966702) (lf 1548349) (lf 1548349)) (node (lf 1892455) (lf 14093533220) (lf 1892455) (lf 1892455)) (lf 3490077)) (node (node (lf 8191210140627507527822) (lf 7084306408210998558736) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 4765294601) (lf 1062954525352886292) (lf 4765294601) (lf 4765294601)) (node (lf 16980484325) (lf 1098986069003108400) (lf 16980484325) (lf 16980484325)) (lf 3195219))) (node (node (node (lf 9597689991) (lf 878307490117713936) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 1080969471201902616) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7986667603) (lf 9127100424) (lf 7986667603) (lf 7986667603)) (lf 16712130743)) (node (node (lf 11745222795) (lf 1008913530189774888) (lf 11745222795) (lf 11745222795)) (node (lf 16376103090) (lf 8264979106917989695528) (lf 16376103090) (lf 16376103090)) (node (lf 1827023) (lf 909808493555744788) (lf 1827023) (lf 1827023)) (lf 8658067577)) (node (node (lf 1677893641) (lf 981897979403911246) (lf 1677893641) (lf 1677893641)) (node (lf 12953559197) (lf 8855446063959214129210) (lf 12953559197) (lf 12953559197)) (node (lf 66528037642281) (lf 846767993437749286) (lf 66528037642281) (lf 66528037642281)) (lf 3375401)) (node (node (lf 15100813457) (lf 9150404794865009737744) (lf 15100813457) (lf 15100813457)) (node (lf 15772278987) (lf 882796792805621798) (lf 15772278987) (lf 15772278987)) (node (lf 16040943791) (lf 120958225186866) (lf 16040943791) (lf 16040943791)) (lf 3408225))) (node (node (node (lf 92918464454789) (lf 107212852920344) (lf 92918464454789) (lf 92918464454789)) (node (lf 15839084684) (lf 1117015860944044056) (lf 15839084684) (lf 15839084684)) (node (lf 8120885273) (lf 891787497708126216) (lf 8120885273) (lf 8120885273)) (lf 136905708437736)) (node (node (lf 720655664502898824) (lf 1080959579020197934) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 855784546461073558) (lf 8855419032465845207080) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1925349) (lf 11140382756) (lf 1925349) (lf 1925349)) (lf 17249018049)) (node (node (lf 1286173) (lf 1135026963804553306) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241712) (lf 8265105228598277226574) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1117024664621449384) (lf 129753513033766) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3211577)) (node (node (lf 1368103) (lf 8855446040869469945872) (lf 1368103) (lf 1368103)) (node (lf 15906611341) (lf 127556167467056) (lf 15906611341) (lf 15906611341)) (node (lf 140753663541480) (lf 15570108472) (lf 140753663541480) (lf 140753663541480)) (lf 3342701)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 864783491727163416) (lf 31338833174565) (lf 31338833174565)) (node (lf 12470512453668770955282) (lf 13557555274) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936103172250681444) (lf 120959433146436) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1155085) (lf 131954482479128) (lf 1155085) (lf 1155085)) (node (lf 35737416622097) (lf 9150368772665060474908) (lf 35737416622097) (lf 35737416622097)) (node (lf 53332555816989) (lf 81373255860236) (lf 53332555816989) (lf 53332555816989)) (lf 70926889558109)) (node (node (lf 7748434236364146507923) (lf 878307492936286266) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 67623924949035) (lf 8265069182209072152622) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693637) (lf 127550328602660) (lf 7315693637) (lf 7315693637)) (lf 3375377)) (node (node (lf 86441664369572614215221262) (lf 1080943082922508304) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613957) (lf 105012755988492) (lf 1613957) (lf 1613957)) (node (lf 1639378441399517284) (lf 111055640920112) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3293509))) (node (node (node (lf 4630814725) (lf 79169333690384) (lf 4630814725) (lf 4630814725)) (node (lf 57728186064937) (lf 963870381587218456) (lf 57728186064937) (lf 57728186064937)) (node (lf 16443482309) (lf 1098993770618060882) (lf 16443482309) (lf 16443482309)) (node (lf 16980549861) (lf 129755928952906) (lf 16980549861) (lf 16980549861))) (node (node (lf 1286285) (lf 1008913529384468508) (lf 1286285) (lf 1286285)) (node (lf 12282388627) (lf 9298167905236374257692) (lf 12282388627) (lf 12282388627)) (node (lf 16980386013) (lf 120955675049996) (lf 16980386013) (lf 16980386013)) (lf 2105583)) (node (node (lf 1677910035) (lf 963877535526600768) (lf 1677910035) (lf 1677910035)) (node (lf 68723839311901) (lf 8855301946572114755638) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040927463) (lf 16375513124) (lf 16040927463) (lf 16040927463)) (lf 3473695)) (node (node (lf 4362346525) (lf 9297915697060171284496) (lf 4362346525) (lf 4362346525)) (node (lf 860229) (lf 12818251812) (lf 860229) (lf 860229)) (node (lf 7584211051) (lf 14764703792) (lf 7584211051) (lf 7584211051)) (lf 3342675))) (node (node (node (lf 11208351879) (lf 963877532305375248) (lf 11208351879) (lf 11208351879)) (node (lf 15772016811) (lf 1008919572671741976) (lf 15772016811) (lf 15772016811)) (node (lf 103367511432038389123694614) (lf 8560036922513145774088) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16577781943)) (node (node (lf 13892968591) (lf 819750800632234030) (lf 13892968591) (lf 13892968591)) (node (lf 16376103060) (lf 8265006128515753967656) (lf 16376103060) (lf 16376103060)) (node (lf 123709958095008) (lf 103364025614356) (lf 123709958095008) (lf 123709958095008)) (lf 8658034801)) (node (node (lf 1269787) (lf 1080977173353726030) (lf 1269787) (lf 1269787)) (node (lf 2072765) (lf 9150512907644345892928) (lf 2072765) (lf 2072765)) (node (lf 136905372803303) (lf 7453331373773036159014) (lf 136905372803303) (lf 136905372803303)) (lf 3244331)) (node (node (lf 303139) (lf 9150422809263519252496) (lf 303139) (lf 303139)) (node (lf 120410416439435) (lf 891817740988891178) (lf 120410416439435) (lf 120410416439435)) (node (lf 8855513644349823500462) (lf 909830483788398648) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539297))) (node (node (node (lf 92368171745412) (lf 95668450738200) (lf 92368171745412) (lf 92368171745412)) (node (lf 26941189349415) (lf 1135043453861691416) (lf 26941189349415) (lf 26941189349415)) (node (lf 991257) (lf 7305757404690416893960) (lf 991257) (lf 991257)) (lf 8389615731)) (node (node (lf 87970662154376) (lf 1116988376039227438) (lf 87970662154376) (lf 87970662154376)) (node (lf 9076653868811560468630) (lf 9298167911833444024360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925351) (lf 93461709930532) (lf 1925351) (lf 1925351)) (lf 9482761497348356702400)) (node (node (lf 51129237020685) (lf 1117015863829921888) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115624304800) (lf 8855446081551400173658) (lf 106115624304800) (lf 106115624304800)) (node (lf 7181262891) (lf 882798990016774186) (lf 7181262891) (lf 7181262891)) (lf 3391803)) (node (node (lf 88859811084653856798556166) (lf 9298239956233342550032) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129757137682572) (lf 107764957872184) (lf 129757137682572) (lf 129757137682572)) (node (lf 8255348851) (lf 107764756545596) (lf 8255348851) (lf 8255348851)) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p24308 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f2e40987ca8f4f204c3d3476b90261daa38bc8130e2d1dde40c87768ed320643b447e1902e1f82380c8170e011ed640b87b48d7320c435c480790561ae23f5c82f0d711fa641686b88fcf209c35c4609900e1822279c7e709e51f963f284f28fc71f8c27947e18fc213ca3a1c7eb09e51d063f484f2833f1d040cf473f8e7e067a39dc743033d1c3639d819e801b1c3400647098e120032382c70500191c06380800c86470d94191432586ca0c92244c4cb0911117e266845e880f133c203440b899e102a1e6c38d07990f461c683d087970e341e5441f871e107a77cc36d1df13bb60f38eec9de707a47794ee586da3b92786c1cb1d95095e2bf82569da307547684eb18c323ac2745c3891d15134e2908e8e884f134c213408386e2020a148c37105210a5e1b88296882b135c20a449189a612421f1c39507c5103e26b840e881b135c206441389ae104a17cc36f05f10bf61b782fc85ff0dbc17f433586da0cd2197c36d065d0cb61b6832c842f079c10b421383ce084a10cc1e7043110c61cb84308423079c10843af87260eba235c4d508d511a626a846888cf135423342f786de0bda17dc36f05f50b2e0f582ca84d307a413443ad87260eb21d4c39307510eae1c983aa88c71354231446589aa11921c0c36b07010dfe1b5837e9cc31744730449989a6126224ac4d30929124e2698492892f134c24b44df89a2137a26ec4d109b9138626884e087630e4c1d84e8589aa3a12748c36f1d213c2e40486228e5f205439742938422085c2a482928e7b1cf40cf47c18fba1f023b9c8150ee53c2678486228be3174c2f84f098f3e203a783c1d107053c16395880e8763019c2a783b081af036c06b802a9e070dc406980829e0306fc19c8eff82c2062277ec5290ae53bee0e087df03121ce63ca87389df31a341974acd8a8a15ca51ec5cf0b9a1442184c309147a287c1828a1a947b0c441858acc86130c4c184830f14793bc635e86c50d5d0c1e1838ef09def1bb42d886b09deb296419c8a4c9de70e542c8851086630db419847638afa022427982550fd61e1c3b14307860e0c341818ad2860f2b8c1838b409de32914514830114b13bbe00b801f00f13bb602d82169dd715342a486d29dd3096c19742b983ca0ae2773c2a316353b9634683309dc70e4c2a183ac9dc3079c2a282129dbf0314144433386da0cca76ec1cf016a03ea14ac37105293b6e1488ed98bb6175c2884ed78fda1c4a769c6d90d5539ce1c6857f1ce6095a731c0390735095e0f1808d04ad0e6e28f839a8f3f1f4c3cf4765821200ec743875f9d0204a2395c7d30e551cb63c3872c8eab13fc28086988e43153c73146fd8dfa138229dc6f10d65051e0e586e5099217141b480c506321f543ec882910021cec3b288270e421ffc769828901de03c42f485eb04a614ec0288089005e15f428a82570ec21d7c3e988130e121f943aa800d09e608040a38649033e1ae40af867d06653b5637e81d907053b4e2e283690546031414347fd903a207c3fe4ed181a603ea767c6f107053b3636e83789d97132437284da9d9307541c1477b8a3a1dea763c7ed0e893b1634486eb0da5138e37e84e28edb023412a40ff902e1db207cc0ff034a03e24e1c29d054e270a271c4d103b2138a758c11d0861360e0f181e51b053ab61b186e51d5a3ac43c48ec390521d9207bc1a7036a03da760c4c909b6061c75fc7d70e67207c39946898d121a1c2884ebd9a223aee6a98eb9844231aa10ac1e70429398e0f38e62870b0dac37b83849d6f0dac1c24eb582c6122a759c5c5053a17aa758c5c503f20a22208c4d701be1042213c68f084e1252757c7910fb71f743ed4ead86ce0c040e6837c833707641c24199833206840cd4ea189e63a842cf41f38a3607ca388c74710321c4233dc5d30be919de33d86bd0ced3aae37686ae9d531fc43a44ea78d42167a752c23503e13a8e2798ea18fde205c3f04e9f8bc6166a74ec6a10c4907be0ef81ee9d1f077c7474e9b8af6166a74cc38907353a5e2be859a9d2b1e6c3f8c8130fe13a4e35186249d2319840a982fa83eb077c0fa4e8f806e07d2746c019002201ea745c523007a0e6a744c10902553a1e29281f49d0b19840a984669d0704ac740c74b0e531fe43944e7f8cda19bc3694e7d82fe02a273dc5d10be917e60d281a3052a1b2417e40838ba60a52040c083001e02022d0c4d109c516762d084e70b3917ce2f986bf0bf139e62bd859e8223044c08881b68823177420846b786e20a4a35ac6b50d761ada737c4d708211d76737875c9cef20243d2c8170f4939d61fa8d3c9a0715f42bd8d028fdb205c3ae477b8d46167a387c70f0ef51eee3ba83148e0f1c1c3dd47038e061fb23b8c7070ee11e8e38187a28edf1e9c40987b88ea71d4c40c876e9ce70f3c738c70b0ec139be40b87ee8f5720643a9428f86e20a3a385c70b0f551d4640b87509cdb1f64735c8010e4139a60a681510055052e0a7814b00550e0e1b583829ccf031414f80f09ccb17d429485f69cc7019c10b4e6189a60f542084e5f8efa20a440d437b86c60dea72ec07500ee00aa72dc1a30356065a47dc1e7003e140c10c41f183be07c2425c84b1296215c15188e89097212c47d829f10d5212e15082ab1095396602f8063036d395e15082ab1399310e01880350076310a72ac1cd06f1) (q (ReplayFast.packedGroup 6 0x1a5c24a50058dea19d2068c0cf01a200aa37ec1610d060c8a0ecc1d90df9400e36d849d09b540060e984e09efb072c7be4fff83aa0e127fec4a303151d0e3a787429ff708dc68a4f4f867a3d3a7fccff91ff6347c1198da29ff7090411d8d0a9ff3319c63d823518a13fde0a5802b057e0bea7fac2c306613b4605c8ed09fe707541a8837e9fe32dec53b847314c92dee23a847f16f53fbe23d847914293f9623d8fe49fdb11b45114feb82a611aa7f4c49d142d3f9e3408f449fcb11e42368a689fc7011403f4fe18022006403f4fdf83aa1bec75b435586aa3b3a7eec355070104c653f849d14e102ee26280bb026200aa7edc5dd01be104a7ecc77f0f153c9e0e68f269faf1df41924f4b8d0a3d2a2bbc4c70d6515d62ba84f50aed3f5606381bd1f063f4e73680ee9d4b1b940e58ea49fa3036c10682949f9f10842334fcd80a208027dfc5dd1f7d3f2e14781b105fd3f2634086ac9f6b3ed40c447af808601ea0b3c7af0fb104c60b3813103253f1e0a984689f8b031c0628b209e8b1b6c7a24fc381ae0a521eec3dd08421b1424a4fc1872e0e542494fbf81be0a521eec4210926119c1ee8e6882e30f740b884969f7b0f5435d86bf092e06b47374fbb8d061a045aa4fb99d6e1af435f8fae9f6f3d340c54fb58e6e1e027a7c1610d063d3c0c54ecd855201ac7664fb184ba1ada245cfb109153ece1b2877d0e1a0c8c09e82b505f53ec63c387809f1b102c20485391f1a0f427d7c203052a06c417e4fad8a9e019c1d74141868a0502789c0df1e253eae38e87a09f531c243b04fa780863ad40154fa5835a03f27d1c5b10be93e86399818a9e4707347914f9f82e60cc27cec7c50fad3e6e1bd818b1f331cdc3c84f7d818e03ba752c5c3018e3a923b8c6f91ccd1c1637685b10cf505067bf825b070606840d28f7c827f050409f82b90ee21c127bcc1611ef105a60b3816900553de619e8f789d9f07547674e9d8ab201bc74e4f978e3a1fda7cac6dd06763caa7c9c6590da53e462e584088c27184c36942878b960a1a7c7c6bf05293e3638587409f17017403d4f8982c20ce40c54f87867e1b741bd4f85837a3e0c2e4c33d0b913e0e2518f818db6136a7bfc25b0d761afc19981ad1ea93ace3ec87ff1cd61f5476182a9018a1714759881d045e03c20a3c2a3028d3df67aa86c706653dee0b08f798d060c927bbc6dd1eeb0dec3568f73901a1e2a09bc787091102ee05d813703253b6e3728edb1e193dc61e384088ddf1bbc25f8f1a9edf1d3c3d040b380ee02cc07c4f6d82960bf27b5c0cd08153da634b84988b5b16b42884f67816602ac0154f658b6617ca2e4c68302c20d9425186db038213243ea87d70efa1ccc4068325064606240c586ad0d56270c044857d0c06041c2cd87ef0fda03fc3f08255057219342e487e69ec70aac7914f618df23d7e25d8f1a9ebb031c20583bd0bd53d6e14f80c51e570dec79580ee82df1a440b742c981a203f20b7c16f05920cd27acc4cf019a1c327a9c5c505423d4a7abc0d31eab096c35b4f539e623c742f44f5187c60ff27a7c6ad1e9b1ce44124f4b82ca122a7a4c26904ed3d1e0698edc9e8b3b6c26d4f438a8a08527a0c54308193cfe0b684969e7b10842484f3b8b86102279cc16309423cde340848a9d7f070475f4f35816e073c7964f3382e61a5c24b4f31837e3cbe373837a9e5b035407d4f2b8e461e42794c0d30d6d3c9e374837a9d7f3c3475f818a9e4b034c78a4f238dd20dec757ceaf09b53c863ff85ea9e3f02e42014f1d8f26201278dc1d709c13c6626d87db10053c5e069825b1e2b174c35b4f138bba1ada788c5cb05113c3e2a28eec9e1714b42a185729d3b03c474e85ea9dd31c1c3ce4edf8f6a3c2a76dc6ad101a1f5a766ce6d01e13b060e88eb69d6b015c02c81b69d5b1c243a04ea7833e1faa752c0ef0bd23a7639288049d0f174420948018d02200273ec0c701e139ce68785231a2d399e2d9867a9cab174c14847838f061f7a4e1c6ab0a3a1ab20a3c36d028d1d8e0f187628527079c149483186e23b6a417c1c11d8120b61538eac905700d473e48298a3a3a72413c51d1d4d207e0468e72903b0da476f481986e23ba2183c309060d205e15489c28dfb134437e481586c63b323b2c1df0ec90e6e1c4839a8edb15fc3b648138df617d2400c4cb1d6917e60d385f883371be40cd47dd80763a1a3e9c52503e907ce0ef81f28f8f146c75241ed83be07b21bec36306f90a1e1b4828684b3078c12c425583c609521e9c38d07a51e560e48e6689b7132426d420183c208020fec1e103f907fe0f081fe83f707840fd428986d20a221e7c38d079d0bce1b382f286430d9419042bb83ca0aea20ec3631ca90de61b1837886ef0d8c1bb438f871e10721d2c38b074910661c7841888370e3c20d448b8996122a204c4cf08111cee3ca873a8f271e543c947838f2a1e0a392c7950e49067e3ee819e8e6f1f7439b47b18fba1ec23c3c7dd0f8d1c8e3ee8722801b1e1c00647858f0e1e123a7c7870e9d1c763c3871c8e131f4c38447cf8fa61f3a38dc7d30e351ef63e987bc8fff20043ff47af90021eba3adc8010eb5182640a8608901b207c40e47c5903e1f123bfc81f0efd1f9e41487e68e1b20a438647c390521f0a3d6c8290f591df6414877c8ff31fe440647cd8ff21f323bcc7f90ef1) (ReplayFast.packedGroup 6 0x1e843cd872d0fe204ac2cf8181067a40345e74b3b975613ac5cf9039179a2f0c5d2906f175a2cec5dc826b172e2f046148bd296772eac5e184eb173e2e948378bad007a0db41b782cb020240e45e68601184a188c5e38e8b17a61e845f0872d025604a40dd8b3b177d2e9681c8bcd0c02141c5d98bb9174a2f4c5ec8bc787ee0fbc5e78bc7011a15fc241841f0ede0f425ecc50717662ee481c8bcd0c02000c83b8bad059a2efc5e08e990f3a1fe43118bd917752e962838bb3177240e45e68601000a15f45d2800920ee2eb41668bc10d46189440487ed186a09525d2c50717662ee42be9039179a18045d28bad059a2f04351862510161fc43bd4ba5a0722f343008c05101e18942838bb317720b1c28681eb000a07dc1b886a1179e2efc5dd822504fe02c45d28041171609240aa8a18974b00145d98bb904fe00f41c481e10056013c5d2808d1f521db261ac27f177530a65f08c25980a203a5e2c75103fd13ae5d584eb0a462f0a275cbab20720db41b78bc317aa184416582d102022f345d6803d0a32147c27484eb000a07841b6836f0c220b2c00d8bd1173e2f4c5df8b971772309439387b5071e114c1f78bc7011a1c0402a902717892eae0028bab0a4e149460b82d117fe2ec410f803b182a40443a6872b184b05640944bdd974e2f740024c1f9d323a542cd4bfd80f609225d5cbfd1816001401f8baa982b040461f4b3b8c3a40e415a836d06de0dac185831116760584227849b03161cc43be83230dfa17fc3124c09836a069c07d4bfd98162ff45d34c058f3e3a2a5d3c03f174d2ff6002821d17cd2fb610e8bec97c318047494bdd843a087c5f34bd9800a0dd413f903c97670db41b8906a9757087c5d3c1f120821d325cdcbdd04fe2fb25cbc36d06e2161c8354b938afa209a29cc08b09060f42002cbab0a7200145e4907b0a362f64828836f06e22e4c60c8c3517fa07bc3a6871b172e42045cd805b043214048378ba7076a302a5d3c3f507e22e9c5d9902c97bf140410c4b93a10200145ec836d06de0dc45c98bfd17362f7c5f04b93800a2f641b6836f06e213fc28382190036016c1658b9297bf09a402d802120b12e3e3a781ee8a732eac5c7906517c215f429c4bb783de2e86754859a971f307c2bd8539a0f62f2428d81ef0e921fc474f8bf0800b2f2483d851b03be00145d08b8f07d20fcc5db838b0a722eac0f887450e921fc45ef8c1f185215ec73c87e10d42181c61c843918492f7e5d08b8f07ea30d25dbcbd920a230625c7cb8f175741ec5e48bd9043608d411d8baa971f41ec5c780051792146c0f887490fe22fc4817857d0af62f848328c1e971f30d45d381b517420f9c1f88005179241ec28d8bd906de0dc447d81e7035e2e3c80d805b008a086c10c81f109fe1d143a687a50e362edc04e802b17c202248168c1f176615fc08b905d07a12ede5d083f1000a0db41b8826d04d202145db80a6971f00145e4907b0a360db41b88b9b0476416c0f8874d0e3641a40518b8f010a41ca5dbcc29030630125c7d07b17b241445ef83bd171d2e865d08c0a9757406c5c84ba1a0f62f6482883b5183100160028b97979200fc6058bc9006e0fd45d3400597b241ec5e4851b172e406c10d81ef000a2fc25cbcbc9006641ec5ec9051172d00165e48037007e41ec3a487f1176e00145d08baa976f2f2483d851b182a3a7c2be857b181100161f48004972f42245cb4005986a00142bd8c1e800b1d243f8874517b241ec5e4803320ce00ec002851b03be1f8430186071d3e2edc620843d187941ee83d8c2e974340bc2be857b174142261de8b9a974b0fb45e34ba1974241945d2482d819a20b2843c2a3055628ba842c159210942065ec9051210142160848128a0f72f64828908120f5420e350904ca1030eec60c507f8d4e413283ec36d06e241d283dcbd906de0dc47708247173541e62838268987f04241b6836f20720b2c3088c3ea0ef041c0848bbd20722f32604cbdd20ca302283ac27b04e641ce2c38268a0e31c0c2ae506f86da0dbc836c115059541ae0498268a0d302240515067a0a20dbc1b885370a72086402d8b96a0cb0db41b890638b22418604d8268a0bf1d140f7505d9852120c6124bb3985205fc5d9505b81ce2fc282cc2190a020b2a82bc52503e127be23b847d13dd27ce4f989a108e227e282ac4cf019a067a829c991060a2652828c36f06e2413e2a780670431413629081f520973aa473c5049807e149c74c87a10e9e07d27cccf990311411e045903ea08b01741d75043811a15fc1e850418f3e3a6281fc74d0e36029a81ec36f06e20dac583830b145d40ee0c883f3032940e61b6836f206f047430c82caa06b07b4819c717014540c60948f050c4540be28a8e9ea05b022405347178e2e1d22815c7470e061d243f8851b0bc6166c276855ca05300ec0948e8103e1409e2a183aea04b181c087838ea04707d4810c623203f1fe43a5501d8c06188a80dc36f06e2406602d8210a02f0d9434187e69e571b9c0e482ab1e55185e28083ad0c2d40560f481e70521185e217846a8c27185c30950138d061ab27d8c02b01ae3ec2808c03b03d918f637c8f1a8c5b18b431e8ed8a01f1adc14a825f040e1442806d00d09762d32806c63b08f22d42805c5b304f53e460668f90a01302dc0e781968e231c440f8500782e6))) (q (ReplayFast.packedGroup 6 0x8a611a822919ed16ae2d585f2a1db0af474850eb82a60bfa874ce51046a34fa873c06904993bee77d84daa1cb0b2c16d4eb59d6a02ea871ccc10cce3312870c05d081d437e0d08494a1bb1b2435f8672a1b711fc5c25041a08234ea86cc4bb09b9435e101824a9b17362c1da8d88a07b40f47125041a08234a286ac3b51bd9434e0d582fe9d5f1ba4757841c8e2314a412840738e2201ca1d2c53d074943460a982fca0bf417c5ff50cf80f6433602d824aa19700fc0f84bc5978a1d12864c01b00f50ede64a8e23076e38c2736ce6d01d92ffe29e8bfea18f0eec71747698ed21d1c0f850c5837e430e19f88148f8b1f143c5505f8ea2417a860c0370e2e41a2052c037014a1c5e38b81f0a17f058c7db8fc8a17b0eb406d828ea12342b40339090a177068c07d50b9864e0b6a85bc063042d2b465138ae106062b4285ac23d044a31325bdcfe516f629d2357c05908d512e625c86aea16734a4858c3c118ad42be0b98334a15b019c10a44bd8d8e1afc25e50ab8bc6388a29ac2cf0a69349e32381431d4d31561d98d2a98a7349c62983b318a9349e1dd83c11a4d42a61668e90a14f1afc36486390ad219ca852cd3b0bc634f225ec4bd0d5d428e0ea8eb681531c6c5e940a58152000405250a180ba3b8a84fc16b06614276069828ea1371f643ff85e4a1330a342ef5097839e03f284ac1cf0321424e02e83aca1231774828508f825600240534bb18d8e1afc5d84bb78a422eda5e0c03717813ec680a8fb0a01f3b6480747418a3a1d02815c23520553f9e24e8fe69ffb07047fe4f538dce3d4a7adc1c91eb5416629f90589fa7072c7e94f7b893e3dea846c03703e1422e01d81f0a0ab00e474c4ffb86d241527b1c1cb1ec53e1e0a78ffa8dfb0cf437e4f83837e3e1a731c1c11f050e261c48e628edb078c3b6419b86d6066a3eec1df0fb91076374841c9d0f03547435089834206b407d5081a102422449a83391189422619d833f115d420648e8951067a22c283dcff9046208fc62c4255811215f412a4fc78cc23f1a837c53f0a821b4a5d5c21f17553b6e2518eda896f12dc837507784b6305a839c093011e1ada0b3c4db02ce102a837c42102da1252833c1d309bd4196022807aa0bb140c27d856c8c2f006c0a68616a0b716241f150598b0214a428850518a8e0eb2816c061036d3fee10482fc990b08f41218ffa8787321481683c3077a3882816d02d190d3216828902d190941461e18e1aa0830ed4695503d9c660ed472843c387860edc717502d99260ed46454897800a088410e8b9089af135c06a81b6912b225444b8510a04f06fc0e481c5131540363e587b89fd707340e28a769ebb170c06387910f1e1c8c3d887ff1eba03c27dec5d50a210f5625783d51f7a13840d081a5092e1b1c7374fd3854603147e98f0c9fd3031c2e1840a9f371afc36386ae8ce31bac3384f9583ae03ea7c4c63b0ced3dee0b18f209eeb07040c44f218382062a784c1bf1f11032606380c90e26028a782c305060629da772c60305710ec61dc83b09d8f1ed41c74eb188aa409274fc60f08613a5602d807a9d270aa40784e8380763a0c0f84e81890612a25fdc48317f614e2394c1df0fba3b1c3b643b18e520f141d84c1d9d022e32394c72918392e6680f81f0971b00ec09443b189aa135c5cc83b117193a3e0f1827f0ed93a2602d8fe28f8f060c05347418d42187a385c6010c45121e01b87c68017120c1c685390f521c2c38387410016107a242c487090a3a9a620c51b1d1d2eb62418bac987b180461e8e88987f148c7848e988e5b15ec24183ca8e53135426b8c1e8e33029c38c872902591c0604d859107c5032e01e872d1d15032606480cb0e0130f6782862498730bec17e82c114e7082c2884a6d827202fc0c94a0f941e30e453684a314e530e624f84a114f1065609c81948e5b1cb43d04287819a0a1a61acf210f1d30a602d807e83ff09fc0ff4c25872e3ac260fc05d0755305e34b81730665305619f833d148d304636e86811ee9303e28f8c1e980b079c1254c0386963b92507ca0f1fd228424f9c6f30cf127be4f789f28f7b1cac3de812908ee0e3a5ffc05503fd2fee278841e97db1ca438c4be18d1612425eec36104f52f6613e8bd584ee09ec1a4826897a7022c0514bcd81162f325e7c48108312f362bd83ce978f3dec5e1c6dd1fb20de2396c72d02512f063af84d2976318fc3584ba38cc23faa5cdcee91d312c3e3d587468ea700fc2938e9889d713ac5e4852717b913ae5e484eb000a2fec5d18bb1178200145f681070076139460b8753180607b408387450e9a03fc39582b90256181c0c08c0f086a30423a9c03b020e00145cd81fc89cb149430181f1057203fc3a241fd961e1d140f884e909ca0ae43a981fc961f1d4407f8b0e973709ac5cd4bc185c62ffa5dcc1bf1f352eb60878bac9767149c01f81f4975b181c20f4bab85c60c525d2c7f90fe52e7e2ca8274972f15f42cf4b3b83923e52587c1fd09df13bc15c44eb86da0dbc5d584eb17862e7c59d8bd505a218441678bad05962efc5e08c150026006c5cb8bb9174a2eec002836d06e20dac13f8375161e2a4c19e864116392e965d68bbf17822e5c5dc80b5177e2eb4002837106d62e945dd827f06ea28ba5d2c15500f62e2a5cbc03d06da0dac5cb8bb317a62eec2bc83751d32) (q (ReplayFast.packedGroup 6 0x27b68788ef693530cec19f89a8897b16ec25e49df838a06ec4d549d7858a0a7c59b49d59bee19946fd49d186920cca425c49d155103b642580ed1ec926be8b089e89097212c35f883c909702ac07686c910960944125805b1dd521b643682ab22dd253619b89018b761aca477c24b00823a5229dc3590b76130c29d48839cda136a436cb07167d03b635f80ed107b0d441c0462f869243922efc2bd21760cc2162cb7305462c72076cee70d92460c2b3862f01da44544ea88fb147a2404162847f11210b1614f888308ee23ba076c62f230617442e685670bda14fc04f80ab0d8e21b416280ed0bbe20f44468a3d129a11cc528494d8d92441a41ec53f053e450a2efc47f01db174436391711f8a25340e18a3d107a2d7c58d8b41155e133c0368369028603b438f870d0bbe057c1a4910c907b0a7c23a8b268c5f460c2e885670a7e02ac364862f135e210441e89f5147926be8c1847f0c5d23ee35f86c921fe068c2d0486d803e23ec89682488c5f17442e685670bda14fc05586c70d92279c4d0886f139a27b44368363038a28f416284cf019a18bc4d78a01067e1b744ef89d70e1a1e241bc89d120a5275e09e814321fe275a4efc16302c2277a8c1c0ab16c52ec61af8bb0a3030d7416b517982420b7a1d2c055074944c64ea8ef69097212c4e8512d808201ea4e8d115016227424eac53f0ace17342e8912c93a302f470049c193a227044ea4ee781563b9c8c085d10ace14fc36491791dee11fc8819105129a44c2829d18320a60c4418589d0a307279c4d0830313ad4606055918108fe45e28c0c9a108f627e2583c2a3160d45fe36d81669203253c14f8900a2f712ec1fc494d929a0a7c47f517590d20a8442a516f853e2c2a4e0c2a113810b161ae82c504e945864e782a113fd0b160f4906b058a14428a1c5d10d92220c43f8a3d08e6441c518472984fe1ca2593c5d10d9223fc4808b27220e28f24fac473220e26624efc9df22c227d25b1ce5708fe421a592c5ed2285278659289e1138927c68b789f0964b2c94151829f16c545ce8bd89a0a2df45d41559172964b2c541558b2493e345bc4fb49e193c20a844f85179815645e48bd847922fb295414f8a32a2f711e44ce5179a2e226828bbcb31053e2db28b8ca59053e28da773ce571dce45c423c917596d60a7c597517185560a8c23c8b169dcf3b9c8b6c47913ed3b9e23c916e9caf45b472b8b71053e2cd272bce571dcd45b68b689fca10f45c484389950542263a8b9c2a3162d45c652b899f053e28d2218c4b3086211328b7c9c90542278a8b6ce5713cd45ae2388b26a2d311f423b8b22a2cf15f45db51659f5a09227b0c35d025e064230bc391080502ae0558f610c2d16ae2b385aa940f282c1828a069477291c1828a3aa2c30d247cf4617815616cc30b51198dae2dba851c03721e9185e8a280ab0172185c7acc39507220ff230bc0b9228e01dc2f985670c2e3bda2efcb4116362d445af836702c23d62055d1452146450c2c08075180a177c1258eeb01561b248909160815701dc36480ab223238028b0d0ff223216e47de50a38d7e428c8b0516386ba09ea796c1d71e5945865b480b904ee09ec1a48b85019e3e528afc099170945067d987888bbf45042ef8549049525fe4bf847b1141142e282850b0bbd45763718378a2330e4c88c515b95562d3419e8b6ea2330e5488c915981aa103a8abc27f17fd455621284669fcb07340e081c7141538067c38ff69907320c1df83c518f9320e70083c119052e162c5826896d33f945c2847f16d13f9623d84791fc9454e7e38ef6a2a314ac888514f8a5a44428a6c0111e91452e2a383a89fcb3f9453d4ff196e62ab419e8b4e9fcb29641508a3696d329d47f28a5495632ac424f8b689fcb0a845194ef79fca3fc2317c35f0c5e3bda878d10321e1448e0d19122a29329540dd8aaaa28f07a413b5145817203e28a1c5292221450636886c70d9e1afc837911109ee177a89fc6c70d92143430d842b0055446628191189dd71b4436386cf0d7e3baa5c2cb8516da0a84598513d8122023c0db513b80c20eb289ccafd08da2bc2775ceeb04313e960d08fa4a17706ac17d509f872e0e4422346178b9e174407c90930d9228f430b909f01a242ea89bc1ad066942be0f481eb128242bc48e513589661242873c55321cd44860d19120a267138c5194e5f9cbe404a898c423147944be2599006a13f108c23542c5858a427a7e5c1e903ce07ac7e5512d8d923e1c748815320a24404235512b8a7e15c2894c01d0759449e0f382489f3f0b147cf512585f60be40a78214a24706c407e5121836203ea88fc42308cd44760d08382a23718ec80251198a12177a2bbc6c70d7e15da88bc4c5033112f632084bca22b079c0f582f8a22714fc2b751118a7e15b2887c63b0ce93ef62ec8fbca21b0b14198510b89823c6a884c62b2009300e0b58c02a20f108c882c46708c605441d65103872e0e4c231510183d60e5c30c85109f73027c1fe45f99f72080c2fc50ff85820bea87ec04100fd43ee35f86c90c5619ca87cc6bf0d9218ac33a50f78d0a059424450f58a4207c2879c1e903ce4272878ce6908d141ee83d823d1ff143be695821d1ad93d3634081630d563d340c450d58d060c82741cdf721aa37ba6bac1091d050936849824c845308a469d821d1ae9) (ReplayFast.packedGroup 6 0x46748068418a33b132c264919ca3430254015519f812600aa774c4cb099a1804774839aa33b1a842524ee99dd210621e5c4cf099615ec1e5519b8472422a1e6c08b079946663b79194a32f05fc253519589961334084841aa3270f348c8c7a50f91463e08b802a8c0f1be426e42b98c0e0ae28c6c57b07a13d8e251833f1ec53abe0e68eaea3170dbc32b86d28b5b16942d6518780ce461a8c4c5650abe144272cce590431461e2a783aca30b1974234502389fe13dc2b94fb58a4a408a243c1611f6a3de2157c487046a1d243b582aea2773b8c2a1913b00ce020a3b4c769055d1836306860b0da519ee379867a9e2303347884b33867e2cca8c1c5290ad945f632986510a2145de37b8ec0a2e7170c2f4437d85560df2230c46100ca0eba564c65508d126c64d88ac913760a7c57051718b0a0f8a8b7d1430ae92b162a2824893632b1415582a113612b1656282a3136d452e7d682950bba452a8b0d0150056035c02d8294a2bf2b8c4de82ab16010a5e0f38296a2b7005400e807ca29b0724121514983920dea5a3c1c91eba0dea36fc6df168d426684c8ceaa28709242a2856ca253141489451418a0244ea74fc4511d3e112289cc07d00ae01742095131875e0184737509580ba01f27b0c1a5035a02d484a8f61026a034288fc2a70b8617aa88cc64109861ad2883c09f04f12a8e35d86c5154543fe1af86b4a1cb1b1c35d85f4a1a315942af8688986715842b3868887630ec461950bb8dea1682096c1092051049e0968003024d42b62a18570a13715ec8174a8195022a341508a8495070cec541509999c20ed46714b7f96fe40d27fac09b20c63fd40155091950a2b9419e8ad495830cec56049eb93d6456a10ac28d04292dfe5bf82a720a72aac5b784a116c92dfe5bf8b8709422aea81acaf518f72bfc2508a8a98bf31ec62f4fdd95960a845714b078b162c1a4efc1c313bd3f1632c911e9f3f1bc47ee4f758cb643fa7b7c6971f3d3dae2e58f6a9e3b198486844858a9e42b2064c4cb0909021e04380c88f7b04243de43dd9f820f7209fc143027d3c662dd86c70d7e0d7c32086b08d5f017435745498a9242422f6c5ed1d293c167b784d29d5b004c00d807e9ce714fc29685709c5f38bc70d83b91c4138be1df83b31c5d347e1148d1e9cbf005400e807e9b6f01747f14db380ba414210ac05b0429356e0d584948f3712943e5879a807b00f401f8cce9a3f34446e082231aa533ee1878a7698f7397c14c82a7165d31be3728f190bd1317e6d98ade98b3289c50f82a114313136372909b09b52c1e2a4909884873cbc78e8b0684770154756422f913a25ac238897a845708ac1178c59189a08b4628422f845e08e410f8c5e845f31bc63d422b845e090c115823719f508be11d8cf1045e347a11dc23b0442356a10ac549042931be1118c5a976339cc29285271b6d16de2db8bb0989f31bc11c8c4e9dd718043124ee798d60f046d74e958a7e39b629485709cbf2dac14e8b169b672bec1508ac69a2b36cc8248d149a4f44e4239847915d930d661a8cdb88f230e623d8a28986b289423f8afc970b02e42d54b59811240d24fac9f516b1281e3738c351e6126a650389a896b33f948a44a078622281a5a4c3050622290a5a3c5550bd52d060e681c511311b8678286e106222902599c163093e3dd2593c51b21810df6373837c963f11a477b4b078dce17a255fcb47060629d2554c15719b52a8e31a8672953718d433a4a738dce179c500cf1d1e5d27ee88a8c3893f344540a990d121fe29ca4facfe5038a06fc50849eb93d60cec19f8aa493d72d6419c8abe93b702e41fe49d784b605ac1a68332869f096c1a78274935b1a040b184a1091126a65518303142923ee05c8f94911f07140df8a149117096c1a482748f07398c3c18f788dc33c145a4462f8c5e0b7a162c3490595025e36886cf0b1609a48af8097036d03b64eb82ab0589009658385b3004a03b48b145cf88d624fa012cb0701da00942d885ab86be09ea055ccb101ce31e2012cb0701da220401280ed160e1b842d585cf0b9a14448058b070b6623ec58380ab0b9a0d24076827704d23a3400c8eeb0491009601285b304f609dc1a48b84910316cc8a3487d83d209ca370c6bf107a1b82371c05504011b864d486e122fa26a437089ad160e174450089f50dc602ac0768b270b9a16f436481c310fa2d345558b5d06ca058434184cf1a4e27e47c389db04a216cc8a6807a90fb070c500836306220a7c54d8b11163e0cfc0b08683099e20543c88789033e050c7d98b088dc303b458389f513522c9c2f086e11fca27ac554887d053e282c523888f11163e1243eca0510fa220451684a30b92136a4f5c47d13e9276e8988b0693a716cc13b49ad96de0a7c59949a993ea2c1c2e880ab0b7a1b245a08e5f13c626744e489fb135a276c4f59027062226a44e981610d06133c06691411029397e4fa80ab08fa45ca5afd06304ed2d065af8b0693eb02ac4fa8b4108f645c25afc0ed164d2d0605589f508f6268259fcfb30fa92c9e1a4900a898f0d8436386bf098e240258ec9a913560cf44ec4b078d7e20f48c149c19cbe3de2436c86d13812aa651c829f14b5274e37189e313d627ec4e989db038a133c323833b202e1e248ae46e38dc64462500c0c7018a2c7a4fccb3d053e2c224fad17713f1)))) (q (q (ReplayFast.packedGroup 6 0x179e3fe85e693531984875490184be20c2451c56522f9228628084f90ad9223e10b8ee100be1ada40cc6011f691f1e0b0833d03151d8e25090be8d0f17441d384128c9b070424f8ecb1f3a1222324c01100823d2231fc63f137e0aac572463f854e0aa44f443b1971e20420d4c08b0f8d05c63f68745176504c63c887b10b86031c7b880c70f221e3c39187ff01de45cc04f859507fd02ee05d85bb026102ee3268a7b026205c40d4864d14f604c445288a101a61d8c76780bb14b20a9c514863f201d02ee05d80d30d6e094c1d881311d9e1ac435a8a590cfa1a34345849b149a29c40b2827b013e02d450a8ef50c923c221d8c64d14f60ec409841a98c9a29ec09881a907631bc452c82ab170a26820d4c1310d0e193453d80bb06e20ec44d082ab14b20d641c181a90d610ec605d80d3052a07dc1b881310d0e13e4280864d0ada0ec4358876386be04c21d8c3b10c191b3e26a8f928c9b1c1409846499fae1cc222cc5730be106a60d4860c826329fc0988a770c92296432689a1055629ec3678a1509460cfc22c8e630fae1ccc8f7809f13a51b3e3248a590c9a26841558a7b0b661a7605f91628c9b19347a38a148c9b29fc0988a770176034c22c86b68c9329fc0988a770db6050452686490faa1f5c3be8733101a479c50a84a3067a05847bc90131e42094c2ca809f06a209e2324c13114ee19248f38a148c93398c53f45e9884244ba2dbc613059504c61ad89a1017604c453d85778df2090e2d985f482630aac098419781a63e5437c863d07ee17d2098c4e314b102ee05d8a5906a204c205dc131066e174c53d85dd14c61b9c12180bb06b629da098c5d314f602ec53b813114b20d6c4d082ab032d0d6e06988fa832f065c53f835b142a04c452c8f830ba629ec44786e70bba3d74531435b8bba298c2e98a7b017629dc0988a59032e29fc37386c70d7e275c526833b2216090e4d082ab168d065e05d8a77097e1b1c35f8900826302ec76a8a768177174c53d85dd14c61b1c2de84d90dca02ec1ad8a7f0b6e15dc24d84a3026228540b68f3f20120f1c4d080c708121ecc3d687250ff63df42f4809f0d4e065c12181d114b116de05d84d9066e090c1a88a588aef02ec2e98a7b0dca1afc2de857718de136c2ca87d90fbe39ac3c986490b6e2962324c35b14fe02ec2e98a7b0d8e3cbc7c1833b142a275c52645b786b629fc05d85dd14c61afc7608ec9142a268422c91071ef915de0e081cd142a3c1c52c435b8176174c53d85bd06b63e6c2bb859518de072c0e689a11d9e29622bbc5b7142a15dc1adc5b7142a02ec26c833706b6090c52c45b7838202ec2e98a7b0dca1b1c35f85bd114a22847cd8c6f09b616543ef87931f3e296479783371dea206435886110b6e3b6205dc0bb1e3229fa05dc5d314f61afc05d89a1055620f452c40bb8ba629ec05d8a29054e3b4452c40bb8ba629ec2ee8a630176285422c909d1cc61f7c3c987d7101a1ccc3ea84a303821b9426785bd04fa228c1018a45096e29340a08a59067e20544d4862d869209ca25bc77d09461a0c0b08f79067a405c80989c31ffa1924326876288b3094c12d8783149902ee2e98a7b09b21b1c35f8ec113ae29645268feb055602ec19d868313423d1405a91f082e326841558f9f14b102ee2e98a7b0556268406982a7145229dc36386cf213a081405d8f9b14fd02ee24d88a511421a6c2518131142a05c40b680bf039e02ea121ca770bba298c2e98a7b0d8e16f437484c91fd60d8c7938f2304861e443c4849b0f6218b453f813109461a7450a87e71e7e12dc1e38a6908b2101a316c5950c591b3e1298a770ba629ec3678371114a228415589a104b609747cd8a4d14fe04c43c18a1502da02fc84b81cf1d693e6e2dd862d89362294450862d1f3547c62ca9162a06318040849030964b091c59282949353296404f80b5135247be7848f7b149a29c483bc34920ed463e021918ea3db0d9c0a1873a971700145c5822717750cc60d5833097731b740b184a1177147ae37b883ca3d31bdc1c0510d8df60e02348c6912219479e0e8835706fd0ae608782b8a3cb146c0f744e5821e13925f6c29917d9478e2b585f2a3c3158c2b48510a2e30fec8b88402a3bf141427e856ca3bb045c23351db8a0a13f42b751d989fe13dc2b6429783d20a5a8ebc4c120cd47567e384851e39474e32b82faa3a3039c0514d4f8a422e8485140a9a14600dc054874c97db0c040fc8d4e82532fb4094423b83c208ea775c2471d112e662928b991dd5107e300841e978b2f140f851cf890a037c8c351cd8caa118a8e5c6370c5214428e4ca3d0bed3d867b08edca38f0b3c74843a98a860ea28e2c4df034210e424a86bb09b9468602091a09f6f3edc35551c3848e15d20eac1d506fd470625d913583ae137a7b9cf7306f51d7e808803b020e1d7a55fc5432089196655f8b6a885b10b432c910487b70f6c89a51bf8d7e17448dec675222146ee35f8674a373195480251b78de639ea7b4c1731ed112d625a8be0a36b16541fe468f8d1e1a4c28851b38ba239ba82ac52320a946c606a8412a35f44442b68543082546b62a086590a2146ae73780d500f546a60218f8aa34f1bd426e43d3899e132c046857f07a5469613e904ea3230f2c8c8919c879b133c26583cca347132c26686010831403626584cd0c02) (q (ReplayFast.packedGroup 6 0x5961cb8395003e1b1c26184911286174c4a5885706f224ec2de86c9018e0e4405f89d7098e100448f89530b2a0d9434281650db2173c4a381cb08b9173e261801f0d7e400222ec4cf07260e5c801849d22fe3f9c3ea83370f861f9c72d848908ba173a261c4c30cf7131445944c38cf6130c4a9467b90ae126c00f85d3129612ec4a38f0d0fae203439986e503960e441ca867b0b0a12cc4a191b51f9119ee1fb867a8eb31954881475787260e5c323864512162e8c49f401f803e1dc42abc1c3128d113e09c844e877b0af416b41c388f6224200fc8570386155a00bc5c310ae007c1c88017104620843d887ff1fd217941da83bd00f632222fbc5f711660e441cb833d088e112400f8391002e18ec169905d00f6320a0e1c391072a45ec0e1894b0b2a16ec4a986d90eae027c1fb80bf04de09c445986b7035a06947e084e112863dfc2508f4f123d1d5e1c883950e4b12ec1fd45579296215c1bc893b0b86031c1c88395128e072c372855711661c944a984a31cc645fc3eb87330cf6165462687570b0a0fec2598fe712851d5e0e5809f077a220a33dc4a307220e5433d83fc8e4b0e441ca85bb0e0b130c1fc467b813e1f1c2fbc88b123d161619b833d123e096c1394557817e0e441ca84c507f503c61bc893b1296170c42b80c7055203c44a986d903863a7225ac33d202503c607884b5128503c62c2885700de252c15483791276170c0638557128e17dc79d87b30e4a03c40e1c1c3112117de10d894b09f6140c1cb84bf0ae2156464d84831931161610d8eee8aaf0aa40e586e501e239ac39187d910063c342f5849b0aae253c319909e896b0e541cb84b486f317741bc448b923e1a047b4894286f30e4c1ca80df08290c960b68fc0857f1afc27042b387220e541fd424586a24432086c7211f7d02ee85c82de80d30afc2d980690b0a0afc2f985351e16017487e840280d3298c2c282bf1dfa473c78a82530e4219ec53d82e1230e3d540fb85350bc209f402e806909360204070819713d217cc76e85f70e0a204c03f90fd078e154c7858acd13ea1b54016827b0a260cdc73083250176122c12281f50e8a1d2407f876b05660de43c887890f161e1c3be880d021a1d644008a490eae2d523accfef15491d5e400847d16a5122e4fa87570eb21d6c3be880d0f1e0de4159876701fe04345a88a4708fa2d3205dce91056a02ec189830f1416291c52986fd02c21a0c24540bb81763eec1868aaf16a22d9c37e816109150c961928a75157602ec1868b7495770c4c1878a5a94eb27d4122875b0f1e0de453a8b6e864b07d482487490fe21674711410d8d06435419286ab021a3b92537d0491bd9298e2c282bf14f614d42fb8585057e14d437c8c348cf73eb47df8c1e8a6b16cc33d42bf810214d485685290b0a42847898fbf1e1e150c82285751d220afc572827b06a20cdc2d5916321da054c1298f490ffa298c53782a708ce105c55d8aab16de2d3434181611ef21e047e7878716fe12245b24abb94ea11ec5058783148d29d623d8a5a94df29d455d8a6f08f629f255dc47b142529be2338417094611ec525868302c23de43c08fcf0f0e12245374a7593ea29d45b58b8716ae2aec1868bc695af289c23d8afa94c7119c20b8a6315ae2bfc54586831ef205843c08fcf0f0e2bd481a848894c7298c7be87831f2711ec5154f7d88f6280a531c47b143914d62c2808101a6452c02e8f7d0e42054c8c38f1300fe011402190fd1d22097c531853505be14bc13d453584da14d27becfbf20a20a52767c52f1d9d3d7e31c86769dfb161402e8fbf20a20a5406980808b0b161404045f78bea17dc2a18efc9e7f2b1c14f8ade8c2b3cfc57d45858c2a13642c28f7d186931662a586612089185602e8e5f21fa18542c283931f263df47cd83ad09ea140461a8f9d18b211fc7af4f9d8df247227cdcf2d18693e4e2c284e3186a16142718f93053a3f7c86d8a749f2716147be8acb08fe28627bec615090a08a27afcfdd160118562c2805d0a86408c77e86149e8b128c0e08f449e93152c32a90448c9313c420c461580fe43f432445858b0a3ffc7a4458580ba0e4c3798a7b0bee17d42a190a1208a03544f485850c2929ee2e88db28c2b1bcc87e8e5f224203ec8c48a7b034e18543674f4980ba3d7c07a807f1e9242b427b85290c913d263fe8f488c9319247b8c34904f53d2662f84851e913d7e24280b901f6035485087fd18be3d2668f847b18b10f7625983dc9e7f26e41518ac68b0316042c186d29e5f233c423829f118d3c2650c82a313193b2676482a9054e26525b9c5b90b5214424ffc9ff054a2dca316c25b0c593c1e1528b6a9d9f3b6428885870d6d06661ae819896b73b3c5134ac187d61142553cff115822a9c19f8b5a95830ce45604ef5823a3a123aece970eba1db2767c99f054a295a764c98d143e0aac5134ec1829a29ea75ad06306923fd25c7c65522a90f8606c83e0970b42ac7104b47a2be2d1c15482a713cd2d1e4fe82a516e126f656582a313792c660a6846695cb07a402e83930082467a53dc65508cd24062838900902f205c53d829b0532279253dc9cb054a2c62531c39303ce153c5318720886310c42284a778ba60092534c27b012609d21f0c3e11cdd298e7ba85109453034c14a49e981aa46ca4e1c1c1093e136a3fec6f51ebd) (ReplayFast.packedGroup 6 0x7c4a981c3128e12fc30b801f0b76254a0cbc01f097e254a0b3c01f12a616bc0b3401f803e22cc05f81970b2a3d620cbc197128e1b6c00f88b3057e005c474836904f2078c1928943093a0d543ab894f0eb224fc1bc86a910461f6c3c384db033a115c244437983c6007c4598391072e187422743558db613241c883970fce206c354861d088d078e00f867a832f007c4598391072a130405f83fa803f0afc00b88e906d20e441ca801f129e1d5c36b82790386251c0f1833d06aa1f9c40d8197037a215c05c89db07f6165424d86ac832f078c00f894f0dae0afc13c801711d20da43ab81c3128e0d5435c8161032d0d5626584cf12860f5449d41e386aa0afc1cb8395123e3da44a18163003e253c36b8757002e23a41b4827909961ae40cbc1970e760de40f1893e86f30e4c1cb8ba31216050c44842bf872a0e5c341848a84f3005c4748393072a16f42e5840d1275007e00f855683c705144484197802e23a41c98395018a033442b91591275007e25d80ee802f078c00b801f1da2254c13c891f0d0622cc0b082bf032e252c36c83791276170c267883704fa0e1c1ad89470382128c7658efb0faa1f5c3be90170e66203437e86430f8e12dc08380351216021c7d943558376224213cc017003e078c76882bf12a622cc1cb83951ed2250c12d834906b602e44a38279038216547f342bf802e007c0f18ed112a622cc19b833d123e096c159c0b904e5065e0f18017003e3b444a988b3032e0cf478b891e832f007c00b81e31da222cc0cb894703823c94129895307220e541cb8e630f061f5c48f87331ed2250c7f38f7b0b2a3ee20cbc5d3032d078e00b83550aae1bbc00b416787220e54382401f9e8e005e00b801f02ce479c27188bf08fa11720b3d1e710ed007e00b801f02ce126c15982bf07060e4c1cb84e303c6246c4c28ba308e225ba0f1c35106f20f2419e81e3121e17e41228eef11a2257c03582a918d1078e1e4816106ca138c1a881bd099e031c235891503c617e4122870d11ae25f438f806b1d2511ae19e8683037a3d1473187830b2a1f5c129873304f2116604f87c68793138c0a081bd06f2248c483892d018e17e412288cd12623b347314383857e05040b381bd09360de41ca839706ce050c1a884e307060f24491892d099e031c73187d50e1a057c0b1892909321aec41e43c989360de41e4895b08fa11c44b0875912a90f260b0814306ce06f426780c70e1a067c39887810f8e3de404f825304e50e0e1a881bd12ca24dc4c284cf018e05848f687df1e1a44344c442bf82ce0de415f80c711250afe1bc83830282059c0de849b057e229c44288890d060cf40b0835109c609141c0889b113e1af459f8f0c857f0de41c18141057e05844444383899e224a15fc2bf0fbe229c2718e6311350afe1b381bd0e7604f40a4850d09f614242818393072e225423586bd10790ace7cf801683c70e4c1cb8143028a24545d1896882cf059c271886682cf059c43586fb1ccd059e0b391eb10dd059e372849b23ce21140e0837910b6136c3ed85c3099e0e4c1cb814110a60d940b387eb0c8e19144278ba310bd059e1ca83970cfa1a0c342887310c61bc41ac911d0931007e00b801f02ce21bc271886708fa21020b3c37910b60e4c1ca83970eb2217c1d19177108a07647168e291c56219c24184a310c62f84439401f802e479c00f405387220e5c09c8448805316ec1fc401f802e0acc04f83c90052138c0b3801f00a613ec1c8850307263bbc2b883c281df0e441cb863b088d014e2d980ef00a60d6431986b480a7261423d88a6803f0de40a083710a1a14241c883970d361a6400f8c2d00a6174c37d85b30be203bc73f844682cf0afc135838281df13ec28186fb0b661162029c1bd00a61f1c466892d124624c41548fd480a706f439a87331cd61f5c73188d712b625f406382a901dd00a627185f9037a050404f8379097a00a44918907018e014c7cf893680a7132473187d70fbe1ccc0298337057e2224494816323d9014e7fe8f7b02cd00a60298029093e3e7c1a882bf12f100a60b08141005214342fc82cb09860cdc0f1882f02420b52261c161037a3c8439987d709b6078e36a883c80a705841c38053067a398c3c18ebf03c6172225ec5f9037a050404f837912b624b448a84cf018e0d940b08f9f130a014c3e387310e1a050c44d43c989c622fc1e4845da3d6230a1e4c47d10ed0e0e1ca83971f8212440d686c70d6d0afe1ca83971f8212440c3c1a10d760e0a0b3c92902be3f020b2c6831e8903c62e48e6280a70e541cb883d0d76124400fc01f0942128c4b9401f917e127445d401786f20e441ca83971276007c36385d31296130c248894302ca22cc02984010b2a16ec4a986d90d0212842c280170d59014e42b801f0b7a1afc36385d301e2130c0b288b300a6251c0de8397072a12444a1894b013e12f44a986d90942059c2ca82bf04e209bc7a781a10666247a0b3c01f0d8e130c0b288b310ae174c07885bd0d7e014c4a384bd0bee254a029c397072a12444a18163037a252c1bc893b018e1b9424f84db02ce1f5c39982b3013e220c02981871e4225344a9418792961b9424f81bd06f224ec063888302c6136c3eb8733030e00c43ea87ad1e760f2441b827d070e1a0432687c7123e042412d87090e9a1d84808876d1a0d))) (q (ReplayFast.packedGroup 6 0x57609e82f68263027c0ae40ef83d618ec16b40c983ce08aa060c7ff1cd6079c2e18e7d21ce17aa043c0ef010e03240f581e703d243cc80a8e55051e1b242de86bf0d8e21a406081ad034a3f2c19a8eb70dca21540e68851109a1324098829706be21c415b835d10850ade34181cd06ce13240b08e6309461f54757877d0e1a0b94191429786ce07ac0f381e91b9e361c1758d6082630cdc3568310819303241a6808703ce07a480a828f0d7e06940988eb7119d04c60f380e10bee0922064c0ef0396132404382b703ce07a4374829701920aac18f8f231e4e04c480a828f0d9216f40608fcb05da243218fc08701de0a5c06482ab03d607a46cd831b1b0103260f4831f06aa032419b833b0c66261a064c0c70396079c0f49015051e1b242de86c7035a06c47e5891701920c0c44e40c98dd20d8c20e8eaf0f22126c3d8840b08120e841e38469092e25ac4ba864f0292032214bc08701de0a5c0f581e703d2405472a828f0d8e44dc497431f856e079c0f48e5512b90a5e37481cb056e07ac15582971e463c9c09889210a12255c24f849d116a300c4b1413189360aac0984297856e07a419b8297124221f413a809f0b2a3a92077c0ef010e0adc4ac835512f6170c26781eb03ce07a48799015051e219436486bf0d8e03040d681a51f960cd4489892b05da3adc4a242ed86ce07ac0f381e905561b9c0e48d9b1b02354c175c31d063e0bac1768ea686ab079c0f48e54869b021c0f381e91caa13f4282821b03ce15c468f431190aa214419c884285f3128c791429783d607a4196832f035a1b1c14b42dd8676452215bc0df0bba0a5a077c087202a079c0f4828f034a1afc2d0408783d2021c0778470830b07a413a82730b2a027c3b140ef81de0d7c48140ef810e16cc19b86b911560d24470816101de23cc2519147013e061479040ef8692238404386f901de23942d98e7b228e15dc475809f017221240638b3b01de239415288c704f3478c53b41858e7217e20aec595228d021e043827903d60d7c16b4087920603bc472834d11560cfc0df827903d60c4486187910e6e021c16e812102ba238428488f1094206220aec0ef11ca0cfc0df8161030a027c43e408792060d34455831104f223dc1a488e101de23940df90c30f121df437e81610f221cdc3c6872f0f260cfc3738363106a07ac0ee81e705b617e409088f31e02061425088f107aa23ac43f84cf0b86405c32182f911be0adc0a182ed02ba067c6788033010d0c4607788e503d6079c43f831106060d5447f434d84f207ac8c0427981de23943548903069a0cfc19d88ab04f223821a6c34d11561ae61ae86ad83d604e416a4355864a237a1a6c8f70d52240c30e80ef11ca1b9c0f581bf06aa23c40b184a10d020d347a68fb7104620940908035013e1e1c3c988011f06022c15582d5228e0d242ca88e11382028c76b876c86ab03bc47288f70d52240c30e86e709fa141428488e10d060d5435588250f263e0c15388c7180a18ec2b643558a12238434180ef11ca06fc3738363094623cc1ea863b11d623fc26785c306aa237c32383050fce1e24861435581de23941b181eb03ce26a447686450fce1e241aa887e869b12841c1427983d607a41a682788d530d7c31b467b813e451a077c0ef120619361ac863783d218ce2dd827481df03bc455887f22ee11fc47f40ef86a203bc47086830c6607a415982751daa21242ca88f31db616cc47b4633866e03bc47081eb05ae0b543208903067a04e445542b383d20aca1a1c1eb05b503be0f581e9068603ba30bc4bb089517e60e084a30fbe3e02284c1730a110d2e0f581e906963be22fbc015003a01ea2f8c35d05bd173e00b8f608b9315141238eec8aa3194c2a8407d808a01f22abc5850aae0ecc645423b8a7a08ea2d7cc91077638b22c2cc870aaf0eec1e08e1a8a1b32cc707817f19bd14260f581e90d2e0cd2281c1bf037a215227dc4a30d59136e40b89b0898f3b245ad44c3802e18a431b900e898302e489044998c760b7a238c5b304e911ae1018248889f14f4084823a888f1ddc3a343fb8cae446a1cbc65705f90e5678c85f487271bb47d14347868e09e21c8c2a91d390d5618890c483b31be42fa4187867a3bfa077c32d030e0cba00bc393072e0fec00b910308ca1af40d184e108e1014e37a84e0802f0fec02983fb089e11ac4b481d9002e142428184fb0a1a22541c88395072e22dc223844901de25b432082d305a20c444b7833f1bba377c6e68de51a360d546f1446b87f603bc23a84731149113e28684fb0a12140c236844e87f70fec23683fb093211aa1fdc4bb09320fec4b444bd87463daa25bc6e7054217aa24cc4bb08e1122e2e18c4c88e31d64238847b08fe2602238c759113611e4452446b8a1a13ec2848503089d117601b881888af3e648a4444f88f622521fdc47511350f2632b8674870f088410e8c64831306fc0b1818887071a0436e86aa86f33f6437e4355807e149c5cd8bac8663149c86542bb86320aea192c65705f10afe2d9857084f305ac19641df83be14842bd874303e9078e10d81c38a4e2e9a0ceceb3028d065e15e82f905ee1b1419841678d8a1aec33a40298dd62a6a00fc53d0dc5005e2ab8017003e1bbc4a94017803e254c1c883950052067404f81671296215c00b88e90936065c7e98946833b) (q (ReplayFast.packedGroup 6 0x16cc0b541dd83ba22c441c8f8512a105ae04380c9066e1ba433d8f5a82bb066c064815d06be260a0aec19b01e2256435c88bd04f225140b080870b96133c064833702be0d8436e878902d6405a078c6b90336021c064815d053e19340788351128919360648351116103c60648351010e057414f81dd10721aa4078895082bb1ae40cd80c9010e216443284cf019a12f40ae835f10e1057642a884302c207040648337010e0da40f581e71cc60adc3ea884d02ba1c3225ec37306990d860648337010e07ac0f3894512b2244c36e89a92292259c3c887b109790d5e31d82da86a7066c064864d11820d4c1ab828486a703241b0835312910d864bd895d06c2261c0648337010e3c9c7918791093612743d889751f2205b41e38493084208ba1b0c361019119360438869033625ec4ae80c9066e1d9c3b889870c9a252479387910e461ec43ca83bb1ed51dc6064833709463c8c3c047678ee203220cdc0c90d72066c4ae86a90ece1dc61a882848ecf261c46080c90ece25d4284892f0d0605843b8878186a225223b8c869118206f404385cb099e032419b836903d6079c36e815f0f221e247fd87e7027a190c0b582ff122d1d9e43488c1037a032419b8681094209e44a4832d02623dda13cc3510191066e064835f0335064e0c98f2f053221520cdc1e7033609e48ad88471d7a15de423808705320d3213cc2790ecd066e0cd877104f316cc13c85768ee3066c3b3c21b03d216cc6c08d1122ce370a0cdc19b0192079c8ad834903263af404380c5119623744678b3b013e22020c9c08704fa0a6c797406580ca40b20b4c16903251d8606e802a860b0c148ae475b890a10448c3475980ba01f23abc50509fa15ca3a1c4ad09c2068c7e747398a8a079c295866f1cfe18342c783a0802f005c75a472f802e3b3a38fc01716e51c2600b8fc28e0b005c45146f1802e2402377c017231d1b8e00b91e08daf005c8e546ad802e4682347c0170d1d1a2600b91ac8d0f005c8b04169802e05a233ec017186518de00b90d08c67005c8be45f9802e3db22d6c0170b5917de00b89fa8bd7005c4fc45e7802e38022dec0171f79144600b90588a1f005c7d840d1802e034225cc017201d12de00b8ff6892f005c76c4495802e3e9a238c0171ecd10b600b8a3c883b005c418440b802e3b12204c0170d11052e00b814a87ef005c73443e1802e3972015c01700550e8600b8510870f1a842ce437d851a09da1a3c4f1104d08ae0f3834704550dde064834b06c222ba1b3cb93174a1d021aac6031f690d36064835110a90d1e10d8e5e866b12548b8432f8b8a12da196c33f17710c7e10e8eb8863b1404216431b8d1612e218cc6f521b10c4644b8b8a8603037434342ef806e1f4a176c51b23350bae0e4837c85cb17541f040d7802e09f404380d685bb070477d41e58a1e44fa09fc1e5027d0ace01b8b58852f19448844285810e0a1414f82a312910a168ba808684af0354737407980f208aa110c91d02c222c2064c637019107e645884a3128906560fc84a3032907e645c849d117906562508970830b19f43408683215d05ae3c48ec30f220da406281c9103a0bc40cf415f8dba45247c188428193032443e81e7049202e42fb40c98192021c00e81e9002a057c0b588cf123a21f40c29081016a215414d819503f20c6c67f822100f231820fcc1eb003a00546848079070d06560f581e703d2351c18d8d4c830b032446781e7030a358404381e904fe0874680418590fa032446780b905c905ae159816b02be021c14c80c910fa0b9405f908082d7057c064808706d209f40f581e703d22374465816b0dba0acc79788471aa22fac6be8d99018a072416e8285063a1e443c4819f202e04f4177864305fe2322077c087129225042e280ee82e32d044a281c7111905ae46e833b119503be36c80ee82bf057c46e81951232021c064895103ce2fb20afc1eb03d20cb40b581950192021c0f3815f02e206140fc8bed116107e604380c903d607a4196816b02be05c40ca818503f2142419f894109420a5c139808703ce095c1fb8d55053602e442a42578632079c0f48cfd1a9635ec1f68d6f04ae1fb43a283f3176635aa0c2c909067e22b20b8c8cf067e22a20afc0c9010e05c40af81f9030905c60f581e9065a05ac197867d032a14240438909122223244568299037e12840b8415f8192057c0c2c1eb03d20cb40b58509119e234c45486dd037e06120b8cbb905d63dda0afc0c9063214240f581e9065e0cb40b581e71a9206840af86bb010e05c445888b905321b7418083770f221e243c38ec31e220bb440f8f3685db126c24e84e1117905c60f38cf303d2352418c82971ace0bb46b183eb07e2357c6ae817104ad0bb60f581e9065a068419786bb0a12126c25184a109c225c214bc1e9173d07460f581e7064906560f581e703d20cbc19686c521a503260ea80c9028f00740f3801517f903be2f38fc88193456c064829703ce03bc8ed822a81930a5c76a80c9010e07a442388db11ba0a8c0e585c5028e232c17688a903a206547e982eb18dd065624d849d11a605b40ca42ed8d0607a419e84a302c23b6c75f82eb8b2a441a0a3c833010e07ac0ee81e9068e051c73188a881930a5c07788d5003a005403c91db01910b9600e81e7002a34346a88079044231a214bc1e908e1) (ReplayFast.packedGroup 6 0x1ed43a7838f000607c2360c6d706c11ae60358247008a01ec746801b00ae1a1c14786c90a7e453c2c586d720091aa602b807a850b1734142467b9fc6015c02d8059003a00648508045010219ec66c8cd1199e087467188fb0d522b243bd46a98a5a15cc2a089ec830b061423a846d142229e419f8a54830b1aa435c833f03091ae6528847b16c11aa6506847b156519ee22091351fc6428402c867b1dee111400e852d1ffe1aa437986750d920a1431946a9a1423f8c02c867b1dee016c1cb80570f161ae435486c08f1f34746d0821d1ab11e2e0418e7305291dee3bd8aed08f6288a3bdc46d0ef51e06723843b19dd1dd63018ea08ecf1d9c8508fe300b219ec3ba80808ef70e8c57347759fc6016c850877508ea11b452f8a25074643bc6dc47759fc63bdc02d80570aa61dd45328aed15662df45bb8fff16c21b7418690c50f1e1ffc88f8b7901062c8c14c8da08eeb11ec5068a2314d6128c3ba8fff14a11dd67578f230ee308941188cf68ecf3f8c00e80ef01011cfe83190070e011ce623a8b7c8e6b16341f147239aee35843538d728e3334f469c86a71a411ba6045817f006a1c62369c57b071a14743008ea31d351b2e5d28626889f0e2c227412b821205fc01a822b0e4e04aa360ca55148228945f68a328d731aa42368a5d14ce28c45118a51105a28fa354c47508f62c8c5a28aed17da2d820c9c51d0af60e3424186010fca13cc3d38707032508ee084838d0af634fc6538cf7011600d4300851d047504a601a812917a5113e300851d011600d42bd844e8d1734e40bf8ca68c4b14b434480450c491a262e8912a8cf7461456485ce8c9b00bc8e846439bda05646704625a36244e2309c68921e11836779858707f90f6e21083da8b9f14b42b945b780c6017c0db45b581fe1dd22d3c6310e5d16062d98f1e8aef1b242a5825707591426284815b02ae332a284cc5102b2311a0fcc52103dd01960fc80648a0707e439c44fd83f2160227dc1f90b6d13560fc913c89a707e430644d183f2396225ec1f9231512560fc906e88b707e4309441f83f21252205c1f908150e460fc8e7e822307e4088437b83f21b4a0dbc1f9036d0dde642907b189d0d86319867486a707e403283ac869b002400180a286973eac745431b80b6091c7a142f1867e3aba15fd03318810ae6269803720650a2628084f90ae10a162d185f484f326744cc846f134108ae3d287b517f5088617182b883f31b0426884d50d96443c77b41dd8a8a15c20cdc49d1511065601b8fb483274634004841e830b2df423d8a6a82ef07bc3a587490ff21fc431284f10ef505ae23d89ea82bf1a8461e415d8d921afc2ec85d5028f1b5c33a4145982a282419d8a0a8263125c38440f18b4e16d431940ef86ba173a075c29f054a2b1a060c155206101e616582cf182d01ae09880870192079c03583510692247403c8bed120901e60f581e713520744492888708ee24ca035c131010e051414d80c50d52032419b835106ba05ac03c88c51162057c3c8872300d603ac04f91470b2a16cc46085c514e6154c115406b80d621d203cc14501920d441ae816b0262021c14d80c5018203c40ae8079013e03bc3e387351cd603ac035888c81df07e425083d5128101e607891470b2a03241a8815d030a04c404381450536086c0608337003a079c00a85b312923b6c4a283d512821284077855300f103c6098821b09fa14140789147057e08aa078c14501920d441ae816b0262021c14d86a901820cdc04f8271028e03c44c38e7b0daa3d6a0a3c09f0262021c0a2829b018a032419b815f0f221c8c03780ea828b1aa4098821b01920cdc2bb8871069a0d241ae86dd02be214442187910f1606fc39b880d028e16548a3809f028a1f1a0b5c1c9037a22c2078c0c9066e03c4798415d81920d441af8950828b03042518144828f1a0c06080c9066e13ec25a814590ca12841ea88608263051c064835d11520d7c46e8351028a233c7c187910fb6140c0608e6311aa0f5409888d2828b021c13e81928287195433a40f181e2021a098c4a101920cdc1968131182104f6210846481e31e443c787230ffe1e541e2832e818309e4043813d018a03c415180c10b8a032419b86b902d622c209ec0c10d72210a060c08701e217842e2815d0182216442886a910e21b6425e828502c2021c06684cf01920cdc0f581e70a0621541bd87910f123fec7619017027a0a2432182f105fe2132060c0c906be03241a881bd010e0314078815d02ee17140ca89511272088436c80c10722233a060c6d9037a22342678087018a0a8c1b481451212050c060873e828b133c04380c505460da40f581e7135224f406081450e7d065606480f1066e021c15180c50b8a05ae8a681311e5503c6064819b06a61ae4078816b032a0d244954195819206540ee835101920d2448e41dd81920cdc043829f0dd23c8c7938f5b0936128c24f8791013e1ec40ee8921126a249c7c886ed0b621a2c18d83c7080210e424841dd8a120d2c4bb419581920cdc04388af06ee14241a288c51162065414f8f2282d703c4428815d86920322078c6b90336032419b808706d203c40ae884310b221940e08161097a133c06688551e4e3c8c3c8849b0946127c3d8819f10e221847c88f6b08b61a2c1e38f3d10b90576064835102ba1ae41a986a903ba))))) (q (q (q (ReplayFast.packedGroup 6 0x8ec69b434d807607b43a6872b0e361f6c0ca41e182b20d320cad0851c71057e2278001024205e413d8349008a14b4775819303c201ac13b90a107ca418c040807b0436006c02b87090972453c2fd86310cc6057c69f8dc51ca638cc290836682bf057c653803b1f69057e01a81951a7a34e43458d370a3a057a227c0450a5a3bac0c9806b02f200040908e8d00f6006c13d8349089e0b6c16585010a0e15b45ea87090d7e1b02227c179087e0ffa0f0c439206e0b6a0c9c1e100b201ea0bcc5b30b5205e40c9844e89cf395c23989e0889f0fc41fa800d00020484850852d008a0564227843909ce15b477b85050c2646148908e8c89cf158c88082da889f112c3d985630c521f4c36b889508da22621a6cca7198a1d9465e42e7a07e07b20c9c17907e216cc1f383f5001a000427191350d720564843819285030a8453941e1872e0bf42a0856c82f305e419b85b30aea0c642dd8766832736fc6dd86e9195d05e629685b30ae214048508fe300b215d45648eeb072e0fc400d83e70002048431d82d90896309479982ca814f1a9c3528e52803b272414c89e2801b0034775878e801b0004006801d07d20f941f382770e02120468e8df5196237e4074817f0d421d343e784a8803b007400680011a3a00ec074874d0e3637c40bc83f51bea32c4045817f014d05e607487490fe237e4292857b0b3e1a846fa40e98a4a422a00ec00d1dd6000485083f108660fcc6ac8df1196237bc6fc844f1be50036775852d001a0fa41f283e71bf610e400e80e904ee07a438085911de6401c36b842720c615b40d6808281d30fa41f380e90e0209da074c43921421504231856307ca471477b401d88720f941f383e91dd63f8c00c80570f16007427f83e3200e2d7a072c17f0a42029200ecfe3003a00641f283e707d214b42e785710de617d482d842d084e4224040400d800242840728dfb087235646f78d1d1be237d46f981e100aa0e2c01d848308aa042420d87bf0e9e00340458cb107ea43d46fc40e5887e37ea005cea903e10006000800b19ba11146fd400b80021dec33d8247043642840058df119ba35646f78d1d088210ec0f0853d0a4a37d46f984550c02120c0c984191bf21efc1fa874f211a32c2005c21b07d20f9c6588cdd1ab237bc68e8df9006e428c21d80550a7a14945e287451be609fc3da84550c02361420c84810e010006072834d00160004222867b043642840748e53088a38cc222844103f21d14726878108aa120c40d40e981ca0d3400580010876110433d821b0a4a07bc292874b0ff205e40748e4482f31d243f8874b0ff214942bd859f0d42149472180e98cd21c2a072c34d0016000421d844508821dec33d8247043642841fa84f301ca38ac2738cb881cb14940728cbd197e19a422a8601090615fa072c525006e022c0f887450e9a1d2c3a887a50e361fe41e687db014e039407484e71c86308c6b881790cd22ffc00f81950c4e0a0417482e70bfe1a7c75344f38f0239346628e330906115401b8648869b002c1a68525000210ec220867b043613cc1f381ef0e961fe433486230c4e180472186a11c8913ce27986690a4a38e471f8601204207e2279c3f5197638e4273c6010cd206521a6c001088a4284719800b000210ec22284410ef619ec123821b069a394c2908e4106cf0fa46628d79006e015429e8bc504fa09fc39f8d96869b0f9c720400b8002111469f8001088234e48508d2b000210ec69b86010cf6002c273877b048e086c334845509e60d3469e83670e82341440487010f6a2f3a1a6c60119ea329469a87411012203c40587510f6a1c6c3f88bff071e0d341c344f387ce34ca273c3e91a65002e000843b088a1104850800b1a7e34e46958d370c02120c334845508321ed440487411ce9002e65380010ffe10ec220877b0cf6091c10d90a1001613cc2738d311a5a19a42bd86010e8239dc29c44e789ce350c2bd851d0d4219a4365882689cf1804241866908aa139c2bfcedf083113ce1c68d2f1a8233e46a284550c02078429e857b0a3a1f843f184f30da61c4c3d5870717fe0d341c7400b80021ffc21d84410cf6091c8508d391a5634dc67b800b08aa139a005c53d09061804005857f0c0219a422a84190f6a202430f86a51a0a09b469047ff888a34fa1a6c2a306990ec6754838680031dec33d824704361ffc4008cd1199e339c02a853d08aa0ec4674800107ea0f9c64f8ce5006e120c324c4e703e21d143d287b50c9214e2273c48309ce13a429c876f083100066748ce719da148440c83e919ca120c40d874503e20004001918d0ede106a40dc7a50f6a4634004841a903333b429083ff193e00dc5e2827d04fe1cfc66943b18762333a38bc0370e2e1f6a400d0a119c51ffe8508ce3086610e420b867b04361ffc1fa83e9199e1e046748ced19ca1494350904b03dd1ffe66784330872105c3bd867b048e086c668878119d2327c02a853d0a4a19a401b81f1178a06543a5874904fe13c43fc87f119a6189c41386a519da09b466f43b1887e33bc33483b08fcb0fdc23247db806e2f4a1d8c52519ce18041d886228fb31b3436186748fa7195488247b38ada3bdc2a084628ef719ec10d90a10ef51eb62bd8d4e8f2b01ec77b805908c91dee6888da11b723364222843b1b8a36f4334852508aa180431188091022) (q (ReplayFast.packedGroup 6 0x1fa40f382f6826f369c69082351c21005e2d99121026e005c1c582fa829f09dc1938268826f04dc37985b303d6005c2f985f50aca16b209bc5b305fe005c40e8e870be60e2c0a784851e2e02e441a881d05fe3a1c00b85d10b6617cc1c58813029e3cd41c98f0b01aa03e40348fad04f60cdc17e83131cc2160424d8e85082e1cfc187830d1e4e29fc5388fbb142a1e440b18136906b0bfc61a42fd9b3a4124685414f8a860bf478e814f075d207605c881c903f31e41198d1c864f09dc193827a903b16cc17f8017224203e41c585f305fa207c18d8f25107209744ed83e309661602189c81d061a0c4c5b645f9846a37da17fc5b305fd17be88a85f885ff02e400b85f30bde0bfa217c3bb1bd5005e05c91451eca16cc41a8277228e091c781807700ea10bc0008277228e43948448016885f01dc03a85670ac227a47438ef301360ebc1c583e1085e1aca370c97f08fe11e444c430b8dc20c2a2d8c35f0b3d0e562d88394907b046c0db4835817220d48a2483984be3c9241ac8352015005e00b83fc906f2f4c7cb8e9a828f157c3798705028d087e002821f044a2eea41ac5b31eca20d440fc001236e207a41ac5b304ee3d942e48f030f29087610e8004904f209c848833f06722b6a413ca8f15062a1240cca5508ea2d82405ca1108ea2aca3cac3490f1f418c1fe46ed9016418a359c3f708cd197621687948c6f18dc40c45ef84063c0a17fc0f922420c6c17e82f70d7a1b242a0838b03d6399417f42c99dc6428416445ad858210b22d1c65d06f5089e18f8d0b18a2089c678445b8dda1aca17fc36f0bde168c2d6865b08b60bfa18fcebb063e08cc1188c5a843b2f9c10e8bbe8ee31e3c3b88826906741246884135a2420bf2097c12f026a00aa0a5c14b1a3633cc1168d248297052c11c821f1ac920c664083bb1c0520be70183b31bfd088e53788208297355c1118de6813b06ac04e814a86ef0ddc7fc478b829a1e2a416cdb9076636ba413cd111aa6087c6d04073806601ca060c0310181209669583bb18ad207e40f8000904711041ff482198aa34a240fcf0b0c49207667d8a548b9b173436b481b828a285a40cc6ed0d61202e3488ef285870b0c1f0480194aa11fc5b647ff9a222e9c6d740f381ea03ca1cac6ed07291fa632d82fa8fc73a3412447bf9fda28923d9c4af1ea11eae20980008f2b164c1d0478b884a1192088ca3322d22cc2079c0f302220f823c0c6c923751dee33085e68eeb3bd4748476f8a8646123b3c13300551d9664a83c11c451d0663c83c11bd91cfe23c847b14b104ae66e8df3196237c40958df48e53128c425472788da2942391c3d91cdd1c6602f82168a0b0064282471380da26ea367c98d060626ca282c00f0a091976367865d07410c2e59e830b16d91ba634a83a08cbf1234380465b8cbe196c1d0427993de09e22c6c58d06f51b5636b82da876b32e465b83b519811b2e2c383a08d73047c06b430b8616295230fc15b0c3d1aa621c811e8cf719ec33586691c311a7e6c58d928d1f438c6584687834a3e3a33dcde90cca379a324caa30b3d187e0ac8c488c132aa463945ff83ee001422d82f509fa0e822e7c3031695167e31a857f8dd61ac2282c01b0d0d13ce36286bb0ce5130602182de89230fa473744558c620b7a205c371051a15142b686330815113e0228f8a86cf1b5c86e434d80ba44b2195c9f30cee14bc31942e9822a00aa162c6a10d4e36b2100c1630d023eda0fec05721c1077e60e9010832b3c64205417981620ffc0afc09b04ed020e3478490801b0164260807a800305e40068eeb00020484850852d008a020c1f983e9016202e427981fd0872057c0ca826b05a906560ef803b04021d143a687510f6a1cac0ca82c504620ba47158d7122ae363a174c72b00764212162cdbf1b7a2eb46cd4201807640440fa82310a42370a0efcd391a5634cc69b8d051a32120c758876f2085057e1f983e9008a14b405880b909e607f416783f307d2011429680b1017213cc0fe86110872187413a863b0c82077c6bb8dc31c62391469e822502b2042401d902909d2057a0efc2b5017201ac05f80b107d20fcc2968045058a00ac165804f06da3ccc131832b0742125429b86d5069a00ec29081f50e8a1d343a487510f4a1cac3f881951d360e341e5857b0bc2077c2cf85750cfe1c8c10d8bc504020da42e282e90fd24214304434d8e3234e46998d371a42120c0c08ab8858b02e41a641fd8242112c0fe8e4b1a7239341b3845483fb45e4135844f03fa186408e82c489e701ac0a582fd03260e2e35e86c90be907f66c181fd19ee34ac69f8d031a3214f41c5851d0d421dd20fec03b08aa37146bc8d971bb608c413f810705c607f222ac03b0a4207d43a487f108aa36448418d8c88ab14845cb86a11c7635cc3948dbe889f35dc6e18e531c7e34f43948d9486cf09ac16f434d803644b211dc0350e561c6c84741e182b21ba20afc109210a11547638726810701140af8083047610cc25d81e1010242842b587948477020c0bc83fe8107057c0bc827b069209dc775804520c6020c78186a882bf05e413d8349228e09dc775852d02be08ec1f2870120c642240698295084e125a11dc179047610cc1ff423b82be078607081790b5609ec19b800d1dd6000485083ff087e12ec3b3821b03c20d346998d3d1a56) (ReplayFast.packedGroup 6 0x11b450647618d4a2e6206cc0d90ec1214e80f84e882fb05f466345a38d7a1b1436485a28cc3198469448518072329a427c6c50d921b342d146b19a4633340bf8ca288131024358406580ca06dc1a980d9005521362ce8ea903f1212e32a86788cfb19f475541479072051a3f4c6530fd11b3e36789b6909336b46d586a11b51211e0368a1e908b15f42af4843817a0bfa420c9b7134a0cfc4df48198072303a3a0c57d181d02760d8809c8b4b06f44ce432b839607044c5419b89422e020b5c4a30335051e00b806b02d61d04195801700d616940a3432b8b4a0caa3a0c741049221020b5c24902d51c9e40c847b0e4d05ae0b585f290833bdc78e8245060d0b2e1659037163120f614f898c82d705ac41cc6f921b1157e2908ba103e910be13189d084270b5c83682de8423084c2178c7482d7084400b806b0de6157a0a2c16b02890a7e50f829f1431084661a8ef7044e2b342a2852d071618841088721027620e4026482f95c60a7c56542118422188439085d31fa220ba11ec231047a315a41cc0bd01620bfc03385ee906b02f402646219f8e1882417c2ff10470084287481d8ba618321d8c521076207c240dd1310751099613287e4828b051440d8a5b0672293a3b3c01b0ecd173663c815719b9111e18b844703e1157e2fa855f0b9a1e02400c13905bd1ffe7d681968ebb07a43ae47e98d8a194417e47bf8af22eda18fcd1118d608dc6d042279d7a089c18f90b4815702ac6d044bd897a3b823d9c545111d12ce2268451096630923c7c82307f91dc63df847b08ea2bb23b3c01902ea16da3aec58b0dad167e29681dc8b1f4494770456f8a5615ba2c5c58b0b1e0e42014c59f0d8a00a2313c1190595188685b846889d3189c27486208eab04ec3b3473f9d0a1c8423184650a9a42da109c3c1076631da108d1d504221214109815123091cd629690ac8dc31cfc40046738b7a1032247c40307fa123c39a4661877e34ea11dc17f047519761af865c8cbf17142e18a9480ff01fc040465d8b764462312c6131d3d01fe05c807e8bf300ac08cc1191079122e36686c30ce510c624584308b1b3c2451345898b1216321b3c5890bb20d9a2e4ca6f1a39156e11f82311a7515562fc8d1c812f103c2068fdb034a06c404b455186de195c27e454986922d7a245c55b0aaa2dc2218c55515c1107e7078cbf02fa33a21a5cf7120c504360868fda86530ca417bd07905950ae632b82fe81a313fc27b82f680ff01fc6db85ad1f12020403f80451b6e16b472f8ead1852034468f8f95186904d627f84f70ae101fe09a865d00fe44ac2ba86390f0109a636b878080ff198403f41358eba020432e912100fe19840348575159202043fe8135145209a462f41358aea01a4564863b1d5a17246148f75008610c203fc08101c204d46d0882d00ba01fc02188331b6a32b46878cd5057205640048bc0857f0aa43f4426988da11ec3938a67054e288a114c6c90d8e186c2de421586921e3c13b420f87fa197c20141858f66100a09ac549026a01a40c285ad1f1106162a4863b0a9247ac09a80811cbe08541398587041e08a42dd8fe104d241f40348ead05be0b5c021832900fe034420f80591f2a2b240e78184845328a42f690dd0bb61b5a107cead1fc20204614804305aa0b7c315820e842b15248f5813500d202042ca865d04da0d741a4835f042a14a42b8912b1e5215142a980e1181244848d8839704521bd478d8495095e1d52114cc5f13ea1dc43128a8115a20d2c245847b094628aa10ac549026a08542dc85a9045201a472f82bf20810d2e5108acf06062b7215fc63b0cc6437481e85510a4a0e840f785fb204108561368549026a01a40408c290dc2010c070912123a60b3c741903d2132410429287dd04621d343cf8e8b1b12430465b4185830a20ba09ac5490c7604d2107c273042a083c80c8f570595083e13982bd041e41d209ac135008630a42a4807f00ba0afc2d68676857f2ec43b887fe826b020407082df04da04d46db85ad008a30a468f8caf1b020acc688413585be09b42a480811d5a197415f85290ae214043298545026a18ba15fc08101c234541a58cad1afe022415f40a58a3602921a5d0491942345c67f8cc900720d2c83447e9854e278a3aecff301011c26384872f8e5e0a7415489cc8e5f2cd414d89fc8e1326f458046f18b7a104a312ccb11b0a0acc68e45558ab2155457142bf995a33546878035057d083e10786248a9319742ba80810a920fc489a8e891a3e30d2370d01b00b6406406982928d273dd438f4549810215243498d1f238230d2349c72120323bb4069854d1f2a448458f45498102152468f8f1d2382349a2a4c08103ce016c03f80432382454c2a491cf0a9e12142d382de8a93454c77b91870a92471c56082568c4b0a2c312466180d238ba32ec017010118f63b68e712085130e2c084c28c4b160439740798c2201e2306d0150e1117ae27b86f0897319842f5441d8b0212e210fc5810839087610f821c87b71a4c1ed45ad8c4a00020a6c14d171d1606879806a88af06f422b44b78dc227b2243c6c9237d0c4e28f875c861f0cf424342ffa22a12da17ec01700d6197217bc5070c1907661fe83e30966100a00bcf650b66451400b86f91cf6000405c80170c7a1be473d81d91f2a033c4ed84af20b5005e05c8016846b))) (q (ReplayFast.packedGroup 6 0xa8615086488b4738bc84988568b13168c231419184da0642285c56104a113f6011822289831494019823703e1121e00084871f1601ac021829510e9123e0119094885309bc0b74409848e01fa1f1c02301010e5e3ac85ac86f3428c6a7874709da41c2197c683067a3d12163c4671ded0ade260807a8543032437585630ad21022140c5bb017e2f72111c24b00fd083e01b9047211907967df913a832b091c7df41718cae3eba0b2c07f01f905161b5836f060d034e3c09112819f0de47c1402380fe01d406980230002033c06a83e907c5033e0b2807f01a63ffc06780770ad2008c0008f3513ea035403a8553224205142e0859504ed059603f807701a615a4011800101aa01d40f480b9224205160a28abf082643e43784145829a3f142de8722804f0a84500832e8047008c01390a10445008e03f8247019e034c01380b922420e5c7ff8553002e008c2ca8145213a059432c816502e2251459e8b1714aa2d74139834906be03bc2e580cd099e2d345b789f51556058436c91ed100a17920b8c16504e60cdc0b88899146603bc7a989f503c905c618181c516862c242e1828082cb05c40b2827308f60cdc0e6872506920d7c07781e51ea6065451c41e58cbe0a0450241959ea63d143418a2c82cb10a423d8273066e0d241af80ef148e282c0b28a5a82e3005c0b8847b14ad05c6139835d002e0d241af81710b9e29f20b8c01702e211ec5214171802e0c0c51a8a4b14c2284c06682b6828b008c03f80cf01a602e460490890ad23ffc2b1821b03d2196c328819501de09b4348814510dd008e03f80cf01a6009c05c80230ad2158c03a807704ee0ff40f4809b0b223bcc107802b091e18cc163861a804730242b1866d0cde008c36b858909fa0ff2011cc091ffe154c00b80230b0205c428583910bfe123a0afc52503de05763a587f90c4640743008dd4804f02e403f80d30ad201d403b8c0902be0084013815d0ffa16f416381e48ffb034c0af91b1029a2afa0aec0270cda19bc0ae825709a61624371415d804e05720afc07f00ea01dc0af802b03d209dc03f807700ea057c01580d501f606e40698fff019e154c2ffc5950b8310a439285ff08f61702392c0c9066e021c2e282808853251423d888c87c7103c12b85770d7e443a0afc07f01a601d403b802302ba1c8a069c07f00ea01dc00b88a123be0f8c0698021015a057c39183d90a220ff20afd0a101a602b41f180cf02be448400b88651ded057e0af83fc87c7005c000852d01aa46ba069c01723be01fc03b91d9019e02e400690891dee0f8c1ee80d317a90f8e00b876f2305034e00b91d900fe091c7df80d300020f8c59283fc866b09ac10941859b3a070c68540cf8ffa02e47ca80cf1e5a000403f807500ee005c8ef802b002e47647ca80cf1e5a061484481d7066a1c9421483e2866b1c941f584e10d760cd23a1c74315162bfc5768421103d1d0e3a184a3093e2bcc2108af88e872a1c547842102d519c625684210e86138436290de835b11d455a411f835a047a2bfc6a109d22e9473c42b399820acc6c944f3819219c427980f10afd0ac62f182b0912f283c23f819a858b1a941628dca912b371c3518dc89127079c033802a912343ec85385bc911f0e9c7e3427f9a0a33dc13f8d10895705fc2554119836e046404c411f8362047c06c481f8942128c57a45a583761692394c26304e9156e3948ab0884b008421286b28aab409c505431f863e08f611e881e847308e42ad85548473370468882391b41222614d8b1a90972f7c10943298c221c7a0bbc6a302ed026604c83288d2b1bd4425442f8d2a10ba2f5c5810bd51b2e019802f805e329a174c1eb05d1196e0f486ca8bff01ac00b897a8b8301ac00b889c833b1b940ce440b83ce102a100c4a1040116fe0f585fe8b4f16042d341778a3a05da15bc339056d107e2df85c10fc1066e0cd8abd1586127455b409d8cb60272173c03705cd066e0cd84a3093e2e0a147c28f083d027604e82fa910f05640ad8c4a8657071c195488584063c722f7cfd1041a1b242f7484f8d7a213a22ecd391c9a32fc22e8e4291072754334866b1ca117de32d85f690d3097443448819cde103c2ec83ae90ff186408e887e80fb016c03e487f81b216f4737450d8a1a00d601a803b194d14366678037193d0a3e147850c90fb18fc4ff8b0290ef47343e983a70e4521ae102886a8a1f08142874687a30e104443044df8a1e086226ec4dd0d0e137a14ac01321910646148829504de064243ac0d9082521ce68981c31b6121c6211844c8e0307a4391870090df37fc0e18d208e4700ac06c87228223044413c82a316f521766908183194d151e2a390448d5b0364356840e875705bc82740ed81da26ba0b7cf1310b9036e8a580db01be0eaa06bc21f02de035a42ec85d230e13d485e48658ede2b248c14111822221bc4328a3690df04448b4916a812f418c04b428f8302060c64f40d781ae0a3a435c28d0a1d066e0cd8b8890d3081401548679b7e32fc0738c9090cb11bc23e8a3090c70aa414d8b2e8bf307dc00281e90516081412e85f890c33eb4742904e90bf2a9c413863f05522c7242ecf13230e087c8a0828e8d730a3c0d681b10d7106460d681a50321216e06b86b690af215c1df8859878a321a42bce210782324a42ac47f08e62832405c80b08f6) (q (ReplayFast.packedGroup 6 0x8961a38c3b044a30dc28e803917522f2c01f8e990f2e1e941e583ed18410d1e61d8225186e30ac1a38c0d233a0f4e3e6879d0a2d0d1e01c8ba91856089461b8c3b07d2464461040399876089461b84cd184e00e461586a107a6303422c86a1099212ac3e687f30f9e203c1a38828807330ec1128c371796162460680390a3a3c1474c4589899a10cc61344cd899a30342c48c21201a0f946154589899e2f343d487072345133601c8ee8874b133c26683a48aab022c26784cb2326132c264919687a7132c264879b20a908961e98c3b044a2ea41f38c21099613241f883cd18561ea438387cd2346129c613817f08b310ec5da422597e630346008555186214a422c85b3043608940ee8bda8aab30346008bf3047e11660e18bca86830dd41a043ef8a4a11621e9c26f07de0fd45f18c21181a0f4c3d287970a2f1d4c5e540eb81d62b7c14d8b16841308cc0f841198112022c6c6406380c6082408c450f837a0802121ca77048514161a882de897f190425f45038002433225fc4bf0b7643fa27dc0e710550c8e0b08322835b21540d68a1489d7141403d4005800a189a149c0050525135e00285888233001408c4065800a019226ac0050ecd134e002875c89a300142c54495800a16da1a9c00506a5124600284fa8917001426a4391800a134a1bdc00509a10dc600284d686df001424a436d800a0e421b5c00506f506de00281b685e30f1486342ed9f9e10846ad428d800a0a34281424f8d1a16c2116c5d704d10086008802103ed087633c85690d8107de287860c8377128c17841b586921ca20a2c349028906ce32a911a835f10d425d863b0b66460c2a0854308c63bda0d3c1a707760ecc63e41a79bfa0f0463f41979f5a05344494189828e136a0b2c63b100105160648657032e0ef42ef820b0c7218ac37440d784b6035a094c2ab1f0503f6250868102c606fc3c887370f0e06240c58f370912042409440fb8e961fe438540f78376277c2aa4005828a06d40d386cd000a03f403a80fb004603dc61783b9183244a460f801308e103de07b86d1036a1242002c145000a07dc1258145000a07dc12480f70da206d422787aa828b05141b8836b02ca192426d414597ce06bc5fb81450fb218ec0d78bf7028b03dc296800503ee1b440da86c3028a09240008243235d06be07b800503ee0db40d381af06d6154c11681b317ca087412782cf04962fa481d88270c6a0512127c55303662f9410e8baf20722fd45fc85170cce1c2c408874f05da2eea10ec00503ee0b4412587bc836703dc0d98445000a0b8c116855303ee0dbc5fc848b0cce092c56941b3800a0b8c5d785530d860dbc36686790cd6056452240f7903606cc10e8553000a07dc111821d0aa600140fb837106d6093c0a380f709b5087610e881b185e06cc3fe800503ee0db40d3837104f641d42d987e30cb106ce04f81b309d508763ac821d1036302c1b8836b09d6027c3fe881f0b66205c31b481f89d6027c1b6837104ee418c7dc84ea9037302c8248bba843b1d645f881b30ffa0b3400286d10d860dbc1b8836b043a2ef45df82e3048621b23fec02301ed1ef624581448eb3302c8248bd08b1f15142c74725804601ea38cc84f0d6506060738cc282fb05f40c0817f196905f60be8e168b3b1a8c2ce8ba509d115fe28e857e8d5b1ab438c829d08fa272238cc47d13ed1ab623e88628b4b1c94667803118ad147e7c98afe80e708dc8144007a052001c03944598e961fe43a6803b0c021ef438540f3836603ca197c63508b107460e8832e884b147c74d4013802610920e0c6f91cf5046e0e085a48133046c04c439780460e5a006c017001906760e5819c8327008c0c9469780821ab2305c5b310c907ae0f5887e8bef150c40d45e782e61a5c4e8458791de0942297c0170a5e09ea05ac017016a458c1ae852f801a09ca22cc35f05410d6e0119144865f195c2f342fb8946398c19787830fae1654129873308b209da0ddc1bb037a06fc4ca40ef960e093a006c75900fe16e4137858703d244842fb802304da0034111807f0166016c0f482df05ae03bc08a886910950b0e01180f884c301fc8a240ef83d209841614077a2860942006c00d09fa1d62006c52f04de161c13681e903ee001400683f107ce111421c868701de47042c48718801b14bc006865b0a9e1d640118e2e801b09b40ea81f7000a16ec006835b051a134c31586fe801b182c30885010eb201fc03a80770432003417d475984de03e22a5c46708ca152c1d64725806600ec6254719851e202a28cc7191a76146469447198a36149c71046f19a3a070c6f646d78bb210342a1854f0445197e2ec8e6f034a103412b84110dae150c32f46d78bb210342a785430495197e7b284db06a219661bf84da81770b6c05d90368b43086c03f450b9b5e070c688431183620bec38c42939e2a0a4c2858218858b21241628894858f1bcc33a41b3979206cc10ec21d0386302a0b2c1b5034e05920d9c3110fb206cc0d386c30b421b3421d82c68c931b443618242862302e4324836f05a200141b8836b0cb20c4432f84db17ce2f945c882e302b6286a32fc00503ee11140a3465980fe192610d8445181618de0e18bc88bff44b42e7c05b0445139617184e48b9700dc81990a28ab7156c82943c98dee0f222e0c2bf13ed16b606486350c6d) (ReplayFast.packedGroup 6 0x6167298cc521d200dc72881f3110640aa0c0c52d072e000400980d9235d0106020827a8157004c73386fb0df21af429a85d3002e06047858185073e02ac00c8822815701fc03590f104f202ac1838fd105fd061673380130a6a060478586f90d7a174c00b806b20e601244f64181802601fc73386f90d7a14d40a3854503021c84033818504ba210c009807f028e061429a8e670d7a1be42a2818100ce1c842d985d308060ff406d873f0eea10dc24688350e01061629a80131cce1af437c807f028e15140b781818c423bda0bac33f05f104f68808234800b141c0d581b107ee00141338332827716cc01541199c961a8c72641078a8a14a42df40ef827202fc262819881d7111433a40af9f420f4a00ec0eb003a26e2051c00d1e5102562ee816f1b6603ba048c0e10232028a047c5650b66005c03586510e0a195c3f482630669019600983e280c3083415c402b8be6004e009808f0b6615ac00b806b0056018441c8ef700ca02443c5881d031a100421b82491d1a1f92048c0130b66018404781e5031a1e3a032c13b0025018641c8013008e00ac2b385610b6615ac00b806b04363bdc0488a7701620fdc7e283a10af20f6c05f8ef7008e17841c9838b012a10dc44b84cb1a7100ae00985610b6615ac21d804b10723bdc1c5809480270184015839f0ad6090c37d85b30716439405785670ac2005c0358ef7002602542198423084205e41d084b707ee041c1f480bf05fa076c131817500c900ae030856b015e159c2b085b300560ff477b82771de618c4438402b80c215ac2d9838b015e159c2b0801700d6178410d8ef7002602c405e802b0d6612dc180842321260e843b287bf216504be20981b108d1041e41c8ef707160e7c04a843308460ffc7798276812b005c035809480c315ac41c8ef700c2159c2b085b3002e01ac2f0821b0716041c0c28da5025e0e7c2bc857b04ee0e846cf842301361aca083c5b31b86086c2d980611a22070c2b588390ace15842f08521027a00ec0ac908b20521d34083872b024e3bdc10d855f109a09ec1a883490af21b8425c80cf1476293209ec8391dee005c03585e119aa32741cf8d4f0af215ec13b83a119ae026c1fb8fc4825f32ac6d28d4f1a15025688286b307b20252030c56b0b6615842b3812f002e01ac1f483f31072439477b806105fa141c2118fc5027a135a030d0e510723bdc1c582ed002e01ac009804901260fdc25b802b1f8a01841d082850df602fc135872903b605d40db4151879a1e2204ac463027a119a048c0910ad63bda021c0430c261c6402e86ee812302442d98095087610dc1fc4095812a15842d98091027a119c35e8e7b011e4284124413d8356068c0d891b306a50256047809502a2005c3d78248812b04e400b806b0b6615ac232843b043604f421e84370cfa225c43940918b66005c0358181008e02540488181012a005c035804707ee16cc0c783a707164774015418f83020fa48508ee68303023c2d9818103ca06361a582768303159c2b0801700d6274c77985910846135a097c21b0a15044e0c08dc2815f1be412140638266011c1668a6904ea1d54435805f80be018a047c5b30ace091c2b5808f04f609dc122801700d602bc0898211107210ec0258ef704ca135a089c01700d6044a057c01700d602bc089cfad230e17448548067209e00843aa40af84a620e48a9830b08f611e409c85ab0692293450a878314fd023e2b5808f10723bda047c567048e16cc04781a3034a02bc089809305263a441668a688227011c00b806b0056045c2a586b3092e46ca057c0470b66005c035801900ce02461c590f0811f02bc0238567048e16cc2b0801700d6023c0d581130122224c015813d0c2606d426a408f808e005c0358495025e023c049848b02a60a4a097c49507ee0ba401581b71d22045c1bd80df0a9502be0c7818d092a005c03580af025d132e0e18bb71c4d1326357912c8957148c74c44a7905e0a944444497909e0f5c2a5449182fe336217ac52b06de15c210bc2f50a9a085c00d849088b3005c035842c881309f40438496807300e480b43d380721cf20cfc039033d0f3601c870c879700e439d43bf8072201a1d4c0390fd50e9601c87e680b301643d743918a560e441d043478a861f4c1d4412d82aa04b201cc3cb173a0d1c01c83bf18610d1e1a3804100463e2c1d243cb878200e66068039068e0fcc61584cf07ea0fa41e68c37184246643964039976a0f4c1e58038874b0e9460d43d3976a0efc1a38047074a0f046188c1b173a017439243a5874a0ecc60642258a2214ac8c1822507410e961d283cd895600e21d2c3b3079a1edc3d183a507a60f343dc87a7068e0fcc61584cf07ea0fa461b872d18410f4e5eb83bb07722e542048c12879b0ecc01c9195176a0f2e2228c0c871319c435e83ca868f0e241a3803908862ed21a3c389176a00e41a38c2b08b22ea426584c903060f321c4c0390712309c21a8ba908b2132c2648c2b02fe0f361e984a687132ea422c91950f721c1c3d387cb0f3a0e2461b84cb09920f3461083eb232e30aa22cc039181a11642228ba907ca2ed4615817f0996132425380390f921ed48ca84ab8872309a22ccc0d1752308401c8445176a00e421f855518550f2e35d82ec868f0b4c60342258b060db201cc34700722ea411283f31819)))) (q (q (ReplayFast.packedGroup 6 0x1403f805d01b201ea002c0ad0002001403f80d90bfd001688b8045015a000416f8533087210fc0028cdf035a01cc0be400581921f9400c800480e7337c659911705be10fc0d6817f00e5036605682df0a66011421c91c100ea036477b800581922e8c2a5846309ae068c362800505a90366056918709f902ee2078367082502b606480fb0176040c1ce804507d20fcc2de81fd015a112c215842301b22202056c3e903fa1b24022843b045202b408a85470d2d040e07d804507d207f48d540bb81f601140648445087214cc1f481fd01761b5c82280ad0aee01ea056c6b3015a132207dc0e304f503ae290837881c7038c1f383f5008a07f4297807a81c700041f883e707ea38446598e0b1a4204dc28d8037041e038c14784f1088a19ec7da8e1481c732cc707908d041e1d1414787a5087614e470640bb8ce6103c3078611023d01ce1dc8e04807703ec07440318a56023a003c03b0062370411780071b8a07ac66c8d110a3610e46de8109047240a201dc03b03d633640ab80ea8077344410d80311b82146c0f58cd90076001c6e2822f087236f4084843f1b7e40a40f98d750e8a04b43da83e91b76120c23a841a806300c46de80071b8a10e41174031806236840f58d1119b2086c0ac810903bd00c60f58cd9045e0e5c63580311b42001c6e28d11063e40443a6872b210a10e46de4065848e0192003c0071dce16840394007800e01cc10d8397047101ce0f58cd91a2200ec6d081590a4a19a48188dbd0c3a0b6c15a8bef01d2111c81487450e9a1d2c004810502061fb439587f90ef2049c2748623062a033c0df8f8309e217f4170878d0f2202ec3b9819f1b020bcc1418258800f07ac66c8da102b219a46888525007618745f78c6b063e0f1400384c100e6111c6e0874d0e96041408181c900921cac3fc8caf024e13a407181511f0507ae0fa8dc103d607e4332820c83f307ac0fc83f503d608d46cd82d11b8a07d46888dc10a3610ec6de80fb1a2232bc01b81f5047207cc6e0423583d607e40fa82391a223704106851b203a20443a79057006e0fd465741f983ea08e46888dc10a3608d46e2866503f2366c80e88110e9e47920fcc1f51b8208d46e286651b8608e468882cd1b4e1a8c42981f8846b11140f5c1eb03eb07d4117c8331b5d07d60fa8dbd1a2211146e282010c0231ac6d082118a4a19a481084c0841b11146e242018a5a012c011848683eb10ec77380231dce46a441641eb8472142a0f2c543011d073e44385cc836f14a404741b5968e11fc26341ab81362f52032c06503b9065e0cb865f036e1754134419783d606da0c7c0ab0ae106062a2808e82f7102435b4169895a0e22096c491195d03ae03f8c6a81af13fc27b808e81833c7481b40b794d611b453c4097a09e0a341d54093839e05a2047c573002615b2031c04904f616cc2ba8063002614b42b68545010f0924041c06b008a0a540c0406380920b0a028cfdb012d012602483e900a2018c00981b70106008c0569159032e0922041c05100c60fa400981b7009201ac3c081ea80c70fa4024852d0d12063c12b8e6f0bee3c2c03581e480a30144060800107ea14b403186bb0bea45ba031c051000214b403180132285018e02885750a5a15cc1b786f90a821d5c78581ab009202c48788d2680a3030402881ab07ea14b41f480490632018c0b380b1017209ac047806b0b261cd4309877080c703040288001035605ec1fa852d07d20fcc2b1808700c6020c0b386f704d6164c36040638cc6012416d80632202059c2c9809303a202ea041c3f3010e158c296831900a200041f4843b0272020c05880b906921d540ed84d50491021e2b180130632014419b8553010e01ac1a180b71ffe10ec4fa87d30e4e009c11740c18a5a1b2435f853f018219d42b940c18d7e1b2429680132379018e2d280630a3a035c408874f21ea315c68e8ccf018234da06bc51d09d2188c35086011c85018e64a8e751bf233b47228525025901460d5817b0a5a014436486bf01ae004c031911081af14fc06480010a5a0fd41f483f31ce615cc2f0842d0cc617ec0fa859d040239d2031c0eb05bd014603183f307ea1ad400081ab02f614b41f481f50172035c2cf85710aea14dc33191eb00a1035e1fa881301ad01460fa81b500a1035e1fa81ab07e6178400b85f50de61be406b82c51b86213468840d78a5a2b341f983f50d6a06ac02480bf1082209c06b84a708f23cfa0face1303ea3482031c52d017202fc00983f501920004562856d06320b5c8f582df03b6018a100cfb500663252031c063049107d60bb8c811c1e382c019908280a339d46e18e13192a392c6bb852500a200cc3528bc504fa03b20f5c40d1cde17dc0f2c14d01b106de296914f1e8215b20dac59d0d4618fc6df857f1b7506ae10d8397063d023e04782c6833320e418c8574831f1a24206417b87ea0fa41f98e411ca6393469f817b0876391c0c78c97006614840fa904d0e8a1a9c3da8e15175a0b346ed418f809200040fe872482f734fc1fa8e530a420fa4720857b07e639342968049013e33bc0c7803b066e07d42af904d1bf60b6c3a2874d0db21e94395817b192e000420281eb0e5a391a0bdc521046e05548148127001205ec100918c831f0fd47298d3f19de00ec70a83f307d2393483f8e40831b1d4407f84ef1f99) (q (ReplayFast.packedGroup 6 0x32dc02c8b851bda05bc11f826d1bfe34a428c837503de1d243b582ad01ce321c034805d04960a2c103826d0b4e0ada02cc055002a38840368cb702de036c02c821b04fa001c6f688851a520abc1ba8dff04da388c5a480ea80db0054012834d012a09ac6ff8d2900aa096c7108007002a10a45c280590436388c28a827d190e00cc0a587690e921dac158806d14960ce419d8a13050229f204ac01502de015202cc015000e01a40408241190d015602c809504f6015400a80250315025602c821500b2388c1358d890afa34a40038b8500aa086c5db4059802a0154125904f1f5a054c105802500d61a4a02ace21002a001c0348858802b025409d8e2f01a2028c00a802f800e00943219086802b1614051831b1ad203446f6821b1a52001c02881ef0e8a1d4400a82e31ba2386c02a853d03fe362401282cd05a237fc712837500b203d4137860b005e19a44f08475088d03d66ff8d29043605dc71140d181460d441c0837f0d7a068c23484e3004a044400340a381a2086c0518d2904fa386c01280f50bfe0144123905f1ad103d61dd8c8681a301fc2c240b3908e26da051cd29000e37b4118802f04fa386c717809500a207c43a2875117fe06dc6b4409580fe155a028c5210a4a06f2012d145004601448a2802304c2092c6029187012a009444881d503460254012914500460984125904f23a6461c07a8257014609dc068832720c1028e8a2802304c2075407a8d29043638842978cb701c209b45938d88812b07548a280f5005e001c69482610436008c71081f30e921dac00b80e104fa025415880a31c4500968a2802304c2092c7d69187180a075407a80070a5e075c0d180b31fe6005c827802518b23a4412b877b057a3dd41af82e507be1a6437f836a83ab09840f291231f4a0dc40ea825083cb02e4011908922420dc47179187044507561648556837b38940218e22822347a408840bb8dd602ea0d7c007039e421a0c9c3bb1bdd051e00981470156163a0aacc8702aa3382068c0d104ed023e294808e81e7195c770408f8a8a0e54079852d0b3e0cbc04740f3872a064c0de80f304060d3c0b7825f081613e40d740f3837a064c1af904f054209ec13a80d701e641aa0dec193036f091c2ab41af86be084a0c9c3e30aae1d6c1af86b507da09ea05dc7810cea059c05d8ef0831b15a47af40738b7601ca0c5c34d04a102de05b847b0e7104be6678c9f19d62c9c669411f988a060c6484087934a26e425189be80f714b40f24079872219bc01840418082138c2d991eb00fe15d41bb8c34808316a42dc80411ffe01ac03c404186a2138c1bf81a3008206dc3b78ef680830754043837f0346138c064822300b61ebc03d80410a9e461477b4087810e16cc3888076810f1c4489385a900f3021c0218078810f1bdc0fc40798dee0d82021c013023e062c2b1854506b6021c1ad8013023e062c2a287e30086004c08f818b035e150c2a0853f09fe14ac03c84d7084204bc8b840798026047c0c58563035e15142a18ef709c613740c640438026047c0c585450ac6150c28084ff0a560fd405c826f0162087c8b7807900863bdc271818d89ce20b203cc013023e062c05c852b0ac645bc14a8545017a064c13780b104e20fd40d7854309fe0b5403c8624831706dc3158224823f01ac011912682172afc8b240c785c606343dd40af9ca6331469f87ad1c81020656b84bf010202bc57740819606020424d816915ee419c2508a8c815f289c18c8477025902068eb8a8d01021974057408184c2020427184da81030984040811f097631b2057c4e315c22c0c19f86dd06c609844dd81bd11b2087457b81630d020864287876303161cc43e18f39135a0f1c2088ae9018e07ac08580ae843312ec13089bb013e086210ec16915de11d4513421980fe219a10bc6510c35076609d807e8083010416f832905a9014605c83c300fe086c0708051001a085a028c3fd04ee026c02883fd01a2026c0ec4217a082146434f90c10769083e51484ea841b187c30442098a8606da0fec541036d07e6319867883eb04a43e28f3883d7180428e86d31d36171c3f783a50f6a0726325838e835b00cc3b0419f89b6001a0bec6bd042d003e00785ee82a3148474b414b8066082209bc0450e4904c62c08130825b30e457e84e3025a30e441c8afc825b09845a38006823f1c4c51341058a4a148472941039aee36547478e3e802b35a400f8e1a8023003c00a80110ea903ee4da8ad505562b62079d0ed06921ffa078c01304a1037626d82510492151410c4097812e46e2017c02f007e00dc65b402f90a234a2016c02d005e00cc01b8c44805f00b40178c5681ab0f5c20a40bb8dd603c41b540519fb609dc5ea826300a100b601680dd004601fc602802d0a1a03740118677088a110c05d800d080502ee286802d01ba008c33b843d01aa02ec78988610445037607980dd00f503ce7c5806b082602ec36486bf0d8e17442ea85d901e6087417a40f38f023e2c20940e38b9e419206cc5330c22116200cc1c905560062056c04901f101ce31a82a080331b747b98382800b02b40008f8901c6001422084450d6a02b4000867b0876011406480d90032017402d80730fca052c5758b0515e20e8c7048e070d42381206cc00501c601fc3d7827b01c6032453480f280e702b42814005808a) (ReplayFast.packedGroup 6 0xb4021863b0ae900b6136804107ce10e4002806b07ea14c41cf85a9013a00b4867839f00fa1ae40cf402d87ce10e41f883f5005a04ac31d8306805b010c12840238a4a00ea006c3990005001605c80f900c600bc001801501c2008c00283f1001a0f9c09780450566018c00a8003000a0fc41f3802f00460384006812f008a143401681f2808b329c69c8d3303c23472016c0630046000c00a8005001a16ec1f383f10a1a1d143a687a50e36024465f8cbb1952410c2408483197a10e433b868f226a02d40cd40058046018c00a802f000603840028cc31a7a393c67680a50a3605fc38b80511c9500160118063002a00bc070802d07ca00146608d3b015238f2002c063002a00b41f280030a1a008c0708515000a329c6998055106d00160318015005a0f94001850d005e07cc3a487f1008a001465d404580c600bc001850d03e61d243f8876b01c2172c0428007056240bc13e857917a900b60118063005e000c07083ff011200b465f8d39164e428c2e58d910e8a1d2400480850b2203fc3b587f1000e0ac4817827d09e2053c83182bb1bad00b60318003005e0054011802d00aa329c0708ccf10561c743fb87150e061a2c01180890a2a011400b8e970102166c682807509da07a4049855d08fe284a016c063000600bc00a802301120ffc28680e103e61d243b5802d025e07a42c8809b000e01fc84491210bc60ac41f083b104fa06140a786a8805b018c001802f002a008c044850d03e61d1c38187490fe21d3438d8515008a0384415802d0b360ec42768579198a451c0bc855d087214cc33191c10e323bda044c0e1198234ec72480e519d5018e8a285a1228a008c1cc81c30cc1017e51c83031619016e2408c7b02d6127c547405187ca38fa001c0a3002a00bc0014005a136001a001c003088a1104028800500b6383c65986a107ea384a02dc0a70d4a0fd465f400580a211040018445013e00143528df5087619a422e4005888a0012028c4410006111470a8e4d014e0fd466283e70306390404582e71a7d000e220844500a20fd421d83e700b638547268cc51c8e39040c1848309521f243e8822b0e3a000c0d4405b80a20f9c21d83f5088a016c44184e91012203c3da87cf00be32fc65d8cbd0906180420c846d0949017e27488110e9e203c3e782ef00bd016e028804b08760fd4222820100b602b433480bb000d017e69b8d391a662174740405b8b660f9c0648c810776001c7018197068e01ea002c0050876017a028c4450d6a016c04484450192012c21d80d100c6469c02880b680c7111403140d18332147a053c0a70231031e0338687075a0f6444940ad98f234746fd8df3035a37d202fcc811a42378470a8e0d0c02084202dc4450882001c02d91e90f02059c8d38677040203ac05680f10a8a032402582d702ca0124099827b04e6076c0fb871f00be0b0406e405b888a031c09680f504a204cc02d9065019211c429740bb86ea13a4408870f0f0a0c5c1a0815b023d028e00a802f0176028a063c663018d02ee05d8663088a031e07a88828177031c22281e7009619dc3c08167040203ac21d8441234e014405d8013021602dc00385af06b647ac09c8133101607dc25189f0818f11140f3804b088210ec063805b20ca44d477b82cd01a204e4099835f08e2066c84483dc818f031c07ac52d030103ae2cf80ab0de612f2068ce4d02be34e2063c2510259028e0178015003e1114044c6771106092c0964055a14a001a016c5e3000d007e16982cd00920804044801f00f6198c21d8347005a028c0638d1d19ee346469b815b00a9031e292815d03e1028e63c8c5d18e2315c2728c8e803f028c63c8c5d18e2322c62b8c4505c600dc00f8b0f20ad028e05186cb104a031c1dd8d6c818f14940f8874b0ef2064c0ad83bb1756374a051c669011f064c63c4089840237ec64b8d791bb60224331807b077638ca044c15b018e043c21d8e4680d3039c003405585c619a411085b5062901462b18781029a21da027c1cf098d00ce336862b051a0c440bd402f843601fc18f402581123ea412a4015800e00540288069190e00bc13e80550a8605bc06d825b031e144c27c852b1c4a34a4019823302961d143a880a30aea198c32a8025230e0eb46b4804f03f60b8416583551ba100960288007002a01a402a8543005e063c05185750a52388c2958e2502de097406d8025021a3efc4478e850792023c43e86a11c3e10dc41a82b88147001c00a805100d2321c02a8543005e063c69482330a5244ec29a81c11869025600882e880a337b400a8055021600bc0518f1304ba005402a8059190e001c04a8d2900a2052c3a287b508a6034444980eb022a045c6e890251c3903ae04a802f01463c4c12e801501a2224c08080551a52016410d8ce102aa077a068c01500aa00bc02c80111069028e00a9187012b005402a802f049201660ca90a0805f001c012805900aa00540368013012a01743d7802e812b0164003802500aa00540368013210e37b40ad8c8680db01a4242818880b30d446f691e700b20b7c712837f03460e0435e91eb048a138c7cf8025000e044433484671f9e10dc0cd8e1e80b30d441bf81a303420e0435e91eb048a138c00a80550a860094003852b0ade010c088827508ce1bb421a83f880ab3d947108015004a001c02a827d00da))) (q (q (ReplayFast.packedGroup 6 0x70c41040578c22010c07484d1059e09d2004c001002a4124000801500ae002469f405780021722004c5230cd20e6401e8c3f1d321e84387874f00ae020c0ac80088107412466740098a4600f474c87970f4a0e640658009209217ec2788821214210141e78d3307ae03a403f4057801615d48e1821b000e07c4667882102b2428418b8fbf06e60322000c397000214b409781370106015c2b180bf0c521e0420940bf814602fc06a40c586d203141e541038b861b7a071c13902063c1a00fc01f0459001600280e281670014059406d800a01b20abc005035d013e002804e82ab00145b14079803e01e207dc00501f5054e00f836082a300140da4083800a020a0a7c01f0da903de00280f6829b00142c3414b800a1ab20a3c00510f904ee0029064827300142e0412f800a113a08dc005023504ae002829481db00140764127803e1c8a08fc0050b19046600286148227007c3aa4111800a217a087c0050655043600286ce820b00144204103800a0afa080c0050e5d03fe002870881f300148b640f3800a205a078c005098d03ae00f871e81d3007c37140e5803e18ca070c00509b50376002908681b300144f840d1800a44b2064c0051cad02fe00f85bc8177001474640b9800a076a05bc005133d02d6002883e815f001441d40ad800a2692055c005136d02a600289dc814f00144ec40a5800a264a051c01f0741027600289c6813700144d34093800a273a048c0051391022e0028996811300144d14087800a2792042c005137101f6002898c80d700144e24069800a263a031c0051399016e002899c80ab00144cc4051800a2642023c0051341011600289aa807f00144c54037800a272a019c005132900be00289e6805700144cd401f800a01aa00ec05d002f00143d7401380261514019401381e6163a006c1d302da12c4536400b83b20c7c7b2800d0b6600ac00b800700164434055807f0089003600585b304f6003400a80471eca16cc01580130eca0ecc2478e308027003400a801307da011c2f0801d084a1fdc3a7833121663d942d9802b091e208200ecf650b6600ac1e083b3191a123c7144013801a005402380131eca16cc01583c1076632442478e2c8027004c0018f650b6600ac0098015072e00bc0058017221a001c05580448027007c009849b001616cc01b800b221a00fc00f83990026126c7b285b30056005c295800721ca181c055845b003a02fc04384490c1e1d0c22c836d08de129a01fc01f0732004c24d800b1eca16cc886803f000e439413a83f90c0e02ac22d9063017e10f443786f1200e0dd42ad403f8026007c24d800b0b6600de35a80bf0b6600ac005910d0732178443781c30de2209c69e8d3f077a0c242ce401f83b20c7a009c5b304f6002e7b285b30bc200dc005803503b2007c0098d3d1a72315c69f86cb070e1fd438d879f0956018c27d800680273d94005801f006a16cc8248105005e42343a680130476018a009c00b006a00bc2d98f65003e041484687490fe200dc2f08e4b1d3638ec00580510b661522005c0130016001c2d9802b007e015403f8c9480ab08cc0e1403f8016004c13581d9007e0f04631403f807e17843a04013801616cc015807f2161002e003826b006e3d942d9802b002e178400a802f01460e5c303800b1a7a34e405f83e91a6601541c38d3f002603640558813008901562d98d05005601543f7400b806e181c7b285b3005600541cb80a30b4a00bc13580bf07d2002c6768c951c96055c3af8dd900b60b3c082405b8b66002c6ca8e3f005607c43a280558f4a410c1ca805a80171784290800b00a9018e7b285b3005600541cb80a30b4a00bc01b85e119d2333c67683b119dd00de01b8063006e001c135807d03b2149c034814b0e8a1d243f687f107da149c1cc85b30056178402a83b70eb6040a034c07d007e00dc13581d90b661784034406387e6005201bc07d00c63d942d985e1006a007c8248037020a005401780a303e233b43a487f11d360f94672407d80c616cc66780a3073201f4028879513a501f60318ccf014616cc69e81d904d60fb468283990b6600ac2f0807d1a65018e0ec85b300561784031826b07e60fb400a80751a7a34cc682807d862609f413f848518a501d6824801480d332544228c6280c73d942d98035003e018c64a8d3d1ca641243ee80150e9a0f9438d8e3f02261f6a031cc431eca007c02880350b6617840318015005e0f9405780691a9e428c2bc857b0e9a323438d80070c9a02145ea40698a3a310c01a85e118ae34cc034883680c7014401a85b30bc20e6482483fd10321d042bc81ab1a09015674d81511b1901460558f64808b073c41e401f8b6609ec02282cf0027001c11e8013015616cc1c58017028e163c00f81cf131a091414f40458b66004c13d827701560e5c3ca4035994e41240018c9f00a2011466280350cd232c201ac0351986000c64f8045198a00bc65380e90e961fe41f78cbd196e13a43508433197d00d60018c9f008a33140178ca701d21d343958b8d0012049c3a587f90e8a1e942928cb7006a16546588669088e13a431181bf0dba0cfc27883e70ec60f4465d4045994e000c64f80450006015464f4045808a32da02ac02f03be01460ac8cb0808b042421c8cbc80770bc464583b91925006e00d814d075d00b616d85b305aa) (ReplayFast.packedGroup 6 0x94c04685e71f1a029433f80390c0a0c8a029c00f0cba022402991eb08f2011a03ece630fae203439987d50efa128c341833d0dfa061c76982b5024218741a882d880a703bc01f8033015205d2007c00f005f1974044400f812a036402d83d50116170c077803f001e014c2718033067e281c2a9855900fa1a54017405381b2016c1ea808b01de00fc04a8047020620143c98f8309c600ca007c00f008e014c06dc47300a9014e06c816900b5003e06c805b07aa12bc37a800f005e138418e81a3034a107456484f50ad2461c126402f81b2016c271803306c61bd404a83d50116170c25786d904fa015406d83a301ba014c2a990d700a2193c01783a90d0641dc052402f8292193c1d187c10f62117c2038417078e00bc2704053812a036402d83d50116170c36c80530bc9037604a85c3090203bc01f88030ff61ec43be8407078e18f47998f790149014e06c805b07aa022c1d184af01ba1a8402981a1034a109c261841d0ad238da06ec0d900b60f5404583a3095e38d42b4805303420694213841c81b303bc087803f20ee035e17d80a481ab1a3429d4025804a048c16e40259e1a1f5c39981cb004a04940c3402986b200a2069c4a10d0a0d9487b8f4b0c02188c40487ed0f6a107c3f0876d1ef20c3c3bf810903920efa063c0c700060e6400b805d1041031e0048d3b018e00541dc812f1a55031e1cc80091c5e0174068401b8036031a005c00b02ad032e00581548193002c8b740c580161cd2061c00b086102fe00580ec816f002c0ee40ad8016470a055c00b01e102a600580dc814f002c06c40a18016454204ac00b016d021e0058a34810b002c59a4037801600da041c00b165d02060058a9c80f3002c5854077801623e2039c00b11e901c60058b3680db002c2ba4065815601c401940618a86035c03c404f80020012021c5630ca619e2012c4a31e1a1f5c40687330faa1df43ef86db06ca12d437e81610f8e1a0c3c180a10d56180c09f80c5079a030c012404186be00a603986350dd6013c0208135008600a2027c63509e5010e2948152807b0d2401e40418b6616b201dc33f01f900be0d08492805b00bc0034011807601ec0308249009e018401d807b0ac6010c29485a90022461c02b855707e200b4880844a80230104030803b009e01ec02187810b6600440ab806d0821004600880030732155c7d68067024e045c7604061809e14a401d807b008616cc0208065000e1e040048011041e036423d80dc809f00ec03d8251009e435c01d80050cee0204717404f8076001412586771c5e461c82780df098500ee2dc804100c2020c1258007009e16cc5b48207040a00ec1d5826d0cb601dc00b845480773f6c2d1813b0075020e00380610b6622840fe820900822da458f81b10839018602785b30aea01fc0308041060e368c1e28c6680c316cc0208150809f16e48a98061009e092c86b820b10c211842d4813c809f16cc03f88570732000c0038041009d0206125820b10c2183c07540618b6614a42ba81fd04123e1c030800922dd01ee007800680db0fac1f3845080c3005c02bc0030732155a00fc5db003d01167178005007500f6348842f014500be007803d005e0a6c096804505460204886847f053d00be022800f005e04b40308ed5221a015a030c06101c20e540178045001e020c077810500da01ec418406d808a01b40d3408383b20382017c03d0532020c007802f08fe00ca041c061008a003c886857480c301140078061010604b4080910d005d020e030804501063d940558ed500af015c08c4083807a011414e80831daa443407c40839eca03ca030c3731eca038201ec00b007a01140708ed500c2218c0484061808a038476a800f01fe00f403082a9029628d2030c069001e11f407f405788fa047a01ec03d158e003c66d403d808a3b5401e404586a200f600580e08063002c040400f8016003c8f580e0801f18ec007867680270b5c04a82de801f002c009803100220454166800f10b63a5413a400f802600c416682d10016097412d8095001e0a241094031806200f41358498807b004c01e852b0cde18ac1678409043e09d408387b2807b00c403f804902de155a018c00b23d600c416f835f028e0cdc2f8862d00260ad407b80f100c21514736827706fa094c0be803d008a015c1528b4f155a47ac80282fb01c5015e05480870d060c841868bc2808b002c15482a7008a029c3c1900501c500f68f580f70016020402b803c80c300c42f891eb01ee01fc00582df06be051c19b862d0026089c040803d00ae094c13b85ed0521015e8f5800b01f61a0c15a83210efa1e243c180570156021440a83fb0219015e8f5800b01020aac56f83fb206e185a018c62d002647ac005852b0c5618d4167840904f609cc0ee807f0322044410680f080270d5c00880310a5618ac0098133026100c601882d704d604cc008878110b500c6008800b00ae09dc13d803104be0b4c29680d302ce04cc30685450876085c0514057802214a42f681dd02661832018c07f04f60b4c008803102661e04306403184ee09740088061006100f605682ab150900c63908556801301fc0048001002a086c1238043007a015c0188663010634746678d3d19ee34640ac82e307360c543bb8798810700040f1801480af002410d800100ae0054018c0310a86)) (q (ReplayFast.packedGroup 6 0x3a001c251000a000a004c07b23d63e24000800b003e00340048025004e0922004c00b1f12002400f80210ac6004413a802d09a60924014801280173e2400485690ac600040058297014600cc01780bb0086011c068803080671bd432b855100664012005cf8900120004005802d005f0124124402d802200ba005c011007609ea004cf89000200240058025049200fc013c557012e042a012cf890ad2091c01a80e52235002e1ae80010172002c124803f00820924014826b004a044c01382490ac600040268039029d002e000803d006d00267c4800100160024124802d009346942ab402d80120004016810b0aad00b68e391b8801315a42b1812b0176091c0168047002e0344004829701d5002613b8bd90012134416d40478002017401b402d8cae0c94167900480170d247c48001005a0924005826b007601061d58556801700440058276807702c405e81d0805b00441a48f890002091c01d826b0017002c1fe401985b6073c016844d003240da003c239000d002613e8008801b05c4006403f88d6003200fc01f0019000e0018660807b016400640218042003201dc00304fd00e62fc800c806f000c41040358bd60032018c27d20e900b613e80a88057000c8594029840a0032013c25f0019009612e800c8047000c685401b8006345a00cc2030019003e001850905b60ad400d4003801e01d4000800306ee001a007c0750002000c1284009813200f417b40038b4200240e180028013003c0048004801f1684007401589660304226400f83860052003c07b025a11fc00c8031001e001c512803510f621e40118029145600945018e6300fa28740a08345033a0032012c01922ee008e0038c348033001c5128cdb0056001c512800f006201045158f6301de280a003c4e30156001a006c01909c6003400c8025162a06cc0068022804b003423a8a2e80472c6c23f8a2e80330064011865d06920092011c019007647a4006801908f628ba00cc00d162e013c1a291e9007e11fc519400d801a0dcc0548006801b00b4006865d08fe2ce2006c02d0096071401b86e700920aac0068681004e04a419f84a102c607d4196879100323ddc22b838d0af6027c3c3851d08fe128434081630912048419f802d006e1b9c01c88fd0046034c25d86b10692011a013c02d08fe03bc54f400d801a00b4013847f1655009e024803702520aac0e2802d0dce11fc7ae8026801b11fc0168a9f001a2caa024c02d08fe018a01fc03b166100b6024803f009213640088051049e00b4029849d093e2a82029c04900a2014c54c85e908da2a5a029c04909b20044028824f005a014c01b8f63165a17a42368b2880a7024c251809a805b012426c801100a200b40298055013a05cc1a4842f04f63dbc074814c80ab01240e680371d961f7c3c98051005a0bac0a2805515220c0c502405580a200b40a2803700921364008824f1ec6017a029c049039a00dc76587d70e66014426c8011049e0d2402480370c760b7c090805308f628e47b18a0480a7024c599809a80a3012432e802480871bd4021818d007a068485d4049806e0124155800680930244007863b237211d40354037809200dc0778080806f021c01b8079060601440dd8082806f014c041803706e60fec06540538d3600b40128145007500de01b80518632021423f8086806f00dc024c65d00e100de041803702ea020201bd1d7010611ec0434025809e009405f8006804b011c01f8025006e01cc03b8048804b013c023805100a6238c4738a93067a009451740539ec611ec5024051809e3f9402382fb0135013e023804f0cba28e4028803b2265014604384e3070a45dc51981b900fa2812027c4e323d6012e01d847f166101267c28080808f28b4023847f1625011e516831908f62c4201fc4d900221a7201dc47b08f228da01cc21b005900d60e581c7001d00ce26882748037296450a8a7f019e2932005c27d20c50006005852d00020324124807a801700cc0058fad00363a1407a80671d8215143c0839f09bd006e019801b05b6047430c862f0a5a00cc07a800b1f5a050c37b91b9016e080c00380a908f6029a005c00b006718ec07a400b81ea1e0400d80010a5a02dc01983c902e2002a019c001003614b404782df05b602dc10d80070b4a073c007882500920d240f68035206e1d34073872b18964214647401b803600cc00082490189006e21d804b0a8a03d400d80338002015a017c04f04f601d4063402b805e00ac0378064805f01ec03f80c300da324a015c02b0cc6030c03680b300fe324a012c1610db2128c012402b825a00ac18c8ade805711ec50f402787aa2c82007c027006600e4077803f0cba022419f800f00b63c8c007805b00221974044802701de03dc01f80a91116035a007c319004e00bc023803301de03dc007802b007e0cfc01d8f83060a02a40558051110a036a01cc00f005603bc01f84a1005d009e013834501aa022401c8ed500b500e6013800f00561a0407780950dca050403485c506d20d1401f89c30faa0e948f480470c8e191402890ed00a9009e077803f09c6016c08d80a501de00fc32e808900fa0252007c0950cba022436c800f00d2171424080ef007e02bc05a805300b6138c01980f701520cfc7c18f53004e1e443c485990b2e1ec4761877d07aa022c06682871f22) (ReplayFast.packedGroup 2 0x800900da001a000c005000601140048001015a155a002c0030496000401b4003800a019c001801704a2000401540058006007412440038012000c00080050142018401b40058a0a000c000800905b60b7c2f8834906be00140568014800b000c000800904920064011801b0cd2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24308 : (runProg 6 (evenMask 217) (s24308,get4 s24308 0) p24308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h44 h76 h82 h86 h88 h90 h92 h100 h102 h104 h106
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24308 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z941,Z4903,Z941,Z941⟩,⟨(R u102 Z1975 102),(R (R (R Z6467 u40 40) u92 92) u104 104),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2920 49),Z7694,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4063 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1136,Z5058,Z1136,Z1136⟩,⟨Z2295,(R (R Z6832 u40 40) u104 104),Z2295,Z2295⟩,(R u63 Z3127 63)⟩,⟨⟨Z406,Z4364,Z406,Z406⟩,⟨Z1399,Z5310,Z1399,Z1399⟩,⟨(R u113 Z2531 113),(R Z7191 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3317⟩,⟨⟨Z690,Z4716,Z690,Z690⟩,⟨(R (R Z1654 u88 88) u92 92),Z5864,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2727 113),(R (R (R Z7404 u40 40) u88 88) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z973,(R Z4929 u76 76),Z973,Z973⟩,⟨(R u106 Z2110 106),(R (R Z6603 u40 40) u104 104),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z7751 u40 40) u104 104),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z249,(R Z4114 u76 76),Z249,Z249⟩,⟨Z1191,Z5101,Z1191,Z1191⟩,⟨Z2358,(R (R Z6903 u82 82) u88 88),Z2358,Z2358⟩,Z3194⟩,⟨⟨Z459,Z4482,Z459,Z459⟩,⟨Z1469,Z5486,Z1469,Z1469⟩,⟨(R u49 Z2548 49),(R (R (R Z7241 u40 40) u82 82) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3395⟩,⟨⟨(R u79 Z742 79),(R Z4749 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,Z6042,Z1765,Z1765⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R (R (R Z7505 u40 40) u88 88) u92 92) u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3976 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,(R Z4987 u76 76),Z989,Z989⟩,⟨(R u106 Z2180 106),Z6710,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R (R Z7802 u40 40) u104 104),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨Z300,Z4178,Z300,Z300⟩,⟨(R u90 Z1265 90),Z5191,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u102 Z2389 102),(R (R Z7019 u40 40) u104 104),(R u102 Z2389 102),(R u102 Z2389 102)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z517 15),Z4534,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5606,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2622 113),(R Z7279 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3465⟩,⟨⟨(R u15 Z762 15),Z4800,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z6190 u82 82),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u63 Z2811 63),(R (R (R Z7549 u40 40) u88 88) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4030,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1057 86),(R Z5033 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2230,(R Z6779 u88 88),Z2230,Z2230⟩,(R u127 Z3063 127)⟩,⟨⟨Z353,Z4322,Z353,Z353⟩,⟨Z1341,Z5265,Z1341,Z1341⟩,⟨(R Z2504 u104 104),(R (R Z7130 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z621 15),Z4644,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u86 Z1546 86),Z5739,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2680,(R (R Z7346 u40 40) u104 104),Z2680,Z2680⟩,Z3524⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4853,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1913,(R (R Z6322 u40 40) u104 104),Z1913,Z1913⟩,⟨Z2859,(R (R (R Z7636 u40 40) u92 92) u104 104),Z2859,Z2859⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3842,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z951,(R Z4909 u76 76),Z951,Z951⟩,⟨(R Z2001 u40 40),Z6538,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2935,Z7704,Z2935,Z2935⟩⟩,⟨⟨(R u1 Z200 1),(R Z4076 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1154,Z5068,Z1154,Z1154⟩,⟨Z2318,Z6844,Z2318,Z2318⟩,(R u127 Z3152 127)⟩,⟨⟨(R u1 Z415 1),Z4426,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1403,Z5439,Z1403,Z1403⟩,⟨(R u113 Z2535 113),(R (R Z7202 u82 82) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3325⟩,⟨⟨Z694,Z4728,Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5871,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2738 113),(R (R Z7446 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z977,(R Z4935 u76 76),Z977,Z977⟩,⟨(R u106 Z2116 106),(R (R Z6638 u40 40) u104 104),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z2994 106),(R (R Z7769 u40 40) u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4122,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1201,Z5143,Z1201,Z1201⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z6939 u40 40) u104 104),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3198⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4496,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1490,Z5498,Z1490,Z1490⟩,⟨(R u113 Z2568 113),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3417⟩,⟨⟨(R u79 Z746 79),Z4756,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1812 u100 100),(R (R Z6075 u40 40) u104 104),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z7518 u88 88),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3990,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z4997 u76 76),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R (R u106 Z2184 106) u108 108),Z6737,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u63 Z3031 63),(R (R Z7827 u40 40) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4202,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1280,Z5219,Z1280,Z1280⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7039 u82 82) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z531 15),Z4542,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5648,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2633 113),Z7296,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3491⟩,⟨⟨(R u15 Z766 15),Z4809,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1886,(R (R (R Z6206 u40 40) u82 82) u104 104),Z1886,Z1886⟩,⟨(R u63 Z2824 63),(R Z7563 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3742⟩⟩,⟨⟨⟨Z141,Z4038,Z141,Z141⟩,⟨Z1075,(R Z5045 u76 76),Z1075,Z1075⟩,⟨(R Z2240 u108 108),(R Z6795 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u44 Z3087 44)⟩,⟨⟨Z367,Z4328,Z367,Z367⟩,⟨Z1350,Z5289,Z1350,Z1350⟩,⟨(R u49 Z2511 49),(R (R Z7154 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z646 79),Z4680,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5746,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2688,(R (R Z7355 u40 40) u104 104),Z2688,Z2688⟩,Z3546⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4858,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1957 102),(R Z6358 u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2883 u40 40),(R Z7642 u92 92),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3849,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z964,(R Z4917 u76 76),Z964,Z964⟩,⟨(R Z2027 u104 104),Z6554,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2947 113),(R (R Z7715 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4080 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1177 u88 88),Z5089,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2342,(R (R Z6865 u40 40) u104 104),Z2342,Z2342⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z434 65),Z4450,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,Z5450,Z1413,Z1413⟩,⟨(R u113 Z2540 113),(R (R (R (R Z7208 u40 40) u82 82) u88 88) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3352⟩,⟨⟨Z718,(R Z4738 u76 76),Z718,Z718⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5974 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2745 113),(R (R Z7470 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z981,(R Z4960 u76 76),Z981,Z981⟩,⟨Z2135,(R (R Z6643 u40 40) u104 104),Z2135,Z2135⟩,⟨(R u106 (R u90 Z3001 90) 106),(R (R Z7780 u40 40) u104 104),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4146,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1205 u22 22),Z5147,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2378,(R (R (R Z6975 u40 40) u92 92) u104 104),Z2378,Z2378⟩,Z3225⟩,⟨⟨(R u106 Z492 106),Z4504,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1496,Z5504,Z1496,Z1496⟩,⟨(R u113 Z2573 113),(R Z7263 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3451⟩,⟨⟨(R u79 Z751 79),Z4769,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,Z6130,Z1817,Z1817⟩,⟨(R u86 Z2794 86),(R Z7527 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4002,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R Z5006 u76 76),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z6752 u82 82) u92 92),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3045 127),(R (R Z7831 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4224,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1324 90),Z5244,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7061 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z556 79),Z4550,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5661,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2645,(R Z7309 u88 88),Z2645,Z2645⟩,Z3498⟩,⟨⟨(R u79 Z787 79),Z4827,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1896 u38 38),(R Z6222 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2840 127),(R (R Z7590 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3749⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4046,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u86 Z1122 86),(R Z5049 u76 76),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u44 Z2249 44),(R (R Z6811 u40 40) u104 104),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R Z3118 u108 108)⟩,⟨⟨(R Z378 u40 40),Z4350,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1361,Z5301,Z1361,Z1361⟩,⟨(R u49 Z2518 49),(R (R Z7176 u82 82) u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z659 79),Z4694,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5750,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2696 u100 100),(R (R Z7377 u40 40) u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3559⟩,⟨⟨(R Z887 u22 22),Z4891,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u102 Z1967 102),(R (R (R Z6374 u40 40) u88 88) u104 104),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2907 u88 88),(R (R (R Z7660 u40 40) u92 92) u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z969,(R Z4922 u76 76),Z969,Z969⟩,⟨(R Z2104 u42 42),(R (R Z6574 u40 40) u104 104),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2958 113),Z7731,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4106 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1187,Z5097,Z1187,Z1187⟩,⟨Z2347,Z6871,Z2347,Z2347⟩,Z3175⟩,⟨⟨(R u65 Z446 65),Z4466,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1447,Z5461,Z1447,Z1447⟩,⟨(R u49 Z2544 49),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3376⟩,⟨⟨Z722,(R Z4745 u76 76),Z722,Z722⟩,⟨Z1712,Z5996,Z1712,Z1712⟩,⟨Z2764,(R Z7490 u88 88),Z2764,Z2764⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3931,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z985,(R Z4965 u76 76),Z985,Z985⟩,⟨(R u106 Z2170 106),(R (R Z6650 u40 40) u104 104),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u90 Z3006 90),(R (R Z7797 u40 40) u104 104),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4170,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R Z1259 u26 26),Z5186,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u102 Z2382 102),(R (R Z7002 u40 40) u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z4522,(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1503,Z5508,Z1503,Z1503⟩,⟨(R u49 Z2597 49),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3458⟩,⟨⟨Z758,Z4780,Z758,Z758⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z6174 u82 82),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R (R (R Z7532 u40 40) u88 88) u104 104),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4018,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1049,(R Z5010 u76 76),Z1049,Z1049⟩,⟨(R u44 Z2197 44),(R Z6761 u82 82),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u127 Z3056 127)⟩,⟨⟨(R u79 Z341 79),Z4241,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5255,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2454,(R (R (R Z7088 u40 40) u88 88) u104 104),Z2454,Z2454⟩,(R u63 Z3266 63)⟩,⟨⟨(R u44 Z581 44),Z4634,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u86 Z1541 86),Z5704,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u36 Z2666 36),(R (R (R Z7336 u40 40) u92 92) u104 104),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3509⟩,⟨⟨(R u79 Z794 79),Z4838,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1901 102),(R (R Z6266 u40 40) u104 104),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2849 127),(R (R Z7616 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3761⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4053 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5053 u76 76),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u44 (R u36 Z2259 36) 44),(R (R (R Z6822 u40 40) u92 92) u104 104),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,(R (R Z3122 u92 92) u108 108)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4359,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1389 u92 92),Z5306,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2527 113),(R Z7184 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3298 127)⟩,⟨⟨Z680,Z4708,Z680,Z680⟩,⟨Z1629,Z5857,Z1629,Z1629⟩,⟨Z2700,(R (R Z7382 u40 40) u104 104),Z2700,Z2700⟩,Z3585⟩,⟨⟨Z922,Z4899,Z922,Z922⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6398 u88 88),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R (R Z7671 u40 40) u92 92) u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3831,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z948,(R Z4904 u76 76),Z948,Z948⟩,⟨(R (R u102 Z1976 102) u104 104),Z6494,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u49 Z2921 49),(R (R Z7698 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4064 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1141,Z5061,Z1141,Z1141⟩,⟨Z2300,Z6836,Z2300,Z2300⟩,(R u63 Z3128 63)⟩,⟨⟨(R u1 Z408 1),Z4366,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1400,Z5311,Z1400,Z1400⟩,⟨(R u113 Z2532 113),(R Z7194 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3320⟩,⟨⟨Z691,Z4718,Z691,Z691⟩,⟨(R Z1656 u88 88),Z5868,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2731 113),(R (R Z7416 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z974,(R Z4931 u76 76),Z974,Z974⟩,⟨(R u106 Z2112 106),(R (R Z6629 u40 40) u104 104),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R Z7752 u40 40) u104 104),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4115 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1192,Z5125,Z1192,Z1192⟩,⟨Z2364,(R Z6906 u82 82),Z2364,Z2364⟩,Z3195⟩,⟨⟨Z460,Z4484,Z460,Z460⟩,⟨Z1470,Z5495,Z1470,Z1470⟩,⟨(R u49 Z2549 49),(R Z7244 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3397⟩,⟨⟨(R u79 Z743 79),(R Z4750 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1770 36),Z6062,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u102 Z2782 102),(R (R Z7509 u88 88) u92 92),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3978,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z990,(R Z4988 u76 76),Z990,Z990⟩,⟨(R u106 Z2181 106),(R Z6714 u82 82),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3018,(R (R Z7819 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z305 15),Z4184,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1267 90),Z5192,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R Z7020 u40 40) u104 104),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z518 15),Z4536,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1527 90),Z5628,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2623 113),(R Z7281 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3467⟩,⟨⟨(R u15 Z763 15),Z4802,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1834 36),(R Z6194 u82 82),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u63 Z2814 63),(R (R (R Z7550 u40 40) u88 88) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4032,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1058 86),(R Z5034 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2236 u108 108),(R (R Z6786 u40 40) u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3071⟩,⟨⟨Z354,Z4325,Z354,Z354⟩,⟨Z1343,Z5266,Z1343,Z1343⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z7138 u40 40) u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z622 15),Z4646,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5740,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2682,Z7349,Z2682,Z2682⟩,Z3525⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4855,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1923,(R (R Z6323 u40 40) u104 104),Z1923,Z1923⟩,⟨Z2872,(R Z7637 u92 92),Z2872,Z2872⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3845,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z952,(R Z4910 u76 76),Z952,Z952⟩,⟨(R Z2002 u40 40),(R (R Z6542 u40 40) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2940 113),(R (R Z7705 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4077 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1167,Z5069,Z1167,Z1167⟩,⟨Z2319,(R (R Z6849 u40 40) u104 104),Z2319,Z2319⟩,(R u127 Z3153 127)⟩,⟨⟨(R u1 Z421 1),Z4428,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1404,Z5440,Z1404,Z1404⟩,⟨(R u113 Z2536 113),(R (R (R Z7203 u82 82) u88 88) u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3326⟩,⟨⟨Z695,(R Z4733 u76 76),Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5962 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2739 113),(R (R Z7454 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z978,(R Z4936 u76 76),Z978,Z978⟩,⟨(R u106 Z2119 106),(R (R Z6639 u40 40) u104 104),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u90 Z2995 90),(R (R Z7776 u40 40) u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u86 Z276 86),Z4130,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1202,Z5144,Z1202,Z1202⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z6947 u88 88) u92 92),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,Z3200⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4498,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1491,Z5501,Z1491,Z1491⟩,⟨(R u113 Z2569 113),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3418⟩,⟨⟨(R u79 Z747 79),Z4757,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1813 u100 100),Z6094,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2791 102),(R Z7520 u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3992,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z4999 u76 76),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z6741 u40 40) u104 104),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3035 63),(R (R Z7828 u40 40) u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4206,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1287,Z5220,Z1287,Z1287⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7041 u82 82) u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z550 79),Z4544,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1533 90),Z5651,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2634 113),Z7305,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3493⟩,⟨⟨(R u15 Z767 15),Z4810,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1892 u38 38),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2826 63),(R Z7566 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3745⟩⟩,⟨⟨⟨Z158,Z4040,Z158,Z158⟩,⟨(R u86 Z1110 86),(R Z5046 u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2241,(R (R (R Z6799 u40 40) u88 88) u104 104),Z2241,Z2241⟩,(R u44 Z3091 44)⟩,⟨⟨Z374,Z4338,Z374,Z374⟩,⟨Z1355,Z5290,Z1355,Z1355⟩,⟨(R u49 Z2512 49),(R (R Z7155 u40 40) u104 104),(R u49 Z2512 49),(R u49 Z2512 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z647 79),Z4682,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5747,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2691,Z7360,Z2691,Z2691⟩,Z3547⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4879,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1958 102),(R Z6359 u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2884 u40 40),(R Z7643 u92 92),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z965,(R Z4918 u76 76),Z965,Z965⟩,⟨(R Z2028 u104 104),Z6559,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2953 113),(R (R Z7716 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4092 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1179 u88 88),Z5091,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2343,(R (R Z6866 u40 40) u104 104),Z2343,Z2343⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z437 65),Z4454,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1414,Z5452,Z1414,Z1414⟩,⟨Z2541,(R (R Z7211 u82 82) u88 88),Z2541,Z2541⟩,Z3372⟩,⟨⟨Z719,(R Z4739 u76 76),Z719,Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5978,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2750,(R (R Z7471 u40 40) u104 104),Z2750,Z2750⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3907,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,(R Z4962 u76 76),Z982,Z982⟩,⟨(R u106 Z2167 106),(R (R Z6644 u40 40) u104 104),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z3003 106),(R (R Z7781 u40 40) u104 104),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u86 Z285 86),Z4148,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1206 u22 22),Z5179,(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z6985 u40 40) u104 104),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,Z3227⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z4506,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1497,Z5505,Z1497,Z1497⟩,⟨(R u113 Z2575 113),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3452⟩,⟨⟨(R u79 Z752 79),Z4771,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R (R Z6142 u40 40) u104 104),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R Z7528 u88 88),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4004,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1023,(R Z5007 u76 76),Z1023,Z1023⟩,⟨Z2189,(R Z6754 u82 82),Z2189,Z2189⟩,⟨(R u127 Z3049 127),(R (R Z7832 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4234,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1333 90),Z5245,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7075 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z557 79),Z4552,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1538 90),Z5698,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2647,(R (R (R Z7313 u40 40) u88 88) u104 104),Z2647,Z2647⟩,Z3500⟩,⟨⟨(R u79 Z788 79),Z4834,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1897,(R Z6226 u82 82),Z1897,Z1897⟩,⟨(R u127 Z2841 127),(R (R Z7598 u40 40) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3756⟩⟩,⟨⟨⟨Z162,Z4048,Z162,Z162⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5050 u76 76),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z6818 u92 92),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,(R Z3119 u92 92)⟩,⟨⟨Z380,Z4354,Z380,Z380⟩,⟨Z1367,Z5302,Z1367,Z1367⟩,⟨(R u49 Z2524 49),(R Z7177 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z660 79),Z4696,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1606,Z5751,Z1606,Z1606⟩,⟨(R Z2697 u100 100),(R (R Z7379 u40 40) u104 104),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3575⟩,⟨⟨(R Z888 u26 26),Z4892,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1968 102),(R (R (R Z6375 u40 40) u88 88) u104 104),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R (R Z7667 u40 40) u92 92) u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,(R Z4924 u76 76),Z970,Z970⟩,⟨(R Z2105 u42 42),(R (R Z6575 u40 40) u104 104),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2961,(R (R Z7734 u40 40) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z239 65),(R Z4108 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1188,Z5098,Z1188,Z1188⟩,⟨Z2348,Z6878,Z2348,Z2348⟩,Z3177⟩,⟨⟨(R u65 Z449 65),Z4468,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1452,Z5462,Z1452,Z1452⟩,⟨(R u49 Z2545 49),(R (R Z7227 u82 82) u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3378⟩,⟨⟨Z723,(R Z4746 u76 76),Z723,Z723⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z6002 u40 40) u104 104),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R (R Z7494 u40 40) u88 88) u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3973 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z986,(R Z4979 u76 76),Z986,Z986⟩,⟨(R u106 Z2171 106),(R (R Z6651 u40 40) u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 (R u90 Z3007 90) 106),(R (R Z7799 u40 40) u104 104),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R u102 Z291 102),Z4172,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1260 u26 26),Z5187,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u106 (R u102 Z2385 102) 106),(R (R Z7009 u40 40) u104 104),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z4524,(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1504,Z5587,Z1504,Z1504⟩,⟨(R u49 Z2598 49),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3460⟩,⟨⟨(R u15 Z759 15),Z4781,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R Z6178 u82 82) u88 88),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R (R (R Z7539 u40 40) u88 88) u104 104),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4020,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1051 86),(R Z5011 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u44 Z2198 44),(R Z6767 u92 92),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u127 Z3057 127)⟩,⟨⟨(R u79 Z343 79),Z4242,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z5257,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R Z2478 u40 40),(R Z7107 u92 92),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u44 Z585 44),Z4636,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1542,Z5706,Z1542,Z1542⟩,⟨(R u36 Z2667 36),(R Z7340 u92 92),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3512⟩,⟨⟨(R Z810 u76 76),Z4845,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1905 102),(R (R Z6267 u40 40) u104 104),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2850 127),(R (R Z7617 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4055 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z5054 u76 76),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z6826 u92 92),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,(R (R Z3123 u92 92) u108 108)⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4360,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1390 u92 92),Z5307,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2528 113),(R Z7185 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3299 127)⟩,⟨⟨Z684,Z4710,Z684,Z684⟩,⟨Z1630,Z5858,Z1630,Z1630⟩,⟨(R u49 Z2706 49),Z7393,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3587⟩,⟨⟨Z938,Z4900,Z938,Z938⟩,⟨(R (R u102 Z1972 102) u104 104),Z6410,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2912,(R (R (R Z7672 u40 40) u92 92) u104 104),Z2912,Z2912⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3832,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z949,(R Z4906 u76 76),Z949,Z949⟩,⟨Z1977,(R (R Z6506 u40 40) u104 104),Z1977,Z1977⟩,⟨(R u49 Z2927 49),Z7701,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z194,(R Z4072 u76 76),Z194,Z194⟩,⟨Z1142,Z5062,Z1142,Z1142⟩,⟨Z2303,Z6839,Z2303,Z2303⟩,(R u63 Z3140 63)⟩,⟨⟨(R u1 Z411 1),Z4422,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1401,Z5312,Z1401,Z1401⟩,⟨(R u113 Z2533 113),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3323⟩,⟨⟨Z692,Z4720,Z692,Z692⟩,⟨(R (R Z1657 u88 88) u92 92),Z5869,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2732 113),(R (R (R Z7427 u40 40) u92 92) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z975,(R Z4933 u76 76),Z975,Z975⟩,⟨(R u106 Z2113 106),(R (R Z6630 u40 40) u104 104),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z7753 u40 40) u104 104),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4116 u76 76),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1199,Z5134,Z1199,Z1199⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6909 u82 82),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3196⟩,⟨⟨Z470,Z4490,Z470,Z470⟩,⟨Z1471,Z5496,Z1471,Z1471⟩,⟨(R u49 Z2550 49),(R Z7245 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3399⟩,⟨⟨(R u79 Z744 79),Z4751,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1791,Z6070,Z1791,Z1791⟩,⟨(R u86 Z2783 86),(R (R Z7510 u88 88) u92 92),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3980,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z994,(R Z4989 u76 76),Z994,Z994⟩,⟨(R u106 Z2182 106),(R (R Z6724 u40 40) u104 104),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3024 63),(R (R Z7821 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4186,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1268 90),Z5211,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u106 (R u102 Z2392 102) 106),(R (R Z7021 u40 40) u104 104),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z519 15),Z4538,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u86 Z1528 86),Z5639,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2624 113),(R Z7288 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3488⟩,⟨⟨(R u15 Z764 15),Z4807,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z6198 u82 82),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u63 Z2815 63),(R (R (R Z7551 u40 40) u88 88) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4034,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1059 86),(R Z5043 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2237 u108 108),(R Z6793 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u44 Z3085 44)⟩,⟨⟨Z356,Z4326,Z356,Z356⟩,⟨Z1344,Z5267,Z1344,Z1344⟩,⟨(R u49 Z2509 49),(R (R Z7145 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z634 15),Z4648,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5743,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2684,Z7350,Z2684,Z2684⟩,Z3536⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4856,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1955 102),(R Z6350 u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2880 u40 40),(R Z7639 u92 92),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3847,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z960,(R Z4915 u76 76),Z960,Z960⟩,⟨(R Z2024 u104 104),(R (R Z6543 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2943 113),(R (R Z7712 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4078 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1168,Z5070,Z1168,Z1168⟩,⟨Z2326,(R (R Z6856 u40 40) u104 104),Z2326,Z2326⟩,(R u127 Z3154 127)⟩,⟨⟨(R u1 Z423 1),Z4438,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1411,Z5442,Z1411,Z1411⟩,⟨(R u113 Z2537 113),(R (R Z7204 u82 82) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3327⟩,⟨⟨Z702,(R Z4734 u76 76),Z702,Z702⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5968,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2743 113),(R (R Z7461 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3616⟩⟩,⟨⟨⟨Z35,Z3883,Z35,Z35⟩,⟨Z979,(R Z4954 u76 76),Z979,Z979⟩,⟨Z2121,(R (R Z6640 u40 40) u104 104),Z2121,Z2121⟩,⟨(R u106 Z2997 106),(R (R Z7778 u40 40) u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u102 Z277 102),Z4138,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1203 u22 22),Z5145,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u106 Z2375 106),(R Z6949 u88 88),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3201⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4500,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1494,Z5502,Z1494,Z1494⟩,⟨(R u113 Z2570 113),(R Z7259 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3420⟩,⟨⟨(R u79 Z748 79),Z4764,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1814 u100 100),(R Z6102 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u86 Z2792 86),(R Z7521 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3680⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3998,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5000 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6748 u82 82),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3036 63),(R (R Z7829 u40 40) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4208,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1320 90),Z5236,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7042 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z551 79),Z4546,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u86 Z1534 86),Z5659,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2635 113),(R Z7307 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3495⟩,⟨⟨(R u15 Z768 15),Z4811,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1893 u38 38),(R Z6210 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2834 127),(R Z7567 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3746⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4042,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u86 Z1111 86),(R Z5047 u76 76),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z6802 u88 88),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,Z3099⟩,⟨⟨(R Z375 u40 40),Z4346,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1356,Z5299,Z1356,Z1356⟩,⟨(R u49 Z2514 49),(R (R Z7156 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z648 79),Z4688,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5748,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2694 u100 100),(R (R Z7363 u40 40) u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3553⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z4881,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u102 Z1959 102),(R Z6362 u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2886,(R (R (R Z7645 u40 40) u92 92) u104 104),Z2886,Z2886⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z966,(R Z4919 u76 76),Z966,Z966⟩,⟨Z2029,Z6562,Z2029,Z2029⟩,⟨(R u113 Z2955 113),(R (R Z7717 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4098 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1180 u88 88),Z5094,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2344,(R (R Z6867 u40 40) u104 104),Z2344,Z2344⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z440 65),Z4456,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1418 u26 26),Z5458,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2542 49),(R (R Z7212 u82 82) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3373⟩,⟨⟨Z720,(R Z4740 u76 76),Z720,Z720⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5991,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2753,(R (R Z7472 u40 40) u104 104),Z2753,Z2753⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3915,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z983,(R Z4963 u76 76),Z983,Z983⟩,⟨(R u106 Z2168 106),(R (R Z6646 u40 40) u104 104),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u90 Z3004 90),Z7791,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u86 Z287 86),Z4158,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1235,Z5181,Z1235,Z1235⟩,⟨(R u106 Z2380 106),Z6989,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3228⟩,⟨⟨(R u90 Z502 90),Z4510,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1499,Z5506,Z1499,Z1499⟩,⟨(R Z2593 u82 82),(R Z7270 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3455⟩,⟨⟨(R u79 Z754 79),Z4772,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1821 36),(R (R Z6143 u40 40) u104 104),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u102 Z2796 102),(R Z7529 u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4006,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1046 u22 22),(R Z5008 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 Z2191 44),(R Z6755 u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u127 Z3050 127)⟩,⟨⟨(R u79 Z335 79),Z4238,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z5247,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7085 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3264⟩,⟨⟨Z579,Z4628,Z579,Z579⟩,⟨(R u90 Z1539 90),Z5700,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u36 Z2664 36),(R Z7316 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3501⟩,⟨⟨(R u79 Z792 79),Z4835,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1899 102),(R Z6230 u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2846 127),(R (R Z7612 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3758⟩⟩,⟨⟨⟨Z173,(R Z4050 u76 76),Z173,Z173⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z5051 u76 76),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6819 u92 92),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,(R (R Z3120 u92 92) u108 108)⟩,⟨⟨Z390,Z4357,Z390,Z390⟩,⟨Z1382,Z5303,Z1382,Z1382⟩,⟨(R u113 Z2525 113),(R Z7180 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3296 127)⟩,⟨⟨Z669,Z4698,Z669,Z669⟩,⟨Z1617,Z5752,Z1617,Z1617⟩,⟨(R Z2698 u100 100),(R (R Z7380 u40 40) u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3581⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z4896,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u102 Z1969 102),(R Z6378 u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R (R Z7669 u40 40) u92 92) u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,(R Z4925 u76 76),Z971,Z971⟩,⟨(R Z2107 u42 42),(R (R Z6576 u40 40) u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2965,(R (R Z7748 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z244,(R Z4110 u76 76),Z244,Z244⟩,⟨Z1189,Z5099,Z1189,Z1189⟩,⟨Z2351,(R Z6887 u88 88),Z2351,Z2351⟩,Z3185⟩,⟨⟨(R u65 Z452 65),Z4470,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1464,Z5463,Z1464,Z1464⟩,⟨(R u49 Z2546 49),(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3380⟩,⟨⟨(R u15 Z726 15),(R Z4747 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z6003 u40 40) u104 104),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7502 u88 88) u92 92),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3974 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z987,(R Z4980 u76 76),Z987,Z987⟩,⟨(R u106 Z2172 106),Z6666,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3008 106),(R (R Z7800 u40 40) u104 104),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4174,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u90 Z1262 90),Z5188,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u106 Z2386 106),(R (R Z7016 u40 40) u104 104),(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u127 Z3249 127)⟩,⟨⟨Z512,Z4530,Z512,Z512⟩,⟨Z1510,Z5604,Z1510,Z1510⟩,⟨(R u49 Z2610 49),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3462⟩,⟨⟨(R u15 Z760 15),Z4782,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1828 36),(R Z6182 u82 82),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2806,(R (R (R Z7546 u40 40) u88 88) u104 104),Z2806,Z2806⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4026,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1052 86),(R Z5030 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2203,(R (R Z6772 u40 40) u104 104),Z2203,Z2203⟩,(R u127 Z3061 127)⟩,⟨⟨(R u79 Z344 79),Z4250,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5260,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R (R Z7111 u40 40) u92 92) u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,(R u63 Z3268 63)⟩,⟨⟨Z586,Z4638,Z586,Z586⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5728,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2669,Z7343,Z2669,Z2669⟩,Z3517⟩,⟨⟨Z811,Z4846,Z811,Z811⟩,⟨(R u102 Z1906 102),Z6310,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2852 127),(R Z7633 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3763⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4061 u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1129,(R Z5055 u76 76),Z1129,Z1129⟩,⟨(R u44 Z2261 44),Z6829,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3124⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4361,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1392 u92 92),Z5308,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2529 113),(R Z7186 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3300 127)⟩,⟨⟨Z688,Z4712,Z688,Z688⟩,⟨Z1631,Z5859,Z1631,Z1631⟩,⟨(R u49 Z2707 49),(R Z7400 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3589⟩,⟨⟨Z939,Z4901,Z939,Z939⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z6422 u40 40) u104 104),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u49 Z2914 49),Z7688,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3837,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z950,(R Z4908 u76 76),Z950,Z950⟩,⟨(R Z1998 u40 40),(R (R Z6507 u40 40) u104 104),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2932 49),Z7703,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4074 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1153,Z5067,Z1153,Z1153⟩,⟨Z2304,(R (R Z6841 u40 40) u104 104),Z2304,Z2304⟩,(R u127 Z3151 127)⟩,⟨⟨(R u1 Z414 1),Z4424,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1402,Z5432,Z1402,Z1402⟩,⟨(R u113 Z2534 113),(R Z7198 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3324⟩,⟨⟨Z693,Z4726,Z693,Z693⟩,⟨Z1659,Z5870,Z1659,Z1659⟩,⟨(R u113 Z2733 113),(R (R Z7437 u40 40) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,(R Z4934 u76 76),Z976,Z976⟩,⟨(R u106 Z2115 106),(R (R Z6631 u40 40) u104 104),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R (R Z2991 u26 26) u42 42),Z7764,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4120 u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1200,Z5135,Z1200,Z1200⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R (R Z6910 u40 40) u82 82) u104 104),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3197⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4494,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1478,Z5497,Z1478,Z1478⟩,⟨(R u49 Z2551 49),(R Z7248 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3412⟩,⟨⟨(R u79 Z745 79),Z4753,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1809,(R (R Z6074 u40 40) u104 104),Z1809,Z1809⟩,⟨(R u102 Z2787 102),(R (R (R Z7515 u40 40) u88 88) u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3982,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1006,(R Z4991 u76 76),Z1006,Z1006⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6731 u82 82),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u63 Z3025 63),(R (R Z7822 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4194,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1271 90),Z5218,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u102 Z2394 102),Z7031,(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z524 15),Z4540,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1529,Z5647,Z1529,Z1529⟩,⟨(R u113 Z2632 113),(R Z7293 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3489⟩,⟨⟨(R u15 Z765 15),Z4808,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1871,(R Z6202 u82 82),Z1871,Z1871⟩,⟨(R u63 Z2823 63),(R Z7562 u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4036,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1069,(R Z5044 u76 76),Z1069,Z1069⟩,⟨(R Z2238 u108 108),(R (R Z6794 u88 88) u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3086⟩,⟨⟨Z365,Z4327,Z365,Z365⟩,⟨Z1349,Z5288,Z1349,Z1349⟩,⟨(R u49 Z2510 49),(R (R Z7152 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z645 79),Z4678,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5745,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2686,Z7351,Z2686,Z2686⟩,Z3545⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4857,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1956 102),(R (R Z6354 u88 88) u92 92),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2881,(R Z7640 u92 92),Z2881,Z2881⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3848,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z961,(R Z4916 u76 76),Z961,Z961⟩,⟨(R Z2025 u104 104),Z6546,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2946 113),(R (R Z7714 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4079 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1176 u88 88),Z5072,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2329,(R (R Z6863 u40 40) u104 104),Z2329,Z2329⟩,(R u127 Z3162 127)⟩,⟨⟨(R u1 Z426 1),Z4440,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1412,Z5443,Z1412,Z1412⟩,⟨(R u113 Z2538 113),(R (R Z7205 u82 82) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3328⟩,⟨⟨Z708,(R Z4736 u76 76),Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5970,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2744 113),(R (R Z7468 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z980,(R Z4955 u76 76),Z980,Z980⟩,⟨Z2125,(R (R Z6642 u40 40) u104 104),Z2125,Z2125⟩,⟨(R u90 Z2998 90),(R (R Z7779 u40 40) u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u102 Z282 102),Z4142,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1204 u22 22),Z5146,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u102 Z2376 102),(R (R (R Z6952 u40 40) u88 88) u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3224⟩,⟨⟨(R u90 Z491 90),Z4502,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1495,Z5503,Z1495,Z1495⟩,⟨(R u113 Z2572 113),(R Z7261 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3434⟩,⟨⟨(R u79 Z749 79),Z4766,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1815 u100 100),(R Z6114 u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2793 102),(R (R (R Z7524 u40 40) u88 88) u104 104),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3684⟩⟩,⟨⟨⟨Z88,Z4000,Z88,Z88⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5001 u76 76),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u106 Z2187 106),(R (R Z6750 u82 82) u88 88),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3037 63),(R (R Z7830 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4210,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1321 90),Z5239,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z555 79),Z4548,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u86 Z1535 86),Z5660,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2636 113),(R (R Z7308 u88 88) u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3496⟩,⟨⟨(R u79 Z786 79),Z4812,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1894 u38 38),(R Z6218 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2837 127),(R (R Z7581 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3747⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4044,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u86 Z1112 86),(R Z5048 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u44 Z2248 44),(R Z6803 u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3108⟩,⟨⟨(R Z377 u40 40),Z4348,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1357,Z5300,Z1357,Z1357⟩,⟨(R u49 Z2515 49),(R (R Z7157 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z656 79),Z4692,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5749,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2695,Z7375,Z2695,Z2695⟩,Z3555⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z4890,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u102 Z1960 102),(R (R (R Z6373 u40 40) u88 88) u104 104),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2896,(R (R (R Z7653 u40 40) u92 92) u104 104),Z2896,Z2896⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,(R Z4920 u76 76),Z967,Z967⟩,⟨Z2083,Z6566,Z2083,Z2083⟩,⟨(R u113 Z2956 113),Z7727,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4100 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,Z5096,Z1181,Z1181⟩,⟨Z2345,(R (R Z6868 u40 40) u104 104),Z2345,Z2345⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z441 65),Z4458,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1420 u26 26),Z5460,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u49 Z2543 49),(R (R Z7214 u82 82) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3375⟩,⟨⟨Z721,(R Z4743 u76 76),Z721,Z721⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5994,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2755,(R (R Z7473 u40 40) u104 104),Z2755,Z2755⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3930,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z984,(R Z4964 u76 76),Z984,Z984⟩,⟨(R u106 Z2169 106),(R (R Z6647 u40 40) u104 104),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z3005 106),Z7795,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u102 Z288 102),Z4168,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1247,Z5185,Z1247,Z1247⟩,⟨(R u106 Z2381 106),(R (R Z6994 u40 40) u104 104),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3229⟩,⟨⟨(R u106 Z503 106),Z4512,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1500,Z5507,Z1500,Z1500⟩,⟨Z2594,(R (R (R Z7272 u40 40) u82 82) u104 104),Z2594,Z2594⟩,Z3456⟩,⟨⟨(R u79 Z757 79),Z4773,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1822 36),Z6162,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u86 Z2797 86),(R Z7530 u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4008,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1048 u22 22),(R Z5009 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 Z2192 44),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u44 Z2192 44),(R u44 Z2192 44)⟩,(R u127 Z3051 127)⟩,⟨⟨(R u79 Z340 79),Z4240,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5254,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7087 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u44 Z580 44),Z4630,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u86 Z1540 86),Z5702,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2665,(R Z7332 u92 92),Z2665,Z2665⟩,Z3508⟩,⟨⟨(R u79 Z793 79),Z4836,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1900 102),Z6255,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2847 127),(R (R Z7614 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3759⟩⟩,⟨⟨⟨Z179,(R Z4052 u76 76),Z179,Z179⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5052 u76 76),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u44 Z2252 44),(R Z6820 u92 92),(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R (R Z3121 u92 92) u108 108)⟩,⟨⟨(R Z401 u104 104),Z4358,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1388 u92 92),Z5304,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2526 113),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3297 127)⟩,⟨⟨Z671,Z4706,Z671,Z671⟩,⟨Z1628,Z5824,Z1628,Z1628⟩,⟨(R Z2699 u100 100),(R (R Z7381 u40 40) u104 104),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3582⟩,⟨⟨Z917,Z4898,Z917,Z917⟩,⟨(R u102 Z1970 102),(R Z6390 u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R (R Z7670 u40 40) u92 92) u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z972,(R Z4926 u76 76),Z972,Z972⟩,⟨(R Z2108 u42 42),(R (R Z6602 u40 40) u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2986 u42 42),(R (R Z7750 u40 40) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z247,(R Z4112 u76 76),Z247,Z247⟩,⟨Z1190,Z5100,Z1190,Z1190⟩,⟨Z2352,(R (R Z6894 u40 40) u104 104),Z2352,Z2352⟩,Z3189⟩,⟨⟨Z455,Z4472,Z455,Z455⟩,⟨Z1465,Z5484,Z1465,Z1465⟩,⟨(R u49 Z2547 49),(R (R Z7235 u82 82) u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3392⟩,⟨⟨(R u15 Z741 15),(R Z4748 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z6034 u82 82),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7504 u88 88) u92 92),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3975 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z988,(R Z4985 u76 76),Z988,Z988⟩,⟨(R u106 Z2179 106),Z6670,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u90 Z3009 90),(R (R Z7801 u40 40) u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4176,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u90 Z1264 90),Z5189,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u102 Z2388 102),(R (R Z7018 u40 40) u104 104),(R u102 Z2388 102),(R u102 Z2388 102)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z513 15),Z4532,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1516,Z5605,Z1516,Z1516⟩,⟨(R u113 Z2621 113),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3464⟩,⟨⟨(R u15 Z761 15),Z4783,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u44 (R u36 Z1832 36) 44),(R (R Z6186 u82 82) u92 92),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u63 Z2808 63),(R (R (R Z7548 u40 40) u88 88) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4028,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1053 86),(R Z5032 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2215,Z6776,Z2215,Z2215⟩,(R u127 Z3062 127)⟩,⟨⟨(R u79 Z346 79),Z4318,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z5264,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z7121 u40 40) u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,(R u63 Z3269 63)⟩,⟨⟨Z618,Z4640,Z618,Z618⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5730,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2678,Z7345,Z2678,Z2678⟩,Z3521⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4847,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1912,Z6314,Z1912,Z1912⟩,⟨Z2855,(R Z7635 u92 92),Z2855,Z2855⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4062 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1130,(R Z5056 u76 76),Z1130,Z1130⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6830,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,(R u63 Z3125 63)⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4362,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1393,Z5309,Z1393,Z1393⟩,⟨(R u113 Z2530 113),(R (R Z7188 u82 82) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3316⟩,⟨⟨Z689,Z4714,Z689,Z689⟩,⟨(R (R Z1653 u88 88) u92 92),Z5863,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2719 49),(R Z7401 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3591⟩,⟨⟨Z940,Z4902,Z940,Z940⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6454 u92 92),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u49 Z2917 49),(R (R Z7690 u40 40) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24308 ok24308)
