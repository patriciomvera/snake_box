import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s34177 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 7231889363602151653384) (lf 57349)) (node (lf 1368103) (lf 1116971880478834704) (lf 9003002001051137835064) (lf 1368103)) (node (lf 4899512329) (lf 1116988373153251374) (lf 4899512329) (lf 4899512329)) (node (lf 1117024664621465828) (lf 1004418175020449804) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9664798852) (lf 3375457) (lf 7453232280287582666764) (lf 9664798852)) (node (lf 11745452199) (lf 981886979388424216) (lf 11745452199) (lf 11745452199)) (node (lf 102158438002440724053245970) (lf 1135007169977679926) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1657395039200723052) (lf 115455096930340) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1187983) (lf 136350381572120) (lf 9002956945263654748180) (lf 1187983)) (node (lf 1499191) (lf 8264952078723155656732) (lf 1499191) (lf 1499191)) (node (lf 67626206978131) (lf 136347495596104) (lf 67626206978131) (lf 67626206978131)) (node (lf 16577650871) (lf 1044957721042681906) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111115) (lf 136352529055816) (lf 7453286337776762372134) (lf 14698111115)) (node (lf 3959791645) (lf 810742495222071340) (lf 3959791645) (lf 3959791645)) (node (lf 876647) (lf 747672311309844488) (lf 876647) (lf 876647)) (node (lf 2056439) (lf 1044950575089516626) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1204363) (lf 3424567) (lf 7748461248061741924360) (lf 1204363)) (node (lf 7046750245) (lf 981870486713761816) (lf 9003002007648207601732) (lf 7046750245)) (node (lf 1663173) (lf 8855274923874838855732) (lf 1663173) (lf 1663173)) (node (lf 16846250187) (lf 1004393986301149204) (lf 16846250187) (lf 16846250187))) (node (node (lf 80999653353768227677749252) (lf 3309933) (lf 9002893890470824935436) (lf 80999653353768227677749252)) (node (lf 32439284441139) (lf 136347495497752) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158341) (lf 9298086856935755857978) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679251) (lf 860285396503117862) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 783720904101576748) (lf 828755793682972708) (lf 14161207443)) (node (lf 1515577) (lf 85766739329052) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 1080977167783460942) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1121531563521933496) (lf 1062972119954849848) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 990879889489084564) (lf 1135039058432458864) (lf 9002956955159259398182) (lf 990879889489084564)) (node (lf 1564735) (lf 9297996777246626889772) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 891817738707189768) (lf 1925283) (lf 1925283)) (node (lf 8658034785) (lf 1099005860212703327) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 7748542312855034740744) (lf 10000343173)) (node (lf 102816082665643) (lf 95661806960664) (lf 9003074085033454960744) (lf 102816082665643)) (node (lf 15906611397) (lf 1135006070465953844) (lf 15906611397) (lf 15906611397)) (node (lf 15906726061) (lf 1004418175557320724) (lf 15906726061) (lf 15906726061))) (node (node (lf 95118293049477) (lf 3449251) (lf 6789149498030877360148) (lf 95118293049477)) (node (lf 8929061901273753084066) (lf 1117010363385823256) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804116164807) (lf 131948912115776) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329169461) (lf 1062954526560845862) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 85771907383428) (lf 837768497676632116) (lf 990893079265738788) (lf 85771907383428)) (node (lf 66524279119897) (lf 1134992876326420508) (lf 66524279119897) (lf 66524279119897)) (node (lf 12839492374438441861148) (lf 1117015860944044116) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9298289549712696230074) (lf 1044957722250641476) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269903) (lf 702640712344371216) (lf 8707746001783609655338) (lf 1269903)) (node (lf 1728707) (lf 963864884029325356) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 1062924286098661384) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 666607514057605128) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3490127) (lf 6789068428839538032652) (lf 11208417415)) (node (lf 7315234859) (lf 1080962874132037656) (lf 7315234859) (lf 7315234859)) (node (lf 1974479) (lf 837769590544482358) (lf 1974479) (lf 1974479)) (node (lf 7449731119) (lf 122606955348004) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956871) (lf 1134996725959720976) (lf 7748461254658811691028) (lf 9731956871)) (node (lf 7852204085) (lf 774704903452196892) (lf 7852204085) (lf 7852204085)) (node (lf 8120885273) (lf 1080987063388209216) (lf 8120885273) (lf 8120885273)) (node (lf 1135043461982863540) (lf 1044940128319766570) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1677893641) (lf 113260637044800) (lf 1044950569250865188) (lf 1677893641)) (node (lf 102816351084699) (lf 9298140883638609985564) (lf 102816351084699) (lf 102816351084699)) (node (lf 778327) (lf 9298276025712291807322) (lf 778327) (lf 778327)) (node (lf 9445872513900345131228) (lf 1098987168514957382) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 4362346513) (lf 837748700360425488) (lf 9002902918560800620594) (lf 4362346513)) (node (lf 98531217821732469624815622) (lf 819750793988456494) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 1004396184787566604) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 882780298319003656) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 90119) (lf 3244331) (lf 8560054936911655288840) (lf 90119)) (node (lf 88859811120685952352403462) (lf 9298167898639304491024) (lf 8117459212916736180292) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 9298167915131978907694) (lf 1663051) (lf 1663051)) (node (lf 136355549880548) (lf 1044912086343999500) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 5033517067) (lf 3514795) (lf 9002758782482003574796) (lf 5033517067)) (node (lf 16040452263) (lf 117653516058648) (lf 16040452263) (lf 16040452263)) (node (lf 1089990970954113218) (lf 963872580610555962) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16175194349) (lf 122610311200804) (lf 16175194349) (lf 16175194349))) (node (node (lf 1187981) (lf 810737553593761820) (lf 9003056024455457079316) (lf 1187981)) (node (lf 93696104730989123407757334) (lf 819740898383806492) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 1117010363385823304) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121131065) (lf 882810542673657912) (lf 8121131065) (lf 8121131065))) (node (node (lf 1946329101) (lf 117660831105108) (lf 7231952430489609371686) (lf 1946329101)) (node (lf 4362510365) (lf 9297969755648862617644) (lf 4362510365) (lf 4362510365)) (node (lf 106994141370981130044981282) (lf 1004396184519131144) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023663) (lf 1098993770618060882) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1089541) (lf 3277117) (lf 9002839845076273135624) (lf 1089541)) (node (lf 3825508361) (lf 1134992876326060056) (lf 8560280150977884684358) (lf 3825508361)) (node (lf 14832722117) (lf 98961684168756) (lf 14832722117) (lf 14832722117)) (node (lf 1941613) (lf 801722103908155412) (lf 1941613) (lf 1941613))) (node (node (lf 9887652997285959254020) (lf 3408241) (lf 8707854071681992327180) (lf 9887652997285959254020)) (node (lf 63225878437907) (lf 1008919572671741976) (lf 63225878437907) (lf 63225878437907)) (node (lf 7852499029) (lf 1135009369000935482) (lf 7852499029) (lf 7852499029)) (node (lf 16577896691) (lf 882810541465698342) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 94568939257900) (lf 990885382684229668) (lf 1220629)) (node (lf 66524279136309) (lf 981870486714056732) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057755) (lf 8265105228598277226574) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615707) (lf 1004411581708681284) (lf 8389615707) (lf 8389615707))) (node (node (lf 270351) (lf 837748699420622864) (lf 8707908129171172032550) (lf 270351)) (node (lf 516143) (lf 963864884029161516) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 909801897895477256) (lf 7315726437) (lf 7315726437)) (node (lf 8657838145) (lf 5460866824533992112136) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13221666949) (lf 3227975) (lf 9002920909869565952008) (lf 13221666949)) (node (lf 129205167038635) (lf 1008901980485435416) (lf 129205167038635) (lf 129205167038635)) (node (lf 1062970471896088716) (lf 9298086853637220974644) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175177901) (lf 1044916484390510612) (lf 16175177901) (lf 16175177901))) (node (node (lf 6346382602072256233604) (lf 3416479) (lf 8560036929110215540756) (lf 6346382602072256233604)) (node (lf 1482805) (lf 1080987063388209176) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 1008919572671742016) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 112434528969722038816768052) (lf 1098969576328912934) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 98966516703364) (lf 100066497396790) (lf 891820483057057828) (lf 98966516703364)) (node (lf 8120639513) (lf 8265069172313467502620) (lf 8120639513) (lf 8120639513)) (node (lf 123709890977949) (lf 1135043453861691476) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329366109) (lf 1098986069003329604) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564823) (lf 774698305040252944) (lf 8560199070791429079082) (lf 1564823)) (node (lf 11953940559313576148996) (lf 1116987273641623596) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1099008067021611204) (lf 1099000913752653832) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3178765) (lf 7231790284410349322248) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122313) (lf 3178841) (lf 747674506507878412) (lf 1122313)) (node (lf 59926403915789) (lf 100059853537304) (lf 59926403915789) (lf 59926403915789)) (node (lf 1974497) (lf 9297996782744185028662) (lf 1974497) (lf 1974497)) (node (lf 16175194287) (lf 101161445556260) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706443) (lf 100066497314840) (lf 9002839851673342902292) (lf 13892706443)) (node (lf 3557072917) (lf 8855211860285916020764) (lf 3557072917) (lf 3557072917)) (node (lf 8120868937) (lf 1135039055815114816) (lf 8120868937) (lf 8120868937)) (node (lf 2023543) (lf 1098971775352168490) (lf 2023543) (lf 2023543))) (node (node (lf 84626873552489231146975240) (lf 123151745286179) (lf 1098999263142838308) (lf 84626873552489231146975240)) (node (lf 855786745484361882) (lf 9150666010240467468316) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827031) (lf 14965792804) (lf 1827031) (lf 1827031)) (node (lf 1139548161054703836) (lf 990902975072010314) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15100813469) (lf 79170474868752) (lf 9003074055346641010738) (lf 15100813469)) (node (lf 1035945575865442498) (lf 95662343979054) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15503777959) (lf 828739303625916428) (lf 15503777959) (lf 15503777959)) (node (lf 3424537) (lf 990866690986508296) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440943) (lf 7305712368694143107080) (lf 77978150488493595035746308)) (node (lf 127005875298439) (lf 810733698323546136) (lf 8117477227315245695044) (lf 127005875298439)) (node (lf 12175328513094792527882) (lf 819754093865517108) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315742763) (lf 1098983321835044876) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 3309923) (lf 8707628891700623392780) (lf 13624254603)) (node (lf 16174653585) (lf 136347495432216) (lf 16174653585) (lf 16174653585)) (node (lf 8929206034056095482002) (lf 1116994970222854202) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175177961) (lf 129755190755364) (lf 16175177961) (lf 16175177961))) (node (node (lf 3422724115) (lf 85766403784732) (lf 828753594659684388) (lf 3422724115)) (node (lf 101717107859607) (lf 837755297430192156) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439131) (lf 1117015860944044104) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775456441) (lf 1004411580903374904) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85837127537679366701088780) (lf 136352529055828) (lf 9002839861568947552294) (lf 85837127537679366701088780)) (node (lf 8389140509) (lf 8264961094718503436332) (lf 8389140509) (lf 8389140509)) (node (lf 1876163) (lf 828737102455177224) (lf 1876163) (lf 1876163)) (node (lf 1958079) (lf 1062970465587028060) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 8117450172732132589576) (lf 4630585349)) (node (lf 1333122668064718856) (lf 94562832187416) (lf 8560280153176907939914) (lf 1333122668064718856)) (node (lf 14832722061) (lf 1116991671687970868) (lf 14832722061) (lf 14832722061)) (node (lf 13429734148749317144620) (lf 882810540257738772) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 95118293049483) (lf 3506545) (lf 828743699055018004) (lf 95118293049483)) (node (lf 92487031319405306755432466) (lf 119852807913496) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7852433429) (lf 9150666026733141884986) (lf 7852433429) (lf 7852433429)) (node (lf 16577880275) (lf 909832139229970470) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801187861) (lf 963864889196724268) (lf 882803388063301668) (lf 46732801187861)) (node (lf 3825655833) (lf 1134992876326354972) (lf 3825655833) (lf 3825655833)) (node (lf 68725718605853) (lf 1008923970718318676) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599019) (lf 945863686705791044) (lf 16980599019) (lf 16980599019))) (node (node (lf 778255) (lf 1008885487810838544) (lf 9002812842170206535722) (lf 778255)) (node (lf 11806492703664705568800) (lf 1135001672419377196) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852630117) (lf 1004418174752014344) (lf 7852630117) (lf 7852630117)) (node (lf 17249018097) (lf 6789032397843495747592) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4764803079) (lf 3162443) (lf 9002956938666584981512) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 837768490630152216) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12322920488879339945998) (lf 1080962874132299828) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980484269) (lf 1062972117538930708) (lf 16980484269) (lf 16980484269))) (node (node (lf 3154255887) (lf 3539327) (lf 9002776801278559600660) (lf 3154255887)) (node (lf 3557187621) (lf 1135039055815114776) (lf 3557187621) (lf 3557187621)) (node (lf 5839167561) (lf 119852807913536) (lf 5839167561) (lf 5839167561)) (node (lf 136905641320629) (lf 1004410480452206634) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5838921751) (lf 927843788759089210) (lf 1062957271447273508) (lf 5838921751)) (node (lf 136351858475188) (lf 1008892084881096732) (lf 136351858475188) (lf 136351858475188)) (node (lf 16980386013) (lf 8855446079352376918102) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658419804) (lf 945864779774967878) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1318945) (lf 6862999522521609830416) (lf 8707908131370195288106) (lf 1318945)) (node (lf 125357547602052) (lf 9298140892434703007788) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047274567) (lf 105012755988492) (lf 7047274567) (lf 7047274567)) (node (lf 3293453) (lf 8117233999950018412552) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4899086345) (lf 3473755) (lf 882782497342259212) (lf 4899086345)) (node (lf 130303739125901) (lf 963870381587218456) (lf 130303739125901) (lf 130303739125901)) (node (lf 131956429406352) (lf 1080963973643763766) (lf 131956429406352) (lf 131956429406352)) (node (lf 16040911023) (lf 122608700391460) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842263877932630150) (lf 13086818328) (lf 8560172037099036901396) (lf 7600842263877932630150)) (node (lf 101716973740181) (lf 783712102706954268) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510157849) (lf 981897974504865864) (lf 6510157849) (lf 6510157849)) (node (lf 16712130803) (lf 882803389875388466) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107144219) (lf 138549404860480) (lf 6567806593440074252326) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 6715398563727063498796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450695200) (lf 1004379691844468744) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007727) (lf 1044957722653294666) (lf 1007727) (lf 1007727))) (node (node (lf 319523) (lf 981863889644355600) (lf 8560172056890246201400) (lf 319523)) (node (lf 8486466157489704943750) (lf 1135002771931004974) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642313) (lf 1004410478438940684) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473695) (lf 6272640657369000624136) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3162419) (lf 9002812823478508863496) (lf 1335429)) (node (lf 1035927981061849222) (lf 85766739034136) (lf 8560235113882099269700) (lf 1035927981061849222)) (node (lf 15772377291) (lf 837768491032854580) (lf 15772377291) (lf 15772377291)) (node (lf 16846266603) (lf 81370236092436) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624500363) (lf 3506539) (lf 8707691942095406694412) (lf 13624500363)) (node (lf 131953073684624) (lf 117653516124184) (lf 131953073684624) (lf 131953073684624)) (node (lf 5704933397) (lf 1008908577555415098) (lf 5704933397) (lf 5704933397)) (node (lf 17248952553) (lf 134148203995172) (lf 17248952553) (lf 17248952553))) (node (node (lf 10403094675) (lf 1008895937198424092) (lf 1044926379994693668) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 8264979100320919928860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855771) (lf 1135043453861691464) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956185273) (lf 1004423675531460664) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121506840682645) (lf 1117010368419266646) (lf 9002893904764476096550) (lf 121506840682645)) (node (lf 8388976669) (lf 837764094328520748) (lf 8388976669) (lf 8388976669)) (node (lf 1892547) (lf 882780298319224840) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 1062977068226936936) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 8117459179931387346952) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 1080958476085461016) (lf 9003056058540317540434) (lf 90067113590792198824411146)) (node (lf 1613965) (lf 963869282075738164) (lf 1613965) (lf 1613965)) (node (lf 139104396091627) (lf 1004411578487455764) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 95117487743109) (lf 3277173) (lf 990873288056274964) (lf 95117487743109)) (node (lf 102816485367955) (lf 138546787287064) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327135043605) (lf 5637734464) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 1004418176765280294) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840616371656237060) (lf 1135001675037114412) (lf 1098976173398310948) (lf 83418980840616371656237060)) (node (lf 35737953542169) (lf 981870486714122268) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718556701) (lf 1008926169741606996) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846315707) (lf 990899676537126980) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319055) (lf 6641530507245635469328) (lf 7305793452179133595690) (lf 1319055)) (node (lf 680003) (lf 1135001672419442732) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 1044940126038065160) (lf 7852564517) (lf 7852564517)) (node (lf 3187075) (lf 8117197971152999383048) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3293515) (lf 9003056017858387312648) (lf 11208302727)) (node (lf 3020251173) (lf 98961684070424) (lf 3020251173) (lf 3020251173)) (node (lf 13893165199) (lf 9150593965840568942644) (lf 13893165199) (lf 13893165199)) (node (lf 7584211023) (lf 91265840758820) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154239495) (lf 89619861864464) (lf 9002812830075578630164) (lf 3154239495)) (node (lf 64324987412517) (lf 6862963500321660567580) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120967255) (lf 138546787287104) (lf 8120967255) (lf 8120967255)) (node (lf 136905641205941) (lf 909820589593149482) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14429642887) (lf 1080966176089964602) (lf 1098987168514752548) (lf 14429642887)) (node (lf 1531963) (lf 8265105201110486532124) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520860) (lf 9298276023513268551766) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224719085) (lf 1044943978019749958) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6509830173) (lf 8264952072126085890064) (lf 7305793456577180106802) (lf 6509830173)) (node (lf 47834057990151) (lf 6715425586424339398702) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040927463) (lf 747674510333100044) (lf 16040927463) (lf 16040927463)) (node (lf 3490065) (lf 747672307484622856) (lf 3490065) (lf 3490065)))) (node (node (node (lf 79174032212100) (lf 3277149) (lf 6272640659568023879692) (lf 79174032212100)) (node (lf 11142112669538808283150) (lf 1135007169977434136) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 50033618214931) (lf 100061195862070) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129856946281) (lf 111063492804644) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1224996691971784716) (lf 117658683621400) (lf 9002902902068126203924) (lf 1224996691971784716)) (node (lf 101167217918100) (lf 810733699129049116) (lf 101167217918100) (lf 101167217918100)) (node (lf 12691792315561036808216) (lf 117653516222536) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 16577880279) (lf 1004413779524010034) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698127515) (lf 117658683621448) (lf 8117333095634495160358) (lf 14698127515)) (node (lf 8389140539) (lf 7895990184446622285868) (lf 8389140539) (lf 8389140539)) (node (lf 843877) (lf 105012487553032) (lf 843877) (lf 843877)) (node (lf 2105591) (lf 1099000918181838922) (lf 2105591) (lf 2105591))) (node (node (lf 1400995) (lf 1134986279256653840) (lf 8707755016679445807160) (lf 1400995)) (node (lf 7047028807) (lf 927837186387722286) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205487820872) (lf 909804096918732812) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3195173) (lf 8560036922513145774088) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90117) (lf 3211559) (lf 7305676339897124077576) (lf 90117)) (node (lf 3691372583) (lf 1134986279256752144) (lf 8707908139066776682552) (lf 3691372583)) (node (lf 57729259970569) (lf 1135002771931168814) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957033582820) (lf 990868890211549196) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1138699) (lf 3408225) (lf 8117315066942334484492) (lf 1138699)) (node (lf 11745452175) (lf 1135009369000722456) (lf 11745452175) (lf 11745452175)) (node (lf 102158438020455122562727954) (lf 102259413745722) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1657395039200723048) (lf 122609640030244) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731940489) (lf 136352529055768) (lf 8707854076080038838292) (lf 9731940489)) (node (lf 31339772796967) (lf 8855247889082935050268) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626206978123) (lf 138546787287112) (lf 67626206978123) (lf 67626206978123)) (node (lf 2039929) (lf 1062972119552196658) (lf 2039929) (lf 2039929))) (node (node (lf 14698373275) (lf 1080977171206242382) (lf 8117369124431514189862) (lf 14698373275)) (node (lf 8389091373) (lf 810742495758942252) (lf 8389091373) (lf 8389091373)) (node (lf 942183) (lf 1004393985495842824) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 1044950569250971730) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1335435) (lf 3506487) (lf 8117396129536604045320) (lf 1335435)) (node (lf 3825524745) (lf 1008892084880637976) (lf 8707908145663846449220) (lf 3825524745)) (node (lf 1810635) (lf 9297996781644673400884) (lf 1810635) (lf 1810635)) (node (lf 16846250155) (lf 860280997248581652) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887580933094851559428) (lf 3342701) (lf 8560181039900245147660) (lf 9887580933094851559428)) (node (lf 63225878454323) (lf 138546787188760) (lf 63225878454323) (lf 63225878454323)) (node (lf 46734814781461) (lf 963872580610719802) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679219) (lf 1004400584578973734) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 810742501865848876) (lf 882798990016725028) (lf 12013756563)) (node (lf 35737953558581) (lf 927827290380304412) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956382669815962) (lf 1117005965339295822) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315186360) (lf 1098983324787834936) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 990879889489084556) (lf 702640708586242064) (lf 8560280133385698639910) (lf 990879889489084556)) (node (lf 532543) (lf 94562832351276) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 891787499385962504) (lf 1990851) (lf 1990851)) (node (lf 8658034753) (lf 1099005867393450088) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 8117477194329896861704) (lf 13221568645)) (node (lf 96218878664843) (lf 95662343831576) (lf 96218878664843) (lf 96218878664843)) (node (lf 14832672909) (lf 8265069185507607035956) (lf 14832672909) (lf 14832672909)) (node (lf 16175177957) (lf 990873288258060308) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537246853) (lf 3187075) (lf 7231871355800711905300) (lf 10537246853)) (node (lf 8929043885775664726162) (lf 1135024762163740696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211661586583) (lf 136347495497792) (lf 118211661586583) (lf 118211661586583)) (node (lf 112434676557187077582389332) (lf 1062940778773078054) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 98966516703378) (lf 98966985769012) (lf 1044936275599491108) (lf 98966516703378)) (node (lf 4362543129) (lf 927827290783072284) (lf 4362543129) (lf 4362543129)) (node (lf 12839492372788973043740) (lf 1135030259721961556) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2072701) (lf 1062957277017636932) (lf 2072701) (lf 2072701))) (node (node (lf 1564827) (lf 8264843985735028801552) (lf 9002893906963499352106) (lf 1564827)) (node (lf 1613893) (lf 981879282807242796) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1062972116733624328) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 6124985639985762959368) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 3162451) (lf 8559955859918876213260) (lf 13355901063)) (node (lf 59926403964941) (lf 1116991671687872536) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695889) (lf 837769591081353270) (lf 1695889) (lf 1695889)) (node (lf 16175194347) (lf 105015306240036) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745239183) (lf 89620666875928) (lf 8117396136133673811988) (lf 11745239183)) (node (lf 31339638464533) (lf 7895981168451274506268) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510256201) (lf 1117015860944044096) (lf 6510256201) (lf 6510256201)) (node (lf 1117027414004498612) (lf 1044957720505810986) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 3825410069) (lf 10939433024) (lf 1098993765584617508) (lf 3825410069)) (node (lf 138001260109995) (lf 8855446047466539712540) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 9298240000213807661152) (lf 778319) (lf 778319)) (node (lf 1153060609606975724) (lf 1099000917913403462) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6509830161) (lf 8264979093723850162192) (lf 9002920932959310135346) (lf 6509830161)) (node (lf 98531217821735768159698950) (lf 837765192497971246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 860285394758287372) (lf 16040911015) (lf 16040911015)) (node (lf 3293461) (lf 891787497707962376) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 155655) (lf 3260715) (lf 8707628889501600137224) (lf 155655)) (node (lf 100617059360903) (lf 9298275985030361579536) (lf 8560181070686570725444) (lf 100617059360903)) (node (lf 58829979639883) (lf 6863008549512073887796) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 1044957718492545036) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 3539297) (lf 6789167508031340363788) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 119852807749656) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 981902380672499858) (lf 981886979388473402) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175194345) (lf 127556167467044) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187977) (lf 819744752848519196) (lf 9003074038853966594068) (lf 1187977)) (node (lf 101717107957927) (lf 819740899725983772) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825607806998102042) (lf 1135024762163740744) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121032761) (lf 882806688410271800) (lf 8121032761) (lf 8121032761))) (node (node (lf 51129237020685) (lf 123151745450019) (lf 8117396146029278461990) (lf 51129237020685)) (node (lf 8389140533) (lf 6863008545114027376684) (lf 8389140533) (lf 8389140533)) (node (lf 1892581) (lf 860285394489851912) (lf 1892581) (lf 1892581)) (node (lf 2023647) (lf 1099000918718709842) (lf 2023647) (lf 2023647)))) (node (node (node (lf 872488965) (lf 3350935) (lf 7305793433487435923464) (lf 872488965)) (node (lf 7046897701) (lf 810742494416699416) (lf 9003002008747719229510) (lf 7046897701)) (node (lf 15906463941) (lf 981883680853590068) (lf 15906463941) (lf 15906463941)) (node (lf 68727060930605) (lf 1004400583371014164) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887652997286160605188) (lf 3441009) (lf 8707908114877520871436) (lf 9887652997286160605188)) (node (lf 92484965266054652776169490) (lf 1080977167783411736) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6241820693) (lf 8265105217603160948794) (lf 6241820693) (lf 6241820693)) (node (lf 16846332147) (lf 882796792805621798) (lf 16846332147) (lf 16846332147))) (node (node (lf 29139004497941) (lf 94568939323436) (lf 1044928579017981988) (lf 29139004497941)) (node (lf 4362543159) (lf 1008892084880932892) (lf 4362543159) (lf 4362543159)) (node (lf 53332555816989) (lf 8265123242996786741326) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615675) (lf 909834889686761540) (lf 8389615675) (lf 8389615675))) (node (node (lf 778273) (lf 79169132363792) (lf 9003056034351061729318) (lf 778273)) (node (lf 1564859) (lf 981879282807078956) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 1004413776705437704) (lf 7852597349) (lf 7852597349)) (node (lf 17249050873) (lf 630578717038575624) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 882786900221427845) (lf 3260743) (lf 8117513223126915891208) (lf 882786900221427845)) (node (lf 129205167055019) (lf 1080959575597105176) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 963869282075836468) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 1044957719029415956) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 3359103) (lf 9002758786880050085908) (lf 1171471)) (node (lf 3825639475) (lf 1117015860944044056) (lf 3825639475) (lf 3825639475)) (node (lf 1108007568553853078) (lf 1117005965339246656) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 112434676543674628493180980) (lf 1099000915765919782) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3691192343) (lf 1135007172595253302) (lf 945863679390810148) (lf 3691192343)) (node (lf 136901614297269) (lf 9298086840443081441308) (lf 136901614297269) (lf 136901614297269)) (node (lf 16980353243) (lf 8265123247394833252438) (lf 16980353243) (lf 16980353243)) (node (lf 8389566573) (lf 1099000917779185732) (lf 8389566573) (lf 8389566573))) (node (node (lf 1826967) (lf 774698305577123856) (lf 8707773023381373927466) (lf 1826967)) (node (lf 97926681115941660810297348) (lf 1135001672419541036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 860268902083624972) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 7305577260705321746440) (lf 3195149) (lf 3195149)))) (node (node (node (lf 40133315338247) (lf 3211609) (lf 765688905285795852) (lf 40133315338247)) (node (lf 7315234829) (lf 100060390408216) (lf 7315234829) (lf 7315234829)) (node (lf 1843345) (lf 100060390490166) (lf 1843345) (lf 1843345)) (node (lf 16040943823) (lf 122607894986788) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222791) (lf 102265520603160) (lf 7305793440084505690132) (lf 11745222791)) (node (lf 7852171301) (lf 9150359765465805717532) (lf 7852171301) (lf 7852171301)) (node (lf 5704851481) (lf 1135043453861691456) (lf 5704851481) (lf 5704851481)) (node (lf 8121147447) (lf 860288695843356722) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 123156241842240) (lf 1062977062656868388) (lf 1269787)) (node (lf 1126004372998078634) (lf 9298239962830412316700) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827023) (lf 105014501302310) (lf 1827023) (lf 1827023)) (node (lf 1153060609204256988) (lf 1004423676739420234) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 15100813457) (lf 1116971880478670864) (lf 7305793459875714990136) (lf 15100813457)) (node (lf 963883583311200390) (lf 95663149285422) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076870068535266164902) (lf 1004403881369075724) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 1044909887320260616) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3457327) (lf 8117369107938839773192) (lf 1106053)) (node (lf 819750800901554310) (lf 819740897712504856) (lf 8560199085085080240196) (lf 819750800901554310)) (node (lf 12175328519691862294538) (lf 8264961099116549947444) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7181262891) (lf 1098955282677751820) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 3342691) (lf 9002812825677532119052) (lf 11476787339)) (node (lf 11678351504) (lf 138546787123224) (lf 11678351504) (lf 11678351504)) (node (lf 6241820755) (lf 1135009369000771642) (lf 6241820755) (lf 6241820755)) (node (lf 16175177961) (lf 129749620613156) (lf 16175177961) (lf 16175177961))) (node (node (lf 5570207763) (lf 927831143905607708) (lf 882796790993436708) (lf 5570207763)) (node (lf 135802102669479) (lf 7600896313666168111132) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139083) (lf 1135030259721961544) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956283625) (lf 909828286174543928) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 86322065875085) (lf 138549404860500) (lf 8117450189224807006246) (lf 86322065875085)) (node (lf 3557138461) (lf 837764092986343468) (lf 3557138461) (lf 3557138461)) (node (lf 1876131) (lf 860288693024784392) (lf 1876131) (lf 1876131)) (node (lf 1827007) (lf 1062972122370768988) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 8560172030501967134728) (lf 1409392645)) (node (lf 1333122668064702472) (lf 94563637493784) (lf 8707908148962381332554) (lf 1333122668064702472)) (node (lf 15906463885) (lf 1135006070465888308) (lf 15906463885) (lf 15906463885)) (node (lf 13429788193594314407980) (lf 882786897200971796) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10537246859) (lf 3539313) (lf 882786895388770324) (lf 10537246859)) (node (lf 102816619602099) (lf 123151745450008) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327672045637) (lf 9298239979323086733370) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880243) (lf 909818390569893926) (lf 16577880243) (lf 16577880243))) (node (node (lf 83417800140907063963435012) (lf 981879287706239020) (lf 891810587452260388) (lf 83417800140907063963435012)) (node (lf 8120639543) (lf 927827290380369948) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057749) (lf 1080981565829988436) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599003) (lf 945863680263340100) (lf 16980599003) (lf 16980599003))) (node (node (lf 86441664369572614215221262) (lf 1116971880478343184) (lf 7453313361573549899818) (lf 86441664369572614215221262)) (node (lf 565315) (lf 927836086473392172) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 990896930509520904) (lf 7315693637) (lf 7315693637)) (node (lf 17249018081) (lf 7231754255613330292744) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4765048839) (lf 3195211) (lf 8560280116893024223240) (lf 4765048839)) (node (lf 8633913990596238000266) (lf 98960341893144) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12322920488879339913230) (lf 1116991671688134708) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9298240007368016167084) (lf 1098983322371915796) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5301739535) (lf 89619861536784) (lf 7231925398996240449556) (lf 5301739535)) (node (lf 3557187605) (lf 1135043453861691416) (lf 3557187605) (lf 3557187605)) (node (lf 8120885333) (lf 123151745450048) (lf 8120885333) (lf 8120885333)) (node (lf 139104664576181) (lf 891806191083634730) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12282159251) (lf 963872585778118714) (lf 1098986069003108388) (lf 12282159251)) (node (lf 136351858475188) (lf 1080949679992766492) (lf 136351858475188) (lf 136351858475188)) (node (lf 15101304989) (lf 9150593984532266614870) (lf 15101304989) (lf 15101304989)) (node (lf 139105067245805) (lf 1004418178912763974) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 2214830105) (lf 810727102059282448) (lf 7231952437086679138354) (lf 2214830105)) (node (lf 1630279) (lf 8855446056262632734764) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 76972189581324) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 8559955857719852957704) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4899151881) (lf 3539291) (lf 990868890009763852) (lf 4899151881)) (node (lf 15906218125) (lf 1008906378532012056) (lf 15906218125) (lf 15906218125)) (node (lf 1728595) (lf 1116992771199598646) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 108864469516324) (lf 16040714415) (lf 16040714415))) (node (node (lf 1187857) (lf 113260637044760) (lf 8707745989688981749780) (lf 1187857)) (node (lf 134702591025331) (lf 9297942725255005323292) (lf 134702591025331) (lf 134702591025331)) (node (lf 8120967193) (lf 1008919572671742024) (lf 8120967193) (lf 8120967193)) (node (lf 16712130791) (lf 1004410480989077554) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361555) (lf 113260637044808) (lf 7231889380094826070054) (lf 10537361555)) (node (lf 4362559541) (lf 6862972516317008347180) (lf 4362559541) (lf 4362559541)) (node (lf 17248821469) (lf 860268901815189512) (lf 17248821469) (lf 17248821469)) (node (lf 909407) (lf 1062960569982378058) (lf 909407) (lf 909407))) (node (node (lf 352291) (lf 1008885487811231760) (lf 8707746009480191049784) (lf 352291)) (node (lf 4899528773) (lf 927837185985019950) (lf 4899528773) (lf 4899528773)) (node (lf 8121098345) (lf 891817738975625228) (lf 8121098345) (lf 8121098345)) (node (lf 3490079) (lf 6789149491433807593480) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3227955) (lf 7231952413996934955016) (lf 1138823)) (node (lf 8486322024707295297670) (lf 927827290380009496) (lf 8707809066472044118084) (lf 8486322024707295297670)) (node (lf 14698504331) (lf 837768491569725492) (lf 14698504331) (lf 14698504331)) (node (lf 15906726091) (lf 122605478903828) (lf 15906726091) (lf 15906726091))) (node (node (lf 7453250302387237781643) (lf 3178861) (lf 7305793435686459179020) (lf 7453250302387237781643)) (node (lf 16107552912) (lf 119852807815192) (lf 16107552912) (lf 16107552912)) (node (lf 51132995625029) (lf 1080966172667084858) (lf 51132995625029) (lf 51132995625029)) (node (lf 17248952553) (lf 134155384815652) (lf 17248952553) (lf 17248952553))) (node (node (lf 12013707411) (lf 1080953531236483100) (lf 1062940778772611108) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 8855274910680699322396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 963883575726997582) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315284712) (lf 1044940129259290680) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121506572181645) (lf 1135026963804553306) (lf 7748542329347709157414) (lf 121506572181645)) (node (lf 11658630516849915559964) (lf 8043618180232095678508) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1892515) (lf 882810539452432392) (lf 1892515) (lf 1892515)) (node (lf 8658067553) (lf 1062977062656868447) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 8560181037701221892104) (lf 4630683653)) (node (lf 90068884532267570048622626) (lf 1116987273641295896) (lf 9003074072938827055186) (lf 90068884532267570048622626)) (node (lf 1941725) (lf 1008905279020531764) (lf 1941725) (lf 1941725)) (node (lf 16175177963) (lf 909808494965243924) (lf 16175177963) (lf 16175177963))) (node (node (lf 95118293082253) (lf 3309941) (lf 1044916484390027284) (lf 95118293082253)) (node (lf 133603213615283) (lf 981902372551442456) (lf 133603213615283) (lf 133603213615283)) (node (lf 1761367) (lf 117653516124224) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 990896932522786854) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516339626131) (lf 837765199141748782) (lf 882806686598234148) (lf 99516339626131)) (node (lf 66524816023605) (lf 1008892084880998428) (lf 66524816023605) (lf 66524816023605)) (node (lf 12839492374438441861204) (lf 1117012562409111636) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846250203) (lf 1004423676336767044) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564833) (lf 6862891436130552741904) (lf 7453367404769078444074) (lf 1564833)) (node (lf 1614019) (lf 927836086876094508) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 1044909887320743944) (lf 6778560549) (lf 6778560549)) (node (lf 3219847) (lf 8559919828922833928200) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355786375) (lf 3342667) (lf 9003074032256896827400) (lf 13355786375)) (node (lf 24741897609229) (lf 963869282075574296) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714383) (lf 9298167918430513791028) (lf 16040714383) (lf 16040714383)) (node (lf 7584210991) (lf 122606686879780) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301723143) (lf 89619861930000) (lf 7231952420594004721684) (lf 5301723143)) (node (lf 64324987412501) (lf 774704902110019612) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510272537) (lf 1008923970718318656) (lf 6510272537) (lf 6510272537)) (node (lf 139104664461493) (lf 990896932791222314) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14429905047) (lf 1116994973108994106) (lf 1044946171204288548) (lf 14429905047)) (node (lf 3959840811) (lf 9150548916650155622428) (lf 3959840811) (lf 3959840811)) (node (lf 1826911) (lf 8855446081551400173658) (lf 1826911) (lf 1826911)) (node (lf 141304224719069) (lf 1044957722384859206) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 2214797329) (lf 9150395787665754980368) (lf 8117450195821876772914) (lf 2214797329)) (node (lf 98531217821735768226848834) (lf 6862999539014284247086) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577798375) (lf 1004393985764278284) (lf 16577798375) (lf 16577798375)) (node (lf 3522833) (lf 765686706262540296) (lf 3522833) (lf 3522833)))) (node (node (node (lf 79174032212100) (lf 3293533) (lf 6567788564747913576460) (lf 79174032212100)) (node (lf 11142328850567594852390) (lf 102258876825624) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 63228026183699) (lf 963870381587365942) (lf 63228026183699) (lf 63228026183699)) (node (lf 13577380161132323242088) (lf 111057050353700) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1224996691971784712) (lf 117660831105048) (lf 8117513229723985657876) (lf 1224996691971784712)) (node (lf 134152768102578) (lf 810733699665920028) (lf 134152768102578) (lf 134152768102578)) (node (lf 12691900407449786155032) (lf 119852807913544) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16577880247) (lf 990896933328093234) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627475) (lf 117660831105096) (lf 8560054953404329705510) (lf 12550627475)) (node (lf 3959857197) (lf 8264925065921484406828) (lf 3959857197) (lf 3959857197)) (node (lf 876645) (lf 74773166325768) (lf 876645) (lf 876645)) (node (lf 2105583) (lf 990907379560972370) (lf 2105583) (lf 2105583))) (node (node (lf 1466531) (lf 963849490866536464) (lf 8117513249515194957880) (lf 1466531)) (node (lf 4899528713) (lf 8265069182209072152622) (lf 4899528713) (lf 4899528713)) (node (lf 136905372803303) (lf 1004413776973873164) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227941) (lf 8707610875103090622472) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3424553) (lf 7453250292487068925960) (lf 155653)) (node (lf 30239724199943) (lf 9150548910053085855760) (lf 9003056044246666379320) (lf 30239724199943)) (node (lf 7047028745) (lf 8265105211006091182126) (lf 7047028745) (lf 7047028745)) (node (lf 136355080093924) (lf 1004423672578670604) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 2885787659) (lf 3473761) (lf 8560036924712169029644) (lf 2885787659)) (node (lf 16040452267) (lf 4832362520) (lf 16040452267) (lf 16040452267)) (node (lf 102158438020456222074355730) (lf 927843783054721082) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1657395039200706664) (lf 120959097602084) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9731940489) (lf 774708756574732316) (lf 9003001981259928535060) (lf 9731940489)) (node (lf 65424633258023) (lf 9297969746852769595420) (lf 65424633258023) (lf 65424633258023)) (node (lf 50033349713947) (lf 981902372551442504) (lf 50033349713947) (lf 50033349713947)) (node (lf 8121131113) (lf 1098983324385181746) (lf 8121131113) (lf 8121131113))) (node (node (lf 8043618171440365453450) (lf 1135020366734786638) (lf 8707664934791293583398) (lf 8043618171440365453450)) (node (lf 8389091357) (lf 810742496564248620) (lf 8389091357) (lf 8389091357)) (node (lf 942187) (lf 860280996443275272) (lf 942187) (lf 942187)) (node (lf 2056415) (lf 1044957723190165586) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1335443) (lf 3522871) (lf 8560117987306438590472) (lf 1335443)) (node (lf 7046897703) (lf 1080949679992307736) (lf 9003056050843736145988) (lf 7046897703)) (node (lf 1941707) (lf 98960878862388) (lf 1941707) (lf 1941707)) (node (lf 15772246187) (lf 1004396185324437524) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887652990688889487364) (lf 3285391) (lf 9002956940865608237068) (lf 9887652990688889487364)) (node (lf 32439284424723) (lf 113255335444504) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327135158293) (lf 1008908577555513402) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896947) (lf 860288695038050342) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161240211) (lf 837764099630121004) (lf 909820588183601188) (lf 14161240211)) (node (lf 3825655861) (lf 85767544635420) (lf 3825655861) (lf 3825655861)) (node (lf 1810525) (lf 1135020364117213262) (lf 1810525) (lf 1810525)) (node (lf 1153058410180968632) (lf 1099000916973879352) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 990878240020267148) (lf 774698303697911824) (lf 8707854085975643488294) (lf 990878240020267148)) (node (lf 516155) (lf 927836086473326636) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 1004411577682149384) (lf 1990819) (lf 1990819)) (node (lf 8657969249) (lf 1099008059235991647) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 8560199052099731406856) (lf 10000375941)) (node (lf 129204361732267) (lf 927837185984806936) (lf 129204361732267) (lf 129204361732267)) (node (lf 15906414733) (lf 8855364995867386429492) (lf 15906414733) (lf 15906414733)) (node (lf 16980517101) (lf 1004423673115541524) (lf 16980517101) (lf 16980517101))) (node (node (lf 11610988677) (lf 3219847) (lf 7453232284685629177876) (lf 11610988677)) (node (lf 8929061900174174208146) (lf 1008926169741606936) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1108007568553951430) (lf 138546787188800) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 112434676557187077582389300) (lf 1062972118746890278) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 98966046916740) (lf 1135006073083625524) (lf 1062950674377408548) (lf 98966046916740)) (node (lf 8120705081) (lf 7896134290838605381660) (lf 8120705081) (lf 8120705081)) (node (lf 15101305051) (lf 1117024657037197396) (lf 15101305051) (lf 15101305051)) (node (lf 68727732084845) (lf 1062957271447494724) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1826971) (lf 9297861653864642740240) (lf 8560181056392919564330) (lf 1826971)) (node (lf 11953940565910847266882) (lf 1008900880974118956) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15906676933) (lf 1098983321566609416) (lf 15906676933) (lf 15906676933)) (node (lf 3326211) (lf 6567707497755597504520) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3227987) (lf 8707529812508821061644) (lf 13356032135)) (node (lf 3020201997) (lf 1135006070465789976) (lf 3020201997) (lf 3020201997)) (node (lf 16175079631) (lf 837769591886659638) (lf 16175079631) (lf 16175079631)) (node (lf 16175194343) (lf 122607492284452) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892722831) (lf 94568939094040) (lf 8560117993903508357140) (lf 13892722831)) (node (lf 64325255864357) (lf 8043555121041219354652) (lf 64325255864357) (lf 64325255864357)) (node (lf 8120967253) (lf 1135030259721961536) (lf 8120967253) (lf 8120967253)) (node (lf 1135041812513980596) (lf 1062954526829281322) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 2214797321) (lf 5637693504) (lf 1044956066809085988) (lf 2214797321)) (node (lf 138001260109979) (lf 9150593952646429409308) (lf 138001260109979) (lf 138001260109979)) (node (lf 1843423) (lf 9298276029010826690656) (lf 1843423) (lf 1843423)) (node (lf 1153060609606975708) (lf 945866978798223434) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6510092321) (lf 9297996761853464100880) (lf 9003001997752602951730) (lf 6510092321)) (node (lf 127008023109831) (lf 837765193034842158) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 1004400582834143244) (lf 16577781959) (lf 16577781959)) (node (lf 3326229) (lf 909801896485879816) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155659) (lf 3309867) (lf 6789203534629336137736) (lf 155659)) (node (lf 127005875364007) (lf 774704900767711256) (lf 8707755023276515573828) (lf 127005875364007)) (node (lf 12175328519692063694914) (lf 819754092523339828) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449976939) (lf 1062954524816015372) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403029131) (lf 3162467) (lf 7231889365801174908940) (lf 10403029131)) (node (lf 11745468561) (lf 123151745286168) (lf 11745468561) (lf 11745468561)) (node (lf 1089988771729391762) (lf 1008908577555349562) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16175194345) (lf 127550328922148) (lf 16175194345) (lf 16175194345))) (node (node (lf 1319057) (lf 837759151358033948) (lf 765703198936973348) (lf 1319057)) (node (lf 101717107957911) (lf 9150404801462079504412) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 1008926169741606984) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775554793) (lf 1004410481391730744) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6241361941) (lf 136347495596067) (lf 8560118003799113007142) (lf 6241361941)) (node (lf 4362444829) (lf 819749694476828716) (lf 4362444829) (lf 4362444829)) (node (lf 1925349) (lf 801715506838388744) (lf 1925349) (lf 1925349)) (node (lf 2023615) (lf 1044956072647655516) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 7453367386077380771848) (lf 1409359877)) (node (lf 7046733833) (lf 837764092583575576) (lf 8707908146763358076998) (lf 7046733833)) (node (lf 13624713357) (lf 1008905279020466228) (lf 13624713357) (lf 13624713357)) (node (lf 13429788193594314408036) (lf 828743701672427540) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 86321394720907) (lf 3457393) (lf 747678904554389524) (lf 86321394720907)) (node (lf 92487031319406406334308386) (lf 1117005965339246616) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 7852433477) (lf 8855446063959214129210) (lf 7852433477) (lf 7852433477)) (node (lf 16443662547) (lf 1004410480183771174) (lf 16443662547) (lf 16443662547))) (node (node (lf 46731190542357) (lf 107213927022636) (lf 1062942977795899428) (lf 46731190542357)) (node (lf 35737953558553) (lf 1080949679992602652) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605909) (lf 9298167932724164952142) (lf 68725718605909) (lf 68725718605909)) (node (lf 8255135803) (lf 909834883244310596) (lf 8255135803) (lf 8255135803))) (node (node (lf 221199) (lf 79169669234704) (lf 9003074048749571244070) (lf 221199)) (node (lf 1564855) (lf 1008900880973955116) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 945860934235734024) (lf 7047258181) (lf 7047258181)) (node (lf 17249050865) (lf 6124949611188743929864) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1105927) (lf 3293511) (lf 8560235080896750436360) (lf 1105927)) (node (lf 6862972516324592599178) (lf 1135002771930857496) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 61028197556295) (lf 981883680853753908) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127590573) (lf 1062954525352886292) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1140973579) (lf 3383707) (lf 6789167512429386874900) (lf 1140973579)) (node (lf 31339638579237) (lf 1135030259721961496) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798001593970114710) (lf 1135020364117164096) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 112434676557187076642734132) (lf 882810541734133802) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 5838675991) (lf 102265520652346) (lf 990899676335603748) (lf 5838675991)) (node (lf 12416630964) (lf 963856087936303132) (lf 12416630964) (lf 12416630964)) (node (lf 14832853149) (lf 9150566962934502342742) (lf 14832853149) (lf 14832853149)) (node (lf 8389566557) (lf 909835982755938374) (lf 8389566557) (lf 8389566557))) (node (node (lf 1564815) (lf 6641611572038928285712) (lf 9002920928561263624234) (lf 1564815)) (node (lf 11953940565910645915652) (lf 8265105209906579554348) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449944167) (lf 666609717040283660) (lf 7449944167) (lf 7449944167)) (node (lf 3244301) (lf 7453151213295266594824) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1677860873) (lf 3277145) (lf 801717702841630732) (lf 1677860873)) (node (lf 11611234445) (lf 927841584031383576) (lf 11611234445) (lf 11611234445)) (node (lf 1974417) (lf 100061195796534) (lf 1974417) (lf 1974417)) (node (lf 16040943791) (lf 107764957872164) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706439) (lf 10939269144) (lf 7748515297854340235284) (lf 13892706439)) (node (lf 7852171285) (lf 9297933718055750565916) (lf 7852171285) (lf 7852171285)) (node (lf 8120868889) (lf 113255335444552) (lf 8120868889) (lf 8120868889)) (node (lf 7986896983) (lf 1004403883919212594) (lf 7986896983) (lf 7986896983))) (node (node (lf 1946378251) (lf 123151745310784) (lf 1099005860212703268) (lf 1946378251)) (node (lf 1126004372998078618) (lf 9298275991627431346204) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 860264503768612872) (lf 1843297) (lf 1843297)) (node (lf 1056879) (lf 1044946177043005514) (lf 1056879) (lf 1056879))) (node (node (lf 123156108116112) (lf 1134986279256588304) (lf 7748515317645549535288) (lf 123156108116112)) (node (lf 1035941177349128326) (lf 963865983540789294) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1908841) (lf 882810539720867852) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 1062924286098178056) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3506479) (lf 8560090965708674318344) (lf 1138821)) (node (lf 1035927981531652258) (lf 837755296490422296) (lf 9002920942854914785348) (lf 1035927981531652258)) (node (lf 99740291233317385788735498) (lf 9150404814656219037748) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288176133265261412394) (lf 1099000914021089292) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 11476885643) (lf 3211625) (lf 8117396131735627300876) (lf 11476885643)) (node (lf 16107552940) (lf 113254932742168) (lf 16107552940) (lf 16107552940)) (node (lf 5704933445) (lf 927843783054786618) (lf 5704933445) (lf 5704933445)) (node (lf 17248952557) (lf 129757338239012) (lf 17248952557) (lf 17248952557))) (node (node (lf 5570453523) (lf 89620667334684) (lf 909818389160312868) (lf 5570453523)) (node (lf 100617327796375) (lf 837755298235498524) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733373595) (lf 1117024657037197384) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956283577) (lf 1004413779926663224) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121506572230805) (lf 1008923975214694486) (lf 8560172046994641551398) (lf 121506572230805)) (node (lf 8389042221) (lf 837764093523214380) (lf 8389042221) (lf 8389042221)) (node (lf 1925351) (lf 828737104602660872) (lf 1925351) (lf 1925351)) (node (lf 9445859000902036996286) (lf 1098999268176199772) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 8707745983091911983112) (lf 2483134469)) (node (lf 1400875) (lf 963864884028997656) (lf 8560280157574954451026) (lf 1400875)) (node (lf 1810629) (lf 927840484519903284) (lf 1810629) (lf 1810629)) (node (lf 13429788191944845590572) (lf 1004410478975811604) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11610988683) (lf 3178869) (lf 891794094777729044) (lf 11610988683)) (node (lf 100617462112403) (lf 131948912214040) (lf 100617462112403) (lf 100617462112403)) (node (lf 51132995510293) (lf 9298276008120105762874) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315731) (lf 1004413778718703654) (lf 16846315731) (lf 16846315731))) (node (node (lf 83418980840614172431630340) (lf 1008900885470511148) (lf 990889780730806308) (lf 83418980840614172431630340)) (node (lf 66524279136281) (lf 85767544700956) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555767837) (lf 1117010363385823316) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980598971) (lf 1004418178778546244) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319067) (lf 1134986279256260624) (lf 8560118005998136262698) (lf 1319067)) (node (lf 581699) (lf 94563637723180) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 990866691188293640) (lf 7315693605) (lf 7315693605)) (node (lf 1157563659344281824) (lf 7305541231908302716936) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 9597689991) (lf 3244363) (lf 9003001974662858768392) (lf 9597689991)) (node (lf 8633913991695749628042) (lf 98960878764056) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893198023) (lf 1135006070466052148) (lf 13893198023) (lf 13893198023)) (node (lf 1957999) (lf 1099000914557960212) (lf 1957999) (lf 1957999))) (node (node (lf 3154239499) (lf 734172510832263184) (lf 7305712375291212873748) (lf 3154239499)) (node (lf 7852171315) (lf 6641602571436743295004) (lf 7852171315) (lf 7852171315)) (node (lf 5839167513) (lf 131948912214080) (lf 5839167513) (lf 5839167513)) (node (lf 139104933028069) (lf 1004411579963850794) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429642899) (lf 981886984287633466) (lf 1044943972181000228) (lf 14429642899)) (node (lf 16644513974) (lf 1116978477548601372) (lf 16644513974) (lf 16644513974)) (node (lf 139103322218653) (lf 9298167937122211463254) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067245789) (lf 990900776048754758) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 2214830097) (lf 810727102596153360) (lf 8560118010396182773810) (lf 2214830097)) (node (lf 47834058006599) (lf 9150593961442522431532) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927719) (lf 122604942032908) (lf 7449927719) (lf 7449927719)) (node (lf 3375377) (lf 8707529810309797806088) (lf 3375377) (lf 3375377)))) (node (node (node (lf 79791760533807327459983364) (lf 3178845) (lf 1044912086343516172) (lf 79791760533807327459983364)) (node (lf 129753983303820) (lf 1080963973643681816) (lf 129753983303820) (lf 129753983303820)) (node (lf 50033618231379) (lf 1135007169977516086) (lf 50033618231379) (lf 50033618231379)) (node (lf 8855513644349823500462) (lf 108858027065380) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10035172900632860393480) (lf 10939432984) (lf 9002893894868871446548) (lf 10035172900632860393480)) (node (lf 134702322573461) (lf 6715425576528734748700) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120770585) (lf 1080977167783411784) (lf 8120770585) (lf 8120770585)) (node (lf 16712130775) (lf 891810589130145842) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537361547) (lf 10939433032) (lf 7453250308979743342630) (lf 10537361547)) (node (lf 4362559533) (lf 783720897457799212) (lf 4362559533) (lf 4362559533)) (node (lf 15101304993) (lf 666607518017028104) (lf 15101304993) (lf 15101304993)) (node (lf 115457138689183988937637950) (lf 1062972121162809418) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 417827) (lf 1080943082922901520) (lf 9002893914660080746552) (lf 417827)) (node (lf 57729259987013) (lf 95663149350958) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161865) (lf 891789698409218060) (lf 7584161865) (lf 7584161865)) (node (lf 3522847) (lf 7231871349203642138632) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3277107) (lf 7305739390291907379208) (lf 1204359)) (node (lf 3825524773) (lf 85767544340504) (lf 9002956971651933814852) (lf 3825524773)) (node (lf 129207314800843) (lf 837768492375031860) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726059) (lf 860278798225293332) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 3244397) (lf 7748515293456293724172) (lf 1155085)) (node (lf 16107536528) (lf 123151745351704) (lf 16107536528) (lf 16107536528)) (node (lf 64327672045651) (lf 1135009369000837178) (lf 64327672045651) (lf 64327672045651)) (node (lf 1974505) (lf 860280998456541222) (lf 1974505) (lf 1974505))) (node (node (lf 14161191059) (lf 1116982328255512604) (lf 1098969576328445988) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 9150422815860589019164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 981897974504915022) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445854497302812360888) (lf 1044936275599810616) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 720662262378037388) (lf 1117015863829921888) (lf 8707773021182350671910) (lf 720662262378037388)) (node (lf 11658900736126495391788) (lf 8264979109117012951084) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 1990891) (lf 882780300131205128) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 1062977070374420584) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 8707754990291166740488) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 1135001672419213336) (lf 8707908158857985982556) (lf 90068884478223274941366282)) (node (lf 1810573) (lf 1080962874132201524) (lf 1810573) (lf 1810573)) (node (lf 16980484331) (lf 1004413777510744084) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537279629) (lf 3342709) (lf 1062930883167944724) (lf 10537279629)) (node (lf 102816619585683) (lf 1008923970718318616) (lf 102816619585683) (lf 102816619585683)) (node (lf 5839151175) (lf 119852807815232) (lf 5839151175) (lf 5839151175)) (node (lf 2007157) (lf 1004423674323501094) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626117) (lf 95668450885678) (lf 891813885987192868) (lf 99516339626117)) (node (lf 3825639449) (lf 1080949679992668188) (lf 3825639449) (lf 3825639449)) (node (lf 12839366271999406669852) (lf 1135026961187029076) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16846250171) (lf 1044942878508122180) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826977) (lf 702640711002193936) (lf 8117450191423830261802) (lf 1826977)) (node (lf 1630403) (lf 8043708252224643252268) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 1044957718224109576) (lf 15906709733) (lf 15906709733)) (node (lf 3260675) (lf 8707493781512778776584) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 666609713080860684) (lf 11208351879)) (node (lf 59926403964965) (lf 981883680853491736) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092016033906830) (lf 9150666023434607001652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449960527) (lf 105014769303588) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301985295) (lf 927831143100301328) (lf 7305739396888977145876) (lf 5301985295)) (node (lf 3825639461) (lf 774704902646890524) (lf 3825639461) (lf 3825639461)) (node (lf 8120885321) (lf 1135024762163740736) (lf 8120885321) (lf 8120885321)) (node (lf 1135043461982863588) (lf 990885382885965866) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 963870385950048390) (lf 1135009371618508858) (lf 1062960569982205988) (lf 963870385950048390)) (node (lf 8254873651) (lf 8265123215508996046876) (lf 8254873651) (lf 8254873651)) (node (lf 794719) (lf 9150593986731289870426) (lf 794719) (lf 794719)) (node (lf 141304224653533) (lf 1062958370959122502) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 4362346521) (lf 9297969740255699828752) (lf 9002893911361545863218) (lf 4362346521)) (node (lf 98530627489893313900199942) (lf 810743595270570030) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257863) (lf 860280996711710732) (lf 15638257863) (lf 15638257863)) (node (lf 3178773) (lf 801715503818375176) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9195012228) (lf 3342685) (lf 6789149493632830849036) (lf 9195012228)) (node (lf 11142328850567594852366) (lf 102259413696536) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020456222141603906) (lf 1008906378532257846) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323242088) (lf 122609103093796) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1224996691971768328) (lf 123156241842200) (lf 8560235087493820203028) (lf 1224996691971768328)) (node (lf 134152566751380) (lf 7600869292068403839004) (lf 134152566751380) (lf 134152566751380)) (node (lf 1794139) (lf 123151745450056) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 1004423675128807474) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111123) (lf 131952334995528) (lf 8707628905994274553894) (lf 14698111123)) (node (lf 3959857181) (lf 6715425585324827770924) (lf 3959857181) (lf 3959857181)) (node (lf 942181) (lf 122604673597448) (lf 942181) (lf 942181)) (node (lf 2105567) (lf 990907373118521426) (lf 2105567) (lf 2105567))) (node (node (lf 3557138469) (lf 1008885487811330064) (lf 9002956965054864048184) (lf 3557138469)) (node (lf 57729259986953) (lf 1008901980485746734) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803301) (lf 945860934504169484) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260709) (lf 9002758780282980319240) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 8117333079141820743688) (lf 286725)) (node (lf 56628540203047) (lf 8265123208911926280208) (lf 9003074058645175894072) (lf 56628540203047)) (node (lf 12101532526851584983048) (lf 9150593962542034059310) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 136355549880550) (lf 1044940126306500620) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 5033271307) (lf 3490145) (lf 8707610877302113878028) (lf 5033271307)) (node (lf 11745419407) (lf 5637668888) (lf 11745419407) (lf 11745419407)) (node (lf 133605361377491) (lf 102260219052090) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507192107241) (lf 120952655151140) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10805715085) (lf 783715955829489692) (lf 8707908119275567382548) (lf 10805715085)) (node (lf 93694038668630720082395158) (lf 6863008536317934354460) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608357357961242) (lf 1008923970718318664) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528306077753) (lf 1099000916571226162) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1286173) (lf 117658683621460) (lf 9002812839971183280166) (lf 1286173)) (node (lf 4362510381) (lf 8264952087519248678956) (lf 4362510381) (lf 4362510381)) (node (lf 942115) (lf 765686709819359240) (lf 942115) (lf 942115)) (node (lf 2056383) (lf 1062972121699680338) (lf 2056383) (lf 2056383)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 8707691939896383438856) (lf 7158066364012550996100)) (node (lf 7046750217) (lf 1116978477548142616) (lf 9003074065242245660740) (lf 7046750217)) (node (lf 1663117) (lf 927840484519837748) (lf 1663117) (lf 1663117)) (node (lf 9224444023324234301610) (lf 860285395295158292) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887652997286160605194) (lf 3375473) (lf 8560280119092047478796) (lf 9887652997286160605194)) (node (lf 63225878470707) (lf 981897974504865816) (lf 63225878470707) (lf 63225878470707)) (node (lf 6241820741) (lf 1080966172667183162) (lf 6241820741) (lf 6241820741)) (node (lf 7718199347) (lf 1004403883113906214) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161436819) (lf 837764093187670060) (lf 945849385739436068) (lf 14161436819)) (node (lf 31339772813337) (lf 963856087936139292) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555817045) (lf 8043744299713359953998) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056315) (lf 891820484734795844) (lf 2056315) (lf 2056315))) (node (node (lf 990879889489035404) (lf 810727101253746704) (lf 9003001991155533185062) (lf 990879889489035404)) (node (lf 516151) (lf 94563637657644) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 909832137216704520) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969217) (lf 1099008066416705644) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 8707773004689676255240) (lf 13221601413)) (node (lf 102815948431499) (lf 95663149137944) (lf 102815948431499) (lf 102815948431499)) (node (lf 15906611341) (lf 9150512901047276126260) (lf 15906611341) (lf 15906611341)) (node (lf 139104396091565) (lf 1044940126843371540) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11611119757) (lf 3391869) (lf 8117315071340380995604) (lf 11611119757)) (node (lf 8929061901273685835922) (lf 1135026961187029016) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 999917328870719638) (lf 113255335444544) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 112434676557187077582258228) (lf 1098983323579875366) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 810733704834072708) (lf 837769597188259894) (lf 1098979471933243428) (lf 810733704834072708)) (node (lf 66524816023577) (lf 8043708243428550230044) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103322218715) (lf 1135039055815114836) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067565) (lf 1098986074036666436) (lf 8658067565) (lf 8658067565))) (node (node (lf 1237135) (lf 6641602564839673528336) (lf 7748542331546732412970) (lf 1237135)) (node (lf 11953868501719538221060) (lf 1080958476085788716) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16443547845) (lf 1098953083654496264) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 6789068426640514777096) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3277139) (lf 9002677717688710758412) (lf 7305658333200028598407)) (node (lf 7315234853) (lf 837769590141796376) (lf 7315234853) (lf 7315234853)) (node (lf 15101190289) (lf 9150422830154240180278) (lf 15101190289) (lf 15101190289)) (node (lf 16175194319) (lf 105015708942372) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222795) (lf 107213926793240) (lf 8707691946493453205524) (lf 11745222795)) (node (lf 64325255864341) (lf 8264916049926136627228) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510256153) (lf 1117024657037197376) (lf 6510256153) (lf 6510256153)) (node (lf 1135043461982748852) (lf 1062972119015325738) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 3825410057) (lf 119857706909760) (lf 1062970465587003428) (lf 3825410057)) (node (lf 138001260044443) (lf 9298167905236374257692) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827035) (lf 9298276037806919712880) (lf 1827035) (lf 1827035)) (node (lf 1153060609606910172) (lf 1004418179181199434) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10805813393) (lf 79169669562384) (lf 9003056040948131495986) (lf 10805813393)) (node (lf 127007486173319) (lf 837765193840148526) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577781927) (lf 860288693293219852) (lf 16577781927) (lf 16577781927)) (node (lf 3375385) (lf 945830694041714696) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 286739) (lf 3359023) (lf 7231925392399170682888) (lf 286739)) (node (lf 127005338427527) (lf 783712100156669976) (lf 9002902928456405270596) (lf 127005338427527)) (node (lf 12175256455500754599946) (lf 819754093060210740) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315742795) (lf 1062926485121916940) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 3260771) (lf 7453250294686092181516) (lf 11476770955)) (node (lf 16174669997) (lf 131948912050200) (lf 16174669997) (lf 16174669997)) (node (lf 1089990970752647314) (lf 1080966172667019322) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1974511) (lf 127558314950692) (lf 1974511) (lf 1974511))) (node (node (lf 1204243) (lf 89620667170844) (lf 801731996492808228) (lf 1204243)) (node (lf 135802102669491) (lf 837755296893321244) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139091) (lf 1080987063388209224) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554745) (lf 891813887665029176) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6241361933) (lf 136350381572180) (lf 8707691956389057855526) (lf 6241361933)) (node (lf 8389140525) (lf 7896026213243641315372) (lf 8389140525) (lf 8389140525)) (node (lf 1990885) (lf 1004400582565707784) (lf 1990885) (lf 1990885)) (node (lf 1958111) (lf 1044957723861254236) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 7748515291257270468616) (lf 2483101701)) (node (lf 7046897673) (lf 94562295316504) (lf 9003056051943247773766) (lf 7046897673)) (node (lf 15906611403) (lf 1080962874132135988) (lf 15906611403) (lf 15906611403)) (node (lf 110016824881924623630630956) (lf 1004403881905946644) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 95117487743115) (lf 3482023) (lf 801722100888141844) (lf 95117487743115)) (node (lf 92487031301390908245950482) (lf 117653516222488) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5704818709) (lf 9298167921729048674362) (lf 5704818709) (lf 5704818709)) (node (lf 16443662515) (lf 1004411579695415334) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801155093) (lf 927836092177694764) (lf 828760191729549348) (lf 46732801155093)) (node (lf 66524816023607) (lf 1116978477548437532) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398294557) (lf 981902372551442516) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599027) (lf 1004413780731969604) (lf 16980599027) (lf 16980599027))) (node (node (lf 188431) (lf 79170474541072) (lf 7453286339975785627690) (lf 188431)) (node (lf 1564847) (lf 1116987273641459756) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 945830694914506760) (lf 7047258149) (lf 7047258149)) (node (lf 17249050849) (lf 6272523563778688778248) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2617319431) (lf 3424585) (lf 8707809033486695284744) (lf 2617319431)) (node (lf 8633913991695816810658) (lf 819754091852234776) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 43435743043599) (lf 1008905279020630068) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906676909) (lf 1062930883168428052) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140973575) (lf 3506559) (lf 7453250299084138692628) (lf 1140973575)) (node (lf 64325255864371) (lf 1117024657037197336) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510272597) (lf 117653516222528) (lf 6510272597) (lf 6510272597)) (node (lf 139104933028083) (lf 882798991828877354) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838659603) (lf 102265520717882) (lf 1044942872669356068) (lf 5838659603)) (node (lf 136351858475188) (lf 981870486714220572) (lf 136351858475188) (lf 136351858475188)) (node (lf 139103053766813) (lf 9298140915524447191126) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389501021) (lf 1004413780866187334) (lf 8389501021) (lf 8389501021))) (node (node (lf 8191210140627507527822) (lf 783705505637187600) (lf 8707854088174666743850) (lf 8191210140627507527822)) (node (lf 15369543813) (lf 8265123224305089069100) (lf 15369543813) (lf 15369543813)) (node (lf 7986815079) (lf 1004384090159480844) (lf 7986815079) (lf 7986815079)) (node (lf 3260685) (lf 7748299118475156291592) (lf 3260685) (lf 3260685)))) (node (node (node (lf 40133852274697) (lf 3391835) (lf 828739301008506892) (lf 40133852274697)) (node (lf 15906218155) (lf 100061195714584) (lf 15906218155) (lf 15906218155)) (node (lf 16175079569) (lf 1008906378532094006) (lf 16175079569) (lf 16175079569)) (node (lf 16040911055) (lf 107758515421220) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892968591) (lf 10939334680) (lf 8117450179329202356244) (lf 13892968591)) (node (lf 64324987297813) (lf 783712101364776988) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120967241) (lf 963883575726948424) (lf 8120967241) (lf 8120967241)) (node (lf 7986667575) (lf 882810542271004722) (lf 7986667575) (lf 7986667575))) (node (node (lf 3959660571) (lf 131952334995520) (lf 1099008059235991588) (lf 3959660571)) (node (lf 1126004372998013082) (lf 6641611587432091074604) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510321697) (lf 630578720997998600) (lf 6510321697) (lf 6510321697)) (node (lf 1056863) (lf 1044946171204460618) (lf 1056863) (lf 1056863))) (node (node (lf 303139) (lf 79170474934288) (lf 8117450199120411656248) (lf 303139)) (node (lf 1035945575395639430) (lf 1008901980485582894) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584161895) (lf 882782499154460684) (lf 7584161895) (lf 7584161895)) (node (lf 3408159) (lf 1098953083654012936) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3522863) (lf 8707664918298619166728) (lf 1204357)) (node (lf 1035923583015338118) (lf 85766202163224) (lf 8117513256112264724548) (lf 1035923583015338118)) (node (lf 14698537163) (lf 9297978767246163886132) (lf 14698537163) (lf 14698537163)) (node (lf 16040960235) (lf 105013292859412) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624369291) (lf 3309929) (lf 8560117989505461846028) (lf 13624369291)) (node (lf 131953073684624) (lf 5637734424) (lf 131953073684624) (lf 131953073684624)) (node (lf 7852433491) (lf 102260219117626) (lf 7852433491) (lf 7852433491)) (node (lf 1974509) (lf 134153237332004) (lf 1974509) (lf 1974509))) (node (node (lf 10134659219) (lf 981874339434151964) (lf 990883183660941348) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 7896044218846057807900) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855819) (lf 1135039055815114824) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905641238713) (lf 1004418177973239864) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88521223348365) (lf 1117010366271782998) (lf 8707745999584586399782) (lf 88521223348365)) (node (lf 8389042205) (lf 7600896322462261133356) (lf 8389042205) (lf 8389042205)) (node (lf 1990887) (lf 1004403881100640264) (lf 1990887) (lf 1990887)) (node (lf 2105473) (lf 1099000919389798492) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 9002893888271801679880) (lf 4630618117)) (node (lf 32438747504683) (lf 1008900880973791256) (lf 9003002015344788996178) (lf 32438747504683)) (node (lf 1941701) (lf 98961684234292) (lf 1941701) (lf 1941701)) (node (lf 13429788193594314358828) (lf 891794096455729172) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 86321394720901) (lf 3228021) (lf 945837291111481364) (lf 86321394720901)) (node (lf 133602945179827) (lf 136347495596056) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672045589) (lf 113254932742208) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315699) (lf 945860936248999974) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980840616371454885892) (lf 1080958479508570156) (lf 1044932977064558628) (lf 83418980840616371454885892)) (node (lf 4362543157) (lf 963856087936204828) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057693) (lf 1135024762163740756) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315739) (lf 990899682979577924) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319063) (lf 6346382602065745772560) (lf 8707691958588081111082) (lf 1319063)) (node (lf 614467) (lf 1008900880974020652) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 1004423672310235144) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 7748263089678137262088) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3260747) (lf 8707908112678497615880) (lf 10134560903)) (node (lf 1417261) (lf 927840484519739416) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 8855446060660679245876) (lf 16040714439) (lf 16040714439)) (node (lf 7584211051) (lf 105014500835364) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301723147) (lf 837759150552727568) (lf 8560090972305744085012) (lf 5301723147)) (node (lf 29140480991253) (lf 6715389547731715719196) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510272585) (lf 136347495596096) (lf 6510272585) (lf 6510272585)) (node (lf 139104933028021) (lf 909832139498405930) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12282159239) (lf 1008908582051905594) (lf 1062958370958917668) (lf 12282159239)) (node (lf 16644513972) (lf 1134992876326518812) (lf 16644513972) (lf 16644513972)) (node (lf 16980353181) (lf 9150666042126304673878) (lf 16980353181) (lf 16980353181)) (node (lf 139105067180253) (lf 1004423676470984774) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 4362346525) (lf 810727103401459728) (lf 9002839868166017318962) (lf 4362346525)) (node (lf 56630687948871) (lf 9298167914032467279916) (lf 56630687948871) (lf 56630687948871)) (node (lf 6912794663) (lf 860278797688422412) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 9002677715489687502856) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79174032212100) (lf 3244381) (lf 1062926485121433612) (lf 79174032212100)) (node (lf 1433647) (lf 1116992771199516696) (lf 1433647) (lf 1433647)) (node (lf 63228026216531) (lf 927841584031531062) (lf 63228026216531) (lf 63228026216531)) (node (lf 1974385) (lf 122608834625572) (lf 1974385) (lf 1974385))) (node (node (lf 1224988445433233416) (lf 13086916632) (lf 8560181044298291658772) (lf 1224988445433233416)) (node (lf 134702591025301) (lf 6862999529118679597084) (lf 134702591025301) (lf 134702591025301)) (node (lf 12691900407449786155080) (lf 1135020364117164104) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 16712130743) (lf 1004411580500721714) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550643867) (lf 13086916680) (lf 7748398214159633039398) (lf 12550643867)) (node (lf 4362559517) (lf 783720898799976492) (lf 4362559517) (lf 4362559517)) (node (lf 1153045214564941984) (lf 1004384089891045384) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105595) (lf 1098989367538212938) (lf 2105595) (lf 2105595))) (node (node (lf 1368227) (lf 1116971880478736400) (lf 8560181064089500958776) (lf 1368227)) (node (lf 40136939708425) (lf 1008901980485648430) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032777) (lf 1004411577950584844) (lf 8121032777) (lf 8121032777)) (node (lf 3178789) (lf 8117315064743311228936) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3309875) (lf 7453313342881852227592) (lf 1335431)) (node (lf 2617548809) (lf 963856087935844376) (lf 8560280149878373056580) (lf 2617548809)) (node (lf 8634058124478159274122) (lf 8264979113515059462196) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 747678908379611156) (lf 16040943787) (lf 16040943787))) (node (node (lf 24740957921293) (lf 3260781) (lf 8560172032700990390284) (lf 24740957921293)) (node (lf 1466419) (lf 131948912115736) (lf 1466419) (lf 1466419)) (node (lf 51132995624981) (lf 8265069188806141919290) (lf 51132995624981) (lf 51132995624981)) (node (lf 1990771) (lf 1004396186532397094) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 1134996726765027356) (lf 801734195516096548) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 9297996768450533867548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 1008919572671791182) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284664) (lf 1044957721445335096) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8117288054694580748428) (lf 1135030262339436640) (lf 8560235097389424853030) (lf 8117288054694580748428)) (node (lf 11658900736126092673052) (lf 9150422824656682041388) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 1925315) (lf 1004410478170505224) (lf 1925315) (lf 1925315)) (node (lf 8658034801) (lf 1099005865245966440) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 9002902895471056437256) (lf 9463472261)) (node (lf 90068884532266470469812234) (lf 810743593928343576) (lf 9003056064037875679324) (lf 90068884532266470469812234)) (node (lf 1941645) (lf 1116991671688036404) (lf 1941645) (lf 1941645)) (node (lf 139104127639725) (lf 945837291984273428) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11611021453) (lf 3252619) (lf 1098959680723779604) (lf 11611021453)) (node (lf 6863008549520194945170) (lf 1080981565829988376) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5839151127) (lf 123151745351744) (lf 5839151127) (lf 5839151127)) (node (lf 68727597867093) (lf 1044940128051331110) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 810733704834072708) (lf 1135002774548742190) (lf 945857082320945188) (lf 810733704834072708)) (node (lf 8120639541) (lf 1116978477548503068) (lf 8120639541) (lf 8120639541)) (node (lf 105181121531399715726983196) (lf 1080987063388209236) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16846119099) (lf 1044942872669577284) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269911) (lf 702640711539064848) (lf 8560172049193664806954) (lf 1269911)) (node (lf 1663171) (lf 8265069181109560524844) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 1062954524547579912) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 9002641686692668473352) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 6124985642184786214924) (lf 13355835527)) (node (lf 3020251149) (lf 1008905279020367896) (lf 3020251149) (lf 3020251149)) (node (lf 1843407) (lf 9298239976024551850036) (lf 1843407) (lf 1843407)) (node (lf 7449960495) (lf 93464864047140) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731956875) (lf 1080953530431176720) (lf 7453313349478921994260) (lf 9731956875)) (node (lf 3825639445) (lf 7600833263271384809500) (lf 3825639445) (lf 3825639445)) (node (lf 5839069209) (lf 1008926169741606976) (lf 5839069209) (lf 5839069209)) (node (lf 9298276040563618513076) (lf 1004423674591936554) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 31337759285257) (lf 10939334720) (lf 990907372917112868) (lf 31337759285257)) (node (lf 94905178124557991190806554) (lf 9150566931048665137180) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778331) (lf 9298167939321234718810) (lf 778331) (lf 778331)) (node (lf 139104664527069) (lf 1062972120894373958) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6509830169) (lf 837748699823554576) (lf 8560181060790966075442) (lf 6509830169)) (node (lf 98531217785703672605851654) (lf 810743596075876398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257831) (lf 765688908842614796) (lf 15638257831) (lf 15638257831)) (node (lf 3227925) (lf 828737101985251336) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9664798854) (lf 3318163) (lf 7231871351402665394188) (lf 9664798854)) (node (lf 11142328850567594819598) (lf 102260219002904) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102157552558725185994768402) (lf 1116992771199762486) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1657386792662171752) (lf 115461539381284) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731956877) (lf 131952334995480) (lf 8707809040083765051412) (lf 9731956877)) (node (lf 134152768102548) (lf 810733700471226396) (lf 134152768102548) (lf 134152768102548)) (node (lf 51133398278219) (lf 131948912214088) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781943) (lf 1044940128856637490) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627467) (lf 136350381572168) (lf 7231925408891845099558) (lf 12550627467)) (node (lf 8389091381) (lf 6862999537914772619308) (lf 8389091381) (lf 8389091381)) (node (lf 827459) (lf 860278797419986952) (lf 827459) (lf 827459)) (node (lf 2105535) (lf 1004423677276291154) (lf 2105535) (lf 2105535))) (node (node (lf 88255274414894044026257412) (lf 1080943082922999824) (lf 8560280143281303289912) (lf 88255274414894044026257412)) (node (lf 7047028805) (lf 1080959575597416494) (lf 7047028805) (lf 7047028805)) (node (lf 1117024664621465828) (lf 945832893937762316) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309861) (lf 6789167505832317108232) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p34177 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dd624b84b1095a43b29a3d37506864d1a9bbc3430656284a9baca85066231aa246c3c10919430e25884ad21854dce2529216a6e312e42529218a6df16f430247ed906e1fb29b6c73506d50f4602183d0a6d7177c302466589da13942698abc8cc7199433185a686670d24199834514d14da605d81a4a6cf3eec0c48fd29f733ee40c6818f1f513ee67e881891f714d962ef8600a6c701649b0c04100ed4d7e87a849924394c5e8829221094648da925c7790f021d825cfc3b3007604d498b83ca891b1ae42464a77a49629da575cb9f165e2c741ba8aeaa6bb05d4058819ca69f1eb43238762975f39547c584a31e951236093848c93ef2a8403689f6973f4d3c5d78377173d0206022826d01010db61d5836ca4970d0c1988c7294ef29dc1958a909917322c92584751aa54d6e08e848ea6b3007403b535780b208629aac5670ad212229a9c5e70bc61e529a8c24106d50abe0fa82aea69f0e041c68c90a69b0f0408e848ca6971cd41b652d38f5a4b4a9a4c3c109194d1e535832b15094d16020807ca6870ef42ee83eca68307dc2ef8214a4ff1a0c407d27f101d4cfe068827ea67b079c2ab933886df0eac1b7533b87561cd41b7533982ee068a99bc6250132094a99ac6710cda169a1e3c3b3078d4cce0f98085047d4c76131931ca66313d4683532f89c2136c26f8d10a65b059c0b09060a657100c2d683caa65349f43e44c159ffe0584866432986524ca49958c0d068e3052995c32d066a30c2994c32914c6293c1978a52a64f1e043bb8722a4df0edc309926f26414c9601b931ea6470eac35586af06d54c860f98089047d4c7e2d983cca63b16cc30883b303e6021401b823f100e0f32420c87f10814c6e089803905de129494c9319a52604d23f1c87f0fc54c5e42187e590561f9298ad04b20aa12848185313a62612dc24f9050a627412c2529054a62316542cb87408dcf17a4373530f8b7a177c97648c78f0e1e0c3c0820d063e071c14548a9918e2324454530d8aba1e942b852cb8b6200bc96552778b6249da985c5b50c2207cc04292bf047a4c2693e87f6a60f4bb43d58794a60b0ef42b5856907e14c0e38887190f294c06044823c9033230c40c52ffa5fe08a41119112a5ff462410f913aa5fb4bf42dc85b5244d4bf68a885b122a54bee0938490a5b70e8c96d52f980620f2210bc1f700ca0a2410b52f786161b9a97ac4cf09b62ae2979c3a30f4a4b7497092f1905a220e466880e8fd715742b88191110623243f552ef8d0649fc42e52ed8e621cbc2d352eb83ee085a373c1f70dcd4ba62df87170c014b9e399854f0ecd4b960b88508a5c7196c34152e18cb6080c13f52df8aba079496d85711066221e4448886a5bb0e9c19592db83ca0ec296cc3a70406196c13f81af06114b5e0229283004d4b561d5873d25a7198c3ca52d18ace0eac39f8794834f1ae409382c2834b06940da81a6a58316249608634a59f0b6c25c8111026d4b362eb805307c11f1e3fc88c50f8d4b2e0f792c985d6099c0ff47258e6a1e52390c7250ef21c82963c89d0ff54b163a48634a5871ee441c52c19136230c44652bf83de00d413481fea57b183c31852bb83de0bac12c81fea5731d2c31952b78192064c0cb81cea56b0f2431a92b3907a227645f889ca5630bac954c74b0d95201e9548806a55f00fc95147bf8f7e22e436552ad8e02056c18d52ab821601ea428c8512553230c41c52a790a2230c3fb52a580360054951c10500f14a860cd8140a53f16dc01d84b907994a7635b873f05894a6e2528113026d4a662dc82ef03fd4a5e380815b09914a5609b92938ffa1f8645287e0a523214446187c882931c3438987948287052400b81428103023c064407f8102004c03f46378bbe0c4403082188c6718dc2bd8632a51f4a0c09f528d8c1e18d2945c73d06d54a262d386750d561e52943c08f05020942942c13f00424a0c08380c8a507046408b81cea50315ac339845c8ed7098489447698ed21ddc3b5525783f60bd492b484d90fe2132934d269100d49fe46688a6908b230c42847b98f722112939c11b0289001e003800505aa49ca93ec8c3100d49ee0108146912b001c00186110479219e3df88668f771eec44a5279823a050293bc74b0c6949d60108140a4e70d6c35182b0903b1efc40e48478f76211a938c855117e2192937c4110f862032936c3bb07a149ae31a885124d3230c44d52678f321a0a401c8c51005499634e860290b3046c0a347c38f862162931c81b101322fc4045261823a051a92fc8850faf22bc3eb525d82aa0564013525b82ae054c01346e780ca0862370c093050609521a0c2f102360b0a19dc6e70b1e1b82194c33b24b60d041948a68a4b70cec639832715210cee19d8323067229da645c4e709ca133c5604b9b99160e1c1b98b9b173a149c5cc4c8ba4b6322c1bd8bab0a4e2eb2645cc8d0a4e322a92dcba714030dec64349fb940227f426c89faa4b3124c25391eca4af046c35782c2a4ab06dc0df81a2a4a71dfc3be81950332073a928c1b90382068a927c4b3093647f2926d24d05c20b2c16e9138a49b493416a82eb225d49368a382d123ad492e92584e509a6352a925cd5d099e3532924c045028d491e24a84a721f549161d984af078d490e9219245005600bc82e5245a4863f0401a8fa8a48700b401980391f55) (ReplayFast.packedGroup 6 0x162c30440f9a4be03e262ec17718b95006120836ea76f07649db53ff8f021bec380934d0a3d217e42f8884a7fb031c99c53fb82360afa9fcc15b099520964128774a7ef106c0c08520a7eb05f40e7531ba63603ea9f9c1710a0d4f0622984510ba24f0420953f1814a4fbe3e98842a7db1f0440653eb8f0e1d9a9f4c04125be01da9f3c1790a92068a629c24718a54f962df86e2a5bb045496e53e381a603e29f0d3a90795314e15e802693b7276c2358c5298bb090499d480f8cb64b844078680988f05cc0ba802693b7314c23489da987f1ab49a64c318fae1fc2531c8a70d01276e62e89db0f4e30c24edc9db187e076c5314c3f93b6314c22f8c4701a6317432c8c3f27bf17d403892f8a7bb05dc99d53db8b8e1b8a9ecc7790f021d9a9ebc7d311454f5606386512672068c3b3817527a71cc49e8c25504e94f3e9da9388a79b1cd43b353cb823a05129e4c6f90f294f1e3308450a78b1acc3ca53c38cc209f29e0c7c30fe54efe01b80a8a77b188c12a53bb8e66151c3b34c5981a203e2629cc5918a630fa9dcc78905154ede29b879b0ae14ed644288990fae220444180d10cb64b8c466822701f54ece32887350f5e4ec62a88766a75f187412753ad8b8e49b29d5c06f01f54ea64008842a74f220c3ea53a5848a189a9d1d25b06394e8606e8452a73f1cfc29140af817202bc013539d81a6114c1fe8682a737177c9ccc05925d54e5e2ef92eaa72b05e429053938cb211429c8c5e907dd4e3e2da938d84d24afc96386348edb060c39f85208d0b1e24265467f8d0a1db433f53838d521b8a9bfc7d910654d7e44c868287ab19641ea8452a6a320d44594c5389c6314a99fc5f50cb21a0a995c571110f221c458531f8fb603ea98dc85d0fa94c3e085807ea61717d497153018cc209fa97cc0fb0fb61a0a972c867107d4b7e02a8057039d4b763e087f2a5a717742de8600912306cc44847db8fb622ca457c5b726fd1ca639488aea59f034c07d52c5824e1ae416252bb802600740a35285808a4a1295bc045256d4ad61d992b49917199464547eb83b21faa958d37526bd4a662dc92b0a50f16c4962526f87464b7a922c3ab270529de018932a91a31cc496948cf811249ba466c3a9267d232e1d7935086670ccc53b48c983ee4c3a462c1ef2635230e1d9931e918309a498548bf87664be245cc613260122be2af92e4915b00e494c48a58b724aea444c7a925b921fe01d92ce90c307e494342ab83ea0aaa1d8c3a3076109f61d4827c847707cc11d423f83e608fa11ec1f3047910561db84148ae315742b843db876a0f6a1f0c3b507c10c261d38308841307c4104427f875209fa13cc3a904f110461db8410860f0e9c183427b875209ea11cc1f3047107fe0f781fe856307d415842ad83ea0ab21e4c3b3079120de01d9244878b0ecc1e243cd87660f32240c3b909010f761da83dc87bf0ed41ef43e3876a0f8a23ec3b908f912161dc848488ff0ee423f45098abe1422228c56308a11f1641b87c4906b20dc41a4825906e209240bc837102d1f6e41b87da836722240d9482b911221823ecc8890fb100464158010900320ac40047d390561f4a3e0c87f0f8121ee43f887a8fa321fc3e84899915e22b242fc8af10bd204e4578812909f2304427486f919221ba447c8cd111d2176466885c904f23344134893914a22e243cc8a510f121b6452886c905322944144877917e21da42ac8bf10a91f3645f87cc90d72314435488d918622323dbc8c30f6d218e46188628eeb23443ba4891919e1dd2447c8cb0ee9185644c86148b13223c2c4488d911a16223fac8930b111fce448858883671fcc0d947f18fe206ca3e2c7f5036500463e280108f831f0400847bd8f7a00423dbc7b700214e2e22a841ea59307bc2d892c886bf0e941af450b8abe142a283c55f0a0d114e2b18452881f0edc2074413876e104a206c3b70819120e1dc8482a48f12bc923537b83f24dea9b6c3ab26d90f461dd83d0a6af07dc9ab534b87564d2a99ec0bd26794d6e1e0935aa5ef17a497b538983c64c3296dc7a925b54c863099320a5f71ae497d529f87664a7a95fc5b5257d4a760fd929ca59b0ed496653878b8249b2945c3ab25150a2e1d7828a88bb15ac22e424d83f20932128c1f904a1093e0fc824e8a37159c28d441f877e107a1a0c1fb06810c661d68318863b0eb418e431f875a0c7a244c3c109110dc61d5837086d70eac1b5436987560da210cc1f7043108560fb8214843707dc10d425383f2094a370c1f90dc10afe0fd82be858707ec161449187821242245c3c10915084e0fb821287df0ef41f744cd8ad21332265c569099513262b484c8862f0eb418b431b875a0c6a163c1fb058d0b060fd82c0858b07ec162425583f209521f8c3bd07e10fb61de83ec87d30ef41f443eb877a0faa247c3c1091d13162b484c4898f15a426345778aca15da291c5670a45147e2b3851e8a3b159c28e45218ace1482075c3bd01d54d561e09354a66f07e499b52978ad24a5a0d3c1fb034d4ab61d692ac8c6f07dc31b53858b7e1b7a3f4c8c10fd1085e2f482168fdf1fbc0d950c3a186432c2579198900b23044024821918220829c1c24106d14e060bb819ca6ff1b241e5937d908222ea9bdc283012609429bcc5e70bbe1c72075c0650bd20fc2073c0eb01ce009a1e5c3b30795)) (q (ReplayFast.packedGroup 6 0x86a1cdc5b503fe4b1c94640d987363aa406c8ebb1cae25946eb8035118a1fdc3ff87fb108a1f4444e843708423b0475885b528c209a49468d6b810e502c05448c59cae25946eb839b1d52231416492bf28a125961cd84391d51244612b829290530ebc1d0c69704e6042414c439b81b23aec2538e57007a16ec46282c9079a210c400839a81b351c406c8e57118a0b2421a843b087a108c7548ec11bae3ac42dd803d28c24afc04387ff0ff61f4444e83a10151208e3ff87c18fa202a23bac05b25551d1e2e883da8b9f022430984128b9b021c05443a1872218d21cfc377072232a21cec71706a90e6ea3881fe86bb016c95143358e0a12c436440d9a8e20e7409483ab0376070c19a8ea10736375c0ce818915b62c3c1ad8e9d04de0cd4750839d025206ec0e1839b033a0eac6eb8189161e0d6c1ae83ad16120a9c72b80d91d7e16bc46282c928e200e40ff87fd10520e7c48883af15de1fdc0f78d6b07423b04a308747111a17342e7877487370cd4750947128aa0e6c1ad87c087370e744628e5701b23afc2d782c928e200e40ff87fd10520eac1cd8c87025a29ea3e0c26d1d390cd63e08ec71cae036475f88c505e60cd23e0ce5701b23afc2d788c5059251c41ce803903fe1ff444987ff0fc604a41d586bd28da0bf4a408eb7253612940c486cb2532375c1c28ec104e62e4a1cec0d90efe1e344628e1d073a0bdc1d6871b06a91bae3fe88930d890e7672b80d91d7e0cd61158ea481b3395c1d780d904ae0cd474e825d073a3b0219ac2571cae50eca37945881b3514c06c416f833a110c0d040d99cae0cd401c88c5059207fc3ff94851d8e52246bf87e32906395c01c81ef118a0b246b583ab07420eb41d78135026e074c66c8c8717d631b44b286d702de052c66b86eb104606cc06c80d50f815226a448d7f9cae23141648335007207fc3ff87e3290612bc75484ab1afe3aec09984432915511635686dc9aff058425794451afd522e6eb81890669522672b88c505920cd401c81ff0ffe1f8ca4181370756521e1c28c86a90b395c46282c9066a00e40ff87fd112651b4a428ebb096e1d3436554859cae23141648335007207fc3ff8841253e10d4754546d8d4651b475054838226044475b8ea129030eac1d6947f824e1ae4163546d87560eb434f86a1058e049c75b4335866a38721cec69305290cd672b88c505920eac1d69471073a3a8417882f502363a9476382c70b721a7ca36947f290607fc3fe889329020cd436454839cae00d401e8dd7088a3aa2a3fc3ab075a046c16386b91d6e231417a947f1d8d0cd61d686bf18da0cd4543548187560eb408d82c70d723adc34f8e57118a0bd476385b905921b2ca3fc4a11d5251f60249386a8db0e7475088c505ea0bc4a3654618c22518474e547b913a18baa3cd45d01490e76a38944b073951de0018005047e498c15854719cae095c133825928e10e7672b8d7f005e2314164947728aa09b41398e9d1d820d6c2da81ff0fee1ff493e882926420e74758874f08623aeaa3bcd7f1bae51dc1d58d7f14f601cc64154779cae00bc1ad8e9d28ea03cca3b8ec104de51baa3bce57118a0b242da92bf28c21ffc3fd87d1113a02ac1c28634a8eb0ebca24477584f6205c3ba545587562e4ca1d9454a8e7040c149543b87560ebca1d54719d823a74a37c3ab075e4ebaa36cea51d8e1e1c3bf83ad1d821d8c3a5946b98ea0cc454954698d5e0b02a33c377184551969eb80a8a8c70214054546187560ebc305860f04aa0264758545f8e861b92a2ec7cd0ff5516e0cd9248a87b2be457b8379160950ee047824ca8730ff42e8805107c1305e2ee83ee97b31a9c08a848087a3171c1e848c587560eb4a1e8e57182e3a8416081a727f650e43578eb71c3a30345ec8ec704ae23141a1943aa87f07fc36488930ff9305e72b83ad287e305c5ecc3ad075e50f45ec83ab1816395c5be82371d3a093c126861d011e516676082691bad305ea1e83ad181a0eac60587870efe0d6c1bc83771d3a305c57a826f28af155c3b3545586b63a72a20d441069d514e72b85bb0b6a3aa4a28c4371d815116a268ea8a87b0eb41a6943d288a3a92a27c32b185151362e083d0a8970ebc08594498d3a0a6aa23c6ad26b55116195833114a5510e1d6834ca8831dfc1d6878d069a1c72a1fc2cd287550f6a1c8ea105a2395aa1dc34d1d4950e61d583ad05824fec3578e1d1d8e0bbc72b5437875a0ebc395c05904250e961d2872b111d50d6a1a8c2506f2306aa1ac37f0716320a9e2c6b727894f1e06e93c6a86702f40f381a2a863060c39f851ea85f1ecc38f40df81be0384013542d8f665092a15d37f076150a63288766a84f1bfc18f542583d215da9f1c1e327c5508e3778151061150862dd83caa83f496c01382b50635507632c8680a5af023c0fc92d6a82f409c0b090e6a66314c42978d428dd70cd40a586eb06114cbe27093309aa7354c5658a9d09ba2af26a9d32f2662354aa06d40d156e138c5505413a82e13c4a09541b82b61332a0cc5291451505ea0b8d0909e62a62a0bc4d9282b136c550541389de135c560541182e60672092c1250242073aa07c4f109ce3402a06c4ef09ca2a5aa05c531082550261d58177039d501e0bb836ea80b01240a25403a5e209f292fc1772695298e35786e28c13223c53146078c0e) (q (ReplayFast.packedGroup 6 0x3e2630886309ef7165c2c786049c8f0f3495986309c2351d47234e078d22181a6f3c3cb1b7f4b942404d7381b208746b94da7821e525a6b9c15f1d823afc06c821f1b4e372c0818d729b4f036401e948103e2369c7038dfd1bce36fc7758e1105de3db44564eeb87560eb47754dbf875e095c14a869304ce38326d3c0d9043e36fc1778da69b7f040c6df4eeb8d5e0bcc1604dbf875a364c6e28db90e2e0bcc1a74da781b2087c01e94811b0a07fc0818f6d1b59361612b943b01b2087c1d78103052a36e46c2869304ba36fa0afcec11d7e0a7c06c8f3d1bda38c46d3815f043e3baa7b6c6a1094a044c3fb87ff0ffa218c3f188931eb3120409a8f3789c21b2277fd4531e8e0bcc7634eeb8206366a6d3c2c905de514a0afcda702be3d0a6d3c3af0d26369a0afc03929023cc414f83ab075a099c0ff87f70ffe1ff43fd927d0fc6224c44e8ee528a63d1c35782f3058e3c2400b8021003a057c0c3818d1e6e10c47958eeb019209b47664eeb8c2218d41c2932082bf044c099815f00f2366a772c4a50d424aa2760c0d907560eb49fd82f11d823b1e10e8f089d830eb41d593fb05e20b2406c83af007a3b1c45e880103fe0874760825728e6379a763c3ad07564fec17880d91d8e08746f34ec7875a0eac9fd82f1059252242ce869f0236495ca40829f008a3b1c7708ee50d963bac3a692a11db53bae01e8db311493b9606c821d1dd53b861d583af28a13b1e0228ec7008a128425992a11ef53b1e7c4849b25423e52760c0d9043a087c6c94ebf844203621aec03f06b93aee02d80789d53005c00e92aa9baf09b4a1d4db38ffe21041e64da784e60a626c5c3ab075e1874a284c95875e0a6a462c611250d0aa627f841281b3231464a82a901b208b4a1b94551b1535ae9638630918b375c21c80d9286e3aa44628ebb055232542d7822d1ada3db43fd889d0ffe1f443fb88451bae10d421088c51d760aa464a85af1b66369c946860f1ad53aa675482a9192a0364a1b822d1b7d3aa621b8dd6918b375c15480d904ae23147548ebf04b609a421b8ee49d7f036412b88c50552377412e84371c193aa621c8dd781b23bfc6eb8ee11d52036412b88c50552096c75f4dd7855232541168ebb055232542d78f6d1d760aa464a85af01b2375c3ff88411d823b1c06c4eff81b23bfc7708ec69dff3bfc75d82a9192a16bc7ac8f6d85a207fa7acc2a9192a16bc06c8dd70ffe2104760cec107913bfe06c943701b2095c46282a91dc2361412e843f1b7d3b86154822d19293aee06c9437055200bc01a803d1b3610e46b64ea9a86e35b264ac0d9286e32526d0c163026932567548c951b4210fc7cc4da185523aa406c8da104ae09747704da19d5236e464a8eff1eb23cf46d0883d113a2f941d786310cee3aea7acc43919293bfe1548ea9291a16d42228f98992b3aa464a8f991eb23aa47038eff05523aa406c825704b63b864628ee09eb33aa421b948c9dff3aa464a8f99055236e401780d91eb207fca2a82d11dfd3d6675487ff1082368421b8f3c9b430aa40178f58992b3aa470382a91b7200bc2da826917ca32547b680871b421fdc3ff87fb108a1f44420889d082602a431a85311f1a10d479e8f59a9420f226d0cea917ca0aa42da80d91bae3d64028802f076a07bc0e483ad0f1a0ebc95f821528aa165c2e58eff05ae391c265934d1f021a9c96e4c959d52381c75b8ee11d520aa46dc802f04d216d45f28c95075a08a478d8ea1257d325604287f70ffe1fec93e87d1113a08f405286310c6a196c3cc927f11992f96308860f1dc23adc7b642a981b250dc5f282a91af200ac6e84c6386b651da5f2d48b0552526c21c8e6c85533684736843707560ebc06c83ad042a1654109801b04aa368472e804d1d523a2c6eb8e731cda50dc6bc83fd0872374404294551cc607d41da85cb0f22073474885a90c22098c210845d055219dc23684690c62318c5f242a983ea0ebc14d94a308d61f2415492f298c70aa444d4be587560eb41d789e11906318c5f28c99192a198446692f111110aa63db82a911194bce1d583ad075e320c6318be51932326c64a80dd25e536867548e8b07560ebc06c83ad042a1654109801b04aa172c2d68dd7286e36841e4883b0f76210c3e98e5d294619dc2fc94718e0651c2a51c3af052a0a6c12b80f3017e502c6e854a19d5203646eb840307ee3d62a4fc6ad26913c8e3a7839a9dd70eb479192571dd552761ad8ecca93700f40188d78a933167412a549782260eac1d69481058e1abc7c454959cc6520473f5493810a021c7668eb71e55524638185fe9b430fd42018da0918b0eac1d683af049e2314126548f94f60cac533548da91a16bc2d68e6ca91b3cf42dd8e8aa91750dc06c548987560eb4a42c11b058d520e0829360a8e30eb419983551ccd51b6381832906a23c22a34c59d0dbd51860099459803a0512a20c3ad288151561d583ad075e084c00e82c70b2e0852a29c3ab075a3d1ca348eee9d830fd42018ec0a8a3023c12a540b810a0292763d4371b353b06a1b8da09d7f50dc6c24ebb82120a6a75bc3ab075e3ac6312809904a93aa64b280d89d4b1f8c09b4ea185920d3274ec4f31a9538762d582db1c39395e26d8d5c8367158c06e81b29c3b1a8c19a4dd7875a0ebc6bfc5e900ca086a4b2c3ad075e4d02462c5950036) (ReplayFast.packedGroup 6 0xb442bf81ff0ffe210425783cc840b03640f883ab075e081c10287f50f6e182c04182548aff095c12c82671bba51bc7064139828e057c09c8e3100723bbc16888b71e8616d4133857f0fee49f440c8829022203641ad861118160aaa45bc111007203640f883ab075a0ebc6c58ecd04b20d6c1398433124e2e2c5b98f2b040a02249f693209053375c7664139807a16ec09c82c90afe1ffc42088291c4e22dc1e64829807a16ec164857f0fee206493e8b0d17b620a412b82592876388a414c8291bae388a414c35b105208ec11c858518cf0034158482986b620a4726861118ce08fc00682aa97b700f42dd82c90afe1fdc40c927d01b204445ed825906b60aac15885851817080c11d4bdb9bae12d421e8eda8aff03641d7857e961b0b242dd803d01b20ebc6d9857f83fe088412b8d8505250d1e6d981fe82730eac1a381391c4e0b4460e835b0afd04e62dd803d075606ec0e182e9183a30a41ba837706f207fc57f8c550ffe06842aa87e31082313c09c84f107950d1e1a38e27116f12d421e8efa9037184431a434785a20d1c257857e8d7f0de45c0457f8b7600f4711943b1b163b8412b8e4d0c1616342ce81ff0ff6227493b863528be394a1a3c2d101b20eac1d683af1035051e0af8e631cda37441a386bf028e385c25782d31cda03641d583ad075e15fc72e881b86b620265ed8203181515fe16981110afd051e0af8e6d1ba20d1c35f8e63075a20240a3881b05420dcc636481b9cda051c3c383ab0efe321c1c4838707162c545cc8ca9033609cc3b34147808a12542538e7f1d0a04740cd814690130eac0af8e631cda37441a386bf1bae39741ad83ad181603641d7820317b51afe7338e6305921afc70b82f71d2e16dc3518c6910123974a1d8d8b1dc2095c748860b0e9622da404ce6705ee3a5c63485b7008a0b243c383ab0efe0d6c404810f103605040cd87651951206e1d5874d1d0a066c58a8391190d20261ad86a30562206c40c8809116a2c32634c045094212cc73f8e85023a4a82586c6cb0e861d2c3a68e911d0a066c5869321086639e235fc2c91cc61afc0c3803b022212bc09b87dd0fc2206441f857f1cba0d6c158857d079610041f98d7906ba39ca2bfd43b04ae15fa35fc4af0d7d319e10180d898cb1e8c1d84a6784062dca35fc3ab0d7e50ec72e835b14ce2c541c68c86961b0eac5868b1f071e2c3a586c3ab071a0e646494a6787562e62488c39117411afe08882c90d7e16142be8ea504ae384235fc2c90222095c2bf8e5d06b600ec158881f10361f8c40481372642063473c84311d0915fe6c58ee11d22182c2d98e10868f37442bf83471cc60364181832107560eb448882f91bae39741ad8c6118d22c1c1c7819b17163a14139874f1d210d1e1a38e6301b20c0c19083ab075a244417c82fb0d7e1b5c73f8c6718e6126c1bb8e8503362c32488c2cb01b20c0c1d583ad181630341ad83751cba09b45be46bf9cc60eac1d682f905f61b5c6338c8106b6362c72e43479cc60b2c48887031cc60364181832107560eb46328a67068e0ca46308c7f18ea1afc74b8c811cfe126c1c28e8503362c2263fce911cc61d0c17d835b1902397473f8d730d4e045444d8819055d299e3818c65008a244473180d906060c8463f8e91190239fc353811509360abc742881b033622745338b0706b639747708da78b1a167436e4b0787560eb46308c6907222c1a533c3ab075a1d0c6b98a671cb935ce2d9943b1dc2095c305863499033a443c3877f03860474356848f087a3a142908eb71cba1d9c1d583ad0e9e0d6c6344c659cc60364181832107560eb470b84a3097239fc74b86ad05f2302c371835b0b1a3b8472e49119cc624446328e6298ff3a5c25084b31cfe3a140cd82fb24c1319606c83031b1639741d583ad14cf0d6c53349119b16397406c830307560eb41a3835b18c115fe73180d906060eac1d682cb0afe30446368c65068e31fc48886d706f23202488ce6305960eb406c830318220c8417d457f81b20c0c1d68a6e82bf52040af857f1cda374473f8d730592244474b82f51c2e369c25188291c2e375c72e8e910c220984708c03b07560f34421883d0fca227409b86350722521a488c15f290215fc6e88d73059239b470894891c2e39fc25086a1122251c43644ea584e63a42708d4811cfe1284350859d1dc239747088e911d4a111c2198e851cf202243098ec189fe120c93884129d4b384474894811cfe128435082c9000a3a9441f88930d961d342238e849d4b39fc25083cc9c2316747708e5d0c22520473f84a10d420b243a58261116f1b2c45b889d24ed35cea4083ab075a0afc9fd82c1021e1abc74b8e7f1cda385c0dd81c305da38446b98e91088e3a140d0874d031a2c12708c7870efe1d8c22387649ae712e401d83ab05da1d2c7728c23186622ec1bb8ea492233e5445d457f82be15fc2db8e6c8aff057ca4083ab075a39b474b86af058e0b0417a810f1cfe385c251803b0b5a16cc2be857f01b207c41d583ad0d5e3bac16382c1003a0b247458dd11d22399c6c58e5d1b421f744318481097610cc73c80890f6e014c60b8e7282bf0a7c06c815f0b7616e477f415f82be3b0475f8d73007a520406c81f1075e3844a3a8f811f1a0bbc7b689109f2b210494f4f8d81b23e7c7758f1b843a3c6a488c9111159)))) (q (q (ReplayFast.packedGroup 6 0x15ac7c6c0990c4a107a645c6af05892b1e3a185589577006c0644a5da5ca3e3456385650ace29743a18559037a071455d819d087a297255dc78b0efa322c3918abb25e64b949788ac6a5e715942b38ac5099e2ac2978c2f708ea29641c58a86a5cb1df43c592f10e36392c64592dd9eb23e127cac5690ad610041f5805b1b792b1e52e92dd0aae2b1c725843d086a382c7a08f950312287296ecac71c96297455c8f9501b710d47a040d781ae036c3db4ac7a5ba2aec2b38f591f0a4b94563847515714b967ac8f85191629742ab81430dae4bca645cabb0aca15a42b38c8b25c94bce3c2877d0ec54bc67d18abb0efa15943c5871b09624b9655b84d915654b7621d8a5d94ba3e3c2b392dd1f1e15942b392f115894b76294930894bb3e3c2b2856714ba2b1c96e8acc9d1f15942b392f2950315a42b38f3694bb2a040de81c514ba4b9498c81a3008a3a3c16892731e014c669728a8102854b965408a5d1c960ba47474a8195023e3c3c2877d037a07143b282f703424d7a78fc7850efa1d9a540c7850efa2a043b28f8f0aca4b947c785650ace4c62540cf8f0aca159c78f8a5d15024d7c510ca2127222b1429b8ac6a72314ac2988acca6bf15942b386d326aa3e1424992f395622acc2958a1c95033c7c52e8f8f0f0a1df40de81c50ace068c0d082f51eb20db47c28a810ece10cc7b8849309fe2ac2540c56725e62a2c5408379158d4c665628ac7261314cc55852f38aca4b969728acd25e314b455952e58a524b762938ab894bb3e3c2b2856714be29742938a589e3f3c7c16e8e8ea5831abc37252a981ba4f0a55dd2a925822aec7c752c7887e1d9a55dc5650ad2159c55d852715794b0695484351e823e547258f59092a3e12954c569155d4a860ec8887910e15c294dc5690ace14a42998d2e9a9f15a42b38d370a4e353a94ac03d1d1d49fe27c886b90d620ea935c0dd0cc2500a7cac4b909463e8c7c6cf6d1f091fae0b887ea9dc31e9c32c81e11bc337841d84887910e1a0a6f0d35f10610cd66f083349bef12547ac8e009bc3382c6ea8221045a376c6b88cab80b24d122c3c11d09210cd67058ee10b5a1df43c58dcf007612bc1e58843107e1f9440088931956385438d8705066a0bb44ed43358e0a3e5416483350d9a04dc6ea8587073222b2655cdcf1c1612bc655870300763b842d683cb10761eec2e1884310021f947ca85690ad6375411082e91bb604dc60580eb031a095c12c8df71c0a37842e8875f0c3a17e433b86529df70c2c1a64cab9b9e00ec77085ad095e0f2c42188010fca32ac77d8deb1f1a3e5401d8785038a0b2417981371baa0db40c68c0b1c0a0e641c0875f196932ae6e7803b1dc216b425783cb108620043f28f950f0a15942b481c50e1637ac7c682c905e604d409b8dd506da13cc2708c0b070232aa7c6cf8d1b9d3e562b48567021e044c0888e011bca1ae42484f8d8b860cec371875f0d5a1abc7028e011bca063408982d3026d225e44b8f8190820f227acc5690ace3d627b6c6ad26a93d6608e848a9e6f0f0497d4eff86020aba77dc22b1ba93b966fb80eb1bb53b862b4856b08060fd46b88df71db7016c1f545558f5e1554a124ec196ae3ade2948b4e9d4b1cfc0c1836e9d230e441c28a7a9ce7183c723c5b31c8d398e032939094432884a0c8a229c231ec439147258f5a1c92706c5df1b650aa604382a89b1709a445647e184b6402a3e7c7cf05b20b6c7e047cf9f8a0bbc7ee43d78b0a120a014c04308e60f5c014843526251ef61328e108053010c3de8fef07ae044c0148d8b2092021c1748265031202a409b87e10f9d362e02187bd1fde0f5c08980290856362c82d47bd886e0f5c02180291ce61ef47f68dd78b62375a3dec4a50d42044c01482ef0b72398c2dc82ef03de044c0218029002a004c1dc8e0d1d22415c2ef85dd1ff640f402987bd010e10848234e7387ae0f3c0218015002639cc7f68e0d24ca415a748c4a50d42044c44987e110ce3d6273fc4e1090138362dc82ef0d4238343fe8893066939e638286c29ce739e41eb8e73086a0f5c25286a10226010c7f484211fca021c7604e7987ae010c739860f08423f92739c5b1094a1a84089802905de398e95f8d850fee1ff443188931e6e12021ebc4350092010c7eb8fd1093a10dc7ea804300923f0413486a10b7207bc00983b9084210d47e68fd1010e183c3a4928709fe4b0444d85cb07ad002e240800b07c10f5e1dc884510c6223420a847d08960f5c25d83f11f953976175826503fd393617681892535389e399851a9c47165c10c4e1185d2062494a81fe9c1b07bc456825704b608848058ffb050209442ca92ea9b170ba46c54de3810e0292208c087082137762e883fd00a20f7a208c60f0821375e1768ee5031222ec3f1929a9ba3184413193329b670c2c10c4d8ba57e1ffc3f18189026d361698c92be9ae70fcc1e44c818f021de463fc6db0ec531d604b809906dd31ce380941a98d3021412d823f2612302e01e81fe97b7021c307926b08212dce01a802f1f652c36123817f06d122de08a82d1056222dc0ff4a6380720d6c088823f101649f440e87f7056215f40ff480385ea298a3fcc8030ff11436286935a924f00f42dd83cc916f20643fb4829822a1a9c241457f8ebe081e2e186e48273051c0af81391bda378c6e5803d0b76) (ReplayFast.packedGroup 6 0x6742ac498d907a22742d6887f84d64a3206bc5690ad6100c1f5805b1aed004621a8e34801f02740de81c501ae00447228e3d033e003c43f498b8ad215ac2e985d11c4203ac71c487f9caa391471a84b301b61df42b2878b0ace1c6c382887f1a75003e72a800f01b521fe6a0852b16a9003e2d581f51c821a8424e887f1c721744007487f8ad215ac1f485cb001f003c21b860f1ca107d62b4856726aa122c2c7801724d9004606b801103ea262c43f8f590efa1e2c2b3871b131a13fc2498d3a931b1e143be85650ace3e2c2548d3b1a8214a46a484370ec121fe00880d713163d642b285690ace26347c5849310fd263638280da9317036c7bc898d0e0a262a4c6c77d0f161c6a4c5cf791eb23d9c24e80db1a0210141fc8dab27223d3a3e1c18f0145002e2c285810015003e27f83b70552215c3e188670fe6003c241465d8ad215ac2e985d11d5a03ac7944501845a367a205c05906160f7e140821283eb004406b80db0efa1e2c38d81f51e5e3d2c38284a907be13fc7ac8f3487bf159c69d41f58f16035c3be871b0022036c0fa87050a0107d606d81f50ba617443fa41f581b60ffc01b85ad094e0f3441c88451ef219743dc83b30f161df438d85690ace14044c585870b2e26341e092fb1e0e07d444683df1d963a6c655822d1b9101f602c807c87bf15942b392cd07be1364270840b158926362b4856b07d23d8a4c5c5650ad2159c7c5887f89fe34e426c8d2e8feb15a42b58ecb01d63d8a280c5011ef2129c7ac85671f1613fc69d45878ad2159c2c3465d8ad2159c2c2869f0552161c7c545018f0a1df42b28567096634ec6a085290eca352223dc11b0589004606b801088f3042c2384011802200d474440119f2e3d647bf86a101b60f642d58f6b010e0edc3be85690f16159c2808f930c1e1c6c24b87051a6a34ec4c68479097a1fd423d80108a03140421b8f3a8a0314047ac8f7f0d420f642d58f6b010e0edc2b384a1079a20e442187d31002223432e8e8910fe09945e1487f8ace095c32880a91c960e5c69e465d9eb23dfc1db85690ad6262c2058d1a87b315a42b585d30ba23af40758f5681af036c7b68e7f27da0f647bf8f3b092a035a23dc65d1ead035e04e80db1cfe4fb406b83d91e76112401b85ad1eda3dfc04381bd038a159c1e6883910c611ec4148efd05ea313474481a310fe0e4c5a7447b8a02170c06d85ad1eda3dfc1db85690ad6262c4c48d1b130e102c74e811508f63bf444686af05ea172c372863d0b4d3a7606d85690f6e19747ab83f519f1262e23c87b70cba12f47ab465d809a15a42b583ea8a0307bc74443d987b2124c7b684a71e690f6606b80871eda0f6427f8f350b5a00dc1e688430fa6140430ac18f015114061328e8288ef187432943d98ace02740de81c5031e068c5a740d79eda3d9c7b58f2f0b5a00dc24d83cd1072218c74e8f750b86035c4148ef90d5e0bd4372818f1d69035e7b58f6d1ece126c7ba80370b5a0f3441c83b90aca15a42b585011dc634c468f898b08ee11e406b8f011e9e17441ec888d0f6e1974042845110561852780c5650ad215ac1f58cfd00b6100c6d54ee39ed602740de81c50a5214ac75a81a316ad3ad604e81bd038a19440d18e7d04ca2b8274ec09d0c52112273fcf6d013a06f40e285671c8a38f40cf8e4109fe39fc2498b4e9cff063c7224e4b8b5e382e01a81fe9b7b13fc4144c0b8d5e046c17a82c490ff00d42d788430fa62004605822b044208b46a6808701520294079887e9a9b0b4475a8f151df22976185925690ff063c6db93631d791f7e2dd8c0a8f9b518c9f788c281b71f7c7a080db1eda3e143c2877d037a07142b38435087210dc7c78e0b03463e743b392f10f990eee43f85650ad20eec69a487f8aca15a472b47cd81b63db47c284930fbe3d042b485671a5e13fc3e647df81b63db47c284950fbd0f7e02985d707bd1f7e7ca8a5d0aca15a4361ccf909b633f206dc0db0d8610e47a043bb89b6350206dcfa30d863d0443f8e0b01b635341dd87cd88423dc21ddc3bb086a3e3a1ddc08727223d6c1da8043077615a42b384ff1f0a4bec7ac8f011c9607d416d81110066062c09b87dd0fbe1edc3e6804d014603cc03b40db81b63dc436184211e81036e6de80db1f1e29746a6816109fe4b7206dc6c301b521fe7d1887f0962392a43fcfa31eb2125c7c246c39f46500c94a8fa30b6e0f3441f889310fe1a843618e7f05da1b2273fca5d1f4621fc35085b7079a20e443186c3022639fa361ca5d0aca15a43618e5789e64cba361cfa310fe1a8498c85b7079a20fc44988430fa61b0c3648e571d3a1d2c7ce4e9d9c963e3c1648e9d030e050a74ec447085e382c7b88087072a02a272bc5670ad613fc29887491ee23e7497284330c36107c7718e0b0106097c054487f9f4616dc1e6883f112620e440c88430ad2159c7c283c125f63c0498486a30fca16dc16d887f02221b2c1c282b09a9b29743be85650ad21e2c2b3871b1d3a395c6a64e9d8aca15a42b384e11d394c662b48567263234ba982c05b2609500e25c84a125bb4b7472553ed8b8e4f0e024926ca72315a42b58edaa6bf1efc41f4f959f2a0fcc7ad53198aca159c69c877d0f161c6c26c8d3aa6133d6472548c584c62312979c5650ace2d5c69e852b1a854bc63a7818f16ae11d45b052e58ace)) (q (ReplayFast.packedGroup 6 0x44c01d8b9f07960eec41c884310c61f94240813709b6061c62786d70ab13b1600780d71b9e3ad617b8ea78336050a74fc5d10ba63a7c3fa8f6d1d4e398424a865c9d3f17442e985ed092e12c474f8e609d4f17442e985ed1eda398424c8493001e0f642218dce9d3f3d6406b4e7f9dee03ac7514e618ad215ac75c80eb1ea539462b4856b1b4a03ac6c14e3d8ba6174471cce2104561fca712c579079138862b4856b1e2203ac7534dd19eb23ae26e7c5690ad63b926a6c2f124e534ee110822d1b0531a6178811b105301140a247f38ad215ac73f427184e221823f5c0450f0a071408d8c0b004e023c1b74011801e10fc008440b82064d8a06bc00f1b9e035c21f8e5081af003c6e7882901b6003c6e7840b01ae31a2205ce1b03de35342058e550fd6036c4c585af076e1fcc4208d3b1c6a362601e83c89a77003c21c8dce8817003c6e780db0816035c69d85c71c69102e6a6840a9ad3159c2b58091083d353630786111c7a4b947124d3b81ae38d44fdc04724d9102e4fd8e1b001e373c06d840b18d310e471a440b881620a62138e3c881710f40f785af13160ee401e83c9107222343538e2b108a391427f8413011238941158221045a38bc710840b1aed1fae2b485670d421a8c7208f371c5512fe00785650ad2159c6848b371a0a341c3d087ea866b3dd427f8f8680230cd421b8df0801f003c2128010877f097c30a4011801e036c1df84bf10524b9471285a9085238d401b80d700220f22414c0db077e12fc00792e51c4a3914634861104c616a401b80d7105127ee7b68e4090531d3c95a44bf877e0a8c00792e501b639842118e89097e108473844bf8c22098c04285a9076600dc25f8e9b1eb23a0c24d9325263a20e4421883d06b2218c3e9889d181602a431a8e650a6220a24c6c5310e0f14dc69c40118c22098c0428037002112fe1d984b3118a4acc99243bf9d2a0a8e00780db097e26341518e510a0a0efc7ac8f868a0b15a42b585d30ba21c1a1dfc3bf045a370a1dfc5670ad607bc2d792e50a0a27ec1df860b083e008400a803504423b149b180f328161f443ff8e4b1a470b240a249fba5ca141401a87c9045a08846e18ec526c603cca0543bf877249f444693330d4e1a841ac8f0318163e9a151c98d001e4b9425f850501b627ec151898b1c8208847108611010a16bc0f7822b045a38bc6bb80591a46108c1df4d23877249f4446823d0d4e09dc715830b0425297604e8274877f391430880350b5e15942b387c911362974a3142a393f6263400780db077e15a42b392fb1c560a8c634c4211c690a8e4c580350b5e0ecc15183c901af035c1fa8e38854718440f78839108649f444688011ba20a8c95f49fb931a184400792e5097e141401a80db0b5e27ec0c394630fa6210c4518631045a08842fa83c908423d8a4fdc00f097e27ec4c64a5d8c6a14c429b85391a7127ee30892e50a0a036c2d7809d0f0a1df40e2827506de1084211876714ba063c4fd8f3b0c6a0e5c1c28c6894bb00d4a318ad915da1f441bf87ff257d27ee44d88a324fa20046e8837d257d263600792e501b63894972822d044236246558e9e8a0b09a412d8ee6897f1094007404f879a4fbc05440118aca159c7ad400f94ba003c0088eb51dc6013c6a6860f010e3be406d85a91e8212fc95f82c91ece14122adc4bd1e21141611692c91b9112fe52e800f00223ad47718d4d1eb2036c7418e9b0e0a12fc6be8435001e004475a8ee31a9a3c0473844bf9d3635a43be85650ad2156c3c585670ad601a4085871b092e35044fd8d351a76348c0f180d3097e14144c64a5d801e004475a8ee3009e353477c80870c1e036c2d48f710e8618d445088411e8229747b54f71801e004475a8ee3009e036c2d48ef91a9a021c3078f4114ba15942b38559030e02a43e988431ed710d46188e709e8315942b387ff0ff61f447a04a5d81b6013c11692bf045608841648f671b2e360c1688a5d1b1d3d9e085804126b205127b1cd9f19563ab26a6cef901b6013c73e8f631ece353495f4f679eb23d9c3ff88411ed610d47974f6b877212549924f6381b63de47ac8f670d4216a43a592c905d61ff444984970d953d6e421883d0fa63d0644e80a90c6a2b1e0c38ac69e03036c771800f00223ad4027860f010e3be42d485650ace100c45f92b510861d0c3e980a9030e156277cc035006e0f7e21a8e70809f013c6e180db045a3a52027cf750082013ca2c9344809f021c1db8f591f0e036c16483df05e23a5478181ef006a392c08a87f70f6e013402793451b85013e2b4856b00a2013c383cf5f01d63b121efc2c91eb23e1c06d81cb0f163c8438382f51d2a0c6c78181ef0b5e00d472581150d4e22dc3fb87b706b620640268ee7055e0c0c1ef8ec48e0f3c841648f591f0e036c7d385ab0d421c1c74a8e4b0ffa224c24b86c89dc73ad413582651d293ad621d800e9d3b18741294d4d845608846a64e7f8ba617446d5ce5b01d639da68dc6af05ea15fa618c3ff079121fe9f783c88023003c71e887f0021263661880fa90ff10d471a803701b616b41fa83c908763944043883d113a15942b3898d030e15643a1887e931b10ec7288e35006e036c2d683f50792210c3e9826b015100460078011001e38f471c80db013a15940de81c50ace16b401b80d7079210ec728898d0e86) (q (ReplayFast.packedGroup 6 0x8525cfcb9f05b20b5c87c4b9fa1aa0bbc8f0499d933a479c17790d6933b0b6416b91089317483c16c91d892f303641108f1a91f74f1416240e58ad603940e748f991f223ec2d348ad83ae07840ee89a28a8713fc6de854310cb21dc432484d932e136c4ce483b90762134614812b150d2136098812d14a520ee50b8af9025e2c9240fc37306ee2c023fac65901a620cc41887d9105622649ce80fa8cd719ac2d347f381a203e49c447eb8f5249ba3eec62b0f321a02361c0d30cb2114a1a3c03d068d14060478252897f1eac38d43e18ace4fd21dac6a3055d09c617782db1cc901de03b8f6d07c209c421a8f7e84e30f841da80770bda09c4094800f086a3812138c27100ee12f421a85ed01ae12041da83e10ad206f40e28e05033e06245a643e184e20ed403b85ed097e124c25e85250ad206f40e28501169a067c094800f07c213fc2108dfa8a03124c25e85650ad20f842958d30897f14941da80771eda002c0de81c50bda380400781290902067c03e8db102c23a3a1f0c5690ace12f42498d2e876b10e403bc6c30bda140406b8f59001e0f842d6827107f201dc6f28e011baa37dc3538115097a00f46f340778d8617b428080d71eb20f842f680d704e20fe400583b5195601dc7328e830fba12f43538115092a36fa03bc5ed0b5a00f41e488391076218c3dd8077097e08b46d88d8f0f7b12f45ec44bf8e06035c25387bd09a6066c25f47dd9afa3a0c24a8a7680ef16b403b85f90cee15942b5810908e11ef624a84a71efd1b0e2f6850101ae3d64138800f0016495c185878b0bda1df439183f90ad2159c361870b1e2e37ac25e8427087a341478a84ff1e311b0e2b285691a12505468845ef85e60b0a280c48104e20fe42b285690d8609c424083f9152d0f8613883f90a0212041f083b91b3d0f861f08f6d1e690f862808481022639c42d780390f7a17bc6f883e1001514062f6800f1be239c400585d30a011b7e35786de8c5b3b045a8461b831a3a222c4c2d305d239921f0c05925450f5ea278c10855313fc1eb82a8801709c42f683f900163ab41f084810b120ee46c143e1801e186a005c27107f201dc2f685ad0fba18b400780d71bb6396c0f78dd1076a15a425e849512f225ec1e588390f72218c00583e1111a013435086a71d961fac751462d8fba16b413883f90ad212041e5883f112618b475c84bd19f118b62b485670c591f7601e8e5a8c5b0f0497d8f6d1d463874765461b8872376a2c4c043090209c41fc877d0f1617b49d6871b0b1234022f7c03f008637c22c4c7051d95160e140836e890312bc2c18f6d0902126479a45838b0616bc0f7848104e20ed403b85690ace15ac2f78ead1e960bbc2528f3507824bec24593551de6043c010801d0b2e1a7c2ce841f1e5e08b46cf935706024bac157881d0b120a043098ed08bdf160c01c85af090204a413885690ace12e41fa8baf1d960f0497d848b26aa3c1c087801d0b2e1a7c16b85ef055e0c0410c45ef9f02207a2c1c4810b0639c425c8e9a8b0f007471145838b063db474145838902128c7384481886a1202241c84d0ffd12062408f6d095612c47cb4481895612647bf427184e20a8a1ecd2e50f0a1df40e285670ad61d9c1b7861b058a008420f43bb86ee04da1dcc161152d0a8e2b4856b1b5509c624093911cee09c42f78dce84e309c41ec85970bda16bc15183b900721ef47b684991cc10ee62b48567021e044c2488e6084e30f642cc87f507724e4413843b98ad2159c35086a31cc24bec24142719cee07bc75787f50b560f642cb859500ee17b42c183bb001e035c6e785871ad239847a783b9111a184c3078ed504e23d7a1ddce770fba3abc02c87f51cee160c40c82ef0776084c2d583d90b2a01dc1408ed50c5a01f4794462d807207bc1d984b9111a184c7a78d691b9e096c1e693a91159160e75785ab107222d42c1803905de01f479484b9079617dc36443d9a60a39dc316848307b21f761158e208cbb044c24c8da08c5b4c14757805903961e2c14f862d06360862316d3051d5e4d5c9cc8e770b0600e416b85af04ee3abc2f78dcf05023b5412d808503fe1fdc93e8819047a16141dd45ef9d5e174e02c92ae8b073abc2f6800f01ae102c6e740778ba6174403b87f30b060b4424145838b96174c2e885831ca238e41ecd30507b1160e11687f28a0b0c2c161801d1b65120e2b4856b1cfd01f6021807c87770c041858ef702220aba03bc3bb0ba2174c03b87f50e0a1e2c2f6877d0e363a7c55b43bb8f1617b43be80770e363a7c1dd43d99d5e01646d940778ba2174c03b8f6d1cc101de74f85650ad201dc1ec8c4f09b6312a1ecc0771d3e0f643f985d30ba212061168e5087b338f42e885d30b06172c2f693911d5e4d5c02c8db306023bdc3f98115055e207c3f18135001e035c6e79363017a050a09ac039026901de1ec8e9f1c7a17442e985790b06172c17b82f30fe6262c01c811300ee04d43ee8819045a39449c88eaf1dee3bfc9ab407780720584728939100863abc02c87bd00ee040c6e743d98cba0ffc74f8e3d0ba2174c2bc85830b0215942b385ed1d8a0f6424080d700221fcc17b8505007a313c6268e250bde14a441e889d0c5912062bc85830aca044c01d8b9f07960eec41c884310c61f942408483026e136c62786d726613b162b285671d8a) (ReplayFast.packedGroup 6 0x1f847f651c1a2a209648e054b7892a12b4828523ba476489c24b921aa4771254256923aa96336aca58801d091d516635c9458a96b00e47e4549b8b664bf2a0ad4151655342636d85c8972b2e545908ba30702320a560cac11a114f9ea4d93e6a9671e0c3bd876690bf217c9e35415991a0e045d64b95a82a0e341bb8b94a82b2b741ba8b10a7cf50549f34f67824a122a69ac5f10d05342669a8f671a02135468454b18f1217841e093f4a95f07940ee8a9ca95b07940ee88fca95743ec25090ee9cc33d047308a9d156613a456554a98f4e0ec2a53c7a70d01529608d8140a1470fdc85154a39cc23d0454654a18eca0bdc0d24e579cae2c641ba8ae6a6b31b5c38f4e57871a0ddc5ce46659cae19949ac8ab294774db451d934aa93750540ee81d71445525ea4b837907222c62a4bccaf06ee2d9aa38c241280d32d616382fc98ff19c463f86d328e131fe3c1877b0ec631fc3699334963b32d41bc8391163932d65b683771969522e2e186dea827277c4f6478f8f221e3c30f82552826024c0e7548993da0e5c4e954818f061deca14c5572851277e4dd89bd070a277aa3dc37d06fe2cc24ddc379072226ea9d8c651276151de0ee81d3137951ce2948b28a8e3185ca2fc64d0b4d5166093848e8a8f151c3b0533185664cc41b653b18f061dec9d843e380a60f8aa2ad45507160e444dc5455938a0e244ee4e619e82398427a84ed19f9514609d819ca89f0df46414ee782ee3b9c1b65437848e026aa09c0952825506e5958c8d070a3392650c377194150660a58306991f0de45884b2d8d5e0b0a581cb03185e323c1be8b2c919f0d6c467541583ca07640ef8a169ecf13b42708cf89a6b2a5c54c84d315412b0656084df09ea13ac69a4ac19ece2adc2688ac0a827187c12a540f8a5614d467d540d8a5e337aa01cdfb18f54fe601082c4a7eb17841f44d5383d615da070c0e102ae019a610c58b184133a66748b2d070a323a63dd4131aa505360a6814b18f54a6e1de929aa7df0dcc1c4838b163d4f9e54681d3165530862c6867496074f9c581837718414f9e1c4837316354e761c4838b16d54e6691483f7243d0236046808b039d4e4630f8250a6b313645575357944604c452f535585664d2c998c1bf063539867308d4109d63442997ccb9025a2c82496c4e709c628c2495c92d1256169a992c5d90c054c7600f83ec8d77121c35d52958b2e167433a4bd597aa2b541bb8b7e97ab0e241b98ad897930c6c18c815725d528ee0bf825091cf239c51d8bc917a9239e94a88e717894c6630b8652a6130acc1b6530583ee07ec18c52fb8f061dec3b1466f8bb217fa335c66f0cd54bc615d836ca1ff43fc24a90f2a5c30e5c56d52dd808a05021e0c4c9098a05641f643bd87820ef426252b583f60f0435c85a691cf4a545e48a3291cb239447385a6a55f45541fb914ea54713c45e2529ba4ba132a94ac4ed09ca28da937c54b0a41435626590d50989483e0498250a41b0e4457351d982f2153429051598a9e4e528a4c2b325593d8e0ad831e933b26745cf83fd0f9d3d3e7b18f4f16053d8e095812d18a13d3e0978b52933b26747b1914922d91f3e3e78f4ea2930b6c1779136904b0e9c3778825284544ce15982fc9a2b44cc68a84eb1a8944ce27a84ed19fd03960f380e4a1ab055424750b585664d2c7d3c1bf063d3e8e290851b02fa4d227b1c99d21752e7e5cf8f629f3b100c1fe91489a67136c6994f95a50605727c7c7910f1e1e2418f8361039d2f2627384f31791223e09181ce8e8b16fc2e090368baf1d1444743e38bae0f8a7c3c18302f6123a7c2c15b06393e0682b922307ee48b27bcd47b0ff53dd6092848e8f9f1f3c7eb82d7203131fe3c1877b18fd3dc61a48a8e9ed7018410c4f6789ba13a45574f63a2b242d416d91329ebf4b1418f4079808601e27adc18306e13d4e03292ea9e9f1f3c7f74f419cc2503278dc48f09992aee0098aba9e0344ec7808fde9e2b4acc4614f039e063f841f98fe29e070fec20091489e030fdc89e402d805a3f8277fc11b05853be61fe840324193bde01080c88157049424840a78156000c0534ee785e20672772c05b26852e86772838b06e62e82772cb9306fe2ec2771c1e703393b5617b81429d8b04dc00680a8876b04441da4eb9803609426d9c58f0b160c2c6d9801d058d22de35388b69b0b00d46c24a6385a6298a710c5b32569150e24d8542877f02141df4c31806e30c26b9c0371ae536fe2568e209b1717646df47f383c61fca1a3c5bb068d1c961d5872483df07bc6c54eaf85ee510a726c0331c993ab601b83cc9a9f4a6c6a74e9f8b664a320d9c3a9036539fe29593309cc313cca074c5983c2316271ec3a925c136262dd8d889c47098c7114b73807a2dca71cc1e927cd29de1d9932491730ecc53b41f383e622e2430c26d10c138967128e3912ba0ddc48f4e3986f20e444864e25929a25c41c2890e9c470214308823c9c4316dc20083ca9c3b01040a24e0180b64d126fdc70127f137de2ec85db0f29379e35782f30dc537961208ea49bb705e428f42e785c60b9c7f74dd180c60faa6e7c1bf036e067a6dfc6170b7a169a6dec54d091d36ae2f083ec9b43017c0e74d839b06138c27889ae9b0726b427389ee9ad32f646898d4309d62b325eccbd91a06139c5514bd989c613c455c4baf8696))))) (q (q (q (ReplayFast.packedGroup 6 0xd1a344c6890f2956462b1855f0112184c20a5575aafe55d4ac1558f8f62563637a871aab1700740a055898abe15742a685531a19561e1339276a57309ac95c46c197b61b0495f400390921ee442a8839081e000c1e4557b8ac6157cabd55838abe1574ac155858abe1584350847c90cb157c2b086a1093a5614432847cab0b157c2ae8749093a14eaac1c7490a755606436884aaaff158c2af860f08191d1e2b185610e8d55f643684f8aaf7021c2075579831614f2abbc40f2aeb211443a557380a20f72ab8c6a7055d55be2ab9528aadb183c20955698cb214d495055678e9616c4317427f81ba09faaa4c3ad0dee1e52957c7a72a9146fe03295688bfb17f42fd85a6a37346e48df83fd20013e76ab38f9d255d55ae52a806d13a955a62f483ecaacf3fac7f083f51fc555960398071134d558e37e84ca973f0fec5cf543f8b7250faab0c06d14311ac635a86b10f29557e37c87950d6a1332aaec49d2295556e250915eaab3177c10c55578d561aa43ca555586861e9caa7530181ba4c02aa9c6f30de2169aa2fc63f28bd50ae0f0942aaaa3378c9488410aa9f0784036942ba85603eaaa6c7ab0ec1552e37a84caaa93196c06893de808f011c9c35547827a030c0d255458b16163c1e090d5091e00741f6554387d24fd4aa0c5e50f29547ea1a951e97e7196432d8bf2aa7f17149365239893612cc91c553d8bea3b82a9dc1f705154ee69dc831eaa73162c936553788d60a6aa9ac05f07d554ce1bf838b190d547e6628373193934d63cf8d3484ff19849e3951f04fd4a4e949813297331ab42444a01940254cc5c28373173154ce1c38375183928065d38a011851542ea859224a63b166c98e5531aa5e2e0c5d1838b177154bea978c25071e3102a97c387072a3312a96c5f31dc154ae2c585950ca52dfe0e081a08d7f2dfc35f8b88aa5319443b455278372070405d8ee328a204f406f55258c32194a7afc15b1bf64a5c7a98f5eaa471b5c3b455218bfa17ec976551f9056205203bc07701b554762ee86028c0316f42ca861926061802950c7a52541546e1a1832b14e554665918c85070a3332a4bc37916d5506ea4b941aaa2f14d42938b28a9b7344c65f83911675533e2fa867e986316b46184d738b6635ca6ebc0331bad531e2dd94daa937066ca6754778c52526a9eac1db28ed4e8633093a09b7f00c46df51598e6645627c2c7011f093d4e2f48f52901f0ea44074dab8aae4f52333c6730cce0a5255bc4571b551a1e34394c6932b0d0c1a28ab6920309a489048fda5660f12426c8fd109a240247ed51711fa13844ca551789e6136447c52a394664a8c5da55158bb2544e2e08602978328cc5e284db178128d626784e7146908c61188805105d47468b591d1215541ae135826104ce41aaa88c09506c2048c0c253758bb219d2958d2b126ea12bc24a91009a6734cc69f550f99a62c942958cd08a9f4d6c2a7927890ef21dc41e4b9582162e52a86cbe717d60ddc57854f7a0d2097c886508da11a53daa85d23909464422846c25904ca4232a68d50b29a242faa85c4a1097242da5cac68f172954261a28acaa9cb3ee4a72818f045a539a5cac46b172953969b394f3031242ec10f90c89fef3fdc8d1d4e5045a087c8d14b958f061dec5ca87630dae3982a83d4af29f938f606e8e3caa0b178c10a4d339a662ad455fc4cf157d34ce2738d32aa0731bc1988a8c98e331c41988a8ea6571e949958680a9fb53f4a544b958ca22e52a7fc60f0c2246ca5cacb950f061deca7f950188d63982a7fc6d70ec553760398a8ea977099484854b985e60c7aa50cfbb044a3eb28c7c5250ecd3fee7fd914529423fb27fdd18f294208747fd518fa04e087c8c754a18452088c88d51b7a28a426412d91b680eb058403a5415a972098c1348fdaa35350548d4916b043e415aa0ad4151fda08847fd5415845a53725cacb95298e52ec7ec4b9588d61e24a6394bd02122e5421d87830ef6528272bc5e108ae19d25cad4ff15d72bac5ca84ef1cae5052a7fc789297642d41aa4fb59f6a0fd47dd54fda6a2529aa7dc499095648da87dc4b10952125c87d54f989623f2256cc35b15b153de891825f20e153d6132825920f13ebe12c8faea0a312cc24d90509fef3fdc7f4822120a553ce83a821f21094646114821f232153c62598346a9df088c88e54eba9d63eaca76c25f1fb553aea74825b1fe153a67d682211f75539e83a822720d153968b28227222d4f863ef85bb007a4f82a71c49522c553861058354a9bf16dc8b6515ba2b6089c88a54dda236089c8b553a98fbe4ea46c454d585fe529417d47c785fe0c2c17e4075805e01d43e381fea23316bc9204fd9a2323fe47f58fd9044a3f7a7fcd4d5045608747fc54d5a9aa409288cd4dd045e088c1149118a9bb4634888822722854636116821f2319536e2d985ad22d553662d785b50b76488aa6bc5e325d553561108ff2a9a7534c7e48fcf09423f5aa69d4d30972128c82854d3a06e129481754d18946458aa67c04524f1533641c88450825532e8a79113044e3f827f8d00904423fc2a64d14b216612948a954c78bb253162de8602a987050417e54c189ce32e2a5fcd0709aa2a72443c7a5110d52f636b84bea9770a2414a517ba2f6089c116910ca2f744ac10f917aa9733ebc12e8faaa3a3096c8e847e19f7a) (ReplayFast.packedGroup 6 0x1c8a8a8d4d9298e45442d4914ea7931b3c36a85a6a71b2a4c1bf8a7aa6ff0e5c649531b82aa1322978c6f50e020d4a934d1ed092e47d290dd0f5095243ba87fc4af095a442a852ca77006e4fc2848c6f509913e5e87884b124493d8e8a18705228d319e058927494630d6c633823e915309041454751a586362233ec751115219f24e5c9cb00e201cc4d249cb939601b451842a58e023d8a075c2a501d53ae602e8eb89f2b11548df4f938d62123a425d57d10953dfe34e86069eeb177c9324f7188aa0fb27abc5c70dc93d1e17482d121b13d0e23a877127e53cf629a87ea9e774dfc07b4f31865a53f231ac2610c6a49a49904f2b8f561a2cad44f198b1a16743724f09a87a4fbca3d8b0e9ddf1d3c9464615810e1852775c4b31d593b7e16483469d9b15a49e44ec7a78a0b1a75cc5df1cdb0a1c9754e5d8b7239720d4d25f06da1ce437240fd83ce068207bc0f7035203f23e2c3a702961f12726c1bf06d938c60f08ded81a64c6c3614db78dae1cd43b2843b0ec5366e39c92f09b0b162c2cb86e49723085410985951d712e3e07786b11ee92e2e402823296fb155c0d24b7b868a4b6a5bcc6d70e412dc637b872296df51646394b07822a55c2533cf95039d223e83b8259212120260fc82748f8309ac83744a58b5a537a237c495095a4292050c03503fe517405043b7868a3dc2181cacf0686339a156c2ad09a613b456142ad9a6e138455c42a783f254ea152d2970dcd093e6fd8f531f0908e61d68153111e081637b831a82bf311c0ce4139849e0b2410282571cda03641d583af02723b34758826f04da3cac7a18ded0c1e16d495f9493006a4e343ff87430e961f447a38e45015238c40c3838505ee0bd458383031e1104e673680d902720d6c777815f1e8e3bac763415f82720d6c777815f1cda00d41d683ab28fe3cc412780d9114a1ffc3f18e4d16f504e61278e6d07560eb409c8eef28fe057c798803504720bc477582a71c623d1c3ff87e31c9908e67368ec701b104e673680d91d8e08e4127820504ae39b41d782a511360a9c01a802f1bda04e46cd827302060bdc7a1829b1e8e184433b9566854f093c164820504ae39b41d681ff114a52341ce8f46854b093c164820504ae39b440c82a50af616140ff8005056108e612782c9040a095c73680d90fee49f440c821d1e120a942c282b1055a00341018238854b206493e824f0592081412b9333047e04e400682f71b6e0ac2127ce6d01b20eac1d683af049e0a941688808854b093c73682a71bda00d416882a4854f0814136949c854b093c10282571cda0eac1d7835b1d9a3ac4137826d1e563d0c6f6860f0b6a4afca49938d0ffe0e143e0424f840a095c73683ab075a3bbca29947f02be4fec1608f31006a38c434f84a505de51b4a1f42059cda0eb45338edf040a0a94718824f1dde514c1778b7916f9093e06c83ad05ae093c1018b7c854b39b476f820514ce03641d583ad27f63bbc127820316fa0b641668f471d5e3c22127c3ad075e2dbc1508b70840b299c2378eef040a37b4a1d949c840b0eb41028b8d075e0b245338e6d07560a94766946f049e3d0c30585b506f24e32152c46f1dde0d6c533420588de3bbc1648a67054e0a9473683ab075e0d6c766933728de50ec1278f2b1e8637b430583b70b6a4afc01a938d0fee20041bc820516e911be73680d908de2dee71882f11d8d11be1648b79075a0eaca3f8f310226057c73680d903921e341d7822105260a5423784c91e7a1a4c24c8b9117162e3a5bcc3ad075651fc798811302be39b406c81c90f1a0ebc110820305260a5423784c91e7a1a4c24c8b7b16f22e2e7a184db1b09299e5c580d907560ebc76f8a6697170eb41d58b8b1dbf39b413382591e8651bc7664ebd852a11b41494e8988aa3b92722c033031202a2702c3ab075a0bc415f4db78d463d1a181c3031ddd218687f84af0932486a240d45f0ec5102e9eb946280fb089c03b400b9d12002c79d84391c09002e702807d0b7612046db840b1c8a19dc00588bf107a087c44e8ebd0d263e4c7c486311dbe182c430400b807a01f40054e45890236dc20585bb007a01f445f88430016087c11488011d7a3c643ef85df25d20bac7cb4481807a01f40058e050aca15ac08284809c0b381401a807d00161a742b58e451b6e159423c4efda7e222fa722ce451f2e16e4702803500fa002c10f8ebd0bbe3bf479d840b117e210c40082eb0fbd3bf62e092649c8b381401a807d0016087c1148ebd1e32177c34e92e89503042c14b44818d3a11c2205c5690ad6100c1fb80db03023d5a03ec26504ce381421f8f928017036c11682211b6e01dc0058f971502102c24082ef287e17dc9f0807d1e75102e722800f08163812540c6a30d423bf45408f7ea7e714bc9f955b78dea1312adac3af0ce21e52ad9c1e70176068a0c0c5dd07d105f60c0817cab6321dc29e412b8256313a20ec7370b4e107429055ad83064e7c24695acab5f060cad6c73f06d905f60be802697f72fec1468bbeab57121c37c83c0ab5354843ca55a7808249e29cfc183273d1cee2af855d1a711cde39b873b0b4d569600c8025028149d600a9274ab47176c37c85a6ab43158c2ae8d1eab3f0a047a9559d851a3d4a001c5630abe000aacdd57b2b33062c42b959790f214f2acac0372af621441e4559385d6)) (q (ReplayFast.packedGroup 6 0x3543e288ec91ff1a9c63188b691d725241c8890a91d314b448a48e5817e573a470c1fb03ee07e41b583690f023e9a46dc62914b91376a33891e854f20ac9d0401f854e007c483960512ae25ac1ba837906ee24d44cf897312310a9e48384dd01c60a34153960511b624a44a6960d06f62e544a148db91b60dd41c7838712ba2e544a048db924a0de41b98939172a248a469c1f703f2553ca75825f22f5137626e88d3120e58142d285930b42166c46d88ff11d60a3c1ba88e491b713c42738974909b16940fd85930b4207dc2cd82a511b60d2c42648db83f607dc15285a50b2616842cd92631099137646989072c0a25bc14784dd2c1a07dc0fc89070cd20a2c0e386971242155c98e895f27b2132caf148d392c619dc14e890712420794b0281fb03ee07e447088db018e25cc13a86290876234c92a925106860cac9dc88e891c3581446a88d712e60de4470496391da139c4b1497383ee07e42ab9481018e4f8a471c0d32855237e29a896291bb24641bb895691b71e9446d83771226034c49d88e291b71e944a880d3127623aa46ac8d911ae0ddc46a48d391a6236c4b089710cb24cac299896291b753f41bc86591309234e4a8894d01971964a7e407b86f2249200fc46b120e11a4490801f003201ec95580cb11ba237c46d88d311b21964479c5f511df07741a18de08197164c2cd8603124223bc49081f71fb20c8406588ed11fe54f447940cb864224840ed89730196034c153898312c219542fa8de092e7076c2a9897d12c225bc32c897327bd25f62a9893b12e71e5ca1248ef92e625f44af88ef01a65552404c46905391376b0283711252243c1c0894c86e30dc4482837712490dc61ba838d121901ee4838469124201ec3d98907124211a403d829d0b26166c3018371087610f440443718aee06e41b8960f054e1e249f8834d297a389203dc1fb03ee01ec152960080f7164c2cd86030032007c03d81f71fb20c844bf84dd130e13a44cb44dd89ba13444c7552d83c252a24bfc97311b625f44af952d12fd583e0fd81f703f206dc0dc93b8ac03164c2cd86030032007c03d81f706aa3f621b8c1fb03f206d40dc960106e15836494897107062532b05c55324a158261a285f31bc158160fd81f906d20dac0e096018f060a9aafcc0190b2649b2aa7c1f729d3539ca748faa927f41f4837821f1f6124f60e3828a92770d0caa7492181de19cc1534907920e248449e8375071e24ecafc893e920f5804483893d2c0a24fcafc83771275581649e96052c035804b03c0c70c922022b02c391120d580e0638e38ac0324f4b00893f07220de4483893b03f607e4a33560183f20a6c05f95ff8ca209d2afec0c704e957ee0ed806d02d157460c195d0abf307ec0fc936cabef19b414555f58be657ca795c3bd1e5557ce0f295f18cb23782af7c281052957b6530862b14c94adea418105254a015c02a92b6abd7344c59d85311a1957a63c4877b0e35579e37985ea96ff06e45bf55e598761fac61255e389c6135c4c348cf84b2233aaf0c5370fd51cf61de87390e7a17f2aefc8d72bbb01c44a755db80623882aecc4ad092e485aaebc4a9094e124c90e55d58a5e14e429a8d5eaba70e1461955d183f607e439f8370ab9f075c0ea88d8ab9b57341c5838916ad573662a839115fd37863d38de0ab9720d4a5455c98b6e0f2aae3c3fd23d553de80e83f5204947de1fb840323ed53d6235829ca82b1174238534f8d3a3f623f0d4150fc149a63c18764a38b100c8e251fd83ce02f499c49998dee0c724c8c735269d26263c0876493030774a54497ba9ea53da197c32f25b525de818903907ea414a47bc33d0692276a478c0c70349168e3d985768b3f126490b4599892643b22c8d269095a12548fe42b18d4e0ac21dec8f10b320ef42c845998b32168c47b45998b32167c4cc459989da1662481c79d285523e63d3868291e3571c26a84df12ed167e478859f11ed23c61de859f0b4725dc27a89908b3f0ef42cf84ed09d626022cfc3bd1206166627488f08b2326242d185910b3e166447c84eb12f5571e47b84d111e1571613293e0847f021c12d8613047d570e0e28794ab831a5c14e52638dee0c62158c11506b60ac49319320a8cf05dc1b444858ac2157c24253efa8ce4fba726c2b306320c5c3c08e4c917f16cc45f52c3a5860f2aadfc7810eee1c7a9acc7ab26b156f60ee8343295153360448613299956ee3c0876281f3078c07c8570ab73196c99552f98f3e034c32c85f325f153ce1898218a9cf539c11694f2ab5346a43a78ff6a7c749441454faf9f5e3eaa8e7c06d1f710ef637a83bc8ed7473c3b59166a39f096413391cea4130ff490453a7a7c64e9c954528181de4a02abec2b3040955c635a8488a8cf0e4478453ef9e124fbca33553b86920d1454954df86964522a6cc733091d3d1ea6c82eb1e8d5366a6c90bf05aa42baa6cc2d305da44e2a63ca2b09e22e0a3aec7950a2e3e4a3abc75d0eae1e52a4ed49d09ea13bc52f549d987613cc52a54978db21c82a1bc2b306ad05fe0bf9436812f025c20f54938c2e18643ca548d8b861ab4372546d8c9e19042d354699e9e28940988a60a8bb0bdc1ab4ce98f561c8a659c6d90b912c6e674945d16360e44659545d86ee525aa29c58d28d150fe2738d50a87b055484853f38d5a123a9f8c7890ef6) (q (ReplayFast.packedGroup 6 0x1ee13c81f9000e57fc0fd81f9000e4db446e80f5052a09e400f809d05220ddc1c489591282196c05f88d504e601ec3f9832f0a4a548c4ad4291821207ec0fc800726da24341b98909003e03d448d865b04f2237404e829511aa09cc03d87f3065e1494a91891c81eb0a5413c81fb03f2001c9b68647052209d446a809d01ea237400f888910661f6462c40f584f207e4003864704ea19dc14a825701ea07ec9b68743003e07dc4b5890f129a0d6c1be8203230a443c319889b1146211440087df22fe10b42219181230614ac2e7429583f607e4003936d052a2524487894d06fa21344a1429583f2001c0fd936d052a24344858373109a242214ac1f9000e07ec9b683770712251c426894084f30a5413c41d983b24c3214ac0f503f607e4003936d003e08dc486838d129903d61b880f512d60a54003801f03f20a4432388d904ea02749d3846112c103d61b880f503f607e4003936d003e0ddc48c84310522191c46a8275013a4e9c230891288630dc414ac295000d0dc6218827983f607e4003936d06e224a207ac43103f607e4003936d124a255c0fd81f9000e4db426e894d003e09dc14d81fb03f2001c9b6801f11ae034448681d90c8e09d404e850904f2080c4a3850b10661f64aee80f48a1707ec0fb92db16f60c84931895a8a13007c46b80d1102a1f64aef80f489bb001c14882958ca20a52218c1fb03f2001c9b6825708620dc44a644318702095c0fd81f9000e4db41b8890e82d707e4a5d912c800f05ac003825703f607e41c783992c1a519c487416b800e07ec0fc897106ea0e3426e895c80f720c444c88330fb2007c0fc94a711b63162003c00700f6061c712407b8a1601ec4b88939123e0a440b5850703222684314899b133e264c0f2801f0cb6149c995407b8a16001c712807b0a0e0644148816b0c5214244b584310cbe007cadc896e8a130de44aa89570a52142232fd4ad12d6077c4764295803e09dc0b582948a17001c00f82770526142c14d407b80f624a231ac10904e9142eb038e248a13079400f95b912b1141e0bc854d2b6510c600f82770a4a14a44b381792c0e50cc14d423f803e09dc14a419188d2007c13b953682d7007c13b81f901ab09d405f829a800f007c0fd81f92ba20dac1b488e10e4e05ac0bb80d512e2252c4cd891f0656075c1018007032208fc2844191803e21c44398813106a4c0496d94a9130a267c23289a0800f007c06a88e11296080c4b881fb03f20da40bb891f2ba2266c49c835903ee10240038275071208fc2188191222e141c93e889b1d3e110c889419188620d640c885b5085f184c31a423f803e09dc295899f011311ac234829a800f035449c88e1129607ec0fc836902ee247c1398409003e080c4b881f70712001c8869079031e10bc8bc87d108821ffc3ef9172800f03544b881fb03f20da40bb891f0712251449c835911c2252c1398409003e080c19581f72642184c044880d0fa2001c11f842f20f641f48448a6305ee417a217c42f127108fe0fb9069222244740c482f72159001e1ac932124fa1fdc405881d101a1f4406a81fb127223844a582730812007c10181f7047e443c83480070e5108fe0fd81f7114a001c01a907a81ab07ec0fc836902ee238400f88eb040603544878905065608fc285827303f607e41b48177121e0e2c48495d10cfa10f40fd81f703f2460c8bc9117231610c430880890e96298c8d382f7218d142e1c5801f120a080c13984272ba20d642d281fb004a07dc0fc919d222a45d48c085b50c2223fc247919a847f07ec0fc836902ee238447580d5121e0cac00f95d1120a080c0b5836b0e4e0d6413a8425121e0e2c48481fb03ee07e411f906920f641e484087c520fa184c044880b24fa298c40e87f720be0bdc8448007114908fe487838b003e245c0fd81f703f208fc28380350fda45d48c08085266615ec32f88b70142142c466881710e51fb601a81f703f24c84043867d22f211048b988230fbd19f647489168a0f07dc0fc910d2642445211fc917120a07dc40687d1047e110428388e9222d141e2178904847f20343e8823f085f00d4394423f83ee07e48869113006e518a06ac01f03f607e41b4817711c223ac101836b0e4e57441ac81f707220e5c49489670a6203542838275047e10bc33e910d222a41a4990880d08821f4488980370e5119f61cb81f70cfa1f1493e87f70fbe110483f467d872224a41cb801f006a1924394896f0fa2196c3cc87ff1c96397433e47c583ee07e483c932121011ca600f827703ee07e4324829b01e6502c052808722e908fe0fc8391125209d4ae889670a620e5c00f81fb06d205dc47088eb04060d640fb9179222e420c04280350f8a1fdc3ff927d0fa208fc99987290cbe21c440988cd01491f160fb91170fbe10dc8c94507925209cc218c35903ee07e488d917d234a10c48ce932124fa1fdc22187df232d0356ae8839112ce14c4494839711c207ec0fc836902ee23ac31482750322239406a4191aba20d642d281fb004a07dc0fc910d22e245e42da844322e600f445b848f22ed035649481f90c5209d40fb80d5087a445a06ac611125207e43148275013a0d640fd81f70b6a03548c1844322fe1f7c3fb927d264210c48c040d5aba2259c2af81fb03f20da40b5836b0e4e0d6400f88ff0a0e21cc3f6819114c6) (ReplayFast.packedGroup 6 0x237a1a7c92905920b5416982d11d3639ac06b85bf0e2e0d3c9b58e5a869f0a7c3c581cb04020c7c38b834e81af004400580d7001e3a9c6ea492b802210d4005492992523db4495892f05ba0a8a497c56b044a088c10e80db1d0635f425e8ee51ced24ae19b833d0ad22a22151ce83097a0a8a3e6c2630f9924a616e82e11d350aa642288630551249612e881a9247248c17482dd1c5d248e73582df1c3524762b4856b0bba0fc248dc32718dd1a5619e83371509186e1fd83f31b3d162668981a11545159e2c28e2088f30a04136829688eb0fe42b4856b1e52101476d8d9e85af12f496642718ace15a41388f3705ae3902215c4bd1a0d0f662b4856b03010cd6365858524ed07d634a8b408343136c2788d0a8023247c0fa8479085611d436b83350d9e01dc06d8f6d034214942b382211e3e00442c4861b07b2246c5a7443380ee10cc06d44ff8e2e247a23cc4ff0d3a15942b5847889ff07d423a81a1123e1b5c0a1891d09fd2486009958a923f15942b48c7a923b15942b48c7b0e2e1d8471781671aed1d860b081631b2d13fe21581a11d1d13665a88b4d09b22d52219c2011a76089c6be442b8f0a11d43be85250ece07d47b6842b094e247a215c437093e126c21584750ca206842b38f2f09fe39c4219843f1be110ce132818f15c910ae23a865103ea06843c281c525ca10cc215836f1da238d46f88c0b04be063c56c8ef283eb1df43c2852508ea07d43b044758342247423a92f2923b15942b395d5123a149c2968b66923b159c2b295d516c214cc5ae41f5923a24944908f59124612dc0fa49239caa12d44914925893a126c491c4371e9524867c584b3123f10dc79a491d834214943c2877d08ea1d949794475834215942b384751d6e2d4223ac5650ace263219ac1a10aca159c6278c4d0a562bfa0face55093a12cc72081f51c6906f638f8c7a834314940de81c50ace068c063891d03420cd423a8bcb0a522f0a23ac5330a4e2f4219ac91d0342353c267891d0342353c19a852925e90cd62b38d3d071e33420d0c1c50a4a06f40d180c703420cd42b285690ace2f345e7847517890cd648e81a1123e0e3c19a852d12410cd62b2856719bd068648e8525037a07140d08f590346031c2b28923084e10fc19a874f17ae099c74149238aca159c5e78d5f071e337a490c565038a14940de81a3018e2f141c78cd2923f15942b485671aaa357c23a8d42923b14940de81c503461e143be92c6923739f427f8e8285af3e2c1778e8284e309c472a8e1b05b238aa138c2711e0e0b5c74d4919891e1ab43978764922f154ca1649158ce615ac1d78b8e8a1325e42844695991e2c82344ce91142a0de450b46438d2a1a2231dc63b0c861682489c567172a1b5c3d587330ec21e54487c63d0c96205a486c6d90da21682485cf531bf5242608d82f50289241ea668d88920b3a9416348d591aa055426348ff8dea1c7a47cd24721dd23b638b93e491d7196c6f040fd8a9a05e407e48e98b7e1b92472cc391876133c61b48e18b7a194a46fcbc1146a28dc26a8bcc91bb018c6d0418383061cfc98442518132189412848db88c6118414e48d984024d4c2ef807681db03b401348d78ace152c0a4924b0f2923562628dfb0df20b0a469d337051e3ac2466c59b0bbe177403380269193076c037931f1a6922de02493ca9147177c30145e18bc255021dec3bd279122261de946c90e70ef4a2f4871877a31fa240c3bd090110761de841c8e6f0ef439b484d877a568a0bec3bd02f9057e1de815e904b0ef46234823877a549a40ec3bd2a41205e1de955290170ef49d145fd877a17f23f9c3bd18a519ae1de866a8fdb0ef46c540df877a037a3e2c3bd283d1cb61de92d68e530ef499a40af877a02ba331c3bd0cc51a061de88c88cfb0ef4983465f877a4bb2304c3bd2511173e1de925a8b4f0ef492e4027877a009a2d0c3bd0b4d00962c292868033009400c81448b27439411090b08a8745ec7f88fda8a170a941aa43c7806e0f1a284c0d91d16089473345038386570a26ec3452be9129625495d88863196c47c442d8b2e56aa1b8c1e1255d05ae0b58ff8865f0d2cabe43058e6649ba14ac0351cb90a4e2db8eea852316ec252427982363812073c3bd04ee007c07342378ac220920b5c229231903d625894fa80f70dcca3d402382e65142003c279052205ac0fd81f9000e4db4492807b01ea155ca19817912661cb423589350f4a157405e9255003e196c1d485a5004a164c01185a10b36118c497931d083e24ac06e82370c521a0430488b10dd220ac1ea8f1b126108de03d80070aae164c00c926d089105ae149801f046e03d403d81f703f202f4835897b02d6109421b908d052a0994085821f1f5d0a5603d80070aae50cc0bc81870e8616940fd802503f2447c89291290a86123c8934293803e0a4432d80f500f607ec0fc800726da0ea40fb80bd08d6155ca19906b12f6255c0bc84630aba1e944aa8951129e1a0406e88b1114e20ac44193c707aa4aa44a9825904be0a948369073128e140c1828608852303d4084827901ea164c2cd810b08da24dc30188d284f301ec07a80bb000e07e4aff40f581ea007c13b82932c0e01ea0c8c7af277503d600f8277053501ee0c8807b121e07ec0fc800726da09e44b580f512de007c3288275013a02fc46a88df0fe5)))) (q (q (ReplayFast.packedGroup 6 0x2ada5e5cb9526312f0e4958653172a2b625e0c5a71ba12e3e7c08ef9206a0fd481e4b7ba3722dec8e2900296f70fd41fb900896ab33f4a078b34969f1cd455b4ae58bce53ca56cca5d0ca52ade36b8a678f561d8a51aca67146a2c82533c38f071a2d02531cb3d071a330252ec8170b0528d61cc8cc49377197410d49a19c221c842e18816933f046c013499b820e03fc0e7499799160b040a98984932752744ed498f8e6e146a4c6c0330fc61f447624987823e05724c2c999063a176c2ff46058e2e18141ab83550bb652e24c1c7870a4125fe2da85b9221525f601a8de292f7560427b497990da13da4bac78d0efe1c7a4b9c6f5078125c64b884df09ae288c5668391151925c64b8897307222b0c0d08d5492e72a242788cda92e3287c2788b5892df0d8413a496b8f0a0b0a4b3cbef199238f4637496389be35524b0c68d2649257e310841e8a331464281495d84620ec21b3c36704a9256e39981848e7b0eac39e84428023021c008495982fa106c04d49578a6e14a459c495582f6009a42fc85f276d254e752945892a31a444a7c5bd2a392536260850f0a22252e221800b156d25263d785510aed251e39480e781ce0a2a128c28104a10ed6030805d039d0b6e16d83b4928b00840a249438326073a4a0c4cb2a964e0a49cc9391282440425990ec9283126c24e90f4927352ac8824937812a073a49ac0d30cb24f7a499c5bd0d025492354c5c3040e3c6435486ab0c86194a46ec8dd02ce058485848dd9fbe058c7e0400b801623722f0c00b0bc1190e00586429263002c95b492f80163caa495c00b29251d76005875c9253002c7c9475780161d5a48fc00b14cd24760058ec691f7002cada4239801608e2476c00b1ecd2346005955e917b002c47d408d80160232358c00b0d611f9600595568f7b002caa14601801618023cac00b2a911e2e0058df68e4b002c392478580164f123bec00b28111cb6005872c824b002c09246c980164fa233ec00b25bd199600588d08cbb002c9a9460980164c0a2c1c00b0cf9052600581488aff002c96a4569801618222b2c00b251d156e005928289ff002c942444380161e520e7c00b039d02ae00586b1015510ce54684cf15110f7e40b871e87b3002c0c9928e869f002c46e83ec800b003400280a484ff002c0fb87530eb218f49a985a0838b1eccac641bd806a00cc858400ba61e002a06dc20304fd035ea3c8e4a80fb062403bc2650141004695f803528f1003e2cb858f0c05002e1ec834f00ee0c843be85650ad21e2c0de800b007a0f6403b821d1ca201f40078f6d1b621254a1088391086218c3f287bd0cba363c6bb82f511d9002e03b83210022002c3c285650ad207143c58d7d02ce035c70d891d01b631ec27f935905ea0db4151849507bd0a8e5438ab906f229fa06dc077064215fa06bcd7d00ee059c19085690b063a0c24c822305462aba03bc0db07b201dc6e4891f0e2e10ca03bc0771aee12c42ad807d9256035a03bcd7d0b721af40078f591b621a8424b86650d9222f440084431b3e01dc03e44439afa003c008800b088611046b892bf1b8501f66be8d9f007a01f2332c5650ad2199203bc3c307e601da491c28104e924767418f591c3523b600785650ad2313c62584db09fd0f661ec855b0aca15a446cd4bf1007133c2738a988ec31964950461b9976136c542455b8aca15a4223ccfd19f2136c54b43d98022002c1fd843500ed036e3be85650ad21e2c6cb80db18f60fec39183d91e21036e2238d971cd615a42bf87611eda036c54c8f1707b2156a2c1c77d0aca15a43c58f6d0379111e2238e2e81b708b406d44479eb23c5c735892b1e1a125406b800f0022002c9f095c504ce37ac2238f208aff1df42b285690f1606f22b5c651053913fe00785650ad2296452f8475899e296a1a7c011001610d46cf427193ce26ec4fc41cb8b2e1b8a06bc61b00ed01f60078d9f115e372203bc07701b60f646d284011e5101de1ff8474801f160c03e807701b608842c1800f069e399435782c900fa035c13880770022002c2bf892b1d0612642b4856b1db63a0c73b8e951ce20fcc16b85b300764b0a03ec58309fe072a007c58303960d3c1648011001601f46be8d8f05d21abc6bb811b28b635c4476800e80fb200c06d807d0b05200e2c181cb069e1c5c2df88031bce3992401c583043e16fc0e58717069e379c9b58ea28b070d3c16488031d363c1c1748e55023638746e488031d3623641748e55069e3c1c0e582c90f0a071410f85831d952366174834f1e0e395408d82c90022002c007945b1c29200e1a782c90022002c17582ed1cca386c08d8803001e516c6ea480390060bac4958e7109420bb470d834f1cca072c49188390f72247472d8e0d00262362491c5b7069e39941648011001615ac6df8d7d00823b9442c8e7703360fcc6ea80370795247617582ed100624ac70d88d90026010448e8e771e060b5a2c1c30b2682160c9fd48d985d60bb470d834f1cca046c691480384e23a0c1758f8a84e311cc7b68f5904e1072e49481cb1e4a0bac73547938042094a0e5c929069e3bb40e5878b0f2601dc100831d24ae248a3c9c9230b7e24a41a78eed0d5e07ec164801100161e4c3c281cb0efa15942b481c50f16495c08d8c0b1a360c74a2d836f1e4239ac40186e511b237ac13483bd0492) (ReplayFast.packedGroup 6 0x446e2ca858d0c05445e219951b06860cac2678a70957f445c55f8ac8a22f1354a1f51158a6a14cc5a0511382ee1982888c7810eee1c6a886d10d1d6126360c4898ca21b56bc7c651018a6e2872362c69f0d8943de83c8c6d06622a1a641c39119053db63d58f6c96af2c545ab837916492d365a88b4d09b62872877c58f0ca53b6e3c08edaa1db4c4432e50d785d20b4486b50e18f3a238a863c2eb275142b60db819c8e7b1ec439e427f8c9609fa03ec2e900f93cc639794d897ab0774798415f800e057a57bcaf717a92bb672a8aec95ef0e1c57b4bcb88da2f2a5e0d31d178124962da8924920b1abc4824871800e21c23e6c7a7267d1ce601b87cc85771ce415d45ef8d5e17ba851c03d284118ee003863aa137001c2d0465d8402197277ec0311df906a60bb81a89e63196c7984f5f8e023d7a300c6170c011fce0fd87f28f8b4c143e25099a55a083495a508d85d20bac8744e1d894e387262ccc592435422684490db093247b25f4c00717d138762568e1ca113125425790e0a107420c844838b07222c0274dc2eb05aa44d2671cc8f151a0cf4616480389c6200a647c3370686297a25ac34314a90c6e18d93050b9d0c5e64781f7062d127e24f84b524390d2674d83430692338a844cc2d072e2caa841cb6719ca0e2462d508199b20e5c59246b98d723e1c962480ba60a202a317d2b30c5d304e1fd91ea94e71ac4264491b9236304c52f832314e5304e1968339182541fe09181ce983f0d0c3448c1e85770aec1b5507b9bc64f5c95e507986860cac5374ff1800e037a60fc3431fe22a0a40fd079103e30b41be8c8c903f207c1c48c1ea0f32cac40f8b18a0e70ae41b4506d985a413e62d8379183d40f66a18ca506f2334a805cc9909d63292804ca8d09be336a801ca2309be2d627fcd5d31831396e03d937e9c57169c2644c9d86ee32725f4c6631c5520762718a868f37207472d4661812a095211bccbb17d231ac65b879b0cc208da6a7d3171a9e4dcc49c492995f630941c88c40824b04944944ff186ee39927f2d1bf0bba3e141f44fb58d5e2f22691cd2308853ebe40e860895ab2e2456a8b808d7f2e8435f4a2d945a28ba576caed25c22ec27d4cadd17720e445d14fa78f5a1d9a7c0cf8117593db640b8df10ea6110a05bc6ad05f902b605680b7004d37267b68a2e970f05e46e44a37a98e2e1a496d2a3125a28dc2758bb69f270e145c94f8b866e0d144ed491186ee244256ac39115a928b651e837914593e069068bd6973b0de45ce4f79827604f40134f6d947a0e445064dc98386140c0bb8dc895db0e2c1c48aec9ccf139c5d34d9381b2364c111821d1af123f62d988fd0c61364e06c8d93043e399a7b3d2ff2035035e01a80d69eb73de40ff4f598402085432ec0d90cb93d3e6e88f53284e0fa27a5c073145d3cd63d8868d0e221cf2485c90b0549397672e8a85068a2a82797d189044e406a4c1c1c313053cae72a8af9071e2c12794c38115f13c96a75917b04be539a790c2fd091a4ac257bc375071a2bda78fc36f02f625ac1b54f1b82ba073a78bc53716693c4681191ff045a4502786ce7f072234f244bc5ad112e17e2783d2d10ab12ac65588ab30a522ae20a0c55b0281234646895630b413be68da909704b6450a779c8f71de60cdc19f8a909de73bcc4ed404380861dd2779c349068a294a776c007077a1d8a775ceeb1fd9255e7fb95eb12ae503c5a04b618a4e2d82775c25920153b6e18e9437063d3b4613382611fb53b36164833a9d97173c1aa4ec7a2b63f92447c88f04be09948964ec58b16165c36e4eb7a06a416c250904e9d4f0d241a18b2e9cbb0d241a18cc2963f397458f8b0f07062cc2751c62308853a6ea848a8c9d2b3ec47ef8269204d3a4613290989cfb1ec438d878d1cf93a3e83591d09d0708bc11491d120ea098c8954e7d8f621c6cac787810f7939de15291bf1bf539c663d9403237e0a92480d1b71ce2098c4804e71a0de09748454e6ba352099c13594e71f552c7e1ba838f163d39963448a289cbb0e341cc83811925019e03388249cb71eb43b14e55870e0e4c1ca8b309ca32a8c720ca851c7b0e4450c498b88020fec4c54c8f8dfe0c6a631cc8f18c538d6024953e8c3318643a04e2f8dfe0c7a260c4c1088538ae31385a09c4b02541294e218b6e16eca3b916e9c3b31648824e1b89d6313a70ac7890ef61c7a702c5dd2ac534d61d584430aff15fc69a4df7a3e6409c1fb91f89be3205c38d4deb8a6e51ca10dd3790e3a1bdc10d4dd58e7e3d6a6e4c92b0e81370e2e194530ca536c6325863d0dfd057600d815c9b4b1ac49a44da19e9e51a455a4d9f80160fba6cbc3b50425363e0f3819e9b173e8c2444d7d8dfe110a6aacd551f6a100c8514d778f561e526b8c65d0431355684d909f07fa3eca46ac1a711a912d625a89389a9f24e425c9316923730b448d8a8c9a77186469ac7390b41348e76686fd0b4110ce2198d1b950e333c26d8cd29a1727044f48391140510ce21984e709aa336a66fc16702c63f52647d32d02c63ea235dc7370d7531fe092934898c74cb47d84c59895e12c4255922098a717841f64c47988e43c47e983f721ed311e623840307ea3f2a623cfc907fa43aa37fc6ff0df6168261cc70f0e2a110a0aec02102b92f463c283408c37186c65f4bcf87322a4a5e6c0070cbe)) (q (ReplayFast.packedGroup 6 0x181a534c29d14d23af2606d057045245aa534c101051525e641f870512f1058e0b18e608f83099c3e046c782120a720b1c1550d8e1c8436b8163181923de90188dda04e194e116914482c723dc0b1862b14d1058e47b86c7264e1c840aa8163187e3f6417a838f070657bc1b58c8c82c7525c39086d708ee194c67c88dd02c6237439086d7292e11dc60a825b087e318a67cc2f525160e0c805416382ce058c1158fd299bf04244474c3f99be505a47bc1550d8e1c8436b8d688d8f1b1c47b8c0d959a0e3c54649398d8e24e2527c5c111463fea49cd11b11c123de3638155149e0d0c198893911ed293e3638d6922362384534862b149d29a668784eb1a7d293e8138073071e32fa49ccce518de4ab41598383191923de1a184328d9b134455946c782aa4d6437986030b7a320227fc6cd0afa1b1a07fc0ff09fd23a65ab820691cb0a149c8461b94d2186c529832b149d186e1a1833118191246860821f1f8d10ae8c89146876b3a0c3f0433d876a4e5a150c6e71ed6552a0fec7130e1a23a20aac92d1cc20cf40aa842b0a4a0a8494781fd14be1fac52942a189e201cc2758fdf03fa313a0aac1550542124447242a182aa10ac92e82a109231bd467c871e854314943f5861a82ab10ac0aa93f1264e3f6447b849111ba0a8247bcfd91b26050c0ca8199076a45fca97433f91ee2a8419f8a54885710ac73045fba52e1b9c26284c70bce3daa215c92d1c3610ac248c1fd248d10ae21585fb1fb2386c19e8c3f05430a843d58a85071e2a8a150ca5512724c9c9f887230fca1e546b8865d0dea29ac10a86e7003a2a64140913d165a12f4897913f054212446ea8a7c987f386c61f8c3b24bb0e1c65f4c3f8856386c26d84e7187e33e63d5952e987f1c8c37a8cf88857386c19e85fb02ab1a7438687130b7e4c9400786030bba364c92e878b04ce055454e8a9f0c562a8c3998a9721aa200a0aac5dd227a23740aa8c3f250e10ac89f41558bba1c3438985bf1c0a56dc0aa94470dca1d748ac8142a50f139c26d8cf89c37386c4964fe588020fcc80e4e1b867a386c9f893271fca11b43d88795250e07f40b595650dce40941fc901c9fcb0cf470d928703fa3f942fa902500e6234452f4fe598ae13c45304e1b9c3607f47f28fde91d3160c3f288e8a5470ebc75e52a189ae13c452d433d896a0cf470d525d9b2616fc389870d264a180c22185df1a663fea70dc8d11c36297a468c4e324b90cf619b833d151a138c4685295849e084c7a9821502b2558a947cfdf1fca4a1e7ef840522853f9634e8fe4a48f30ec52a84e7186d483e8118749204d3f9620083fb227644f44bac5c12a3918ee071920e8bf739844ba8fe5248e4a1c14e87210f6217ec38f86f10dea18ec944956511c94a267ef8267204d4a1eadf9129072a35a2942c12306dd3f964ba8fe50f620a727f2ce152b7e1c7c3ca86f5076d25d64ba8993250a239a4bac10912ea24b2515ca2b00e62e0a4bac97508da1c8488d95bf2252238444795ef127e09ac7fd4975821246042368721223656fc89488e1111e25d4af78ffb04d657b413381671f5525d6390924d230256fc894846d2236003c4ba8fe50b82194c447937b021a462499c8e549fcb4604231924d096a11b4390800f12ea0404086811f05863f940fe8f02a313047c1625181a3024622942c387294549be7ef82651f61491e4e58fdf20520bac51b50b5abde42d2906cb1b241a17cc5974c9196a2334c1bb8ca496c357542998b60965f2cbc648838519d54206ae69081185147469378cc5072e2c8279ed41b09ce39943448f3d152523e637b91d08b3f0e2c6a14599a48e167c25585988b3f491c2cf88f8a2631c543f291309c3b387462c51c5894e12a48e251d18e524742941c28520d543be144831e96af1674877439f873e2d5ca438cd8a4df0e2c1c48b40a36f46dc1f7525d89e2296292dccfd0fd632e290ecc8d06fe339290dd4352a3e310259accb91a060e4459a520d963617cc58e407b80f64fbc643439f873e2d5a8ffd4d1299147e66509518a3d71944322829c911f41ac4474ca1872232828e8d18b0b0544c63a08c3897af2f5c17582d123b92f5e8a982d522612e768e89152945b28b42738bd7173a2eb284ec4972139474624b914aa38b4664912822122a546e6219838f1a6f350c97a8d36965f2c7459751b7a62217828dac7590ea635f2697cd370a5234ba856c1bf2159312e6258c4f09b629628d3c2e90fbd41fe3c6877f0e35047e08f907e9a9f156c0a249398f1a1dfc391449f9a9e24e425b849ea33b1ecc3d7833a96e31ecc5b8519386ae0d343d9918d8dee1c6a699c5c312561d4c3294abf957e34ca8c5c20d2bcd257e3aa873312be112228cc519024946265c08343145546163b692c4a307276c2fb85f318791f6e96787db2839460619e8337145d45fe3d58d7094d30cf419b832514d145f63d5871ca2f70d0c52c51798dca4a543f2469583ce4e0225ac695096a30928bbcd77069945ce18f834ca2e31d548884d718f2a35c28adc399071a30ca8a0c7e92bf544d6311861f1871234619b833d150d1a1634288d0a25b33fc54b8bf518f22f5465c51298f561d926bec3ad1af9449e1a1832b14f12c2e5858b25143a2d4c5ea8af08eaf2e543ab436186c2447ea4c82c6a22f1bdc3e243b7a22e43da181c3b70605) (q (ReplayFast.packedGroup 6 0x369424582890a0e0a6a3aec3ad252e1c046fd82a500ca085c01388250eba026a63acb5d16c214d475284e71cc92466ad9829a8d6b1de497a417f8d6a09bc190817f069a0d5c37b855b1d364b1418684c90ca210cc1c58d368b3f167c669455b98521fac627417f8d6a4c3c137827302fe069417894670ca20a8c81e855b09b60d2c48c84331a6e0de46514919a4aa552c37391331fed156e1908e8282ff4c3c35a826f04e6156c178804b19220e7c78682b306aa246400390910bf656dc37a8e2b038e3fdc0bf8c750b7a177469d523799a648dc5a84c91800e0c84326863f2606324495a930722520d2c40b872f210a1fac219530786aa4a5c63d52b585e24ad4246895302b61f1c7028ff6a6071cd4159912906a9156e137855b25ff0e7c786836b06d21e040df84c91233346c69b83911699156e31f864d064209bc17e92ff000e156c48c91292222205c32f85dd098a1fac68d52ff99a62d441bb8ca526da48de1c88d428d6b09bc2528f0d0ca21ad49628e9b20da139c7c3ca5114ca0de452946b584e63e1c252930f1cc20d2c91b8273034a04749a6848b0d6a10949ca5237a4aa4886aa586e7238a44ce2de90839c0a180a342c2010dce036426587790d093e1e13784a51e1a3e1c32884e70d11246617e811d0ab61eac89487331231156e93a83550ab631ea7c3c26f094a3c34328941a9e1b3a94a2c8f0c894b12949108495246d156e137936d12160a342ad4b059f0e14d4299865116093e1e58085390ca2316a786c36b06d21ad47c34ef982f214725aed41b1d4a57544accb670a5a2d724a3c959004d21ce21294148d77001c15d83690e523be22adc2a502b6001c326863f0dfe0eb414d81ed041a0a1c439855b039e1aec0c242b985760ae44a34ec1a2660e7a6f5cf0d1d8101ee03d90832b9a3a946f58cd8a333454c81b821f23314bd63c087891a454bce1788953093d14667a982151b2e54142f381bf0382146426652c5a58a51628e2d1c51fed4bb6007935aa58b3a94962511d9fde45b4113911c893712cc24d9162a5cb4d4433f52e182160a6a96fd4591bca4b1296bd0bb05da45b28f2c00d1c893a6e74d916905a2479296ac7810f121e3469152c7884a4b0e0b186e72501254e4a9947ea36f17842d040b7a8b202dc2474a27868a289a89fd13f0c61256e10a865d0e6a080406c82150426365c32e801b003a256a87ec229045e4592878d50b26e243f425090f08f27188c1b187931239148e39b85229f034b0c7c04c3fa36e006c00e8c3ea5874b0c672839916554b0e1c7838d16cd4ade75e868f05154abea3f873f28b10d3e00581cf069e03a4013528f961a0da40e088cc9e2b3c543194937812624da77bc0171ded4a1e08d88bca48f1bd43914bcf979e491c50b4bcf871a2f3a937c3311611427e35792629f533ea47dd83ff1f653ea62008405213d28d651a8fa899a32c94668853119b145fe8bf91f729ed4976814840123e9088e379822295af28341968ad6a48f0e3c5144c61a91e0d0c1988c609dd70d8c74849058de62412768ced11dd51cf63d880070e7a22f28e9c6111ad546e617591f4937b5154a4489bc925347444944ea3a8763a8c280517fa3e2571c80d4e478c22391a89fd2b3079144f62988d5ca01300c401e8fde9513402427884d7151129c61918a70a24f47c480d822d2275425e1478f52a10b0b1ca3f931aa0fb0304058880a94e7498c30d484d9c0a16844268a729ad716d46b581fe85cb40a41778fc6859f1ac424442cd859a0b941678fdc859b40641668fee9fcb474c89d82d923e9304e17d948505fd23667f28c13203518be2d9862f0795111e46c8446a0d3400c59d4b2fa8361a242798b1c8d131a247328a9306ee2a0a58ecb1d165d40ae2e389faa017449ca354f2f84ca3ef2748c6230e813756056846b1ba90ed68df83b49bab20240564d9f880a40aa5f4c5c7288924362ee845c83fb07e449c890d03f924163c086f117d124062ee8d9e91ef08747fa40ad815a24b23e0cdd521b612c48fa46c78f1616821dbc6ff06390ed67c283e91ba2179418e41638ce6058a111c6f507dd058e077828a82ab23dca50822f04464212056c0ad1cc104861408ebc815b055405681211c221bd437b83b682bf3cbc8f84155815a001c0aa815f0da21b6433181211c224c9c37b88171fb22e4434b8901084e189a0afc72102431a74056ce611d22055436b86c7264e058c0038fd902421bdc14e8ebd04160be49988b1f056a02b40f3815f034a10d402541218d8e1f040b18fd91d2205543688b910dce0edc37a85fb2a964354090890505f1058e74887c102c6055417a83b5255a31ec36b843323720d0c1c784cf15850ed673081550d8e3a447ec87c117220bd40038163264e1b5c75e836b17b20e3c21982a10bf654ac107811d076a2c7c056829c9d231b1c60ac7211cc12e461408b9086331bfc18c46c78d8e1f0460a888f2bde3fec748826b1f56088c8344fad88c604341a74f6b97924d02748c21d045209a47d64e838fd6528a6eac4ad095e43a249cc61f0c46052247bd0971f62089c83e47c18f823f6449c8e8311ed24e63e08fd92bde37523e0c60712721b1c3e08e9122893be60e0828a9d071f0413382612242386e08484789bab10fc77c926f045a41bc67cc25f2241318e08f82c6987f06140054c159272) (ReplayFast.packedGroup 6 0x49d493c8e2a9bd70acc76d836a9bb70fd48084dd1854a3d3a58ec68909ea2c7208cc1190349359681b82d9201d34de09e85a7032932be89e8d64993b122495844c18d621302643c1e90aa64ff2641c7b31be104660a28119034531d6018803b1f81251e4a38d02983702c4060802695f7306c612837715f52f761858f46965f30a4643837d16492c2e840877b1e1a127a2e7c945028a173c08d831e86cb0eb41f48f4f0f7a37441f5859700be0d9232acb0b165d07d60fa865519060d641c281f4970f330468b839116792d761108ff4965f0bac588d059043e46aa585c2eb150708b41108ffc943f4e341b9838b1505263e1108fc28ef71dec78493ef1cb5262680184f109ae287a4abcf530426541402e845c8ef74fbc7fc8f0881db0da40df928e81d303a407646dd86e62c42355c77b24d116663bd85ea8ad31de44c44519836e34ba03dc07b0b864c3c13782730b321464328948d040e10ec21286af000e36144c78f190e1e1c5438b85690d5615dc04481b703760d3487787e48d573c6438a800708e231d43558bdd25020a6a2b4c007051a04346a984630ad20eb40e18d37042a068c4ab455b8ab6313a28cc07b0b324c3c137827305e60bdc36b834b0a320a3421d842511e24b0c2388caf0dba32741cf46dd84e23ee40fa45198b320d2c03d86d705ee0bcc38a8717261e09bc139862906420a6c08686dd087602244788519165e32445854b2f92e22e1c79e45199a6e14644b846dd8536043421d8629225a0a6c38a8717034a354c36e8ff7222a2d7236ec7150402036428c84468b3301ec6ed807b0876170c6f3826f04e60bdc0d286dd195e1944a228599073d1b7603d82f7087609cc0d285c304de194436e9323165d376e328833a9afb46d41aa4d418dce3fda69bc13908020ffc6dc4d2fa5aa132267dd4b7092a12b48d0821f22c511d62738474833344dc88782271fb906560cc8195039d251600a894495633fd4110903289834d6c28784c1156101ee21d807a993b13ac3444c598136169a62ac2271af13136820821f23351bae2dc86eb03fd303e17e895325612f7637382171af9156e626855a97ab29545ee8c3d184a2f5460746b78d6e501a1b2c1cf06ca46223b2c5cf063d1d763999570890f0a442dc85af244901ee137807b0eca464c03d8487284a1de4a16827303d2068c92a81a5000e0bc409e882506aa0c7c10580888b3f43b4975449b8b3e126c3ae417f845a05fa243c07b04de121c3b2c5bd0c0e1ecc2bb8d5303720a6c4b086030bbe0a2a243c07b2326121c03d930f04de09cc64e82f100961d9400387b30e361bc437988888ecb0d5462a830b056a1ebc3b28d530f06316264ec2fd00f609bc4908c9d0f66444483f95e90aee354c6b881b916093276137807b195e121c1aa8c9d073d32be1b583690eee06d42bb4c9d800e09bc32687af0eca354c32f88c7053532467dc94e5234531d60b1829a98b3039c14d4c5585e23b041aa4ab18d624d32158d04b2026401c15890428d0348e4340484da3b646f490b82b12421121e1378651090e213496284a5abae1292426c2f125e60acc790834b109a4b4c6fd44878ca201ec9878273090e0d5c3d985771aa6050c0da829b248a3c2434491cf13792136426920d094e12a4912484da41a48fc256921e890f0bf4328807b000e09bc42684872bad213600384a5090f3c3455887b30aee06dc0dd884d0dea121c976871a909b1ecc08e934d1b4a165c2c786032bd1121e37a84870e3624ac3f685bd10992ac634484ed16391d76aae91528d03486424e92248cab327466243a5a62a167c11683a48b3f45a4aad914c874b48fc90f84a1246909c6344807300da09c20bfd051205e127481b407b84de09cc0bf83a50caa1a04962807b034a046c3ae859f18aa0d3455892971921315694e8dda8b3f167c627475d84e6069413c811b04de1d741ab407b84de0e9432a817f18b2194403d4c4d98aa14a4626468184de31d4a33827324aa19541d2834d06ae1bdc18f868118fb31f4654d53319b20dcc6544c7d985230741bc8c548d0344a434084be98eb19541d2817f18b2050c7a34c59989e2bfc29b865118a919560bf83a504de195496295d6960b0a2c14d475d8f5644a49ee87831179195613786510caa519c3778533094e12a427391c323ba0d6c54146efa0da48741c58373195d19560a18f471609122e97294a8874b05fc137827309160e9417881a50ca219541cf8ea51bd6334232ac1a5246d0e96245817f04de09cc314832105fa194462c813b027a519c3ae834b18ea34dc2198abf074a4b6c4188899299e111a1d2c79d156634c463e8ca513021584377882f105a208444183a528464b6432a820101ce2ff263ac17f207a09cc92a82a309e2193c8419111084a4e546b489478a5233ea3aed46724a2495400383550f6a1d7463a82a3192205e4ad993ff05360c7c10589469923136c6974c75956634c42708d4098b309bc97f4b879e1a0da40df909092332a5c03689ee891705fc24582f1094e3162245c17f04de0bf43288c75027604f4648834b1cca122c1399251261e09bc8e285bd0e221c640078961170e0a2c48c448b82fe4c3c10080d92bae129c254848b22a640dc38c822d24493996137817f18ea09cc92a930f24413246139826f02fe31d4928800706aa1ed43ae8c7a8917)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x199439280c71f27069413a894504a93d8e2e088a29c63117c7c6487790ee0f32033c00700cd0936129824d0b2a187c1d78582901311ac4044dc9886e1da22fec5fd22212f3e12f95c08e133d8c385870922d9097e12f864b161b28d4586846b1b9213c47c04b0d88d63e042788bce95d353a47928ff715c3063c4db425fab822b8cae0864b08d62b8421d81e70b8a170c2de858f0b1a0c848fe81a302f205cc712810b091e12944a3825f12592b9e2528a0095c7042c6ea4ae1821257024a3d25b128e33f256fc13d009514162c7858b0a092b7656e84af16192b768a5849921652b6e2878124941b11b403f49b7941a26dc57384e715c12b5e1a183b0936f26dc57184df15b926de56e89b708d201bc22f8ae915be2b5c56d4ad98f3224d256bce312a7a0f4c6fd8ad6936f11ac4db4a7381be11b408588cd2a25097e7d4826504be3e4c202912a8c03180456c48e18c022382538ca731de521fe01b887f277d296e5388a5aa11b095c6ea503fa4b247bc24a91fa9ee301fc6ea46998bba3dc2260c6990d16130281dc7190d32181a80bc5492849404e02d936087cb0f942654ff188020fcc81d4c6d86260852237c46f18da42827c9c26529d937c634b807a97031b9c6cb81bf2a951e1e6f883f9080a40fa15ac78717023faa07ec35508d60bf415a82b301fa2c743b4854b1d3503f617e82b508d603f474d4eeba66e112274dc0b7260d37c691783fb20b137462fa8d669acb3d4c6e84bd588da2f520efc1df14be077461649bb88860c4c4dd4c8583ce068c09d813d1ac92c8e00384bf2222243c53348df91ce2c8c46f4b978e92340a5c9d517202d077e0ef81e514a52e061fd915496471bd425f4af7933a111a1c0cb9707022c4c1ba8b2287030e041c68c8486f72bdc1bd8b9317011e163c28eeb08852ec67c6836894d73e4c5d8414d829a2a640a88a6a9acb3fc40ca4cfb8b9237c2636c46f213923de3908ce90dc916462c88b9d19f608a447b4b9d9d362e7257dc40107fe3faa36ecafb20260e2436e4497892e40ba0c2c0150309262e781898b1ac921368f791db059621321ebc22b045240ca192c3d7066e0c9463645038e6a299a1b3c0950a06188c1b3508387d60fa40099538a093021cab644a3a192467c251919496df2dbc956504187122e12710d04909424102680ce2125f9137665c8cfd1a0233fc26e8ceca0ff2b547a3936d170141d67ea822d21790dbe003836ea0db11b43034c2198424c92834c35918152e5e5d28adf06ee2e5a828c4350ed1072e2c581caa097001c32f9128a087171c6f35017a81a2caa266ccb50999404ea278b2085774a2c15d4aed8efe4faa56acaed15a93f761c38393164135967818d6507e63f7251dca3b08ed2b567958ad49f873f0c6884d559f3a2dec12d8d5497272e4c1be8adaa0233f84202914ea00f398c145816327e9400e2db935e9a671e043bb8d3286f70dec5c04e798b5639e22d4c5a922d616c48b645a98b5e16ac2d4916e9fc7405c7f682d920b53f767ee8fe29ff330bc3f58c569feb18243034fcd9f9a429a7eed01105b240fa7e6d165247a004491842bb857616827e1c5f70be6343a06dccc918de036c5f74e6b84d641d25c8c88f172239aa3c3c40507f23f8a3b1c7870ec519e60e7811f06c1175e33c85d69a6b34d49434fbfa5a20c3cad7493d8b2a0834a1382531279106620c85a091ab37ec46a4fb78b5a0f12795d15b1e5525ae0ee81e1135d148e291896a9e3724ac8db4ca9811603c2456c8ad142d31662ae85610ac634a247dcc592a950ef61de881711f52c3624a90b68b331de42cc46ef8dde32a24aac2110f8919861b48b0d12a9024e12a866101263c6a324c64913bd3ece862821f1f993d3e9878fd89e23546ca814c89838250025accf1121fa414c1158fe893431a4c4d044d389ca134c5ac4b27964e0df464446ef8dde139c50f4f3d80925352776c2dd23710f660e183d886c302541b046718ce2462a742c34b222d0046134801099271e949854ba199262e82657c7b3248d1a5605d8694933f07ec4cf4bc388da2f0a5b6c7a52769265e35789968c0b16fc30248d78f56235a1ecc1b507b1244e2a589128903001c2404b61a1323e124acc7ab1dd918b63168b6112b123964728e8496bf1db439993f71d3914a66578b6516da14a45af4f29818e4b7262cc1bf038e3162355c6ab26313c860c7818d20c13c2621d81a4961f0214a3193290479209641281a286f70e4c57b837b161d3b6e00a927a99270e1c1bd83951925358677b9248995f32bc29b852b1ac13b061619285058133e667c839307122eb267ccae7070e2caa340d24f23e9126e062804a874b099467c417f89360e940bf86809d3712b4a714a3b8c3a28ec9d74e858f26110a741d0f123fe08b4a694bc985860b04091933a97032bdc60c8f291701019e928925500ce068a37dc5970df62f22170ce8305ba0b8416f90be9d0742348a382ed216132d63bc92d486df34ec1b749e59f663edc2508fbe93bf10dc03d49c5a826277c4f2837713892e7e00b8049196926263d383b1127620bc0d79140813705d404d47cf973e1f3a26dc98920d22cdc26d8a1880f3016403c49578dce4a044ab4b1d963a07d2243c6f525350a46243829122a616ac8a74e179d0a062c70b4e65802e0b1a291c3ab057d05f60be85229cb7) (ReplayFast.packedGroup 6 0xf2441c927d158d2b8648e90f508022e8234dd0bf0d360d6698783591fad1a6e884869b1fae42fc11085d32195272e48e90f5007a42fa1acc21f0452432c1ac90e88c6f247431b90bf1396042c7eb8ae100f608a48744ae19396042485f843b15c1272e03f8fd7123a18dc21f9067183243a403d89ca983301fc7eb8229217d2b868829067034a0994570491da17e24749878fd70b8218dc10f88a32195247648e8fd7021624747eb90bf2212088403c90ca923b1a6c88446378c6e28347eb869b845a42fa01fc03f1d7518de34e910886b318dc34e83588c6f1a7431b4359923a0d6472982810512434434d835b00c124762ef891d298a442a48ec91d0c6f3d4c31b88a30c0e4c3c7eb90f90b8243d41fb954b053625fe2358446923b18a49878fd704ee0a048688611217e00bc4bf825d047649f43fb81ff0592228c2828f468d370c2c7068db3003a247438c869b26c92f96164835697434c3c7eb4b898c123752583c42325012b1e14082771c4643424e5d0bf04ca272a50fca1f1f0d29ce73181632a6a401a486c5a7099919be337890d0bfd086e3d8821a8d0329cc340920094e729cc8fd84a123dd29ce927849d23d91c761ad823a8cdb19b438e499b8f621c7a3c8d3d92966160a284c34704ae4a8a0e6c109192a1a7433b81cd013a4a8c12b8273087204e40a3850928820b243ef87fb113a3afc7cf899b2ace3e620e6d30f25463abc53980d904021e440e6934f160929ce05f92a293372f947cc4939a56e0a72460d5af0ef620362a681a4809f00dc02741eb83d62b6c6a946bf97421afc6198b8906ea308a35fc7430d7e0e0c1c78c18900f4af4043946483fb1a7449c81fd08ae1bee142937485b340a416c900c874f4fc47b643a3874e0e8c5c646b599021bfa300d15f093242e2291c2b70df5104e3818f7e82bb057449b43d98f021de432e8c6c87431de4187852286ff46b410f916e846301cc0ee87a70bea08c456b42e384023e1216dd32727e235c2157c26d0241094695f87ff0fa21fdc42280350c1e021c209938f015213f456341f38d6a1312052c5970b2a25242bb85450e81001689280a503e645d4114822d236600148e441f38216087c80240a582164012002ced703ee177c00291251d7a0a2417191cb014a09a4084908e814b042c802846d224a177c97491cd014a1ffc4208dbf1ec646ea002c46d0bbe4ba48e6810b200a095c14692eb2682004c180830b235e449417580a50fee206416d8b07219e471c00280c724f1001623685df25d24734146934106020c2c8d7810b200a095c892908f0d4603cc17580a50fee1ffc40c87d1000a0aba07fc60726d64d3a052c5b9005e0bac0ff406180c2461c89c821f01fd01a6032869880c344e4030825123ce01a414780a5203207cc7b191dd080236220f9c06904a2479c2ef8061051e53148f480a5203244e40178281236218442da825704ee20e4421883d24fa200444e823b03fe0dfc49240a580c201a4146807e80d303fc12891e70d3a018412891e700d23c140fb82890bbe0b8c8f480a5212644e414091b104ba09dc1d085c123ba100421391e303e6201c45f43a184a2228c8f342e38d2616f4300936e80d3475c0308281236209dc034901900b20e848f482e325550e8612891e702161a4c14e406980d23752052c251014a479a171d139007e010484990d905c62302128d139045a03fa030c06101ff4c3c80c406180c2479c116913880eb03fc6b040619d7a01841289093272e007479482fc80c344e41289093074247a42da8f5323c24e5c02e8061009a004c9cd90190bbe08540fb8f7f1e0a081475e83fb04ae01d414d868d1f5e3cd490d4075a2723c14079899b07b243647a3807484a34e6c80c80a5a2720294128822923ad029689c909d23d209a4017828120fa46c440680850fa22104052869d00e236247b191dc84a3512431b9139213a47a413485b503ee00bc128828d272e3d4c8f083fb14e6021c04291e32362118c8864a73803a006c00980f31dfa29cc8ee425181e644e41348251014a1f2493e8ebd20fb09dc140907c84a3021c04291e304a246c284ec5df0d26531284cc5dd24c941f671191b08cfb4aec02a801307b2065c33e4f939f2641641ff90369f27100420292249e770a0414d4dab9e7654b268dc651189615542ab93d919d2398264ec94526b92bb6987934e88f711ec1f3861a8e3b1cc49d2447b87ce3bcc1f386511896001c3d586f70e3a1b543678c9d0e6a1cc43aa865f19460834576894508f60c6c0608f9299471bdc83e925513312bb69b48aed053532763d5942887cf155c47880c70ca2155c3b482f504ea497c36d86d3027604f464b83e7051a234e758844887cf194413a94b327b2312c003855511a60a6c1218281048a009c2d085eb07ce11c2469c65104ea325c4698448992f031c5be93ed2add1d8e3b4819524a61d8a582c26d160931763bc95ba9897031c62585bf2add312e34e86070ca21eac62581e7051a36aa625c69d192a1eac973827516fa32740038555053631741228281050a205c2c185970bba4d6cab786d70e2e265c36395b714e240fc625903f1a36328c64b83731949325e26b8c9699470dcc6514c9786e6325a64ec5c1018e4f0c5be46c78eb61d543f286c6919b435464e4173838205cc4664aed8d1e155c1478aed27b2)) (q (ReplayFast.packedGroup 6 0x314e0148c6283d700a40f541fd805207f2072c02901c930fe0148d4e828300a40a0415d805205721d3c029074d1e46014879095b700a456d46c780521b1a470c02911c107ce01481f285b700a416d44c18052130261cc02919092e060148b80937700a44dd478580521e12611c0291e3530660148d34978700a47fa48e580522392049c02901252e260148d36832b00a40ca42cf80520b3a58fc029187d0d3e014834e95db00a48984abd80523692535c029231129760148fac920300a4480411f8052047a51dc0291a65261e0149134930700a463f4965805235c2092c029024925560148d22929b00a4629494b805230e249bc0291b2d24be014894c923f00a452e49138052252a488c02917851aa601486a884ff00a413f461d80521872476c0291225002e014800a8bc300a42f046438052190a45ec029125d22be014891e915b00a447647e5805222f2046c02901191ac601486b08f7b00a43f2478f80521ef21f0c02907c11e2e014878a8d9300a4364466580521992304c0290c11160e0148582829300a40a4456580521592221c0290885073e01481ce8d9b111c36684eb09be34c2366c6cd15791e3620b92808e0f00a40c98f79032e002a316c62d1cfe57543838d3c8eff1404775473d805224dc12a472b83b64eaa350cbc926d91a3658f89b7122229aa33cc5e712a91976805838518c103c6014946101e2353a302c2d305aa0d622cdc029171115fe3c0857e8a130a1451d445b8c0a197439580290c0a197408d82f10742166c33e87190a12116c0da81b7053603940a1445b8052181432e811b05e20e842cd867d0c3e1c642848e5708b62354346867905e251844c3465d80521c641788609250e1cd432e468d861a0c2c7c7878e8cbb00a4178811b074209e49438fbf0f09181617883568b3700a4346873c8a1300a41208285250d12f636986db0b4111ce00b82bd06350ebe0149178875b0fbc2cd802683ef170c0fb86af291616843a987590cb90b7e25684af06b10b2e1359276839309bc23b41c385a2382a0ddc69d1ec5051e16e82cb05be42ba09cca650722284206cc00704da03143304029828e04e406c820103921dfc0dd81c30f1a0eb4a258509075e11cc4b286050aee13240d184db0d42012425e80288d434e1c09c44bd843e385a239c50928ea11b409c85c108e50ebe28483ad28ea11b409c85c1075e37f4239d26d0842005c4c1800f091d0ebe1d68473075e372a239c47328960eb46b6947503921e340b084c9097a37cc2318180897b0fec25e8a988a1310d409c4029827200a46d643afa8fa04e21d6c04702710e7626a8d58815702ac9ea88ac827304e40a3d30f028e36e406c821f1d15051e98780d90442315209cc13901b2080457683af1b2504e609c8147006e0e741d6944306aa0b243818717261e3a5c6bc84ad080222bc35086a32929051e0a3839d875a14241ce8965a896364a284c9650272512c6e282eb095a14224b2c21f01b10ebe1d792e0867b259419e4bdd8bbe3daa2c9c59321812b1e56391c097432e84832818f22052f46135860f010e49dc9eb8e44974306340c490a896db09ac0bd4b5faa322d2c589c37916252c8e22484611f192b9e55a8aa5150e57cc559433583ae31920bdc74b0b620cd2076c17b01d92b8680195c8946355844df46cb8b621b2c9be8a7690371d2c2d886111036226c93e881914610d6e1ad842e94631a8c5184ad78622365a563c26704c2448a4cbc99704ce3cba4cbcfab04d63fb24afc34b1331250e92584be9257168432f892b0ecd1bee449929884f309e45e8467d8c3e1bea0e6c1cd0cf924c62d992bc91f3077456b48d79caa3caa2b4c6510ad11cb60e689308dfb0734396425f8f5e097a1d0c789074111ee02e8e6c87cb0c8423d43618dfa0f920bdc17b20e5048e0918360812b11b404a40c9808a0324412c197039a250a03ac1cd00e9078e0f18b6c8f430eb447c47938b7e265a15cc1fb05711a16ad28e5a8b9f07dc34240198032173a3abc5b3227d0eae1d58f1e8d571d4c4af461d8e66235a2b4c54b16bd151e003882487831544a9443b7876a37ea12fc7330a8d07e684881590dea56dc1e093432a8a361464141d380924982055c1d303aa075c4d54099893a3f3a04ac46b021609bc12f843b04de11dc1de8569076e0254a19826f08ee0ef42b483b701322d7c0fc8b230f4202ac01092751d350ede1de826f08ee07e459187a101563a7485a835483f309bca3783bd0f4211dc0558bcb0c3a07e4303834b102e18243d587570e6a1e4c7128e9d2866005401094c2815709bc055834d1ba902ae0fc83bd04de2b1c3258db1076e109430e937b036e10ec5af86ab086e056c0df946f1baa0d5c18687ab269602ac57343b79d7a51bc30e81f9050a0a041db831f06ae1eac6bb87351d3a008445e4ac784de097c23b49cb8c0e3f6248ecf21212a062487143bd8216170c30e81f904de11dc1de87a1123a0a146be491d84de1e842e18477077a379c51d47a184de3752395c2851d790ef60fc85c30f5618743a983bd1d79179626484c70bca0fb234dd49724d918de31b87a10f4632fa31bcd110f52330a1acd0bf0c6e0d64884463795c218dc88590bf123a43d434d906704d24ea4116822b04423f5c87490cb13962f7439549cb923a43d457089cb0c6e442c2d9869b20ce) (q (ReplayFast.packedGroup 6 0x21a4422957a8d23021403485b7006e12b434889791f363dcc5da88a5914a3d725dac08500d212b41f995c910721ee40288b77a61e3702452c5631d1211546e0840119d921ae1168e928d2312b445245ab9e7e367429dc22d1cdd11de0858d6e85271d3443c853a810b0a4c21b8085087e01a45e7843b0b5616dc25689791c0621ac704869108ee249c6e9486b8ac2157438283ff09ee21ac7db45ab8abe15746f78f39095255ec42b8879031e14f2149c5ab086e1094042843f00d237e47968e3b052610ec7b442938abe157414984b3107220fc3dc886310f2561429e8f65030e2ddc7a680512b4e36a25bbc4b3006e2f3c4528f6f0d2254722d5c437084a10fc034855f0aba2fac2d58f2d09722ed2452c5610aba22922d5c069087e0214212843717be16ac5f58b7717ce2f7c2d58beb16ee2eea5fac55f0aba55e25f5c55f0aba37bc25c843b253e380c41f8879031a14f25efcbeb17be37bc6fc8e090b7a1a4421d929f1c0611de41c883f108a21e4ac8853b1bbe1d0c23b4bdf97d6157c2ae8bdf1e5a2ed621d929f1ed22ed441f4beb89722f9e25b843b1e712f7e5dd85b712f12eee2af855d087655ecacc8f38976b062cacb4b77897225e24e5c55f0aba36a4acd8db492f355ec4288eac914b0ffc4bc95c8810b10fc04280688ea3200443e408584de095c21d8425086e192404287511bde37a470182dd29e11d4601a88a5120e3da43a88edc914b3b3c79687518ea22292483c4b32b2502166e98e6f1cbe3a1c2db80850966063c02748ff8f6623fa29dc55f0aba14ea2ddc4b30972390a034ce9900d23e949878dc7086e3d242128f77087e384c20085ba8ea34a9cac845bb8b765652034c0691d3111e601b85b3079101a65bb8bdf1e9201a47b083f70ea20142034c4791c262f7c7a48b770b6a241caca821f045a3ddc76480691f41241e23c8e1304d22ddc0178563120e3ddc0389550920f2ddc7ca8bba80a3158c2b0805107ee0f7223ccbb51f422f7c7a48b770abe042434e821f1d9211e47748401120e272a5efcbb51f4217045bb869d11462eee10f8ec8976b08b45bbd30f1b8d2dbe9ef86329397109c7bb499985fa0bfc1a58c52899b069492a935b0999208e30d82051de50f9608583e50a4711ac9a38f1109c643da1f2c3e50a460a347a9832108d6141c5b78433088e1b3426b834309c62aba002c085010e0012291c3211ba90f961908dd506423e14084800703ce11b41468b771046148c235898313960c847c28e4d07ca26649318ca3215a10d417a859108660d0c1514b7786423e1425ac46b096a338c2718bb508652bc627884d7155d29d655183431989291e3448c1f24dd273e2368c7108da0d0c1958a74932b304c3bd419d84da444c0ce41af835e0fa43c7817726211fa601c929303fd191e32383ff1fe1191e32383fb07f240ca323cd9f241506be00583ea81f7291c07d834317d503ee5f5864710661f6441787e908ce273c52381db132a2ffc6088bfd17ce2fd403780fb1b5606bc04e81690252062457881e927012656523899517762ff24cac64710661f6423389cf148e076c5fa806f259e11945fc464788ce273c52381db180226041d892db17fe1e745fe8c030aaa26545f38af116ee1cd41c48647156e2f7a4cdc00f0de2266a636c6f3298930066008bf509ea291a5f3cbeb17ce54341bc8555180526561c7838d180615545784467932a31b45fe8b0308da2654523834317fe2604418889917ea119c3e68bf898db2654608ca47177713c45fa4bb5866e45ea4cac28d06e904ae559812b16a10dd6236846b06ea23e655a84dd9a7e13c467f4375960611ac3ee88f909ba0c8419b9079132a0d0c52c8375071e2ae21bac6f726aa0dd453f47dd83ca077455944dd960652a4418889909ba118c5da44dd88da2c0ca548831113211ac47c801f17762fd467e846309ba33b432c95f3088e1f742f686f51a0612fc9878c1097772c0ca548831113211ac27887cd08c6347a5daca970f9a2a92519c6b9039d23e6581846d178e1e9c51988f9106222645da87cd09e22eec2338bc498231b3c36a87290dae37544a58735140129be6088a6f0646296262acaff06ee3072608c339065a30425a2d10115712c0e543846b1437334c4ddc4f1197125061468dd48e471a74268c7170c0d0c16636830509a21c5c234860689a30c1462a84d10aa21ebc2bb8469036e228c4c244d188d6155405587af0aa231b4182843927da17b440493b318aa15dc234845f036e1c8c93680132686250430d891d16061b744dd8af9164e134459249bb9bc219645a284df14351c8e36b86068a3300549e9430588720c1440486510aa21ebc3b3873103224ec463686d327663154003827508be49b400a801727a64fcc14085eb210614642bb430598fe0c1440486510aa21ebc9ec8722860b31b440493b318fe315493680171916005400989fb0d9e194400385510f5e1c3c2bb845f084206d40db830527e64244841834d0f420c7c9e994d7137518063008493095642da63fcc6d18aa1ebc63f86e38f7a1b8a2f5d3d90bd624aa63fc55110121944a5940f581ea43ec1ac4c6d8aa23722632d1eb0ed10266989835901323f420ebc9b703ae07544e44c6393aa30d46128ee11879315632585510b8e1da256bd05f20ba0884831402980522b5a495c0291255) (ReplayFast.packedGroup 6 0x3940218773035606c43b783bf1e8a063c3a7826b044221f443c87d3113e2dbc05343bf88ee3ce402180250b864c3c6ce802b084a3cb4abd885b10ae1a5c3e98879098207241df8ece8983157c2ae8743031e150223bc477008603942118f2d1cde12862b18411108a226c42d87d30ee606ac0d8876f0b6a09a44be93df25791216683848388be33ba0e6c54902f207a40cf40e5839a120c719804301ca12842428f388943158c2af84a108be151467844a181ca157424181cd1c66010c0c48b3a81cb56240e685630abe03940f4819f02f2107622f8cf081cb07346e785630abe06c43b7855d1a1a33cc0bc80e5153a27cc49d8cbe86c30d8420e4483839a10d40d28482893b55ec94885cc8907010c24e81890905127621a8421086e158c7218e4f1c76120c39d85391c3216d43a344858316120a12fc4ab04bd120e2b1855d1666117c59d447788763d121dcc5bf213108862af855d031e1d3c2a041cd87720882026c5630ac207341ee8d9d009a4d121dcc06907724c3c6ce43b980d2009434e8e6f0452087c7858eab0bbe4ba2110c06907723cfc737822119563aaa1dcc5ab00d34fb40124043804a01a46e6804327da37ba149c55518f5010e23b8dd3007a0a4c0218e02852711dc1dc8df505261cea23bc0691b9a009425384951c0637fca2384770a9a050a23bc4a71c0612546ff83b91bea01a46e6802505ee37a46e9822b1c1216fc2ee84c10c050ee60348dcd004a11dc42488550906129c24a8e03077237fa241c4770f7220e41f990a31ba511de0348dcd07c601446ec8cab1add0a4e25383ff080238246b786c105250ee6356850d1bf255fc21d8e0e822b1a9c08a8484810b0ffc2d683ca80d301a470184ab010a37bc1dc8e09079b0ffc39d43b9810a37bc01d80691c0612ac1dc82931bea0fcc39d43b9810a37bc0348e03095635bc20083b885273a246fc81d312a2383a042c0691c0612ac01285610aba0f442e38d6f04be05846fa842124da37e421b80130e76383c202957f1c12215c2ee934310da1184a4884fa80d301a421a8dee80d312bc21a8def0076010e2118df90876074c7074025804a010c1498069086a380a034c02505260f346e680851c1e010c03484b72aea10846fc43cd852600941e68dff010a383c0218069086a219470143cd8086009404282931c1e01a42af855d1ba60f346b784350842380c6fc87492afe215cad38879030e15021e6c0250526010ca3e822d1c110a4e21c804284bf15842ae816107f6212c0e6c5630ac255ca02ad49b1ea9010e012808500d201540218def1e8a39bc0e687f725950736422842700af55fc7964043808612b403440438086015c02a80310b62021421381cd1f22074c7b441cd80d216dc1e68293107d015e0218025010a01a46f78f45039a3ce202ac043004a021403480571bde3d1479c8055039b55d42138f2c80ab015c6ce80431e7200946f7847700d212dc24e8e3300aa3cca02bc477008601a43a881cd096612842dd8db51efa01569b095a700ae015441241cd8ea2010c04281cd1f223a1c01e81d310d507360428069039a00ec12f8b76839b11dc3a881cd010a01a47498e191af6560c9b0936310ea016c72c87b907c639d20e6c08500d200f412f8e4f1b82520c2e9872d039a016c761825705923d743ef848307c51d460348043004a380c25985b10d8300f46e944778d82042401284768d83010c01286c1004a01a43a88877096604247014877806201a42d881d304be21ae2138f6884bf16dc12f4751804a02140848e0e8d8304246f745b180d216dc01280851c1e380c12fc8772b0507be018803b1ae9074eabf88511185010e0128085087a108c7078df90c1e55fc422889b004a374c01280851c1e561c03440258d82009403480430b6225e40e981ef084638ec39d85b112f2097a39dc5630aba33f422f8cec84bf10041f98da91c023d320f7c0370b620f3441f88792b06210c40082951d0d074e03480430d82009401b85b1079a20f444e883f11260bb45b640258d82010c03481d304be108421a8025025207ba012c06900861b040e9825f086a10847b4958310f622ec43c889f0e9238eca3e8f6f1cf609a40128e7883df39ec7b48e3b2b061d440f7425f83a63cb43608043010a01a42b1886b1e721d24ac18879113e2314767873b1c62097c20b8d248e771cec20b95a090d72ed40e9c6c100d2010c2b1841110ae21e4ac181d31e72158c2af886b0a8a281e22f8d1c90d7157c2ae8d390a961d2c6a141d3886a158c208885710f2560c43395851efa3a1c2b1841110b620043e9803504d207bc95f85cd1c860b240c381d28d83010c034856310d6281c2568f3908423a1c3608f68940f010c03484ad086a281c5dac4231e59281e2b1860f0822211444d82ca8d83104442d88010b6209a436043e38ac615841f1497b940e4f7c6ad486b895201a23a3c26917b51a4604385630abe55dc5fa4043810a1a447a2806910d6010c7ae87471f3610842e08bbb1ee51d1e2b0855d07f21c144bd874690d7021403484a91769010e04286911e8a10847b9886b008637025ddc087010a1a447a285630abe2eea435c087010a1a447a285630abe21ac2028f9b0b822eee207885710f24f0c7278bf5176b10d47c8486b810a2ed42e0886b1f352ed604285610aba4f0c727816109f2)))) (q (q (ReplayFast.packedGroup 6 0x63427c4051814e00042b0855d1d1a39d474085dd092a04146bd80310802063427c84f702ce1c0c028936f10ce3a4c41f88c2831b157c2b0886910da218c41f847d0afa0f2a082c001008604148098e74814f4c3c1ff8043004a157c2b080a71b5e12546bd90a31072218c23f8115021e363417a8828814f0ffc2d685610aba00c400483cb107220fc431886d09f2059c1168051808600942af85611d0239a423f82f7009b043c414400980861254001c4a7087a3df2000c1ab008610f40008f3900ae214c42383e3009a3aac719825f031900060218427087a029c00083f30f7220e4004884910aa158c2af80030af61032004cf731ed216cc25383c48003010c21385630abe158402883e307e60f741ed8009000215e41e48839108a103c6d485d31d650736084804280af010c21f842700ae3d120d8c267234d06ae21c8042809b0f8c755804d00860fec0c6c5d31b3903961138e1e814f10fc021c1ab084606ac07280a7039a010c1ff83f30802392471b8e891ae9010e021818d0ac6157c20e404381ca07340d881ab014e010c2128e4f14ee20e43dc81fd1c6e01449878d7483fb009407281cd03fa39242df81ab08aa4c740c085dd085a10620fec0a703620f320e6c18d03620394021856308be07f40e68189168507f60c681fd0356010c71881890362029c0218a77107e21e42af855d0a7a1ce476e41fd870207f421281aa83fb06c402180a7006e157c2ae8f911f3607f4ad88084870306c40d580a70abe15742128f9103fa14f443c883f106e0fcc45241b181ca0d8405341ab81ca029c0d581b106c312bc2538e428363010c0d581b12af6211441c80e5014e249c1df8e18836306ac07280a70086157c2ae8f691c760d840c5853d10f220fc4938e7a835706342a281ab031a158c2af8a06835706ac0d8436181ca029c2578e3a836306342b1855f08be154c5a341ab831a03940538043004a0e0471d957b092a211471f845f087620e4356848f1c9e30c46b9801d1c924d0c71b418d898206ac2a5843b0846063405385630aba06c45a48b5116ce11841b08b62836306ac21d8423008606c40c480e50086029c01b8e3b03a6393a0d8c1ab0876108c0728043036211dc1c0c189008506c60d5843b084615740d8812d153906c607280a7008638ec72785b32b2906ae0d5856308c215740c681b0835706ac0c685630aba118c0d8c381169106ae0c68773035606c43b7855d0a1a0e0607280430312063c72141fd81ca010c727818b1f2106360728f09031a11840c380a70abe15740fe84230a9a155c6ad8d5f1a720d8625780e50086029c01b8e3b1c9e18ac24e41fd831a118c23080a707861dcc2af81ab03621dbc2ae8449082e25ec686418d8abe15742b18d2b101a039607280a7078613ec2248025031a131c1c186ad269a0e04231800706c211843b981ab03621dbc2ae81fd2b5e13b4286cb3b13864f7c5b144fb804a0e0c27d84c701ca10ec3b68381000e1ab405383c3031a4d341b0855d28350d86356854d02f211242e1925506c10e0627d84c7031a03942b1855d1a5a0e043b68c9f06f233221c0c55d031a158c26380250a9a2d2427683970702310a27dc02507061ab49a684c7031a039405383c30ac615748ac87330a9611242e187590ca218f42b48007196a16844aa8c230f1619acad38bbf1aaa33ca1c1c0e5031a131c9cf855d0706389c77c941a8707131c072939f031a010c05380370aba152c2a684ed16a22d9c58c84fb0706127227dc0a701ca12547b244ed831a1dcc2b181ab03621dbc2ae84ed193e118c2308c9913c64f7c65644ed831a131c2ae854b0ee6158c0d581b10ede0e14696846308c2344c50493df1ac5131e0c684c18abe15746868d3909d62b12250c86702290f46938811487030bd4ad7418d8ac6157c22f818d0a8a0e020c6c45f0ac6157c0c68381954e33c42758d1c831b039405383c30892117c2b1876d1c720e040c6865116bd06361c0865123f103960c6845f084a06341e88e3901c90f462b1855f1c62223c13a8bbc81cb0394ad78425031a06442b1951901ca063421281912b5e158c1e88ca116950f4607295af0ac60e445894221a33a50940a1418d8aba06342b18d1f19e6158c2ae84eb15510636012818d082e511a0c6c455084606342af855d098a56dc2638781037e147c69c8d5d09da2b120c6c55f0ac2157462c84171a950396211802524ae302c0c6855f0ac2242400983d1286208840728d0487a3009492b82f50d5e158c2ae934d288e145c20b8cf3233a25346fd418d804a108c60592570abe15842ae818d2862088422f845518e6352a110c5630abe158494b8d26831b00942119447082e0634928802503fb0bd40a1418d804a0bd40a1802505ea1ae492b86af269a056c0e785630aba07a455484eb2b41039622a8c72814f010c07280a7031a0094210843703fa0f4401293ed044211de71d8e4f09423862110c4350442272c11683bf9d0e1a4473d422189563da474384a11f2107f67b78f9b09423a320c6c0a70842009405393ed0086063421a81fd1c9e3dcc5d08033093a099474941fd886e029a0c6c0a701ca010c01285c727da10d41df869d1146009471d8f691d6600cc0c6822104d621d443e87b90fa60f8ca318f4d1db217740fe85fe877f128470c8e8709561a42053c4771e72) (ReplayFast.packedGroup 6 0x29bc2678a5a80d309dc00f872880bf1eac02f85572799017e0348b7d00be01a43d586d7128a155c3b393ed11b61aaa02fc05f1a3501a602f80691a36065c0c98dd502061b22034c0690ba6017c03a406980be01a403acd1b1ba901a6034805f1a36040c2ab8b7f127101a600386d504da14042ca85570f21017e38b870f0f56001c36786d50dae01a403a802500be1ca42c18ea3010b0d341068a6880eb01a475e870f000e1b3c36a86d70f561ca422185830eaa06946058945127a0d32034c70f000e1b3c36a86d70f56031c03a87290886160c1a68755041a01a203ac0c70dae01d44a28275130e095203ac0c716f901a60d2925518160c7a02fc05f0e2e1d5436b8ebd00d20a6c01281a5128a4f4a034c6d703ce02ec64e93d280bf1eaca2b40018002175a02dc0011121015e00087ee80ab00043f84051933e0c6a026c04d1a262cec29c8cfc809b445478b8d02804b1a5c3d8846d000e1b3c36b86d50cc60134387894b22e21ccc0288025008a01d44a2944728c2065c715846101e230fc1f582870bd5009623686d5000e1b3c331804d0e1e014436b894b22e201540e38b7f15763bdc2308f31004a17941f540558daa1b3c026870f00a21b5c23680070cc61ec42c187251d4600942f48938804b00942c140518daa001c3678663009a1c3c39286d7261e27ec0288647018e1b72028c46908da1b5c36a87b1000e1b3c026870f0cc60d34392828f1ebe031c0f6846106c9013699386d50d9e1ec4003866308861a5c21e93d8808708b47e340259d7a19c41a64009a436519c49440038b7e1ef42d040018012000c01d84af000210042b0855d02c213e4436883f079616cc0128043087e3a4a000c025000235ea012c04d0002009402a8dbb0b7e01446ca869d114608746c0405180a201560018009095e10040b081fc80a3013400080250e4636ea026c00100060024257803b00860214026884302c220046bd843f03623702026c003001212bc01d85610aba0ffc93f80848003010c1ae8001009a4c3c6d1404d8002000c00484af080205840fe8e7480130004021804d0356010c004835d1b3900260d5802500a23cfc73780090e2e08a47854009804a1a740044051835614ea001c043004a000c028902b1c65014600180510086065c02a802480a3000c0218051016649d2028c02500a201569f680250086011493c80571e660bd402a4057808601149e588591e66015677883d100ad01460288043008a00942b1855d0336001c38393cb187e01a47998f3908b2124c1108d1e80a30004021804d88723c9a001c04300060134022805100aa016c02180250d5a4d34003811d008a009ca308055293649e42bb87070ef24a6a02dc043004a1ab49a680450002158c048808f121202342618e751dea3b4c4678f4c80ab07a493c40518086011402a8051032e49e202ac043000e04740228001011603a401395a100be129c02a405180860114028819324f1014602180250d5a4d340038045000215740e781590986169ca4d86fd1cea3d546338ed3094e09645e2404d808604240288e61009a35d4200805b000238dc00185630abe029c6788ced06c215d42b9892e814f000471b804308aa38ec21f8e4f117e2144abf405b8ac615842ae848480a301346ba840100a2016c05380011c6e00942b1855f0aba33cc68684570192252a053c04d1aea10042b18561014e120c0268d750802014402d80250e2a000471b80030ac6157c0728cf119da0d842ba892e81cb01346ba840100a2016c0008e37004a157c22b894b019201b44f840c98006143c1b0873a814f158c22f8a9480b739246ba85610aba38b40b3870b15322a746578aa080a301346ba8401000e000471b80250ac6157c2ae85bf0bba0144716816715362a7454a873708ae11940a4800880a31c8c012404d800238dc01f80428007000402180031c6e073401f80031c7e12542b0855d03de35d402684011c92063420984f6809b000c6ba81ef1c7e12541ff8105009a059c716404d804a157c2b088b91072218c23f8115021e38a42f7830b01c900262df80088007010c0848002801317742ff40038012001c012804d0b7e000c02d81670802014402180450002157c2b0855d214620e441f884510c621b443c84f70e06029c7a885dd019217fc34c934302fa119468640a78002010c2b1855f0ac211fc23e800d021e161434f8415014e3c3c78985dd01921a62053c043004a157c2ae82f71d6a49249c281870e8614fc435404d8006016c0b3840100a2029c02180250abe15847c18f1d092a0bdc851883910c6013423f405b814e01440e68009007a0004021805b1b76368c2ee80c90d3236a40e9843f1b81032600d80c880b700049b0805b04be3d42001c051014e000c2008009044e04fc12f8dba827f010c08480010086009412f8da3027e006c048808f182e36a46c392972b22495c42b84a11b1904fe0008da30bba001c01285bf008601142af855d01921a6460b934302fa169c84884590cde119456240c9800e011400e806300be032412b834f1dbe04fa1a7c063003a01140c98197069d097e0038043008a4a9400080430ac6157c2b08427124e20e4422886308fe0034087840f004e016c7a64227808601140008f510eea36ba001c051007a010c082800303fb15842ae927f214504162b0855d092a)) (q (ReplayFast.packedGroup 6 0x11fe374871a854f196c0ee89811bc220cc1fc82a688fb01b447144778216250222bc4af007d10b624b9036840f1ef4103441d8c3e188c30444198ef610561208274882743fc87984b1244d00c60188b731fc200ac838440f8b16165c37988f6881b050c0f38c3e88173984243844687eb1bdc1598e4d26620a345ee9326874b4d643d586d70f02176c2404259874a0962002c0f3000a028a12cd08b04b241ba1f5c2671cd509f60328e0c80ab0154409827c87c7253c439427f8f7a09fa173c75305cd0f8662180cb18ad0f760a1883b007d0f6e0a1803e87a31de43c08789280e1f9216dc7b305b50f362c286ea8797197452343c98f1a11c216cc2d91fbd00ee01e8c74805b00ec01c802c878b4c443c543bf9586135c56643978f461e746b3438388da25d20cfcf79033d0e0615f86b70585047e17f82fd023e0c3416343659ea63fda1b0c2e905d60d621aec03904ce0ba4791425d84ba474a1a8d17706ad0d3e16288228637254c17e4311899213140ac934285cb37ec94b892f28b2242c48a8e76837b0a74122829a8207102c7c440798066062c0814043845a451a01fc03f008610d486d4043807e010c21d90e6808700fc021843d20c1010e18d803f0086108c86f4043a16209ac2d980870c1e10049d4887f072e576a01fc31b062243740218079007e418417290b1123a06944db821f129e4304acf8274808742c4872930f008501e618890dd007e418403c90db05ca06f433b86970d3a439c872834f080628347e3434f8eae164c3078f9521bd0c46858807921b6438c01f906105ca0c4433b86970d3a439c87283f51b1220f444e874f0c650c4601f906105ca01e418d90db21620fdc9d4822d043e439486088a30b7e0b8203cd0b100f21a741884079a1ca01e402143118b82228ca26849085cb42c413482e521cd00fe21f831121ca42c4084843921b60d3c20083f31f8e00fc86e434f8d3a181c87190db094e439c1a785bf06b256fcaa68b96869f1a7445190c1043e0c6e9878fc68623438c21c90db094e439c2d983ff078a20f444e8311084e3bbc86f4311a162099c87342e78eb2110a172c25b049a433203cc10b00f2164a15ed1bf0c8d00c601b8031007a3eaa157c2af05ba0b92157cfdf05ce3f0214bc007055e45f414b8c5c855f001c349879a8553155c020876885331d543ad8442852f18e44d0429387a6552a12fc2410539093613780952b81089e1138499095e40ba113cfc9092a3f3a110cb0708e106ae23581ab044211b433e81090bb25314447892c844306ac33341cd952a2a7454f95f3150906ae231846d051a3082053cb83188218ac61e4027ab6e1ab486a4025839a1a5c3d8846d000e10e421e8469004e1a740d58a0d0442009432386d90da2198c4a58227055e579c0534227925a3b443b58227158d08860138a0d044100960e68439004e1a740d58a0d004a191ca984227894e24620d5c46d00fe06aa110c221269d06ae34e81cd087211a4ac7808c814f001c3c0857f1d4501661058e84804f11a421e87b10d3a029c37b871b1c22009c98781aa804f029c34e80c7087a10e40e68059004d029e136869d084e10e434b87b1014e1724482871a814f1a74234843d08da029c03f81ab804a1a5c0d540a78d3a10e423481cd051e174c063846d03da191c5c0844680b301641a580a70437191c49440a78d2e001c053402788da118434b828f044e02d406280c708d210f43d88007004e086c1098311061607b406c83e10b3e029e053876884370a3c10d8025016a03143d8868f12ca084c97587810f8a3612113c05d195108862e98dd483fb1bdc7ac41ef8c221c720e9c01d0fc907361ae81cd08c2074a0e6c461237e11a434b81ef004a46fc0e641ef8e2e3b949a741d38d3a39f20e6c43d035506c61ff840516b906aead48d68831b063420083ff20ad06369118405206905f657d901082cf39c41a8413fa52a3f6208ec4691cc103c6078840107f643aa08ac7fd0b0a1efa082c02f2969040e15487c90b9903c67e483f31f9503a602280c729490396959892480f70bcc03d835681c341045d3407b85e6038435786d50e1e03a4072846d00f618d2070c2f30d5e1b5438780e9069a0c2c146804102861eac072930f03f6261c13685a1009603c464587350fe6178407040f180420af412a40e98f5607ec074830b1d7a01a4071879505161cd49fc824c81d30b0c5e4802111c9039617990430f560d3418782f30b8e1abc0fd926d002e322c39a84430e523af43288435296503265408dd4814f009437b88bc812316fc3c5860280bf1d7c3ac87530b86017c22186430ca210fc0d280910d5e302c034933d0531024602f875f087e069492a80c9014e0242064c0070b861d4c3ac875f0d5a4d3461195631255029e02087530eb2017c22186510b862f2c1ab930f1ba902463a9805f0ca2190c14b87530eb2017c22185c30ca2190c284925f0ebe10fc9289255008201a414486d327720d441948437207e280202fc041000e170c31e8cb50525010636a805f0ea6001c0208639102e190a020c05f000e1d4c3d58041121e110a047c84d229a09648de404180be1d4c3af86cf0daa1b5c3d580690082194414b40418f12001c61187ed0c2e15540f380bd16fa50cc08c817900920104266808d8c8e111a045c0070cc501d6219891b0672) (q (ReplayFast.packedGroup 6 0x1f4c30a405b806601e47d8862900b61122019c4350842408c019901e80f3406c21f843d084e409c811901f0b663f7c6ea826d1ffe0d743a7835b085e00fc834900c80674fb421c8437007e3ec481384ab0066062c0438dd504ae173403c87c920422114ab6938709fa005c9f940ff8772236202dc5bf0842016c46c85dd1f2a4d3c301405b8d3a016c212902680b7406c23c88390f7216fc4518ff301fe258430181490bba407416b92cd204212ec28b957080a7108c80f869d0b7e228c7f981f1203611e441c8845010e55b4208860f107a227442187d30f7216cc01b83b31b2203fc4b08603029237542e585dd0e4e095c446901d10fe378c4988e9f089e113402992cd02e207543cc87b7029e1bb402d4079822601e2119c5bd0466163419a939700361a7412a80d4866b16f41408275087a1da2119c5df0e6a16f42c689591322181a118c28d0a1908865438a7f06ee28720f5c5970b3a163c48f8f7a835b07ac15481ad207907ae66981ad194a0ddc5a841c38d4a4f020d6ccfd013e334c3d389fd03c20dc449a80fb1a3e097c10082311565027e66a80f7013d06860a18da1007d067e2ab956f008211fa07bc46b11f1027e55a84dd033e2d4c07b8391013d067e4ff834303c215546a3879d076220cc3ec819f00da0784967419f88be348207bc34313fe078407b87d710620e4419a83b11a8e0ddc1c48d450f2e329c6db8c5081ef03dc4ff409f93fe33546a384dd013e2f1c9d98377194d02a62338aa501ba2a5c2368ab50bda10c4458882b07aa2abc37a88a711064aa411a865b08a60f4c228840911ea06ac084810d020202a43ee8ae7156637ecaa588fb0642221c53781bf02b200542929359033e2d12027c04f019b2c0c4f440a98f661bd418881eb0885013e543869d01e602a4027847081531a7466a85ed08be32e4663865901a62a1c27684df0e56333c3ea87d910ba22c4361926707a63364aa581b71291013e079869d053a117c34e8471289219cc07783e30d3a4c3c02783431435013e238825703b601b42f681a109ba1e9cade8dab127625744178831019a080442788051132097c119867f0b6a02a404e85ed07a625d422a84490a4a496c3f58407194a0d1c1be804e8153137423880ef0ce601b42f682212502117421080a924b640e41f99030815309dc0ed806d0f4e56f413f88ef1b5624ec4ae882f105a20c409480330ee2195c0c58b0f035a03341008805104e2264054825f046619fc3e881a5162a16d43ff81c306bd068650d8a86832711142e2844100bd05fe2c483bf0342258a065cbb301962e8a05ed23f20aa0ff491540058c920014ae040858016050a02fd3c30349001623689df087611b404a800514d2017c04283551d7a083405e846b15d502f61858007012a0dac5e78d3a810b02f402f846d012a0014534930f06961b9c0bf8085178644a451a84370c8d0216236800502fe025453480bd0696017c987846d12663af413b800708ce127c2cb952b11da1cd40428b9f2a7d021675e827708ce02540428192893f1ddc3c080070432244449085c505fa4abc24f417f9476252a05ec46d012a0014534834d062602f417388e8817b02f42368095000a29a41a6830b00be41fa05ec05f0285026e1bd873515a9017e0f380bd08764ce402f86bf08da017c4708b571d7a4c3c21d943302f202f40d2843704ee0bdc2338085a6b605fa02fc0bd1d7a038c21d81a5012a109404d846d000a29a4003805f0c9602147bc820f0416412c1aa40859d7a0d5c042904a800b147c23580950f06501c0c38ebd05121a1c13b930f0a8602f4212843b086e3c94a748031272a00147fb8b0f0fa215ec30987ff1d8e2e6c0ff451f8d0e3af4144930f012a042421d8ae88a1b47acadf8a66855303042b582a884bf097c0b145098bea23aa280c91900e601c44d744fb9ea61b9c7318b61252d0fde1fb8ddb20290fde1fb840323bd13e61908463197e57c467944f7944e285a22ec42708b9024e18880928183191415440b1818202c474242e585ca15da276ccd71972232454344d38de216942c7859722fa160c3438bcc88b3004c00d820b10150fc62698b65099e2d6a1d0c5b522310dd660982c0863717749b74265823650120fdca3929ea2f4c2738bc6833718443174197962244720c9cebd04ee11b45ca8a6904ca1f1c18d8374822f1d542ac40eb9ba23462059c2f102360e840fd400b821213b408e819b285a009400584f708e1002e05980070326065c0228707001635344148c3f2796045c22c943d07e203aca13834c89ef031c21392811d7903de03680f689db031c14e442da96e10b226bcdf104e913367ce82dd22fd0b5616a881a898f115422444c58e6a10f47d344a587120e1c4db4497894a38d407a4097812e2ec213fc343092d09963ac827e838709940e14029837e00a2248c777092108c61a1823082e706fc0b943978f4e0e5a082c03d020911ce010847289871a2ca8a43bd88da0ef2260c63f0cd91286582829c83f707ec60c449d85921bba24bc1dd1311124e00386b4814b1ddc05244918f062b6a243c5bf0d8d05ce0ba8172890b0c84538448398723b8a15dc00705751206003866086eb127c1ba447f8ca2346c05d936924a24954a2e876282ef5594ab540018d7a1e642f6847f0001033e0bb82b3248901ae03580cf2855) (ReplayFast.packedGroup 6 0x32e231846d255233d463b8bf3040609ea054cced2552119a051c23500fa118c235846d015211dc06580a309d6347c23382a701ed035e26f8d29180a0a9c6a840cb815211ac65f84eb19a502a611a846308d6042c5548a9d128211ac2368ac9151a29249548815110620ac45393a107f210c2051c46d153a32fc5fb8d0f19e649ac4c040878216423203ec523086a1084231846d076e01f404385c11ec626140df81b7038e007cadf8521014601240b7804f068602a2051d387010f042c6ea807d0e424fb437b846b08c60edc6749327086a10e421084370202043411c949f0a36021c6e7862d021610d45ac408784721c849f68205039e1abc4b7834f0d3623c40c2407d88d6118c1da9402805700ac1908437021611b4527802b086e042c606810b086e00ac115822f1fd900ae21b846308d6042c236802b0e06181c1af835523520c2c738402b86be073421c8421086e042c23680f300fa46a401590571f7a3fb482380870146035c1648efb1fc5028e12b95ef0fc100ae085843700fa118c8d491bf039a10d421c842101e6063c01580a322d645748b391570b52021c3e185d107fa11ac3e487cb0f721eeca1c8ddd0bf212ec32c95070865028e21b843900fa063c01581cd084203cc11692412466021c0658187052a028a065c437084201f41169233039a490421c818f021646a4231846b01e64f9c0658ebd04ae25f414ac7d10ffe0a52065c28d05023a3c065418fa0ee08b4855407d887210dc085846d1ec601f483b8fbd043e421a03ec1cd0b82108421b810b01e6063c82d8fed208e16e404393c300fa3f520c7c05f08da3d8c21a8437031e459c10f91a480bf170421a843900bd063e0d5835f20da17b421b846308d64f9c0c780cb06c60d9c1b58073298213e21b5ca17151a03b4295861d15150d9e23694dd19810d8e23593e70bda11b42458a6308d611b40398a25159214d407b40cb88da07ec33f80cb1166572c7a5418f886e07342368f6306fe11ac9f3846d039a10d421b828d0ed2063c3a68af316822dac2848b3086bf10dc085846d06be293c901435f821610dc46e41cd886e042c0e69027003e194c90141cd887210dc085846d09a2073483b90ab045a3ef20e6c46d09a24fb40858421086e03cc1af81cd20ae3fb482385af010e01f20e6c463086e042c8d491bf08d611b40b08363245a0fec0e64363886a10dc231846b08da10141168a9f152a2a7454291670cb215bca7e435fa0ea441a1adc6590cb62fea19ac6f5004d0cb6680801f22a10c9e5b886f7003e50ba191d23b08de09a45ce431d81fa0d5a0a4c44902924e2a176c0491211010e902804320510b9e16f90b30962454a16bc69d22350b3e30282df00c20bb486942b9820a07fa129c41d04a507067fd817f0e9646640e08347056353bc21541f1801649220e0c745068e3fba0b7c8ad01e9053e0a7835905d63f020a7c2e905da3fba0a4c6252bed04be0978af914220cb457a412f825e285c1918a12825f0ce41938b08803f3dfc34e801e81db2a4c5178399142d02fe40e8a84815f405c0a140a590061b32048d357025a04bc58040898a6614dc2788a1c803f007c14d80af0e1a1c4c2df808908d62584048800f014a0b9c0a48618814b16fc00f80af014a0a6c0448603001e1c4c04880bf01da05bc39193871cca053a0b7c519270d053e9f682f91b0903b600f829b0b7e02bc04486030e26024423580bf01da11243aa83c50293141c0a440ed8112007c14d80af017302fc7588274811f236422340898e2616fc30180910e6a361438980910e6a16fc30185dd0e1a25849688007003e0a6c08580a5015e1c8c0138089077a09b41b3824706c60be49f6846b08c63e340868101089222bc2ac801308160f9446c4089803e0a6c23187130e1a16fc4b092d10c06177401382cf0592024439a911b003e0a6c08580af04ae1c8c0a780ed28ce025c05c8275086e10ec044862d011e0ac42008446829f16fc30185dd0e261c344b092d1004e024439a801f0536029405792570d2a03262358971088d02be39180c8814b1c8c3869305003e16fc98788a31baa498c18e81bf02ae054c05286d705660bd414d80af1dc602240a4c68903ea13c4a0d40a58e4616fc451860324c61c4c04887930e6a361200fc70d0e261c8c2df801f029e05243de930f1146180c88d8dd51282498c18e85dd036e071c14582410f261b5c3a080a50791053e0348289213d007e391930f1baa16fc30189410e2602444518961003e090439f828b038206e40e392451c0a495c79b81f10e46375416b804702de09d4220814e83e31c8c6ea924524ae09042df861b0572126c023843704e9007e391930f0b7e180c2ee8941001e228c389801f0f26495c163947f0dae005c1e2938703e20b5e39180332112140200fc723261e16fc30185dd1282446c38980911146258413b801f0e1a0b5c01983350552121c36b87330a02009c0bb81430eba00fc1748600866b1c8c98780330b7e180c2ee8941078a0f2480b827085af16fc30185dd0e26121436b83c503e30f2c80b83c8829f168c48e84da82270fc426c40ff8b6a3d6a03cc26d0efd016e32c92ef272500b601690b280a74f64332403380b610ec813803300f23ec407f805280b700cc80d80791f6200dc6ea82572046129c02d9027084a03fc80f83c71086))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc146846b0056020c566802327ce0d0c60485091a2500ae23180230142020cade8831113211ac03b8257015200ac67940a98106008c23587cd29b50286235839114450226041802308d64f9c0448a8d1596582432c846315510226044846b29450226011808300ee11ac1a493e708da02246f085f51f85022623586590cb602241468c06811311ac27a8088810711ac2368ce108da008c2358b630722358a03bc077004611ac7c0407797b2008c041838f00ed020e0418a3d09e22ee2041c023136e11b40fd85370722118c5d18ba50bea1d8203bc0ed00c6399c1cc84f11989018e2788b208047008c0318ae280cf1fac2718a8480c7018c01181e7003211ac08581091dc650440bc8ebd016e09dc233800525622b7443082270e4608b41f5892c80c7001401181e70032042c0058007027604f406f8ebd00c601dc0d1806702f205d40a44077827a001c09d80df08d6065403b834b02b631ea03bc13d000e04ec06f80230216002c75e827708ce0bdc00281e700320d5403b807d0646337c24882850b3501f6235892c80ef002c1aa802302163af413b846705ee00140f3846b1722444446f8ee71459018e011800508d6048466f892c80bf402c1bc8c608047017c0cf80630d2a042c00c83e500fa01dc151802301c645fa011c0bb00be069421d819f00c63b8c0bc81e702160a3400c84d7004606746d380fc80fb02ec02f81a50a4a042c23583e524b6018c771817903ce4d74003801915be0a342058e612b3a008c22b815e80ef02ec02f81a50876108c031810b08da03cc03980770bea13ac07b40238046135c05b819d130e3a0a03bc2c920ae3eec82280111fd5018e05d805f215a1a54031405f803202ec02f801f08da181c03b808303ce4ce4292810108d60f9403e80a08107135cadf940680fb001c1238b89014901de02f8c4b0176079c011828d04ae0b2403181bf24aa0cf403b807d0a9a020a050c46b08da013c07b84670fba142492d40838b1611b488d843b001e181c00f81ab003211ac085935b0e822974adb8bc30b22070203ec0bb02160a34236911b04aa020c625843b001e007c0d58257003203cc30185071b7a4c445e183e5127e3fec7b38591214901de02f80bb00c6495421d827480c711b488d810b003202ec56f81e7051a120c39e8173298a035202fc05f05e2006408580cb04de454400380bb0202079c1468257030e0b24079806312160d545c080f51712020c03b94e9014201f203bc17d00ee3ea2031c019021609bc8a880bb15be04040f38023051a095c0c382c908d603cc0548195088e05f43238fa900c6028404183ac815302ec0f380f480bf0514085801908d602a402f414582160a3409f40f5a672234a071d59d1fb1032e085801901760a3423584d71fb204fc054d59d011902262318cf280fb21fca65405f82163f62015c35b11e50066231807d003206aca3e8723070641b4304871100560c446fd834d255e0bf2015c07d08d60064391805f27ce40ec9c3801728fa06ac2f68321086a11b455e80f508ce03dc32d8de10865006603e802b069a00ac21c843708d6042c054846b011201f401580cb0e1e52f46b48019086e10d4009810b051a084cad440cb86aa01f2015c07d08d600ac1a58e608057022400c83cf00fa118c236802b01960cec38a828d075d032e044807d0642118c235846d00f6067c73b93e7088e029455f8a8901471424233402b88d624b40448019079e57e403e802b0872118c1ab8715014601ec3678e7721061e8475e40a388da1b941d792830f79022600c804900fa10d421c843708d6028c888954d0112032c49681a511ad032e235843500fa006402480a3086e4444aa68d69021602241a6802b08c60404086828d0246420c06584470e921e1a065c0e30195048e94b8e7702b628ca071c07d021602241a68019009210d42358ff706ca0c2c6fd8af68197022421a807d086e0c8421c842108d611b40798fcd1ff217d4af2408980fa006402480a3069610dc085843908d60224054cb911259022600c8049086e10e403e8435021a069417e80a306964444aa68017002a108413a828d0246447c49b85211b36022424780f4814710dc18e4019aa02028c936858b00fa042c9d684350842118c8888019069602a437a9545054247643428ff7095612a41ac40a9814611ac05240198b1e162c1a686f70152362c07a94610032103407192ea81534a5c73b91852a89028e936858f0b1601f408593ad064210d4210846308d6119c13b80a3237e4bac10a83d91bf60074185950122222ebc25f8fa3028a251c4ce855a814711ac730810b275a49b42c7858b086a10e4210843708c64444aa6808903ce028c9ca935b12e6420c03340a3a75a10d421b91112a9a0224231926d0b1611b42c6846704ee19d421c8d8f11e2444c534408988da01f407b8467064210d4235810b27ce3fdc6b4804d0112142466940879546286454295e1153901f6235807d08c6021c1db84330d9a02a42234087887210dc2358087014609d449640a983ca11b427184670a1203da051c0a30152032c0b7c4e71375032e05f80a28153028c11a807d03ca1ea4054847708c60ec44168831110622640b780cb148505be236816f14961f34522416f88da4aa42848aaa815301f405184f109ce1ea40f2823508c60ec441688830151) (ReplayFast.packedGroup 6 0x19e01380c880c7004c085806700c601dc8d44063821a0404011828d00f600a4008959d02160064033864700c6004c08480270c6a24a43be819511a501de009810b002201ec011834d00ce01dc146810d02020424013801908d6021c047c90b02b63d7c4b781ce810f10cc0bf874f07161d2c7c995e480f7019c2358c1480ef0c843908ef280cf008c146801108da181c03380770642186c24286f717b901de033846d0046181c008828d021a0064085807712162e041a6807b24ba021c7f2840105b1021e0858013010e1d2c7fd4087804e00442358a6509e2316a03dc01100460a34033807712160d34013846b249a2f54af2874f188101de033802300220a3400c846b021611b4219897f00ee118c0c080d71316297a03bc02708d605fc219801100ed019e2368023001e0044031810d02020424009801908d6042c77f8a6b12de073c0ad830d1202023c08680230022018c084801308da003c0808a6b12de3bfc0e7815b0969018e0318023051a04340808011003211b403380870f8201ec30d824f001e260a043c063021a0404084802700220d342318123115a1234460407b8e423bcc3e04067821a0424013801118fa4e048404063804e008c00880192562018c34a8c7c80c7006495880112102009e008806706ae008c14687ab0046004c01384230ece1cd405c4027800e018c033870f0d9e1b5403d82990cd6018c0208011028611ac03383210a4a021c38782990d9e1c8c00c810b0a9652c40138c47088d021e04887eb107501ee009801902121122033d50100c6008c68d8011003211ac085810902020434146801f19d2050c36787ab0dee1bd430d895b130600fc04a83dd21121fac5a6818b02a9018e0098c5d00c60c8403387ab0e3d019e03180111de5018e011956f0022004c0a187690a4a4bec03180190216040408687eb07ba0d5c1a8850309222cbc36e806700e6534a031c01108d6018c04a846b0022018c00983570a06207a031d56f0047008c008846b08c62b8c04d8063008201ec0b340638126018c57183210fd61494043409b95c611ac00880130046018c04983210fd6149404d84a50ed252cc4a589928127024c5714095828600fc048c0910255024e008835708c6008c008801908d6042c049870f00f61c8c05080950c8e46fc8b940a18e46010438787ab037e06dc04a86470136244a04ac041176e3f7461d40938026008c043855714ce004404d408780261da4011406388d6020c5d680230026006404381090aae018a043c01108d6020c67c8c2c810705bc05f407d81361d9a011c02307ca2c32031c44924aa043408080130efa4cdc66f402380460044235953100fa0e1c1ca8a9309e23392011c109002211b401180632bda029c009810b00e6265a031c023002211ac0ef846d08c654bc03183e11859018e00888d0804700442358a3680270014a8080130022018c01186a90e41004e21d80630046043408480052a02004400c846b02160a34320864f000e205c041861b1fb22d64ace821322fe004c08c804c81071c842078fb511ed018e2368651047e18f43259501004600141d340238202025423681ab0b7a228c14580230ca23af2011c43b003e025400880190046050c5854023884a06ac086810102125404011939500c6020c09288ad0ef24954265408380c65404235801f0022125cadb804f1ad21b34223807787164a82031c46d129d008e00f80052b7d004600880230dae5402011c46b00ee24b40088023000a11b40318607156e1cd41a580772236001c5ca81eb02121da462e888f04a618ec086801502ba26642a78463062101de0118005021200440868101051a09d462e8769172a11b4031860722362f0c1a587350922118c0494063804600140088c5d097e5402011cae32a02004426983a5004500ae3268d0880472de4008c077051a008c0418063068600445268391141d004604180630056196c1a1802308d64f9c0088463010e221c2fa8e4114e9021e1a1832b0a4a288460f876d030610249bb900b10be29b2031c083004611ac9f3802b0022021c050846300c614dc32d87a50ae2221c44082250bea220c9808cb681432a4c2788a74810f020c190802300222bbc5f88a4106622f841c28be322922fb426784668107008c23593e700560044041804d010e138c051408780c614dc29a8cd88107004401587a5004611ac9f38571110a22643f58083010e139c92d408399262904273846680c7018c50b402b8022008c236808300560226273809e8107020c01180770642273c23683f51635020e008846d00460c0c0158083004600442368303005602242798ce6811357842798b68810713cc6b3402b88da289456895e1151d0046231808308d600ac6728799151a008c595808900ee332432c80110c5232fc2fa867b114e220c26f8cdb01420a344b340a1a9be0e14646401188d600ac664808319ca1e64546808900ee0a345f7801106423c4465f85f525c6229c44184df26020b8c66d401188d633245f78109151a0b2408580a10022409c0398cbe802303743cc846b151a042c0798cbf0bea01cc971805b1f6222ac0088b8a814311ac6648bef01ba19643cc896d151a25a40118b2b27ce00641a5832d18de259c06d814b101e080c40888151106183c0d988211056229c0b6817128320c240e186828057)) (q (ReplayFast.packedGroup 6 0x163c2ce81a712921ebc0db81c315810416144801d011e08642ca95590426069c0828697000a4c3c6ea824104be17ec002828d05b607da146c72115810a26144826f000a4c3c7ec808f0d2e0014303800f003e56fc7604289800a3aa46ea408f8512023a145c697019609c40c54289800a0a245b8845f076e2b02144c005064e381a13dc43b0aed023e0478697000a074c327827b114626147c281bf036e071c4808e071c2a087213dc08f000a1c84130864f0c82001427d940284c300147a7408fa61e1a5c00285c3003e1abc13081c90dbe4c9c9f88795011e062c1388f850b3229cc0314271841a018a130c0050ca2375212fd2c702e9096e2128956839f05cca8881ce817f19cc07780be80eb01d4192847512350956034806284a71eac3b3411f823e073a128c54d11e1041615f8587058101e6551806d023100ee56e8079044d00b601d81050059001e17986d7000e018a03cc22d043e128a008c0111e75001e003807881b7004406d40bf802202fa040c0110101019e0088066804300440104177802205da0d6c0110359093e008825e848f0044154423f800e12f211cc00719f508ce00383de837b00440de422f80220f22112c0071835087600888728007001c001421b8022318a0ebc01103ad02ae00880aa842f001c7bc4205800e38ba0fcc00703f1080e0088a3083fb001c48641f3802212820f6c0070ec907ae00385fc83cf001c0f941df802225aa0e9c0112b81073600383188387001c69741c18022342a0d9c01104e106be00889bc835700448f541a3802227da0d0c0111389067e0038e2a833b001c765418f800e1bfa0c5c007111106160038816830300446c1417f800e197a0bac01108e105ce00881ec82df00444d7416d8022275a0b3c01113a1059600889dc82bf00444e9415d802227520aac01113b1052600889a6828f00444e341458022269209fc011139104f600889e0827700444d4412b80222732092c0111369048e00889e6823300444fc410d802226b2085c0111409042600889c0820f00445014101802226e207fc011136103f600889b281ef004450540f58022268a079c011135503b600889ea81cf00444f6407d80fa2b52072d147045a481206fc8a3003e08ca06ec2ad15a60e746a440199fb2007c06e902900323fba06ed1910561032606488fe8197004414e407f8f6237547089327051e07f2029c43d00a501e61ab8355118e12f2029c6970ed211b403f8053019601e434b8fa70e6a007c230902b269e46fc32386dc80a7283421c80cb0d3a00941a987ad08c2014c34b80dd0b1652cc7d387350182191c1f681d31ac9037606580250f5a1a5ca5986e281971b5c08e407980a6031c75e40538d2e1eb40658669087200943de800706ae131417986db1f4e014c9ec892b00f2231c1aa40cb851e28346ea40c188d2030454294c1197d030600880cb01ba0c8406080ab08d227cc54e8b3b00da037c3eb883107620e2431b834b1875030606e83210196004423489f3153a01b42308cf301a6238c48186370182344a071c01102ee238c61a40dd819603743d18469002227cc54e893b01a22fdc1478f7081bf4b3c2308cf281bb032c06e84691a21037606f86f70e022b02065c0cb0ada3d0406e8446819715b473086f701960c8406fc69d1c21032e00887a901b61fac299867708c2032c06f8cec81b7036c4fc40df81e6238c3f585330a010376060869d0dea12fc708868f0642252c3f58733281e2d542938b3881b72a8c53a806d11c633dc2328d6881af076c54240cb811211b44f740c9803e32ba044c0c9170e032c48b80888193032c06486d701120356235855118c9032666080890aaa2a7c0648c3d06720682065cd15153d032666080c91a2e02242aa8b3d071a0ddc0fd93b31935022654f80891a1d032654f809f0192139c68740c999821e7422f8cf5153e0c84235847d13e902fe34b845f10e502ee0028fd881733cf417f40a99726543a053c26105a9029600885008103002c04040a381ca230a050c6cd014a2bc4223409b9d4e13da049d2c9004e1ff42c286fa80ab0ea402a409192ee4e642019208811f00146ea408d9f623ffc12d8fde810f051c01f82e905a644ba03dc5b907410086010801501ce090c14e4067964226fc6d58b3c80cb09a4128406380220a6a011d30f00460b9c8618077045a018c032806700f64d041408c0e80f71f1c033c07b010e0c4c033828900225122043c07b25624d04aac8289003a019c9788abc80cb1b9c1738077045a018c03287c700f71c641ab40658bd211ecacf821700ca2b9437392f71ea601dc9588e1d088612443e382cf000a104c0bb8107051a41ac515407785be53e481b4067a562387435884430a1e2332031c2df1f2d008e10082e7043e0b7c9878022804f099c3a580fe804753e48cc4019843a3ff2009c013150a32fc0b28886802752bc6f040118022019c28380228023004c011828d0022018c00f810b027d0046031801f0032042c4bf864700c6009c0088d8508c60fa2009c06700c6007c011828d021a040408480270026004400c846b02160d5c1a6871508c6023c0d7808c80cf018c00f80230212009c00980110032042c03381bf0ef625bc03b8fd906ae0d34387831e80ef567410d4067821a04040e78063003e008c14680110216019c0ad834d027d) (q (ReplayFast.packedGroup 6 0x108c44e901f0c1e0b2a037c3c30d7a10f400c80378c5200dc33b801100d309d406540378c523ec474a901b1fbe01a47ff80370b66567c03786330c624ae43a18581205200cc812917f112e4ea43818ecc80df406c450884111b23622034c0370b66040c723825d030e0b2409883da80cb08b48ca405b80ca30bc612806902be01d457c81d501523094614807515f201a40328c2f0026276c2f8805b2ad230b202dc15f00de309400989db00d20194617879f0be2027400480d3060a1544224840900b501be612815f01a202542a880b900ea294c41d814300de4c3c7e840d1984a057c03a8af903aa019461780a900d102e604a8c2900ea2be4004852f0a7230ac0c88c3281532b646194095985201d457c815f00ca30bc03480d3185a1e9429a80f881170f4c6f64075985201d40328c2f0aaa30cc3cc815f14a6076c0348935184901d652984e7185901a66138a53184a13c422f8c2c80cb30942348c2d09e2294a02bc01313b5015676d81ec808305d42109280802700540098297019608c40314013802a00143b4852514ce1cc43978041169e4c3c190805705921c0c3a18247222207ac2f680630196095c06f80690dc209b40188055014a1544211817309222e74237923b257e4e3c03287fb0b0a183444e86eb0c66004c90a405580ae0014020930f002a299c3b48b4f0e5e1cc40f580632222032c06f806904da01d422586e104ae34041238525000a0c8400a87430aa2108c0b9849100aa06b411084f124b5004e200801280d3058c03a40578082005402b82470171015e00a800520a101564f28eb717b638848164041802a091c0d58a670ed2317497d87350e5e1cc4020930f2b7e44440f58173069a032c03180df004210d40ba843d01de29ac0a1804b03d9010606a8015803e015c045930f00aa01a436a86d70f56005402093270aee06dc0bf8781060a032c031834d041a0c7c96f803a80831b5c082805504a5005600a808b02e9005605d80550f561d9c04586d50e6a1ccc04a801513f6032c0e486d513f602ec4918055261e1b5c0208ff7015207dc40f4015802a4eb204ad3270daa05fc399805701164c3c03486d700821eac0b98063069a2454138803a8117015434b87ab0ece1ccc39a80530dae0104045818b04ea0dea045c0550d2e1eac3b387350dae01049d6801506f6015434b87ab0ece1cd4029828f039101fe03f934e80eb15440ba40558d9e1b5402a808b04a9015602a855100821b5c3aa87ab08861bd44a5879500d201d423a809480eb1b5c03a40578dae01040a140558daa1d543d584430dea01a436b804100aa12941b9838904922c5c26a820680ab1d543d584430dea252c3ca80690daa1b5c020805504922c9c1ee812f06fa135453d40558daa1d543d58443030a1bd44a5879500d21b3c36b804106f61a8411a8625049656b402a8393025e0f7202ac9b716ea0e8c09f81d7171a2ea45d580d102a205c402b805510de3d0a034c6d50dae01043d5821d03c601a407d8b25165e0e4c12480e081f7086412484a480d31b5c004821d0f56463c36786d50116027c03480fb03c601040ec8109164a078410c87a7094a4f3c9d98b5083b31b3c36a80690116027c07d86d703c601041c48393165e03345d393b303b206b20f1c21d0d9e1b5436b80410f562bfc614838d06ee2e1460e824900121d9c29293b303c509263ca8443075609240c241e3989e05b4034808b01f6027c0ecc1e303b1087636b80410e6a087457f8c1d06ee30a210ec7350dae0104597821986e60e2458a41f78dae010410c81f718a9086636b804106e60e2458a84e30db9081e1b98389142907de36b804109ce28441bb8a50812f56bc04b40d783c2035a019c723006500a60db802883cf4c3c82d41d384ae2e420e6c41915a907263a993d28207098c08141c7865e37aa0e1c2cd05b1069e4cd8f7a83171a5c59141158b6a4afc08a938e82b71d2c8cc415980e2049205fc25703a502ee05086970316056c0e9826f0c82193c05d801f017e253c0f340bba61e02840c5815b02b2071c34b80bb043217a42f1821c831702840d3956309961be40c581d2834f4c3c00281a71baa0014320864f09f5069e0d3831b04c1069e34b8005034e253c39040bf92a602fa0d3d30f0012007c36880bb237e0a2c12d40c381862b7a05fc00505f60022047c24d04b1002604780090d2e253c03180bf02e9023e00481050d2e00140478c6d285d023e703800980121a5c0314009a61e00146ea8105086e0a440028721011e1a5c12b826f04e600c492689db23061c240ff87ff1082069c3288008834f1c847c9864714e64ab419491f11b7e4092082c6970196194419d801f0d2e018c0d385c30d2e0724082825e834f00149f887b3040d04160478005255a170c0828641039a0c5c73181b7038e0cec34b8005034e007c9f8821c834f1ecc13d4105811e1a5c0028dc316ae0a2c931408f8d2e001404781a7020a0b0c15f8b2d0b1e1acc0fb88a303860a540df84c90519070e0e1808f020a2cb400282c30b1e1a5c0fb88a30e420a2463d42958b1e165c34b81c906dd0a260fb808f020a0b0c359858f0b2e0afc0d388d5099235fc0df828106dd07de04781050586165c5968697000a07dca62872083ef023c08282c30b2e0014987936f1fb1070e047810505862cb400286b3285e) (ReplayFast.packedGroup 6 0x1ab40fc40c3844e01dc19a8b98800f495caf4827880071544404865103220c140018e3104da1122001c7af101219443b3872f0e624f64a59819127660f0422f83050aaa001c11f909b00061b74aa283e9261e191a003c8090ca20f043d787670026072c003858b0aee06e40db8731296609d405a80c5018619e42e78ac0800f1cc40034117967e2cdc2708a18822b0904026410988be332a083c74f0e9a079a082c25700a903ae03c85f701d5040e083809f19b23b84692408f84ee013203ccaa314ea04640448cc52a5a20cc3ec81db00f24b3c67b8bd908be344a00dc01b011d01a600d8068800f006c00340fb803609c2020c01b0081004600d80108113006c04440678036019a010c01b0041027e00d809e81f3006c0d640ef8036093a075c01b01d5038600d81fa81bf006c1cb40db80361ed206ac01b0379034e00d822e81a3006c10d40cb803625d2061c01b03e5030600d920c801f006c00740bd80364e7205cc01b163502ce00d8174815b006c65840a980363112051c01b159d025e00d8a60812b006c62b40938036317a03fc01b1aad01f600d8a8e80c7006c5b440618036359a02ac01b0195013600d8062807b05fc313909a807705cc2b2403185a20182014c0932351006e00d811c804b0d5c7c28c7a80371a5c012801b111e09d4234892c80374c3c34e807f0d3a1ec43478031050211848df8029261e11a434b83d90886188c01e803b01820d3410982151966030c00d801d0b2e4ef4968848f03fa028201dc0310d3a0a0401e8461237e4c3c34b803b171d00f63d8868f07b2110c014869d004a10d40d293ed222100ee014930f0d3a118401891bf004a00f43a5874f0c8e10d40d293ed017900c6014930f030e1a7401d8031007b00a412384691ad100c634b91a9004a53a413586772b52108c21a9151006205f440380550362411201dc69d0d2e00a498791a9004a53a41358fd90642091c0c3868f0f6211a433b80c1007a0d343a5874f2b520b240488423086a153492d87bd05ee4544018803b100e123c7638fb3021e4ea43f48161205900a634e868f08d2009434b8677012a0134987807d00fe252c8a8803100523fdca7491a90846025c0be81b104d2015482290331ce61254826850f022d025e34e930f00fe01340148ff700fa1c3c00a868f0f6211a478381f480531a3c03e869d012a4c3c03f894b0e4e0c8400a804d08c211a410091bf0c8e030401e8a35051e08540149563012e1faca6d4097846e32fa03ec69d0f621c6c37986f1012a4c3c2308e7d0c8e1c84190958f009a1a3c23480250d2e00c411c85c924b6182c01286970cee008c059934d24760c8c5ce875717ae35aa026ca0d0d2e1a7429280a3012a0094224868f08c21ec402691bf1cfa4d3c4a58621015201f434682f3012d02a601286970892188414780a908361cfc9e840a9804a1a5c0c58274814700544a1404d8d3a025432384690099025634787b10026028c3de85c70dca4c3c04a843508d20d2c0b9869d0d2e00940e9801308d202846b4892d2b520a3c5c040a38d3a11a4ac780a0812b1a74987807e81271d2c048d11d1506065a02ec07900e6056202ac401080a01c483d921280a7028c04a922880a301cc0794025941a0092021c30f0f09009634e8024807b331468987a901b5009e005885900a90096013802508720d54060817d08d21a5c01e88e704ce063201ec4610872009401383550182191c8df8357087a11a402980c7016a031458e8bc10306071c120803d0a5213d4510403d86ca0242017cd410121009e0128469015a10e40138e5d004e1a7434b934f212e3e742668b8f04da2dec33b8229045640cc01e825c804f10e41368257269e425c013802f003e1f04049402f804e4d3c84b826d04ae010c9a7909722fe0a3c0298ec501820852013d34f051e014c34e80271d8a00ba013d34f212e0a3c1368027005f4bac0638920804f45fc12b934f0066014c33b85950b2e178c2f380510036017410880c7132a3c34752845d083e10f43408027005d01460228213016a0142021c043007e024c25c9126805f00cc34b91f3228a37dc863822d240e007c9014027a9fe23f48fa913b1dda00bc0134093805a00cc34b867705c202a404991471e0244ec890874b0335024e33b80b9012647d205cd3e10d3a47da054d1f3228a37dc9f040a3880a0fe481c409587f6414a047c0630196023614095fc80eb06243f187d123ca04ca037c74905de01ba01bd30f006700cc80d8037086e409a01bcfdf0c5200cc80d928900ea3ec401a8037011a00fc176843508424034811901f05a23c8a046c03320360234019901b06ba108480f408d886a408a01bc037055e40a403a8fb1006a18a49448033203610d4210920f0736407a01bc03320360124814947d006e409403a8fb10c524a2472587fb113a00cc80d85b50e961084946901e80eb00cc21c901a80df12dc08a4037859249cc0e14033806e409c21d8033205200dc8139023096601bc164843f1fbe023c1a34033806e409c21f806f1fbe0b24019902507fe4ea40b5825702420232037c0370012409a01bc3c300ea01bc81186291fbe3a5401b8907003101d603790231fbe4024133874f00ea028c1a38f151ffe0bac33b8e1b003101d603784a7204501be03a806f095a40a203ac43d00de40a47d88a77107a)))) (q (q (ReplayFast.packedGroup 6 0x17cc0d1406b84da08941c083d108b1018e1c5800680c30e2c03c405780720132028c5152a2100e61408fd8800301c4000807d261e3984001804d00aa001c01c834300660d5402885f501d60e441bc8063019e02b2028d30f0002001c7308039068600cc1aa830100fa00140ee800301be013413b82c91efe257482b8feb040201ac02b806100a203da035c4df0216014403f4057800a415c15282f30e964162028c1dd06862574477806b1b56175495f87f9041100e6001800701be015c05181e1126a117c5564001a61e39847bf85f7007241640008033000a415c27a874b000613a455c40019cc20d1400040399cc2000c01c800700a254ec1c8809a807317dc03e82c9261e3dfc0828033000a0bdc17990571fd63f4c80a85b5007204440ff87ff0fc613a427a813480fb4c3c0388ef306ae00ca039c36125ad01c6038807300ad01de1eb912680a7038412080b880a301540288321066639740298077255a4a5c128945880ef4c3c7bf8e630c8e01340c984391245014e7c28ac080a34c3c7bf8321018e014471a80f51fb101467bf930f1cba0ccc1908647076a117c73040078106000465f800701f213ac546404f82a6055c11290ac800f528c000c001000e048c0368a84800f01c402840018002245c0034001800e013c055808b00fa014c000845f07e6129c0668ded198d013e02a930f0aa6151403e80530bea001c00083c30f66000c026804f00ee117c21e85750c8e0264064811905ee3f4c9b384af1649026604c8a7280ef0f0c03b409984822c7a03bc1c50f66117c32391110f1d013e9878545000e00041e1800f003e013c2448106809f007c2a28007000201dc027408b80fa014c2fa800700024c3c829801f20aa12b40274053800e014c48b8b2080a7000c03c80530a7232e2029c007020a2e8c65c804d030e000c000930f150a04b402984d5197607d41208f0d01fa032203bc3c300ee0714a5b800f26b5014e7e8814305924ea47f44007800e330c03e80ed000633ac3cc8a9103b624d4084400780fa014c27a845f000d014e54284e9150d001e09180d719864be465b4001800e022c2108575037206d43d980030186000426181bb0b824e1c9328017157a147407f4001a61e0004003808b08be030c84184210aea07a43d98003021a1c6c88886f11f46362c04c8cb919a2014a086d30f0002001c045845f0186420c21c84210aea07a40da8003275a005ca4f851d1f722c845988b25165214b402940c3800e4c3c000808b087210dc22f857503d206dc001954b237e032c7dc95a91661022e00384350b45001e000930f00fa001c81985f50246035c08685a31972117c2a28cb70116030a086c5f51f9207a49978a84800f4c3c000801f00ee013a000c001001e001c2d1810d0a8a4d6a086c001261e001c2d18435003e041e216804e800f0004a3e800681ff0f14073c05511520132003c07d261e00042ba81b703a20b5c8188055003e40dc3d9800308be001c07f90350e92039c5498ccd09be37b41498cdc81ff00143278232800f048c03c8cb70f321d243ed4001800207a40da87b3261e01f4001857501fe043471a93ed0e4244440e2800706da07d434485f520a6137c0838cdc821b4c3c03e8003206640c42fa8055009a01e45908531197a37940fa40ff8f66463476a8b7080031ecc987807d0b4610d481985f500022a141728cb909aa32ea000c07d261e168c21a90330bea048c06b800300f2366409487b318d62a149a3814b006605a4002834d0fce40d417b8001206d01f604f808909d601f207ed30f252e10d41a6822705ee10b2011c02300b503d6491804c81e7131c05940e38b824f0c02d40d185f649340124095812e0252043c2f9010e0092054c2fd0049025e20b80b2812717d47f5405b85c20bfc0124057812603cc02b80f50722016a049c093024a000c07f816f09ca03f2049c05701ea0e44079405b8026049202bc057004a03cc02d838b0249016e086805b01fe091c27780fc80af015402b83e70249016e001812500af015c0c080fe80af03cc1bc813b071e321c0a2402580b6015c0f0802501260d0c04b87a708be025c02b8a55126a295a049c05701520344071808900e2024a071c0570f4e17d407140d188be0092054c02508be047402b802501a201c404989170241024e02b80250006024c87080a88243015c0f0802500061e9ca9687f518920e4457e411d86ae05dc01b405782da0524275815c804b015c0128a5909e230da080d327003e56fa02bc11d020a00940908057028e4e24445883500b64604a964057804a015c02d81211de61faa02bc05700b6048404780250176004c097812b02ca1fac1bc810102cd04be0908025023a016c0f2930d111620d4047812f2b7a28fa097c121004a047402d81e5261a222c41a952d00ae004c05d81010686287a080c32128e2090430d878108e61164112827480af0484012811d00b60794986888b106a015c080952d1f16004cade81388243009427289db09ce14cc0098a6480af015c02d8025030e139c09c405780ae1394012411d812e0094273809e812b15340bc81a50a3a22dc224402599c630ec04a85f502aa048408e805b009a1e9c0f088e312ba310c10080ef209e004c0128352824305540368a5e823b297c02d8155191e01b401b41198dea55140018f190dca) (q (ReplayFast.packedGroup 6 0x760048fc11bae3f9a00ac025002a0bcc00e8275013a0c84003804d018e00bc0098cb3006600d60d981a11b5602e2019c0d90576083c35d402f84ea031406380b5009a0bcc1aa802f006221c405593d903da03ec2138038806300240d980c11fd500be06280b5033a0d5406c802d038d005600a8009003a0b9c052401d887209d200ac0091fda3fac7e08fef1fb61c14258874b09fe22d445d927d0fc6023c3088257047a08ec44a800d0776001a004c01d000a0054004802f0061002600e82c9001100c600e8005086e02fc05d930f1fb201dc22f82bd275100be00f80d0805b5384026401d803a0152010c04106a9007612b8015261e007413680b5018a008404380d10d7a007c9f6802d059201dc00c93a90002013416487df0fee49f400a930f04ee016437383f7171e07bc5bd402d802a009401680308043007406280c704da095c0108033002600bc03c8007064202741c8820300cd00be21c82c9002a4c3c038802f0e460bf401a834724f210b201ac015261e403c81a9001014e40da017c34b05924c3c323843d0dce00bc03284a7068d00ce00e802104ae0b2400093a91efe031c00a804d06aa10e4032820b01b207d40018e608043007401080c7000e004c01282e9017a06bc1c4838b04fe28a2010c01d004a031c7bf81430041007600a930f003a034413a801f00ad00b60198229005900ce987822b045a00ca00ec257261e09d400e8035059200449d48043008e004c03c806501361c8c0ad404784ae0b249d480111efe0192021c2750022007498780170086004c026807904820a1412280292b522bb42a681f48087005c13a80350022007400a930f009a090c12294e906aa0a9402182f70b8e01ac1028189009e045a021c017002a4c3c17e8029009201e401fcc5d03d900d600e8357002601e413a804d048250d2010c01521ae08b4010401d84ea095c00a800100260074008804d04820a140038035002e1c8c007860905fa3a44094803d2c06153407980d2807b014c0d0827f0d1100d698782c90e0653a48d48035257e1ffc3fd889d007a0bdc035898d09d601d201ed30f2352024401483cd24ed00760008275009a09041428245004a004c00e81cd15da245c04a40398da600ac01e4031a61e0b74019402d85a24752010c015261e0ba41688fc4803b00541758030802b0074357802100290076010801d04ca00841b08024802b00747ab801527b5008601084390039008602a8257261e0084178924305920bcc00e8017000a01ec0ff87fd1126013413a824101ea024403591a9005253a46eb806f17a23fdc01c8001005a000c03c402d809a0a14120930f003a00e41aa830f005a325c06d80430886143c2898c4c80730074987834b28fe10a4626402d85e64c3c00e8017000a00a4048804d050601ec1788173005a0d5415b830d023e073c0288511189900b616487030d8a2662010c04d003a005c9878fd9086e248a00ec01d007200b4010803900aa013400e80091246007c02d811b018e4922016c01d00720024012801f005a0d8422d8c6900d100b698782eb003100862828f74803b0414010803f06aa00840038039003e0bc401183210bda0074100809f03be02943d3895c803b004c01c801f00420bc4011800505924c3c00e93e100f246643a5809a803b00e4007802100aa001c3888013007e4c3c00f80051a020b2417882b90ffe1f8c011802d06420134038801d048203bc034809d0166245c04f8dab038100761639085021e00741cf8c17030e04dc078403fa61e00e400f8021000a340416482f105721fec44e87fd1126008c185834b00024f848cc817b01350086010804d261e375401c801f05fe3dfc0d38e1502020dd4a38804712425562010c2b3009a4c3c6ea80070072007c7bf80131c2a1bdc1938459017600fc046802112bd00fe0d98c1f006500e60828055007e00e40128005009a4c3c1a6830b05d21954035811b181607c420a406ba61e020a01fc055007e00e417882f300460134003930f000a454416482b90ffa224c190829f06aa1c0c035809f03be52a4417882101464f8403282010bf605341838c7881473e4c05184fe80d7049c05b8de528fd00fe9878039000a454416482f105721fec44e87ff10820bcc185834b235201940488029000211e474f93e109722b5c2138fb2807301540268039007e046c00480ad1816090413a806b249102b60128007261e0cdc01982eb01c900e6164803905ea01dc1a3930f08ae12bc11582291fa502ae438829908461304249403985921c8400080390e424c3c199807700664f8425680e480731c8400082ff056602ac026930f007201dc0b58287062a03a4253827516b202ec0018195163902ae16493e100ed028e7c9874b03190196051821f00c9028e9878ab08107020c116898e81374c3c81a821f232d00fe01282dd05d200fa03bd30f00ed0266159832f037e0da2010c04f062a008410b408b83d2154caa38546810742ec864821f1fa5011e02680551912039a020c18f03d9005e02a801f01c60104a3e944d0106009400b80cb0f9d005e04180050b820134007804724da005c20a82c481073dfc2e0808280833dfc2e080e30082020e21c834b001e001413a804d04822e7c9364041808201e403180248083000c02680cb00810086010804c80ff29e41c88a1280fb) (ReplayFast.packedGroup 5 0xcc00a800500063dfc00980090e32003c034802b022a18240208e90802b00140018009261e007c00b8023014a053a004c0050006003c7bf8017002600540148009001601a401581150c123a4404b854d089100a600280031efe245c004c00500063dfc014800f002a0d04009801f002e00b40408045124249e42408009073d00b600a8129000a000c7bf8013000e095c03481150079005600a80c7002a0014001801f01523dfc00987190e2201a401582510f0900560028003003e02a400b80231efe004c98785ed064200b41cf80350206029400a402d800a000c00b801f00464c3c13e802d16690056008874b002900ee164803a807b00f4026402581160092021c0990049010616480ae804f0b24013403f88b2013201cc0b1004900d6077804c80670b240424031809a033c012400980122e72017c2c9067d00b60048f0280570a14026402986960092010c009228500760049144802b00247f7401180123fb2006c337000d000e98780090022008400682c902fa0ad40018247005600a400e85c7002900ae004817d086a50b2001c011004200347308009059205f400181e90676007400580492c1630fa008c0210022091c03c8063001900a64a294612786012445b82230b16067c1f740218022004c00680210012001c038809301790086008801323a2003200ec14f080a01ca00ac2c9258206a424e401197ca003602a930f0012009400682f105ee00540408011235253a40cc802901221a8c01094cb05ee0044014812904ae0134120801d002600ac48b8d68805700f4003401d809a0044000801c804312b4365401d8486090417b8029003a325c03c401d80920bdc1788355007e00c200ac009004a003417b82f1002a46a42a18199014e024200ac00d004a09d4005809d05ee0bc4190804d002a004c88888cb006a001a00ac04d050e00340128275008a002c178802d090200c4001817302810036004801d004a0054136801129d246a402680d50482090c142802f02fa532c23c8839108a00340098aed129613f48248ec70a26145c0d28add073d0036004802502fa53a48d494cb08f220e440c804b22a20bcc006802b004100360048007004a0bcc0cc94e904ae00c40c3887f06aa003418082a505560de406e402f809a0a1412080d5002209b4017801315da0944344839f09d607d2017c5c705e600bc0198003086a32442858112806700245f480c12176458424c839e805f42b41028354803b002400a826d002246a492182570052024400e817d05ce532c2b38ae0803b00540128011009a0904048802905fa09b4a7491a920a200bc1a5947f00ba0072017c00100f1))) (q (ReplayFast.packedGroup 3 0xde41c88203190e29f4036813c80170014009800900f2001c1a1800f190e002a007c00706863942002c013001201e4003930f000602ec0028037003a1d2c1c880190036080a002c01300f2001c9a38343000a00c4005c37914f900260048007000601c401b80130016321c02f86f7007e00e4012400b800e0d0c0098689022a010c805839126ed0026003800300e200dc1a1832b261e004c05d80110012006c00c874b1ad10026009868900fe04540214005800e0d0c71e4003800a000c7bf871100123a8400a800f002e002c02280271d7200ea00bc00f002a001400180091d4203d4034845b054a0282007c0150012) (q (ReplayFast.packedGroup 1 0x40178008800f00140018007001a00dc038801300c10016001800500023974004c0891efe00dc03e8020800b004c0018007001201e4002800b006e) (ReplayFast.packedGroup 0 0x1540018005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34177 : (runProg 6 (evenMask 217) (s34177,get4 s34177 0) p34177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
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
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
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
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h44 h76 h82 h84 h88 h94 h96 h100 h102 h104 h106
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34177 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,Z6783,(R u1 Z3 1)⟩,⟨Z917,(R Z4887 u106 106),Z7684,Z917⟩,⟨(R u44 Z1833 44),(R Z5492 u106 106),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2695 u84 84),Z6080,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3758,Z6924,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u88 Z1156 88),(R Z4997 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2107,(R Z5637 u106 106),Z2107,Z2107⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6211 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4114 u76 76),Z7162,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1341,Z5111,Z1341,Z1341⟩,⟨Z2301,(R (R Z5772 u100 100) u106 106),Z2301,Z2301⟩,⟨(R u127 Z3063 127),Z6440,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4584 u100 100),Z7324,(R u79 Z659 79)⟩,⟨(R u30 Z1508 30),(R Z5329 u96 96),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u49 Z2514 49),Z5967,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3253 127),Z6662,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,Z6823,(R u65 Z28 65)⟩,⟨(R u20 Z974 20),(R Z4916 u76 76),Z7765,(R u20 Z974 20)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5529,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2743 113),Z6108,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z268,Z3816,Z7000,Z268⟩,⟨Z1236,(R (R Z5019 u76 76) u100 100),Z1236,Z1236⟩,⟨Z2144,Z5686,Z2144,Z2144⟩,⟨(R u49 Z2920 49),Z6242,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4254,(R Z7190 u82 82),(R u65 Z447 65)⟩,⟨Z1394,(R (R Z5138 u96 96) u100 100),Z1394,Z1394⟩,⟨Z2345,(R Z5820 u106 106),Z2345,Z2345⟩,⟨(R Z3121 u108 108),Z6488,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z720 u94 94),Z4726,Z7387,(R Z720 u94 94)⟩,⟨Z1553,Z5362,Z1553,Z1553⟩,⟨(R u113 Z2536 113),Z5994,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3270 63),Z6707,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,Z6857,(R u65 Z63 65)⟩,⟨Z1051,(R (R Z4955 u76 76) u96 96),Z7852,Z1051⟩,⟨(R u102 Z1967 102),(R Z5550 u100 100),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2789 102),Z6148,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z290,Z3861,Z7056,Z290⟩,⟨Z1283,(R Z5045 u76 76),Z1283,Z1283⟩,⟨Z2229,(R (R Z5714 u96 96) u100 100),Z2229,Z2229⟩,⟨Z2984,Z6286,Z2984,Z2984⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4374,(R Z7234 u82 82),(R (R Z507 u76 76) u106 106)⟩,⟨Z1410,(R Z5156 u100 100),Z1410,Z1410⟩,⟨(R Z2372 u38 38),(R Z5848 u106 106),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3175,Z6560,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z748 79),(R Z4761 u106 106),Z7451,(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5397 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2570 113),Z6023,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3325,(R Z6731 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3686,Z6889,(R u65 Z128 65)⟩,⟨(R u30 Z1085 30),(R Z4976 u76 76),(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5587 u96 96),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z2826 63),(R Z6176 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4046,Z7112,(R u79 Z331 79)⟩,⟨(R u30 Z1301 30),(R Z5081 u106 106),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨(R u44 Z2252 44),(R Z5747 u96 96),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3014 u106 106),Z6338,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4522 u96 96),(R Z7280 u82 82),(R u44 Z580 44)⟩,⟨Z1490,Z5186,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5868,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3224,Z6599,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z766 15),(R Z4839 u100 100),Z7604,(R u15 Z766 15)⟩,⟨Z1789,(R Z5432 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2632 113),Z6044,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3417,(R Z6754 u82 82),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3521,Z6790,(R u1 Z8 1)⟩,⟨Z943,Z4900,Z7737,Z943⟩,⟨Z1871,Z5505,Z1871,Z1871⟩,⟨(R (R Z2699 u84 84) u100 100),Z6091,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3763,Z6931,(R u1 Z213 1)⟩,⟨(R u88 Z1162 88),(R (R Z5006 u76 76) u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2130 u106 106),(R Z5657 u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u88 Z2889 88),(R Z6220 u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4134,Z7171,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1366,(R Z5116 u96 96),Z1366,Z1366⟩,⟨Z2319,(R Z5777 u100 100),Z2319,Z2319⟩,⟨(R u44 Z3087 44),Z6454,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u30 Z688 30),(R Z4652 u106 106),Z7333,(R u30 Z688 30)⟩,⟨(R u30 Z1512 30),Z5339,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u49 Z2524 49),Z5972,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3257 127),Z6670,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z35,Z3602,Z6828,Z35⟩,⟨(R u20 Z984 20),(R Z4920 u76 76),Z7791,(R u20 Z984 20)⟩,⟨(R u102 Z1955 102),(R (R Z5535 u96 96) u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2753,Z6119,Z2753,Z2753⟩⟩,⟨⟨(R Z272 u38 38),Z3827,Z7032,(R Z272 u38 38)⟩,⟨Z1254,(R Z5032 u76 76),Z1254,Z1254⟩,⟨(R u44 Z2148 44),(R Z5692 u106 106),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u113 Z2940 113),Z6254,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z459,(R Z4270 u96 96),(R Z7198 u82 82),Z459⟩,⟨Z1398,(R Z5143 u96 96),Z1398,Z1398⟩,⟨Z2351,Z5824,Z2351,Z2351⟩,⟨(R u63 Z3127 63),Z6536,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4739 u76 76),Z7395,(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5367 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),Z5999,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3274 63),Z6713,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3645,Z6862,(R u65 Z70 65)⟩,⟨Z1058,(R Z4962 u76 76),Z1058,Z1058⟩,⟨(R u102 Z1975 102),Z5565,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2795 102),Z6159,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z294,Z3875,Z7065,Z294⟩,⟨Z1288,(R Z5051 u76 76),Z1288,Z1288⟩,⟨(R Z2238 u108 108),(R Z5728 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2989,Z6291,Z2989,Z2989⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4426 u96 96),(R Z7248 u82 82),(R (R Z511 u76 76) u106 106)⟩,⟨(R u20 Z1414 20),Z5168,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2378,(R Z5852 u106 106),Z2378,Z2378⟩,⟨Z3194,Z6567,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z752 79),(R Z4788 u96 96),Z7465,(R u79 Z752 79)⟩,⟨(R Z1735 u38 38),(R Z5401 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2593 u82 82),Z6028,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3372,Z6738,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z141,Z3725,(R Z6901 u82 82),Z141⟩,⟨Z1095,(R (R Z4980 u76 76) u96 96),Z1095,Z1095⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5597,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u127 Z2841 127),(R Z6187 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4070 u76 76),Z7117,(R u79 Z341 79)⟩,⟨(R u30 Z1305 30),Z5085,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u44 Z2256 44),(R Z5751 u96 96),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3018,Z6347,Z3018,Z3018⟩⟩,⟨⟨Z586,(R Z4537 u96 96),(R Z7289 u82 82),Z586⟩,⟨(R Z1494 u94 94),Z5190,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5886 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3228 u94 94),Z6615,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4852 u96 96) u106 106),Z7632,(R u79 Z788 79)⟩,⟨(R Z1812 u100 100),(R (R Z5454 u96 96) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2636 113),Z6055,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3434,(R Z6760 u82 82),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3539,Z6809,(R u1 Z18 1)⟩,⟨Z963,(R Z4907 u76 76),Z7744,Z963⟩,⟨(R Z1894 u38 38),(R Z5514 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2707 49),Z6098,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3773,Z6944,(R u65 Z227 65)⟩,⟨(R u88 Z1224 88),(R (R Z5010 u76 76) u96 96),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2135,(R Z5661 u96 96),Z2135,Z2135⟩,⟨(R u104 Z2897 104),(R Z6226 u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4147 u96 96),(R Z7176 u82 82),(R u1 Z414 1)⟩,⟨Z1375,(R Z5128 u100 100),Z1375,Z1375⟩,⟨Z2328,(R Z5784 u100 100),Z2328,Z2328⟩,⟨Z3106,Z6460,Z3106,Z3106⟩⟩,⟨⟨Z693,(R Z4668 u106 106),Z7342,Z693⟩,⟨(R u30 Z1516 30),Z5348,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u113 Z2528 113),Z5981,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3261 127),Z6695,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,Z6844,(R u1 Z39 1)⟩,⟨(R (R u20 Z995 20) u24 24),(R (R Z4942 u76 76) u100 100),Z7812,(R (R u20 Z995 20) u24 24)⟩,⟨(R u102 Z1959 102),(R Z5540 u96 96),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2776 u38 38),Z6130,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z281,Z3831,(R Z7041 u82 82),Z281⟩,⟨Z1260,(R (R Z5037 u76 76) u106 106),Z1260,Z1260⟩,⟨(R u44 Z2152 44),Z5705,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2952 113),Z6262,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z478,Z4290,(R Z7217 u82 82),Z478⟩,⟨(R u20 Z1402 20),(R Z5147 u96 96),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2358,(R Z5839 u106 106),Z2358,Z2358⟩,⟨(R u127 Z3152 127),Z6546,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4747 u76 76),Z7422,(R u15 Z739 15)⟩,⟨(R Z1631 u24 24),(R Z5372 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2546 49),Z6008,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3295 127),Z6719,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,Z6873,(R u1 Z92 1)⟩,⟨Z1072,(R Z4967 u76 76),Z1072,Z1072⟩,⟨(R Z2001 u40 40),(R Z5569 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u102 Z2799 102),Z6164,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3886,Z7081,(R u15 Z308 15)⟩,⟨(R u30 Z1293 30),(R Z5055 u76 76),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u44 Z2244 44),(R (R Z5733 u96 96) u106 106),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2995,Z6312,Z2995,Z2995⟩⟩,⟨⟨(R u15 Z531 15),Z4482,(R Z7255 u82 82),(R u15 Z531 15)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5174 u106 106),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u102 Z2388 102),Z5857,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3198,Z6579,Z3198,Z3198⟩⟩,⟨⟨Z758,Z4814,Z7486,Z758⟩,⟨(R (R Z1762 u100 100) u106 106),Z5411,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2597 49),(R Z6034 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3378,Z6744,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3738,(R Z6907 u82 82),(R u20 Z160 20)⟩,⟨Z1112,(R Z4985 u76 76),Z1112,Z1112⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5605 u96 96),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u127 Z2850 127),(R Z6196 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z349,(R (R Z4084 u76 76) u100 100),Z7134,Z349⟩,⟨Z1317,(R Z5095 u106 106),Z1317,Z1317⟩,⟨(R u44 Z2260 44),(R Z5763 u100 100),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u127 Z3045 127),Z6411,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4550 u96 96),Z7294,(R u15 Z622 15)⟩,⟨Z1499,Z5314,Z1499,Z1499⟩,⟨(R Z2478 u40 40),Z5956,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3238 63),Z6620,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4863 u100 100),Z7649,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,(R Z5463 u96 96),Z1817,Z1817⟩,⟨Z2664,Z6064,Z2664,Z2664⟩,⟨Z3464,Z6764,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3553,Z6817,(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R (R Z4911 u76 76) u100 100),Z7756,(R Z967 u84 84)⟩,⟨(R u102 Z1905 102),(R Z5521 u96 96),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2731 113),(R Z6103 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3808,Z6980,(R u65 Z239 65)⟩,⟨(R (R u88 Z1232 88) u96 96),(R (R Z5015 u76 76) u100 100),(R (R u88 Z1232 88) u96 96),(R (R u88 Z1232 88) u96 96)⟩,⟨(R u44 Z2140 44),(R Z5668 u100 100),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u104 Z2902 104),(R Z6231 u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z437 65),Z4174,(R Z7185 u82 82),(R u65 Z437 65)⟩,⟨Z1389,Z5134,Z1389,Z1389⟩,⟨Z2340,(R Z5788 u100 100),Z2340,Z2340⟩,⟨Z3115,Z6480,Z3115,Z3115⟩⟩,⟨⟨Z710,Z4688,Z7361,Z710⟩,⟨(R u30 Z1520 30),(R Z5356 u106 106),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u113 Z2532 113),Z5989,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),Z6702,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,Z6852,(R u1 Z43 1)⟩,⟨Z1044,(R Z4949 u76 76),Z7841,Z1044⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5545 u100 100),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2781,Z6136,Z2781,Z2781⟩⟩,⟨⟨Z285,Z3847,(R Z7049 u82 82),Z285⟩,⟨Z1267,(R (R Z5041 u76 76) u106 106),Z1267,Z1267⟩,⟨Z2156,(R (R (R Z5710 u96 96) u100 100) u106 106),Z2156,Z2156⟩,⟨(R u113 Z2958 113),Z6272,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z485,Z4310,(R Z7226 u82 82),Z485⟩,⟨Z1406,(R Z5152 u100 100),Z1406,Z1406⟩,⟨Z2367,(R Z5843 u106 106),Z2367,Z2367⟩,⟨(R u127 Z3163 127),Z6555,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4754,Z7444,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5381 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2550 49),Z6018,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3318,Z6727,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3668,Z6882,(R u65 Z117 65)⟩,⟨(R u30 Z1081 30),(R (R Z4972 u76 76) u106 106),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u104 Z2010 104),Z5582,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2814 63),(R Z6171 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4006 u96 96),Z7106,(R u15 Z317 15)⟩,⟨Z1297,Z5076,Z1297,Z1297⟩,⟨(R u44 Z2248 44),(R (R Z5737 u96 96) u106 106),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3006,Z6319,Z3006,Z3006⟩⟩,⟨⟨(R u79 Z556 79),Z4502,(R Z7264 u82 82),(R u79 Z556 79)⟩,⟨Z1447,Z5179,Z1447,Z1447⟩,⟨(R Z2397 u106 106),Z5862,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3214,Z6590,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z762 15),Z4822,Z7588,(R u15 Z762 15)⟩,⟨Z1783,Z5418,Z1783,Z1783⟩,⟨(R u113 Z2621 113),Z6039,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3397,(R Z6748 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3746,Z6917,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1150 u24 24),(R Z4990 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2096,(R (R Z5610 u100 100) u106 106),Z2096,Z2096⟩,⟨Z2860,(R Z6202 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4098 u76 76),Z7144,(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5104 u96 96),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u44 Z2264 44),(R (R Z5768 u100 100) u106 106),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R u127 Z3056 127),Z6420,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4566 u100 100),Z7303,(R u79 Z648 79)⟩,⟨(R u30 Z1504 30),Z5321,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u49 Z2509 49),(R Z5962 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3249 127),Z6628,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4867 u100 100),Z7658,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 Z1826 44),(R Z5481 u106 106),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2668,Z6071,Z2668,Z2668⟩,⟨Z3489,Z6776,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,Z6784,(R u1 Z4 1)⟩,⟨(R u20 Z922 20),(R Z4888 u106 106),Z7685,(R u20 Z922 20)⟩,⟨Z1834,(R Z5493 u106 106),Z1834,Z1834⟩,⟨(R (R Z2696 u84 84) u100 100),Z6087,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨Z194,Z3759,Z6928,Z194⟩,⟨(R u88 Z1158 88),(R Z5001 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2108,(R (R Z5653 u96 96) u100 100),Z2108,Z2108⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6212 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4116 u76 76),Z7168,(R u88 Z391 88)⟩,⟨Z1343,Z5112,Z1343,Z1343⟩,⟨Z2303,(R (R Z5773 u100 100) u106 106),Z2303,Z2303⟩,⟨Z3071,Z6444,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z660 79),Z4638,Z7328,(R u79 Z660 79)⟩,⟨(R u30 Z1509 30),(R Z5330 u100 100),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u49 Z2515 49),Z5968,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),Z6663,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3578,Z6825,(R u65 Z29 65)⟩,⟨(R u20 Z978 20),(R Z4917 u76 76),Z7766,(R u20 Z978 20)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5531,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2744 113),Z6110,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3817,Z7006,(R Z269 u38 38)⟩,⟨Z1242,(R (R Z5020 u76 76) u100 100),Z1242,Z1242⟩,⟨Z2145,(R Z5687 u106 106),Z2145,Z2145⟩,⟨(R u49 Z2921 49),Z6244,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4258,(R Z7192 u82 82),(R u65 Z449 65)⟩,⟨Z1395,(R Z5140 u96 96),Z1395,Z1395⟩,⟨Z2347,(R Z5821 u106 106),Z2347,Z2347⟩,⟨(R Z3122 u108 108),Z6490,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4733 u76 76),Z7392,(R Z721 u94 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5363 u96 96) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),Z5995,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3271 63),Z6708,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,Z6859,(R u65 Z65 65)⟩,⟨Z1052,(R (R Z4956 u76 76) u100 100),Z1052,Z1052⟩,⟨(R u102 Z1968 102),Z5562,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 Z2791 102),Z6155,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u102 Z291 102),Z3866,Z7058,(R u102 Z291 102)⟩,⟨Z1285,(R Z5046 u76 76),Z1285,Z1285⟩,⟨Z2230,(R (R Z5715 u96 96) u100 100),Z2230,Z2230⟩,⟨Z2986,Z6287,Z2986,Z2986⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4378 u96 96),(R Z7235 u82 82),(R (R Z508 u76 76) u106 106)⟩,⟨(R u20 Z1411 20),(R Z5165 u106 106),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R Z2373 u38 38),(R Z5849 u106 106),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3177,Z6562,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z749 79),Z4764,Z7452,(R u79 Z749 79)⟩,⟨Z1712,(R Z5398 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2572 113),Z6024,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3326,Z6732,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3697,Z6898,(R u65 Z129 65)⟩,⟨Z1086,(R Z4977 u76 76),Z1086,Z1086⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5588 u100 100),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z2834 127),(R Z6182 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4050 u76 76),Z7114,(R u79 Z334 79)⟩,⟨Z1302,Z5082,Z1302,Z1302⟩,⟨(R u44 Z2253 44),(R Z5748 u96 96),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3015 u106 106),Z6340,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4526 u96 96) u106 106),(R Z7282 u82 82),(R u44 Z581 44)⟩,⟨Z1491,Z5187,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5870,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3225 u94 94),Z6600,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z767 15),Z4845,Z7611,(R u15 Z767 15)⟩,⟨Z1791,(R Z5443 u96 96),Z1791,Z1791⟩,⟨(R u113 Z2633 113),Z6050,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3418,(R Z6755 u82 82),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3522,Z6791,(R u1 Z9 1)⟩,⟨Z960,Z4903,Z7738,Z960⟩,⟨Z1885,Z5509,Z1885,Z1885⟩,⟨Z2700,Z6092,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z221 65),Z3764,Z6934,(R u65 Z221 65)⟩,⟨Z1181,(R (R Z5007 u76 76) u96 96),Z1181,Z1181⟩,⟨(R Z2131 u106 106),(R Z5658 u96 96),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u104 Z2891 104),(R Z6222 u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4138,Z7172,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1369,(R Z5120 u106 106),Z1369,Z1369⟩,⟨Z2321,(R Z5778 u100 100),Z2321,Z2321⟩,⟨(R u44 Z3091 44),Z6455,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z689,(R Z4657 u106 106),Z7339,Z689⟩,⟨(R u30 Z1513 30),Z5340,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u113 Z2525 113),Z5978,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3258 127),Z6672,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,Z6839,(R u1 Z36 1)⟩,⟨(R u20 Z985 20),(R Z4938 u76 76),Z7793,(R u20 Z985 20)⟩,⟨(R u102 Z1956 102),(R Z5537 u96 96),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2768,Z6120,Z2768,Z2768⟩⟩,⟨⟨(R Z273 u38 38),Z3828,Z7034,(R Z273 u38 38)⟩,⟨Z1256,(R Z5033 u76 76),Z1256,Z1256⟩,⟨(R u44 Z2149 44),Z5694,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u113 Z2943 113),Z6255,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z471,(R Z4274 u100 100),(R Z7199 u82 82),Z471⟩,⟨(R u20 Z1399 20),(R Z5144 u96 96),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2352,Z5828,Z2352,Z2352⟩,⟨(R u63 Z3128 63),Z6538,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4740 u76 76) u96 96),Z7396,(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5368 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),Z6000,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3291 127),(R Z6714 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3647,Z6870,(R Z87 u82 82)⟩,⟨Z1064,(R Z4963 u76 76),Z1064,Z1064⟩,⟨Z1977,(R Z5566 u106 106),Z1977,Z1977⟩,⟨(R u102 Z2796 102),Z6160,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z300,Z3880,Z7067,Z300⟩,⟨(R u30 Z1289 30),(R Z5052 u76 76),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨(R Z2240 u108 108),(R Z5730 u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2990,Z6292,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z518 15),Z4466,(R Z7251 u82 82),(R u15 Z518 15)⟩,⟨Z1424,Z5171,Z1424,Z1424⟩,⟨(R u102 Z2382 102),Z5853,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u30 Z3195 30),Z6568,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4789 u100 100),Z7466,(R u79 Z753 79)⟩,⟨Z1736,(R Z5402 u106 106),Z1736,Z1736⟩,⟨Z2594,Z6030,Z2594,Z2594⟩,⟨Z3373,Z6739,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z148,Z3726,(R Z6902 u82 82),Z148⟩,⟨(R u30 Z1096 30),(R (R Z4981 u76 76) u100 100),(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R Z5598 u96 96) u100 100),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u127 Z2846 127),(R Z6188 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4074 u76 76),Z7128,(R u79 Z343 79)⟩,⟨(R u30 Z1306 30),Z5086,(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨(R u44 Z2257 44),(R Z5752 u96 96),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u63 Z3025 63),Z6402,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z618,(R Z4538 u96 96),(R Z7290 u82 82),Z618⟩,⟨(R Z1495 u94 94),Z5191,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5891,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3229 u94 94),Z6616,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4857 u96 96),Z7643,(R u79 Z793 79)⟩,⟨(R Z1813 u100 100),(R (R Z5457 u96 96) u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2645,Z6056,Z2645,Z2645⟩,⟨Z3452,(R Z6761 u82 82),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3540,Z6814,(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R Z4908 u76 76),Z7745,(R Z964 u84 84)⟩,⟨(R Z1896 u38 38),Z5517,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2719 49),Z6099,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3774,Z6970,(R u65 Z232 65)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R Z5011 u76 76) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨(R u44 Z2137 44),(R Z5662 u96 96),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u88 Z2898 88),(R Z6227 u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u1 Z415 1),Z4158,(R Z7178 u82 82),(R u1 Z415 1)⟩,⟨Z1376,Z5130,Z1376,Z1376⟩,⟨Z2329,(R Z5785 u100 100),Z2329,Z2329⟩,⟨Z3108,Z6463,Z3108,Z3108⟩⟩,⟨⟨Z702,(R Z4670 u106 106),Z7358,Z702⟩,⟨(R u30 Z1517 30),(R Z5352 u96 96),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u113 Z2529 113),Z5982,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3262 127),Z6696,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,Z6845,(R u1 Z40 1)⟩,⟨(R (R u20 Z996 20) u24 24),(R (R Z4945 u76 76) u106 106),Z7815,(R (R u20 Z996 20) u24 24)⟩,⟨(R u102 Z1960 102),(R Z5541 u96 96),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2777 u38 38),Z6131,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u102 Z282 102),Z3832,(R Z7043 u82 82),(R u102 Z282 102)⟩,⟨Z1262,(R (R Z5038 u76 76) u106 106),Z1262,Z1262⟩,⟨Z2153,Z5706,Z2153,Z2153⟩,⟨(R u113 Z2953 113),Z6263,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z480,Z4294,(R Z7218 u82 82),Z480⟩,⟨(R u20 Z1403 20),(R Z5149 u100 100),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2360,(R Z5840 u106 106),Z2360,Z2360⟩,⟨(R u127 Z3153 127),Z6547,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4749 u76 76),Z7426,(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5374 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2547 49),Z6014,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3296 127),Z6721,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3663,Z6878,(R u1 Z104 1)⟩,⟨Z1074,(R (R Z4968 u76 76) u96 96),Z1074,Z1074⟩,⟨(R Z2002 u40 40),(R Z5570 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2801,Z6166,Z2801,Z2801⟩⟩,⟨⟨(R u15 Z309 15),(R Z3974 u76 76),Z7097,(R u15 Z309 15)⟩,⟨(R u30 Z1294 30),(R Z5056 u76 76),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u44 Z2245 44),(R (R Z5734 u96 96) u106 106),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2998,Z6315,Z2998,Z2998⟩⟩,⟨⟨(R u79 Z550 79),Z4490,(R Z7256 u82 82),(R u79 Z550 79)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5175 u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u102 Z2389 102),Z5858,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3208,Z6580,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z759 15),(R Z4815 u96 96),Z7568,(R u15 Z759 15)⟩,⟨Z1765,Z5412,Z1765,Z1765⟩,⟨(R u49 Z2598 49),(R Z6035 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,Z6745,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3741,(R Z6913 u82 82),(R u20 Z161 20)⟩,⟨(R u88 Z1118 88),(R Z4987 u76 76),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2083,(R Z5606 u96 96),Z2083,Z2083⟩,⟨(R u127 Z2852 127),(R Z6198 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z353,(R Z4090 u76 76),Z7135,Z353⟩,⟨Z1318,Z5101,Z1318,Z1318⟩,⟨(R u44 Z2261 44),(R Z5764 u100 100),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3049 127),Z6412,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4558 u100 100),Z7297,(R u79 Z645 79)⟩,⟨(R u30 Z1501 30),Z5315,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u104 Z2494 104),Z5958,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3244 63),Z6623,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4864 u100 100),Z7650,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 Z1820 44),(R Z5465 u100 100),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u20 Z2665 20),Z6066,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3465,Z6767,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3557,Z6819,(R u65 Z24 65)⟩,⟨Z969,(R Z4913 u76 76),Z7757,Z969⟩,⟨(R u102 Z1906 102),(R Z5522 u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2732 113),(R Z6104 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z244,Z3810,Z6992,Z244⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5016 u76 76) u100 100),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2141,(R Z5669 u100 100),Z2141,Z2141⟩,⟨(R u88 Z2903 88),(R Z6232 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z440 65),Z4178,(R Z7186 u82 82),(R u65 Z440 65)⟩,⟨Z1390,Z5135,Z1390,Z1390⟩,⟨Z2342,(R Z5817 u106 106),Z2342,Z2342⟩,⟨(R Z3118 u108 108),Z6482,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z715,Z4706,Z7371,Z715⟩,⟨(R u30 Z1521 30),Z5358,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u113 Z2533 113),Z5990,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3267 63),Z6703,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,Z6853,(R u1 Z44 1)⟩,⟨Z1045,(R Z4950 u76 76),Z7842,Z1045⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5547 u100 100),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u102 Z2782 102),Z6139,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z287,Z3848,(R Z7050 u82 82),Z287⟩,⟨Z1268,(R Z5042 u76 76),Z1268,Z1268⟩,⟨Z2189,(R (R Z5711 u96 96) u100 100),Z2189,Z2189⟩,⟨Z2961,Z6278,Z2961,Z2961⟩⟩,⟨⟨Z491,Z4322,(R Z7228 u82 82),Z491⟩,⟨Z1407,(R Z5153 u100 100),Z1407,Z1407⟩,⟨(R Z2369 u38 38),(R Z5845 u106 106),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3164 127),Z6556,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4756,Z7445,(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5390 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2551 49),Z6019,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3320,Z6728,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3670,Z6883,(R u65 Z118 65)⟩,⟨Z1082,(R Z4973 u76 76),Z1082,Z1082⟩,⟨(R u104 Z2013 104),Z5583,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z2815 63),(R Z6172 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4010 u100 100),Z7108,(R u15 Z318 15)⟩,⟨Z1298,(R Z5077 u96 96),Z1298,Z1298⟩,⟨(R u44 Z2249 44),(R Z5739 u96 96),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3009,Z6334,Z3009,Z3009⟩⟩,⟨⟨(R u79 Z557 79),Z4506,(R Z7269 u82 82),(R u79 Z557 79)⟩,⟨(R u30 Z1452 30),Z5181,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨Z2401,Z5863,Z2401,Z2401⟩,⟨Z3215,Z6592,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z763 15),Z4824,Z7593,(R u15 Z763 15)⟩,⟨Z1786,Z5419,Z1786,Z1786⟩,⟨(R u113 Z2622 113),Z6040,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3399,(R Z6749 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3747,Z6919,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1151 u24 24),(R (R Z4991 u76 76) u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2102,(R Z5611 u100 100),Z2102,Z2102⟩,⟨(R Z2880 u40 40),(R Z6203 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4100 u76 76),Z7159,(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5105 u100 100),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u44 Z2265 44),(R (R Z5769 u100 100) u106 106),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R u127 Z3057 127),Z6434,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4568 u100 100),Z7304,(R u79 Z656 79)⟩,⟨(R u30 Z1505 30),Z5323,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u49 Z2510 49),(R Z5963 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3250 127),Z6658,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4883 u106 106),Z7674,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 Z1827 44),Z5484,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2678,Z6072,Z2678,Z2678⟩,⟨Z3491,Z6777,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3510,Z6785,(R u1 Z5 1)⟩,⟨Z934,Z4892,Z7686,Z934⟩,⟨(R u44 Z1838 44),Z5495,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6088,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3761,Z6929,(R u1 Z200 1)⟩,⟨(R u88 Z1159 88),(R (R (R Z5002 u76 76) u96 96) u100 100),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2109,(R Z5655 u96 96),Z2109,Z2109⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6218 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z392 104),Z4126,Z7169,(R u104 Z392 104)⟩,⟨Z1356,Z5114,Z1356,Z1356⟩,⟨Z2313,(R Z5774 u100 100),Z2313,Z2313⟩,⟨(R u44 Z3085 44),Z6446,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z669,Z4646,Z7330,Z669⟩,⟨(R u30 Z1510 30),(R Z5333 u106 106),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u49 Z2518 49),Z5970,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3255 127),Z6664,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,Z6826,(R u65 Z31 65)⟩,⟨(R u20 Z979 20),(R Z4918 u76 76),Z7767,(R u20 Z979 20)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5532 u96 96) u100 100),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2745 113),Z6112,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3823,Z7026,(R Z270 u38 38)⟩,⟨Z1247,(R (R Z5029 u76 76) u106 106),Z1247,Z1247⟩,⟨Z2146,(R Z5689 u106 106),Z2146,Z2146⟩,⟨(R u49 Z2927 49),Z6246,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4266,(R Z7194 u82 82),(R u65 Z450 65)⟩,⟨(R u20 Z1396 20),(R (R Z5141 u96 96) u106 106),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2348,(R Z5822 u106 106),Z2348,Z2348⟩,⟨(R Z3123 u108 108),Z6492,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4735 u76 76),Z7393,(R Z722 u94 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5365 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z5996,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3272 63),Z6711,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,Z6860,(R u65 Z66 65)⟩,⟨Z1053,(R Z4958 u76 76),Z1053,Z1053⟩,⟨(R u102 Z1969 102),Z5563,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2793 102),Z6156,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u102 Z292 102),Z3868,Z7060,(R u102 Z292 102)⟩,⟨Z1286,(R Z5047 u76 76),Z1286,Z1286⟩,⟨(R Z2236 u108 108),(R (R Z5716 u96 96) u100 100),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2987,Z6288,Z2987,Z2987⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4418,(R Z7236 u82 82),(R (R Z509 u76 76) u106 106)⟩,⟨(R u20 Z1412 20),Z5166,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u102 Z2376 102),(R Z5850 u106 106),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3182,Z6563,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z750 79),Z4767,Z7458,(R u79 Z750 79)⟩,⟨(R Z1733 u38 38),(R Z5399 u106 106),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2573 113),Z6026,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3327,Z6735,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3701,Z6899,(R u65 Z130 65)⟩,⟨(R u30 Z1093 30),(R Z4978 u76 76),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u104 Z2064 104),(R Z5591 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2837 127),(R Z6184 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4058 u76 76),Z7115,(R u79 Z335 79)⟩,⟨Z1303,Z5083,Z1303,Z1303⟩,⟨(R u44 Z2254 44),(R Z5749 u96 96),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z3016 u106 106),Z6342,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4527 u96 96) u106 106),(R Z7287 u82 82),(R u44 Z583 44)⟩,⟨Z1492,Z5188,Z1492,Z1492⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5871,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3226 u94 94),Z6607,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z768 15),Z4848,Z7629,(R u15 Z768 15)⟩,⟨Z1808,(R Z5444 u100 100),Z1808,Z1808⟩,⟨(R u113 Z2634 113),Z6052,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3420,(R Z6756 u82 82),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3524,Z6806,(R u1 Z12 1)⟩,⟨Z961,(R Z4905 u76 76),Z7739,Z961⟩,⟨(R Z1892 u38 38),(R Z5510 u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2701 49),Z6094,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3765,Z6936,(R u65 Z225 65)⟩,⟨(R u88 Z1211 88),(R (R Z5008 u76 76) u96 96),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R Z2133 u106 106),(R Z5659 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u88 Z2892 88),(R Z6223 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4142,(R Z7173 u82 82),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1370,Z5125,Z1370,Z1370⟩,⟨Z2326,(R Z5779 u100 100),Z2326,Z2326⟩,⟨Z3099,Z6456,Z3099,Z3099⟩⟩,⟨⟨(R u30 Z690 30),(R Z4665 u106 106),Z7340,(R u30 Z690 30)⟩,⟨(R u30 Z1514 30),(R Z5341 u96 96),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u113 Z2526 113),Z5979,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3259 127),Z6690,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,Z6840,(R u1 Z37 1)⟩,⟨(R u20 Z986 20),(R Z4940 u76 76),Z7794,(R u20 Z986 20)⟩,⟨(R u102 Z1957 102),(R Z5538 u96 96),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2774 u38 38),Z6123,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z275,Z3829,(R Z7037 u82 82),Z275⟩,⟨Z1257,(R Z5034 u76 76),Z1257,Z1257⟩,⟨(R u44 Z2150 44),Z5702,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2946 113),Z6256,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z472,(R Z4276 u100 100),(R Z7200 u82 82),Z472⟩,⟨Z1400,(R Z5145 u96 96),Z1400,Z1400⟩,⟨Z2354,Z5834,Z2354,Z2354⟩,⟨(R u63 Z3140 63),Z6539,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4741 u76 76) u100 100),Z7397,(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5369 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),Z6006,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3292 127),Z6715,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z88,Z3649,Z6871,Z88⟩,⟨Z1070,(R Z4965 u76 76),Z1070,Z1070⟩,⟨Z1989,(R Z5567 u106 106),Z1989,Z1989⟩,⟨Z2797,Z6162,Z2797,Z2797⟩⟩,⟨⟨(R u15 Z302 15),Z3881,Z7070,(R u15 Z302 15)⟩,⟨Z1290,(R Z5053 u76 76),Z1290,Z1290⟩,⟨Z2241,(R Z5731 u96 96),Z2241,Z2241⟩,⟨Z2991,Z6310,Z2991,Z2991⟩⟩,⟨⟨(R u15 Z519 15),(R Z4470 u96 96),(R Z7253 u82 82),(R u15 Z519 15)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5172 u106 106),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u102 Z2383 102),Z5855,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u30 Z3196 30),Z6571,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u79 Z754 79),Z4799,Z7467,(R u79 Z754 79)⟩,⟨(R Z1737 u38 38),Z5404,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2595 49),Z6031,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3375,Z6740,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3729,(R Z6904 u82 82),(R u20 Z158 20)⟩,⟨(R u88 Z1105 88),(R Z4983 u76 76),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z5601 u96 96) u106 106),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z2847 127),(R Z6194 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4078 u76 76) u96 96),Z7131,(R u79 Z344 79)⟩,⟨(R u30 Z1307 30),Z5087,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u44 Z2258 44),(R (R Z5761 u100 100) u106 106),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3030 63),Z6404,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4539 u96 96),(R Z7291 u82 82),(R u15 Z620 15)⟩,⟨(R Z1496 u94 94),Z5192,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2454,Z5954,Z2454,Z2454⟩,⟨(R u63 Z3234 63),Z6618,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4858 u96 96),Z7646,(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1814 u100 100),(R Z5458 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2647,Z6062,Z2647,Z2647⟩,⟨Z3458,(R Z6762 u82 82),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3542,Z6815,(R u65 Z20 65)⟩,⟨(R Z965 u84 84),(R Z4909 u76 76),Z7747,(R Z965 u84 84)⟩,⟨Z1897,Z5519,Z1897,Z1897⟩,⟨Z2724,Z6100,Z2724,Z2724⟩⟩,⟨⟨(R u65 Z237 65),Z3794,Z6978,(R u65 Z237 65)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R Z5013 u76 76) u100 100),(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨(R u44 Z2138 44),(R Z5664 u100 100),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u88 Z2900 88),(R Z6228 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4162 u106 106),(R Z7180 u82 82),(R u1 Z426 1)⟩,⟨Z1381,(R Z5131 u106 106),Z1381,Z1381⟩,⟨Z2330,(R Z5786 u100 100),Z2330,Z2330⟩,⟨Z3110,Z6464,Z3110,Z3110⟩⟩,⟨⟨Z704,Z4678,Z7359,Z704⟩,⟨(R u30 Z1518 30),(R Z5353 u100 100),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u113 Z2530 113),Z5983,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3263 127),Z6698,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,Z6846,(R u1 Z41 1)⟩,⟨Z1023,(R Z4946 u76 76),Z7837,Z1023⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5543 u100 100),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2778 u38 38),Z6132,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 Z283 102),Z3842,(R Z7044 u82 82),(R u102 Z283 102)⟩,⟨Z1264,(R (R Z5039 u76 76) u106 106),Z1264,Z1264⟩,⟨Z2154,Z5707,Z2154,Z2154⟩,⟨(R u113 Z2955 113),Z6264,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z483,Z4298,(R Z7223 u82 82),Z483⟩,⟨Z1404,(R (R Z5150 u100 100) u106 106),Z1404,Z1404⟩,⟨Z2361,(R Z5841 u106 106),Z2361,Z2361⟩,⟨(R u127 Z3154 127),Z6548,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4750 u76 76),Z7431,(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5375 u100 100) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2548 49),Z6015,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R Z3316 u96 96),Z6722,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3665,Z6880,(R u65 Z115 65)⟩,⟨Z1075,(R (R Z4969 u76 76) u100 100),Z1075,Z1075⟩,⟨(R u104 Z2004 104),(R Z5571 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2806,Z6168,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z314 15),Z3978,Z7098,(R u15 Z314 15)⟩,⟨(R u30 Z1295 30),Z5074,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R u44 Z2246 44),(R (R Z5735 u96 96) u106 106),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3002,Z6316,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z551 79),Z4494,(R Z7262 u82 82),(R u79 Z551 79)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5176 u106 106),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2390,Z5859,Z2390,Z2390⟩,⟨Z3209,Z6587,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z760 15),(R Z4816 u100 100),Z7575,(R u15 Z760 15)⟩,⟨Z1770,Z5413,Z1770,Z1770⟩,⟨(R u49 Z2607 49),(R Z6036 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3392,Z6746,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z163,Z3742,(R Z6914 u82 82),Z163⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z4988 u76 76),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2084,(R Z5607 u96 96),Z2084,Z2084⟩,⟨Z2855,(R Z6199 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4094 u76 76) u106 106),Z7136,(R Z374 u24 24)⟩,⟨Z1324,Z5102,Z1324,Z1324⟩,⟨(R u44 Z2262 44),(R Z5765 u100 100),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u127 Z3050 127),Z6415,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4562 u100 100) u106 106),Z7299,(R u79 Z646 79)⟩,⟨(R u30 Z1502 30),(R Z5316 u96 96),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u104 Z2495 104),Z5959,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3247 63),Z6624,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4865 u100 100),Z7651,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1821,(R (R Z5466 u100 100) u106 106),Z1821,Z1821⟩,⟨(R u20 Z2666 20),Z6067,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3467,Z6769,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3559,Z6820,(R u65 Z25 65)⟩,⟨(R u20 Z972 20),(R (R Z4914 u76 76) u106 106),Z7758,(R u20 Z972 20)⟩,⟨Z1911,(R Z5525 u106 106),Z1911,Z1911⟩,⟨(R u113 Z2733 113),Z6106,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z247,Z3813,Z6995,Z247⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R Z5017 u76 76) u100 100),(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨Z2142,(R Z5671 u100 100),Z2142,Z2142⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6234,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z441 65),Z4182,(R Z7187 u82 82),(R u65 Z441 65)⟩,⟨Z1392,Z5136,Z1392,Z1392⟩,⟨Z2343,(R Z5818 u106 106),Z2343,Z2343⟩,⟨Z3119,Z6483,Z3119,Z3119⟩⟩,⟨⟨(R Z718 u94 94),Z4714,Z7375,(R Z718 u94 94)⟩,⟨(R u30 Z1522 30),Z5359,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u113 Z2534 113),Z5991,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),Z6704,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,Z6854,(R u1 Z45 1)⟩,⟨Z1046,(R Z4951 u76 76),Z7849,Z1046⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5548 u100 100),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u102 Z2787 102),Z6140,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3849,(R Z7051 u82 82),(R u102 Z288 102)⟩,⟨Z1273,(R Z5043 u76 76),Z1273,Z1273⟩,⟨(R u44 Z2191 44),(R (R Z5712 u96 96) u100 100),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2965,Z6280,Z2965,Z2965⟩⟩,⟨⟨Z502,(R Z4326 u96 96),(R Z7229 u82 82),Z502⟩,⟨(R u20 Z1408 20),(R Z5154 u100 100),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R Z2370 u38 38),(R Z5846 u106 106),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3165 127),Z6558,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4757 u96 96),Z7449,(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5392,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2568 113),Z6020,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3323,Z6729,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R Z6884 u82 82),(R u65 Z126 65)⟩,⟨Z1083,(R Z4974 u76 76),Z1083,Z1083⟩,⟨Z2029,Z5584,Z2029,Z2029⟩,⟨(R u63 Z2820 63),(R Z6174 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4018,Z7109,(R u15 Z320 15)⟩,⟨(R u30 Z1299 30),(R Z5078 u100 100),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u44 Z2250 44),(R Z5742 u96 96),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R Z3012 u106 106),Z6335,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z562 u76 76),Z4510,(R Z7270 u82 82),(R Z562 u76 76)⟩,⟨(R u30 Z1454 30),Z5183,(R u30 Z1454 30),(R u30 Z1454 30)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5864,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3217,Z6595,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z764 15),Z4825,Z7596,(R u15 Z764 15)⟩,⟨Z1787,(R Z5421 u100 100),Z1787,Z1787⟩,⟨(R u113 Z2623 113),Z6042,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3412,(R Z6751 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3749,Z6920,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R Z1153 u24 24),(R (R Z4992 u76 76) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2104,(R Z5634 u106 106),Z2104,Z2104⟩,⟨(R Z2881 u24 24),(R Z6204 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4106 u76 76),Z7160,(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5107,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2295,(R (R Z5770 u100 100) u106 106),Z2295,Z2295⟩,⟨(R u127 Z3061 127),Z6436,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4578 u100 100),Z7305,(R u79 Z657 79)⟩,⟨(R u30 Z1506 30),Z5327,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u49 Z2511 49),(R Z5964 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3251 127),Z6659,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u20 Z875 20),(R Z4885 u106 106),Z7677,(R u20 Z875 20)⟩,⟨Z1828,(R Z5490 u106 106),Z1828,Z1828⟩,⟨Z2684,Z6078,Z2684,Z2684⟩,⟨Z3493,Z6778,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,Z6789,(R u1 Z6 1)⟩,⟨Z935,Z4894,Z7687,Z935⟩,⟨(R Z1841 u40 40),Z5504,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6090,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z201 1),Z3762,Z6930,(R u1 Z201 1)⟩,⟨(R u88 Z1161 88),(R (R (R Z5005 u76 76) u96 96) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2121,(R (R Z5656 u96 96) u106 106),Z2121,Z2121⟩,⟨Z2886,(R Z6219 u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u88 Z393 88),Z4130,Z7170,(R u88 Z393 88)⟩,⟨Z1362,Z5115,Z1362,Z1362⟩,⟨Z2318,(R Z5775 u100 100),Z2318,Z2318⟩,⟨Z3086,Z6448,Z3086,Z3086⟩⟩,⟨⟨Z671,(R Z4650 u106 106),Z7331,Z671⟩,⟨(R u30 Z1511 30),Z5336,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u49 Z2522 49),Z5971,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3256 127),Z6668,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,Z6827,(R u65 Z34 65)⟩,⟨(R u20 Z980 20),(R Z4919 u76 76),Z7768,(R u20 Z980 20)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5534 u96 96),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2750,Z6118,Z2750,Z2750⟩⟩,⟨⟨(R Z271 u38 38),Z3826,Z7031,(R Z271 u38 38)⟩,⟨Z1248,(R Z5031 u76 76),Z1248,Z1248⟩,⟨(R u44 Z2147 44),(R Z5690 u106 106),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u49 Z2932 49),Z6248,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4267,(R Z7196 u82 82),(R u65 Z452 65)⟩,⟨Z1397,(R Z5142 u96 96),Z1397,Z1397⟩,⟨Z2349,Z5823,Z2349,Z2349⟩,⟨Z3124,Z6535,Z3124,Z3124⟩⟩,⟨⟨(R Z723 u94 94),(R Z4737 u76 76),Z7394,(R Z723 u94 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5366 u96 96) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),Z5998,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3273 63),Z6712,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,Z6861,(R u65 Z68 65)⟩,⟨Z1057,(R (R Z4959 u76 76) u106 106),Z1057,Z1057⟩,⟨(R u102 Z1970 102),Z5564,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2794,Z6158,Z2794,Z2794⟩⟩,⟨⟨(R u102 Z293 102),Z3874,Z7064,(R u102 Z293 102)⟩,⟨Z1287,(R Z5050 u76 76),Z1287,Z1287⟩,⟨(R Z2237 u108 108),(R (R Z5725 u96 96) u106 106),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2988,Z6290,Z2988,Z2988⟩⟩,⟨⟨(R Z510 u106 106),Z4422,(R Z7237 u82 82),(R Z510 u106 106)⟩,⟨Z1413,Z5167,Z1413,Z1413⟩,⟨Z2377,(R Z5851 u106 106),Z2377,Z2377⟩,⟨(R u30 Z3192 30),Z6566,(R u30 Z3192 30),(R u30 Z3192 30)⟩⟩,⟨⟨(R u79 Z751 79),Z4785,Z7462,(R u79 Z751 79)⟩,⟨(R Z1734 u38 38),(R Z5400 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2575 113),Z6027,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3352,Z6736,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3703,Z6900,Z139⟩,⟨(R u30 Z1094 30),(R Z4979 u76 76),(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨(R u104 Z2065 104),Z5596,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2840 127),(R Z6186 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4060 u76 76),Z7116,(R u79 Z340 79)⟩,⟨Z1304,Z5084,Z1304,Z1304⟩,⟨(R u44 Z2255 44),(R Z5750 u96 96),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R Z3017 u106 106),Z6344,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4534 u96 96),(R Z7288 u82 82),(R u44 Z585 44)⟩,⟨Z1493,Z5189,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5872,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3227 u94 94),Z6608,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4849 u96 96) u100 100),Z7631,(R u79 Z786 79)⟩,⟨Z1810,(R Z5447 u106 106),Z1810,Z1810⟩,⟨(R u113 Z2635 113),Z6054,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3432,(R Z6758 u82 82),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3536,Z6808,(R u1 Z15 1)⟩,⟨Z962,(R Z4906 u76 76),Z7740,Z962⟩,⟨(R Z1893 u38 38),(R Z5511 u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2706 49),Z6095,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3771,Z6938,(R u65 Z226 65)⟩,⟨(R u88 Z1212 88),(R (R Z5009 u76 76) u96 96),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R Z2134 u106 106),(R Z5660 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6224 u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z406,(R Z4146 u96 96),(R Z7175 u82 82),Z406⟩,⟨Z1371,(R Z5127 u96 96),Z1371,Z1371⟩,⟨Z2327,(R Z5783 u100 100),Z2327,Z2327⟩,⟨Z3101,Z6459,Z3101,Z3101⟩⟩,⟨⟨(R u30 Z691 30),(R Z4666 u106 106),Z7341,(R u30 Z691 30)⟩,⟨(R u30 Z1515 30),Z5346,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u113 Z2527 113),Z5980,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3260 127),Z6692,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,Z6842,(R u1 Z38 1)⟩,⟨(R u20 Z990 20),(R (R Z4941 u76 76) u96 96),Z7795,(R u20 Z990 20)⟩,⟨(R u102 Z1958 102),(R Z5539 u96 96),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2775,Z6124,Z2775,Z2775⟩⟩,⟨⟨Z276,Z3830,(R Z7040 u82 82),Z276⟩,⟨Z1259,(R (R Z5036 u76 76) u106 106),Z1259,Z1259⟩,⟨(R u44 Z2151 44),Z5704,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2947 113),Z6260,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z475,Z4282,(R Z7215 u82 82),Z475⟩,⟨Z1401,(R Z5146 u96 96),Z1401,Z1401⟩,⟨Z2355,(R Z5838 u106 106),Z2355,Z2355⟩,⟨(R u127 Z3151 127),Z6540,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4744 u76 76) u106 106),Z7415,(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5371 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2545 49),Z6007,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3293 127),Z6716,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3654,Z6872,(R u1 Z91 1)⟩,⟨Z1071,(R Z4966 u76 76),Z1071,Z1071⟩,⟨Z1990,(R Z5568 u106 106),Z1990,Z1990⟩,⟨(R u102 Z2798 102),Z6163,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3885,Z7074,(R u15 Z305 15)⟩,⟨Z1292,(R Z5054 u76 76),Z1292,Z1292⟩,⟨(R u44 Z2243 44),(R (R Z5732 u96 96) u106 106),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2992,Z6311,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z525 15),(R Z4474 u100 100),(R Z7254 u82 82),(R u15 Z525 15)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5173 u106 106),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2384,Z5856,Z2384,Z2384⟩,⟨(R u30 Z3197 30),Z6572,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4806 u106 106),Z7484,(R u79 Z757 79)⟩,⟨(R u102 Z1757 102),Z5408,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2596 49),Z6032,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3376,Z6742,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z159,Z3735,(R Z6905 u82 82),Z159⟩,⟨(R u88 Z1106 88),(R (R Z4984 u76 76) u106 106),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u104 Z2076 104),(R Z5604 u96 96),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2849 127),(R Z6195 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4082 u76 76) u100 100),Z7133,(R u79 Z346 79)⟩,⟨Z1308,(R Z5091 u96 96),Z1308,Z1308⟩,⟨(R u44 Z2259 44),(R Z5762 u100 100),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u63 Z3037 63),Z6410,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4542 u96 96),(R Z7292 u82 82),(R u15 Z621 15)⟩,⟨(R Z1497 u94 94),Z5313,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u44 Z2467 44),Z5955,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u63 Z3235 63),Z6619,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4861 u100 100) u106 106),Z7648,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1815 u100 100),(R Z5460 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u20 Z2654 20),Z6063,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3462,(R Z6763 u82 82),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3543,Z6816,(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R (R Z4910 u76 76) u96 96),Z7755,(R Z966 u84 84)⟩,⟨(R u102 Z1899 102),Z5520,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2727 113),(R Z6102 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3799,Z6979,(R u65 Z238 65)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R (R Z5014 u76 76) u100 100) u106 106),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u44 Z2139 44),(R (R Z5665 u100 100) u106 106),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6230 u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u65 Z434 65),Z4170,(R Z7184 u82 82),(R u65 Z434 65)⟩,⟨Z1388,Z5132,Z1388,Z1388⟩,⟨Z2338,(R Z5787 u100 100),Z2338,Z2338⟩,⟨Z3112,Z6472,Z3112,Z3112⟩⟩,⟨⟨Z708,Z4686,Z7360,Z708⟩,⟨(R u30 Z1519 30),Z5355,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u113 Z2531 113),Z5984,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3264,Z6700,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,Z6847,(R u1 Z42 1)⟩,⟨Z1025,(R Z4948 u76 76),Z7839,Z1025⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5544 u100 100) u106 106),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2779 u38 38),Z6135,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z284,Z3845,(R Z7047 u82 82),Z284⟩,⟨Z1265,(R (R Z5040 u76 76) u106 106),Z1265,Z1265⟩,⟨Z2155,(R (R Z5709 u96 96) u100 100),Z2155,Z2155⟩,⟨(R u113 Z2956 113),Z6270,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z484,Z4302,(R Z7224 u82 82),Z484⟩,⟨(R u20 Z1405 20),(R Z5151 u100 100),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2364,(R Z5842 u106 106),Z2364,Z2364⟩,⟨(R u127 Z3162 127),Z6554,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4752,Z7432,(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5378 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),Z6016,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3317,Z6725,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3666,Z6881,(R u65 Z116 65)⟩,⟨Z1076,(R Z4971 u76 76),Z1076,Z1076⟩,⟨(R u104 Z2009 104),Z5581,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2808 63),(R Z6170 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4002,Z7104,(R u15 Z315 15)⟩,⟨Z1296,Z5075,Z1296,Z1296⟩,⟨(R u44 Z2247 44),(R (R Z5736 u96 96) u106 106),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3004,Z6318,Z3004,Z3004⟩⟩,⟨⟨(R u79 Z555 79),Z4498,(R Z7263 u82 82),(R u79 Z555 79)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5177 u106 106),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u102 Z2394 102),Z5860,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3211,Z6588,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z761 15),(R Z4819 u106 106),Z7577,(R u15 Z761 15)⟩,⟨Z1782,Z5414,Z1782,Z1782⟩,⟨(R u49 Z2610 49),Z6038,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,Z6747,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3745,(R Z6915 u82 82),(R (R Z188 u76 76) u84 84)⟩,⟨Z1129,(R Z4989 u76 76),Z1129,Z1129⟩,⟨Z2095,(R Z5609 u100 100),Z2095,Z2095⟩,⟨Z2859,(R Z6200 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4096 u76 76) u106 106),Z7142,(R (R Z376 u24 24) u40 40)⟩,⟨Z1330,Z5103,Z1330,Z1330⟩,⟨(R u44 Z2263 44),(R Z5767 u100 100),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R u127 Z3051 127),Z6416,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4564 u100 100) u106 106),Z7301,(R u79 Z647 79)⟩,⟨(R u30 Z1503 30),(R Z5320 u106 106),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R Z2503 u108 108),Z5960,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3248 127),Z6627,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4866 u100 100),Z7657,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1822,(R Z5469 u100 100),Z1822,Z1822⟩,⟨(R u20 Z2667 20),Z6068,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3488,Z6775,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3560,Z6821,(R u65 Z26 65)⟩,⟨(R u20 Z973 20),(R Z4915 u76 76),Z7763,(R u20 Z973 20)⟩,⟨Z1923,Z5528,Z1923,Z1923⟩,⟨(R u113 Z2739 113),Z6107,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z261,Z3814,Z6998,Z261⟩,⟨Z1235,(R (R Z5018 u76 76) u100 100),Z1235,Z1235⟩,⟨Z2143,Z5683,Z2143,Z2143⟩,⟨Z2912,Z6236,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z446 65),Z4186,(R Z7189 u82 82),(R u65 Z446 65)⟩,⟨Z1393,Z5137,Z1393,Z1393⟩,⟨Z2344,(R Z5819 u106 106),Z2344,Z2344⟩,⟨(R Z3120 u108 108),Z6484,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z719,Z4718,Z7385,Z719⟩,⟨(R u30 Z1526 30),Z5361,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u113 Z2535 113),Z5992,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3269 63),Z6706,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,Z6855,(R u65 Z62 65)⟩,⟨Z1048,(R Z4952 u76 76),Z7850,Z1048⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5549 u100 100),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2788,Z6147,Z2788,Z2788⟩⟩,⟨⟨(R u102 Z289 102),Z3854,(R Z7052 u82 82),(R u102 Z289 102)⟩,⟨Z1282,(R Z5044 u76 76),Z1282,Z1282⟩,⟨(R u44 Z2193 44),(R (R Z5713 u96 96) u100 100),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2977,Z6282,Z2977,Z2977⟩⟩,⟨⟨(R Z506 u76 76),Z4366,(R Z7232 u82 82),(R Z506 u76 76)⟩,⟨(R u20 Z1409 20),(R Z5155 u100 100),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2371,(R Z5847 u106 106),Z2371,Z2371⟩,⟨(R u127 Z3166 127),Z6559,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4758 u100 100),Z7450,(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5393,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2569 113),Z6022,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3324,Z6730,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,Z6885,(R u65 Z127 65)⟩,⟨(R u30 Z1084 30),(R Z4975 u76 76),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5585,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u63 Z2821 63),(R Z6175 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4038,Z7110,(R u79 Z328 79)⟩,⟨(R u30 Z1300 30),Z5080,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u44 Z2251 44),(R Z5743 u96 96),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3013,Z6336,Z3013,Z3013⟩⟩,⟨⟨Z579,(R (R Z4514 u96 96) u100 100),(R Z7279 u82 82),Z579⟩,⟨Z1473,Z5185,Z1473,Z1473⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5865,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3220,Z6596,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z765 15),(R Z4838 u96 96),Z7602,(R u15 Z765 15)⟩,⟨Z1788,(R Z5424 u106 106),Z1788,Z1788⟩,⟨(R u113 Z2624 113),Z6043,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3415,(R Z6752 u82 82),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3756,Z6922,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R Z1154 u24 24),(R (R Z4995 u76 76) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2105,(R Z5636 u106 106),Z2105,Z2105⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6210 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4110 u76 76),Z7161,(R u88 Z382 88)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5108 u106 106),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2300,(R (R Z5771 u100 100) u106 106),Z2300,Z2300⟩,⟨(R u127 Z3062 127),Z6438,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4582 u100 100),Z7322,(R u79 Z658 79)⟩,⟨(R u30 Z1507 30),Z5328,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u49 Z2512 49),Z5966,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3252 127),Z6660,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z889,(R Z4886 u106 106),Z7682,Z889⟩,⟨(R u44 Z1832 44),(R Z5491 u106 106),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2694 u100 100),Z6079,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3495,Z6781,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34177 ok34177)
