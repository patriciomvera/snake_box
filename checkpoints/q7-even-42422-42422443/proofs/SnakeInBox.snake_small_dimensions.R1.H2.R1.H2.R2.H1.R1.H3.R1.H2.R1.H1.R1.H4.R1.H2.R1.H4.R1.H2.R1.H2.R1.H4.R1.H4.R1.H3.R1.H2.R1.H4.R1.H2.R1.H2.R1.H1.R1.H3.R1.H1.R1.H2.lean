import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s11883 : Store4 := (node (node (node (node (node (lf 155653) (lf 103367511432038939215151174) (lf 3440961) (lf 16643981408)) (node (lf 14429659287) (lf 860261) (lf 10939531304) (lf 122607895085112)) (node (lf 57727112241161) (lf 16712114419) (lf 83569326686232) (lf 101159633616908)) (node (lf 138001260109995) (lf 16980598973) (lf 136347495432232) (lf 138001260109995))) (node (node (lf 1105927) (lf 136354006220952) (lf 3391835) (lf 122607492284424)) (node (lf 3959660571) (lf 16040911047) (lf 102265520652346) (lf 122608834805830)) (node (lf 1378164161762451474) (lf 16577880279) (lf 10469310492) (lf 1044936275599491092)) (node (lf 139100906021045) (lf 2023647) (lf 102259816349740) (lf 139100906021045))) (node (node (lf 2885804043) (lf 794719) (lf 3506545) (lf 122606686879764)) (node (lf 51131384569877) (lf 8255266891) (lf 1117012567442522202) (lf 118753161478152)) (node (lf 1499191) (lf 136905775456473) (lf 10469621788) (lf 1044926379995136038)) (node (lf 680003) (lf 3326211) (lf 136351522422848) (lf 680003))) (node (node (lf 12013756563) (lf 1892581) (lf 3506559) (lf 1004411579695415334)) (node (lf 1368227) (lf 7852679219) (lf 83570400231448) (lf 1044936275599491080)) (node (lf 66524279136281) (lf 9187586568371679461560) (lf 12080234536) (lf 7969885255928744820796)) (node (lf 12175256455500754599946) (lf 3522847) (lf 786496) (lf 12175256455500754599946)))) (node (node (node (lf 1204363) (lf 8191327264458147414166) (lf 3178821) (lf 117654187327566)) (node (lf 13745439023113) (lf 1908965) (lf 10939269164) (lf 1004411581171810364)) (node (lf 1400875) (lf 16712114405) (lf 119856968712216) (lf 101161244229644)) (node (lf 1126002723126591642) (lf 1153060609606975676) (lf 917544) (lf 1126002723126591642))) (node (node (lf 4764917767) (lf 104576584825608357357961242) (lf 3318163) (lf 122608834625544)) (node (lf 12550643867) (lf 15503777959) (lf 1335360) (lf 1004421478253002834)) (node (lf 102816485367955) (lf 16577650871) (lf 85767141818396) (lf 1098981670956531732)) (node (lf 138551150149788) (lf 8658034785) (lf 5235015724) (lf 138551150149788))) (node (node (lf 9887652997285959254020) (lf 1827031) (lf 3252619) (lf 122608163454996)) (node (lf 1540253) (lf 1925291) (lf 85772107743256) (lf 134148203380744)) (node (lf 135802102669479) (lf 141303956283609) (lf 10469900316) (lf 828755796099006506)) (node (lf 178125514752004) (lf 3326217) (lf 1474672) (lf 178125514752004))) (node (node (lf 1243008891927830546) (lf 1876131) (lf 107212584615960) (lf 122606687322150)) (node (lf 160535408869380) (lf 16846332147) (lf 819754098428919832) (lf 127550328897544)) (node (lf 66524279021593) (lf 8389615707) (lf 12214255656) (lf 1099005860212703300)) (node (lf 12470512451469747699730) (lf 3309861) (lf 136347495694400) (lf 12470512451469747699730)))) (node (node (node (lf 73733) (lf 1777753) (lf 3342661) (lf 14965792788)) (node (lf 48932092846101) (lf 7986815079) (lf 138549404860460) (lf 122608834625604)) (node (lf 4094009387) (lf 9298276040563618513076) (lf 138548666662936) (lf 1098981670956531724)) (node (lf 68723839311931) (lf 2105595) (lf 119853210615848) (lf 68723839311931))) (node (node (lf 13356032135) (lf 1126021967331868826) (lf 3490145) (lf 134155384815624)) (node (lf 14698111115) (lf 13282196222757368004648) (lf 14362894422) (lf 1044957723592818776)) (node (lf 103916265447603) (lf 70926621122665) (lf 102265050841116) (lf 1099005860212703252)) (node (lf 11806208975238779568160) (lf 17249050873) (lf 917548) (lf 11806208975238779568160))) (node (node (lf 5301723147) (lf 12987084341976450695200) (lf 3539321) (lf 122609640030228)) (node (lf 1826967) (lf 16913350884) (lf 9150287705672744402968) (lf 91265639432200)) (node (lf 1107986675685179542) (lf 136905641107641) (lf 102258474057768) (lf 891806189674348586)) (node (lf 47834057990151) (lf 3326221) (lf 12214337590) (lf 47834057990151))) (node (node (lf 3691192343) (lf 1990891) (lf 1135014318682636312) (lf 1044957720505810986)) (node (lf 10847144912192706764806) (lf 16577880243) (lf 98966247833624) (lf 134148203380748)) (node (lf 136901614280857) (lf 16980599003) (lf 102258876825640) (lf 136901614280857)) (node (lf 8929206034056095482002) (lf 3162411) (lf 16912449614) (lf 8929206034056095482002)))) (node (node (node (lf 4630618117) (lf 66526963769369) (lf 3277139) (lf 127558314950719)) (node (lf 12349284502) (lf 16040927463) (lf 12080930928) (lf 14966030404)) (node (lf 1400999) (lf 16712130803) (lf 1116976278525444120) (lf 846770192460890132)) (node (lf 35738221912093) (lf 2056439) (lf 136347495825448) (lf 35738221912093))) (node (node (lf 9740061028098481635332) (lf 68725718605853) (lf 3211625) (lf 14965833740)) (node (lf 51129505521685) (lf 136355080093924) (lf 16913031292) (lf 1342275592)) (node (lf 103366442524850) (lf 113643749955258445950812216) (lf 10469507100) (lf 7969822193439333613606)) (node (lf 11806492703664705568800) (lf 3219847) (lf 100067638247478) (lf 11806492703664705568800))) (node (node (lf 5570207763) (lf 942183) (lf 3391869) (lf 1004400584578973734)) (node (lf 6509830173) (lf 1657395039200723048) (lf 83567179005976) (lf 1044928579017981960)) (node (lf 35737953558553) (lf 136904835801273) (lf 138546786959400) (lf 1044936275599589432)) (node (lf 126457193447558) (lf 3326229) (lf 102259816398906) (lf 126457193447558))) (node (node (lf 5838921751) (lf 8929278100447367282850) (lf 981891931620196380) (lf 1004418177570586674)) (node (lf 3825541159) (lf 2007157) (lf 100065759117336) (lf 93463454760972)) (node (lf 136351858458776) (lf 2072701) (lf 5235015720) (lf 136351858458776)) (node (lf 1999058) (lf 3359035) (lf 138552827412566) (lf 1999058))))) (node (node (node (node (lf 9518817189505810874372) (lf 103367511432038939215151126) (lf 3506497) (lf 16912449632)) (node (lf 14429642899) (lf 7852564549) (lf 138551552344104) (lf 1004411580903374904)) (node (lf 3825541129) (lf 139104664576181) (lf 1116976278525181976) (lf 101160036270092)) (node (lf 1126003273486450858) (lf 17249050869) (lf 138546787123240) (lf 1126003273486450858))) (node (node (lf 2617319431) (lf 51133398278219) (lf 3440987) (lf 122607894986760)) (node (lf 6107144219) (lf 16040911015) (lf 13087752250) (lf 1099000917913403462)) (node (lf 1378164162030886930) (lf 16577880247) (lf 85768349745180) (lf 103358656905236)) (node (lf 139100905971869) (lf 1153058960071049438) (lf 102261024309292) (lf 139100905971869))) (node (node (lf 5033517067) (lf 778331) (lf 3539313) (lf 122606955347988)) (node (lf 51131384569869) (lf 7181262891) (lf 10939662432) (lf 127550328242184)) (node (lf 93696104730989123407757334) (lf 136905775456441) (lf 117658213859356) (lf 828755794488393770)) (node (lf 1630403) (lf 3211529) (lf 14362771542) (lf 1630403))) (node (node (lf 14161240211) (lf 1925349) (lf 3539327) (lf 122606687174694)) (node (lf 1400995) (lf 8255332403) (lf 1116976278524985368) (lf 972880879511109640)) (node (lf 35737953443865) (lf 9445854497302006923448) (lf 12080381992) (lf 8560262131081817030716)) (node (lf 12175328519691862294538) (lf 3195173) (lf 917568) (lf 12175328519691862294538)))) (node (node (node (lf 1335435) (lf 9076798002144061571222) (lf 3195205) (lf 119853210615886)) (node (lf 18143619751945) (lf 16443580645) (lf 119859854393388) (lf 1004418178241675324)) (node (lf 1342130966025822218) (lf 16712114357) (lf 10201333784) (lf 1044936275599491084)) (node (lf 1548349) (lf 1007735) (lf 16643981352) (lf 1548349))) (node (node (lf 4765048839) (lf 138003407855771) (lf 3408225) (lf 122609640030216)) (node (lf 14698127515) (lf 1908841) (lf 1597504) (lf 122609640112210)) (node (lf 8929043885775664726162) (lf 9150697582724241866934) (lf 85768349777948) (lf 134148203773972)) (node (lf 532543) (lf 8657969249) (lf 6442975276) (lf 532543))) (node (node (lf 1206980094170578948) (lf 70925010313249) (lf 3424633) (lf 14965833748)) (node (lf 86441664369572614215221262) (lf 16846250155) (lf 7895909108658213191704) (lf 765703198936973320)) (node (lf 135801968418983) (lf 141303956283577) (lf 138548935098396) (lf 8560118005998136262698)) (node (lf 1459221259480481796) (lf 3178765) (lf 16644472952) (lf 1459221259480481796))) (node (node (lf 1243006692703223812) (lf 1925351) (lf 13087473688) (lf 1044957720237375526)) (node (lf 160535408902148) (lf 16443662547) (lf 98966247571480) (lf 101158828015628)) (node (lf 101717107974297) (lf 8389615675) (lf 100062001020968) (lf 101717107974297)) (node (lf 12470512453668770955282) (lf 3326245) (lf 138546787385408) (lf 12470512453668770955282)))) (node (node (node (lf 4630585349) (lf 66526963769431) (lf 3162439) (lf 122606687084582)) (node (lf 48932092846089) (lf 7047274567) (lf 102266662314042) (lf 14965882948)) (node (lf 3020251149) (lf 8121147479) (lf 9298122867041077215256) (lf 846767993437601812)) (node (lf 33539064438813) (lf 2105591) (lf 7516979240) (lf 33539064438813))) (node (node (lf 108862792450183) (lf 137453853434010) (lf 3514795) (lf 14965440524)) (node (lf 14698373275) (lf 136355080093924) (lf 14631329882) (lf 127558314950748)) (node (lf 134702591025331) (lf 66528306077785) (lf 837755297832845340) (lf 765703201084489766)) (node (lf 11806492703664705601592) (lf 17249042680) (lf 16643981356) (lf 11806492703664705601592))) (node (node (lf 5301723143) (lf 12987084341976450662432) (lf 3187075) (lf 14966030356)) (node (lf 14899429526) (lf 1957999) (lf 9297861658262689251352) (lf 1044926379994693640)) (node (lf 1107986125593821334) (lf 141303956185305) (lf 4295327784) (lf 1044928579018244138)) (node (lf 12027736546106338197510) (lf 3178773) (lf 1116992771199598646) (lf 12027736546106338197510))) (node (node (lf 5838675991) (lf 1925315) (lf 107212853051420) (lf 1004403883919212594)) (node (lf 12282290311) (lf 16846315731) (lf 1116991673835913240) (lf 828753594659684364)) (node (lf 101717040857240) (lf 16980598971) (lf 102261024309288) (lf 101717040857240)) (node (lf 16443449555) (lf 3162419) (lf 119861129461846) (lf 16443449555)))) (node (node (node (lf 172037) (lf 16711885015) (lf 3424599) (lf 14965374984)) (node (lf 14496768150) (lf 16577798375) (lf 13087719478) (lf 127558314950724)) (node (lf 1958059) (lf 16712130791) (lf 1134990677303361560) (lf 1098971775351734292)) (node (lf 68723839311917) (lf 2056431) (lf 138546787516456) (lf 68723839311917))) (node (node (lf 1138699) (lf 68725987057693) (lf 3285391) (lf 122609640030220)) (node (lf 51129505521677) (lf 16644907238) (lf 10939531342) (lf 91262015340552)) (node (lf 134152768102578) (lf 136905775554793) (lf 85767141982236) (lf 8560118003799113007142)) (node (lf 565315) (lf 3227907) (lf 1116992775226589238) (lf 565315))) (node (node (lf 3422773267) (lf 843843) (lf 3416479) (lf 1004403883113906214)) (node (lf 4362346521) (lf 202318730371182) (lf 10200875032) (lf 846777889042399240)) (node (lf 66524816023607) (lf 9445854497302812360920) (lf 100067638165544) (lf 8560181064089500958776)) (node (lf 1035945575395639430) (lf 3522841) (lf 102261024358458) (lf 1035945575395639430))) (node (node (lf 10268893331) (lf 1876069) (lf 107212853477404) (lf 122607492628530)) (node (lf 2751782921) (lf 1675405039932162148) (lf 9150404799263056248856) (lf 828760191729549324)) (node (lf 94905178124558541550600218) (lf 114852675792889672658288700) (lf 117653516058664) (lf 94905178124558541550600218)) (node (lf 1999064) (lf 3522875) (lf 14630518874) (lf 1999064))))) (node (node (node (node (lf 1138823) (lf 103367511432038939215052822) (lf 3522881) (lf 16912449648)) (node (lf 14429905047) (lf 958565) (lf 12080930860) (lf 1004421476508172344)) (node (lf 7046897705) (lf 16980582645) (lf 10201186328) (lf 945857082320945164)) (node (lf 1126003273486450842) (lf 17249050813) (lf 14362001448) (lf 1126003273486450842))) (node (node (lf 4764803079) (lf 67626206978123) (lf 3539291) (lf 122608163454984)) (node (lf 10537361555) (lf 16577781959) (lf 102265520914490) (lf 14966030410)) (node (lf 102816619602099) (lf 16577781975) (lf 1134992876326158364) (lf 891816085010481172)) (node (lf 138551150198964) (lf 8658067553) (lf 102262098051116) (lf 138551150198964))) (node (node (lf 11476885643) (lf 778327) (lf 3277173) (lf 122607492284436)) (node (lf 1286298) (lf 1958123) (lf 1135043458626453624) (lf 103358119706632)) (node (lf 101717107957927) (lf 136905775325369) (lf 119857237147676) (lf 828755794891046954)) (node (lf 1728707) (lf 3260681) (lf 14631207002) (lf 1728707))) (node (node (lf 14161436819) (lf 1990885) (lf 878287699444989976) (lf 1004418176765280294)) (node (lf 1466531) (lf 7718199347) (lf 10200907800) (lf 103360267517960)) (node (lf 66524816023593) (lf 9445854496202495295672) (lf 12080513064) (lf 9002983988851651575868)) (node (lf 43435743043599) (lf 3227941) (lf 16643981376) (lf 43435743043599)))) (node (node (node (lf 873787397950750854) (lf 9076798002144061472918) (lf 3260741) (lf 981902372954128470)) (node (lf 31337759285257) (lf 2007269) (lf 10939531308) (lf 122608163717180)) (node (lf 12550758539) (lf 16980549813) (lf 10201464856) (lf 1098979471933243404)) (node (lf 35738222026797) (lf 1007727) (lf 6443089960) (lf 35738222026797))) (node (node (lf 11208417415) (lf 137453853434066) (lf 3440993) (lf 122610042732552)) (node (lf 12550627475) (lf 66527500754985) (lf 10939531328) (lf 1044957723190165586)) (node (lf 8929061900174174208146) (lf 2039929) (lf 85769423519772) (lf 1098997064119549972)) (node (lf 516155) (lf 8657969217) (lf 7516717100) (lf 516155))) (node (node (lf 1206988890263601156) (lf 12987084341976450695256) (lf 3449251) (lf 122608834625556)) (node (lf 1269911) (lf 2072811) (lf 8043483061248158040088) (lf 828753594659684360)) (node (lf 828762948696850582) (lf 136905641238745) (lf 963856087936253980) (lf 9002839863767970807850)) (node (lf 1459221259480481796) (lf 3244301) (lf 16912908412) (lf 1459221259480481796))) (node (node (lf 1243008891726479364) (lf 1990887) (lf 981891931351760920) (lf 1099000915765919782)) (node (lf 1368103) (lf 16443662515) (lf 12080840728) (lf 103358119706636)) (node (lf 136901614297269) (lf 16980599027) (lf 100063074762792) (lf 136901614297269)) (node (lf 14698602707) (lf 3162407) (lf 138546787516480) (lf 14698602707)))) (node (node (node (lf 1409392645) (lf 53332287348761) (lf 3162443) (lf 122608834625599)) (node (lf 84628054252200188107210772) (lf 7047274535) (lf 12080930880) (lf 122609640030276)) (node (lf 33538124898317) (lf 8121147447) (lf 981868288093667352) (lf 1098969576328445972)) (node (lf 68723570860077) (lf 2105583) (lf 136347495694376) (lf 68723570860077))) (node (node (lf 1188963496369373188) (lf 68725987057755) (lf 3539297) (lf 122606686879756)) (node (lf 1286173) (lf 136355080093924) (lf 1597536) (lf 134155384815708)) (node (lf 134702859460787) (lf 66528306077753) (lf 837755299040804892) (lf 8560054953404329705510)) (node (lf 96718788228421268288241696) (lf 3162371) (lf 16912449580) (lf 96718788228421268288241696))) (node (node (lf 1204243) (lf 843877) (lf 3219847) (lf 127558314950676)) (node (lf 2214830105) (lf 7584211023) (lf 98966247374872) (lf 828755793682972680)) (node (lf 1515577) (lf 141303956185273) (lf 360488) (lf 8560136028093227171896)) (node (lf 12027736550504384708614) (lf 3277077) (lf 12214599734) (lf 12027736550504384708614))) (node (node (lf 3691175955) (lf 1925283) (lf 13087506460) (lf 122607492431922)) (node (lf 15503646887) (lf 16846315699) (lf 1135006072345427992) (lf 1044926379994693644)) (node (lf 136351858475188) (lf 16846119099) (lf 1135009369000722472) (lf 136351858475188)) (node (lf 16376332498) (lf 3424567) (lf 14362083414) (lf 16376332498)))) (node (node (node (lf 4630683653) (lf 14564384921) (lf 3490135) (lf 14965440520)) (node (lf 118759605084310) (lf 15638257863) (lf 100066497658934) (lf 1004418178912763974)) (node (lf 1958055) (lf 16712130775) (lf 837755296490520604) (lf 846777889042399252)) (node (lf 68723839311901) (lf 2056415) (lf 1474604) (lf 68723839311901))) (node (node (lf 2885787659) (lf 1567305453124927516) (lf 3457393) (lf 14966030348)) (node (lf 33537050976269) (lf 16644907236) (lf 1135024766928781398) (lf 101158827950088)) (node (lf 134153036538034) (lf 136905775554777) (lf 85768349941788) (lf 7969840207837843128358)) (node (lf 581699) (lf 3285391) (lf 12483723322) (lf 581699))) (node (node (lf 5570453523) (lf 942187) (lf 3383707) (lf 1004406082137194534)) (node (lf 6509830169) (lf 1990771) (lf 963853888912687128) (lf 101159633616904)) (node (lf 31339772715033) (lf 9445854497302812360888) (lf 12080119848) (lf 972878680487968824)) (node (lf 58829979639883) (lf 3408159) (lf 102262098100282) (lf 58829979639883))) (node (node (lf 10268893319) (lf 7852597349) (lf 1116999920441557020) (lf 1044957721042681906)) (node (lf 7046766631) (lf 1675407238955417700) (lf 9150422813661565763608) (lf 846774590507466764)) (node (lf 103916399648923) (lf 14020102025499227422780) (lf 6442975272) (lf 103916399648923)) (node (lf 48934106587207) (lf 3350935) (lf 138553095848026) (lf 48934106587207))))) (node (node (node (node (lf 1204359) (lf 9076798002144061571270) (lf 3547567) (lf 138555109113976)) (node (lf 1253401) (lf 827461) (lf 102265520603180) (lf 1099000916973879352)) (node (lf 7046766601) (lf 139104933028021) (lf 117657945423896) (lf 972878680487821324)) (node (lf 1126003273486385306) (lf 16980549821) (lf 786472) (lf 1126003273486385306))) (node (node (lf 2617368583) (lf 104575551798932480008470554) (lf 3277149) (lf 14965833736)) (node (lf 10537361547) (lf 16577781927) (lf 1135009371618508858) (lf 127558314950730)) (node (lf 133602945179827) (lf 16577781943) (lf 10469343260) (lf 1044938474622779412)) (node (lf 138551150198940) (lf 8658067521) (lf 524332) (lf 138551150198940))) (node (node (lf 11409768587) (lf 1827035) (lf 3309941) (lf 122607894986772)) (node (lf 12617752730) (lf 2056427) (lf 702645109048705048) (lf 127550328307720)) (node (lf 101717107859607) (lf 141303956283625) (lf 10469769244) (lf 7969822195638356869162)) (node (lf 178127595151426) (lf 3293449) (lf 1474656) (lf 178127595151426))) (node (node (lf 10182728842672787832836) (lf 1876163) (lf 89620398571544) (lf 1004421475300212774)) (node (lf 1315106069726691332) (lf 16577896691) (lf 1116976278525018136) (lf 1044938474622779400)) (node (lf 66524816023577) (lf 2056315) (lf 100059853537320) (lf 1044938474623041596)) (node (lf 1728595) (lf 3260709) (lf 16912449600) (lf 1728595)))) (node (node (node (lf 1409359877) (lf 9076798001593970114710) (lf 3293509) (lf 1135043453861691488)) (node (lf 48929945329673) (lf 1892455) (lf 136352529055788) (lf 1044957721713770556)) (node (lf 1053944578863022218) (lf 16443547829) (lf 136349643374616) (lf 103358656905228)) (node (lf 35738222026781) (lf 115457138689183988937637950) (lf 117654187327528) (lf 35738222026781))) (node (node (lf 13355901063) (lf 122060489244826) (lf 3473761) (lf 14966030344)) (node (lf 12550627467) (lf 66528037642281) (lf 138549404860480) (lf 122610042765400)) (node (lf 8929061901273685835922) (lf 66528440393833) (lf 12080873500) (lf 134148203970580)) (node (lf 516151) (lf 8657838145) (lf 786476) (lf 516151))) (node (node (lf 9887652997285959254020) (lf 106390194929471084095537184) (lf 3506553) (lf 14965882900)) (node (lf 1826971) (lf 2072805) (lf 702645111196188696) (lf 846767993437601800)) (node (lf 1107986675685277846) (lf 136905641238713) (lf 1134992876326617116) (lf 93463454973994)) (node (lf 1459221259480481796) (lf 3293453) (lf 12080382030) (lf 1459221259480481796))) (node (node (lf 1243008891927830532) (lf 1892547) (lf 89620398997528) (lf 122606955757610)) (node (lf 1324114368224616454) (lf 16577880275) (lf 981883685014552600) (lf 118753161543692)) (node (lf 136901614297241) (lf 16980599019) (lf 1116992771199516712) (lf 136901614297241)) (node (lf 14430134419) (lf 3309863) (lf 786510) (lf 14430134419)))) (node (node (node (lf 106501) (lf 66526426882073) (lf 3162451) (lf 122609640030271)) (node (lf 119309428007063) (lf 6912794663) (lf 1597620) (lf 122610042732612)) (node (lf 4094009357) (lf 7986667575) (lf 9298140881439586730008) (lf 828755793682972692)) (node (lf 68723570860061) (lf 2105567) (lf 138546787385384) (lf 68723570860061))) (node (node (lf 1188972292462395396) (lf 53332555816989) (lf 3162467) (lf 122608163454988)) (node (lf 51129237069845) (lf 15638249700) (lf 16644595832) (lf 1099005867393450088)) (node (lf 134702859493557) (lf 66527500640313) (lf 837755300114546716) (lf 6936804525309719674918)) (node (lf 11806492703664705601568) (lf 3187075) (lf 138546787385388) (lf 11806492703664705601568))) (node (node (lf 3422724115) (lf 876645) (lf 3375485) (lf 134155384815636)) (node (lf 4362346525) (lf 1657395039200723048) (lf 819738698689347608) (lf 93463454760968)) (node (lf 35737953558569) (lf 141303956054201) (lf 7516553256) (lf 972878680487919672)) (node (lf 126458200121538) (lf 3293461) (lf 12482773050) (lf 126458200121538))) (node (node (lf 5838659603) (lf 1990851) (lf 963877533110681628) (lf 1004411580500721714)) (node (lf 1035927981061849222) (lf 16309182643) (lf 819738699360550936) (lf 828755793682972684)) (node (lf 136351858475160) (lf 9298289549712696230074) (lf 524328) (lf 136351858475160)) (node (lf 1769682) (lf 3506487) (lf 136353804124246) (lf 1769682)))) (node (node (node (lf 565253) (lf 16711884953) (lf 3539287) (lf 122606686879752)) (node (lf 14497022105) (lf 15638257831) (lf 1135014320695902262) (lf 1004421477447696454)) (node (lf 15973302438) (lf 16712130743) (lf 85766202261532) (lf 101159633616916)) (node (lf 68723570745373) (lf 2023663) (lf 12482723884) (lf 68723570745373))) (node (node (lf 5033271307) (lf 1826911) (lf 3482023) (lf 127558314950668)) (node (lf 51129237020685) (lf 7449960523) (lf 119859854442586) (lf 4563501064)) (node (lf 134153036562613) (lf 136905775554745) (lf 85769423683612) (lf 8560136018197622521894)) (node (lf 614467) (lf 3318163) (lf 1474624) (lf 614467))) (node (node (lf 14161207443) (lf 13060808272824844976194) (lf 3441023) (lf 122606687125542)) (node (lf 6510092321) (lf 7852679251) (lf 83569326489624) (lf 972878680487821320)) (node (lf 66524279136297) (lf 9445854497302812229816) (lf 1474600) (lf 8560262128882793775160)) (node (lf 50033081278475) (lf 3440927) (lf 14362001472) (lf 50033081278475))) (node (node (lf 12282175639) (lf 7047258181) (lf 1597480) (lf 1099000916571226162)) (node (lf 31338833174537) (lf 1675407239156768868) (lf 10201071640) (lf 846777889042399244)) (node (lf 103916399583387) (lf 16980599029) (lf 7516717096) (lf 103916399583387)) (node (lf 48934106488855) (lf 3408193) (lf 917600) (lf 48934106488855))))))
set_option maxRecDepth 524288 in
private def p11883 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x186a1b5c01f04fe05ea0c3c3750166061a0dbc3a706d206da171c2e306d6048a0c2c1a1030903be26684d3099d00ae01580ee8f4b00fc3d247ab84ba07aa3d4c117017a108407546bf828a04aa228c3d900d50ef6194877085cb005c00886be80bb0ef40e74027804e0ce2020c05d05ca07aa013c3fd08a1000e020802700051e9e04681cc8f4b088c0f147a3820e11521dfc013039e0efc01b47a1810e07323cfc05700d51e7610f81728f37009401c4799803e05ee0bd80e88f2f00f40264795881e09423abc2810eae11521f3c05707cd1e4e1bc82fc8f1f0a1c3c7479185021e3e00f82c382f603aa021c0430586078a032c06505ee04ba027c03d009d0f961e683e487cf01ac1f3845489eb006c278c06b07ce03a2277c4f109de08d427a478d882e0bea3c2c2170f090bd600f81c70dde039a178c2f505e10df61b5837c8f17020404d47898046004c01c83bf039108c6059837504611e1e1d8830506bd10f61d2843c862f0c5c03c81428f0b01cc18982028f070584038831502851e0628587778b7617d23b8c085041d134e11a84d28bef1b542fb82190a0d1b5610982150a1d018e189833880bf018c02f80d2814f031c36a80a7021d1db605480d288b302a40c342bd81be116215dc2bb04c20af20eac0d903a91dae042820c887b093c21e837a887f07c40fc422f874a10fa0edc1c5045d02c605881da88bb07b422e417b8dde073a050c0a102f5029605280a7001905ee0cb817a8ebb0c841d142f185e20e8a3abc2b107720f8a201c4030862094a231c19d08c5075611d83a503a91d1e050817b86d605ea1ffc3a7036f06dc1be842707fd10ee06f843a8883110416d45d3875a174a383c0e90ddf0fac20845d388be13ee22182da89af01fc0a8443f887e0752231c3a7036d1186059837503b5117e06b845b875a06da22cc3af036d10ee1d7843a88a70a2c15c444d836e110e1fe8442889306b420444418882094a222c1d5088310c422043bd877a103221fc37d087b109c215443b836e100c21881d488530a2415a4407850613e2202c28909cd0dbe03282f70259072e0dd81ca86db135c27d41b581c20db20d5c1ab036909460dd836e848300743ab41b9835606e20eac24104a106be0de81d4828706bc0a1424383561daa0d9c1ab036506c60d581b083d300740e441c1838207a20e9c1bd03a5089e12182268197101c06543fd880e10121fdc40707f50f6e20383da80070ff400143eb87fa0faa1e8c3fd07a10f261fe83c8879f10a41e74437887e10f220dc44d0835109e22d8458882f10ec22243e18876109a1e6c4490799097e229825e835b114c0d643df88a6105a1c7c463071d0f06230838e8777117c1c7425f886e097a065c3e101950ed61ef80ca80070f0400142458776000a0d6c3b5000505ee0d6817a8453090c1144201848a0802101c24504050816122820483c306fc0f041e3837e078a0f5c1c103d5093e120824e849b0904126415d81be05722e8c3af0ee1160617b8776846706ec3b6422d848e08b207bc0e101ed043e071810e8257039409541f1838a07c2107c249041d0836124820c84170924105412f81ca04ba096c0e5025907660e181d883af070c0eb42078492081a104c249041108c61238230845f091c11741db848e08ca0b7c1c303b5053e0b7814e88bb092422e456981ca1d722b3c01d039d10ce3bd81ce883b10cc20e43f5889a0fd227cc2fb088f073c207844683b700c415481da829f0c7c03f814e82bb09041d7824e82b3057427c84db02b215a227cc16309f1057627f85d102ba15da27ec0df0b0113de1b9818284a70904129414d80fe0532225c44d0895135e27b84fd09b2056c26b44fd82ce05842b344f782d2057c0b284f689cf0a7c15a44d189a213f40c984e68a070fcc20441cd83760074035877b039913ee28184fa8b0309041d7824f0ee606da2b7c0cd0131140e281816302b215ba281c58102ba174a27dc4fb09c6055c28142a3854e0a8c1d1418586e6061227cc4f902ae13fa1e3c429078d1b5605480c68b8309fc15845bb842e085430043ed87da024c04786ea87db1c1c04686ee87970fb41e544f38daa1c5c047874689d313a427985b902ce16ea279c15902c21702274c4f309d2056c275477f87320e441b1477d819a026a207c429081d0f5e21483d68ef710441ecc3fd07b1115e154845686db0a2414f836c836b0e9c0da477986da0ec41d14355838609240ed434386860d541d143f388a60fca3bbc06503e1072e00981cb006a0efe1df840a8ee306ac3b8436f8026072a1b6c36f06da09e222bc0e108ad1dd6145834f05691dce2018431886610c23b8c0df03711d7617b806502551d5e02b806c88ab0a0407443c3806e0f8c1dfc455078509ee13d82890ebd0d96043803884f71b7c083801104f603a436f875700221d740df83be86c30d941c98360838f06ec0e341cf8376073a1dfc27b07d20efc20781ce8edf0ca4042814e8edb0a0c00e81ce88bb0ca4042820a884301b41f3c3e707ab10ec1ea43dd8196108422d83dc88730cec1a383a288330d041a983a2882b0b84090441380fe05ac04c43f188a610521dbc3b708250fb622983f0877b0ef420c43b9877210e203ec45307d901ee03e807b0019115e01880f687f30fe422e8456836f06ac0db41c9837607223b5c0df0369) (ReplayFast.packedGroup 6 0x15c35486790daa0bb41b1830b0d7d00d60e881bd00ce014c0d680d90146077c06580350c59032e11f81ff03fa185c1ee82268177091c12482eb03e201540e6408b8492091c11b81f700ce0bac02a81f080ef00540688249048e1a5c09186270136023c28385090a161b541828511046a1a6200ac2ab00ea005414081f30d2a01dc02c8639011602da05cc2ed062102de00d842101d1022e05f869880ef00540838626802b0aac03a808b020a005413f82ab016e0d4403a805900ee04dc3d0817880ef0aac03a801d04fe073c20883d9002a016403680770c6e02fc34640778f5201da05bc36b020e188a04ac2c90451005613f81f3055618ec0148015039e10441f580b70556025401440b783e6041c3154095802a03a2045c27f02f5000e15580750cd2197c00f827f039e10241ef83f10006199404a86350cc6088c3d587a48007197c0458667011206f413f801f039e103420b841107b210241f98249048e07142c0865903ce0254309823f03e619a433682e10005022e32f82ab011601d204ac249048e016402b866509a61962045c01f011209fc0e78409076e008404581af004a187a045c08904fe0844124824703fa19940e285810cb207ec02b81cd00f308542dd830b0b8d000e12084f9039a0bf409080b70172000c11d807881130aac03a8089012a02ec212408980b2015c04581d305ee022205dc0bb020e004414080e907c60ee4278808700420924158832d0441025605d808f020e0aac0688211013608441cb82490742137c26e821309c60d6c18584d481170924123805500b207c40e940898492032a010c0210a29014608380e88043048c00e8293052a03c404a815503c60a4412a825904b60a3c124823f03c2108c0e7840908220f7c1ec814302de0d5401080bb0112196428b813303a601640f581c1039a01b40d680a300e60814045810100a20ed20a1c123003a095404a8293052a03c40f08423039e10241f9815505220964147866103ca02ec044867705da04cc095800701ed022600e81cf08120f7c1f9842500ae0734090808902860fdc0f9841d03a608140e041e58282051433b805702410786091801d03c1078e124861502de184a0f0c25504b213e40e782ad0e0d03c6149829501e2108c28a833304aa09643d640f185260a5412a828f0492091c07881d305d6183428a81f100aa001c0e68355011e18a20eec01b00d503c604a8293052a095412c82490a2a183402c801d039a073c204841107be0f640e0806d042a085c2e3813706160c343078791033e1a240b7865c819719dc0b78658812b0a5414980950196145c05d812303a6016407841d3849219940b7869c82470aac03a41018b9e08dc1fd40cb8c1a0a4c14a8095019619dc02b80bb01e309543d3851481970a3c12481d681770924314816f0c3d0256124868302de196a03bc4cd0c7101d6014863280b70b24087402980e20924067823f0246194c3278611018a195c0df803f04fa192c00c81cf08121044205807d07e20f241e883b903f60844306802903c60afc160805b0c9a05bc320861d00460f6c08081ad0b8200e40788075065e0cd4198838f0129016e32b86530c9609f400c81cf08120fc401f80cf018a084401481e305820afc12e81e1037e092412381e500ee17cc13e8019039e10240e8805b035901de0f381f880b701dc13e8019039e10341f084170c22092411f82470ca207142c0864500b602ec18982fa8177080c20f841b01960eec05d824b047900a6306827d0032073c206841708120edc0df8611049208fc1238223044a19440e285810c8a0b84305832f0662097c15f81dd078210742a68201040600a40e9454d8492182411b854c8c1b092414a82930c8205bc326460b85c20bea1edc0190176012a1c7c3db071d103e13f840e8a2b092414a82930cbe05bc34844258492199c0b7869e88470924336816f0d45103e08382b087f7092414a829305c719a40b786a0824701c40918281002e0b8c1f4840f039e192a171c281002e03aa091c123022e1922091c28d070e044c28d86428083088c0204071824618fc038811702261a3c33882c385920a34114c38705a1048e34d82870c7e006416140718d36007c35b8283039e103420b807105be0bec35b80710caa09243538087065a0b7c14181cf08120f7c02c81c1042e1452038c60b0d6e0a0c0e7840d082e10241f984110d4e1864124823f048e1ab40e285810cfa1954001c2e107b20a0c0dd824100ae0bf417d80d501460b8c0918121047208a40cb8071084610941fa83fb01961e0c00187468c171adc14181cf081a105c20883d908120fcc0dd86a70c32092412386b10d5a07142c0867d05c21acc32a824100ae0bec06a80b7024201e411d82fc80f3092411f82470c1a182c03c878500a60ed620d83b48d631adc14181cf08120f7c16f81eb00b21952353c63f0d3600643598249048e1a9c35681c50b0219f432a8057017e1ac403346a78d661a9c11180cf018a091c32a80bf0a891ac61ea840d0391014e02880530359146e16482d089df091c27745178492091c269451584421ac2077c0ef0a36145411d85168a3708dc11c851a88a30a0c0e641e983d2114420847af89a607e23bdc77b00cd1dde196824904321dda3d6c01f09f11336266863e82f700740bd44d3838a1602266c36b020e)) (q (ReplayFast.packedGroup 6 0x10e1118042877b127c1de84bc87bf041c1ef42e585aa0b921f2c3e5047208ec25f43e588f608d423c4081810208221e6c0ab03b5065e2e3821909d902860cb80a0845f08ec06c822e858f0b1416383a286c70ec41b141ef863a07ba15cc15f0b71080e219800083cf079c101426d84da099415c42f384921d72178c2f1025d0b8e143801885bf098421442b5850e0a043ac4049802e03ac1f2804884a309ac13182b4848b038c1fa41bf81fa07420ddc34d08a5025612482f2809b18bc026824900460094171404d8d4a18f40df803f009a108c329404d802e025412283cd0099025634c81bb003e0a1c31786a5085e18f404a8029007e108c12882df089110de14f877485bf008c08c8668812b0b7c1458113022e19bc04a868c85bf0b7c217c66f022618f216fc6b505be0a14329801b0c7a0b2434c8019082210341f5841701d20bf408c83790cd2109407e8070884b0a24168442380b2015c21142df85c20b7c211c67b0a2e1aaa210c23b01b210f2184c309060209e220fc1350edd0bce14e81d685df04140e642a9863e0e8a018c03105520762174c2f305de0e8a173c2e905ce0e8a20ec68501a50bae1d780df05d50c6618d831904f1100e0b385d087f70c7410643f981760aca1fbc77d01890fd6070811e806b07ec01a81f687c701fc04c43e18b7e066c2e643ab838a07da1c7c2d502e10986130826b05a106ce16382d080df00540384069875a13ec0d9400180de00040344331851209ac163834305690ca60c8851c85ff147c2c181970ae10bee1d583a50bd904b6194812c85ef0a1c3cc42db8506007422382fe8373059428c40d781ae06e216bc3e1020e03ec3a042b18e6e03ec36d42a18756111416d42978aee162c0b384da83730a5c0dc425b8502009417d40f781ee096a112c2a105ed03de07b838703f503de07b825a83ff15dc2aa81990a4105c614b845a81ef068c0c5829902e20b5c08e821103fe0f04169839f01ee0f8c06a84d7044a15f42b5815b0b29089606f82b081ef16642bf80f702ce135c27041ff8532084408e81710346062c16983c103fe08942be80d70a45089611282b181b2147a0b8c17104b70c3412541ff87c607fa0b8c2110316068c0aa833102aa0ac40b880d504b50ac61c782d305620fd411280d90a71096e169825b071d0fd616982e505610a5e221829687cf0ab42d643e387c60b9429143e385ca174c2be43e18da203f437443df81f61bd21eec3db02260eda1edc6bb01fa1b0a03dc07b01310f0e0bb814502790f061e183c1020a03e436943c187821b821e1c103020e03ec39d43c181fa1b321ddc0fd0ead072e01281ca862303ec18843b78db203f436543b5876a1b9c07e86ce876b03ec083873e84b70b9412d85e0871f17fc11285e284b70eb412d844d052d0a6614c837d85120ada1aec6df01f61ce207bc0f70b310d562c585870426161219ac59309fa15fa198c577044a161a158c5e10c0217fc2a380d7055e0ac2197c58b0b0e086426d4317820e03ec39a431180460bee00883c301d1048600981210dde1e8a17bc2f70a790a4e14985390b4e064c2eb40d584b6035217bc5db032616aa149c2930332063c2cf42938a4e063429840d585260352156c2ad0a5a063429b41b9875a06e217ac28705e90bae20185d085cb0eac22042d981be0af61d782530ee60af2150c2a10a6a063429542d7872a0e7c160c30706b90afe183835e85630eb416c844308b50ab60cc818f0b490a860cc818f0b45039e08980e6852f0eb416d42958b5e0864272425b8526036c06b84ce84170334023807a8143096c05041ef83de082a149c0df01b2037426342918b9a171c11a85c4851f03c412e425f8542075a12ec5f70f01035628080d50a79079e0f3823084b70fe41be425985320ada12ac2c505a1092e1cd83950711090e233846904f106ae0cd8167035508060b38200847f067429541338476067409941eb81ba07aa0c2c1250309089e0928185019a054a0f5c3ab03d6094a096c08502a100ae14b802a80c3018409640e7802e1e5c1f280e683130d6415d40f78afe056c2b6402d805a03da059c0b3031105f60168226825b05f409641ff8b2607fc2bf423d83da07d2114c3a901ba08641294227828e03da112c0df03fd085e1fa8316840b05fc087420181b608640ff413382ba1dcc09941ff875e100c09941fd80be07c20f5c42f086e0b5a0f2c5530ab206442a841e38b0606542b841e18b36066c2bf41df8b06067c28f41d380ae10520e8c01b07cd073600d80e8838309fc2b340198032073a045c329011506be0cc845e82f7007c172414381ae118a099c3af0485000e001866a815306940d480a90311048613f825082030a0c0e740f186521daa065c28b069a139a05dc29905360e8a051c0cd0189023e178812c81171dc404281f30419018e109806280f30ec41ad407786160d82031c3a900c501b612385fb0a8a08ec2fe40158556005403a405380b2015c33c40518492091c01ac2eb03e1005603b801504fe00740e7841107d60f6401a805303ee01b4028862c80db091c175824903e20154048808f0c4601b406080790c4a04dc2e14053806a0054357808f0c5d00d600a80d101360224155807704fe00740e7841107920f642048003072e09241d082470a0e1424282850b011602ec01a805500b2) (q (ReplayFast.packedGroup 6 0x102c1dc8221065a000c340800f00e2008420786228003003c03a800307420344007801300de03b40a8807101fa0a040e684f507d201541eb805100a60004176809c8027003c03882810026041400a81d103f21e6411c4015801e01d2009c00f00ea003c038828100061a040e3841107b2007c3cf81f90a2e19ca007c00f01a2000c00a81f90a2e00e412482470132004c00e86470cae1874322828305c2073c2038409082210341f983c9082e0bf41bc8029082a01540f88271084900a60b0815f0f35007628b8003003a1a1c33982830051007628b8249048e007402a805703e2188433f82dd011a0a0c1198203081a02d420b879301dd007602c801d07a610240358233011a18c202cc6210cfe0234228401d87e60164170801d03a50166318808d03d10076141823308a210340b0878c801f000c00a81f90a2e00e40de86810c9619d402b800f0c4e0094046806b07a606b4349803f0c71005600a8013801e0074009861c801f192c0078626802b0224325801503e61a5402c80030d020d3401c82490442021c0ee80cb07a6197c03e80f90055022604a8287038e1e6420883d9002a0d3414581f30006034412483a10442139c136808702a2022404ec1dd00aa014c09a812a812b00541a68249044200540f98003010e032c0e4841107b20fac14380e90002022632380f90c8100060ee800100b2030201cc0950d220a1c00f81cf08220fac01c81cd0c9900e600180950d06040c31440158742000c1cb8249019e034400a841d013a09741af830b0f0e091c1484015802a00e404880930c3900e600a83a100060924068809d04ba1e1c1cb835f061613ba00ac01500060344333809d007203e41558003072e0e8415d835f061613bc2b1856101ca159201cc3a100061e1c068809d002a05440fd830d01a20924067825d09d2107200ac29f056e0a2c0fd40038072000c00a808900e1005601c800301da00540fd4089886e07ea036c29f056d019e301824f0a2100e6001818900e200e4033827f00da18c4044802903f2145c3104089831201d2036c189024201c2014c1c7081a105c20883d905c2090417e80b506f200a2033c18900e2000c07680890c4e009403881070022008412484550eae0fa419683c706ca088201cc0ed073a0e5c10581bb00dd000e01c807100060d3c15d40398246000c00a8039016e07dc28b80670d2e1ddc036406781fa0bda01cc1230502000c00a80fd049207cc1a88221010e00e43c4862b019a02fc30d40398492000c1a88221010e07cc091801b002a03f434a862700b2008c01c83c507aa019c05f8638816f0084126406d837e19d2014c247026601b411b82350a95000e001818903f5000e0018071050203f412d8639005202fc0fc80b70a2e090a12dc36b00e105d63ce8174849f08542fc424d80360eea060c0c10d15090e02b86748473145c33a422d826e107a104c2cd059e07ba100c20101060822055c0ab018900be01780d284530294062420f89fa15ea105c0ed05460a7c0374207833210ea100c20701e20c840954027804e0c22052c027014907be013831880f7009c03d41eb804e082a0dac0270369076e0138778801b009c00641c5804e09e20cac317076d064610d81ee82af0a04177414d875e0bea072c2d503d5037e083825a81b7037c256819101be12ec07280e109860b54240819501b611bc034815502ae053424e419581be12ec16a81710323037c0c581c5094a12b40c6848c81bf091406f818b038a06440ca80f7092906460c8818d0336129c07b84928323121c0c8849101ee121206fc4a9048a0b4c134827501be0b440b880f70931065624484af032a12820e2c0e501c6060c1cd824483870f7c1ed41ab8de603ec35e415d85aa037c0b8414f867a0d241d141338c06151c11c85fa819b007402c877b039d009e25584b5004e0eac1754027804e11fc24d81570955009e2558027063e03340aa83ab04ce09bc23584b5029e037c24b812509460adc09982bd032212e2066c0cd095504ce1d882c0819b058c23f4081863e0542031c3990711009e0138497061a0332013c4b9096a057423f84b70266009c06f84aa804f009c04084b1079a0e941d581c5096608d4127842d0896018c17c81f882bb11d421784b5075608ec220413382ca12aa040c21d0101009e25a8027019b07140fc4027804e131423882f90266113c0668169090504ce2188228819b0ea41d581c3038a0ce403183150779009e17c8201004e12ac0668473075607140ce8133047610840b3836706d208b423640cd838a11f40ce823b08420d9c1b4822d0981009e17c815d074a0eac0e181c504760f94232847d03b608b406e80cd0732083c23b8313095606ac0b3802682bb12ac1d581c501be066c0ae843d085610d41b38369084e0ff4116827708d9080617c83cd048608d422184c108da12ac0cd820084870e941d58243049a0f341d2842b086a109c1fe827301ba12ac13bc19b03560e9c2604273879a11b41b4843306f5090e1d283ab04ee099c139826f0486123c06e824f086a0ff420184aa88870f3411a848a888313f42554433833612aa210c3ab084210f406e8464875708441d5442f833a12aa211c74d02261c321d3c369074e0dea040c1c3038a020202ec0cf0745010600f828700ba010215fc39907220d7a111c3b1057d) (ReplayFast.packedGroup 6 0x2cc010410f83220a9c08740ad823e097c07b80330159023e1cc8391011d056e10881550461054602682ba8297052c1758236829f084403b413984aa098409c414b8bfe0abc30040f1831a066c2ba404781e2065a002c005008d04e60fe81b30766053a058c46106e202c402d410b84960952027c03d009e0f2c085408987260222099c5470a860854264405586fe0e0c02a4105837e11840824131836a05da093c5bd0b7e063c29741058f5e04f2031c39300c5026e0f5809a81df0a2412140dd850e0a141408768819b037417240cb827a07e40c381be81130e641cf817e80070b2c0c08003011102a60f680a90bd6067c29e40a9833606642a7409f819a07a2037c21b00de10fa049c759020e1b72016c0f10059005604f801481070d5403bc1ff03a500e635e81070e15005604181d100ee00e40e8808300ee04cc00a808300ee059400a409182b6054200ac01500730aec09880a8805700ac3ca83ee802b04140418039061a0c2c0e880cb002a024c048812703be04e409280c909a20cdc109814b08ba03bc08186e88297132c0cf8512824f04140418039061608b412e4105802a020c01c830b06d900e6041813f03a2032c1e0801503a20d841b6811d010604ec0a58127024a040411a83b304c606ec01740158072005406583c10232041201cc0390106059c18682de82cf0a2c19d8347060e070201cc015027e020a00ac039002a032c0418167078204640ed850d055e0c2c287416780720d8406583c1023200540ed84230666143a01cc07500720714120410583b6041c11c409382ce05a410140918126024408242038a1600560e880cb010607ec14680150a36080a00ac3c106060052101c4f30226057a016c02d0419074615d81678106059403b4105820a1b1a0b2c08302ca080c212416584460c6c16782b681970cbc04180770106080c0e6831d04461092057c457005a0fea041c1670b3a032c0b18083015305940e840838abe032c3bf80af078208ac18e83630602020c08c83e103be014c04280a8819702bc145834706760964047802e815f08fc057855f019609ec0b284e706b9032e11f80ca815f02bc11fc23f038a09041b04243853a0ada120c20305120b4415b829b020108fe11f8167815e059a11fc36104060afc102842482cf0aec06581670ebd08e636d81170d79089e08c822683fb09c40fe42378bca0abc2f141b587060dfc0da423587660702072c2ad01ca0f9a047c28d011e0dfc16842318b8e0bac2df422b8b8e13b410a85c282cf172c2af82af0b91058e2af81630b7d02be05784d50aba059c2e540278696009a105c38d07fd07a60f485a6840b0ec41c4420384d6098c15b420187320e441ad41fd84ca0b42098c131052d06e60de819181ee0402013c33f011e009a00ac2cf0029020e041819080bf0b1402f4187830e134a0b1c16309d905a60fe81b902c605a42f441fd8afa16540b384de83ef07dc17f819d031e15d20fbc5250652147a06fc7630dc6037c3b041bf837e04f201ac1f700a200d20fac52f0b7e06742e6417f82fe00ba0f6c1ed0b5506962d782eb0b4d014e0d48053034907b611f85b683d316d40ce852681f3040c07c86ce83bf077c08281030dcd077e3aa81070db505963af81070dbd02b605280ac82670a542d94131826213fc0b2850e817704cc05d854b046e17f20eec6e5020e1d9a08ac3dd062e04541ef412b804207d2054c12b015106ee0dd81a683b71d2c089870a815f172c0b4816509d5011e02380a5015e069a0ecc74302261c0205cc135017102b605681a6826305a40b185e4816706a40d38131016506e60dc850083a715dc16c858683a315dc1758586839b161c26d82150b0907260c080fc812b02542e581650571058610e878a82bf05840af4071808a0812037c06f00e1071e14481c080ab01543ba4075851210a41308385070201d20e2c39f072a0d7a0e0c08f05a106fe03281f881670dd405941bd859e0b340ad41bb81560dda0dac15b005d01661d88058835b08441474149829200ba0cbc569040105fe1798325038901c603881f882c30fb435c80910d81057e1f686bc82b70c9c19181c482af0cfc1a5802e829f0cac017412382fe011402d410f81b60e1416682cf00e20712007c00f0bc104061c08385005d03f61a28357005d03a607b825481cb14fc0c985dc81a71bb438787110dfa074c28181008093012416840cd81a6033429c40d3833606642a540d1878605e2067c1df0332066c292404983de0122066c19f0bcd032e0cb85ca81830a140e6405d8456017205ec36f08c2134a05dc23b046a1512056c0af015a003205bc1ed0461027614481b5036500e61468387084a06cc12a803904a102562ad85cb02b61572000c001029d023e00082c6811b000420c408980020bc203ec001011d01d600083f880e30004174406f80020b9a02fc0010661016600082a880ab000405d405380021db2028c00100bd01360008342809300040ed4039800210e2017c001074500a600080d28043000417481fc803b000401781d8802b0004070837f07060b3415181c4802702f408b8048801f177c10a84fe800700240874001809a000c0078071000201d40468627038210441f581568007003c03880030d0209fc00981fb00de03f43cc40138002021c124800f00ea01c400186810382)))) (q (q (ReplayFast.packedGroup 6 0x157c29781dd017e034a006c005019100260028155001200342c4800307361164169801104aa009403d80690045004601a824a801b00240018005016a047414c83b5032a04540e1817b0022013c1e7825707d203aa004c0050532047400483b50006045404181c280130b4c0aa85890aee035c2904005802e001c001811f048a00dc09b81f903f601440098261000a00f40be800d005203cc0bb834500ba0022009c0170006001c1c283810025005e169818b02aa005c2d880690b4d005e08e82d30316055400b858900d215da011c2110045005e14c8003032a044c0e1401381b6005c009401f8006001c1cf82cf059a0fd403f400b831600ca002c00b0009007610581708033067c06c823b05420e34117401787620824017400180020764143803b02261d2400c841107a202fc00b80118022012a000c6f7000200ec380870d046610441f580c1007200fc0d54001851a1c0c384808f0e020444143801f0dfe0e1c0fe826104aa00040e7840907e2010c382803b00821bec09a8061017a00740234041803e0a1c0e7841107b2015c0af806a8003000405c81f30df60104382403f880a0cb416d83790092005201ec3570765009601281e303c900ee375803b0f1e1c7a01dc11300061c5a01bc00702f205cc18f81470202014a009c013023d00d61c380c8805b05cc07a811e8027004c0bb402b8056001c0ac4011807a00fc008402b805603cc06d82288057001c0aa812d002a0884051808080431b1437680210e4e1c8c08382f50226000c38c40218d8a0a2439180210e3a01b400a8713057603fc077834d0e4a017c141802a804301e40c4805503f5002603781fa8007008403d851b006a01d40318009008a031c003851b004201d401a8003007600dc031800902ee0134197825d00b20ed407a80310059002601080750a36000c01d80370012001c02d404d8a3601d401a8063006e0084001803b0012001c026805900b7016c113817680b3008403a851b000600ec01b8007008a021c149404d804201d401a80030ec61d94371827d02320c4439e400380ea00dc28d800901d200d415d816d009a0ec4001813c806f008400a403580420b24004800701c6046c00a80350a3604040dc81ef02ed00d6010807a801300840038009023600540b98179063e040401a40098012008401b400981c601d403882cf037a0024058810b010a0084003801502f20ec40954009800e0b24071811b023202440a98179076201641b9805b001201f2038c021006b01ec28d4021804201c40a74021806a046408d80710422001c044807700e60e040468359076a0354010408d806a046c08c807700e60e0404480710422001c06a802101f20ac203bc11900ee08440388089000e035408c8021006a038c0bb8179057606e41da408980ea046c08c803506e601cc003808902ee05e409281a10279022608d8119006a0dcc039807785760f02039c08d01fa0f0201ac071000e07f416484250232046c1088075021201dc16b8089006a01cc049802301aa13f41d685970a4606dc0508591016e15ca049c20f0b1d00d60c581f5006a07da039c00701aa008c27e83ad08b6165c29184df080206dc05083ff00e6106c2c885730716079a044c55703c20cd203bc071017601c400380d50592109408c821100ee11840d3808880ef01c400380d50422008c03b82d90b260e3c2c6408980420ed203bc0cf0a4e06742ac4035827e04f401a812500ed01fe04481ef044101c6164807f00e2031203fc2c9014d01d614680070592038c28d830500ea046c098407582360a3428d830507060dfc00382c901c605fc110801480bf1b2402f80930e61017e37886c90e560a1c144805f00da1cb438a804901f6039c03f871b00ea0e0408d808c81270484395407f8e5e1bc439480c9022e01fa02fc21103f50126144826105660d4c1a081c6806f017c00a4023800e008c26c402581e20792011c57f0afa03342bc40118e9e1b5c00887330046040c083874500921d4a011c0230ea2009414383be80470044018873280231b5c00880fb0e9e008c1e4841105c61be2011c023006d0126070829f023a0a240248428810f05e40c2817681070b5c03fc0c30a4d01ee14681fa80bf001c0b9404980be012203cc05f084901de0bb81c9025d019620085f5042e1752010c0e500420b94112403b81b6082403c4035801204a402d4021804200d4299818d0a7500d60c981990bb100ce0fa84f7024d00862d48529031e1682009c11d0291001e00983f70026001c209807f02c200a406d80a501e6008401940078026001c2b780c4800f025c00980070052036c0524007800e004c0558161019205d40d1813703f207f40f840218192075c12f8053054a0402009c01300420052009c0130042104c10f821d006a02b409f4013802600841f14013843e0874108803501b6008415d807b007602540328077029600e439082b50025019604a82bb0106052c3aa4035804200d406d83e3013201ec0f5810d0586019201ac02107c6005410f821d010e0aec00a8211006a06a41c380dc80cb07e4032813a806b025403b80930782052c0b786e103961d6a010c0210f16036c04d81fb006a0a34058851a8043036c10f815b02d608740108105015b0c3418781388043087c0ad821d012e00a409b812303f202b408e810f0766) (ReplayFast.packedGroup 3 0x5e04f815d0be1004e11d819d0039004629c85a70032179a007c5b10c0a00360cd843b04761522005c005002a08440158003000300040d2400985aa17ba002c0030012047c01880030012047c003800b02ee001400682bb001e06b414980df0442022c068400f828a000c0038183011e0342005c00b001a000c004811f01da0014003815502da115c008801302a2081407e8261015e027c06a80df039a003c099806703ba06c411d80648027000c004811f013a00441008005001605b410d80ca8023023c0ab400b8006002406d800702f200b401380050006002408f800702e60514006800b004200b41be81410036)) (q (ReplayFast.packedGroup 2 0x8ec10385e2801b0034008853e801b001c06a80130019003e005800f0036152a007c00f0bd9006e005800701aa005c00e801b0a2100760a68253086a0ff40d785e68037005c0058007043208442f3860700ce081c185823d0175005e2da800b0a4e075421a83fd0286169a009c0170026149c0cd815d0a81) (q (ReplayFast.packedGroup 1 0x26004830d0016002407b80050202007c00a400b800a04fa004c009001a17fa004c00d001602a400380d50bc200240b8400d801e002c00b800d0032) (ReplayFast.packedGroup 0 0xc0028009000e005410881630001)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11883 : (runProg 5 (evenMask 217) (s11883,get4 s11883 0) p11883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h74 h82 h84 h86 h88 h96 h100 h102 h104 h106 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u118 (R u104 (R u102 Z1953 102) 104) 118)
  have u98 := (R u118 (R u104 (R u102 Z1962 102) 104) 118)
  have u110 := (R u118 (R u104 (R u102 Z1964 102) 104) 118)
  have u70 := (R u118 (R u104 (R u102 Z1966 102) 104) 118)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u104 (R u88 Z2901 88) 104) 118)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u87 := (R (R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96) u120 120)
  have u72 := (R (R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96) u120 120)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have u103 := (R u104 (R u102 (R u72 Z2060 72) 102) 104)
  have u112 := (R u104 (R u102 (R u72 Z2071 72) 102) 104)
  have u71 := (R u87 (R u79 (R u72 Z334 72) 79) 87)
  have u8 := (R u72 Z353 72)
  have u68 := (R u104 (R u88 (R u72 Z398 72) 88) 104)
  have u80 := (R u104 (R u88 (R u72 Z399 72) 88) 104)
  have u23 := (R u87 Z1129 87)
  have u66 := (R (R (R (R (R Z87 u68 68) u70 70) u74 74) u82 82) u98 98)
  have good : Claims4 f s11883 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z2210,Z3616,(R (R (R Z5784 u36 36) u100 100) u112 112)⟩,⟨(R u79 Z545 79),(R u49 (R u18 Z2545 18) 49),(R (R Z4238 u84 84) u112 112),(R Z6456 u98 98)⟩,⟨Z980,(R u106 Z2994 106),(R (R Z5008 u96 96) u112 112),(R (R Z6972 u70 70) u98 98)⟩,⟨Z1491,(R u118 Z3212 118),(R (R Z5266 u84 84) u96 96),Z1491⟩⟩,⟨⟨Z88,(R (R Z2293 u100 100) u112 112),Z3735,(R Z5980 u68 68)⟩,⟨(R u15 Z621 15),(R u113 Z2632 113),(R Z4470 u96 96),(R Z6588 u110 110)⟩,⟨(R (R Z1259 u17 17) u26 26),(R u127 Z3056 127),(R (R (R Z5063 u36 36) u84 84) u100 100),(R Z7115 u74 74)⟩,⟨Z1533,(R u127 Z3258 127),(R (R Z5355 u86 86) u103 103),Z1533⟩⟩,⟨⟨(R u1 Z206 1),(R u63 (R u15 Z2411 15) 63),Z3831,(R Z6108 u74 74)⟩,⟨Z690,(R u49 Z2717 49),Z4704,(R (R Z6726 u68 68) u70 70)⟩,⟨Z1341,Z3105,(R (R (R Z5149 u36 36) u100 100) u103 103),(R Z7392 u110 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3327,(R (R Z5540 u26 26) u96 96),(R u49 (R u1 Z1679 1) 49)⟩⟩,⟨⟨(R u65 Z449 65),(R u113 Z2525 113),Z3885,Z6260⟩,⟨(R u113 (R u65 Z853 65) 113),(R u49 Z2921 49),(R (R Z4934 u84 84) u120 120),(R Z6826 u68 68)⟩,⟨Z1404,Z3121,(R (R (R Z5227 u26 26) u84 84) u103 103),Z7700⟩,⟨(R Z1893 u38 38),Z3467,(R (R (R (R Z5713 u36 36) u96 96) u100 100) u112 112),(R Z1893 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2237,Z3632,(R (R Z5824 u103 103) u112 112)⟩,⟨Z567,(R u118 (R u113 Z2568 113) 118),(R (R Z4270 u86 86) u96 96),Z6500⟩,⟨Z1023,(R u106 Z3005 106),(R (R Z5016 u36 36) u100 100),(R (R Z6978 u70 70) u110 110)⟩,⟨(R Z1499 u95 95),(R Z3226 u110 110),(R (R (R (R Z5274 u36 36) u84 84) u100 100) u120 120),(R Z1499 u95 95)⟩⟩,⟨⟨(R u1 Z103 1),Z2318,Z3756,(R Z5996 u68 68)⟩,⟨(R u79 Z647 79),(R u113 Z2636 113),(R (R (R Z4514 u36 36) u96 96) u100 100),Z6656⟩,⟨Z1267,(R u127 Z3063 127),(R (R Z5080 u86 86) u103 103),(R Z7127 u74 74)⟩,⟨(R (R Z1552 u86 86) u96 96),(R u63 Z3270 63),(R (R (R Z5365 u86 86) u96 96) u103 103),(R (R Z1552 u86 86) u96 96)⟩⟩,⟨⟨(R Z268 u8 8),(R u127 (R u79 Z2446 79) 127),Z3854,(R Z6128 u74 74)⟩,⟨(R (R (R (R Z723 u70 70) u74 74) u80 80) u110 110),(R u118 (R u113 Z2733 113) 118),(R (R Z4911 u36 36) u100 100),(R (R Z6747 u68 68) u74 74)⟩,⟨Z1376,Z3109,(R (R (R Z5154 u36 36) u100 100) u120 120),(R Z7430 u110 110)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z3359,(R (R (R (R Z5548 u26 26) u36 36) u100 100) u120 120),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R u113 Z2529 113),(R Z4060 u86 86),(R Z6280 u110 110)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u26 26),(R u113 Z2943 113),(R Z4966 u26 26),(R (R Z6878 u68 68) u110 110)⟩,⟨Z1414,(R u63 Z3127 63),(R (R (R Z5237 u36 36) u84 84) u100 100),(R Z7767 u98 98)⟩,⟨(R Z2107 u42 42),Z3495,(R (R Z5748 u96 96) u112 112),(R Z2107 u42 42)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z2242,Z3641,(R Z5882 u74 74)⟩,⟨Z581,(R u49 Z2596 49),(R Z4310 u86 86),(R Z6536 u98 98)⟩,⟨(R u18 Z1081 18),Z3013,(R (R Z5020 u36 36) u100 100),(R Z6991 u70 70)⟩,⟨Z1504,(R u127 Z3248 127),(R (R Z5303 u84 84) u112 112),Z1504⟩⟩,⟨⟨(R u65 Z130 65),(R Z2344 u110 110),Z3762,(R Z6028 u68 68)⟩,⟨(R u79 Z659 79),(R Z2671 u36 36),(R (R Z4568 u36 36) u100 100),Z6680⟩,⟨Z1315,Z3082,(R (R Z5128 u36 36) u100 100),(R Z7171 u74 74)⟩,⟨(R Z1627 u24 24),(R u127 Z3291 127),(R (R (R (R Z5379 u36 36) u86 86) u100 100) u120 120),(R Z1627 u24 24)⟩⟩,⟨⟨(R u15 Z315 15),(R Z2478 u40 40),Z3864,(R Z6148 u74 74)⟩,⟨(R u79 Z753 79),(R (R u118 (R Z2801 u86 86) 118) u120 120),Z4919,(R (R Z6775 u68 68) u110 110)⟩,⟨(R Z1392 u95 95),Z3113,(R (R Z5196 u84 84) u86 86),(R Z7453 u101 101)⟩,⟨Z1783,Z3380,(R (R (R Z5598 u36 36) u96 96) u100 100),Z1783⟩⟩,⟨⟨(R u15 Z518 15),(R u113 Z2534 113),Z4120,Z6340⟩,⟨(R Z941 u17 17),(R u113 Z2953 113),(R (R Z4975 u26 26) u112 112),(R (R Z6900 u70 70) u74 74)⟩,⟨Z1436,(R u127 Z3153 127),(R (R Z5247 u84 84) u96 96),Z1436⟩,⟨Z2135,Z3517,(R (R (R Z5767 u36 36) u100 100) u103 103),Z2135⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2261,Z3703,Z5942⟩,⟨(R (R (R Z612 u68 68) u74 74) u80 80),(R u113 Z2621 113),(R (R Z4410 u26 26) u120 120),(R (R Z6556 u98 98) u110 110)⟩,⟨(R u88 (R u87 Z1156 87) 88),(R u127 Z3045 127),(R Z5052 u112 112),(R Z7071 u74 74)⟩,⟨Z1514,(R u127 Z3253 127),(R (R Z5310 u84 84) u120 120),Z1514⟩⟩,⟨⟨(R Z165 u36 36),Z2358,Z3794,(R (R Z6064 u70 70) u98 98)⟩,⟨Z684,(R (R Z2697 u84 84) u100 100),(R (R Z4588 u36 36) u100 100),(R (R (R Z6713 u68 68) u70 70) u74 74)⟩,⟨(R (R Z1335 u74 74) u82 82),Z3094,(R (R (R Z5138 u36 36) u96 96) u100 100),Z7338⟩,⟨(R Z1631 u24 24),Z3320,(R (R Z5510 u26 26) u96 96),(R Z1631 u24 24)⟩⟩,⟨⟨(R u1 Z415 1),(R u49 Z2515 49),Z3874,Z6244⟩,⟨(R u15 Z762 15),(R (R Z2881 u24 24) u54 54),(R (R Z4926 u84 84) u96 96),(R Z6790 u68 68)⟩,⟨Z1400,Z3117,(R (R Z5207 u84 84) u86 86),(R Z7649 u98 98)⟩,⟨(R (R Z1814 u100 100) u103 103),Z3420,(R (R Z5655 u96 96) u103 103),(R (R Z1814 u100 100) u103 103)⟩⟩,⟨⟨(R u15 Z531 15),(R u113 Z2540 113),Z4172,Z6428⟩,⟨(R u18 Z972 18),Z2965,(R (R Z4981 u36 36) u100 100),(R (R Z6938 u70 70) u101 101)⟩,⟨(R (R Z1446 u84 84) u96 96),Z3177,(R (R (R Z5260 u84 84) u96 96) u103 103),(R (R Z1446 u84 84) u96 96)⟩,⟨(R (R u106 (R (R Z2187 u74 74) u98 98) 106) u110 110),Z3589,(R (R Z5778 u36 36) u100 100),(R (R u106 (R (R Z2187 u74 74) u98 98) 106) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z2212,Z3618,(R (R (R Z5785 u36 36) u100 100) u112 112)⟩,⟨(R u79 Z551 79),(R u49 Z2549 49),(R Z4252 u84 84),Z6460⟩,⟨(R u18 Z984 18),Z2998,(R Z5010 u96 96),(R (R Z6974 u70 70) u101 101)⟩,⟨(R Z1495 u95 95),(R u118 Z3214 118),(R (R Z5267 u84 84) u96 96),(R Z1495 u95 95)⟩⟩,⟨⟨(R u1 Z91 1),Z2300,Z3737,(R Z5984 u68 68)⟩,⟨(R u15 Z622 15),(R u113 Z2633 113),(R (R Z4476 u36 36) u100 100),Z6600⟩,⟨(R (R Z1260 u17 17) u26 26),(R u127 Z3057 127),(R (R Z5069 u84 84) u112 112),(R (R Z7118 u74 74) u98 98)⟩,⟨Z1545,(R u127 (R Z3263 u95 95) 127),(R (R Z5359 u86 86) u112 112),Z1545⟩⟩,⟨⟨(R u1 Z213 1),(R u63 (R u15 Z2417 15) 63),Z3832,(R Z6112 u74 74)⟩,⟨Z691,(R u49 Z2719 49),(R (R Z4710 u112 112) u120 120),(R (R Z6728 u68 68) u70 70)⟩,⟨Z1366,Z3106,(R (R Z5151 u36 36) u100 100),(R Z7424 u98 98)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3352,(R (R (R Z5545 u26 26) u36 36) u100 100),(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨(R u65 Z450 65),(R u113 Z2526 113),Z3886,(R Z6264 u101 101)⟩,⟨(R u113 (R u65 Z856 65) 113),(R u49 Z2930 49),(R Z4935 u84 84),(R Z6834 u68 68)⟩,⟨Z1411,Z3122,(R (R (R Z5231 u26 26) u84 84) u112 112),Z7724⟩,⟨(R Z1896 u38 38),Z3489,(R (R (R (R Z5714 u36 36) u96 96) u100 100) u120 120),(R Z1896 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2238,Z3633,(R (R Z5828 u103 103) u112 112)⟩,⟨Z576,(R u113 Z2569 113),(R Z4296 u86 86),Z6512⟩,⟨(R (R Z1046 u17 17) u23 23),(R u106 Z3007 106),(R (R (R Z5017 u36 36) u100 100) u112 112),(R Z6979 u70 70)⟩,⟨Z1500,(R u63 Z3237 63),(R (R (R Z5275 u36 36) u84 84) u100 100),Z1500⟩⟩,⟨⟨(R u1 Z104 1),Z2340,Z3759,(R Z6008 u68 68)⟩,⟨(R u79 Z648 79),Z2647,(R (R (R Z4516 u36 36) u96 96) u100 100),(R Z6660 u110 110)⟩,⟨Z1285,Z3068,(R (R Z5084 u86 86) u112 112),(R (R Z7136 u74 74) u98 98)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R u63 Z3272 63),(R (R (R Z5369 u86 86) u96 96) u112 112),(R u63 (R u15 Z1563 15) 63)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z2470,Z3860,(R (R Z6132 u74 74) u98 98)⟩,⟨(R u15 Z741 15),(R u113 Z2744 113),Z4915,(R Z6764 u68 68)⟩,⟨Z1382,Z3110,(R (R Z5156 u36 36) u100 100),Z7431⟩,⟨(R (R Z1735 u36 36) u38 38),Z3372,(R (R (R Z5549 u26 26) u36 36) u100 100),(R (R Z1735 u36 36) u38 38)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R u113 Z2530 113),(R (R Z4084 u36 36) u100 100),Z6284⟩,⟨(R (R u18 (R Z889 u17 17) 18) u26 26),(R u113 Z2946 113),(R (R Z4968 u26 26) u96 96),(R (R Z6889 u70 70) u74 74)⟩,⟨Z1423,(R u63 Z3128 63),(R (R Z5243 u84 84) u112 112),Z1423⟩,⟨(R Z2108 u42 42),Z3496,(R (R Z5749 u96 96) u112 112),(R Z2108 u42 42)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2248,Z3642,Z5890⟩,⟨Z585,(R u49 Z2597 49),(R Z4374 u26 26),(R (R Z6540 u98 98) u101 101)⟩,⟨(R u18 Z1082 18),(R u63 Z3024 63),Z5046,(R Z7057 u74 74)⟩,⟨Z1508,(R u127 Z3249 127),(R (R (R Z5307 u84 84) u112 112) u120 120),Z1508⟩⟩,⟨⟨(R (R Z139 u68 68) u71 71),(R (R Z2345 u101 101) u110 110),Z3763,(R (R Z6032 u70 70) u74 74)⟩,⟨(R u79 Z660 79),(R (R Z2694 u100 100) u120 120),(R (R Z4572 u36 36) u100 100),(R Z6692 u110 110)⟩,⟨Z1318,Z3085,(R Z5130 u103 103),(R Z7299 u101 101)⟩,⟨(R Z1628 u24 24),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z5380 u36 36) u86 86) u100 100),(R Z1628 u24 24)⟩⟩,⟨⟨(R u15 Z318 15),(R Z2479 u40 40),Z3866,(R (R Z6156 u74 74) u110 110)⟩,⟨(R (R (R u79 (R Z757 u71 71) 79) u80 80) u95 95),Z2806,Z4920,(R Z6776 u68 68)⟩,⟨(R Z1393 u95 95),Z3114,(R (R (R Z5197 u84 84) u86 86) u96 96),(R Z7465 u101 101)⟩,⟨(R Z1788 u36 36),Z3412,(R Z5606 u96 96),(R Z1788 u36 36)⟩⟩,⟨⟨(R u15 Z519 15),(R u113 Z2535 113),(R Z4128 u86 86),Z6404⟩,⟨(R u87 Z960 87),(R u113 Z2955 113),(R Z4977 u26 26),(R Z6920 u70 70)⟩,⟨(R (R Z1441 u84 84) u96 96),(R u127 Z3154 127),(R (R Z5254 u84 84) u112 112),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u106 Z2165 106),Z3553,(R (R Z5774 u36 36) u100 100),(R u106 Z2165 106)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R u106 Z2271 106),Z3719,(R (R Z5956 u68 68) u70 70)⟩,⟨(R (R (R Z613 u68 68) u74 74) u80 80),(R u113 Z2622 113),(R (R Z4432 u36 36) u100 100),(R Z6560 u98 98)⟩,⟨(R u88 (R u87 Z1159 87) 88),(R u127 Z3049 127),(R Z5053 u112 112),(R Z7081 u74 74)⟩,⟨Z1515,(R u127 Z3254 127),(R (R Z5311 u84 84) u120 120),Z1515⟩⟩,⟨⟨Z194,Z2364,Z3823,(R Z6080 u70 70)⟩,⟨Z686,(R (R (R Z2698 u84 84) u100 100) u120 120),(R (R Z4634 u103 103) u112 112),(R (R Z6715 u68 68) u70 70)⟩,⟨(R (R Z1338 u74 74) u82 82),Z3099,(R (R Z5140 u96 96) u103 103),Z7340⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3321,(R Z5519 u26 26),(R u49 (R u1 Z1669 1) 49)⟩⟩,⟨⟨(R u1 Z423 1),(R u49 Z2516 49),Z3875,Z6248⟩,⟨(R u15 Z764 15),(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z4927 u36 36) u84 84) u100 100),(R Z6818 u68 68)⟩,⟨Z1401,Z3118,(R (R Z5222 u26 26) u84 84),Z7657⟩,⟨(R Z1817 u103 103),Z3439,(R (R Z5659 u96 96) u112 112),(R Z1817 u103 103)⟩⟩,⟨⟨(R u79 Z539 79),Z2541,(R Z4176 u112 112),(R Z6436 u110 110)⟩,⟨(R u18 Z973 18),(R (R Z2989 u26 26) u42 42),Z4989,(R Z6959 u70 70)⟩,⟨Z1471,Z3200,(R (R Z5262 u84 84) u96 96),Z1471⟩,⟨(R (R u106 (R (R Z2188 u74 74) u98 98) 106) u110 110),Z3596,(R (R (R Z5779 u36 36) u100 100) u112 112),(R (R u106 (R (R Z2188 u74 74) u98 98) 106) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2214,Z3619,(R (R (R Z5787 u36 36) u100 100) u120 120)⟩,⟨(R u79 Z557 79),(R u49 (R u18 Z2550 18) 49),(R (R Z4258 u26 26) u86 86),Z6476⟩,⟨(R u18 Z985 18),(R u106 Z3003 106),(R (R (R Z5013 u36 36) u100 100) u103 103),(R Z6976 u70 70)⟩,⟨(R Z1496 u95 95),(R u118 Z3218 118),(R (R (R Z5271 u36 36) u84 84) u100 100),(R Z1496 u95 95)⟩⟩,⟨⟨(R u1 Z92 1),Z2303,Z3741,(R Z5988 u68 68)⟩,⟨(R u79 Z645 79),(R u113 Z2634 113),(R Z4498 u112 112),(R (R Z6616 u101 101) u110 110)⟩,⟨Z1262,(R u127 Z3061 127),(R Z5072 u84 84),(R Z7119 u74 74)⟩,⟨(R (R Z1548 u86 86) u96 96),(R u63 Z3267 63),(R (R Z5360 u86 86) u120 120),(R (R Z1548 u86 86) u96 96)⟩⟩,⟨⟨(R u65 Z237 65),(R u63 (R u15 Z2420 15) 63),Z3847,(R Z6120 u74 74)⟩,⟨(R (R (R (R Z719 u70 70) u74 74) u80 80) u110 110),(R u118 (R u113 Z2727 113) 118),Z4732,(R (R Z6737 u68 68) u74 74)⟩,⟨Z1369,Z3107,(R (R Z5152 u36 36) u100 100),(R Z7426 u101 101)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3355,(R (R (R Z5546 u26 26) u36 36) u100 100),(R u113 (R u65 Z1705 65) 113)⟩⟩,⟨⟨(R u65 Z452 65),(R u113 Z2527 113),Z4052,Z6272⟩,⟨(R u113 (R u65 Z857 65) 113),(R u49 Z2932 49),(R (R (R Z4942 u36 36) u86 86) u100 100),(R (R Z6835 u68 68) u110 110)⟩,⟨Z1412,Z3123,(R (R (R Z5232 u26 26) u84 84) u120 120),Z7726⟩,⟨Z1990,Z3491,(R (R (R Z5715 u36 36) u96 96) u100 100),Z1990⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z2240,Z3637,(R Z5853 u112 112)⟩,⟨Z579,(R u118 (R u113 Z2572 113) 118),(R (R Z4298 u86 86) u112 112),(R Z6520 u110 110)⟩,⟨(R u87 Z1063 87),(R u106 Z3010 106),(R (R (R Z5018 u36 36) u100 100) u120 120),(R Z6981 u70 70)⟩,⟨Z1502,(R u63 Z3238 63),(R (R (R Z5288 u84 84) u103 103) u112 112),Z1502⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z2342 u101 101) u110 110),Z3760,(R Z6012 u68 68)⟩,⟨(R u79 Z656 79),Z2656,(R (R Z4538 u96 96) u112 112),Z6664⟩,⟨Z1286,Z3071,(R (R Z5085 u86 86) u120 120),(R Z7166 u74 74)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R u63 Z3273 63),(R (R (R Z5370 u86 86) u96 96) u120 120),(R u63 (R u15 Z1569 15) 63)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z2475 u40 40),Z3861,(R Z6136 u74 74)⟩,⟨(R u79 Z747 79),(R u118 (R u102 Z2787 102) 118),Z4916,(R Z6767 u68 68)⟩,⟨(R Z1388 u95 95),Z3111,(R Z5166 u103 103),Z7433⟩,⟨(R (R Z1736 u36 36) u42 42),Z3375,(R (R (R Z5550 u26 26) u36 36) u100 100),(R (R Z1736 u36 36) u42 42)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R u113 Z2531 113),Z4104,Z6292⟩,⟨Z917,(R u113 Z2947 113),(R (R (R Z4969 u26 26) u36 36) u100 100),(R (R Z6890 u70 70) u74 74)⟩,⟨Z1424,(R u127 Z3151 127),(R (R Z5244 u84 84) u120 120),Z1424⟩,⟨(R u106 Z2110 106),Z3498,(R (R Z5751 u96 96) u120 120),(R u106 Z2110 106)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2249,Z3661,Z5918⟩,⟨Z588,(R u49 Z2598 49),(R (R Z4378 u26 26) u96 96),(R Z6548 u98 98)⟩,⟨Z1084,(R u63 Z3025 63),(R Z5047 u112 112),(R Z7067 u74 74)⟩,⟨Z1509,(R u127 Z3250 127),(R (R Z5308 u84 84) u112 112),Z1509⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z2351,Z3764,(R Z6040 u70 70)⟩,⟨Z671,(R (R Z2695 u84 84) u120 120),(R (R (R Z4576 u36 36) u100 100) u112 112),(R Z6700 u110 110)⟩,⟨Z1321,Z3086,(R Z5134 u112 112),Z7304⟩,⟨Z1629,Z3317,(R (R (R Z5381 u36 36) u86 86) u100 100),Z1629⟩⟩,⟨⟨Z406,(R u49 Z2509 49),Z3868,(R Z6160 u74 74)⟩,⟨(R u15 Z759 15),(R u63 Z2814 63),(R (R Z4923 u26 26) u84 84),(R Z6781 u68 68)⟩,⟨Z1394,Z3115,(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),Z7640⟩,⟨(R Z1789 u36 36),Z3417,(R (R (R Z5613 u36 36) u100 100) u112 112),(R Z1789 u36 36)⟩⟩,⟨⟨(R u15 Z524 15),(R u113 Z2536 113),(R (R Z4152 u36 36) u100 100),(R Z6412 u98 98)⟩,⟨(R u87 Z961 87),(R u113 Z2956 113),(R Z4978 u26 26),(R Z6929 u70 70)⟩,⟨(R (R Z1442 u84 84) u96 96),(R u127 Z3166 127),(R Z5257 u84 84),(R (R Z1442 u84 84) u96 96)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u110 110),Z3575,(R (R (R Z5775 u36 36) u100 100) u112 112),(R (R u106 (R Z2183 u98 98) 106) u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u106 Z2272 106),Z3722,(R (R Z5960 u68 68) u74 74)⟩,⟨(R (R Z614 u74 74) u80 80),(R u113 Z2623 113),(R Z4454 u112 112),Z6580⟩,⟨(R u88 (R u87 Z1162 87) 88),(R u127 Z3050 127),(R Z5061 u84 84),(R Z7107 u74 74)⟩,⟨Z1516,(R u127 Z3255 127),(R (R (R (R Z5330 u26 26) u36 36) u86 86) u100 100),Z1516⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z2370 u38 38) u42 42),Z3829,(R (R Z6088 u70 70) u110 110)⟩,⟨Z688,(R (R (R Z2699 u84 84) u100 100) u120 120),Z4692,(R (R Z6719 u68 68) u70 70)⟩,⟨(R (R Z1339 u74 74) u82 82),Z3100,(R (R Z5144 u96 96) u112 112),Z7348⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3324,(R (R (R Z5522 u26 26) u36 36) u100 100),(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨(R u1 Z426 1),(R u49 Z2518 49),Z3881,Z6252⟩,⟨(R u15 Z765 15),Z2912,(R Z4931 u84 84),(R (R Z6819 u68 68) u98 98)⟩,⟨Z1402,Z3119,(R (R (R Z5224 u26 26) u84 84) u96 96),(R Z7662 u101 101)⟩,⟨Z1885,Z3462,(R (R Z5660 u96 96) u120 120),Z1885⟩⟩,⟨⟨(R u79 Z543 79),(R u49 Z2543 49),Z4184,Z6440⟩,⟨(R u18 Z974 18),(R (R Z2990 u26 26) u42 42),Z5000,(R Z6960 u70 70)⟩,⟨Z1479,(R Z3201 u54 54),(R (R (R Z5264 u84 84) u96 96) u112 112),Z1479⟩,⟨Z2191,Z3613,(R (R Z5782 u36 36) u100 100),Z2191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2236,Z3620,(R (R Z5788 u36 36) u100 100)⟩,⟨Z565,(R u49 (R u18 Z2551 18) 49),(R Z4266 u86 86),Z6492⟩,⟨(R u18 Z986 18),Z3004,(R (R Z5015 u36 36) u100 100),(R Z6977 u70 70)⟩,⟨(R Z1497 u95 95),(R u118 Z3221 118),(R (R (R (R Z5273 u36 36) u84 84) u100 100) u112 112),(R Z1497 u95 95)⟩⟩,⟨⟨(R u1 Z100 1),Z2317,Z3746,(R (R Z5992 u68 68) u98 98)⟩,⟨(R u79 Z646 79),(R u113 Z2635 113),Z4510,(R Z6620 u101 101)⟩,⟨Z1265,(R u127 Z3062 127),(R (R (R Z5078 u36 36) u86 86) u100 100),(R Z7125 u74 74)⟩,⟨(R (R Z1550 u86 86) u96 96),(R u63 Z3268 63),(R (R (R (R Z5363 u36 36) u86 86) u96 96) u100 100),(R (R Z1550 u86 86) u96 96)⟩⟩,⟨⟨(R (R (R Z244 u70 70) u71 71) u101 101),(R u127 (R u79 Z2443 79) 127),Z3848,(R Z6124 u74 74)⟩,⟨(R (R (R Z721 u70 70) u80 80) u110 110),(R u118 (R u113 Z2731 113) 118),(R Z4910 u96 96),(R (R Z6745 u68 68) u74 74)⟩,⟨Z1375,Z3108,(R (R (R Z5153 u36 36) u100 100) u112 112),Z7429⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z3357,(R (R (R (R Z5547 u26 26) u36 36) u100 100) u112 112),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩⟩,⟨⟨(R Z481 u42 42),(R u113 Z2528 113),(R Z4058 u86 86),Z6276⟩,⟨(R u18 (R Z887 u17 17) 18),(R u113 Z2940 113),(R Z4950 u86 86),(R Z6836 u68 68)⟩,⟨Z1413,Z3124,(R (R Z5236 u84 84) u96 96),(R Z7727 u110 110)⟩,⟨Z2083,Z3493,(R (R (R Z5716 u36 36) u96 96) u100 100),Z2083⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2241,Z3639,(R Z5871 u112 112)⟩,⟨Z580,Z2594,(R Z4308 u86 86),Z6524⟩,⟨(R Z1074 u86 86),(R u106 Z3011 106),(R (R Z5019 u36 36) u100 100),(R (R Z6982 u70 70) u98 98)⟩,⟨Z1503,(R u63 Z3247 63),(R (R Z5299 u84 84) u112 112),Z1503⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z2343 u101 101) u110 110),Z3761,(R (R Z6016 u68 68) u110 110)⟩,⟨(R u79 Z658 79),Z2665,(R Z4550 u96 96),(R Z6676 u110 110)⟩,⟨Z1287,Z3073,(R (R (R Z5105 u26 26) u36 36) u100 100),(R (R Z7169 u74 74) u110 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R u63 Z3274 63),(R (R (R (R Z5378 u36 36) u86 86) u100 100) u112 112),(R u63 (R u15 Z1572 15) 63)⟩⟩,⟨⟨(R Z272 u38 38),Z2477,Z3863,(R (R Z6140 u74 74) u101 101)⟩,⟨(R u79 Z750 79),(R u118 (R u102 Z2796 102) 118),(R Z4917 u112 112),(R Z6768 u68 68)⟩,⟨(R Z1390 u95 95),Z3112,(R Z5189 u112 112),(R (R Z7445 u98 98) u101 101)⟩,⟨(R (R Z1737 u38 38) u42 42),Z3378,(R (R (R Z5562 u26 26) u103 103) u112 112),(R (R Z1737 u38 38) u42 42)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R u113 Z2532 113),(R Z4106 u112 112),(R Z6336 u110 110)⟩,⟨(R (R Z940 u17 17) u23 23),(R u113 Z2952 113),(R Z4974 u26 26),(R (R Z6896 u70 70) u74 74)⟩,⟨Z1430,(R u127 Z3152 127),(R Z5245 u84 84),Z1430⟩,⟨(R u106 Z2113 106),Z3505,(R (R (R (R Z5764 u36 36) u100 100) u103 103) u112 112),(R u106 Z2113 106)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z2252,Z3697,Z5930⟩,⟨Z601,(R u49 Z2610 49),(R (R (R Z4384 u26 26) u36 36) u100 100),(R Z6552 u98 98)⟩,⟨(R u18 Z1093 18),(R u63 Z3037 63),Z5050,(R Z7070 u74 74)⟩,⟨Z1510,(R u127 Z3251 127),(R (R Z5309 u84 84) u112 112),Z1510⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z2352,Z3765,(R Z6060 u70 70)⟩,⟨Z678,(R (R (R Z2696 u84 84) u100 100) u120 120),(R (R Z4584 u36 36) u100 100),Z6708⟩,⟨Z1327,Z3091,(R Z5135 u120 120),Z7332⟩,⟨(R Z1630 u24 24),Z3318,(R (R Z5414 u86 86) u112 112),(R Z1630 u24 24)⟩⟩,⟨⟨(R u1 Z414 1),(R u49 Z2510 49),Z3873,(R Z6168 u74 74)⟩,⟨(R u15 Z761 15),(R (R Z2880 u40 40) u54 54),(R Z4924 u84 84),(R (R Z6785 u68 68) u101 101)⟩,⟨Z1399,Z3116,(R (R (R Z5205 u84 84) u86 86) u120 120),(R Z7647 u98 98)⟩,⟨(R (R Z1812 u100 100) u103 103),Z3418,(R (R (R Z5653 u36 36) u96 96) u100 100),(R (R Z1812 u100 100) u103 103)⟩⟩,⟨⟨(R u15 Z525 15),(R u113 Z2537 113),Z4168,Z6416⟩,⟨(R Z967 u84 84),(R u113 Z2958 113),(R Z4980 u96 96),(R Z6934 u70 70)⟩,⟨(R (R Z1445 u84 84) u96 96),Z3175,(R (R (R (R Z5258 u36 36) u84 84) u96 96) u100 100),(R (R Z1445 u84 84) u96 96)⟩,⟨(R (R u106 (R (R Z2184 u74 74) u98 98) 106) u110 110),Z3578,(R (R Z5777 u36 36) u100 100),(R (R u106 (R (R Z2184 u74 74) u98 98) 106) u110 110)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R u106 Z2284 106),Z3724,(R Z5968 u68 68)⟩,⟨(R (R (R Z617 u68 68) u74 74) u80 80),(R u113 Z2624 113),Z4468,Z6584⟩,⟨(R (R u87 (R Z1181 u71 71) 87) u95 95),(R u127 Z3051 127),(R (R Z5062 u84 84) u96 96),(R (R Z7108 u74 74) u98 98)⟩,⟨Z1520,(R u127 Z3257 127),(R (R (R Z5353 u36 36) u86 86) u100 100),Z1520⟩⟩,⟨⟨(R u1 Z201 1),Z2401,Z3830,(R Z6092 u70 70)⟩,⟨Z689,(R u49 Z2712 49),(R Z4696 u112 112),(R (R (R Z6721 u68 68) u70 70) u98 98)⟩,⟨(R (R Z1340 u74 74) u82 82),Z3101,(R (R Z5145 u96 96) u120 120),Z7350⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3326,(R (R (R (R Z5532 u26 26) u36 36) u96 96) u100 100),(R u49 (R u1 Z1678 1) 49)⟩⟩,⟨⟨(R u65 Z447 65),(R u49 (R Z2524 u17 17) 49),Z3883,(R Z6256 u98 98)⟩,⟨(R u15 Z768 15),(R u49 Z2920 49),(R (R Z4933 u84 84) u112 112),(R Z6824 u68 68)⟩,⟨Z1403,Z3120,(R (R (R (R Z5225 u26 26) u36 36) u84 84) u100 100),Z7679⟩,⟨Z1886,Z3463,(R (R (R Z5711 u36 36) u96 96) u100 100),Z1886⟩⟩,⟨⟨(R u79 Z544 79),(R u49 Z2544 49),(R (R (R Z4216 u36 36) u84 84) u100 100),Z6448⟩,⟨Z978,(R (R Z2991 u26 26) u42 42),(R (R (R Z5002 u36 36) u96 96) u100 100),(R Z6971 u70 70)⟩,⟨Z1481,(R u118 Z3208 118),(R (R (R Z5265 u84 84) u96 96) u120 120),Z1481⟩,⟨Z2198,Z3615,(R (R (R (R Z5783 u36 36) u100 100) u112 112) u120 120),Z2198⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11883 ok11883)
