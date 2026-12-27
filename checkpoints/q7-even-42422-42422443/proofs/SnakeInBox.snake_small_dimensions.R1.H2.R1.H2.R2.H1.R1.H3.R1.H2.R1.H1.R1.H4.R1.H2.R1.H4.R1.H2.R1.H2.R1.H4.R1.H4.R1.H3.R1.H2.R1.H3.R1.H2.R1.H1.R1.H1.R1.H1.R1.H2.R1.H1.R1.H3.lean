import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s20619 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138548129792016) (lf 155655) (lf 155655)) (node (lf 59927477723149) (lf 990896930509520904) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327135158293) (lf 134154915053580) (lf 64327135158293) (lf 64327135158293)) (lf 9187586568371679461560)) (node (node (lf 1140957189) (lf 102265050841116) (lf 1140957189) (lf 1140957189)) (node (lf 93091568025198314593337364) (lf 909832140437930040) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 942187) (lf 6789203550022498926628) (lf 942187) (lf 942187)) (lf 17249050865)) (node (node (lf 14429642899) (lf 138550545711156) (lf 14429642899) (lf 14429642899)) (node (lf 1126004372998078618) (lf 738665110243147784) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1117024664621449416) (lf 1098976173398392882) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3424567)) (node (node (lf 4362346521) (lf 9298059827641410191404) (lf 4362346521) (lf 4362346521)) (node (lf 57729259970569) (lf 118758261948428) (lf 57729259970569) (lf 57729259970569)) (node (lf 16309182643) (lf 127557845188676) (lf 16309182643) (lf 16309182643)) (lf 3539313))) (node (node (node (lf 4630585349) (lf 810733698323546136) (lf 4630585349) (lf 4630585349)) (node (lf 11745468561) (lf 111063492804620) (lf 11745468561) (lf 11745468561)) (node (lf 1108004270019068102) (lf 765693307761541140) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 16846250171)) (node (node (lf 13892968591) (lf 810733699129049116) (lf 13892968591) (lf 13892968591)) (node (lf 1499191) (lf 14496292932) (lf 1499191) (lf 1499191)) (node (lf 8929278100447367282850) (lf 90167201792036) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375377)) (node (node (lf 85232590957988797898440714) (lf 13422362688) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723839311917) (lf 1044909887320457224) (lf 68723839311917) (lf 68723839311917)) (node (lf 8389533805) (lf 101162318069816) (lf 8389533805) (lf 8389533805)) (lf 3178821)) (node (node (lf 10773348927598900822020) (lf 1080962874132135988) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1053962173398212802) (lf 93465736462348) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104664576181) (lf 1098997069891141706) (lf 139104664576181) (lf 139104664576181)) (lf 3416479))) (node (node (node (lf 9597689991) (lf 819749693805658136) (lf 9597689991) (lf 9597689991)) (node (lf 102816619602099) (lf 945860935041040404) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510733373595) (lf 945837291111743508) (lf 121510733373595) (lf 121510733373595)) (lf 114852675792886373586534460)) (node (node (lf 3422773267) (lf 927827290783072284) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651826838) (lf 14496399455) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7449944167) (lf 909818389160558630) (lf 7449944167) (lf 7449944167)) (lf 3490077)) (node (node (lf 51131384569869) (lf 136353267253326) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564847) (lf 945830695786921992) (lf 1564847) (lf 1564847)) (node (lf 16175194287) (lf 14496071740) (lf 16175194287) (lf 16175194287)) (lf 3162451)) (node (node (lf 819750800901554310) (lf 9150485880549023481910) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12322920488879339946054) (lf 1044936275599491084) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7986667575) (lf 1098999263142969436) (lf 7986667575) (lf 7986667575)) (lf 1335360))) (node (node (node (lf 900799099506311300) (lf 1116992771199516696) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325255864371) (lf 93464864194602) (lf 64325255864371) (lf 64325255864371)) (node (lf 8389369885) (lf 8560280123490093989908) (lf 8389369885) (lf 8389369885)) (lf 2105583)) (node (node (lf 46732801155093) (lf 98967723868206) (lf 46732801155093) (lf 46732801155093)) (node (lf 136351858475188) (lf 945830694041518088) (lf 136351858475188) (lf 136351858475188)) (node (lf 1908841) (lf 990885382684442666) (lf 1908841) (lf 1908841)) (lf 3162411)) (node (node (lf 221199) (lf 6641611587432091074604) (lf 221199) (lf 221199)) (node (lf 97926681115941660810297348) (lf 81367887151116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1974505) (lf 1099005860212703292) (lf 1974505) (lf 1974505)) (lf 3178857)) (node (node (lf 129205167022219) (lf 981894675970031688) (lf 129205167022219) (lf 129205167022219)) (node (lf 1646737) (lf 127550328700940) (lf 1646737) (lf 1646737)) (lf 136905775456473) (lf 79170474541072)))) (node (node (node (node (lf 1138821) (lf 7379508356586416799760) (lf 1138821) (lf 1138821)) (node (lf 25841409253391) (lf 105013292728332) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135043605) (lf 127550597431308) (lf 64327135043605) (lf 64327135043605)) (lf 8389615731)) (node (node (lf 3020136461) (lf 10469670940) (lf 3020136461) (lf 3020136461)) (node (lf 99517816152213) (lf 1098983324787834936) (lf 99517816152213) (lf 99517816152213)) (node (lf 1925349) (lf 828752495416639524) (lf 1925349) (lf 1925349)) (lf 2105585)) (node (node (lf 963870385950048390) (lf 12214501430) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738222026797) (lf 765686708007419912) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315742763) (lf 118759202062386) (lf 7315742763) (lf 7315742763)) (lf 3440955)) (node (node (lf 1319057) (lf 6863008549512073887796) (lf 1319057) (lf 1319057)) (node (lf 128107668906183) (lf 828753594659684364) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528306159701) (lf 120953527566404) (lf 66528306159701) (lf 66528306159701)) (lf 3309941))) (node (node (node (lf 2483200005) (lf 1116978477548142616) (lf 2483200005) (lf 2483200005)) (node (lf 131953073684624) (lf 120959097602060) (lf 131953073684624) (lf 131953073684624)) (node (lf 14564384969) (lf 828743699860488212) (lf 14564384969) (lf 14564384969)) (lf 68727732019261)) (node (node (lf 1224996691971784716) (lf 8855247889082935050268) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 93694038668630720082395158) (lf 7248535620) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7047258149) (lf 972888581192892452) (lf 7047258149) (lf 7047258149)) (lf 3522833)) (node (node (lf 14698127515) (lf 16107044928) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810909) (lf 909801896486141960) (lf 68723570810909) (lf 68723570810909)) (node (lf 110016824881924623630630956) (lf 8117477220718175928376) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3342661)) (node (node (lf 810742502000967812) (lf 8855337974269622157364) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8634058124478159274122) (lf 97861098684428) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104664461493) (lf 990910679370924114) (lf 139104664461493) (lf 139104664461493)) (lf 3383707))) (node (node (node (lf 11208351879) (lf 1116987273641295896) (lf 11208351879) (lf 11208351879)) (node (lf 133603213615283) (lf 860280998322323492) (lf 133603213615283) (lf 133603213615283)) (node (lf 990912328639266970) (lf 81371108769812) (lf 990912328639266970) (lf 990912328639266970)) (lf 140754468946164)) (node (node (lf 10403094675) (lf 98967589650476) (lf 10403094675) (lf 10403094675)) (node (lf 31339772813337) (lf 1098999268176199772) (lf 31339772813337) (lf 31339772813337)) (node (lf 7449927719) (lf 118758396756006) (lf 7449927719) (lf 7449927719)) (lf 3490079)) (node (node (lf 85837127663781805736230924) (lf 16107044948) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11806492703664705601592) (lf 118756383490056) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911023) (lf 134148203774012) (lf 16040911023) (lf 16040911023)) (lf 3490135)) (node (node (lf 8486322024707295297670) (lf 9298059835337991585850) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714443) (lf 111055640952844) (lf 16040714443) (lf 16040714443)) (lf 16712130743) (lf 13826023502))) (node (node (node (lf 2885787659) (lf 119852807749656) (lf 2885787659) (lf 2885787659)) (node (lf 64324987412517) (lf 1098983323848310826) (lf 64324987412517) (lf 64324987412517)) (node (lf 138553297944732) (lf 9003056024455457079316) (lf 138553297944732) (lf 138553297944732)) (lf 2056383)) (node (node (lf 83418980840616371454885892) (lf 109962840309806) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1531963) (lf 74774038544392) (lf 1531963) (lf 1531963)) (node (lf 13282196226605860044872) (lf 891806191956049962) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3326251)) (node (node (lf 1319063) (lf 6715425585324827770924) (lf 1319063) (lf 1319063)) (node (lf 98531217821732469624815622) (lf 118757188075532) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852679219) (lf 108858899480644) (lf 7852679219) (lf 7852679219)) (lf 3342697)) (node (node (lf 8633913990596238000266) (lf 12818571276) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 63227757748243) (lf 1044943972181000204) (lf 63227757748243) (lf 63227757748243)) (lf 141303956283609) (lf 702640711002193936)))) (node (node (node (node (lf 1204359) (lf 1116971880478670864) (lf 1204359) (lf 1204359)) (node (lf 11142328850567594819598) (lf 105015306240012) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12618104422856248672278) (lf 738671706776043540) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8255135803)) (node (node (lf 5301723143) (lf 138548935098396) (lf 5301723143) (lf 5301723143)) (node (lf 134702591025317) (lf 14496292924) (lf 134702591025317) (lf 134702591025317)) (node (lf 1925351) (lf 828752498637864996) (lf 1925351) (lf 1925351)) (lf 3219847)) (node (node (lf 10330428900450345598996) (lf 12482773050) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860085) (lf 828737102253850632) (lf 68723570860085) (lf 68723570860085)) (node (lf 16846250187) (lf 118759604322360) (lf 16846250187) (lf 16846250187)) (lf 3350935)) (node (node (lf 417827) (lf 9297978767246163886132) (lf 417827) (lf 417827)) (node (lf 128107668906121) (lf 91266713174028) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727329169461) (lf 134148204101700) (lf 68727329169461) (lf 68727329169461)) (lf 3408249))) (node (node (node (lf 11074084997) (lf 12482723864) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 7248535564) (lf 1466419) (lf 1466419)) (node (lf 136354006221000) (lf 9002839851673342902292) (lf 136354006221000) (lf 136354006221000)) (lf 68727329366109)) (node (node (lf 1187983) (lf 837755298235498524) (lf 1187983) (lf 1187983)) (node (lf 101717107957911) (lf 1098987173548294214) (lf 101717107957911) (lf 101717107957911)) (node (lf 7852564549) (lf 990882085223497764) (lf 7852564549) (lf 7852564549)) (lf 3326229)) (node (node (lf 14698373275) (lf 13422461000) (lf 14698373275) (lf 14698373275)) (node (lf 95509714816837451367415836) (lf 74774039003144) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7584211023) (lf 945857084065988664) (lf 7584211023) (lf 7584211023)) (lf 3342663)) (node (node (lf 1368103) (lf 9298086853637220974644) (lf 1368103) (lf 1368103)) (node (lf 7315628107) (lf 1098976173398310924) (lf 7315628107) (lf 7315628107)) (node (lf 1117027414004498612) (lf 9003002015344788996178) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3539327))) (node (node (node (lf 13356032135) (lf 927840484519739416) (lf 13356032135) (lf 13356032135)) (node (lf 6863008549520194945170) (lf 909832139095752740) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6241869909) (lf 909808495837659156) (lf 6241869909) (lf 6241869909)) (lf 1056887)) (node (node (lf 14161207443) (lf 109962706092076) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136281) (lf 738665108095467528) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638257863) (lf 828755797172748330) (lf 15638257863) (lf 15638257863)) (lf 3227941)) (node (node (lf 990879889489084564) (lf 136353804124246) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 565315) (lf 1044909887589253128) (lf 565315) (lf 565315)) (node (lf 62129856946281) (lf 111057922768956) (lf 62129856946281) (lf 62129856946281)) (lf 3490139)) (node (node (lf 90068884532267570048622626) (lf 1135017065582231616) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 131405532717255) (lf 127550328635404) (lf 131405532717255) (lf 131405532717255)) (lf 2039929) (lf 94568939257900))) (node (node (node (lf 2885902347) (lf 981894675969933336) (lf 2885902347) (lf 2885902347)) (node (lf 64325524332597) (lf 909832140035276850) (lf 64325524332597) (lf 64325524332597)) (node (lf 1810649) (lf 747687705345048612) (lf 1810649) (lf 1810649)) (lf 1153058960071049406)) (node (node (lf 85771907383428) (lf 100067638165556) (lf 85771907383428) (lf 85771907383428)) (node (lf 32439015923739) (lf 7305577260705321746440) (lf 32439015923739) (lf 32439015923739)) (node (lf 136905372803301) (lf 1098971775352274986) (lf 136905372803301) (lf 136905372803301)) (lf 3162419)) (node (node (lf 1269903) (lf 837764092986343468) (lf 1269903) (lf 1269903)) (node (lf 7896134315035445444742) (lf 1098959680723648524) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577896691) (lf 1044946171204288580) (lf 16577896691) (lf 16577896691)) (lf 3211631)) (node (node (lf 24741897609229) (lf 860277697908342792) (lf 24741897609229) (lf 24741897609229)) (node (lf 981902380672499858) (lf 111057922768908) (lf 981902380672499858) (lf 981902380672499858)) (lf 136905641107641) (lf 98965710602256)))) (node (node (node (node (lf 7158066364012550996100) (lf 9150485859658302554128) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745419407) (lf 4563918860) (lf 11745419407) (lf 11745419407)) (node (lf 119311441748119) (lf 747678906030800916) (lf 119311441748119) (lf 119311441748119)) (lf 16980598971)) (node (node (lf 11745239183) (lf 774704903452196892) (lf 11745239183) (lf 11745239183)) (node (lf 1098979476296319140) (lf 108864469516356) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1990891) (lf 90167201726500) (lf 1990891) (lf 1990891)) (lf 3178761)) (node (node (lf 1269787) (lf 119859250413626) (lf 1269787) (lf 1269787)) (node (lf 35738221977645) (lf 74771354583048) (lf 35738221977645) (lf 35738221977645)) (node (lf 7584194667) (lf 945857082321043512) (lf 7584194667) (lf 7584194667)) (lf 3473729)) (node (node (lf 1466531) (lf 9297996781644673400884) (lf 1466531) (lf 1466531)) (node (lf 7181295691) (lf 891806189405683724) (lf 7181295691) (lf 7181295691)) (node (lf 112434676543674628493180980) (lf 1044943972449714246) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3539321))) (node (node (node (lf 1006706695) (lf 16107044888) (lf 1006706695) (lf 1006706695)) (node (lf 92484965266054652776169490) (lf 860288693830090772) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 121510733439179) (lf 81371108704276) (lf 121510733439179) (lf 121510733439179)) (lf 114852675792889672658419804)) (node (node (lf 1204243) (lf 1116978477548437532) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 1044950575089516626) (lf 135801968320663) (lf 135801968320663)) (node (lf 15638241445) (lf 828753595465138214) (lf 15638241445) (lf 15638241445)) (lf 3277083)) (node (node (lf 33537319477269) (lf 136352864600136) (lf 33537319477269) (lf 33537319477269)) (node (lf 516151) (lf 9002902895471056437256) (lf 516151) (lf 516151)) (node (lf 110620845065368920025317422) (lf 9003002001051137835064) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3408207)) (node (node (lf 10847144912192639614982) (lf 9298239976024551850036) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6241689613) (lf 909828284765110284) (lf 6241689613) (lf 6241689613)) (node (lf 8121147479) (lf 127557845221480) (lf 8121147479) (lf 8121147479)) (lf 11543273516))) (node (node (node (lf 40133852274697) (lf 1116991671687872536) (lf 40133852274697) (lf 40133852274697)) (node (lf 8929061901273685835922) (lf 105014501408806) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605853) (lf 9002956945263654748180) (lf 68725718605853) (lf 68725718605853)) (lf 974959)) (node (node (lf 7748434236364146507923) (lf 119858310889516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023577) (lf 74770817318920) (lf 66524816023577) (lf 66524816023577)) (node (lf 16577781959) (lf 891806189405896746) (lf 16577781959) (lf 16577781959)) (lf 3162407)) (node (node (lf 120957017759892) (lf 138553095848026) (lf 120957017759892) (lf 120957017759892)) (node (lf 1630403) (lf 747678904554258444) (lf 1630403) (lf 1630403)) (node (lf 1657395039200723052) (lf 134154915053628) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3195235)) (node (node (lf 129204361732267) (lf 136347495596096) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893181585) (lf 111055641018380) (lf 13893181585) (lf 13893181585)) (lf 13872528070710259417144) (lf 9663873040))) (node (node (node (lf 11476885643) (lf 1117024657037197336) (lf 11476885643) (lf 11476885643)) (node (lf 33538661720085) (lf 1098983324385181746) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777825) (lf 7305676355290286866468) (lf 1777825) (lf 1777825)) (lf 8658034801)) (node (node (lf 3691192343) (lf 113261777895476) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109995) (lf 8559955857719852957704) (lf 138001260109995) (lf 138001260109995)) (node (lf 1117024664621465828) (lf 9002839868166017318962) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3309875)) (node (node (lf 2214830105) (lf 1116987273641459756) (lf 2214830105) (lf 2214830105)) (node (lf 1646665) (lf 90163980304396) (lf 1646665) (lf 1646665)) (node (lf 16577880275) (lf 990907372917112900) (lf 16577880275) (lf 16577880275)) (lf 3441009)) (node (node (lf 59926403964941) (lf 105012487815176) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327672045651) (lf 1098993765584617484) (lf 64327672045651) (lf 64327672045651)) (lf 136904835801273) (lf 9664364560))))) (node (node (node (node (node (lf 155659) (lf 7379472327789397770256) (lf 155659) (lf 155659)) (node (lf 11611234469) (lf 1044940126038065160) (lf 11611234469) (lf 11611234469)) (node (lf 64327672045637) (lf 1044956066809085964) (lf 64327672045637) (lf 64327672045637)) (lf 9445854497302006923448)) (node (node (lf 24740957921293) (lf 10469507100) (lf 24740957921293) (lf 24740957921293)) (node (lf 101716973740197) (lf 945860937456959544) (lf 101716973740197) (lf 101716973740197)) (node (lf 876611) (lf 801730897652367396) (lf 876611) (lf 876611)) (lf 2105597)) (node (node (lf 12282159239) (lf 102266795671606) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998013082) (lf 972867688592605192) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925227) (lf 118759201734706) (lf 1925227) (lf 1925227)) (lf 3522871)) (node (node (lf 4362346513) (lf 9298276000423524368428) (lf 4362346513) (lf 4362346513)) (node (lf 1477237857281687620) (lf 990882084149297164) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 9224480056519836713138) (lf 14496399428) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3178869))) (node (node (node (lf 1409392645) (lf 85766202163224) (lf 1409392645) (lf 1409392645)) (node (lf 16174669997) (lf 115461539381260) (lf 16174669997) (lf 16174669997)) (node (lf 1108004270019068054) (lf 801722102096216084) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 16846119099)) (node (node (lf 7600842263877932630150) (lf 7379508363183486566428) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 120952655151172) (lf 31339772796967) (lf 31339772796967)) (node (lf 7315726437) (lf 1098968476817063972) (lf 7315726437) (lf 7315726437)) (lf 3440913)) (node (node (lf 10537361555) (lf 13825065024) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311901) (lf 74774038937608) (lf 68723839311901) (lf 68723839311901)) (node (lf 68727060930605) (lf 1098979471933341752) (lf 68727060930605) (lf 68727060930605)) (lf 3195205)) (node (node (lf 88255274414894044026257412) (lf 1116991671687970868) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 981897982089117834) (lf 1098971775351734284) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104933028069) (lf 990902975944425546) (lf 139104933028069) (lf 139104933028069)) (lf 3506557))) (node (node (node (lf 10134560903) (lf 94562295316504) (lf 10134560903) (lf 10134560903)) (node (lf 100617462112403) (lf 990896931314827284) (lf 100617462112403) (lf 100617462112403)) (node (lf 138003542139035) (lf 118757188468756) (lf 138003542139035) (lf 138003542139035)) (lf 139105067245789)) (node (node (lf 5570256915) (lf 1080949679992766492) (lf 5570256915) (lf 5570256915)) (node (lf 9076653868811560468630) (lf 1044956072647655516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7986815079) (lf 118758396428326) (lf 7986815079) (lf 7986815079)) (lf 3522845)) (node (node (lf 85837127537679366701088780) (lf 138552290541646) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35738222010401) (lf 9002956938666584981512) (lf 35738222010401) (lf 35738222010401)) (node (lf 16040943823) (lf 120952453627964) (lf 16040943823) (lf 16040943823)) (lf 3539285)) (node (node (lf 1035927981531652258) (lf 900822184887844922) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12322920488879339945998) (lf 101162317971468) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712130803) (lf 1099005860212736104) (lf 16712130803) (lf 16712130803)) (lf 1597504))) (node (node (node (lf 109960827576454) (lf 109955995140120) (lf 109960827576454) (lf 109960827576454)) (node (lf 33538661834789) (lf 105014769516586) (lf 33538661834789) (lf 33538661834789)) (node (lf 16980353243) (lf 990873289130475540) (lf 16980353243) (lf 16980353243)) (lf 2105535)) (node (node (lf 46732801187861) (lf 100067235512366) (lf 46732801187861) (lf 46732801187861)) (node (lf 136351858475188) (lf 118756382703624) (lf 136351858475188) (lf 136351858475188)) (node (lf 66528037642313) (lf 1044928579018194986) (lf 66528037642313) (lf 66528037642313)) (lf 3195179)) (node (node (lf 188431) (lf 6715398563727063498796) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 81368424022028) (lf 1630279) (lf 1630279)) (node (lf 2105585) (lf 134148204101692) (lf 2105585) (lf 2105585)) (lf 3211625)) (node (node (lf 6862972516324592599178) (lf 1080973869248577608) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1974417) (lf 7248314380) (lf 1974417) (lf 1974417)) (lf 136905775456441) (lf 1116971880478343184)))) (node (node (node (node (lf 1204357) (lf 810727103401459728) (lf 1204357) (lf 1204357)) (node (lf 61026049810471) (lf 105014366601228) (lf 61026049810471) (lf 61026049810471)) (node (lf 12544308438262509764628) (lf 134148204101644) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 8389615723)) (node (node (lf 3154255887) (lf 119857237147676) (lf 3154255887) (lf 3154255887)) (node (lf 134702322573477) (lf 12818350140) (lf 134702322573477) (lf 134702322573477)) (node (lf 1990885) (lf 828752495953510436) (lf 1990885) (lf 1990885)) (lf 3162371)) (node (node (lf 13745439023113) (lf 131953610063926) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738222026781) (lf 7305676339897124077576) (lf 35738222026781) (lf 35738222026781)) (node (lf 7181262891) (lf 990889781804892210) (lf 7181262891) (lf 7181262891)) (lf 3506491)) (node (node (lf 303139) (lf 819754092523339828) (lf 303139) (lf 303139)) (node (lf 15638143177) (lf 91263491948556) (lf 15638143177) (lf 15638143177)) (node (lf 68727597867093) (lf 1098999263142838340) (lf 68727597867093) (lf 68727597867093)) (lf 3342709))) (node (node (node (lf 4630683653) (lf 11543085080) (lf 4630683653) (lf 4630683653)) (node (lf 131953073684624) (lf 120952655151116) (lf 131953073684624) (lf 131953073684624)) (node (lf 16711885015) (lf 972878684514353172) (lf 16711885015) (lf 16711885015)) (lf 70926889558125)) (node (node (lf 1224996691971784712) (lf 9297969746852769595420) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 93696104730989123407855638) (lf 134153237332036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852630117) (lf 909817291930681380) (lf 7852630117) (lf 7852630117)) (lf 3178773)) (node (node (lf 12550627475) (lf 16643981376) (lf 12550627475) (lf 12550627475)) (node (lf 68723570745373) (lf 945830694041976840) (lf 68723570745373) (lf 68723570745373)) (node (lf 1957999) (lf 909828287046959160) (lf 1957999) (lf 1957999)) (lf 3162439)) (node (node (lf 1026919682631049378) (lf 9298059832039456702516) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 6241738821) (lf 118759201587212) (lf 6241738821) (lf 6241738821)) (node (lf 1135043461982863588) (lf 118761349546066) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3408255))) (node (node (node (lf 13355835527) (lf 819754091852234776) (lf 13355835527) (lf 13355835527)) (node (lf 102816619585683) (lf 860285396368900132) (lf 102816619585683) (lf 102816619585683)) (node (lf 1126020867820241050) (lf 1098959680724041748) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 140754468946140)) (node (node (lf 12013707411) (lf 100067101294636) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136309) (lf 127556167499880) (lf 66524279136309) (lf 66524279136309)) (node (lf 6912794663) (lf 828755793951522858) (lf 6912794663) (lf 6912794663)) (lf 3522847)) (node (node (lf 121506572230805) (lf 16643981396) (lf 121506572230805) (lf 121506572230805)) (node (lf 96718788228421268288241696) (lf 8560280116893024223240) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040714415) (lf 118760543928380) (lf 16040714415) (lf 16040714415)) (lf 3539287)) (node (node (lf 1400875) (lf 1116994970223018042) (lf 1400875) (lf 1400875)) (node (lf 13893197967) (lf 115454224334860) (lf 13893197967) (lf 13893197967)) (lf 16577880247) (lf 16107724912))) (node (node (node (lf 5033271307) (lf 131948912050200) (lf 5033271307) (lf 5033271307)) (node (lf 64324987412501) (lf 860288695843356722) (lf 64324987412501) (lf 64324987412501)) (node (lf 778331) (lf 1098959680724369428) (lf 778331) (lf 778331)) (lf 2023663)) (node (node (lf 99516339626131) (lf 11677630510) (lf 99516339626131) (lf 99516339626131)) (node (lf 33539064487979) (lf 1098953083653816328) (lf 33539064487979) (lf 33539064487979)) (node (lf 13282196226605860028488) (lf 118758665191466) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3359023)) (node (node (lf 1319055) (lf 810742495222071340) (lf 1319055) (lf 1319055)) (node (lf 118211393167559) (lf 990873288056143884) (lf 118211393167559) (lf 118211393167559)) (node (lf 7986896947) (lf 1098987168514752580) (lf 7986896947) (lf 7986896947)) (lf 3178861)) (node (node (lf 8633913991695749628042) (lf 12818571332) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438002440724053245970) (lf 108858899480588) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 141303956283577) (lf 7379400270195359711248)))) (node (node (node (node (lf 1597575) (lf 7600959357463881646096) (lf 1597575) (lf 1597575)) (node (lf 11745452199) (lf 105015708942348) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248573974) (lf 972867689397911572) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16980599027)) (node (node (lf 5301985295) (lf 6641602571436743295004) (lf 5301985295) (lf 5301985295)) (node (lf 134702591025301) (lf 120952655151164) (lf 134702591025301) (lf 134702591025301)) (node (lf 1990887) (lf 9002839860469435924516) (lf 1990887) (lf 1990887)) (lf 3260675)) (node (node (lf 10330428896601853558792) (lf 109963645616186) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064438813) (lf 828737102790721544) (lf 33539064438813) (lf 33539064438813)) (node (lf 16846250155) (lf 101162318004280) (lf 16846250155) (lf 16846250155)) (lf 3375425)) (node (node (lf 1351843) (lf 837768491032854580) (lf 1351843) (lf 1351843)) (node (lf 1044953874296258696) (lf 828755793682972684) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 112434676557187077582389300) (lf 1044953874094161990) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3424633))) (node (node (node (lf 11074183301) (lf 524312) (lf 11074183301) (lf 11074183301)) (node (lf 32439284441139) (lf 134153237331980) (lf 32439284441139) (lf 32439284441139)) (node (lf 1794139) (lf 81368424349716) (lf 1794139) (lf 1794139)) (lf 68727329366077)) (node (node (lf 10805715081) (lf 9297996768450533867548) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669491) (lf 1044946177043005514) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852564517) (lf 1044925280752042020) (lf 7852564517) (lf 7852564517)) (lf 3424537)) (node (node (lf 8043618171440365453450) (lf 117661166649416) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564735) (lf 1098953083654275080) (lf 1564735) (lf 1564735)) (node (lf 7584210991) (lf 1044953873154637880) (lf 7584210991) (lf 7584210991)) (lf 3375433)) (node (node (lf 30239724199943) (lf 981883680853753908) (lf 30239724199943) (lf 30239724199943)) (node (lf 6241738765) (lf 101159096745996) (lf 6241738765) (lf 6241738765)) (node (lf 1135041812513980596) (lf 9003056058540317540434) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 13087408144))) (node (node (node (lf 7305658333200028598407) (lf 98961684070424) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929061901273753084066) (lf 1044940127917113380) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133398294557) (lf 972892978165727252) (lf 51133398294557) (lf 51133398294557)) (lf 1056879)) (node (node (lf 12013756563) (lf 113261241024556) (lf 12013756563) (lf 12013756563)) (node (lf 35737953542169) (lf 765686706262343688) (lf 35737953542169) (lf 35737953542169)) (node (lf 15638257831) (lf 118758664798250) (lf 15638257831) (lf 15638257831)) (lf 3260709)) (node (node (lf 990879889489084564) (lf 138552827412566) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 581699) (lf 9003056017858387312648) (lf 581699) (lf 581699)) (node (lf 70926084186217) (lf 120960775323708) (lf 70926084186217) (lf 70926084186217)) (lf 3318163)) (node (node (lf 90068884532266470469812234) (lf 113255335444544) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1071970524325265550) (lf 7248248844) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 66528306077753) (lf 102265520652346))) (node (node (node (lf 5033517067) (lf 1135017065582231576) (lf 5033517067) (lf 5033517067)) (node (lf 31339638464533) (lf 945860937054306354) (lf 31339638464533) (lf 31339638464533)) (node (lf 2105565) (lf 6789167521225479897124) (lf 2105565) (lf 2105565)) (lf 8658067577)) (node (node (lf 98966516703378) (lf 102266661453876) (lf 98966516703378) (lf 98966516703378)) (node (lf 67623924949035) (lf 7748299118475156291592) (lf 67623924949035) (lf 67623924949035)) (node (lf 136904835899593) (lf 828760191998033970) (lf 136904835899593) (lf 136904835899593)) (lf 3195187)) (node (node (lf 1564827) (lf 7379535393577343860780) (lf 1564827) (lf 1564827)) (node (lf 8486430125394151096454) (lf 747687700647411724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846332147) (lf 111057922768964) (lf 16846332147) (lf 16846332147)) (lf 3285391)) (node (node (lf 59926403964965) (lf 860280996443275272) (lf 59926403964965) (lf 59926403964965)) (node (lf 1089988771729391762) (lf 1098989367538040844) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 141303956185305) (lf 102264245534736)))) (node (node (node (node (lf 872488965) (lf 9298059812248247402512) (lf 872488965) (lf 872488965)) (node (lf 16040452263) (lf 12818350092) (lf 16040452263) (lf 16040452263)) (node (lf 135804116164807) (lf 747678909252026388) (lf 135804116164807) (lf 135804116164807)) (lf 16846315739)) (node (node (lf 11745222795) (lf 9297933718055750565916) (lf 11745222795) (lf 11745222795)) (node (lf 1098979476296319124) (lf 111063492804676) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1925283) (lf 1098968476816998436) (lf 1925283) (lf 1925283)) (lf 3211529)) (node (node (lf 3959660571) (lf 131953878499386) (lf 3959660571) (lf 3959660571)) (node (lf 35738221977629) (lf 891787497708158984) (lf 35738221977629) (lf 35738221977629)) (node (lf 8389501035) (lf 118759604387896) (lf 8389501035) (lf 8389501035)) (lf 3506497)) (node (node (lf 1351717) (lf 900818886352961588) (lf 1351717) (lf 1351717)) (node (lf 7181393995) (lf 945849385739436044) (lf 7181393995) (lf 7181393995)) (node (lf 112434676557187076642734132) (lf 9003056051943247773766) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 3187075))) (node (node (node (lf 2617319431) (lf 16643981336) (lf 2617319431) (lf 2617319431)) (node (lf 92487031319406406334308386) (lf 105013293056020) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 138003542139091) (lf 1098959680723976212) (lf 138003542139091) (lf 138003542139091)) (lf 114852675792889672658419772)) (node (node (lf 3422724115) (lf 1134992876326354972) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 115461539594322) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443547813) (lf 828753598149492774) (lf 16443547813) (lf 16443547813)) (lf 3375389)) (node (node (lf 33537050976269) (lf 138551887888456) (lf 33537050976269) (lf 33537050976269)) (node (lf 516143) (lf 909801898767892488) (lf 516143) (lf 516143)) (node (lf 16175194347) (lf 1044936275868319800) (lf 16175194347) (lf 16175194347)) (lf 3440975)) (node (node (lf 100617059360903) (lf 837769590544482358) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315431437) (lf 945857082320945164) (lf 7315431437) (lf 7315431437)) (node (lf 8121147447) (lf 134154915053676) (lf 8121147447) (lf 8121147447)) (lf 13087637548))) (node (node (node (lf 9740205138888510980100) (lf 1135006070465789976) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1482805) (lf 860285396771553322) (lf 1482805) (lf 1482805)) (node (lf 8389369941) (lf 990910675210174484) (lf 8389369941) (lf 8389369941)) (lf 115457138689183988937637950)) (node (node (lf 1220629) (lf 131952938975276) (lf 1220629) (lf 1220629)) (node (lf 136901614297269) (lf 74771354189832) (lf 136901614297269) (lf 136901614297269)) (node (lf 16577781927) (lf 909820588183814186) (lf 16577781927) (lf 16577781927)) (lf 3211559)) (node (node (lf 270359) (lf 136355548954736) (lf 270359) (lf 270359)) (node (lf 1663171) (lf 765693303332175884) (lf 1663171) (lf 1663171)) (node (lf 1657395039200723048) (lf 1044956066809086012) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3260771)) (node (node (lf 102815948431499) (lf 1117012562409111616) (lf 102815948431499) (lf 102815948431499)) (node (lf 1974479) (lf 115454224400396) (lf 1974479) (lf 1974479)) (lf 136905775554793) (lf 810727101253746704))) (node (node (node (lf 13624369291) (lf 94568469331996) (lf 13624369291) (lf 13624369291)) (node (lf 64325524299813) (lf 105015708975160) (lf 64325524299813) (lf 64325524299813)) (node (lf 140752254075040) (lf 972870989006585892) (lf 140752254075040) (lf 140752254075040)) (lf 8658034753)) (node (node (lf 5838675991) (lf 12080283700) (lf 5838675991) (lf 5838675991)) (node (lf 138001260044443) (lf 666607518889443336) (lf 138001260044443) (lf 138001260044443)) (node (lf 1080992019110461640) (lf 97861098766386) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3326259)) (node (node (lf 2214830097) (lf 1135001672419377196) (lf 2214830097) (lf 2214830097)) (node (lf 57729259987013) (lf 90164517175308) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577880243) (lf 1044950569250865220) (lf 16577880243) (lf 16577880243)) (lf 3457393)) (node (node (lf 33538124849165) (lf 891817738707189768) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132995624981) (lf 120960775323660) (lf 51132995624981) (lf 51132995624981)) (lf 9445854497302812360920) (lf 119856431841296))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7379481334988652527632) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611226276) (lf 105012488142856) (lf 11611226276) (lf 11611226276)) (node (lf 51132995510293) (lf 120953527566348) (lf 51132995510293) (lf 51132995510293)) (lf 9445854496202495295672)) (node (node (lf 1946296333) (lf 109961632350236) (lf 1946296333) (lf 1946296333)) (node (lf 101716973740181) (lf 990896933730746424) (lf 101716973740181) (lf 101716973740181)) (node (lf 106994141370981130044981282) (lf 972875387053162532) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17249018097)) (node (node (lf 14429642887) (lf 12214337590) (lf 14429642887) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 738665112927502344) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449976939) (lf 990889780730953778) (lf 7449976939) (lf 7449976939)) (lf 3359035)) (node (node (lf 10805813393) (lf 810743594733699118) (lf 10805813393) (lf 10805813393)) (node (lf 14564270279) (lf 90167201529868) (lf 14564270279) (lf 14564270279)) (node (lf 2007157) (lf 134154915053636) (lf 2007157) (lf 2007157)) (lf 3228021))) (node (node (node (lf 2483134469) (lf 900805692213133336) (lf 2483134469) (lf 2483134469)) (node (lf 11678351504) (lf 14497079308) (lf 11678351504) (lf 11678351504)) (node (lf 1108004270018969750) (lf 801722104780570644) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 9298289549712696230074)) (node (node (lf 1187857) (lf 7600869292068403839004) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 127556167467076) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852597349) (lf 972886382169604132) (lf 7852597349) (lf 7852597349)) (lf 3457297)) (node (node (lf 10537361547) (lf 688192) (lf 10537361547) (lf 10537361547)) (node (lf 33538661785629) (lf 1098953083654209544) (lf 33538661785629) (lf 33538661785629)) (node (lf 7584194605) (lf 972886383511781432) (lf 7584194605) (lf 7584194605)) (lf 3260741)) (node (node (lf 99517413499013) (lf 1135006070465888308) (lf 99517413499013) (lf 99517413499013)) (node (lf 1053955576127045770) (lf 828760191729549324) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104933028021) (lf 1044946171472969802) (lf 139104933028021) (lf 139104933028021)) (lf 3539325))) (node (node (node (lf 11208302727) (lf 900814488306286616) (lf 11208302727) (lf 11208302727)) (node (lf 133602945179827) (lf 105013293449236) (lf 133602945179827) (lf 133602945179827)) (node (lf 120410684874907) (lf 990873288056537108) (lf 120410684874907) (lf 120410684874907)) (lf 141304224719069)) (node (node (lf 5570453523) (lf 1116978477548601372) (lf 5570453523) (lf 5570453523)) (node (lf 1515577) (lf 120959097733212) (lf 1515577) (lf 1515577)) (node (lf 7047274567) (lf 91266713419814) (lf 7047274567) (lf 7047274567)) (lf 3359007)) (node (node (lf 85837127663781805736280084) (lf 14362001492) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 70922862567481) (lf 990910674404868104) (lf 70922862567481) (lf 70922862567481)) (node (lf 16040943791) (lf 127550328700988) (lf 16040943791) (lf 16040943791)) (lf 3359063)) (node (node (lf 1035923583015338118) (lf 102260219052090) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12322920488879339913230) (lf 4563894284) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16712130791) (lf 13422362659))) (node (node (node (lf 109960827576452) (lf 113254932676632) (lf 109960827576452) (lf 109960827576452)) (node (lf 64325524299827) (lf 1044940128319766570) (lf 64325524299827) (lf 64325524299827)) (node (lf 14832853149) (lf 9003001981259928535060) (lf 14832853149) (lf 14832853149)) (lf 2056439)) (node (node (lf 83417800140907063963435012) (lf 102266258800686) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16644513974) (lf 990866690986311688) (lf 16644513974) (lf 16644513974)) (node (lf 13282160193960349040712) (lf 93465736675370) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3244331)) (node (node (lf 86441664369572614215221262) (lf 783720897457799212) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 47834058006599) (lf 909808493555515404) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990771) (lf 118760543928388) (lf 1990771) (lf 1990771)) (lf 3228009)) (node (node (lf 8633913991695816810658) (lf 1135017065582329928) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 131955221397648) (lf 134148203773964) (lf 131955221397648) (lf 131955221397648)) (lf 136905775325369) (lf 85771570872336)))) (node (node (node (node (lf 1597573) (lf 7379535378184181071888) (lf 1597573) (lf 1597573)) (node (lf 61026049777679) (lf 105014500835340) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761367) (lf 6272631656766815633428) (lf 1761367) (lf 1761367)) (lf 8389615707)) (node (node (lf 5301739535) (lf 131951865233436) (lf 5301739535) (lf 5301739535)) (node (lf 134702322573461) (lf 108858027065404) (lf 134702322573461) (lf 134702322573461)) (node (lf 1876163) (lf 972878685588095012) (lf 1876163) (lf 1876163)) (lf 3187075)) (node (node (lf 31337759285257) (lf 136351656640566) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311931) (lf 8560054936911655288840) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040943819) (lf 1098976173398786098) (lf 16040943819) (lf 16040943819)) (lf 3178813)) (node (node (lf 319523) (lf 819754093865517108) (lf 319523) (lf 319523)) (node (lf 14564270217) (lf 91264028819468) (lf 14564270217) (lf 14564270217)) (node (lf 68727597867061) (lf 127550597431364) (lf 68727597867061) (lf 68727597867061)) (lf 3252619))) (node (node (node (lf 4630814725) (lf 12080021528) (lf 4630814725) (lf 4630814725)) (node (lf 16107552912) (lf 127556167467020) (lf 16107552912) (lf 16107552912)) (node (lf 136903762043081) (lf 8117396136133673811988) (lf 136903762043081) (lf 136903762043081)) (lf 70926889558077)) (node (node (lf 1224996691971768328) (lf 837755296893321244) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 93696104730989123407757334) (lf 1044943978019749958) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7315693637) (lf 972892979239469092) (lf 7315693637) (lf 7315693637)) (lf 3277077)) (node (node (lf 12550627467) (lf 16912449600) (lf 12550627467) (lf 12550627467)) (node (lf 95507501207548606221221916) (lf 118756383162376) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7584211051) (lf 972892980581646392) (lf 7584211051) (lf 7584211051)) (lf 3211591)) (node (node (lf 1026915284114751620) (lf 927840484922605620) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7315480645) (lf 990889780730806284) (lf 7315480645) (lf 7315480645)) (node (lf 9298276040563618513076) (lf 1098997070428012626) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3441023))) (node (node (node (lf 11208417415) (lf 98960341893144) (lf 11208417415) (lf 11208417415)) (node (lf 133602945163411) (lf 860288694903832612) (lf 133602945163411) (lf 133602945163411)) (node (lf 1126020867820175514) (lf 972886381095862292) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 139105000128732)) (node (node (lf 14161191059) (lf 102266124582956) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 134153237332076) (lf 35737953558553) (lf 35737953558553)) (node (lf 16040927463) (lf 828755794488393770) (lf 16040927463) (lf 16040927463)) (lf 3178789)) (node (node (lf 121506840682645) (lf 16912449620) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806492703664705601568) (lf 990866692060708872) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8855513644349823500462) (lf 1044943972181000252) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3359067)) (node (node (lf 32438747488267) (lf 109956800512064) (lf 32438747488267) (lf 32438747488267)) (node (lf 16040714439) (lf 14496006156) (lf 16040714439) (lf 16040714439)) (lf 16577781943) (lf 16912769148))) (node (node (node (lf 2885804043) (lf 136347495432216) (lf 2885804043) (lf 2885804043)) (node (lf 33538930286629) (lf 105015306387506) (lf 33538930286629) (lf 33538930286629)) (node (lf 778327) (lf 6272640672762163413028) (lf 778327) (lf 778327)) (lf 2023615)) (node (node (lf 99516339626117) (lf 131953073193006) (lf 99516339626117) (lf 99516339626117)) (node (lf 67624059232307) (lf 666607515668217864) (lf 67624059232307) (lf 67624059232307)) (node (lf 136905372803303) (lf 990885383758381098) (lf 136905372803303) (lf 136905372803303)) (lf 3457327)) (node (node (lf 1564833) (lf 810742496564248620) (lf 1564833) (lf 1564833)) (node (lf 118210990497927) (lf 1044916484389896204) (lf 118210990497927) (lf 118210990497927)) (node (lf 8255332403) (lf 118760812396612) (lf 8255332403) (lf 8255332403)) (lf 3244397)) (node (node (lf 1417261) (lf 105012487356424) (lf 1417261) (lf 1417261)) (node (lf 102158438020455122562727954) (lf 118760812396556) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 136905641238745) (lf 702640712344371216)))) (node (node (node (node (lf 1204363) (lf 900799095949033488) (lf 1204363) (lf 1204363)) (node (lf 11745452175) (lf 12818284556) (lf 11745452175) (lf 11745452175)) (node (lf 119311441748167) (lf 738671709997269012) (lf 119311441748167) (lf 119311441748167)) (lf 16980599019)) (node (node (lf 9731956875) (lf 774704902110019612) (lf 9731956875) (lf 9731956875)) (node (lf 134702322458773) (lf 12818677820) (lf 134702322458773) (lf 134702322458773)) (node (lf 1892547) (lf 118758262145060) (lf 1892547) (lf 1892547)) (lf 3285391)) (node (node (lf 10330428900450345598984) (lf 113262180548666) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723570860077) (lf 972878683709046792) (lf 68723570860077) (lf 68723570860077)) (node (lf 15772246187) (lf 1098979471933276216) (lf 15772246187) (lf 15772246187)) (lf 3408193)) (node (node (lf 1368227) (lf 7379535397975390371892) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 93462515236876) (lf 1663051) (lf 1663051)) (node (lf 112434676557187077582258228) (lf 118760544239686) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 3449251))) (node (node (node (lf 90169886703749) (lf 13422362648) (lf 90169886703749) (lf 90169886703749)) (node (lf 32439284424723) (lf 860280997248581652) (lf 32439284424723) (lf 32439284424723)) (node (lf 104576584825608357357961242) (lf 118757188403220) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 68727329235005)) (node (node (lf 1187977) (lf 900805692213428252) (lf 1187977) (lf 1187977)) (node (lf 101717107859607) (lf 111063493083210) (lf 101717107859607) (lf 101717107859607)) (node (lf 6778560549) (lf 1098968476817391652) (lf 6778560549) (lf 6778560549)) (lf 3490073)) (node (node (lf 1286173) (lf 119860189937736) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 972886380290555912) (lf 532543) (lf 532543)) (node (lf 7449960527) (lf 118759604715576) (lf 7449960527) (lf 7449960527)) (lf 3424585)) (node (node (lf 56628540203047) (lf 1080962874132299828) (lf 56628540203047) (lf 56628540203047)) (node (lf 7315480589) (lf 101159633616908) (lf 7315480589) (lf 7315480589)) (node (lf 1135043461982748852) (lf 120960775454812) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 89620667170844))) (node (node (node (lf 1122313) (lf 981883680853491736) (lf 1122313) (lf 1122313)) (node (lf 8929043885775664726162) (lf 105014367191076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8389369947) (lf 8117513229723985657876) (lf 8389369947) (lf 8389369947)) (lf 1007735)) (node (node (lf 14161240211) (lf 11543412780) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023605) (lf 801715503818178568) (lf 66524816023605) (lf 66524816023605)) (node (lf 16040911047) (lf 990885382684377130) (lf 16040911047) (lf 16040911047)) (lf 3309861)) (node (node (lf 120957017759898) (lf 131956025983066) (lf 120957017759898) (lf 120957017759898)) (node (lf 614467) (lf 1098953083654602760) (lf 614467) (lf 614467)) (node (lf 13577380161132323242088) (lf 127557845188668) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3514795)) (node (node (lf 102816082665643) (lf 1117005965339246656) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695945) (lf 134148203708428) (lf 1695945) (lf 1695945)) (lf 13872528070710259515496) (lf 138549404860480))) (node (node (node (lf 11476787339) (lf 1117005965339246616) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864357) (lf 1044940128856637490) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810593) (lf 765702100633337892) (lf 1810593) (lf 1810593)) (lf 8658067569)) (node (node (lf 98966046916740) (lf 12080119860) (lf 98966046916740) (lf 98966046916740)) (node (lf 94905178124558541550600218) (lf 972858892499451912) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136905372803273) (lf 828760192534904882) (lf 136905372803273) (lf 136905372803273)) (lf 3227955)) (node (node (lf 1237135) (lf 9297996777246626889772) (lf 1237135) (lf 1237135)) (node (lf 8486466154191170060422) (lf 765702099425329164) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443662547) (lf 1098989367538040900) (lf 16443662547) (lf 16443662547)) (lf 3375473)) (node (node (lf 33538124898317) (lf 860285394489851912) (lf 33538124898317) (lf 33538124898317)) (node (lf 1089990970752647314) (lf 990907372917112844) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 141303956185273) (lf 9664200720)))) (node (node (node (node (lf 1409359877) (lf 10469212184) (lf 1409359877) (lf 1409359877)) (node (lf 16040452239) (lf 6375899148) (lf 16040452239) (lf 16040452239)) (node (lf 118211661586583) (lf 765693304540315668) (lf 118211661586583) (lf 118211661586583)) (lf 16846315707)) (node (node (lf 13892706443) (lf 6715425576528734748700) (lf 13892706443) (lf 13892706443)) (node (lf 1098977826827436180) (lf 115461539381316) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1990851) (lf 909817289648930852) (lf 1990851) (lf 1990851)) (lf 3293449)) (node (node (lf 6107144219) (lf 136351925076026) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311925) (lf 118756383096840) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315742765) (lf 990893079265837112) (lf 7315742765) (lf 7315742765)) (lf 3522881)) (node (node (lf 10773132750418740527108) (lf 927840484519837748) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829174300683) (lf 118758664650764) (lf 58829174300683) (lf 58829174300683)) (node (lf 139104933028083) (lf 1044953874362597450) (lf 139104933028083) (lf 139104933028083)) (lf 3219847))) (node (node (node (lf 4764803079) (lf 16912449560) (lf 4764803079) (lf 4764803079)) (node (lf 92487031301390908245950482) (lf 105013293121556) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510733439131) (lf 891794094777991188) (lf 121510733439131) (lf 121510733439131)) (lf 114852675792889672658288700)) (node (node (lf 5570207763) (lf 900805693018800156) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 1098993770618060882) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134155989721252) (lf 91264028999718) (lf 134155989721252) (lf 134155989721252)) (lf 3391773)) (node (node (lf 51129237020685) (lf 13825114190) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564859) (lf 972892977360420872) (lf 1564859) (lf 1564859)) (node (lf 16175194343) (lf 108856349327420) (lf 16175194343) (lf 16175194343)) (lf 3490127)) (node (node (lf 127005875364007) (lf 900819985864589366) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315628045) (lf 118759604289548) (lf 7315628045) (lf 7315628045)) (node (lf 7986798679) (lf 1044956067077619804) (lf 7986798679) (lf 7986798679)) (lf 11678277678))) (node (node (node (lf 9740205143286557491204) (lf 100059853537304) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 33538930286643) (lf 860288695306485802) (lf 33538930286643) (lf 33538930286643)) (node (lf 6241820701) (lf 118757188796436) (lf 6241820701) (lf 6241820701)) (lf 2105595)) (node (node (lf 29139004497941) (lf 136350985551916) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416630964) (lf 891787497707765768) (lf 12416630964) (lf 12416630964)) (node (lf 15503777959) (lf 945849385739649066) (lf 15503777959) (lf 15503777959)) (lf 3227943)) (node (node (lf 270351) (lf 138554572243056) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 801722100888010764) (lf 1728707) (lf 1728707)) (node (lf 16175194345) (lf 120953527566396) (lf 16175194345) (lf 16175194345)) (lf 3309923)) (node (node (lf 129205167038635) (lf 1117024657037197376) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695889) (lf 14496071692) (lf 1695889) (lf 1695889)) (lf 136905775554777) (lf 79169132363792))) (node (node (node (lf 13624500363) (lf 98966515908636) (lf 13624500363) (lf 13624500363)) (node (lf 64325524299797) (lf 105015709040696) (lf 64325524299797) (lf 64325524299797)) (node (lf 843877) (lf 8117333094534983532580) (lf 843877) (lf 843877)) (lf 8657969217)) (node (node (lf 5838921751) (lf 131953475846196) (lf 5838921751) (lf 5838921751)) (node (lf 855786745484361882) (lf 9002677715489687502856) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1117020816129425608) (lf 990889780730888242) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424565)) (node (node (lf 4362346525) (lf 7600959372857044434988) (lf 4362346525) (lf 4362346525)) (node (lf 40136939708425) (lf 891802890870751244) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846315731) (lf 1098993765584617540) (lf 16846315731) (lf 16846315731)) (lf 3482023)) (node (node (lf 59927477723173) (lf 909832137216704520) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327135158341) (lf 127557845188620) (lf 64327135158341) (lf 64327135158341)) (lf 9445854497302812360888) (lf 131951059927056))))) (node (node (node (node (node (lf 1106053) (lf 810727102059282448) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 1098983321566609416) (lf 1433647) (lf 1433647)) (node (lf 64327672045589) (lf 1098999263142838284) (lf 64327672045589) (lf 64327672045589)) (lf 2056315)) (node (node (lf 3020038157) (lf 113260167282716) (lf 3020038157) (lf 3020038157)) (node (lf 134702591025331) (lf 105015709368376) (lf 134702591025331) (lf 134702591025331)) (node (lf 1892581) (lf 9002812838871671652388) (lf 1892581) (lf 1892581)) (lf 2105593)) (node (node (lf 14429905047) (lf 109963377180726) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026805) (lf 972868788104249352) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315742795) (lf 97863783186482) (lf 7315742795) (lf 7315742795)) (lf 3391803)) (node (node (lf 1319069) (lf 900815588623450158) (lf 1319069) (lf 1319069)) (node (lf 15638012103) (lf 765703198936973324) (lf 15638012103) (lf 15638012103)) (node (lf 68727597867123) (lf 1044956066809086020) (lf 68727597867123) (lf 68727597867123)) (lf 3277173))) (node (node (node (lf 4630618117) (lf 85767544340504) (lf 4630618117) (lf 4630618117)) (node (lf 16107552940) (lf 14496292876) (lf 16107552940) (lf 16107552940)) (node (lf 1108003719927611542) (lf 828743699323617300) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 68727732084845)) (node (node (lf 1224988445433233416) (lf 810733700471226396) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424633258023) (lf 12818677828) (lf 65424633258023) (lf 65424633258023)) (node (lf 7047258181) (lf 891802893421166628) (lf 7047258181) (lf 7047258181)) (lf 3490065)) (node (node (lf 12550643867) (lf 14630469696) (lf 12550643867) (lf 12550643867)) (node (lf 68723570810925) (lf 891787497708224520) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389500973) (lf 891813888537444408) (lf 8389500973) (lf 8389500973)) (lf 3293509)) (node (node (lf 125906229502117) (lf 7600959377255090946100) (lf 125906229502117) (lf 125906229502117)) (node (lf 1053962173196812426) (lf 97860561813516) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136905641205941) (lf 1098989367538319434) (lf 136905641205941) (lf 136905641205941)) (lf 3359103))) (node (node (node (lf 13355786375) (lf 94563637493784) (lf 13355786375) (lf 13355786375)) (node (lf 102816485367955) (lf 1098983322371915796) (lf 102816485367955) (lf 102816485367955)) (node (lf 138003407855771) (lf 1044916484390289428) (lf 138003407855771) (lf 138003407855771)) (lf 1153060609606975708)) (node (node (lf 10134659219) (lf 95669054717996) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 120953527591004) (lf 35737953558581) (lf 35737953558581)) (node (lf 7047274535) (lf 972886382303821862) (lf 7047274535) (lf 7047274535)) (lf 3473695)) (node (node (lf 85837127663781805736280076) (lf 14630469716) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806208975238779568160) (lf 1044953869933412360) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911055) (lf 7248314428) (lf 16040911055) (lf 16040911055)) (lf 3424599)) (node (node (lf 1035927981061849222) (lf 1135009369000771642) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893198023) (lf 108856349261836) (lf 13893198023) (lf 13893198023)) (lf 16712130775) (lf 13423370312))) (node (node (node (lf 1138699) (lf 5637668888) (lf 1138699) (lf 1138699)) (node (lf 29140480991253) (lf 105014769844266) (lf 29140480991253) (lf 29140480991253)) (node (lf 16980353181) (lf 1044916484659019796) (lf 16980353181) (lf 16980353181)) (lf 2056431)) (node (node (lf 83418980840614172431630340) (lf 11677466670) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16644513972) (lf 1044909887320064008) (lf 16644513972) (lf 16644513972)) (node (lf 13282196222757368004680) (lf 8560181056392919564330) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3260715)) (node (node (lf 1319067) (lf 7379481350381815316524) (lf 1319067) (lf 1319067)) (node (lf 98531217785703672605851654) (lf 945837291111350284) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852679251) (lf 990900775847247940) (lf 7852679251) (lf 7852679251)) (lf 3309929)) (node (node (lf 8633859947400709554314) (lf 9298239987019668127816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50033618231379) (lf 118760543928332) (lf 50033618231379) (lf 50033618231379)) (lf 141303956283625) (lf 6641530507245635469328)))) (node (node (node (node (lf 1138823) (lf 79170474868752) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594852366) (lf 105014769303564) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12617996332616565440534) (lf 6789140490831622602772) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 8389615675)) (node (node (lf 5301723147) (lf 136349911810076) (lf 5301723147) (lf 5301723147)) (node (lf 101716973625493) (lf 111057050353724) (lf 101716973625493) (lf 101716973625493)) (node (lf 1876131) (lf 8560118002699601379364) (lf 1876131) (lf 1876131)) (lf 3195139)) (node (node (lf 10330320810210796666888) (lf 138550679928886) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33539064504349) (lf 765686710691774472) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040943787) (lf 101159633649720) (lf 16040943787) (lf 16040943787)) (lf 3277117)) (node (node (lf 352291) (lf 9150404814656219037748) (lf 352291) (lf 352291)) (node (lf 15638012041) (lf 118758396182540) (lf 15638012041) (lf 15638012041)) (node (lf 66528305913909) (lf 1099005860212703300) (lf 66528305913909) (lf 66528305913909)) (lf 3375481))) (node (node (node (lf 10000343173) (lf 12214255640) (lf 10000343173) (lf 10000343173)) (node (lf 16107536528) (lf 12818677772) (lf 16107536528) (lf 16107536528)) (node (lf 16711885001) (lf 828743702544842772) (lf 16711885001) (lf 16711885001)) (lf 70926889492541)) (node (node (lf 9731956873) (lf 7379535384781250838556) (lf 9731956873) (lf 9731956873)) (node (lf 101717107957927) (lf 108864469827654) (lf 101717107957927) (lf 101717107957927)) (node (lf 7315693605) (lf 118758262538276) (lf 7315693605) (lf 7315693605)) (lf 3293461)) (node (node (lf 14698111115) (lf 113263120072776) (lf 14698111115) (lf 14698111115)) (node (lf 95509714830349899919687724) (lf 990866690986770440) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7584211047) (lf 8117513249515194957880) (lf 7584211047) (lf 7584211047)) (lf 3293511)) (node (node (lf 1026919682161262724) (lf 8855364995867386429492) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5033730061) (lf 97863783038988) (lf 5033730061) (lf 5033730061)) (node (lf 1135043461982863540) (lf 8560280157574954451026) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3506559))) (node (node (node (lf 13355901063) (lf 900818886352863256) (lf 13355901063) (lf 13355901063)) (node (lf 133603213598867) (lf 105014366863396) (lf 133603213598867) (lf 133603213598867)) (node (lf 1810525) (lf 8560181044298291658772) (lf 1810525) (lf 1810525)) (lf 140754468896988)) (node (node (lf 12013723795) (lf 11543248940) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023607) (lf 666607512983797768) (lf 66524816023607) (lf 66524816023607)) (node (lf 16577798375) (lf 8560118005998136262698) (lf 16577798375) (lf 16577798375)) (lf 3195173)) (node (node (lf 87971467575444) (lf 131955757547606) (lf 87971467575444) (lf 87971467575444)) (node (lf 11806492703664705568800) (lf 9003001974662858768392) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1974385) (lf 118760812396604) (lf 1974385) (lf 1974385)) (lf 3391835)) (node (node (lf 58827831894059) (lf 1117002666804314176) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893165199) (lf 120952453562380) (lf 13893165199) (lf 13893165199)) (lf 16577650871) (lf 810742495423397932))) (node (node (node (lf 5033287691) (lf 109956800512024) (lf 5033287691) (lf 5033287691)) (node (lf 33538930286613) (lf 891817741525762098) (lf 33538930286613) (lf 33538930286613)) (node (lf 778319) (lf 972868789983297572) (lf 778319) (lf 778319)) (lf 1958079)) (node (node (lf 810733704834072708) (lf 136351119769646) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064422427) (lf 666607516205088776) (lf 33539064422427) (lf 33539064422427)) (node (lf 136904835915977) (lf 1044928579286925354) (lf 136904835915977) (lf 136904835915977)) (lf 3506479)) (node (node (lf 1269911) (lf 819749694476828716) (lf 1269911) (lf 1269911)) (node (lf 8486466157489772093634) (lf 81371108376588) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7718199347) (lf 990902974870536260) (lf 7718199347) (lf 7718199347)) (lf 3260781)) (node (node (lf 33538124898341) (lf 860268901815189512) (lf 33538124898341) (lf 33538124898341)) (node (lf 1089990970954113218) (lf 990902974870536204) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 136905641238713) (lf 94567664025616)))) (node (node (node (node (lf 1335435) (lf 8043681215233716191248) (lf 1335435) (lf 1335435)) (node (lf 16040452267) (lf 6375833612) (lf 16040452267) (lf 16040452267)) (node (lf 135804250415315) (lf 9002749779680795328532) (lf 135804250415315) (lf 135804250415315)) (lf 16980599003)) (node (node (lf 9731956871) (lf 7379472334386467536924) (lf 9731956871) (lf 9731956871)) (node (lf 828761849185206420) (lf 134153237332028) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1892515) (lf 990882084149493796) (lf 1892515) (lf 1892515)) (lf 3293443)) (node (node (lf 10330428900450345582600) (lf 12482936890) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723570860061) (lf 828737105475076104) (lf 68723570860061) (lf 68723570860061)) (node (lf 1126030764498567338) (lf 909828284765208632) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3440961)) (node (node (lf 1400995) (lf 837768492375031860) (lf 1400995) (lf 1400995)) (node (lf 6107553867) (lf 93463052107788) (lf 6107553867) (lf 6107553867)) (node (lf 112434528969722038816768052) (lf 990900776921169990) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3506553))) (node (node (node (lf 1105927) (lf 688152) (lf 1105927) (lf 1105927)) (node (lf 63225878470707) (lf 860285395295158292) (lf 63225878470707) (lf 63225878470707)) (node (lf 104576584825608357357895706) (lf 1044916484390223892) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 68726792364093)) (node (node (lf 1319057) (lf 85767544635420) (lf 1319057) (lf 1319057)) (node (lf 135801968418983) (lf 1098989372571549770) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443580645) (lf 765703203366191142) (lf 16443580645) (lf 16443580645)) (lf 3522841)) (node (node (lf 33537051025429) (lf 131954818023496) (lf 33537051025429) (lf 33537051025429)) (node (lf 516155) (lf 891787500258377736) (lf 516155) (lf 516155)) (node (lf 7449731119) (lf 990893080339775544) (lf 7449731119) (lf 7449731119)) (lf 3359055)) (node (node (lf 10847144907794593103878) (lf 9298122882434240004148) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7315628101) (lf 891813885987192844) (lf 7315628101) (lf 7315628101)) (node (lf 2023543) (lf 1098999269853921372) (lf 2023543) (lf 2023543)) (lf 11544059948))) (node (node (node (lf 13745036271623) (lf 1080962874132037656) (lf 13745036271623) (lf 13745036271623)) (node (lf 8929061900174174208146) (lf 105014501081126) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6241869853) (lf 945837292856688660) (lf 6241869853) (lf 6241869853)) (lf 1007727)) (node (node (lf 14161436819) (lf 117659287601196) (lf 14161436819) (lf 14161436819)) (node (lf 66524279119897) (lf 828737101985054728) (lf 66524279119897) (lf 66524279119897)) (node (lf 16040911015) (lf 93465736609834) (lf 16040911015) (lf 16040911015)) (lf 3326245)) (node (node (lf 120956816408724) (lf 136354072559706) (lf 120956816408724) (lf 120956816408724)) (node (lf 680003) (lf 738671705165299724) (lf 680003) (lf 680003)) (node (lf 13577380161132323242088) (lf 14496399420) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3162467)) (node (node (lf 96218878664843) (lf 119852807913536) (lf 96218878664843) (lf 96218878664843)) (node (lf 16174932169) (lf 108856349327372) (lf 16174932169) (lf 16174932169)) (lf 13872528070710259515448) (lf 702640708586242064))) (node (node (node (lf 13624270987) (lf 136347495596056) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864341) (lf 105015306715186) (lf 64325255864341) (lf 64325255864341)) (node (lf 2105561) (lf 765702101170208804) (lf 2105561) (lf 2105561)) (lf 8658067521)) (node (node (lf 98966516703364) (lf 109963242962996) (lf 98966516703364) (lf 98966516703364)) (node (lf 102816351084699) (lf 8117233999950018412552) (lf 102816351084699) (lf 102816351084699)) (node (lf 9150666052579048063176) (lf 828760195219259442) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3277107)) (node (node (lf 855771900466610318) (lf 900814488306450476) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 8486466157489704943750) (lf 828752495148040204) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443662515) (lf 118761349333060) (lf 16443662515) (lf 16443662515)) (lf 3408241)) (node (node (lf 59927477723179) (lf 860288693024784392) (lf 59927477723179) (lf 59927477723179)) (node (lf 51132995625029) (lf 115455969345548) (lf 51132995625029) (lf 51132995625029)) (lf 141303956054201) (lf 109960827043856)))) (node (node (node (node (lf 2483101701) (lf 774704900767711256) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959233624260750) (lf 108864469516300) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116066455) (lf 765693305077186580) (lf 135804116066455) (lf 135804116066455)) (lf 16846250203)) (node (node (lf 11745222791) (lf 6862999529118679597084) (lf 11745222791) (lf 11745222791)) (node (lf 1098979476296204436) (lf 14497079364) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1990819) (lf 118758262210596) (lf 1990819) (lf 1990819)) (lf 3326217)) (node (node (lf 6107389979) (lf 138550948364346) (lf 6107389979) (lf 6107389979)) (node (lf 35738221912093) (lf 990866690986704904) (lf 35738221912093) (lf 35738221912093)) (node (lf 7584194661) (lf 1044936275599589432) (lf 7584194661) (lf 7584194661)) (lf 3547567)) (node (node (lf 10773348923200854310916) (lf 98961684168756) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410416439435) (lf 1044928579017981964) (lf 120410416439435) (lf 120410416439435)) (node (lf 136905641320629) (lf 118760812675146) (lf 136905641320629) (lf 136905641320629)) (lf 3391869))) (node (node (node (lf 4765048839) (lf 810742494416699416) (lf 4765048839) (lf 4765048839)) (node (lf 92487031319405306755432466) (lf 909832138022010900) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003542139083) (lf 909808493555908628) (lf 138003542139083) (lf 138003542139083)) (lf 114852675792889672121417788)) (node (node (lf 3422740499) (lf 9298059818845317169180) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651925142) (lf 14497079404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892455) (lf 91266713354278) (lf 1892455) (lf 1892455)) (lf 3473693)) (node (node (lf 51131384569877) (lf 131955220676686) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564855) (lf 8117513223126915891208) (lf 1564855) (lf 1564855)) (node (lf 16175194319) (lf 111055641018428) (lf 16175194319) (lf 16175194319)) (lf 3539279)) (node (node (lf 127005875298439) (lf 1116992771199598646) (lf 127005875298439) (lf 127005875298439)) (node (lf 1695823) (lf 990893079265738764) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 9003056064037875679324) (lf 7986798647) (lf 7986798647)) (lf 12483584058))) (node (node (node (lf 79174032212100) (lf 100061195714584) (lf 79174032212100) (lf 79174032212100)) (node (lf 31339638579237) (lf 105014769451050) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725718556701) (lf 1098997066267262996) (lf 68725718556701) (lf 68725718556701)) (lf 2105591)) (node (node (lf 46731190542357) (lf 138550008840236) (lf 46731190542357) (lf 46731190542357)) (node (lf 136351858475188) (lf 909801896485683208) (lf 136351858475188) (lf 136351858475188)) (node (lf 9076870068535266164902) (lf 118758664863786) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309863)) (node (node (lf 221207) (lf 138555109113976) (lf 221207) (lf 221207)) (node (lf 5704851525) (lf 828743699054886924) (lf 5704851525) (lf 5704851525)) (node (lf 1974511) (lf 127550597431356) (lf 1974511) (lf 1974511)) (lf 3342691)) (node (node (lf 129205167055019) (lf 927851480038883400) (lf 129205167055019) (lf 129205167055019)) (node (lf 1974473) (lf 120952453627916) (lf 1974473) (lf 1974473)) (lf 136905775554745) (lf 900799095143333904))) (node (node (node (lf 909820593553129611) (lf 100066027552796) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 64324987297813) (lf 891817741928415288) (lf 64324987297813) (lf 64324987297813)) (node (lf 942181) (lf 765702103854563364) (lf 942181) (lf 942181)) (lf 17249050873)) (node (node (lf 12282159251) (lf 136351522422836) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998078634) (lf 6272631650169745866760) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1117024664621465800) (lf 97863783120946) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3359031)) (node (node (lf 2214797329) (lf 8855337969871575646252) (lf 2214797329) (lf 2214797329)) (node (lf 57729259986953) (lf 909817289648668684) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846315699) (lf 120960775323716) (lf 16846315699) (lf 16846315699)) (lf 3506545)) (node (node (lf 59926403915789) (lf 945860934235734024) (lf 59926403915789) (lf 59926403915789)) (node (lf 46734814781461) (lf 14496399372) (lf 46734814781461) (lf 46734814781461)) (lf 9445854497302812229816) (lf 136349106503696))))))
set_option maxRecDepth 524288 in
private def p20619 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d7424241658d920592362c6c702c91ae636581648d2f1b140b241218d720482002c69700091a4e34980048d1f1a3c002468b8d16001217ac33705e910d62358434882311b4208440f88da103a209c46d08250f0623783c0878b11bc1e243ed86ae0fb271ac33d1c8938a60ca8e289c5f065c71a4e25867a38921aec35d1c5d38662858e189c070d6c70140f3832603ca6f6c3531bd9032619e80c8835300cc0d4421f8682087a0d7c193035d06ae0c981aa83c7065c0f141e7832e079a0f2c19703c90ea61ad83a887470d6c1d143a186b60e8215ec33f05790b0619f82c085870cfc16143ef86ba0fba182c33d06090bfe19e82fe85fb0cf417e41c7832a071a0e1c195038507260ca81c883d3065c0f445b5832e16d2128c19904a109560cc825487e30d741f841c1832a07021bac35906e90aee19f82ba857f0cfc15f425983320962129c19904a5095e0cc825683d7065c0f5437786b20dda1b9c35906e50dbe1ac836e86e30d641b843a586b60e921d3c35b074d0fd61ae83f49a570d6c6954c05832e3012702c4bb1c09378e19f8de29cbf02ec11e8e0901d11ace3ca86b29cbb00ac1b04e5b81d238541b047498eaa1d22380c7950e0139660ea82fc9caf049c0a74e558382070c0038487035d394e2cb83611ca31c9c3c44e4f817638f204fc6af0f11026e04f809b00310d861a88360801b003424681ac9c9b393420083fd1885393662984091aed392e4908835059a241a1f9c35d07e539260be830b023605126bcc4011af1391e20484011af504be097809502ed1b0e38f86c29c8b186417f41df83be0bfa721c4d309f914ee29e853b09411e4e3ca87929c7f38fc41982cf105d38fe16c82d112092bde71f8af7027e05045674af795ee04ec5724e4189a613e271fcaed15b204f458f4bf3875a0eec5f94db198ca362c1ff8db09c7b0d4401580e71c2a0d821f9c58107e538c6718883a9c771a0432443f381ae0fca71cc393078e0dda71bcbcb16c20ffc5e24e3586b614542504301867a0c02719c031008a017a374c7110dd138c649582cd121938be06683f480270034009805e9c5b00bc0788e2b8022017a714c045038d135e26d84d70ce108f60c8823c939723144e5830b13b1389e1ae80cd07e5389630c83009be71a046f94e2386ba0fca710c4c5007a139c02e8e1f8ece1a763a9869c8e57065426981c28dd71cac3754e1d81160842181c33d0605364e19e86190605301628a807d03d12fc6339858d0c792fbe25384e6934715242a284a090b3063c03481d29097212c6c0837f1ac9212e1c0837d1b250eae42583ab17be0eb460243ab909621641d58be2931f0e04253836090b30ec4425cbf117de0edc5ec42cb8596212c42c898b05b2263a42cc2cd05a2268a425c2cb10b2212c167884c9c37199432e860287670ecc1d78d889c33063c03981d28e4f1d4c3934e17897616b2357c7530d5d385639486b18e221ac2709cb3f169e0ff45974e11876e0ee45744e0f8922124c312485d89ba2172706c5330676022c1074e0b8cee0d2a702c193052a3812704c6f10d5517d66fe867f0ce1178e2f185f50ce11bc63cd86f09c0f064c1478e05806606ba651cca3096612bc6c84ca3994212ac65142ab86720aaa34dc69b0e45093600c89bf049a0afa701c129024a0e8a700c7a90dd51af63d086bc9bff1cac39b4dfd8c2a184c2504dfb8a1a15320e2c195038921760ca885c9bf314441d283a1002e186c2504df782c202a26fac11d086d37ce29d867082b30cf4311867082af055c0b381589be309ac20480bb01d137be25481a09bdb132c01f83689bd7067c6f4c05b1bcf1b3c34dc79d0d351e360c586cd0e421d840d083610b1e139a302c6190ce11806302865f0c011db63c6876c9bcb18cc2cc4d3583e6067a5decd1b1a6a0eec5de46958d2a1e1c2cc4de38b9e041c15f4061816a01826f0c401017a03a26efc5cf020e108a356c7730d5937762ed85e70ce1376e07d85b9022a17646ecc6b50eaa1e5a1c8c39100c503de30b844a81e712e40d5406581ee002c079406380ca001c0314dd386b6374a077c0c701dd374e28a807d0749032631082fe818f032406381768db3139c327cdd30db11936326865d0c9d34fe0cc828d1a7d375e36f872f8ea61cba395c7a90ee91a36346872a9bab032c07a4dd38f361d82370c79b0dc11d8e26283668d231a443b14dd1802a03c237bc6950ded1cb6348872c8353064c14781a89b9f12e40d646db8f3a1b6a6e6c56109f5372e00d8b7a9b93064c0d441ad832606b26e3c79b0db11bd637a86e58f1a1b92352c77d0d4937160808105003126fe08180ff0031218604580aa90bb01440e3434d866a0d322dac075042a07aa2d7c5b5091616ba165c861137e0b5c165885c937f21844df82c910d9218616a82c705a6218269fc0cb0aee0952694c16902de055268bcd171a3a0ebc6944d1787660ee468b4d2b824a04a41d34d019a0234ac1dd8d169a030ed41d78d2099f30eec69f4cf382d605c40aa4c87990e2f4c1dc8d5c990f0eec1db8bce99070dec1c08b34833f062c0cf4c81990233cc6418c9b04be3402640cc8104e209741368c869907098413a8c8299e733cc640ccf904ca09ec6404cf99926098c67c4cf3991233cc1348d148093012402681769b6b2fec5ff83b91b692fee1dd83b717f5) (ReplayFast.packedGroup 6 0x96c16b85d105c22a1a7afcf5f1ec62ad41d78a2e9ec70cf41a08f618a2a01f40f54f5f87760eb47aecf5d00fa28827aec33d068207ac28a8a209eb72aac56683bb14653d66262803d032214240f9819f0d9a1b54367868d0d961a74348876306d215bc2b6856b00ba139427385311df219e43a4875c9eaf121c0e14f55898a0d4c34686cb0ec6142c28483bf074a2ad27a9c33f0f0d379e6f3819e9ea31cb43474a739c4629ca7a7c0050da93d3619f834109ba01440e44f4b867e0d043954f49867e0d041d083a31e8f124400781c89e8b0f1c6e94f438aea16aa7a0c5d105c93cfe19e833f1e7b035c2c082589e7712ec0d64a5983ca078c52bc489001206b2506ca0d14ae0eec52c4f398c660bac48f4f378aee094a4ccc30b13313cd6175850910b13cce175823e9e630cfc797c5f105c1227e450889f061a22aa796c37f098a00f41b44f2b86f613145f74f298ade03141f54f278346165c3b886d29e4b0cf419f825304a2122c78cc00b035d0b7e78c82de9e4715a42cb4ebd814a3af2790c341016a3c7e2b0822c9e3b20b416688f49e370cfc16e4f198cc60cfc33682dd0bf93c5e01884bb035d3c5619f8341008a0702789c5330ab13c4618e877c9e1f3c3c4cd830d13293c3e188831d138539fe33e857f830639fa2bdc57f0af518fe307863e828f02140bd81469d53024c7544f0d8776310a785c05916593c2602e8de703413c1e098862308953c1634385fe9e07025404b80189e031a1c77d4eff9c720d3a77ec5cd05853bee0c3847a81fb170407e82ac9df303ec2dc84109def11843614ef58dae1b22361c3170d853bce4df801904860afa778c5310ab13bbe16880f90b760ab2776c4e312bd368e08384269adf0eac1d98d6f0776368a068c0d501a205da775cd9f17fe0ebc6c14db59b6a35fa774c181063a19dc169834a9dcf19dc30684551d313b9619e812702ed3b8e09383029d6f016475b42ab81fa0aaa640c25b1daa3202770c5770b613a8e0c18e0d0cfa3804389834e8a0305ec33a80851d4513fe27f84870a0137ae0bd86a70d8237aa76fc1d506053b7601d81b89db7016408a4ed982be0bd276bc0dd02f2051276ac0cb04a13b4e08384248e071c0c32d42ab8b820aaa39fc0fb0d721cfa361c11b0c1e1b0c0a34435823a10d2768c62103ba0c0a6accd59186a10246a04def9bde017a767c6b30e2e0d3a766c12908ca0552765c489093216c2764c4bb03553aee0ed8eba9bf337e41e14ec7896e16c2762c0df02853b0e1a681471d831b0438d4ebf811a02a275ec54f04593a3e74783609d4714847514ebb8496006275cc4b909f9048e091812500313ade07c81149d6b15d471347398e9e1ce2759c65f0cca192a758c67706423a52757c6830c32192a756c73707853aae1cb8ea98a6e0f0a2bdc57b0ce13a9e31083029d4b185c231864a9d47022c29988609d43046c18581469cdb0c8c7364df99bf202a274fc08b01513a76335821e9d3719dc74cc34d0c7e3a5e3b987149d2b060c0438e7e9d2701640554e7b8cfa39ea748c1611cfd3a3e36b87289d1b380435046118c220e5c21b4e8b86961ad408a4e89937e0b02743c09307893a160d882ac9d07170407e84129c4314c47104e81811639fe1a68e39015139f62998e7b9cb239e63c085588d8718fc36187a49cef2e740ff8cea9ceb051c739c6bf015139c626981c49cdf03ec08a4e6d8cee0d32735c531078539a626e83749ccf047422c8e658c1a10da731c1310c461132730c0df028939660be8e458cfa0d3271cc6a70e3538c601881ae9c4302341e14e1d8ef6156a705c53106ca0f123c0c71d0f011ad635a871a9bf31cdc3504df7816a018a6fac53704211afe35286be9be71ba43644df1897206ba6f7c041008605da6f5cdf7028d263e0b2875c90c302a42ac86a98d521e023d8c00f00bd1ebe2588e528f5b023405547ab806237223d4c0d70b02095a320c7730c811e36258878c8f4f0d6c71c424d867e09323d0c37f1c411e7e00f8dea8f3b0cf472c41df8682077a1d9c3b507651e6e010898e8f2b18546f9433b867638723c3ce3f1c611df619a8e0a88d711ac6fa476386a61d8a3aac18b1bdd1d4e1ad8df88ea300ac6f84239832208e20cec18b03390d3e19a834e841f0cec10741d1831e07420e9c18f03a51c7e0c1886086d30d4c1b442ad86720ab20dcc18d037106de0c681b684230cec10842a986720aa20d0c18b0341068e0c581a2847f064411f423b832208ea1a5c33506950d2619a8348868f0cd41a343eb86ae0faa1b3c35306cd10de2358436878711bc1e146b98e3e1ae238ec71f0e391c0e38f87028d6f1c7c35b46a98e3e1aa20b2c75502c91b063aa86c08e7b1d5439e47118eaa1d42353c7550d4d1ad63aa86b48daf1c4436b469f8e221a7a37dc7110df500163a980048ef71df43bd46ed8efa1bb237ec7950df91d1e3ca87468e6b1e5439a47738f421e7a3a7c7a10e9d1c1e3d087068eb31ea43ac46978f521a5a3a6c7a90e991d163d487448e6f1ea439b47058f521c1237fc7a90dfd04863b981208ee31dcc3c3470f8ee61c3a29cc79d0a711b2e3cd86ca8d171e6c34547418f361d0232dc7b10cb51d7e3d5865a8ebb1ebc32d475b8f5a196a3acc7a70cb514e63b88538890b1d6c24247578eb21212365c75709091b263af84848d8f)) (q (ReplayFast.packedGroup 6 0x121c01b878d039a280c0f689fd11e23d340398a9914fa29b4531835306fe381c4f88191147a2aac54580bb0ad20bac1f4823f153627cc37c4073867a0d0419f81c30922070400781eb097e124c00880370f1a065472a81cd140607b44fe88f11e2a3d344fd802100e61a7c3b4850b090215bc3638a7f14ba2a0c53d82eb06d21cc4374885914251b1e19e8341067e070c24881c1001e07ac25f8493002200dc7a689f1156229a454b8abd05d60da439886e910b228ca1b4c369081a388a285c19106a20cf41a0833f038612440e0800f03d6065472a825b097e00dc7a686c706c21c8434686f10d96142c4f88a4714d22a5c05d8f328a170cf41a081eb14fe29741b3850b077e0e9454046c783220d4419e8341067e070c24881c1001e07ac25f8493002200dc7a687a114fe297451c840507fe2a145418e2307ea10e42068a8106d2142c39786c68f4306441a8833d06820cfc0e184910382003c0f584bf092600444f88a4714d22a5c20283ff05d62b2455e83e907ea10e455b476983da1a7c0c88351067a0d040f5825b067e15a43b482e50ba2394c204840307fa28ec5218a4107ea10e451f8a3505d60fa23b4c58505351a7e0c88351067a0d040f5825b051e381453f8a5d151229ec2b482eb07d22a041d283a7077e1d8c398868d0df61c8411f8361018a100c541843915090fa62858df31c3101ce0108f4d1e2a27f44fd8351067a0d0419f81c30922070400781eb097e124c2438011006e1e340e688f114de29ac52d8e0713e2063c51b8a7908120d84390868d06ce0da41df840d074a29c428580730d961a2c1f48a72839b27f44788f151e9a0654331833f0cda0d041628a510382070c72a878d006e003c24884bf039a29bc4fa802114a61e840868787149628da0e6c33d068207ac4fd833f14ca00843b4869f004206441a882c5067a198c19f866d0682043416882cd0f0e2fbc47389110bfa1d8411a82950d16073451a4769858a0cf4331833f0cda240c4828787105e17f42d2810d052a243c1868a3a8d3f017434f87691c7e2fba532c9ed14bf0eec5024a5193fa3c544fc8f4d15320dfc01e84c511e20cf419f83410382070c3c6800f092229b40f5819114c6294452984e70f421d8400e8a3d1c0a2aac2b48f5494a70cfc71f4a51858a198c19f866d021a1e1c51e8a4b9c0a17f2524c2d105b225ba501c33f0682280a4fdc37b070227ea501cf57067e0d040e089ff800e06b24fecacb11e22a944fe8a65031e3d345568f1514060df401e8351067e0d0428481c103861e340078491097e29d41d68ab3074a0e9c1df83670e5a1d5c2b783b7157210e456149fd84060cf419f834103ca3d1c0f148f191e22a942568aca93e3065419f834105223952478c4a3094e2a9a022c04511e212a42538a4e91e32a9425a8a52808b011450646eb853e0a642c4c33d067e032c12c444d9bb204421cccf130dd60cea170cf1d11e10b7e2048e4e805300a40868f0884570cfc16f4045889a08ac12d8f5905c20114529826914e9011612d8f590b0a0cfc0228a4b04c20b7c526404584b63d647a6833f068209a40228a6e85c3293c1348a6c84573d341a0822b15322a9452784c51e2a27e401e837f003e068436a86cf0d3a1a4402d8ebd09c908ae2268f4d14be2a7c4ff858914aa27f4016837b098a15a40c88351007a0b84115868d0d960d841b3840307fa0efc1cc8ac515762ad421c8f488b1327fc1bd84c50ad206441a8833d067e0d042c48f1513e200f40e081c3001e12440f58a490a120eb43638a5113e71cbc4f983a494bf297c3c68a7494bf1e3452f4a019d1e06823c6c33d067e0d047ad81c08b1300b40c5837b098a0d440d0878d0daa1b3c393869106c23cac27285890a321b2a226c33d067e0d042268a0114be34d47adc01104b2124c0e14d35867e0d040e04a5f9e9a0cfc1a08a6d14de292c022ca7703823d6c248802d067a0d04007804503d627d452d8a5f1a693d6e19f834103853d6619e833f0682094c12884931e6f00440e44df9867a0cfc5558f3714d911362268a01954a27fe56583bb145927ce1df8366889b11344f98f1513f127ce4f989fd9e2a28124f9c3ad13fa3d8c4ff850913e527fe1d689fd1bf215bc4ff49fd9e2a27f24ffc33f068207040e18f15001e12444ff83a708720edc5004df9875a0d446fc81910eae1cb47a6833f068207040e18f15006e003c24889fb13fa0e941bd83bf0ec537e67a6833f068212fc26281c9008a27ea4f9cf1513e511367a68f5b089a2a6454fcaaf1e9a0eec50f444d889a293c52a83bb1415297e01083bb075a37e2226c4c506fe00f41a981910cd20ccc0b9801f14be27ac5538f5f1eb21b34531868d1ec60da454d840d0a0e2a7c36585650ade11c454e844d07dd3d7e3aa8263151508ae00f84c506fe00f41a087290e461a7c36b869100b6067c27280a503da153c1154a5f803e13141bf803d06a6297c3cd87210e521c8c346869f0dae1a443b1805d00b6067c27284e702fe023404386790a4a14c44304a5f803e3d7c7b283bb075a37e43aa819f04c607cc52f4df9898a0dfc01e86cd0daa1b3c346869d0d221d8c02e805b09ca05fc04685511bf13d96262837f007a0b843468369081a2afc2388ac5080a0fdc5228eb515750b8600f84c506fe00f419f86990d9a1d8402e875509ce) (q (ReplayFast.packedGroup 6 0x3cd2308c0931d55047e08f8610955b060c74f422b851e08aa552c31f1cb1067e00f819e865b00b41964a9f82fa39b254cc1871d99077e31081de8f370d443cd4a978062373a544c439074d2a1601681a09507173c7694a81899a133c3384a7f83aa27da225c129089529ee0278370875314341d44a7989aa0dca53ac04b02ed29ce201840918c129c626381b68457381470384b90455000e0018a1a94df15ec12b4a6b83020442534c19506b213746fe48c582fa060c0c087d690cf20a407088c4909b29a4426899f01ba219a426c0e301be2132534c8231142038445b45438a861282291c5230cea1562532c08d0a620f1252ec5770b55296e03d8441074d295633f85fa94a705f4041808d1ce63a82528c569047916b62bb85ac949712ec14881aa948f1d143c74a3f897628fa521c5a511f5290639786d4947f0a440d74a3b816a38ca51cc2911e2d28de01583610e421bc405d823d1dde38f251acdc70d3128060168a009453032c1448257091606ba511c2d302221ad41a54797818a15bc3cb4a1f8ade031450f479f80761e7a50fc2eb0de9067e254819e941b0e346fb475b8aee032c14682568e4b1e4c3ad4367807e132c1b346958d2a1c92048c57704ad023e04780910d1528260738a07813e16624fec9fd069d280e33e834893fb387438c47299d2e18f2358c0cd07e118a62b480bb06c21c8439487250de21ac431449fb8d06119c77d49f988c202140bd867506463a4476149f78c4604c418149f58cee183474c49f380a239a24f8c6850c051816340860493df382411f49ed807e06da4f4c5f909f9273e0f88b0e8deb08fc37a8858937b13441b949858a2a0e9a4bac703055923c6263803b036d2276262837f007a0d9a34fc27d0d3e04ec3c486af1bc1216628481f910b11e862638edc8ebb13141bf84e681cb03940cf468f8db61a3a3acc4711b811b5e29089e28da3199432f86cf8b521922317c5cf1b45120600783a4865b009400f8ada83b7076c09682fc84c70a3477040039422000c1318a148007000c50a40e58db61b3a001c0e5005a12d40d186cd0dc21bc4196803705d6000c1518a1305263cc45124003847608e4240800303a518a63b8823f0ea20c5c2cc432f8f42175a0dac17d1d85018650a8a0b008e05b40b98a1b142228240a7802d096a098c07281a30d9a1b5436986d10dae1abc3b681b5052e28bc37886e113d201841d6850a865b142c11bc3ad145d06d605d8351006e1d541518a13065a08dc17581b5141d08de19e88f2836b00dc0c6833d068208dc1858985036a06cc364868b0a06019c0f5432d867e1d445198f2f144903960fe8a2e80c31c3c16280bb006e0ccc1758509065a08fc11c81d103a618bc314856b054a082c10480710eba01840b2817901c90cb605d803706660bac28481d103a608fc1978331047214a4105820900e215ac2b6867d02720a944c74121800608fa072c2eb0e1e0cb40c08677069e1c6c38981650eb20304038860d0241018612d833d00c203923d0c71d0f311dbe3b8876e8f2f08fc37d86c88e1b1bc4386478d8cf6175c3cc871d069d1e2e33d834e8ed30c8c4ba4755867a0cfc4c4898b06162272037c38d00c5011e023806f14151cc634586aa8dd30e1c27b406f9e4a1ba4517843700de3cfc50d8a0904b6288c0158a150d3e1e243578de1027e28a42388a248dd31b1c51943eb821a0faa363c33d067e15dc14582528b2f0a0c7924437867a0cfc1448ed487d70e0471e406f80de12c450d406f808e01bc51984ad067a0cfc2bb825305162952037c231149e37e41458aaa808f011c25a84af154d01861918910808f0184504806f1436011c016827303421b4c3b88f3f067e28b451183ff144a0fac51985671c7e165a1f5c33f0bda1e1a037ca1b005a01840238f3f13d2288c5048a1300de0fac519406f84fe01ba1f5c33d067e15dc143825280df06842b38401017a0d5c01b818d06661b3436a86d30e821abc3b883eb07da378407385970b3216e407d860d08b204740bc86730bb2376c3cb803b0e220594345806f086d1a7e20085671bc9018602380611435073e0da81cf0d950e6e284852880c30cfc19e8ed504b600b4030878b0dae0682030c02d067e0cf476a825b0b12122c2b284931a7e3cfc5168a2314660ff42cb81a10ba21b54393836106f213f2023cf3f067a0cfc50d802d008e34fc2c48ed50aca096c14287550da61dc45118a3314260ff42e98596808f282450d802d06a200dc2638f3f0d3e1d5436686d50e4e0184204879b06c20de41bd8741006e063451189ed143e02f42b380470d960fac1f6840d07360dc41e38a2080c300b43aa86d50e4e0d4479f833d067e288c51983ff0aee1e6c1b0825913da0de4005801100c11a7e50d802d006e131c19e833f0682096c13f825104a600542b284990aee07ac534869f033e07cc566469f86a200dc0c686cd0d961424566469b80b6387c272450b9eba283a1f4c4c509c90da62ba8e22839b0bac5314037941a3d2c01b4073937a0b444e7406980d201ac5318f631535011601083610d36016a01bca0d008a073450189fd11e23c547a68195067e0d040e081c31caa1e3401b800f0022121c2488493097e01cc4fc89f713ea27ec70389f113de281c015876880e70cf41a0833f038612440e0800f03d6065472a825b097e) (ReplayFast.packedGroup 6 0x2f0c0f88cd098eb07e41008c7495ff2bfc7cb4c7b9cee31ec0fc8b8095ff07e40ff8afe8f0333ac5ff81f1195d155e3c085569f472484468831f11093de671e8e4495cf256c49482d910712b7656e837b15cd366e1c0837d1b3538f63c08f809687100c1fb8b4295fb02f41ff8e3c895312a425784b51b191ebe01087ae8cdf19bc008804f1ef12bce7d18aef15e60ff457e4fa39f4610241ff8b429f472ccc2008b2a9f433e7449089371cf622127cfc91b061622327cec9370a4a23427cdc5a514a93e6610d82269f2f2b4c0f98ad0960b07c467749cf95d2273c58241a18076068273bc1f31ced37a6330866b1ef53236609810d1919068600f8de903413e566c18dbb07fa36aa7c9ca79107e00441fa4807805610243d745818b02201a7c8c4af03413e3e2568ca2893b063c175849c9f1b33340f98c8a92e725cc45a89770626270a7c5c6670cc2192a4b9cf8b063e0c2c4b94f8b912e0c24457444d81be05e4168844c99af060416c8f8299332f4c66b81f119313e2606883f09f0f138c2ad483f8cd6135441f8f649f0b06040be882498ab31541fe8c449f0719f41a74f818cfa15625f4c37d17d13b160bc8ec48aaf19f42ab4f7f8cc219ac7bec5a50bf93dee2d285fe9ef304cc0bb4f7783aa3b8a08bc6670cc2192408b85a113453d9e330847b1adf118c1e4c50d07920e821d9c66f0a1e07ac7b3807502ed0eae1d58d6f07660ef41dc8d72807f00fc0dc4e6188be3982408c5210c7d0c4618783111175052606e81488eb31d646dd47e9830205e43f4480781ae0fd23f1c8070fc6204416b87dc8fc70b4c16a87e2900f23fc40382d90fb5379e6f3805c9eeb03ac0a74f739a4a34cc1bd8d1a9ee30c3c4e14d1f8482076a5f8c6670cc22fc25e0cd3b17820eec68f4f6780f23d9a7b7c67b06950aa607c82a89edb0c344574f6b875e3122761c57704a9219e7618866998f00f401d8cc69ed335546a0838116393d9e28781ea9343005412b486b90d626827b2c4d506dd3d8e0c4847a812f025c08180529ebf121c7af4ec39d86038c43b4f11860e0c6c18e88b282930c6c7888ec102913d7e244854c9ebb14341d24e178aee385a025c04b06e53d6e28781e69eb301e40bb4e25848238940b782be9eaf0e045714f5585b23cc2088c31f01be117408847498e921c6a2c7c0fb0b720b5c2c74f4d8b0a19226aecd5708e235727a5c58b08993d2606f88fa9e8f09246ed4f3f8c221cf438d4f35899a13ea788c17d06360d2a5f8c4670c95195624984990a990cbe0c0867b1e22116c18e832f0e2a19543b98bf09e67037418d811182f204441a54f3181be0604191845f0efa044638b871b0d661b04088444d81f216ec2264f2f85a623fa386c70d06613cae15f82bd02060712197c2d91dd216341974d4f81be0d7c62184711a9d3c762158a829e2b049c786c2410601057e0ca8199057904460af81109e13199c33086488a8f133427c45438a8e150a777c2490601369e339858b0bad35466a88da71a8d225619488949b3f138c1af8c46908f0e5c6cf458f81c2163c226483f884610840828372848b091415f481f89c6236a2e0c5c1107e211c071881e9dc331747868b689acb0d946b24ed3861a183c2c5863c884b0ef45ee4101884a04042104ecd81c222224dac58b0b1a214a4b6c59111fd19063398ee9063a1634320496b92d60b6416a883e92d7210c16b896a8f231e442eb444d889a175a454c085112d028e00a8011014522661208de29127041c161470391261c0c454489381ba037c4da470381c2230a2e0c5c11132224a2e0c0dd01be25b207ec3390b821c0c07e4ec381ba219a75ec241053910461f384109d6f19446f24eab88522a0a080c10107e93a861208e2502de0b0a74fc0df14d53a662dc84128f231dcc3c84d4f86be117406f8c4496a70e5c6a7484b90962d4a748c0c702113a3e2dd82d10bb13a2e06981768c83190438a4e819a022f0c5da83ad177139f6098812b07e9039607289ec9bb304546ec85d69ce7041c1604e6d8856180a6cccb511b1a0df46cc49ed899627b2734cdb917fa0eec6c04e558e9e1c526f6c0d107e936562fc8dec93bb2d24367cd8306fa36520adc5f909fd045e33386610d9d044e08b815b0225057e0af814490d721ac16b89dc9ca701340e34e4f907224a4166890a9c7f06047454cab99422e141d78caa990723dc41a80dd11090c16098830491e301440e2464f8be20b9a272c4c711e2193c2724b53968e320c5964b3996722d4c1bd8b3298d3311c5398c689c3b16ec07c898e9bdb17c425e472f8dbe1cbc6f64e0988e2191a703c3b5078537ce5818c9f06fa329246bc8d311a20d9446b4de586ca104a6f0c37f070235a244cc0e111310e3e1c780629bb7049c18047258e4a17626e0c39711b1327646788df061a23325e4cbc9075a2f125bfcb7f193a0ed45bd4b7f87760eb45bf4da7875e2f4a398c73101d1368e6c88da7075e302a51ac021070200ec4788a3500b534fe0c2814e9a6b236c293895c97df24b418a8910958b15a405d823e958724b41958882957b0bac4664a51817629423cbc8df10f60c8c467449d86ae1e5a1f5c4a707d5093624e824c8007011c001469f89561a7a1ccc533073100a61398028957705fc75b4ab98cfa39f255bc1831d01181619e860495670a4c78d4ab183ee)))) (q (q (ReplayFast.packedGroup 6 0x8ee2b482eb0475123e2e48602868b10ec1f743438922126412b8f2a8667044c167c1811d9d03160628984857f06047cb40038006282a133ce9102ed097e5c281ef174108f60cb8193040908e61008b76846b12b425384b11b8508ce68d8d2d07fe30aa105c491091213e20f2c497091e13e20e7c1971e9d073654188f118ed06ce19f80ff1d1606762e482be8183048c0a740bf96f2339465081f117c502f623883aa80d31a3c0db4025867a0d040348025039602fc102406994c63d8454d823d154d009605f8a4f067e0734060819d143601a401281e5147a06cc5368df904fe02f44b441b3806e0cfc13381cf036625a20f2c0bf149e286c0128069018206740e68037067a0cfc76a8a6d039e06cc4b4826904be2aac5598a7c8367063411a823303661f3c6f941cf867e0d044b0823312c506760ce8a6d151623940e6419d84b6073405f8a4f006e063419e833f06823cf40238a9d004a0d5c1058a3d050a16241468a7d1516159424c8aab03ca12cc0ce8a630d9a1b4c3b88239059e073c4b242cf861a0b3c2c9423984b60cfc4b7830d0b262924420420b867e096c46580bd867e0cf479e8a9d06ae02fc5278037008e009403480bd031a0d040ce86cd0d1606cc46341cd867a2334060ca8b017e293c0fe8aa6817f3f14536859713d600dc19e8333067e220453e82a31436238c10181cd15162a9c53189bb04ba2ac41a183450416082437386f7047208ec06080bf0ada15ac4c748e39f8a29b401b888114fa0a8c19e833f120624147e388ca91033f14536822b147a02ec78d825b05222aac2b488e3151605b40b98a1b029e04ec44088e585d6298c6d58aa691030cf444048e39f8a29b410181cd154e298c37a8a1a8b2f238c472859714d9239619e834111ca0d040e688e7118e3f1e1848a8a91c700dc19f834114fa3f1453682a311c5073610181cd15153f160238aa715160cf419f8f3d0d8e10dc54e8aab0d3e28f26d5c33d180a2a6c11ec3b5143506e662e8d8307fe36aa000c4c70546139c3b08dc70de206e4000823c9f8700cc6e74229816a08a22b3c0bd08020fb62b383ec9f831c0c41c41538252061c2328152886b114c21a4fbf8b8e10827dec5610c053eee1a085490ce13ee60c281549f6f13441b745ab8d0a1a042d54f6f8c7a3a5c7b74fb58262188c1804fb38f4a1c741a6414985a6052236bc6d713c90d2e760834a8c37186c30f84a09ba300246e84a89882a10e4544849907dd37561448dd49f63171c2fd4faf802203c27d6c4bf09f526162b7823c8a5318cc25585288ddf024c37744f1867e172433844dd80fa2612028c05109b913b627884ed094107262e385fc809301240e44fab99b2338c1bf8b089153021c4544fa98fe2016441644dd89ba0dca793c491091213f24b6c4b31e4d15e62c5896c8ae715f42bc86708ae315cc2b886709f4f12ec2d94fa186420d327cfc0eb01da026a6fac0931be91af635e8715068d3e762e285c309413e661a781630e2e1acc76d4abb83060b347678aba8157060c0554eff8b7217623d4c5c90856041c63b842305860b6c3d440ab9dfe02aa7cbc0fb0b7219ec1a787170d661d1c3c98a6b1df210042eb4e9981f63a6276dc17f1db51ad635a8f829f1b13bc7c64f93873e0f4a7c6c4f31bf93e2e32c855a9f0f12c43a88569140d3e161b78f651eff13643384f75890e06ba754cf0f1d5136ce1fb84031b653d9e31888de9e9f065410f4f4783063de274ece9d05853c0e0c1834c9d53274418389c89d4319e47c346ef8a6e3aa437782109d0f3bfc0544e798a623de2739c16b02e234fc7ba80ed1e0538f628883a09c2f169432646ef8e7a1bba704c67d1cf20d226f9cf4f033905860b083c29bd30c344404ccf9226221418589209967220c496831712211a7e011869e8fd305fc3f44c998516385a122c5cb0489323e29b8e8698f718747a34c778b9e39ca478c4dd11e131d62a5853f044d29e628181e8879b0f3453c4c7383fe31ca5bdcb7519312de65bc81ff03f231da5bccb9703e62dea5bacb7516f12e5628683a0960b32cc5828c0896eb08040fb81fd16e92de663a8b7903e62e5263ac1ff18e924d603c82f701a604ca499c4cd0a99155e0c0855686d70dac541444580f61114099400d816a003239fc40117b500362af800c88df0b3c484400d801a08841ee86551ebe19843358c7b07c23d8c4fd8f3508c63e4c080884b124223a441a892f110a24d449983351f0a024c2378611023a1cfa63dc6670cc211c432545578aae3e0a5f8c92112720b6441a48d99c7a3e0a3ddc2411c6919be7cf8928801b00343374781899a1b3e25c84fa8cdf0f84337878109fe1b3a3c0c6670cc216947048de88d9f089c3dd866f1efe0f842958bf10d9e3e5c3c08aff1f4e3e341c08c8f03e6333a3c0cf971f1611c43c0466f8cce19846e0866e91a707fc6f9466f87c213fc3378f8b044e3e5c05b854b08c611c47b38f9d18f6236c46e88d511b2234c1af84e3072e35c2337c6670cc219bc6e0c5a50c9119be1f08f99044e3e5c05b80b10a963e2c2388bf11ece118c33789cf1676370446946cf9f463e82337c52b0cd60b947508fa90d9e29e4007866e9f5325cc7d04fa795ce149408b4fa5889e192a08bc8cf10560b6446e400d8326003408b82269f2f085c11347bb8f761edc08b4e779922) (ReplayFast.packedGroup 6 0x149c4f34eef8b8e10b43014c8d991a2c0a1a5c17d06160d2c7244eeb9b5617fa76ccc85054631ba76ac63b06e53b4e343842b1f6115be249848b09f508fe2b7823e9d9f084c10242df89620b7a75dce4105853ab61c584fe9d4b12c41be82de8b63124c2d84e919d2206ba74bc01503d13a562f784b71d8e124c6814e91800e0712746c6e110b10b7e13582de871f02d41c74e89906a0b4c4904e7f89a613ea73cc26b1f0d39ae73588be9ce7001c7d7456d8a960d042b64e6b9eda22d2732cdc31f351ec600487b0829319dc23080850291169e2d3859f094139864788a828197032c14680f49c7315a425586330a1216643c186e10de2048270ec4b70bde16b26ffc6750a423c4a53ac5c70bfd280e29088d88c77013c53a44f389e613bc250458d810a37aa28ac6750b1a0b5431d8e97140504c609886231e19079e09886231e0e0fcc180407d80fa14540f34dfd811a060c0438e95072e194e05486531d5a1a82153c531054d04560b181149bf318646e0c67f1b8137ce0ee86d1094137b624b84d309a2014c00c4de58c2e19220b0c4550a620582523c66b0cc217f2397c72f007d06562698195096e179c6ee85710a261282275c28b1e320242274c4eb08fa13a226ac4d51efd286e1f38a468027004c50d461b8026186a060c0130181048e00981229b8b004c7394dc380263e326d5c0131f3936a60098f9e9b47004c74444ed802613b26bac0131d75150e00985429a5f004c77949a38026268a29dc0130a7517d600985f49983004c6fe49bf802626fa3d1c0131b89006600980188943004c250463988aa14c429086750c1a05843d18638996f0ed41dd8cc098db06640ca82db09292e1e0f981ff170d2dce5b981f918d92e4665b81f117212a6e0b986708c7f060c1a7449b8cee126a2adc6770c7d127e299855a8477099411d424d893e09322bec2db153502b626c80ac868b15f41a24cdb806206b204dc013040e073c04d498f86723872430c1791cc105260c08148865f0b5c197446d85a63cca07ec46d01f90c4633b8ed2849b172c12642f3860e0c4211ec197047a0bcc0c98b7a8f830ed466d47b5918e2ea2179c193032e1ed43e0830905e51f36043852510c11efe3418ea48f7b05a416147b58332065c3da8e350f7d1ed611e87b50326065c5bd47b58f9a08f40f68199032e0c8419587bd03461ed23dbc71b068d0bce10287b6847b08f43db42a78a4a3de2152c2f3054a0a9c4c747d5811a02aa3e9c1831f051f4644984308f7b1f443ea83150fa5073e0e787bc9a5b05d410f4d05830639e224dc30d1e05073e24d81cf002e0e941ad41cf8142152c0e74739872e1ce2681c56109f133b60cc81971c69339e2a2821e878b0d9439b8745078a19646f249f3882a27ca655c213044d17a62ee85e90ce1325620283ff1a5d317e33586610bf51ca62e284de869319dc3948348934b0c5c4d249fd8cfa27f2590cb2116320dfc6a24b2186fa0dec5904c2b88e2055a5fac4b106c1162629985891f012bfe33f8f7c939f2bfc4e7433b8e3e3a3419d4bf38702339a5f6c5c90581182e0d887708c13182c304875682bb047422b831f02b92e866d18bf31aea0ed45f24b7f86160d3255ac1811f052a165ef8bf507fa301a0b0c73d0e220e5c0b08e6486b702f41ac401386b602f40094a6d8d0e11ea22cc32308b1266633b80aa8f9738340e582048ab719f42ad414582fa04740a247c78c1a19dc31e47b383fe3252379c4b5150912562e482bc818b0a8c06286f30db600fa0d1c12705f9062e0c584af0a0e3bd40d1448d94da26621acceeb06b235b41da8bdc86b30eb42464013802602d41ac401380260d62246c3bb17d90d663d9848d092a0d643e38dcd10951dc612082bd057619943b847c78f661f1a3e4c6650cba17fa3e1c67f1ef51ece3e1835907261f2c33e83e107aa13843e485310ab61dfc353873d0f66060c04680a907862ad41da8d828f970d641c985610f9500fe265803e96f339346c28c5f07fe36b255fc6650c911ce6735873908d52ad604683af077639ac6ff8ef0956736a46bf83fd1b6d07be0f781fd19d92aae1fd83f715dd2a9e6c38b2f153b0dfc6b34a9b84820672545c57d07dd291e2dc82d91df2291c2eb4a7d96fe32aa536c3230f9d26663e78f111331298e2d386008c7f0c3431f490587760ebc55a42c985a60b244824a5d85ae23d2527c92b123a0c344af4a4985260b9a51ecc9f195a0ffc60940778aea0fd203ac07500ee145a512c66b0cc2180a50dc59d0b461282500c329138d0b8e2e385cf05c527ae62e84091b7526ee52e829682430bac09081d284c312d450040018ad20984000498591a21fbc02c882a9127173c449496f88721602454c8a9100525a6288843f074d25961e3805092c70c047b049618ae60fd2472c07707960e8a471c493091613da466c43f1c79231e1dd83bd1a0a11c4681489f8ac213fa440c575108310e41fa48119c72029a12cc25900491f3e44f8f11062222b220fc0a50459096655f83bb144906d62bd825882bb02240da40ad883e0dda053c0a702ba02b233cc6790e2e1c643c9877b1f16176235cc33901f21ae23b8c16f0601116633b811d08b206d2369c08d1cfd1a3e30e8eee8b6719d44084597890e124c2d945899bfe18422b6c0a10ad715cc6f644b380ea3d62156ced90559)) (q (ReplayFast.packedGroup 6 0x23dc16b883496cb2d9462783b5077630fa394c1bd0e5138e628683a0888f111c2b54c698a1a0e9a539cc6914e638e26f0c6550ae114362868de09cef14342888d3c87e310e41f84a5d9cee2974797c2d91e5d297652e892a9edb3db416e4fcf8c863c1a7b5c4f11ed53f36289850f0bd53f2e50983bb150d3f266e980bc996f32dc5c64e799cf224a2539cc6914e610146df4e9b8cae3a6a44bc89712ed3dbe7da84dc9eaf3d741d283a30c3e17aa7a7ce2316f1243e487892c9c5707647154d2f8b9234ba7a5c491091213ea783c6650cba17ea77ec4dd1f6a3d826d6c3f71b593b5e418830d1079270e19189c282db05b40a74e7989c624aa71ccd8f080e361a715c1bd094138760058e2a988305a40a74a1b8cf6286a132c2651c7120ae3398ed6818308f40604325864a20aa514c02b188118762048e7889af00cc51442498c3a0922056c2871c39013e02780ac831b06c426b4069831a01a276bc2d11e95288e0c08a229aeb06646ba4d2f82be34ba13cc27904f630c2127c12b049d35fe6bf8d85080e310a744c11b1dad35f61fd8f571af937a616c88829b630e841d184911b47003c0e24d7992962494659c2d9106d2cee74488f6962f19cc7b74b1382be368a4ecc2d713b121de16a82d310ed11be4a5846f1249093e11e824f0605092612482fe8fc31f840d74a01910a24ec1918920934b2c4c1dd8b1686032694180490f921e20f24d2ccb306460c2c48f4301912237a44414247848e0bf2127c1dd049e0c024c9c9a513250bce1798a0093930c2c4e4497992f22b7c1d68ae892f30eec1d78b3a92d736c47a78d7912fd2256451899b064626aa424c31d11bd02ce4b588491e5e25e2057c0b3015e05da415c82b112a25ea763c07b074539860be834e92e30c5c4b84d0f8ae23b1a3b4c30b0ed1232e07580ed0031225e4c08323112d20ae18e831b11350fce467882b059a232a182cf0707e60c1266ac1b10386135e01b84d6992f29ec4788efd06dd062e1aa818a98ff39844494c7d9632343c0868c3298e305bc03f89be84cf048c1334bcf860604ac2bd82fe80c333545e781f1192d000e001806081e3031c0784b9192be20f4496894d12a60afe16c82be96f7056423449c7847a004c32448bb972231c22d3c1930976169c0d5425f96f6097c0fa81fb18fd22ce5c08c7d179922b65c981f717650c564e388b3115a0c5445d4fc783ee2e5a7e2c3dd06dd31e66ab8c79195d3ec60fd8bc299f307f40ff8bb2979333e45e44faf9aae35041dd8bcc920f23dc49082c7120d3dee19e82f71ef52c165ba8b0499f30ed467c4fab9a8e2c8c1c08d5e973f08040fb8b9e93ff0dbc1b8848713fd332e665820103ea3342665cd1303f2332a585cadd161607e45864f9f8356372424480090749295e1d08a5707453e766898bb30776343a17dc33f020e173c0bb82fb0ce13e6e4498051150539de416883305aa20ea639ce771f3607e46394f9b96ee07cc5c948b386120c8445949c7863e0cac18989c69f2f014c0914f8f9f1e274418a89c29f1f0c8418489c8864b0c641928327117527062e3810880e701cc16682d913813e363ff805912713e2e2038b2e9f0f3ccc1614f7f8c4218742794cb5896212d47c78cb49efb19ac33085fe9ef705dc067857a860b188c1824d99801e36627acc5731c45012626b80489e6f3cdc12a4be985b6169c2fe4add9eb22b741c08be89edb19fc2784d4d9b9206ac0038d4c921f0b344874f6b89ae071a7accbd717c20dfc56d4f57880a25fa7a7c97f081236c25dccbc317720ec45df4d3998ce31241c08afa97f32f942e98be087ff0ffc2048bf89a4715cc628c0d11c452d9e5b18b7107fa2d9a627cf6b18a12d965b18b6f075a2d92623cc47080a101c6914c479a3a102469c4c3d880630b2578c409080e35fa577c4d506e50dee1bd8c4715f20df4627437b95de0e041bd8af095df2bbc1bf8c3c9e6717342e584a09bc3144433845eb8bbe17ac3384dc18812101c6c44d99802a042269ec5e50bee19c25f9c23d1982370259bcad7176a0df45db4a07940e03a2586cd991bc22cc41bd8b3696173eac5868bf316152c361bd837d16192c8604480870fd52c6e5908b1b1a793c665fe8f5717b900062e984a500012bfe6e0866515fd3c466e983589a9b121c0e347db8fb62f4268ac67f0c91309e332865d0bf91f9e61387e71169309e190831f117d2b0e561831f0642224258dcd4d07022c6a13fcd1504fe309a127c24f0941326e2b884a08fcf0cac4e847e1801615ea34dc03b098e1a6a13bc27719351f6e2e98bd48faf1f843f387db01c61f5a3f3c0df01c21f9a3f0c7e1101603743f640d982e205d406c4f0d8122094c07f8bea8a2f077428b4ce9819e04225f5cbed0582133c27b4b998a061d5a2bdc57b04a92df65be8b9917d607c46744b9983e607fc5cc4ef58aba3cd2223c44715353bce17d81e8994f0bec0f54c7d83fa31e60fd8bfe96fb2df465381f918f12e0e63e8b8303f232c26a5c12b003110f658e837d1a95106e341846308f50f3620d843b087a19c431d83cc9cbb026c10f49f3870a27ca70ac43d00ed319663b83f298b300c479d4c5589623972528c26b14a1310620487511c2a2fd24f3c01501e925fe4bf89e718b2100c62049e787ee0fe4625497f98aa3192293c52712fe14844c045278a4a) (q (ReplayFast.packedGroup 6 0x270e00481ae9337223c04287fe930f261c55c89e2932b052c7394993932a266c18588a28f9f267c4e2830f116d05ae0b8816b029d123673589c913860ba418b8e6a86c70d8c53242f393261f3c24682f2932712344c987ce83b70bf40b781da915f0c1c45740cf819e06d26d7c5bb0f1936b67b183e4829b10ac173414b829a052c0bb49e78012279a6d2c30d06911f4614287d105c9230e46188b70fda34144604d9b937e0b0a4d9c8a708ae26ca545c6171515318657b8d771cb60e04630813b180519e633c8ab49af715cc7134d77963e350c1c08d5a8e931d2474c4ab39dda25721fccdb307f1274622e845b112111262248ab287f335ec1fc8d8e939327244e84d6b9b7e361c1fe8dae96873ccc75d499d96862cac1fc8b3288931124201899c889336b46c24445825211220adc38b02b5035606a84449a7702140534d379bae00fa4cec3f91aed0ebe1d783bb1b49214647f885105b22672696ce1116620ef456d4b399672366c6b5837f1b1d2d9e03c8ef28e7f144c17c8e9703690ffe5b383ff0e7e2f92590c2250abe087a46bccc10c91076e0ed82fd02e237b2464c5c71cd910fe464856111ae10fc590842b085e34b41ed8471017a311c5534d2d885e1a247258b3b092a17242fe828b07b6346e7e482049643158421f88c907be2fc43c383db08e2346a46bc5611a5a2c8421f842b07b60de405e8dd3188e235a699c577092934b659088c9087e10bc1ed855f017a374c72582251a5a2fb268dc4d9154f2c3456e83bd07762a9a623c36f06e22c9e2488480964323242b083e316420de41ed87871996045c26c8e3291af2b74586837907c62c2c4c283bb11ae2c9a590c8c907be2fc244bcf6509b210ac3c347e78fce225a454cb211151232621f884988e210f2193c327119221244674c3d90021fd418687f2986310547b2483380b220ca44ac3bb165d010e021889495af311c6148c3d186126964d28ad698e3080444dc13b11352f0e0ba8c70865723241958900864f0c9c496831912012efe0868afc887b10f45df83b9077634da5dfcbc3076e2efa688ce3b1bca38f25d9cee313ee38f25bdcc87178a351c1de8d42962b00cc6ea44df8cca137a193c327064223d2195c32b10f9289600789688cdb088c478443f977a10fc34285610c06171c5128e1b09e219b41ef83db1c963e14425443f8ac22ef41ef878717e2212c1ed84d8887b348468e83bd17690dd676b883285c312540ef42c98ae60fba11cc43d1a81077e16482e080df3224037823906ea077c117843f0d0e123c70d860307ba0fcc2e38f851ee6234221fc37500de077c08b8d1a84730dd41ef83e303be261411c848f07e62c5211cc1df07c60f7c11c437586ea1a1c03785611e9608bc69983dd1ec60d643438c891ba60e941d08595001e10fc7b548d391b6148446f437580de227a11cc985022e2c520efcbb30d0e2dec30185c70b8a1804247806f04723cec76485a70516001c2cd822506ea077c69d8f8f1c96344211cc8d317661a1c5bd86030b8e1714247806f047208bc7e28d3a91a72ecc3438b7b0c06171c2e2848f00de0f6c1b788d30473392c11c4b7b844a081c0e7806f17661a1c3d980f31b9e3f0c25c859b00123bd42b0822f1e9613ec0c48f631b56134c2ca81e91cae2dea469cb0d11a62b7269dcb0d1a762b725d9cbb307ba0f845de878709b20f8c573852517e23a2c58644d980a21362745cbb307c60f8427f4bb3976608bc34483db1df611947454bb3845e2ecc1ed8e9c9d5338f41ac4e9d8f7e3a2e3d98a5706b12ece1178bb307be2b0c7b48bf11f3938ce0438adc983b30745b081f91871352e4848925058e23ea699cf7d096e3cd268dcb151a66346c1c088d094f7111c0bb44d998ee0dbc53d84d90581022604480870fc933e62a58cf89a7708047b44ceb9e8a0d62669cd3b19a633ac0fa8d5699a708040fc8cd29a772e745ff81f7179933e6050821e99971f643ff82d90fe93196109822494733ccc15e48ad894e12b469d482f89e6143c2898ddc8f87319479e42f7999622b45e14239847228e47d88c9082670bdc099459b8f8619fc2d28abe8b2b08bc11280b1043d08e651c8cf9047111fe2cd847f0b290b26164882e9a4b085c7ad43439ce200441a14d1f962a34941be8d1a99130d041124c3f987e24e213fc27f1911344e0678256976715841174a39976632240ff8d12917f149469a4041808237dc037c3e11d51010605a804080bf347c6a582fc808722fc4e88329116901067458203006238cc02f8043008201bc17282e705063a74116822787be018a037ce8b0062017c0208e3300c6080c51c806f071e317c10f83df0459089611283e3044d3a2e05a80631d163aa61ef822e9d1702d4031838d07aa37be1ac8dd30409316e1d2835898a717246f74c439886314c1fb8c5a97f735fc5fd89ea9bdf268c7454c79927624841868912917f0c7418d88be91673c3c75489aa8f6731e43d988b296eb026c673402f805e05340a58dee8f6708043d9425f96ea097a745c7290be9396e0a08bdf027e2d8a0a0c14102763112620c16f188129be12b865514dd35f60158e5a819f033c745497f818e03d2336c66d0cc6180a4b5c96b12fe101c6be448f8d0e123a7e8c2e705ba1a1c68bc5c90bf520be41782c71065313e33686630bf92ee668b8bb8987f) (ReplayFast.packedGroup 6 0x5cc0b3450f8a1e24ca123ca4b1441027604e8f92825704ac12342f1858a225a152c2f105490d0e1a1872a8e7f0cfc6294657896e1cfa235c33d179d111e3408d1082cf059c2234123847a048a1e1c23d11ad0d9e69b83668287023408e839702861aec39b874d0786195c23547dd82f205ec0be87dc86530ca4496890106362242625c20318c92dc66258c6b07762dc2676c03d1ea23cb2668cd89169a0df46cb40ef81de0bf2666ce41041628e2660cde9111d2c86590822e8db31b643d040ef867a059c0b8812701dd32d60c4843b1ec5027e04f8f229957113c3e389549267085c499426789621662078c26701e1210e0bc817d1085037606e8ecd10f9037606e8f488b67116c2d9430986123272653c6331561328e2b08c9b897239fa259cd990965325e2d2889b15fd31562048c54990313fc721843e98770e140284965870a259255ccab91ce12ec62688dcc849b064c0d381a503ae09347154391816a0e425d7cbb1118e34324f4c43909b90e2625c84d1071227a2194cbaf06520c8c47a4baf90fa0c744414ab195620bac520c6e70e1e0cc24eccbaf0c3a2dba4b0cc69002a25820cfc89d1482067a408c8110fa521de41b8c3b10ee276261dc8ff05b2267a5c9ccd117260eec6664c0f8f0e10f25ffcbf1177900be0178a0d04b12afe32f8abe913708f444d416d82e605b25fec2eb1535272608089c88daf00ec36b45b18b6212ec64d49fb8c9a192c2d884bb1981119e5fe89fb08f21a0c233864b0c2a34ac0aa4273847a09ca5fec0bd13f5078e0f481e30922143c1a085f4964b136431749058a622412276c4ed1e0d2b16711844894c710bc6078a631b55288662c806e938313c44e0443b887615aa503c3970d421cdc7104a03872e38824d4c5690176281a3c6c1810b720b643c649938cea148477849878a62280a33cc2d90cf125e60bf80590cf60b647cc80aa8f5b02343d683c50d412416046817f05b2335c478c8d90e361a9c39e8e07015118fe79f863e91a73dd40e248bf870e26f2457c15f057a15dc250489b9b8634523f3c50903a50b861708a5c8eef2f943198bc483e72d6c5b781f316ad08de4828237144110966da8777084a360a3bbc3b9076e2ffa068c0d111011d3e2328efa8daf007c6f344df8ac23ab2135c26b15890ece412846110e5050e0bd808502850ad645f88d285670f8c40f897881ab1d3c3bb405380a6055c69f83dd08e20eca029c3dd00a6193464081ef08e23aa2029c05305ca0f841ee83e301aa0a0c15982b5112627fc56e837b161a2ce461d8b1a856b32ac0288b0b15ba0dec5868b3911362c6a159c7e70a4e2f4c099cd470772357206ac05305ca0f841ee83e3053a090402f83011ed2261c7d584711a6a35dc2928f6680a70f841108133050602dc0588203034e0694172823d07ba23c402982b318fe041c317817701aa02f2159c2e507ba23c415a817708620acc32683b388820d6215ac2e507ba23c411e82b508620acc006868309bd0ace1f1884b091a356436b413385ca088414e8ebd040a090c15882b3016202dc7b083b302ee01e409984770f7e11cc4c988af1ed123c64788c96930f2c946a483811ac11d7602d8e1f0eb925e66dc897917f925ee4b5847116f125c64b8897a917b0eec59146d7939a1b5c4c388bc92e726ac29089a88fcf25cc3f38c938c323206341864897930d7c6c04993891a2f224bcc3b51b3922be32683008493264c124831b115d15ee4bc857a95370a8c481407980f22a6c2898ca698e30dc41b780071ee9017e442892f126e24847d1805f11a131b665a8ca2985b3d7c79a489b8c66226a45acd1d192a30b203dc07b074916c624385b089470eec6c5432b874a02f211ac2350656363c2558d8c8657128c2528d9084933dc445a40c981920922192c325065530ee3198c70888311047634bc99792354234ac4b10d29300e61d8be118120edc6014c3b987636341dc8dbc98770ef41dd8d86826701e40994c178bc613fa124c2490941207e46e881f11a106fe49b85211275017e0be82a680a70bf40b8816f0192069c02f81bf00a5247e3fe852110010c261848321123d2d3e7e38be289bf192426f88d696532d541db8b4e8af72cc459483b515b50946128857a918b231441143fb87f63462608c1750489004e0098dab1f7526ee2cf84f29143228447f43f987f235aa14fc9bb053d303e343842f0c05036610f80d91cb92fa62178f04976723cc480830d11e92e0e0b5807e8a2b31b428a4271990209c2532c23d14c9271e6e98bb28e53152439448c985b634ba132c1f704c9056e2b0815a8fc31a1c46443378cee3e82152c33705491cfe2bb8f0c8a5f05ec73a452d9e4a1f8228ac5c917d109fe18e851484fb33b46f942798cfe271a13bc52d0a5e1b2a129cd2504a501860308b828247048c0aa4275830e0302129c73f0ce1034e12a825301a6364a0f7c6831bc901860f7806084e733cc6948f9702a909c613a827304e209dc608427184e209bc60b427584fe09e4649827d181d09ce139826d04ea30ea4cec99d1c2529ee56d8ae107fa2baa077c03301dd228645082d91041049632b8e0880ff049403f44198b1a1c6a0dfc24900be06fc25044178832105c53d4da98b7603e46ec4251867a094264bc893192d2ae60038df094cb36a40b5426781da099a4e4c3ef16f1))))) (q (q (q (ReplayFast.packedGroup 6 0x7405d813b04021a7c0118ab10c3a101c66e8ce10f8215a40c8843900da0dfc033840d07e20fbc00a8499074d019e262835319da3cb4033872d17320e9a036c41500d901a6148823500d203f2085c76b0a5101a612d801b013e00e41008633027e04ec35c82e90c3a15a4106801d0176064414182030e9a312c52c8207196e00ec2638a710f721b6c034875700ce29e207ec039013e18cc1488235027e15a400d820d03220a3c12d82c501fa101c20483ff17be27a45ec83550a0e042c36486cb0df61e0c528859305423d02085c4c5098e2f5c4f98b8c81fb18cc2b4801d017606444d481730b32147472d810b0f061e1450e8a190de21db4528826b05da0c4c07e8bdb13d22f641aa85070a521b2c2a982770986131c4ba40fd8e8215a40c8835707da3ca421984dd17b2141c29486cb0aa609dc26380fc813f0a4404f8c0b1b220ee43ac41339ede3012057c1f704022e8a04fc291013e11c405783b7077a2f92057c4a3180d027e1488d85052236ec14883bb180100e601c82911ac635241dd8bd4807302bc01c809f07760a441478d4108e219342608d42815f006c01c809f077604f46a184711a81027e099803997a6096c00d813f015e083404f82ad01be05e450b8bc5178e0df401c417987122f3204fc0af095604fc00d820d003a0a44147825b013e05e416f409f817617442fc8d59013e039a16fcbc51d4a2f1a057c01b015e10245e240af827e006c106804104b62f141db80af1ed211c46bb40af876e00e45498471152100e62558569003a02bc62a88070c56189c39080390e450ab61568509178a12ac09f8569003608340c8825b06a210241db875114521aac357837907021b2c3c484bf1e46174475c8d5508e2356a156c13f0ad2006c106801d04b60b145e284091452397c1be8339075a0ab45308a8f1e8a2a32156c4ab0ad200740c88351081218743a88a291cbe18ac31386ab0d5a1abc1c0851b0de212143c4826b0b7e3c8c39285d909921e3c37f87050559083617a820d00822c641dd8ad880a70f8c27f8052841b0bd400d813f00820a4416f820d04b612ac319839b081209940118ad2873715a405d8b0905d61bd456d42df85ea006c09f804105220a3c16f864d073618cc57b861d165e13060ab863087372ca459942df85ea0104148820d05ea04fc0208291051e096c2b484ab0c660e6c3c1859905be2bca1cdc2f50082006c3a0839b15b61a7c16f8b2a87370eec1d68adf09ba27a4219856715c10bd609f804100360a445aa8b2316620e6c58782f50c3a1d4431a86ab169a1d042bd84dd13d210cc2b38b4087370a440208b5500362cc4204813f1646096c0a08ae885eb04ec57442df93d215ea015c02b081202ba106caeb07762cca011c023027626a20bcc4b909a20e1c27e413f850604fc0bc84711a1105e6141813f08e2231c5d5413f850604fc67f8cfd076e33ea09fc28305222ebc09f86350c66342a09fc28300360a445d7828f02f2342c683813f077227620bcc179076e1ed20bcc8c71759023e0fb839a80db0fc400a8a88807328a416f81790de209ac08d8a510ad202ec0c8840900560d4404782f50a121b2c01c85250982263a01cc03900da1a2a047c5bb067203e405d819100560d44384870b0e0e1c043c981650ebe28dc747808f09821544282820d0a711ae6386826a8d371bc413546318c62224234acab3127517de2b48e5e88ff1dbc23f4345868a2de21fec22d07fa087a292c6b90f323a3a1fec203045d0dfe6b48cd9194e2f5a0edcd7f15e210146db41418276008c05d856905d627bc074412b8256076a057c69517e901f61bf803d0eb9006e148828f16e201f41418c250ad2006c0208afb0282319c61c85d104b6312469c80b90f5e02bc63183fd0bca17dc62b8a4516ca08ee21c83c912c102e62528524803701f41478b6f051e02e40a0807d1a72312457d801b05222dc46338283184a30e417282a104761c845fa83b913d611c4631423b8de2371c3d0823b1836312c61045258c6a100c28e40b9941a02e20a0c15b017301f41478c5c815f27ac3d7407d80fa0eec147807d076e2dac2388b6880fb0a3c5b1828f00fa0a445b880af0c6611c40ab864d0282224203ec6e10d361494057807d05220a3c5b8828304b602e43a6c4dd1f6a080c60240b9804a18cc60f83bd15620bac1328c45026a1bd472680b9087221041e484690d0615ca370c28f0506308a34dc291051e2dc41418569118e2d72292c28f16c9048637086f10ad20482272cfad0d9502be1478c33051e0fd203ec28f00fa02bc61b815b186902be147807d05222dc43a680af00822bb21fac3bb16c102be6258c19186612ac34d808716c101f6147820116c60804148828f16e20a0c03e856916b901f6147820105062d743a68c4b03da0a441478b71040212ac05783f5070214945ac84e5040e01f45b2451d8b3239443cd43f5851e08045b6815b16d102be10081ed051e02bc1fa8a97159d0fd6147804115f102be3a68c4b03da0a441478b710c660804141825b03262b3c5ac803119b6131c244848b015e07a605a87b0815f07b464481e91f6a14741ff8e7d07de0fd43d180af1c3914760c88351095616643c1851d0d951d36147874c8d3700841c085250d351d3660e81f704022d6a395c3e311b50846299821082e702ec2b48a0882cf) (ReplayFast.packedGroup 6 0x23aa153c925106e06041f1894911aa0d0438c877b054e25341f1894907ba148c298893c854f20dc0c083e31292119c444831f054e0d461ee893c86830cdc552894d08ce2222163c34110be0b1c429434185a60b344c6433f82ee185c13b433d8cea3bda187c30f1d110ce6110806e84770f5449e41ff8ac217bc27f41f983e607e40ff8c0c82d3134c7c38893147205a423d85f908610006000823a80a700040294039800200e218bc00119690c56000897e81e300040784313800212ca17ac0010b610bb6000843a81a3000406842e98002305a129c00104a50b7e0008416859f00046bd42c9800226520a5c0010295033e00080ce855b000416442a380023d6214ec0011a250a6e0008c688533000473b429180023f32147c00118a10a0e0008a6e84f700042864277800238e2138c0011bc109ae0008f5684d300047b54267800215aa132c00115dd0126000804884c300042f54259800234f211bc001079908ae0008ed4841b000431d419580020652100c00109a907ee00085e8836b00040da41f580023e220edc0010ae106860008f8483370004540412f800204ba0cbc0010f29064600085e2831700042fa417980023772063c001018d05de000867082e700040bb416d8002348a0adc001032e20ba0a0c97d0dde259a09fce23027b000432a8572827714c470583c50e761dd43a38eb70ab104e60bf8e9281fb0c5407e4121830614c404688f10fa5042e4fb87bf153203f643d876912e103a628089f911cd039e73c892081af16842d484a081730f1c62340af853a006c14d409f803638c2039cc3307ea30e2036c0011a1d01ae05d83ea80d302bc67881f5181501560bf86b51db5011e22b87388077131c36c4037906e2074071882c804b0b3c53540038fba1fa44624001991200040018025067a0d0402386c7006e00ec78d4037840601541018fcb07762a545338a7705d600dc19e833f1535015601b833d067e28545088a0f17fa284a023c055040900060f68003004a00dc000804700d6282c016806880d7198c3348649067a080c50a8a11145e28cc79c8a0e80d328545168a11145e28cc102827b098e15a40e5818b0a150006012833d0682000402acf61046d0006001802500020eec0208c4f1ea62a1a000c02500060eec10286630cd2192401b833d15962b345028a9507020c040b6843714ee00041158fca8007009402a8069000609642b08f2107161b3c2688a5f07760cfc5438aaf06fa392a001c00300d2293419f81df00da01a401b81b100e601ac1c5825880d715bc03586ea80e70f8c21f84f500c501b600180691ea6293202ac003067e282c50a80471422015400d82dc80ab32241018a0f05d600dc19e833f1536284a001c037067a0cfc0cd8055000628cc50a8047142209a40348a1305320a8c3aa898b13120c34233899080d717b412c40559e42015452f802480ab0154034c15b04b10156012803700aa12d40d8833f087e01a4036806b096e2a1c12c85ed071613dc2688aaf06fa01cc36b406d83f62a52035c025006e066c19f833d04e206c402a843f005a01ac13083b906f2096447d86eb0aca238c2e8896d08e22b22035c19b067e0cf413880370362015421f8025096a0d041af841f034101a61dd802480732a04301402b8cfa3982011c01b01e5007606b88808037006c011803b02b6360a00dc023007612e404f80390036083400e813f0082096c258840900d200ac1f1806b02e601643fc406b808200ec25c802304b6006c09f820d003a00e404f806900560f8c20480bb00d61be4357875101ce0c8c02c87f480d700e404f8041007612e4011825b003604fc106801d00d20de420484b1017609ac18b80e90d5e1e2479185d109fa13440ad89dc80d31024258862880570de427d84ff09a217e44ee4023807612e409f809f0ad200e40c8801b04b612ac31980230a9e01a43c1806b06a200ac1bc851909c901a612d813f0072027c01d80230a9e12ac31985690b32164c2e88ead013e006c204825b027e00e4148828f00d1008e04f8039027e096c01181f70a120484085402384b6006c09f820d013e12ac01c8633007615a403584090056099c011837d0f061bc452882a100da17e4172406d973a33ac5f3406b8076096c1478291003604fc01c809f02b601a6255806917b9019e1f18838807704fc04f85690072006c106801d01760644020829104b608d4033806d027602e46c6806b028203a467286ab0d1a00ec6b48353007a131444e87310d960efc1ce8dd31ae501ae033825b0036010409f820d0072027c14882350172360c2388dc08077006c01c813b013e083400e813f0176064412d81410bee03a467282a10d5a3d1442e8d73198a0d54035803b0d2502e6036813b017610246be8141161a0e041d78f4519dd01b62b4801d017630245f18409070202e46be836100da04e4390862d0d861a6a033c291046a04fc04f85690072010400d828f04b618cc03380691e3200ac5ee40698c6604ec100802315620ed430e81db16f235b44f48cde80cf00e404f8633052208d409f804100360a3c12d806700d204ec100802315620ed430e8e4714e6338c4f48d7080d318cc2b48be100560edc30e847118c1019e01c809f0c660a4411a813f0ad2083400d825b00d2019c0368b9704ca101c2388bde80db0e0401540678c66)) (q (ReplayFast.packedGroup 6 0xac1f0802b0106256c3ff87bf12ae029c35d873714060f544a040a788ce223c053892b0f7e255c08e894b06162474757844f13363b1441d40a79256119c447817d0056020c4ad867d069a1c6c1f087ff0b1a11744a5402b9256020c4ad867d0642119c447817d00560d3438d86c1014e252c227846312ae051406f883a814f00ac1908467111e24e44a5845d06be350a015c32108ce223c495830b123a3abc1908467111e113c231894b12ae0474015899b1076029c35f8ec48057252c1908467111e24ac185891d063623fc18f88dd02fa020c4ad867d0442141c41d88ef0056037c2998713023200947008163041d0c8649c808312b624ac4af850510760cdc1908a4f11ba148419d846512ae126c3ff822111de0f742c489408677049c41d80831272256c4958fb909361ffa19bc92b0106072e41d818112be256c0e582a98a4204d20e5c95f08b6252a0b2c52108b604d674d8f78814f1ffc7c68d3a810724ac041888f08ce257c05388ef07c61ffc09a831d11fe293c045883b07be0f6c7c68941133214dc16287870c160cea09ac3e30ffe022c233895f0cee20ec0c1834d0e361a9c1ef81391271029e041888f08ce257c41d892b07c61ffc0c1822311ba021c19b871b0d4e0f7c7c680a68107020c46e822302ca257c1f18135133624ac19186770ffe2adc47741659256020c46e83db12820f8c3ff81351336088c4778aad0d421cdc30887bf12ad020e495894b08ba0f8c0b2895f0ffe020c1ed89408107020c18f8dfd0942294c4ab8395123a118c731416587c61ffc0c183370e36020c18f84611bd5046611088ef0e2e1c0438d850712560cd441d81cb1b2638d43dd81190462243415480f902c9141e1628a5d0f0e389413ec7bb0b9a172c13e45059076223c495895f12b60c8c0c084610a423a6c73d449b88ce19f4052806300b22aec48684fd058a3cbc282822f09361dc426f81b111de14cc19d449b88ce05fc48e8a4f09362c7438b84710d66043c06d81568a0b05fc0b180fb0272254435288990e32293c72244fd80b226640b1805489ef20e43fe8059126d13d67d488f683e723ac04581f31e25139654f83231d82218226fc12704821e72106c3c70882233423a8473041a099219ec5210679136e4358f2f10ae0b5443c44d589ba0812266c471154d10b641482d311710cb62438491037a28e2129c2531221004e2d18012804f009c1968dcb16010dde2a0853d0a7e368c7ae437386e610b41bb44c98b922c4a261c6771f661f1a104c6730f2218f20b2c20902c9130600d87aa853f0a7c2d744bf97da077a259c065109a0782059c0650b8202cc0f0424d83760932258c4af1a410fee45a8c9507f512ae0d28fa6877b0f541de44a183060234329857e88ff380c0c3814e80eb1d4c76383a3172a01d40b941f98e06019403941f38d5204e20cdce0f0335034e2f985e101a507c60fc81f3182a07c4610440d881a3ad20a8c8cb02a1108e4018223100910867b682e6882b2b0c3cb430986122fbc64e4325907a148441c41058846108408288be846f2a0c6ef82370b0231fc2b68f9a84ab2e1c45d41e1985e30a41dd8b5e825b176c13d8414804f009c010802d15a1038e12a80e3104903f607e8325025a1a3c25081e11d4d112e16b89d4882320f416c892c875303ec208432b8c8619140bb430381f605fc02c87ac855f07541174291984e13c2071c0df01c6213a12ac0df01c2228a129c831059a240a05bc3dd04aa227c12983e30cce19842b780b1016e19ac148847108560a3c225827707550a46330866b0e9e09dc1ac425387c6199c3308253074e227c2a282070a56138414882af10f6210c1818f7d058a27f4467430387c615bc44f80b1016e10ac1a0828f12f6374419542af87c6133428786cf04bd0a461f184cd0a1e1b3c12f872a84ab0f8c1108c2c84a70f8c61641019f7e15d408040dd91ee24ec18e8920806f037401b424b8c6611fc2944201837623220f1c5c919a906662af817681a705dc30d829a812f0a1c17382870aee168c2ef80d3012e066400581af0409066614380970aee168c2ef85f10cfe06640488619060627dc0bb812d0a860ea41ac4097850e15dc2d185df01a60b74157822108ce019433f80410332080c14884a1006a078c04886191aea080404b41e3802a092c0f540d38cfe066406982af044a10ec04c84f1043e18644d081e281a70954069801504a508a6114806e89472cbc5558b2a893320a441182d510410e9e25b819b09f507160c681c4838f0e9c1ac41b5856e136c0e380110369121611e853a8877081c0e789a2875f0a6c1d542a5875e0a9221bc3af0d8905961d7816488670ebc34b441f875e196a036c17900d9105e6138268880b2cb45a2840515e9105625b81db09410fd625b84d10dd10fc62f684de81a310e447280d087db17b464043eb8c5e30ec6ef43cd833613f214ac295006611d418a43c5896e2ec21dec8cd08e605da1d7c3bd075e28741d78a31076e28aa1dec3af08e2289a1d7c3bd075e0eec55043bd88e20ef41d783bb15450ef61de83af95522b0423883b9158d00be0178e2c873b10ac3438a74873711c4668438b99160eec648436f86fa0dbc0d081271c1d0e260c18e8686ff0644793437d841a0dc21b0c71d1e0504ee07d813a86ab08344de4353872a398a1a0c2a70442) (q (ReplayFast.packedGroup 6 0x5fc4a481f31055032641c894900ce003449480c91236139408e895514fe08b2064c067107225240fb892880cf24a44ae8467111a20e403388fd063607e2033c95d00ce1694233888d129200340f7895508a603241ce894f07ce325c0c284f700c60fbc59e80df88e22cfa064c95d08ce22344a480670b4a07bc4aa8453058a24a441c894912ba119c44680df001a1ff40bf8c93123619bc35e8e4880cf24a441c894912ba119c44680df001a1ff40158ae70cf603241728333057e019c27b894f06d61efc49f814312a903265738bbd00cf20e4006894912522574233888d15ce00ac33d80df06660afc27b80258852253a006c9291292019c012802b001a119c4ae80c9065e23f2064c0c912160094015800d08ce25742c5818900ce08f4088891b1e2a049c120865d0cce188c17e89551436253c6e282fa82230094015800d08ce25742c5806715ce0604307830d00aa2c5a064c02500560034233895d0b16019c57381811b5d00360338025005619ec573888d0192037c3418055022211b41a588db11fa246c006861902ee09f44858f4d089900960a683e1004a10ac0e441f7823613920e4c94f129224dc1ee8471127e0d9402a835f1a3a393c26c8d66829b1a1c4a483e1004a06247b183dd126e24fc1af8bbd1c9e08dc26c8d65129d00961f081c9129e171c033868707ba10ac0a682db121603e44a48025001a0cfc1ac4025858a257433b8f3106b20094446827703e7036c0a9414d85ba0624343814d046e11ea0e4c2c500ce03ec0e481f30e2e1d2c35981f714d63a0c48582db11fa03844a441f783ee0f8449b41f786ca0f7449f41c980ce03ec0f987430e9606041a786510cee25741f08467126e2524446805506be037c1d4840b039225520f9c06703021c7435b834f0cee257423389491d3e22320e8c1810e921e2a0c2c48b09262fca0a8c5c30b0504ee2898b6681eb03d47a741298c1e3692053c2d11b5102860bd8085067901560e8846703a2113c09d81f702a2116c496883d100204a40c3823d030a24ec031835f00b23c2c4bc802b08ee10ac4a980a701f60f6c4ae822d00aa152c050890f05a604c40b9890109461114081839f119506160c383df12ba06142178a6c830b24b4015841107aa06120a8c1f703a204ec2278837124a1fe40a8802b1af225e449883df1292048411d4151929a061c536842f126210ac4a28687124a19dc3fc8837025208f41818abb127a24241ed89490a4213f40f982d30a96028447d813102e61114081839f02a107de0fb894d08a225620fbc45b08aa251a0c2c121128504ee1f181f70276061422d8949106e24946bc8181130e0d420c2c3e307c21a5209dc1f709c2113c0e8818507c229b409d8a0d0856253449d83dd08a22564094837d154d07de22781d1030a0f8c0fb802b07c229b421583dd027625344ae892d1276254c4a1867d06be0d9429883830e661cd439b877907820ec42aa413b83a2061422783dd14da10ac1f083e308b60d044a488371262251449e8521027507de1f185d103ee116c1a08949106e24946bc85330a42155a0fbc3e312ba20f433c892c83a306f44e8888908c2253209dc093027506f60de845708ba1efc4a341c98b0a07ba0dec88908a21efc44541a3953e39547334197832e1864302853d04f104363c382e5177903261f18067125222347aa895c817712fc52e408f84162d0a035cd2d15ca22545a640698c7a0d843d2400b8036096c21f8c65011e01a425d8f3b05163814005806b017601de103822480d7319471a806b172e2f145d48b4f157901ae63287bf094e0e0412d807700d603245b78bbf17ed03262538381021a0322035cba700e638dc035410d84b607dc18f8bbf173503261ef88d080d3023c340801b087e319412d84e10a9e2bfc3268e3b1bca0324309810d0056174c5fc8069070223445d083d71199043656d8ae915d62b4c2e9850903ee092c53d840906ba2b3a064c4e10fb600aa047c01b087e319412d8225040e023c25d8f3b0516381400580bb019201cc5e2810d09c20e042538afd17963d0c1b485750b563bbc6f18e4a81930c2406481a3037a2b0c1f940bb95b62ba456c8ad315aa2b3c28481f705d602ec1db83ad03a22b9456f86e711021bdc11f8ae0811f006c112843f04321504632825b09c2153c19685d3011e2b6c5748ad915a618cc28481f70496260c53d84090d0a07241678ace811f174c2708235087e153c01586850bfa072461384f10b8a105c729885d15ba13a43b387650e4e1db41518be3172e2f143bb808e854700443cd840305460b3c1648a84865b2f945758bd500d20e0446788df11a20c241918ba107ae271c43d42a385460ffa190c581015d0c7e5b781fd03ee2d5c5ad8cdb0036312c21f431986360c6443d40138cfe004a18ac6210a2d06d632f81b48073171401c420f8cba083a0b3c17102cd0bd624b832c85db0f8405b42e18aba143a078c0f106290b7e0c989fa83cb079466642a783260bd2126c9c102ed033e7bd80ce8287115c0a1420f8cce0bb20e5c2c505c1058e00d824c819308f4064413185be05b208cc96b054d029e40089430606254a041cdff0eea38043e5402b805624ac04180a7039500ae04180a7005624ac41d818112b6257c290867d149e0c7447f83d51282261c77887870efe04c40b08956814f) (ReplayFast.packedGroup 6 0x44c725890f13ba1484006409d8bce023c1f8819b0b4a03ea031c5e7096e018c27d83a70c32165c2f38063074e00c41f8809d05f23bf41ac409d896e018c27d8031045a02d404e80d90256069410240d9896e018c2f38ef5006200d404e80d90409018e11e8031045a00d404e84b709de3dfc127817900c615dc761815b05160812031c2ff07b20b8201ac031013a176c2f3808f02be00d42778f2b0aee056c2798063045a0f640808ed102de2fb455c820482030a0c1a180ff0581027604783f10451018e01885db011e00d42778f2b051615dc0ad8205044900d604785e7096e37dc77a8e7f09f60e9c7a5856f092a1344031828b0b4a09041468625006a132404e83f11b5a02ee466835880c7023c25b8e7f09f612542f383a70cae18642cb40318bb6023c1f884b7006202ec0318df71cfe01bc19c8495058205d41fe821f03ae0754589875b006902ee21d821b1a65018e018838f09de018c04783f100de02ec10381cf096e15dc0ad84f30876081418a84ea8177023c1f8806f09de018c25b85db040e073c08785e7057a067410d81951786076c255820480c7081c0e785db0bce023c25b812d04f6086c4574031871e0fc4047803100de018c10d81950409018e0188063042a0fc4047820500dd018e04783f100c602ec07dc1df177902ee10381cf0b3e26ec0ad8ce680c7023c1f88df7096e0ce473f806300ae0f92031c08f07e237dc25b84fb09a239fc2f380bb0cae16940cd810100c6392a05dc08f1bee12dc73f80fb096e13ec26885e707e2392c0e585a50336018e11c874f060100c62f3808f07e212dc70282470406088401880630f0239fc27d83fd09a205c40ba816b01b20bf40808e4b0176169418082388203023c07d40d9851614b2031c3f1048e080c702808f0266018c0ba821d177a081c0e784ef096e05e430d85e703b6176c1f88247011e02ec14581a501b20fbc1c381008267081c0e784ef0bce086c09683f106b1044e04783f11779018e10381cf011e0fc425b821f19ce10ec4dd857703962ef2018c207039e018c51d8f17006238745ba89ba82230a342d6410f8b3a10ec0c540978b1a1eda047c5ef020a07fc1f8808f07b237bc04785ef096e0f8c2a38e41012e0fc42ca813306b1023e2b08e9505260a1c11e85ef096e390427c8547099e0104172822d045e023c0ba821f03ae00d46cd410580360b9a056c3fb03c1025e04b80ac81f72ef425b83ec81b712d425840cd958a11240668bfa8193324c25c8489019239c400781eb0409032625c8ece818710bc73240a79efe386a040c1d11cde00f4040409392621584006892501620d04270849f0efe1cf449e80b70682029c0498e0b1289029e34385c70856041418b8176810319dc19a8eff1d321e342dc84a507d213142c387610d221a3436586090ec614d420f40718cce0f44240826480d329cc59c837b0812101c54e8b391f160dea033c0650fae078202bc2af19f1001633e8067059a015c38c8f0301f6060c19a808b086e0bbc0024057811619f435286ed0ef604e438f82111e26127c28f803a800b019c169806900ae1d14351800480af019c33e86b30e8e001435286a70e321dfc0538f02800b0cd40c1808b01f60b4c034843300e238041088737031e0b3433e85330f9a04e4556871f0102015c0648edd0dbe1b7437281d31c32120c710800506ce030c20740c98b7a132c20940a7866a060c04580fb00ce0b4c034843300e2380410882cd0cfa14cc3e68f131bfe127c3f386e70dc61c3c36d83310f4204dc0874069830614cc33e808b0f9a1a843898775155a3c0c7898dff010a290442c4067811619f429981830fa623647518389015627f438b87130a3e01643808e010422131c01d84e705561d841528e8c804b24c43fc8059106d0036033802511fa01a4494806710722524006890b01f2009447e80e10cee288a006c0671292009447e85911072038400687fd02fe029c49486771dd20b4c38b86fd050208c4064802b05ce163c6f1894e819300343fe89491072019c01288fd125205244468ee90e2e1acc16980e1019210bc27b811281931a1c41c8067004a23f44948ee90e2a1dcc05389490b223c043a78caa814f019c01288fd00d30c744944025804a0034117402580ce20e44a480c9111a0094034890b014e00ac2c585bb02220b444aa80550c1a0822053c83900d2242c07c8025019222344948e4f00ce20e400687fd02fe1df438b86b30cee38fc53584f701b610bc1ea8153127e11fc5a9895480d30094033800d0ffa24a433b80a71236183c02a814d058a2b9c2e481850b0a01a20c2c687001a17f45f485ff072213dc2388b1e829b019c30789290cee00343fe883902fe25243be87150ee618f4188858500560b6c2e486870bfa2fa42ff839109ee2c42053c0c9111a0034053402581922234033800d12520c3448d8025014f137c116402580ce24a4186891b01922234012802b0d0e053421780a707aa1d3c319893f138e211c4aa414d9072242c03389290cee00343fe8abb126d029e0338929061a246c064888d004a00ac3438e4f024e3b4463d8677001a1ff411e84f3085e0f54531874f127e271c4aa863f072e368447682870f3900964858067125219dc00687fd107205fc4a485d10b16044408680a712aa13dc50d80248223019c00687fd1072)))) (q (q (ReplayFast.packedGroup 6 0x5c09e818900a5018e0c483e313c6018c1a04069919a11041d183c911ca05cc00780150499005e0c48013004e29b434382c507c20f7405a83e3002e0d04006806300d201c617680bb032101a642581a106fa3f3c221836f08d1018e43789df139a060455a89870e36279439e841b0c22278200bc1890026009c00883e107ba02d40348009001e005400b809506e20894038884b00c628fc03e89e7001e0024060820501c6374c5b2407d85b60c4c10240639fa2006c031407187c6023c2b78b7901ea0b6c0784069804e0f841ee83e300d23d2c62d40698026009c343801107c20f7405a83e300d2006c6388fd1109609c41358e051f4e119c0718b6480d3004c01383e107ba02d4031826b06b1018e34383e31e0e17ec7ca84bd034217141e1884b037d014e058828e804f11c400985f10c9a17e42f2842b0d0e06241f083dd016a02f414c80b904ee0e945538a9903ce04bc6e8848d1b3201cc16d8c8280270b9c00d801300220f7468d82248027004411282e700360f746f74011831202d404c83e1004e004411083dd002601bc2388477026210c45928c0e8027009c008818901320f841ee82e5002611dc098843107d6041c07f80528027009c173801b0f66004a013c013016a088401383390f66292c00d80231fa1009e013842b04420f841ee806313fe02f43438013002202d411083e107ba0f8c6e9859505ee326c5858e4b16761724394827b0a29018e238801307ba02f46e9805500c1009e10383410d0e062404c8011085605b423885d1002602d411083e107ba02942f885f9046a04644ce83f90352009c03e80bd00bf374c05c8b7c80270f8c05a822100be00442ca83dd1ba6004c05e806e8027004400983dd07c6088402f8f110b29004e1038341002206241f182210132017c2ca801308e211dc09880530856096409d896b02e6031c06282db02aa39cc084405387c2043c029405f816a062402f833907c208841f183dd0022018c03480bb05d101a61f080b50442017c1ee805100d1018e53684ff103e300a02fc3e1016a088400983e308e20f7402883ab01b2234407288de80270f7400880b507c6088402f85951ba60f8405e818907c6088404c85951ba6018c103833900e21a1c53682611f9e004c09d817306fa107408382dd05260d0415a81b880e3018c159405f87c202d411083dd00a2018c02f80699096234202fc3e1016a08841ee805100c611c455388d08027018c1f188db03120ce423d884b058a190c4bb897d108a26040c089868023062405a820704420f841ee80a50cc2199c05b821b0a92151410b805f00d202cc009826500e208ac00880bd08f6385441f40698cce198425d81ad00d2001c13240b3960a273c05f8a35117609545b94069949612ec0d682470b4e002423881131eba2ee2009c2210cce15242a2805f00d2081c0e7846701ae004c17380b280d302d411083e307c202dc15a8b0d11a1017e0808471016a0f8405b8221040e0f7408881191862017c02980690681044e5538bf080d301a45f88ad680a70f8405a805280bf081c1108119031202641f18ed3068207d4034815300bd044608080b5042e086c1f080b70cce08841ee81111da6291c7b281a91b2a10ec062828504be0544358810b16362342062c9e7018904461f080b5016e0404088847107ba21245f882f1154d044610d810f8fa20b9a080c0b5042e0f8405b822107c60ce47e88c5f0036097c40f8e6880a7014c17340ff88ee17c4327813105ca10c414385cf07d60b0a07dcfb7078a0e72072c00d00aa14841cd89dc81b31a0c0f783dd1c7a191a062c3dd018a0f8c7e48594818b31d47ae80bc813b1fd4419892081230b5443a405d907a0c74416405b8896214201fc849177900c65c48cbb077632e2016c43d06f200b459b820d1d0100b61bc843d1a0208342388d1e8043228424c82d70859007e1c58b76803b018c1bc838f006215841fa84b71c82023c1f88bbd012203647d7805d198e007c64f8ca518de32bc256802d004232346098dc704de2bf401f83ad195a3b6400e8ca8805b31bc1318c851db20974062872f081a32b200fc06306f20fc41c7808f177a158425b80311c820fd47d7805d003e331c07d86d50d3a016c052802d1e3d01765968b4907762b8a016c38f07e2023c25b80310ac239045de80d907ea3ebc103805d165a2d245838b03166a00b40fe84af01c901761f884b700621584720805d198633241dd8b8e80bb12dc01885611c820fd41f88cc7040e0e3c0478bbd01b2018c1bc8faf013a00846e381b713da11f46528029189900865de86990d9a03ec6468c9f0042017204ec4b700620fc40478bbd04c6027207dc26d003e1bcc7c88d8281b300c40878a5c81230fc40488d571a820edc6a9409181f63abc07d8eb307e2023c5de84b70062158472080d905960af416080ff0121036603180fb07e2023c5de846706f20e3c018856107ea12dc7208101021e0364146809c821f0a2c04e40d9977a0a5c3e180d88203249465989ca81f712dc1f8808f006203ec5de8111013903ee1f8808f096e00c45de829f0062326404e40d9837228f42028c43095e331c014409d8ac200c404784b703ca1e1a031c89f00631584018403590e621c42618862806300c411683e100c600c411680b5006a179c1f884b709f60e9c268809d0c2e) (q (ReplayFast.packedGroup 6 0x3162ce85a3090a00340648a430636274c05887bf13ae281c029404989e205dc23581dd01b101162d284670c32185c02288a7018a265c4cf812b001a19f4024871b0d8226cc185811b028d011630c86430b4a119c022812916f504ae33f812a808b0194022412b8cce19941ed803482530c1c18d88b08093229c024899680a705ec02940c38cca030a092c66b03690466342841682270d145fd40ef962a03ba068c5630331019e0688066822321dc5de410f8cfe192a084c21f0079041e6208426808b21343e7807280230044022409d8022027202bc01100ad029e11e80a6818708f406140678022019a06bc23d01ad028e00880a281a708f406940fd847a03f2012c011004904060088b2081ff08f427640fb8022247a07bc01111850226008808881eb004445440f1802230f2072c0111995038e11e873e81c308f47bf40db80221f5a06cc23d1b55034600887e2819308f42a140c7847a26fa062c0111015006611e8018818300443f740bf80221fc205dc0110fc902e600887f4816f00443f940b580221fb2059c0110ff102c6008880e814b00443ec40998022200204bc0110ff502566b18cbf094a00ea02dc85105a6016a049ce7f003a0322040c093073901ee58c88bd15b101e6008822e80871a1403789f11c36088c0f1403586560cfc1d5400b801630245cf8bd0804f0b5401540039242004401a8003004e0b141ed807900f602043528719068e1e2c02182db00550206058888480f701e41ed8011006a000c01382c500f6172416d888501020d1c38d86a7016102060cb824880f700d44428035037a009c1738079002200d400182c500f6333c04b407b87b61eec75784711e2101e61ed8011006a000c01382c50fd6204c03c807b103219ec3c5871b0e7a1efc40b815d0c22108a03dc7df058a172416d880906360d1c38d86c10abe10843028617101a205c22b830e80f31f7c3f5868910362a7c230871b00f61b0440b80790b920b6c404830f101a157c0ac40798fd6206c3ef8095103100d601382c500221a241ed8467030e02040c18035020a00ac33d878b12761c5c3c980a501563ac44c28a99040a157c11180990b1601e42db85d680f309dc03c814f14922e82052c0b5010100d601382c501020b6c0c18467014a21cc427886f063a164422d8a990069029623380a50cee24ea052c3db0132029400884f50faa269a04cc01101310296233893b063a060c1a787170dfa116c0708591050204a41a482310c0e376c489408180221fda013c2a10022029405987f708ce24ec1ed80b50cf617445f880ab00220e24043898503061e2c3898e010e361cf438b87930e8e1acc38e854f04461f1441a892f11d2020401340b587b6023449740b3814a17445f8801100061e2c1ed871b0d4e004444287f70163014c49740a580221fdc05880a50d120f6c0158031017a2a6413b40b180560294058868507b602f4442855f072a0cfc0428a01094224ba058c6851f7902962e48bf10b9e10c45de409993be00943ea40959eaa2052040c08106ae3be2049c01d0fc101ee0be845903460c8c1da89f480e300441f2406b9abe01ac5e8402f802200ba035c3bb1a8901a652e81df1c3613c2031c3e3044d0186660881c80bf3b2c1534053810a3afa024c17d16fd011600a80091cba075c117403d802208b2014c3a1074612244e1401f86f20834425401784fe0c740924013921e0c34129401180260044112401383120f841ee83e3007a13fc34380450026178421580170179004e014804503be0f8c1f0803d016a0f7400984ff01f6007c2cd80e5121d01161f183e1007a13fc1ee8013008a0fc423880491ba601c4102404987c60f8401e8013017a011601884fe807b00a400f801307c20f7405a803d0f0e136401fc4cd109500f600f801307c20f7405a86870fc200f426680b507ba0f84009801f0d0e1f8401e80b9017900f64258e1b034100a6009803e803f024c00f801307c202d4014806b08e20122014c01f07c200a472583dd00a629f46e980b10d0e004c008818907c20f8c26c85c903663c74018827704f611c403d813f01ee00f46588b850772328201ec3e3040a149a014c01f00a600441f083dd014a018c23880bd08560e546e98029007a31b400e84a8807b02943cf8205028100a66e9806100be02fc1db83b9007a12d4022802907ee100c0f88bf71d6a302a031c01f00260f84024ce4b0063123c2e4801d1e09007e3438053002600440c483dd016a0f8c052843d1d02269400f8471119a374c22080db007231cc6fd879f09e2012401840538126014c23884730326004c0318069090e12442e28eeb003a180a034c47107c2004c1f186cf091e392a031c0b10126014c238847307c2004c0c483dd07c63a044668069007210e436780630c020a541194093802600fc1f08bf080e30624536842b0d0e02c41ee8dd307c2064c009801107c617240d9827704f617f409f83050d9e12e4049816909ae25ea029c3e107ba0eac6e980b5002610f40c480530d0e29b42158e4b1676172470b827704f62a6418283a51ba212346438c7d0766350a029cbf10879009e647872f1be9005e13b827b074a366409740138026005c0c4802714da0f840298ed300e23efc03ec20d06b101c6068835880a7004c0c4802714da0f74038401787c60f7400880130d0e) (ReplayFast.packedGroup 6 0xf3c1aa401d803a0044173401d803a01a42388111177a3c142e48d4a803b007400fc07d08ce0114641806908e200841ac806908e2010400f404580d211c4770402180fa01440f0806908e20114227846700f623fc033802100be021c33e831b08323c0a043c467187e21dc0108d4f10d901ee03e805103c201a42388045187e21dc6cf805e80a301a4238804508ce014403d8c8309c62ef45e4887680b7119c03383d500d2118c04388ff00f60784010805b0636050c4ed408788ce019c1ea806908c600dc0f0802100b6050c04388f505ae21a2043c2d505b2215201bc467006d01f6233807d006e2d9203ec069005235bc55f83bc80d300b43df80870c9a1a0c325861500d2035c03e802300220814145843d05ea1e1a034c069010f13741d5406980221a0c16f806880fb0044341807d00360b7a03ec023040a1a0c3268eb30022137410982e7050e02f423d87bd05c901ee43388fe80f300a41ac407583da008a038c1d919cd01be0c0834f0e2e1acc08a80aa80cb12dc1e6400380060192034c0030169015e0018056801b000c0064063800606fa02fc00309b501460018fc0809f000c4b9404b80060c92024c00301cd010e00180fa807f000c5f5403d8006153201dc003135d00ce00189b88053000c6b7802908c6239426e8108805b000c01e402988ce000c01a80291ade0cac3688e4108e200cc1ea802d003637dc00f8bfe805b1914321818d005200cc6b781db06561b447178205005900ce001847108ea118c01a80291ade0cac3688e410c8a190c0c680d700e201d415c804f1c520e4a016c0030c8a190c0c68d6f03b600a419586d11c5e097c23880351c820efc1e383d51bee007c07a8e6915c62e040cf8be68053191401a8d6f00be3b2c52d8643031a076c1958023040a3b3c4b182b71e6d008e0018078802b000c573400b83b6017c0088fa68007000c1ad400788e20d62001c3db1ba6001c10283df001608946fb80031ba6150400a83a509221444025837f007d00562a08df71ba6002400a8e5d0ac2014401f400b80162342001c3df0ac237dc21f8051005a00fc0018e4a800f001c00d8f9f0046088c01483a50012003c4694029892212247484023800e006c014802300120e9430f8f5d05ce0b74342819104d60a6468b4023800e006c01180291ba628fc6f881af046a121c244848b074a003c00a89f7088e0b9c16e82570ba21a1415085c91a2e0b0c1b989e718820bcc03d806b1636025401d8b8b077632f2011c07d013d001e00383a303d2008c00382231b6210fa003c02300c610fc3368561044600cc003804307be13340014043887e212c1c9804317e100ce0e18b270381001e03185610046374c11189f7087e3e745e0843d172619b42b188cd087203440e28125000e003c1d28503091206bc12d80331a422ed467a8a1f1a3100ce456804907762edc5dd8033174901266938d3119ee00ce262849c804702240378a571ba6002c238810b16f5002e024825f00161a1401181ed00d210fc01983771a9a03cc764829080d337dc1c6856118b21802019c1ed0016008c037843f06ee021c0198009001e3cec08c403383da008c005806f087e0ddc043822512ca012458582f7006606b41008489074a0f5c72540338046002c0f6806f087e0ddc043868500920bdc003803304d225a40ab8068810f134c6e784b90012034a005c0490046023417b8561001637dc1c68cd28017097c0f6800b010e0392046c04900460bdc0f6825f03561eac0798dc9087e1224037800912ca0e9458583d717e1008e024825f009207b4260801b004606ac6e4848900120e941eb83c707962c2c0018d4d0201022666d807d891207a41d2406983da0224005404987b6374a016cdf7087e3a0421e8563005a000c0248cd5144a070202dc05b10a20244432406580f229fc01e404b80a2012c10f4049844611c40374047927622144fc8920808b00d43004025811a011a008c025002200d40618d14802300d43268d150c2a184c0128df91e12011478380ff007a01e40498011009216d4038896900fa0f4a024ccf900e10096012803511362afc2178a54804b00d43268d150c2a37dc30986191e12119c03280450f923c1c07f8079007a0b7404987a90022044c4b480250af5011601a84710c9900d600e8069084a168c0588069009202a401a80450b3a16942f8842f08562a2c05680c5007a077c26c80e2818b185430b86190cce02d42da84dd07a611e4534829d039502d61028078816301a408740a98b4616940d7867f00d2002405485dd0c96185c1d740358b3a168c24280690cfe0f6c759803481531094034c5a30b3a01a4242843b007901a62d286430cfe05e40fd826100d22ef2024c5a508ce0192022c0b10b4a011405485a30cfe09842788a4308ce01241638f9c809304a402483188163011433f80a904c213c42d284671a9612ca054c0450cfe3e9405a80c50b3a168c21d8485001a23ac06480d90162274c0bd808b01b602a429786a10236047439b89c513ae3884231835281b7036405880850169036606285a508ce036403280db00e5036605a80c50b3a168c242800d0832396205ac0c50b3a168c242800d0192119c05a88b7118203dc0c1867d069a1b4c38d873d076a3882062c59d0b46121400680c91486119c06280b5116e230409082d3104d))) (q (ReplayFast.packedGroup 6 0x61c0078003000200544a6805500360b14169890f010200140188a9912a600244ac801f07ce37dc49d805901bd006e006867d0242250c00d802180b201ba00ec00f002a000c0c08001001a0074722871b004e00844484027800600540c0801d004b003402a82a8803b00b400b801500060604000800d06520c0420a81d5003a0094191887f0a420b3407c88d91f06261c32c8717110e1c047428056804b005c00083290602105401681d5003a003c0018015001a22444878085024220444a180590035008602a858c801f01d40608001013200540018181001a02cc016800f1c8a1c543b980210b6602da010c09914fe010c7738096801f0004001800f005a01d40608099063a009c078400f805a00540018001013202ec0c08075018202cc272800f0236008200bc02d00ea005c060800101320054001802b05b206040068f830e2a1dcc012804300aa156c32080b7004f001c00240258006026405d8f550165008604b8a7f016d005e0168025004e0084227802b00460054001800d19ae1c643bd87150ee61c5c3c982d90cfa14842ad80170ab2001432c80071b4e245a013c029001a0054001802b004a009c01180011df619741ea802d1eee00bc4828942805f000c0068cd70e2a1dcc02a89050a42156c48a40298012009e01280230056003400a800312f2000449d818100c60154016813518f2001c06e4025801a0054015800312f2000402380150002000c015800d004a24141ea8942804b0054001802b004a27e40064025801a25e4442890507aa221a010c02b002a000c0068cd70e361cf44bc800112762e4421483d5021a250c1b18eaa803b09042be816f05f9006603a88d0802b008c000800300320dd402e883d001a02944fc8014803302940c1883d001a012c02a8134802b2074008c0070059003e54f871b0e221b04191845f0c1a130c0a28401086900260008075085210bc23c847100220f5400183ab1ba60814082843d0012003a008c3d500020eac5bd8dd302160e8476383a3092212240aa80fc801f0184072801513f22e42004c00f0006009c002800901da01d408b8d790f0e004416280191a520914016801d1d9e0aec06580cc803b091470280cc8033003c0018027000a002403a81170f0e0044162802f005a03b4075809b0296040c06381d7040a01fc58a81a705ea340c3d3400f8006009c00280090f0e11c4076802d030e048c1c681bb070a09ca004cc2b0006009c0028075022e00240a981a509aa0d62004c02d00121e1c03a811702d6054c13a81bb00e2071a004c009001e09d2008c2c500ea045c3c384291bc6090c63b8ddf150607341b68ecf162a06940b18157003225bc5c140038006008454c89268007000449680230006003405c8883014203a44888a7f124e183401280328007000c000892c8007004400185d10092227c04e8df7168e11c45a5863700d5004600185d10092227c04e8df716a1000e0068011125a02e400189110142220c02a802b0d0e0074217874f07aa249c491811f01aa264a00ec925001a004400e892c8007000c014403387aa248a008c011005500a64938021924a0034000892d00420f54491800b8016264a010c001125a003400ec921013a37dc290835f1661006e1ea893a801705843bf4007830e049c53f879d1dbe137c0ea85810cca199c5328ee5043e013442e8ce9020e0a24102400591ea0014006867d017e001c00083291e05001638d86a7017e001c0028001001622ac02983d51361002e00287190ef60034003801b1326002a00dc00d13f202fa005c3d51149001e00283d50002001c42d800b1361001e00380bf0306006c01d81651359006e00380bf001a1484682400791f20004003885b001700040198005017e241409088ff058a0b3421780311321001e011830d11e6061c00280070d0e10bc00d82c50016003200dc1271da2029c7bb8ddb1dc600e401e84f104a2028c067400b824202fa003c0bf001a048447f8f2f136a18e454c8854800b0004480800d017e00144fc887c800b23ec006800b11fe001447b80bf0002060c41688e102ca13f45d98007064d001605f800500ed002e0008901001a19f405f800b1e061c5c38c87930ef623dc2718ea10cb223ec2e885790ba9002e47b80bf12f2000402e4007858a3ddc0ea81df0cba199c102800b01de309c62080e1194612e401f4005905a05fc0458533000223d433e8005000e26ac2808f4711b20e6445188b3058a241c0d881871cae020c58a8494800f04e43548f80800b23d433e8001105a1744045804f00b204e405586a1058a38040408e0d0a4200144db4001800e01a4000868308c6119c6e88471157e0a6c1ac400180d211c403c846700d2118c00e80011926008c34186490c2a02bc008801b08ea081417289350b6a0ac40b9401d80d211d42388001000e118c00e801f12f600446bc8bbc803f16046f181f518220fba00ec0690002001c231801d064225ea00ec06908e200442378bbc800f01a40148006800301a4341801f006e008400080350c86019402d80728003010401b801d00d21a0c4bd800116c9010600e803700d2007c23184750d061994335806d12f6099c4728b6480430074034801f08c61a0c047897b004219ac17182ac804301a4231801f003a023c4bd847108ea1a0c3248f090c26083c0b389c9070e) (q (ReplayFast.packedGroup 2 0x5c3438003001a0c34000842f0e9e0f54002891900162452002c01d0046000c004831d00220012000c00300120c74002830d003a000400c801112250006001800f001a19f400a80210002005c00180090046003c00a8059001a37dc18e8005003a0b1402a8521169a11c40168031000e004a004c017003a) (ReplayFast.packedGroup 0 0xa8003030200240128009003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20619 : (runProg 6 (evenMask 217) (s20619,get4 s20619 0) p20619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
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
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h70 h76 h84 h88 h94 h96 h98 h102 h104 h106 h112 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s20619 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4783 u20 20) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1096,Z6014,Z1096,Z1096⟩,⟨Z2146,(R (R Z7030 u44 44) u70 70),Z2146,Z2146⟩,Z3121⟩,⟨⟨(R u38 Z260 38),(R (R Z5061 u20 20) u84 84),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1311,Z6462,Z1311,Z1311⟩,⟨(R u49 Z2518 49),Z7215,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z551 79),(R (R Z5234 u20 20) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1496 u94 94),(R Z6754 u98 98),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2699 u84 84),(R Z7587 u94 94),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3575⟩,⟨⟨(R u15 Z764 15),Z5381,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1834,(R (R Z6912 u44 44) u70 70),Z1834,Z1834⟩,⟨(R u113 Z2958 113),(R (R Z7760 u44 44) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4907 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1211 88),(R Z6070 u70 70),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R Z2236 u111 111),(R Z7080 u118 118),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z346 79),(R Z5104 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1341,(R (R Z6551 u44 44) u98 98),Z1341,Z1341⟩,⟨(R u113 Z2540 113),(R (R Z7255 u98 98) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3392⟩,⟨⟨Z643,(R (R (R Z5258 u20 20) u84 84) u96 96),Z643,Z643⟩,⟨Z1515,(R Z6836 u94 94),Z1515,Z1515⟩,⟨(R u38 Z2767 38),(R (R Z7650 u98 98) u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3632⟩,⟨⟨(R Z888 u20 20),(R Z5539 u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1918 u102 102),(R (R Z6944 u70 70) u118 118),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2998,(R Z7811 u44 44),Z2998,Z2998⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4939 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1262,Z6146,Z1262,Z1262⟩,⟨Z2330,(R Z7131 u98 98),Z2330,Z2330⟩,Z3203⟩,⟨⟨(R u1 Z423 1),(R Z5165 u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1392,(R (R Z6683 u44 44) u118 118),Z1392,Z1392⟩,⟨(R u49 Z2595 49),(R Z7354 u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3456⟩,⟨⟨Z691,(R (R Z5290 u20 20) u84 84),Z691,Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6872 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2841 127),(R (R (R Z7692 u44 44) u94 94) u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3697⟩,⟨⟨(R Z964 u84 84),Z5615,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1998 u40 40),(R Z6979 u70 70),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z3037 63),(R Z7851 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R (R Z4210 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4989 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1292,(R Z6307 u94 94),Z1292,Z1292⟩,⟨(R u38 Z2368 38),Z7167,(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u127 Z3250 127)⟩,⟨⟨Z475,(R (R Z5208 u20 20) u84 84),Z475,Z475⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z6725 u70 70),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2647,(R Z7449 u98 98),Z2647,Z2647⟩,Z3517⟩,⟨⟨(R u15 Z732 15),Z5313,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1736,(R (R Z6890 u70 70) u94 94),Z1736,Z1736⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7731 u94 94),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3793⟩,⟨⟨Z1069,(R Z5769 u106 106),Z1069,Z1069⟩,⟨(R u112 (R u104 Z2074 104) 112),(R (R Z6998 u70 70) u98 98),(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,Z3105,(R (R Z4744 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4816,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1141,(R Z6030 u70 70),Z1141,Z1141⟩,⟨Z2156,(R (R Z7034 u70 70) u118 118),Z2156,Z2156⟩,(R u63 Z3125 63)⟩,⟨⟨(R u38 Z267 38),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1322,Z6490,Z1322,Z1322⟩,⟨(R u113 Z2526 113),(R Z7227 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5240 u20 20) u84 84) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1502,(R Z6783 u98 98),Z1502,Z1502⟩,⟨(R u49 Z2707 49),(R (R Z7625 u44 44) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3593⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z5509,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1852,(R Z6920 u70 70),Z1852,Z1852⟩,⟨Z2968,(R (R Z7764 u98 98) u118 118),Z2968,Z2968⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4919 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z6086 u70 70),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u112 Z2273 112),(R Z7108 u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3186⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5112,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1362,(R (R Z6563 u98 98) u118 118),Z1362,Z1362⟩,⟨(R u49 Z2545 49),(R Z7267 u44 44),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3399⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5265 u20 20) u84 84) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1519,(R Z6840 u98 98),Z1519,Z1519⟩,⟨Z2775,Z7663,Z2775,Z2775⟩,Z3641⟩,⟨⟨(R Z911 u84 84),Z5548,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1923,(R (R Z6961 u70 70) u98 98),Z1923,Z1923⟩,⟨Z3009,(R Z7833 u44 44),Z3009,Z3009⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4950 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1268,Z6174,Z1268,Z1268⟩,⟨(R Z2343 u111 111),(R (R Z7135 u98 98) u118 118),(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R (R Z3225 u94 94) u118 118)⟩,⟨⟨(R u65 Z437 65),(R (R Z5194 u20 20) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1397,Z6698,Z1397,Z1397⟩,⟨(R u49 Z2607 49),(R (R Z7390 u44 44) u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3465⟩,⟨⟨Z697,(R (R (R Z5295 u20 20) u84 84) u106 106),Z697,Z697⟩,⟨(R Z1628 u24 24),(R (R Z6876 u44 44) u118 118),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 Z2850 127),(R (R Z7696 u94 94) u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3722⟩,⟨⟨Z969,Z5671,Z969,Z969⟩,⟨(R u104 Z2006 104),(R (R Z6984 u70 70) u94 94),(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u127 Z3051 127),(R (R Z4224 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5007 u76 76) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1297,Z6346,Z1297,Z1297⟩,⟨(R (R Z2399 u102 102) u106 106),Z7171,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,(R u127 Z3256 127)⟩,⟨⟨Z484,(R (R Z5212 u20 20) u84 84),Z484,Z484⟩,⟨Z1447,(R (R Z6729 u70 70) u118 118),Z1447,Z1447⟩,⟨(R Z2672 u20 20),(R Z7459 u118 118),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3525⟩,⟨⟨(R u79 Z743 79),Z5327,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1789,(R (R Z6896 u44 44) u70 70),Z1789,Z1789⟩,⟨(R u49 Z2921 49),(R (R Z7739 u98 98) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3800⟩,⟨⟨Z1074,(R Z5879 u70 70),Z1074,Z1074⟩,⟨Z2099,(R Z7006 u70 70),Z2099,Z2099⟩,Z3109,(R Z4757 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4857 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1154 u24 24),(R Z6050 u70 70),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2212 u44 44),(R Z7042 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u15 Z318 15),(R (R Z5072 u20 20) u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1329,(R (R Z6515 u44 44) u94 94),Z1329,Z1329⟩,⟨(R u113 Z2530 113),(R Z7236 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3320⟩,⟨⟨(R Z588 u44 44),(R (R (R Z5247 u20 20) u84 84) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1507,(R Z6818 u94 94),Z1507,Z1507⟩,⟨(R u113 Z2743 113),(R (R Z7638 u44 44) u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5520,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1864,(R (R Z6930 u70 70) u118 118),Z1864,Z1864⟩,⟨Z2984,(R (R Z7768 u98 98) u118 118),Z2984,Z2984⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1235,(R (R Z6095 u70 70) u118 118),Z1235,Z1235⟩,⟨(R (R Z2292 u76 76) u106 106),Z7117,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3194⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z5131 u106 106),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1370,Z6598,Z1370,Z1370⟩,⟨(R u49 Z2549 49),(R Z7288 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3420⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5270 u20 20) u84 84) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1525,(R (R Z6846 u98 98) u118 118),Z1525,Z1525⟩,⟨(R u63 Z2814 63),(R Z7676 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3651⟩,⟨⟨Z917,Z5565,Z917,Z917⟩,⟨(R u38 Z1932 38),(R Z6970 u70 70),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z3015 u106 106),Z7839,(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4971 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1282,Z6202,Z1282,Z1282⟩,⟨(R u38 Z2353 38),(R Z7150 u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z447 65),(R (R Z5198 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1404,(R Z6714 u70 70),Z1404,Z1404⟩,⟨(R u113 Z2623 113),(R Z7432 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3491⟩,⟨⟨(R Z719 u70 70),(R (R Z5301 u20 20) u84 84),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6881 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2860,(R (R Z7710 u94 94) u118 118),Z2860,Z2860⟩,Z3739⟩,⟨⟨Z1045,(R Z5716 u96 96),Z1045,Z1045⟩,⟨Z2015,(R (R Z6989 u70 70) u94 94),Z2015,Z2015⟩,Z3071,(R Z4270 u96 96)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5016 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1301,Z6418,Z1301,Z1301⟩,⟨(R u112 (R u104 Z2491 104) 112),(R Z7186 u118 118),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5222 u20 20) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1464,Z6739,Z1464,Z1464⟩,⟨Z2684,(R Z7488 u118 118),Z2684,Z2684⟩,Z3553⟩,⟨⟨(R u79 Z748 79),(R Z5352 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1813,(R Z6900 u70 70),Z1813,Z1813⟩,⟨(R u113 Z2940 113),(R Z7745 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3820⟩,⟨⟨Z1082,Z5962,Z1082,Z1082⟩,⟨(R Z2131 u106 106),(R (R Z7014 u70 70) u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3113,(R (R Z4770 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1161 88),(R (R Z6061 u70 70) u98 98),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2219,(R Z7057 u94 94),Z2219,Z2219⟩,(R u127 Z3154 127)⟩,⟨⟨(R u79 Z334 79),(R Z5081 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1336 u94 94),(R Z6534 u98 98),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u113 Z2534 113),(R (R Z7246 u94 94) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3351⟩,⟨⟨Z618,(R (R Z5253 u20 20) u84 84),Z618,Z618⟩,⟨Z1511,(R (R Z6829 u94 94) u98 98),Z1511,Z1511⟩,⟨(R u38 Z2756 38),(R Z7646 u98 98),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3617⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5531,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1874 38),(R Z6937 u70 70),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2990,(R Z7794 u118 118),Z2990,Z2990⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1256,Z6122,Z1256,Z1256⟩,⟨Z2326,(R (R Z7126 u94 94) u118 118),Z2326,Z2326⟩,Z3198⟩,⟨⟨Z406,(R Z5146 u96 96),Z406,Z406⟩,⟨Z1387,Z6662,Z1387,Z1387⟩,⟨(R u113 Z2571 113),(R Z7333 u98 98),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3446⟩,⟨⟨Z683,(R (R Z5275 u20 20) u84 84),Z683,Z683⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6855,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2829,Z7684,Z2829,Z2829⟩,Z3682⟩,⟨⟨(R Z941 u20 20),Z5585,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u38 Z1942 38),(R Z6974 u70 70),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z3024 63),(R (R Z7846 u44 44) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4191 u20 20) u84 84)⟩⟩,⟨⟨⟨Z159,(R Z4977 u76 76),Z159,Z159⟩,⟨Z1287,(R Z6286 u118 118),Z1287,Z1287⟩,⟨Z2358,Z7162,Z2358,Z2358⟩,(R u63 Z3241 63)⟩,⟨⟨Z455,(R (R Z5203 u20 20) u84 84),Z455,Z455⟩,⟨Z1413,(R (R Z6720 u70 70) u94 94),Z1413,Z1413⟩,⟨(R u113 Z2634 113),(R Z7444 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3498⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R Z5306 u20 20) u84 84),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6885 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7726 u44 44) u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3767⟩,⟨⟨Z1053,(R (R Z5736 u96 96) u106 106),Z1053,Z1053⟩,⟨(R u104 Z2063 104),(R (R Z6993 u70 70) u98 98),(R u104 Z2063 104),(R u104 Z2063 104)⟩,(R Z3096 u44 44),(R (R (R Z4734 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5054 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1305,Z6446,Z1305,Z1305⟩,⟨(R u112 (R u104 Z2498 104) 112),Z7193,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z518 15),(R (R Z5227 u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1491,Z6745,Z1491,Z1491⟩,⟨(R Z2695 u84 84),Z7577,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3560⟩,⟨⟨(R u15 Z759 15),(R Z5371 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1818,(R (R Z6906 u70 70) u94 94),Z1818,Z1818⟩,⟨(R u113 Z2952 113),(R Z7755 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3828⟩,⟨⟨Z1086,(R Z5990 u98 98),Z1086,Z1086⟩,⟨Z2142,(R Z7026 u70 70),Z2142,Z2142⟩,Z3117,(R (R (R Z4777 u20 20) u84 84) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4789,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1103 88),Z6018,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2153,(R Z7031 u70 70),Z2153,Z2153⟩,Z3122⟩,⟨⟨Z261,(R (R (R Z5062 u20 20) u84 84) u96 96),Z261,Z261⟩,⟨Z1316,Z6470,Z1316,Z1316⟩,⟨(R u49 Z2519 49),(R Z7216 u94 94),(R u49 Z2519 49),(R u49 Z2519 49)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z5235 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1497 u94 94),(R Z6759 u44 44),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2700,(R (R Z7592 u44 44) u98 98),Z2700,Z2700⟩,Z3579⟩,⟨⟨(R u15 Z766 15),Z5417,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z6913 u70 70),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2961,(R (R (R Z7761 u44 44) u98 98) u118 118),Z2961,Z2961⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4910 u76 76) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1212 88),(R Z6078 u70 70),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R Z2238 u111 111),(R Z7097 u98 98),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u127 Z3166 127)⟩,⟨⟨Z349,Z5105,Z349,Z349⟩,⟨Z1343,(R Z6555 u98 98),Z1343,Z1343⟩,⟨(R u49 Z2542 49),(R Z7256 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3394⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5260 u20 20) u84 84) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1516,(R (R Z6837 u94 94) u118 118),Z1516,Z1516⟩,⟨Z2768,(R Z7651 u98 98),Z2768,Z2768⟩,Z3633⟩,⟨⟨Z889,(R Z5540 u96 96),Z889,Z889⟩,⟨(R Z1919 u102 102),(R Z6945 u70 70),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3002,(R Z7813 u118 118),Z3002,Z3002⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4941 u76 76) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1264,Z6154,Z1264,Z1264⟩,⟨Z2331,(R (R Z7132 u44 44) u98 98),Z2331,Z2331⟩,Z3209⟩,⟨⟨(R u1 Z424 1),(R Z5175 u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1393,Z6690,Z1393,Z1393⟩,⟨(R u49 Z2596 49),(R (R Z7357 u44 44) u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3458⟩,⟨⟨Z693,(R (R Z5291 u20 20) u84 84),Z693,Z693⟩,⟨Z1618,Z6873,Z1618,Z1618⟩,⟨(R u127 Z2846 127),(R (R Z7693 u94 94) u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3715⟩,⟨⟨(R Z965 u84 84),(R Z5653 u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2001 u40 40),(R (R Z6980 u70 70) u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3045 127),(R Z7852 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R (R Z4212 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5002 u76 76) u96 96),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1293,(R Z6310 u98 98),Z1293,Z1293⟩,⟨(R u112 Z2377 112),(R Z7168 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u127 Z3252 127)⟩,⟨⟨Z478,(R (R Z5209 u20 20) u84 84),Z478,Z478⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z6726 u44 44) u70 70),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2664,(R Z7450 u98 98),Z2664,Z2664⟩,Z3519⟩,⟨⟨(R u15 Z735 15),Z5314,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,(R (R Z6891 u70 70) u98 98),Z1765,Z1765⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z7732 u94 94) u118 118),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3794⟩,⟨⟨Z1070,(R Z5771 u106 106),Z1070,Z1070⟩,⟨(R u112 (R u104 Z2076 104) 112),(R (R (R Z6999 u70 70) u98 98) u118 118),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,Z3106,(R Z4749 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4819 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1142,(R Z6034 u70 70),Z1142,Z1142⟩,⟨(R Z2162 u44 44),(R (R Z7036 u70 70) u118 118),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u63 Z3126 63)⟩,⟨⟨(R u15 Z308 15),(R (R Z5068 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1323,(R (R Z6494 u94 94) u98 98),Z1323,Z1323⟩,⟨(R u113 Z2527 113),(R Z7228 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3317⟩,⟨⟨Z567,(R (R Z5244 u20 20) u84 84),Z567,Z567⟩,⟨Z1503,Z6784,Z1503,Z1503⟩,⟨(R u49 Z2719 49),(R Z7628 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3595⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5510 u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z1861 104),(R (R Z6921 u70 70) u94 94),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2977,(R Z7765 u98 98),Z2977,Z2977⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4921 u20 20) u76 76) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u88 Z1232 88) u96 96),(R Z6087 u70 70),(R (R u88 Z1232 88) u96 96),(R (R u88 Z1232 88) u96 96)⟩,⟨(R u112 Z2274 112),(R Z7113 u44 44),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3188⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5114,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1364,(R Z6566 u98 98),Z1364,Z1364⟩,⟨(R u49 Z2546 49),(R Z7270 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3412⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5266 u20 20) u84 84) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1520,(R Z6842 u98 98),Z1520,Z1520⟩,⟨Z2806,(R Z7665 u118 118),Z2806,Z2806⟩,Z3642⟩,⟨⟨(R Z912 u84 84),Z5550,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u38 Z1929 38),(R (R Z6966 u44 44) u70 70),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z3012 u106 106),(R (R Z7835 u44 44) u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4966 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1273,Z6182,Z1273,Z1273⟩,⟨(R Z2344 u111 111),(R Z7136 u98 98),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R (R Z3227 u94 94) u118 118)⟩,⟨⟨(R u65 Z440 65),(R (R Z5195 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1398,(R Z6702 u118 118),Z1398,Z1398⟩,⟨(R u49 Z2610 49),(R Z7423 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3467⟩,⟨⟨Z704,(R (R (R Z5296 u20 20) u84 84) u106 106),Z704,Z704⟩,⟨Z1629,Z6878,Z1629,Z1629⟩,⟨(R u127 Z2852 127),(R (R Z7700 u44 44) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3724⟩,⟨⟨Z1023,(R Z5691 u106 106),Z1023,Z1023⟩,⟨(R u104 Z2007 104),(R (R Z6986 u70 70) u94 94),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u127 Z3057 127),(R (R Z4244 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5009 u76 76) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1298,Z6402,Z1298,Z1298⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7172 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3257 127)⟩,⟨⟨Z491,(R (R (R Z5215 u20 20) u84 84) u106 106),Z491,Z491⟩,⟨Z1452,(R Z6730 u70 70),Z1452,Z1452⟩,⟨(R Z2673 u20 20),(R (R Z7481 u44 44) u118 118),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3536⟩,⟨⟨(R u79 Z744 79),(R Z5329 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1796,(R Z6897 u70 70),Z1796,Z1796⟩,⟨(R u49 Z2927 49),(R Z7740 u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3810⟩,⟨⟨Z1075,(R Z5915 u98 98),Z1075,Z1075⟩,⟨Z2107,(R (R Z7007 u70 70) u118 118),Z2107,Z2107⟩,Z3110,Z4758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1156 88),(R Z6054 u70 70),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2214 u44 44),(R Z7048 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u15 Z320 15),Z5074,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1330,(R Z6519 u94 94),Z1330,Z1330⟩,⟨(R u113 Z2531 113),Z7237,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3323⟩,⟨⟨(R Z589 u44 44),(R (R Z5248 u20 20) u84 84),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1508,(R Z6819 u98 98),Z1508,Z1508⟩,⟨(R u113 Z2744 113),(R (R Z7641 u94 94) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3614⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5521 u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1868 u98 98),(R Z6934 u70 70),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2987,(R Z7788 u44 44),Z2987,Z2987⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z4926 u20 20) u76 76) u84 84) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1236,(R Z6098 u70 70),Z1236,Z1236⟩,⟨Z2295,(R (R Z7118 u94 94) u98 98),Z2295,Z2295⟩,Z3195⟩,⟨⟨(R u104 Z397 104),Z5137,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1371,Z6618,Z1371,Z1371⟩,⟨(R u49 Z2550 49),(R Z7290 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3434⟩,⟨⟨Z669,(R (R Z5271 u20 20) u84 84),Z669,Z669⟩,⟨Z1553,(R Z6847 u98 98),Z1553,Z1553⟩,⟨(R u63 Z2815 63),(R Z7679 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3652⟩,⟨⟨Z934,(R Z5567 u106 106),Z934,Z934⟩,⟨(R u38 Z1933 38),(R (R Z6971 u70 70) u94 94),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z3016 u106 106),Z7841,(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R (R Z3984 u20 20) u84 84)⟩⟩,⟨⟨⟨Z139,(R (R Z4972 u76 76) u106 106),Z139,Z139⟩,⟨Z1283,Z6222,Z1283,Z1283⟩,⟨Z2355,(R Z7158 u44 44),Z2355,Z2355⟩,(R u63 Z3234 63)⟩,⟨⟨(R u65 Z449 65),(R (R Z5200 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1406,(R Z6716 u70 70),Z1406,Z1406⟩,⟨(R u113 Z2624 113),(R (R Z7439 u44 44) u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3493⟩,⟨⟨(R Z720 u94 94),(R (R Z5302 u20 20) u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6882,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2870,(R (R Z7723 u44 44) u94 94),Z2870,Z2870⟩,Z3756⟩,⟨⟨Z1048,(R (R Z5725 u96 96) u106 106),Z1048,Z1048⟩,⟨(R Z2029 u111 111),(R (R (R Z6990 u70 70) u94 94) u118 118),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3086,(R Z4470 u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5020 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1302,Z6426,Z1302,Z1302⟩,⟨(R u112 (R u104 Z2494 104) 112),Z7190,(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,(R u63 Z3265 63)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5223 u20 20) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1465,Z6742,Z1465,Z1465⟩,⟨Z2687,(R Z7567 u94 94),Z2687,Z2687⟩,Z3555⟩,⟨⟨(R u79 Z749 79),Z5353,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1814,(R Z6901 u70 70),Z1814,Z1814⟩,⟨(R u113 Z2943 113),(R (R Z7746 u98 98) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3823⟩,⟨⟨Z1083,Z5970,Z1083,Z1083⟩,⟨(R Z2133 u106 106),(R Z7015 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3114,(R (R Z4772 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4867,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1162 88),(R (R Z6062 u70 70) u98 98),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2229,(R Z7066 u118 118),Z2229,Z2229⟩,(R u127 Z3162 127)⟩,⟨⟨(R u79 Z340 79),Z5087,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1337 u94 94),(R Z6538 u98 98),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u113 Z2536 113),(R Z7247 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3352⟩,⟨⟨(R u15 Z621 15),(R (R Z5255 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1512,(R Z6830 u94 94),Z1512,Z1512⟩,⟨(R u38 Z2761 38),(R (R Z7647 u44 44) u98 98),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3618⟩,⟨⟨Z864,(R Z5532 u96 96),Z864,Z864⟩,⟨(R u38 Z1879 38),(R Z6940 u70 70),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2991,Z7795,Z2991,Z2991⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4935 u20 20) u76 76) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1257,(R Z6126 u94 94),Z1257,Z1257⟩,⟨Z2327,(R Z7127 u94 94),Z2327,Z2327⟩,Z3199⟩,⟨⟨(R u1 Z414 1),(R Z5147 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,(R Z6666 u118 118),Z1388,Z1388⟩,⟨(R u113 Z2576 113),(R Z7341 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3451⟩,⟨⟨Z688,(R (R Z5276 u20 20) u84 84),Z688,Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6861 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2834 127),(R Z7685 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3683⟩,⟨⟨Z960,(R Z5587 u96 96),Z960,Z960⟩,⟨(R u38 Z1943 38),(R Z6976 u70 70),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z3025 63),(R (R Z7848 u44 44) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4192 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4978 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1288,Z6298,Z1288,Z1288⟩,⟨(R u38 Z2365 38),(R Z7163 u44 44),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u63 Z3247 63)⟩,⟨⟨Z459,(R (R Z5205 u20 20) u84 84),Z459,Z459⟩,⟨Z1424,(R (R Z6721 u70 70) u98 98),Z1424,Z1424⟩,⟨(R u113 Z2635 113),(R Z7445 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3500⟩,⟨⟨(R u15 Z727 15),(R (R Z5310 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6886 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7727 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3771⟩,⟨⟨Z1057,(R Z5745 u96 96),Z1057,Z1057⟩,⟨(R u112 (R u104 Z2064 104) 112),(R (R Z6995 u70 70) u98 98),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,Z3099,(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5057 u20 20) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1306,(R Z6450 u94 94),Z1306,Z1306⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z7197 u44 44),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5228 u20 20) u84 84) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1493,(R Z6746 u118 118),Z1493,Z1493⟩,⟨(R Z2696 u84 84),(R (R Z7578 u94 94) u98 98),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3561⟩,⟨⟨(R u15 Z760 15),(R Z5372 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1821,(R (R Z6907 u70 70) u98 98),Z1821,Z1821⟩,⟨(R u113 Z2953 113),(R Z7756 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3829⟩,⟨⟨Z1093,Z5994,Z1093,Z1093⟩,⟨Z2143,(R (R Z7027 u44 44) u70 70),Z2143,Z2143⟩,Z3118,(R (R Z4779 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4803,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1127 u70 70) u94 94) u118 118),(R Z6022 u118 118),(R (R (R Z1127 u70 70) u94 94) u118 118),(R (R (R Z1127 u70 70) u94 94) u118 118)⟩,⟨Z2154,(R (R Z7032 u70 70) u118 118),Z2154,Z2154⟩,Z3123⟩,⟨⟨(R u38 Z262 38),(R (R Z5063 u20 20) u84 84),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1317,Z6478,Z1317,Z1317⟩,⟨(R u49 Z2524 49),(R Z7222 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5236 u20 20) u84 84) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1499,(R Z6762 u118 118),Z1499,Z1499⟩,⟨(R u49 Z2701 49),(R Z7593 u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3589⟩,⟨⟨(R u79 Z786 79),(R Z5420 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z1849 104),(R (R Z6915 u70 70) u118 118),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2965,(R (R Z7762 u44 44) u98 98),Z2965,Z2965⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4911 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R Z6082 u44 44) u70 70),(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨(R Z2240 u111 111),(R Z7105 u118 118),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3175⟩,⟨⟨Z353,Z5107,Z353,Z353⟩,⟨Z1355,(R Z6558 u98 98),Z1355,Z1355⟩,⟨(R u49 Z2543 49),(R Z7260 u44 44),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3395⟩,⟨⟨(R u79 Z646 79),(R (R (R (R Z5261 u20 20) u84 84) u96 96) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1517,(R Z6838 u94 94),Z1517,Z1517⟩,⟨(R u38 Z2769 38),(R Z7655 u44 44),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3637⟩,⟨⟨Z907,(R Z5541 u96 96),Z907,Z907⟩,⟨(R Z1920 u102 102),(R Z6959 u70 70),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z3004,(R Z7815 u118 118),Z3004,Z3004⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4942 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1265,(R Z6162 u118 118),Z1265,Z1265⟩,⟨Z2339,(R Z7133 u98 98),Z2339,Z2339⟩,Z3215⟩,⟨⟨(R u1 Z426 1),(R Z5176 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1394,(R Z6694 u118 118),Z1394,Z1394⟩,⟨(R u49 Z2597 49),(R (R Z7360 u98 98) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3460⟩,⟨⟨Z694,(R (R (R Z5292 u20 20) u84 84) u106 106),Z694,Z694⟩,⟨Z1619,(R Z6874 u44 44),Z1619,Z1619⟩,⟨(R u127 Z2847 127),(R (R Z7694 u94 94) u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3716⟩,⟨⟨(R Z966 u84 84),(R (R Z5656 u96 96) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2002 u40 40),(R (R (R Z6982 u70 70) u94 94) u98 98),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u127 Z3049 127),(R (R Z4213 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5004 u76 76) u96 96),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1295,Z6338,Z1295,Z1295⟩,⟨(R u112 Z2378 112),Z7169,(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u127 Z3253 127)⟩,⟨⟨Z480,(R (R Z5210 u20 20) u84 84),Z480,Z480⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z6727 u70 70),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R Z2670 u20 20),(R (R Z7451 u98 98) u118 118),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3521⟩,⟨⟨(R u15 Z741 15),(R Z5316 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1770,(R Z6893 u70 70),Z1770,Z1770⟩,⟨Z2912,(R (R Z7736 u44 44) u98 98),Z2912,Z2912⟩,Z3795⟩,⟨⟨Z1071,(R Z5773 u106 106),Z1071,Z1071⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z7000 u70 70) u98 98),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,Z3107,(R (R Z4751 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4839,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1148,(R Z6038 u70 70),Z1148,Z1148⟩,⟨Z2189,Z7038,Z2189,Z2189⟩,(R u63 Z3127 63)⟩,⟨⟨(R u15 Z309 15),(R (R Z5070 u20 20) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1324,(R Z6499 u94 94),Z1324,Z1324⟩,⟨(R u113 Z2528 113),(R Z7233 u44 44),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3318⟩,⟨⟨Z579,(R (R Z5245 u20 20) u84 84),Z579,Z579⟩,⟨Z1504,Z6790,Z1504,Z1504⟩,⟨(R u113 Z2738 113),(R Z7632 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3598⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5514 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1862 104),(R (R Z6922 u70 70) u98 98),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2978,(R (R Z7766 u98 98) u118 118),Z2978,Z2978⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z6090 u70 70),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2276,Z7114,Z2276,Z2276⟩,Z3190⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5127 u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1366,Z6590,Z1366,Z1366⟩,⟨(R u49 Z2547 49),(R Z7278 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3417⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5267 u20 20) u84 84) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1521,(R (R Z6843 u44 44) u98 98),Z1521,Z1521⟩,⟨(R u63 Z2808 63),(R Z7673 u44 44),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3644⟩,⟨⟨(R Z913 u84 84),(R Z5559 u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u38 Z1930 38),(R Z6967 u70 70),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z3013,(R Z7836 u44 44),Z3013,Z3013⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4968 u76 76) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1277,Z6186,Z1277,Z1277⟩,⟨(R Z2345 u111 111),(R Z7140 u44 44),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R (R Z3228 u94 94) u118 118)⟩,⟨⟨(R u65 Z441 65),(R (R Z5196 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,(R Z6710 u118 118),Z1400,Z1400⟩,⟨(R u113 Z2621 113),(R Z7424 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3488⟩,⟨⟨Z710,(R (R (R Z5297 u20 20) u84 84) u106 106),Z710,Z710⟩,⟨(R Z1630 u24 24),(R Z6879 u118 118),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2855,(R Z7702 u94 94),Z2855,Z2855⟩,Z3733⟩,⟨⟨Z1037,(R (R Z5710 u96 96) u106 106),Z1037,Z1037⟩,⟨(R u104 Z2009 104),(R (R (R Z6987 u44 44) u70 70) u94 94),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u127 Z3062 127),(R (R Z4250 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5010 u76 76) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1299,(R Z6410 u98 98),Z1299,Z1299⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7173,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3259 127)⟩,⟨⟨Z502,(R (R Z5219 u20 20) u84 84),Z502,Z502⟩,⟨Z1454,(R Z6737 u94 94),Z1454,Z1454⟩,⟨Z2678,(R Z7484 u118 118),Z2678,Z2678⟩,Z3540⟩,⟨⟨(R u79 Z745 79),(R Z5333 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1800,(R Z6898 u70 70),Z1800,Z1800⟩,⟨(R u49 Z2930 49),(R (R Z7743 u44 44) u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3813⟩,⟨⟨Z1076,(R Z5954 u70 70),Z1076,Z1076⟩,⟨Z2108,(R (R Z7011 u44 44) u70 70),Z2108,Z2108⟩,Z3111,(R Z4761 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4861 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1158 88),(R (R Z6058 u70 70) u94 94),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2217,(R Z7051 u118 118),Z2217,Z2217⟩,(R u127 Z3152 127)⟩,⟨⟨(R u79 Z328 79),(R Z5077 u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1334,(R (R Z6526 u94 94) u118 118),Z1334,Z1334⟩,⟨(R u113 Z2532 113),(R (R Z7243 u44 44) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3324⟩,⟨⟨(R Z590 u44 44),(R (R Z5250 u20 20) u84 84),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1509,(R Z6824 u44 44),Z1509,Z1509⟩,⟨(R u113 Z2745 113),(R Z7642 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5522,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,(R (R Z6935 u70 70) u94 94),Z1871,Z1871⟩,⟨Z2988,(R (R Z7789 u44 44) u118 118),Z2988,Z2988⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),(R (R (R Z4927 u20 20) u76 76) u84 84),(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨Z1247,Z6110,Z1247,Z1247⟩,⟨Z2318,(R (R Z7123 u44 44) u94 94),Z2318,Z2318⟩,Z3196⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z5138 u96 96),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1375,(R Z6622 u118 118),Z1375,Z1375⟩,⟨(R u49 Z2551 49),(R Z7292 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3437⟩,⟨⟨Z671,(R (R Z5272 u20 20) u84 84),Z671,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6851 u44 44),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2820 63),(R (R Z7680 u44 44) u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3654⟩,⟨⟨Z935,(R Z5569 u106 106),Z935,Z935⟩,⟨(R u38 Z1934 38),(R (R Z6972 u70 70) u98 98),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z3017 u106 106),(R (R Z7844 u44 44) u118 118),(R Z3017 u106 106),(R Z3017 u106 106)⟩,(R Z4146 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z4974 u76 76),Z141,Z141⟩,⟨Z1285,(R Z6226 u118 118),Z1285,Z1285⟩,⟨(R u38 Z2356 38),Z7159,(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5201 u20 20) u84 84) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1407,(R Z6718 u70 70),Z1407,Z1407⟩,⟨(R u113 Z2632 113),(R Z7440 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3495⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z5304 u20 20) u84 84),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6883 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2880 u40 40),(R (R Z7724 u44 44) u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3763⟩,⟨⟨Z1051,(R Z5730 u96 96),Z1051,Z1051⟩,⟨(R u112 (R u104 Z2061 104) 112),(R (R Z6991 u70 70) u94 94),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,(R Z3092 u44 44),(R Z4550 u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5034 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1303,Z6438,Z1303,Z1303⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z7191 u94 94),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,(R u63 Z3266 63)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z5224 u20 20) u84 84) u96 96),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1471,(R Z6743 u44 44),Z1471,Z1471⟩,⟨Z2690,(R Z7568 u98 98),Z2690,Z2690⟩,Z3557⟩,⟨⟨(R u79 Z751 79),Z5362,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1815,(R Z6902 u70 70),Z1815,Z1815⟩,⟨(R u113 Z2946 113),(R Z7747 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3826⟩,⟨⟨Z1084,Z5978,Z1084,Z1084⟩,⟨(R Z2134 u106 106),(R Z7023 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3115,(R (R (R Z4773 u20 20) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1165 88),(R (R Z6063 u70 70) u98 98),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2230,(R Z7071 u94 94),Z2230,Z2230⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z341 79),Z5102,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1339 u94 94),(R Z6546 u98 98),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u113 Z2537 113),(R Z7249 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3357⟩,⟨⟨(R u15 Z622 15),(R (R Z5256 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1513,(R (R Z6834 u44 44) u94 94),Z1513,Z1513⟩,⟨(R u38 Z2763 38),(R Z7648 u98 98),(R u38 Z2763 38),(R u38 Z2763 38)⟩,Z3619⟩,⟨⟨(R Z885 u20 20),(R Z5534 u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1887,(R (R Z6941 u44 44) u70 70),Z1887,Z1887⟩,⟨Z2992,(R Z7809 u44 44),Z2992,Z2992⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1259,(R Z6130 u98 98),Z1259,Z1259⟩,⟨Z2328,(R Z7128 u98 98),Z2328,Z2328⟩,Z3200⟩,⟨⟨(R u1 Z415 1),(R Z5150 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1389,Z6670,Z1389,Z1389⟩,⟨(R (R Z2593 u98 98) u118 118),(R (R Z7343 u94 94) u98 98),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3452⟩,⟨⟨Z689,(R (R (R Z5285 u20 20) u84 84) u106 106),Z689,Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6869 u44 44),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2837 127),(R (R Z7688 u94 94) u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3686⟩,⟨⟨Z961,(R Z5598 u96 96),Z961,Z961⟩,⟨(R u38 Z1944 38),(R (R Z6977 u44 44) u70 70),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z3035 63),(R Z7849 u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R (R Z4194 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4980 u76 76) u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1289,Z6302,Z1289,Z1289⟩,⟨(R u38 Z2366 38),(R (R Z7165 u44 44) u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u127 Z3248 127)⟩,⟨⟨Z471,(R (R Z5206 u20 20) u84 84),Z471,Z471⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z6722 u70 70),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2636 113),(R Z7447 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3501⟩,⟨⟨(R u15 Z728 15),(R (R Z5311 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6888 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u88 Z2892 88),(R (R Z7728 u94 94) u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3773⟩,⟨⟨Z1058,(R Z5750 u96 96),Z1058,Z1058⟩,⟨(R u112 (R u104 Z2065 104) 112),(R (R (R Z6996 u44 44) u70 70) u98 98),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,Z3100,(R (R Z4740 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5059 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1307,(R Z6454 u98 98),Z1307,Z1307⟩,⟨(R u49 Z2509 49),Z7198,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z531 15),(R (R Z5232 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1494 u94 94),Z6747,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2697 u84 84),(R Z7584 u94 94),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3566⟩,⟨⟨(R u15 Z761 15),Z5374,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1822,(R Z6908 u70 70),Z1822,Z1822⟩,⟨(R u113 Z2955 113),(R Z7758 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3830⟩,⟨⟨Z1094,Z5998,Z1094,Z1094⟩,⟨Z2144,(R (R Z7028 u44 44) u70 70),Z2144,Z2144⟩,Z3119,(R (R Z4781 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4815 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1129,Z6026,Z1129,Z1129⟩,⟨Z2155,(R Z7033 u70 70),Z2155,Z2155⟩,Z3124⟩,⟨⟨(R u38 Z263 38),(R (R Z5065 u20 20) u84 84),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1318,(R Z6486 u118 118),Z1318,Z1318⟩,⟨(R u113 Z2525 113),Z7226,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z5237 u20 20) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1501,(R Z6774 u44 44),Z1501,Z1501⟩,⟨(R u49 Z2706 49),(R (R Z7595 u98 98) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3591⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5466 u106 106),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u104 Z1850 104),(R Z6917 u70 70),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2966,(R Z7763 u98 98),Z2966,Z2966⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4914 u76 76) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R Z6083 u44 44) u70 70),(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨(R Z2241 u111 111),(R Z7107 u94 94),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3182⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5108 u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1356,(R (R Z6562 u98 98) u118 118),Z1356,Z1356⟩,⟨(R u49 Z2544 49),(R Z7263 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3397⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5263 u20 20) u84 84) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1518,(R Z6839 u98 98),Z1518,Z1518⟩,⟨(R u38 Z2773 38),(R Z7658 u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3639⟩,⟨⟨Z908,Z5543,Z908,Z908⟩,⟨(R Z1922 u102 102),(R (R Z6960 u70 70) u94 94),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3006,(R Z7817 u118 118),Z3006,Z3006⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4945 u76 76) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1267,Z6166,Z1267,Z1267⟩,⟨Z2340,(R Z7134 u98 98),Z2340,Z2340⟩,(R Z3224 u118 118)⟩,⟨⟨(R u65 Z434 65),(R (R Z5193 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,(R Z6695 u118 118),Z1395,Z1395⟩,⟨(R u49 Z2598 49),(R Z7365 u44 44),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3464⟩,⟨⟨Z695,(R (R (R Z5293 u20 20) u84 84) u106 106),Z695,Z695⟩,⟨(R Z1627 u24 24),(R Z6875 u44 44),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u127 Z2849 127),(R (R (R Z7695 u94 94) u98 98) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3719⟩,⟨⟨(R Z967 u84 84),(R Z5662 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2004 104),(R (R Z6983 u70 70) u94 94),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u127 Z3050 127),(R (R Z4216 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5005 u76 76) u96 96) u106 106),Z194,Z194⟩,⟨Z1296,(R Z6342 u118 118),Z1296,Z1296⟩,⟨(R u112 Z2390 112),(R Z7170 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R u127 Z3254 127)⟩,⟨⟨Z483,(R (R (R Z5211 u20 20) u84 84) u96 96),Z483,Z483⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z6728 u70 70),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R Z2671 u20 20),Z7458,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3522⟩,⟨⟨(R u79 Z742 79),Z5317,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1788,(R Z6895 u70 70),Z1788,Z1788⟩,⟨(R u49 Z2920 49),(R Z7737 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3799⟩,⟨⟨Z1072,Z5787,Z1072,Z1072⟩,⟨Z2084,(R (R Z7004 u44 44) u70 70),Z2084,Z2084⟩,Z3108,Z4754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4852 u96 96) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1153 u24 24),(R Z6042 u70 70),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2211 u44 44),Z7041,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u15 Z315 15),(R (R Z5071 u20 20) u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1328,(R Z6503 u94 94),Z1328,Z1328⟩,⟨(R u113 Z2529 113),Z7235,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3319⟩,⟨⟨(R Z587 u44 44),(R (R Z5246 u20 20) u84 84),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1506,(R Z6791 u118 118),Z1506,Z1506⟩,⟨(R u113 Z2739 113),(R (R Z7633 u94 94) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3602⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5519,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1863 104),(R (R Z6927 u44 44) u70 70),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2981,(R Z7767 u98 98),Z2981,Z2981⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R Z6094 u70 70) u118 118),(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨(R u112 Z2285 112),(R Z7116 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3192⟩,⟨⟨(R u104 Z386 104),Z5128,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1369,(R Z6594 u118 118),Z1369,Z1369⟩,⟨(R u49 Z2548 49),(R (R Z7285 u44 44) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3418⟩,⟨⟨(R u79 Z659 79),(R (R Z5269 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1522,(R Z6844 u98 98),Z1522,Z1522⟩,⟨(R u63 Z2811 63),Z7674,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3649⟩,⟨⟨(R Z914 u84 84),Z5563,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u38 Z1931 38),(R (R Z6969 u70 70) u118 118),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z3014 u106 106),Z7837,(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4969 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1280,(R Z6194 u98 98),Z1280,Z1280⟩,⟨Z2348,Z7142,Z2348,Z2348⟩,(R (R Z3229 u94 94) u118 118)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5197 u20 20) u84 84) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,(R Z6713 u70 70),Z1401,Z1401⟩,⟨(R u113 Z2622 113),Z7431,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3489⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z5300 u20 20) u84 84),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z1631 u24 24),Z6880,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2859,(R (R Z7707 u44 44) u94 94),Z2859,Z2859⟩,Z3735⟩,⟨⟨Z1038,(R Z5715 u96 96),Z1038,Z1038⟩,⟨(R u104 Z2010 104),(R (R Z6988 u70 70) u94 94),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u127 Z3063 127),Z4259⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5014 u76 76) u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1300,Z6414,Z1300,Z1300⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7183 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z506 u76 76),(R (R Z5220 u20 20) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1455,(R Z6738 u98 98),Z1455,Z1455⟩,⟨Z2681,(R Z7486 u118 118),Z2681,Z2681⟩,Z3542⟩,⟨⟨(R u79 Z747 79),(R Z5341 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1812,(R (R Z6899 u70 70) u118 118),Z1812,Z1812⟩,⟨(R u49 Z2932 49),(R Z7744 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3814⟩,⟨⟨Z1081,Z5958,Z1081,Z1081⟩,⟨(R Z2130 u106 106),(R Z7012 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3112,(R (R Z4768 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4863,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1159 88),(R (R Z6059 u70 70) u94 94),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2218,Z7052,Z2218,Z2218⟩,(R u127 Z3153 127)⟩,⟨⟨(R u79 Z331 79),Z5078,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1335 u94 94),(R Z6530 u94 94),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u113 Z2533 113),(R Z7244 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3325⟩,⟨⟨(R Z591 u44 44),(R (R (R Z5251 u20 20) u84 84) u106 106),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1510,(R Z6827 u118 118),Z1510,Z1510⟩,⟨(R Z2750 u118 118),(R Z7644 u98 98),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5525 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1873 38),(R (R Z6936 u70 70) u98 98),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2989,(R Z7792 u118 118),Z2989,Z2989⟩,Z3863⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),Z88,Z88⟩,⟨Z1248,Z6118,Z1248,Z1248⟩,⟨Z2319,(R Z7125 u94 94),Z2319,Z2319⟩,Z3197⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z5141 u96 96) u106 106),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1382,Z6626,Z1382,Z1382⟩,⟨(R u113 Z2569 113),(R Z7305 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3439⟩,⟨⟨Z677,(R (R Z5274 u20 20) u84 84),Z677,Z677⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6854 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2826 63),(R Z7683 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3680⟩,⟨⟨(R Z940 u20 20),Z5576,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u38 Z1941 38),(R Z6973 u70 70),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z3018,(R Z7845 u44 44),Z3018,Z3018⟩,(R (R Z4190 u20 20) u84 84)⟩⟩,⟨⟨⟨Z146,(R Z4976 u76 76),Z146,Z146⟩,⟨Z1286,(R Z6254 u98 98),Z1286,Z1286⟩,⟨(R u38 Z2357 38),(R Z7161 u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u65 Z452 65),(R (R Z5202 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1410,(R Z6719 u70 70),Z1410,Z1410⟩,⟨(R u113 Z2633 113),(R (R Z7442 u94 94) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3496⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z5305 u20 20) u84 84),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6884 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2881 u24 24),(R (R (R Z7725 u44 44) u94 94) u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3765⟩,⟨⟨Z1052,(R (R Z5733 u96 96) u106 106),Z1052,Z1052⟩,⟨(R u104 Z2062 104),(R (R Z6992 u70 70) u98 98),(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R Z3094 u44 44),(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5040 u76 76) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1304,(R Z6442 u118 118),Z1304,Z1304⟩,⟨(R u112 (R u104 Z2497 104) 112),(R Z7192 u98 98),(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,(R u63 Z3268 63)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5225 u20 20) u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1490,Z6744,Z1490,Z1490⟩,⟨Z2694,(R Z7576 u118 118),Z2694,Z2694⟩,Z3559⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5363 u96 96),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1817,(R Z6905 u70 70),Z1817,Z1817⟩,⟨(R u113 Z2947 113),(R (R Z7754 u44 44) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3827⟩,⟨⟨Z1085,Z5982,Z1085,Z1085⟩,⟨Z2141,(R (R Z7025 u70 70) u118 118),Z2141,Z2141⟩,Z3116,(R (R Z4774 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4905 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1181,(R Z6066 u70 70),Z1181,Z1181⟩,⟨Z2235,(R Z7072 u98 98),Z2235,Z2235⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z343 79),Z5103,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1340 u94 94),(R (R Z6550 u44 44) u98 98),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u113 Z2538 113),(R (R Z7252 u44 44) u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3359⟩,⟨⟨(R u15 Z634 15),(R (R Z5257 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1514,(R Z6835 u94 94),Z1514,Z1514⟩,⟨(R u38 Z2765 38),(R Z7649 u98 98),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3620⟩,⟨⟨(R Z887 u20 20),(R (R Z5535 u96 96) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1912,(R Z6943 u70 70),Z1912,Z1912⟩,⟨Z2995,(R (R Z7810 u44 44) u118 118),Z2995,Z2995⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4938 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1260,Z6138,Z1260,Z1260⟩,⟨Z2329,(R Z7129 u98 98),Z2329,Z2329⟩,Z3201⟩,⟨⟨(R u1 Z420 1),Z5156,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1390,(R (R Z6682 u44 44) u118 118),Z1390,Z1390⟩,⟨Z2594,(R (R Z7351 u94 94) u118 118),Z2594,Z2594⟩,Z3455⟩,⟨⟨Z690,(R (R Z5289 u20 20) u84 84),Z690,Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6870,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2840 127),(R (R Z7689 u94 94) u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3688⟩,⟨⟨Z963,(R Z5606 u96 96),Z963,Z963⟩,⟨Z1977,(R Z6978 u70 70),Z1977,Z1977⟩,⟨(R u63 Z3036 63),Z7850,(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R (R Z4206 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4984 u76 76) u106 106),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1290,(R Z6306 u94 94),Z1290,Z1290⟩,⟨Z2367,(R Z7166 u44 44),Z2367,Z2367⟩,(R u127 Z3249 127)⟩,⟨⟨Z472,(R (R Z5207 u20 20) u84 84),Z472,Z472⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z6723 u70 70),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2645,(R (R Z7448 u44 44) u98 98),Z2645,Z2645⟩,Z3505⟩,⟨⟨(R u15 Z731 15),(R (R Z5312 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1723 38),(R Z6889 u70 70),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z7730 u94 94) u118 118),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3774⟩,⟨⟨Z1064,(R Z5761 u106 106),Z1064,Z1064⟩,⟨(R u112 (R u104 Z2073 104) 112),(R (R Z6997 u70 70) u98 98),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,Z3101,(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R Z244 u70 70),(R (R Z5060 u20 20) u84 84),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1308,Z6458,Z1308,Z1308⟩,⟨(R u49 Z2511 49),(R Z7200 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z5233 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1495 u94 94),Z6749,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2698 u84 84),(R (R Z7586 u94 94) u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3572⟩,⟨⟨(R u15 Z763 15),Z5379,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1828,(R Z6909 u70 70),Z1828,Z1828⟩,⟨(R u113 Z2956 113),(R (R Z7759 u44 44) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3831⟩,⟨⟨Z1095,Z6006,Z1095,Z1095⟩,⟨Z2145,(R (R (R Z7029 u44 44) u70 70) u118 118),Z2145,Z2145⟩,Z3120,(R (R Z4782 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20619 ok20619)
