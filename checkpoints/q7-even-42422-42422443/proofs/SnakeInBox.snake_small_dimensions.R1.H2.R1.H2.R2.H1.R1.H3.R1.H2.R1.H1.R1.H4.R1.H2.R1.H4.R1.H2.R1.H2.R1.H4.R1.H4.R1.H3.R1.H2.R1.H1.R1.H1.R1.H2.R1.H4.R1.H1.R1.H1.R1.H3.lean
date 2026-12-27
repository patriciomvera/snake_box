import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s38932 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056439) (lf 936823494652854280) (lf 57349)) (node (lf 778267) (lf 12886237248) (lf 134148204068912) (lf 778267)) (node (lf 1135012671898730652) (lf 9298239972726016966702) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 778319) (lf 1098983322371915796) (lf 778319) (lf 778319))) (node (node (lf 13745036271621) (lf 3178789) (lf 801722100888240148) (lf 13745036271621)) (node (lf 3825524745) (lf 7084369458605781860368) (lf 3825524745) (lf 3825524745)) (node (lf 13960265864) (lf 116560715481146) (lf 13960265864) (lf 13960265864)) (node (lf 16040960235) (lf 882810541734133802) (lf 16040960235) (lf 16040960235))) (node (node (lf 44533509398537) (lf 3211601) (lf 111055640854564) (lf 44533509398537)) (node (lf 7583703057) (lf 1080963973643681816) (lf 7583703057) (lf 7583703057)) (node (lf 118211795902611) (lf 963883576398102606) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986896979) (lf 882808887433527356) (lf 7986896979) (lf 7986896979))) (node (node (lf 1677910037) (lf 3359103) (lf 936839988938145830) (lf 1677910037)) (node (lf 4362543159) (lf 105563585773596) (lf 4362543159) (lf 4362543159)) (node (lf 5839167513) (lf 860268902083624972) (lf 5839167513) (lf 5839167513)) (node (lf 1153058410315284664) (lf 1099000918584492112) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1204359) (lf 8658034801) (lf 882780300735184904) (lf 1204359)) (node (lf 1564815) (lf 16644595832) (lf 9003001997752602951730) (lf 1564815)) (node (lf 141300197728441) (lf 1080969471201902644) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925349) (lf 105015977410596) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 3227955) (lf 6936804515414115024916) (lf 13624254603)) (node (lf 58827831894059) (lf 9664462864) (lf 58827831894059) (lf 58827831894059)) (node (lf 1053962173196812426) (lf 12885688384) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104396091627) (lf 122607894986800) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 936836693155233928) (lf 3178845) (lf 882806686598234148) (lf 936836693155233928)) (node (lf 8929061901273685835922) (lf 14362001432) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852433491) (lf 9150566962934502342742) (lf 7852433491) (lf 7852433491)) (node (lf 2007157) (lf 909834889686761540) (lf 2007157) (lf 2007157))) (node (node (lf 14698127515) (lf 100066497314840) (lf 882803388063301680) (lf 14698127515)) (node (lf 12886417590) (lf 7896161312436369653788) (lf 12886417590) (lf 12886417590)) (node (lf 50033349713947) (lf 882782499154460684) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846250171) (lf 134155384815720) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 936825693676011532) (lf 4630618117)) (node (lf 12953329809) (lf 79168327057424) (lf 9003002003250161090620) (lf 12953329809)) (node (lf 1459221260487139394) (lf 1080980466318344244) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7047258149) (lf 122610311200804) (lf 7047258149) (lf 7047258149))) (node (node (lf 86321394720907) (lf 3277117) (lf 8707800032884510294036) (lf 86321394720907)) (node (lf 15906201741) (lf 85765396856856) (lf 15906201741) (lf 15906201741)) (node (lf 131405532717199) (lf 9150666030031676768320) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194319) (lf 129749620613168) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161240211) (lf 3342691) (lf 1098989367538040868) (lf 14161240211)) (node (lf 64325255864341) (lf 1117010363385823256) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327672045589) (lf 122608163479612) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664461525) (lf 1099000917779185732) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 85837127663781805736280084) (lf 837759151358033948) (lf 1098979471933243440) (lf 85837127663781805736280084)) (node (lf 138001394393243) (lf 819750793317351470) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029609626) (lf 860278798225293332) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245757) (lf 8117233999950018412552) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 4764917767) (lf 3178773) (lf 990868890815528972) (lf 4764917767)) (node (lf 88859811120685952352403462) (lf 783705503489703952) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430101703) (lf 117659958689846) (lf 14430101703) (lf 14430101703)) (node (lf 16040911047) (lf 1004403883113906214) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956875) (lf 3211591) (lf 936839987327189028) (lf 9731956875)) (node (lf 91277957943849737030778894) (lf 1080959575597105176) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16174948559) (lf 14362083414) (lf 16174948559) (lf 16174948559)) (node (lf 62129454063665) (lf 97863514972210) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 85771907383428) (lf 3539315) (lf 891803990382477350) (lf 85771907383428)) (node (lf 101717107957911) (lf 864776894657495068) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 1004410478170505224) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880247) (lf 1004417079669555274) (lf 16577880247) (lf 16577880247))) (node (node (lf 103914386137229) (lf 10939531316) (lf 936859778536783920) (lf 103914386137229)) (node (lf 35738221977629) (lf 113261375242286) (lf 35738221977629) (lf 35738221977629)) (node (lf 12839492374438441861148) (lf 1004411578487455764) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9335178535360133824700) (lf 1098953083654012936) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 548869) (lf 2023663) (lf 1062924286098276360) (lf 548869)) (node (lf 1319067) (lf 105559559266368) (lf 828760194950823986) (lf 1319067)) (node (lf 516151) (lf 954863182198259764) (lf 516151) (lf 516151)) (node (lf 6510321745) (lf 91265840758820) (lf 6510321745) (lf 6510321745))) (node (node (lf 9731907717) (lf 3326245) (lf 909808493555744788) (lf 9731907717)) (node (lf 3288637449) (lf 102264245534736) (lf 3288637449) (lf 3288637449)) (node (lf 50033081278475) (lf 136351925076026) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943819) (lf 1004413778987139114) (lf 16040943819) (lf 16040943819))) (node (node (lf 82209907429036952849055752) (lf 3195219) (lf 6979715108) (lf 82209907429036952849055752)) (node (lf 63225878470707) (lf 963872580610506776) (lf 63225878470707) (lf 63225878470707)) (node (lf 133605361377491) (lf 8043744303011894837332) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 1004413780195098684) (lf 7718199347) (lf 7718199347))) (node (node (lf 3825410069) (lf 3506559) (lf 1098969576328986662) (lf 3825410069)) (node (lf 66524279136281) (lf 864776896805077020) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120967253) (lf 76972189581324) (lf 8120967253) (lf 8120967253)) (node (lf 2056315) (lf 115455701016658) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1335435) (lf 8657969217) (lf 945830695518486536) (lf 1335435)) (node (lf 2214830105) (lf 963886879429279828) (lf 7453331383668640809016) (lf 2214830105)) (node (lf 9445602264933595545760) (lf 14362001460) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990887) (lf 122608700391460) (lf 1990887) (lf 1990887))) (node (node (lf 13624369291) (lf 3424565) (lf 8707691946493453205524) (lf 13624369291)) (node (lf 12550791339) (lf 8855364976076177129488) (lf 12550791339) (lf 12550791339)) (node (lf 61028331806795) (lf 7896161332227578953792) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175177957) (lf 107764957872176) (lf 16175177957) (lf 16175177957))) (node (node (lf 3422724115) (lf 3342685) (lf 1098979471933243428) (lf 3422724115)) (node (lf 64325255864371) (lf 16643981336) (lf 64325255864371) (lf 64325255864371)) (node (lf 51132995624981) (lf 9150666042126304673878) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727329169461) (lf 945863680263340100) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14698111115) (lf 548888) (lf 97863514603568) (lf 14698111115)) (node (lf 16644571321) (lf 9150539909450900865052) (lf 16644571321) (lf 16644571321)) (node (lf 138003542139091) (lf 909804096918732812) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732019293) (lf 630578717843881992) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 9463472261) (lf 3326211) (lf 747674510937079820) (lf 9463472261)) (node (lf 352291) (lf 954842291477086224) (lf 8707800059272789360708) (lf 352291)) (node (lf 11953940565910645915652) (lf 1080981565829988404) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852564549) (lf 129755190755364) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731940485) (lf 3440961) (lf 990873288862040084) (lf 9731940485)) (node (lf 15839084684) (lf 954848888546885656) (lf 15839084684) (lf 15839084684)) (node (lf 8781650092566125297806) (lf 117661569302606) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911055) (lf 860288695843356722) (lf 16040911055) (lf 16040911055))) (node (node (lf 46731190509587) (lf 3309929) (lf 1098992666072973348) (lf 46731190509587)) (node (lf 64324987297813) (lf 1117012562409111576) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330785941) (lf 630578720997998600) (lf 121510330785941) (lf 121510330785941)) (node (lf 1117027414004498644) (lf 945864779774967878) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 86322065875085) (lf 89620667432988) (lf 990895278289027120) (lf 86322065875085)) (node (lf 7010609527555859234970) (lf 954858784151732270) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057755) (lf 122605479002132) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719069) (lf 765686706262540296) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 10134560903) (lf 3326229) (lf 828743699055018004) (lf 10134560903)) (node (lf 819750800901554310) (lf 7822203192758487072784) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14430036103) (lf 8855392018564662329398) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 1004413778718703654) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745222795) (lf 3342663) (lf 1062940778772611108) (lf 11745222795)) (node (lf 1071961176664260774) (lf 105557411659800) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 14630518874) (lf 1728595) (lf 1728595)) (node (lf 111225898279994892218925104) (lf 1004406083345154104) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 954848892909928580) (lf 3252619) (lf 91266444820518) (lf 954848892909928580)) (node (lf 100617327796375) (lf 85768349843484) (lf 100617327796375) (lf 100617327796375)) (node (lf 7986667591) (lf 1004413776705437704) (lf 7986667591) (lf 7986667591)) (node (lf 9150697582724241866934) (lf 111057654505546) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6936696433977169445004) (lf 12215148598) (lf 945870276460675120) (lf 6936696433977169445004)) (node (lf 11658900736126696767540) (lf 11677728814) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 139103053766813) (lf 1004417076045676564) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056879) (lf 6936723444023752441864) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 155659) (lf 1958079) (lf 801715507442368520) (lf 155659)) (node (lf 1826977) (lf 14362001443) (lf 8117414167024857743410) (lf 1826977)) (node (lf 1564855) (lf 12482723892) (lf 1564855) (lf 1564855)) (node (lf 942181) (lf 4228251684) (lf 942181) (lf 942181))) (node (node (lf 1812045835) (lf 3244331) (lf 81370840170516) (lf 1812045835)) (node (lf 7046733833) (lf 864770299735310352) (lf 7046733833) (lf 7046733833)) (node (lf 12175328519691862294538) (lf 8855401027962940342330) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15772246187) (lf 93465468461098) (lf 15772246187) (lf 15772246187))) (node (node (lf 88520417976457) (lf 3424599) (lf 846774590507466788) (lf 88520417976457)) (node (lf 102816619585683) (lf 954868679756480536) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206034056162730178) (lf 8855419056655101018196) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662547) (lf 990895278490615868) (lf 16443662547) (lf 16443662547))) (node (node (lf 3959660571) (lf 819744752043212816) (lf 909820588183650346) (lf 3959660571)) (node (lf 3825639449) (lf 116558702215196) (lf 3825639449) (lf 3825639449)) (node (lf 1549304248956272724) (lf 765688908842614796) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8255135803) (lf 120953259155548) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 7158066364012550996100) (lf 17249050817) (lf 666609713080860684) (lf 7158066364012550996100)) (node (lf 2214797329) (lf 1080981569252753494) (lf 9002857885863061717048) (lf 2214797329)) (node (lf 581699) (lf 16643981364) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 111057050353700) (lf 1925283) (lf 1925283))) (node (node (lf 15944059559947) (lf 3473719) (lf 846758100785922068) (lf 15944059559947)) (node (lf 15772115115) (lf 963849491537641488) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644899552838074382) (lf 9298113881832055013440) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 122608834625584) (lf 1957999) (lf 1957999))) (node (node (lf 5570453523) (lf 3473761) (lf 103361072824356) (lf 5570453523)) (node (lf 29140480991253) (lf 1117005965339246616) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241820741) (lf 1117012562409160794) (lf 6241820741) (lf 6241820741)) (node (lf 112434676543674628493180980) (lf 1004423676336767044) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 15944730714125) (lf 117660831105048) (lf 882806686598234160) (lf 15944730714125)) (node (lf 67623924949035) (lf 8855401011470265925660) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003542139035) (lf 990868890211549196) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727329235005) (lf 630578721601978376) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 13221601413) (lf 3244301) (lf 882782497342357516) (lf 13221601413)) (node (lf 1466531) (lf 1116971880478343184) (lf 1062957271447568452) (lf 1466531)) (node (lf 1026937276495052932) (lf 131948912312372) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676933) (lf 134148203995172) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 3547567) (lf 765703198936973348) (lf 1171471)) (node (lf 1433647) (lf 1080949679992307736) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 136353267253326) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 882803389875388466) (lf 1974385) (lf 1974385))) (node (node (lf 46732801187861) (lf 3260781) (lf 129749620686884) (lf 46732801187861)) (node (lf 93091568025198314593222676) (lf 138546787385368) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134705007206597) (lf 122604673597448) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147479) (lf 108864469794886) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506572230797) (lf 11678277678) (lf 891820483057057840) (lf 121506572230797)) (node (lf 9224227823600260169882) (lf 100067235512366) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605853) (lf 860288693830090772) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664527069) (lf 846751500763168776) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13355835527) (lf 3473693) (lf 936830091722522644) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 837748699420852240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027382981) (lf 9150666024534118629430) (lf 14027382981) (lf 14027382981)) (node (lf 8121098345) (lf 1004423674323501094) (lf 8121098345) (lf 8121098345))) (node (node (lf 13892968591) (lf 3260747) (lf 882798990016725028) (lf 13892968591)) (node (lf 4362477615) (lf 119852807651352) (lf 4362477615) (lf 4362477615)) (node (lf 50033618214931) (lf 16107044960) (lf 50033618214931) (lf 50033618214931)) (node (lf 140753663541484) (lf 1004413779926663224) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5838675991) (lf 3539321) (lf 801732000116785190) (lf 5838675991)) (node (lf 9076653869361651925142) (lf 819740900531290140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 990866691188293640) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131065) (lf 1099000918181838922) (lf 8121131065) (lf 8121131065))) (node (node (lf 8117414155484147122316) (lf 100066497658934) (lf 1098992666072973360) (lf 8117414155484147122316)) (node (lf 139101174472891) (lf 7896161322331974303790) (lf 139101174472891) (lf 139101174472891)) (node (lf 1135028616763703452) (lf 990873288258060308) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1007711) (lf 747672311913824264) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 1204357) (lf 8658067577) (lf 828737105206640648) (lf 1204357)) (node (lf 1826971) (lf 786467) (lf 909824988243640370) (lf 1826971)) (node (lf 96718788228421268288241696) (lf 1135009369000722484) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 876611) (lf 97862910623780) (lf 876611) (lf 876611))) (node (node (lf 5033517067) (lf 3359023) (lf 7231925398996240449556) (lf 5033517067)) (node (lf 7046897673) (lf 113259361976336) (lf 7046897673) (lf 7046897673)) (node (lf 129207314768011) (lf 113262583201856) (lf 129207314768011) (lf 129207314768011)) (node (lf 1639371844329750628) (lf 122607492284464) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 720655664502898824) (lf 3277145) (lf 990889780730806308) (lf 720655664502898824)) (node (lf 837769598262853778) (lf 1116998268757737496) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8929206034056095482002) (lf 9150666041026793046100) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 1062952873400983612) (lf 16846315731) (lf 16846315731))) (node (node (lf 6107389979) (lf 927831143100301328) (lf 6936777505910978658346) (lf 6107389979)) (node (lf 8120705081) (lf 131951865233436) (lf 8120705081) (lf 8120705081)) (node (lf 1549304248956256280) (lf 1004400582834143244) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16980598971) (lf 1099000919389798492) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2483101701) (lf 1157563659344281792) (lf 76969035464716) (lf 2483101701)) (node (lf 6509830161) (lf 136350381572192) (lf 1062950674377801784) (lf 6509830161)) (node (lf 1630403) (lf 1080977167783411764) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 115461539381284) (lf 1876069) (lf 1876069))) (node (node (lf 1206973497100812292) (lf 3440955) (lf 9002893894868871446548) (lf 1206973497100812292)) (node (lf 129205167022219) (lf 1116971880478933008) (lf 129205167022219) (lf 129205167022219)) (node (lf 131405666967751) (lf 8855419045659984740416) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584210991) (lf 122609505796144) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 3162467) (lf 107759119400996) (lf 14161191059)) (node (lf 33538930286613) (lf 1080980466318344216) (lf 33538930286613) (lf 33538930286613)) (node (lf 5704818709) (lf 14965792804) (lf 5704818709) (lf 5704818709)) (node (lf 139104664576213) (lf 1062957277017636932) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 33537050976269) (lf 136350381572120) (lf 945857082320945200) (lf 33537050976269)) (node (lf 103916399648939) (lf 1080949679992864796) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003407790235) (lf 1099000914021089292) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672121417788) (lf 6567707497755597504520) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1543577607) (lf 3408145) (lf 990868890009862156) (lf 1543577607)) (node (lf 3691307015) (lf 85771570872336) (lf 990906274210873424) (lf 3691307015)) (node (lf 12027664488512300269574) (lf 7822284278442500816950) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449944167) (lf 122606686961702) (lf 7449944167) (lf 7449944167))) (node (node (lf 5301739535) (lf 3260741) (lf 846767993437601828) (lf 5301739535)) (node (lf 61026049810471) (lf 11677319192) (lf 61026049810471) (lf 61026049810471)) (node (lf 1513271053890756686) (lf 131955623329876) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084186217) (lf 936846585403932722) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 83418980840616371454885892) (lf 3457393) (lf 801731996492890150) (lf 83418980840616371454885892)) (node (lf 93696104730989123407855654) (lf 783712100559470620) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653364932) (lf 801715506838388744) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712130791) (lf 1062972120894373958) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506840682645) (lf 1335348) (lf 107759119401008) (lf 121506840682645)) (node (lf 68723839311931) (lf 7896071250339426730030) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556701) (lf 882810540257738772) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345131228) (lf 945830694041714696) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 7305658333200028598407) (lf 3408159) (lf 747678905225494548) (lf 7305658333200028598407)) (node (lf 7046750245) (lf 963849490866274320) (lf 7046750245) (lf 7046750245)) (node (lf 13960265924) (lf 8043645209526441345082) (lf 13960265924) (lf 13960265924)) (node (lf 8255283307) (lf 1098983323579875366) (lf 8255283307) (lf 8255283307))) (node (node (lf 18143082815497) (lf 3457359) (lf 101158828245028) (lf 18143082815497)) (node (lf 62126769446959) (lf 138546787024920) (lf 62126769446959) (lf 62126769446959)) (node (lf 102158438020455122562727954) (lf 138554572243056) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753663525072) (lf 122607895380024) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 12282159239) (lf 3391869) (lf 828753597881057318) (lf 12282159239)) (node (lf 35737953558581) (lf 837755299040804892) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553853078) (lf 122604674154504) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775554745) (lf 1004423677142073424) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 270351) (lf 12483584058) (lf 120953259130928) (lf 270351)) (node (lf 12953559197) (lf 963865984212058158) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 122605479460884) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 846751500763267080) (lf 2105591) (lf 2105591)))))) (node (node (node (node (node (lf 90117) (lf 2056431) (lf 945830694041813000) (lf 90117)) (node (lf 188431) (lf 13087801408) (lf 1099008059235991600) (lf 188431)) (node (lf 1564735) (lf 837769590141796404) (lf 1564735) (lf 1564735)) (node (lf 1827035) (lf 1099000914557960212) (lf 1827035) (lf 1827035))) (node (node (lf 1677860873) (lf 3227941) (lf 828743699055116308) (lf 1677860873)) (node (lf 7046897703) (lf 100065222246416) (lf 7046897703) (lf 7046897703)) (node (lf 13960249480) (lf 117660227125306) (lf 13960249480) (lf 13960249480)) (node (lf 16846266603) (lf 882798991828877354) (lf 16846266603) (lf 16846266603))) (node (node (lf 82209907429028706310520840) (lf 3244369) (lf 114354578391076) (lf 82209907429028706310520840)) (node (lf 62126769446929) (lf 1116992771199516696) (lf 62126769446929) (lf 62126769446929)) (node (lf 133605361361107) (lf 9150548944137946316878) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986896947) (lf 1004410481660166204) (lf 7986896947) (lf 7986896947))) (node (node (lf 1677910025) (lf 3383707) (lf 945847188192903206) (lf 1677910025)) (node (lf 35737953558553) (lf 7822284264148849655836) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120967255) (lf 666609717040283660) (lf 8120967255) (lf 8120967255)) (node (lf 136905708437688) (lf 990907373118521426) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 1335431) (lf 8658034785) (lf 9002893888271801679880) (lf 1335431)) (node (lf 1826959) (lf 16912769148) (lf 1062947375842918450) (lf 1826959)) (node (lf 141300197728417) (lf 1116998268757737524) (lf 141300197728417) (lf 141300197728417)) (node (lf 1990885) (lf 122608163455012) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 3309875) (lf 7231952420594004721684) (lf 11476787339)) (node (lf 10994736881380318601250) (lf 131951059927056) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8634058124478159274122) (lf 131954281152576) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177963) (lf 105015977410608) (lf 16175177963) (lf 16175177963))) (node (node (lf 936836693155217544) (lf 3244381) (lf 936849882931986468) (lf 936836693155217544)) (node (lf 33538930286643) (lf 14630469656) (lf 33538930286643) (lf 33538930286643)) (node (lf 5704933397) (lf 1080981565830070358) (lf 5704933397) (lf 5704933397)) (node (lf 68727329415221) (lf 909834883244310596) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12550627475) (lf 105564055535640) (lf 909824986230177840) (lf 12550627475)) (node (lf 136352328261814) (lf 8043735265026314502172) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961242) (lf 1004410478438940684) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 1099008066416705644) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2483200005) (lf 3260675) (lf 76972793561100) (lf 2483200005)) (node (lf 105563922071696) (lf 819734300642705424) (lf 1098981670956892220) (lf 105563922071696)) (node (lf 1459212463387459588) (lf 1135023662652096564) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7852630117) (lf 12818645028) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731940491) (lf 3350935) (lf 9002947938064399990804) (lf 9731940491)) (node (lf 15906349197) (lf 837755296490422296) (lf 15906349197) (lf 15906349197)) (node (lf 131405532684431) (lf 9298239982621621616704) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194287) (lf 129757338239024) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161436819) (lf 3178857) (lf 990906273405468708) (lf 14161436819)) (node (lf 33538661720085) (lf 1135024762163740696) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327135043605) (lf 107764958093380) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513108) (lf 909835982755938374) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 85837127663781805736280076) (lf 864780749122306076) (lf 882808885621522480) (lf 85837127663781805736280076)) (node (lf 102816351084699) (lf 837765192095268910) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 747678908379611156) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067180253) (lf 666607518621007880) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4765048839) (lf 3227925) (lf 747678904554389524) (lf 4765048839)) (node (lf 100617059360903) (lf 7084333429808762830864) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503843527) (lf 12214599734) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 882796792805621798) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956871) (lf 3227975) (lf 945847186716147748) (lf 9731956871)) (node (lf 96218744414351) (lf 1116988373152940056) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448465) (lf 131955757547606) (lf 14027448465) (lf 14027448465)) (node (lf 111225344864161882050265136) (lf 122607492726834) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 954848892909928580) (lf 3178869) (lf 936839987327270950) (lf 954848892909928580)) (node (lf 135802102669491) (lf 10469408796) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653250196) (lf 891787499385962504) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577781975) (lf 1004418179181199434) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572181645) (lf 131952334995508) (lf 990902974870536240) (lf 121506572181645)) (node (lf 68723839311925) (lf 116559910174766) (lf 68723839311925) (lf 68723839311925)) (node (lf 12839492374438441811996) (lf 909808494965243924) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445872510601273245884) (lf 747672308155727880) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 90119) (lf 2023647) (lf 1098953083654111240) (lf 90119)) (node (lf 1319063) (lf 1080969474624847936) (lf 8707691962986127622194) (lf 1319063)) (node (lf 516143) (lf 100062001020980) (lf 516143) (lf 516143)) (node (lf 106390194929471084095471648) (lf 122606686879780) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 79174032212100) (lf 3162407) (lf 936830091722620948) (lf 79174032212100)) (node (lf 7046832165) (lf 7822257235954015617040) (lf 7046832165) (lf 7046832165)) (node (lf 12175328519692063694914) (lf 138550948364346) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943787) (lf 936842187357421610) (lf 16040943787) (lf 16040943787))) (node (node (lf 79724190736521) (lf 3227987) (lf 129749620228132) (lf 79724190736521)) (node (lf 92484965266054652776169490) (lf 1080966172666970136) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 120410953375891) (lf 963886874932985940) (lf 120410953375891) (lf 120410953375891)) (node (lf 111830139851395719213236274) (lf 936852082962071612) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3825410057) (lf 3539327) (lf 828755793683021866) (lf 3825410057)) (node (lf 4362543157) (lf 8855301932278463594524) (lf 4362543157) (lf 4362543157)) (node (lf 6510256153) (lf 122604942032908) (lf 6510256153) (lf 6510256153)) (node (lf 8389615707) (lf 122609640210514) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1597579) (lf 8657838145) (lf 990866691792273416) (lf 1597579)) (node (lf 2214830097) (lf 116559172075604) (lf 7674692312553558081592) (lf 2214830097)) (node (lf 1153027620231151776) (lf 14630469684) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892547) (lf 108864469516324) (lf 1892547) (lf 1892547))) (node (node (lf 13624500363) (lf 3359031) (lf 9002839851673342902292) (lf 13624500363)) (node (lf 11745452171) (lf 8855391997673941401616) (lf 11745452171) (lf 11745452171)) (node (lf 61028197556295) (lf 954868680561950784) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980517101) (lf 107758515421232) (lf 16980517101) (lf 16980517101))) (node (node (lf 5570207763) (lf 3318163) (lf 882808885621522468) (lf 5570207763)) (node (lf 33538661834789) (lf 16912449560) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327135158341) (lf 9298239994716249522262) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582389332) (lf 1004418178778546244) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14698373275) (lf 1597464) (lf 1062947375842476080) (lf 14698373275)) (node (lf 1531963) (lf 9298113862040845713436) (lf 1531963) (lf 1531963)) (node (lf 121510733439131) (lf 936825694683004940) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926889492541) (lf 6936606350433440595976) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 10000343173) (lf 3457287) (lf 801717702841729036) (lf 10000343173)) (node (lf 417827) (lf 963849490866044944) (lf 8117513256112264724548) (lf 417827)) (node (lf 15369674949) (lf 1135024762163740724) (lf 15369674949) (lf 15369674949)) (node (lf 7852564517) (lf 129749620613156) (lf 7852564517) (lf 7852564517))) (node (node (lf 10537279629) (lf 3473729) (lf 9003001981259928535060) (lf 10537279629)) (node (lf 129754989936780) (lf 963856087935844376) (lf 129754989936780) (lf 129754989936780)) (node (lf 8781650092566125265038) (lf 119860592590926) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911023) (lf 1004403883919212594) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004497941) (lf 3178861) (lf 115455700910116) (lf 29139004497941)) (node (lf 93089501971846011145191444) (lf 1135026961187029016) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470319301) (lf 666607518017028104) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135041812513980628) (lf 1004418178912763974) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 103914386186389) (lf 85768349966364) (lf 103361072824368) (lf 103914386186389)) (node (lf 9224227824150620029098) (lf 95663954493486) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555816989) (lf 860285395295158292) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719037) (lf 74770012209160) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11208302727) (lf 3424537) (lf 846758097832935444) (lf 11208302727)) (node (lf 1035927981531652258) (lf 783705506442493968) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15503777927) (lf 963870382258569270) (lf 15503777927) (lf 15503777927)) (node (lf 1108016365720617126) (lf 1004417077253636134) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13892706443) (lf 3162443) (lf 1098969576328445988) (lf 13892706443)) (node (lf 1071961176664260750) (lf 426008) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 50033618231379) (lf 131956025983066) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507192107217) (lf 1004410481391730744) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 116558702747780) (lf 3375481) (lf 1062940778772693030) (lf 116558702747780)) (node (lf 135801968418983) (lf 1080949679992504348) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 936823495659749384) (lf 65426780905495) (lf 65426780905495)) (node (lf 2039929) (lf 122609103339594) (lf 2039929) (lf 2039929))) (node (node (lf 8117288054694580748428) (lf 927841589735833654) (lf 990906273405468720) (lf 8117288054694580748428)) (node (lf 11658900734477227950108) (lf 131953073193006) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 139103053717661) (lf 945837291984273428) (lf 139103053717661) (lf 139103053717661)) (node (lf 1056863) (lf 7231871349203642138632) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1827007) (lf 9002812823478508863496) (lf 77978150488493595035746308)) (node (lf 1269911) (lf 14362632278) (lf 846774593460338738) (lf 1269911)) (node (lf 1564847) (lf 954865381221548084) (lf 1564847) (lf 1564847)) (node (lf 876647) (lf 12818186276) (lf 876647) (lf 876647))) (node (node (lf 2885787659) (lf 3260715) (lf 1062930883168043028) (lf 2885787659)) (node (lf 3825606665) (lf 8855301925681393827856) (lf 3825606665) (lf 3825606665)) (node (lf 99740291233317385788735498) (lf 1080966172667281466) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941613) (lf 122606955855914) (lf 1941613) (lf 1941613))) (node (node (lf 114908697043081) (lf 3178841) (lf 882803388063301668) (lf 114908697043081)) (node (lf 133603213631667) (lf 963875879145439256) (lf 133603213631667) (lf 133603213631667)) (node (lf 8043744303020015894674) (lf 9150566961834990714964) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662515) (lf 1004423675799896124) (lf 16443662515) (lf 16443662515))) (node (node (lf 6107144219) (lf 837759150552727568) (lf 936842186350526506) (lf 6107144219)) (node (lf 8120639541) (lf 117658213859356) (lf 8120639541) (lf 8120639541)) (node (lf 1549291054145634328) (lf 122604942131212) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980599027) (lf 122610311299164) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1089541) (lf 17249018097) (lf 666609713886167052) (lf 1089541)) (node (lf 4362346521) (lf 1117010366271782998) (lf 9002893914660080746552) (lf 4362346521)) (node (lf 614467) (lf 16912449588) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 122609103093796) (lf 1990851) (lf 1990851))) (node (node (lf 15944059559941) (lf 3522871) (lf 9002857866071852417044) (lf 15944059559941)) (node (lf 15771984011) (lf 9150548910053085855760) (lf 15771984011) (lf 15771984011)) (node (lf 114912858300615) (lf 963875879816708160) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211051) (lf 122609103093808) (lf 7584211051) (lf 7584211051))) (node (node (lf 10134659219) (lf 3490145) (lf 1098981670956531748) (lf 10134659219)) (node (lf 64324987412517) (lf 963886874261880856) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852499029) (lf 1117024657037197408) (lf 7852499029) (lf 7852499029)) (node (lf 112434676557187076642734132) (lf 107764958167108) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 51129237069845) (lf 119857706909720) (lf 891813885987192880) (lf 51129237069845)) (node (lf 94905178124558541550665770) (lf 981870487116922908) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138003407855819) (lf 76972794044428) (lf 138003407855819) (lf 138003407855819)) (node (lf 68726792364093) (lf 666607514057605128) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13221666949) (lf 3293453) (lf 891789696731316236) (lf 13221666949)) (node (lf 10773348927598900822020) (lf 1134986279256260624) (lf 9003074065242245660740) (lf 10773348927598900822020)) (node (lf 1630279) (lf 138546787385396) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 134155384815652) (lf 16443547845) (lf 16443547845))) (node (node (lf 1140973579) (lf 3178821) (lf 91262686642212) (lf 1140973579)) (node (lf 26941189349415) (lf 1134992876326060056) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750412305) (lf 117661971955796) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856946281) (lf 1004410480989077554) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 83418980732527781374738436) (lf 3309933) (lf 134148204068900) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 1117024657037197336) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 1004393985495842824) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147447) (lf 108858631249990) (lf 8121147447) (lf 8121147447))) (node (node (lf 121508719730843) (lf 100066497314868) (lf 936856480001851440) (lf 121508719730843)) (node (lf 1548349) (lf 102266258800686) (lf 1548349) (lf 1548349)) (node (lf 68725987057749) (lf 828743701672427540) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664527037) (lf 882780298319003656) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11208417415) (lf 3490077) (lf 990873288056274964) (lf 11208417415)) (node (lf 3288653861) (lf 864770297587728400) (lf 3288653861) (lf 3288653861)) (node (lf 13356277897) (lf 105565599039546) (lf 13356277897) (lf 13356277897)) (node (lf 13282196226605860044900) (lf 91266445205542) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 7600842263877932630150) (lf 3293515) (lf 909820588183601188) (lf 7600842263877932630150)) (node (lf 3288719377) (lf 6442876952) (lf 3288719377) (lf 3288719377)) (node (lf 102158438020456222141603906) (lf 16643981408) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507124990160) (lf 945860937456959544) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 5838921751) (lf 3187075) (lf 9002812839971183280166) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 7084387479601361141788) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951430) (lf 1004423672310235144) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8658034793) (lf 945870277333106768) (lf 8658034793) (lf 8658034793))) (node (node (lf 8117414157133615890572) (lf 1080963977066709046) (lf 990907372917112880) (lf 8117414157133615890572)) (node (lf 12685107357) (lf 954858784957300782) (lf 12685107357) (lf 12685107357)) (node (lf 138553297944732) (lf 1004423673115541524) (lf 138553297944732) (lf 138553297944732)) (node (lf 974959) (lf 9002758780282980319240) (lf 974959) (lf 974959))))) (node (node (node (node (lf 1335429) (lf 8658067569) (lf 9002839845076273135624) (lf 1335429)) (node (lf 1237135) (lf 1335392) (lf 936846586007912498) (lf 1237135)) (node (lf 96718788228421268288176160) (lf 12885426228) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 876579) (lf 122607492284452) (lf 876579) (lf 876579))) (node (node (lf 9597722763) (lf 3408175) (lf 7674647256766074994708) (lf 9597722763)) (node (lf 10920940896786848202760) (lf 116557896908816) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 1053962173398212802) (lf 116561118134336) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1639378441600868458) (lf 101159298072624) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 7674566190327676371080) (lf 3293529) (lf 97863514603556) (lf 7674566190327676371080)) (node (lf 1089973376620322978) (lf 1135012667535654936) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1744981) (lf 9298239993616737894484) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 1099000917242314812) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537361555) (lf 89619862126608) (lf 801734199140040746) (lf 10537361555)) (node (lf 66524816023577) (lf 136349911810076) (lf 66524816023577) (lf 66524816023577)) (node (lf 1794139) (lf 1004403881369075724) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 129749620686943) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 4630585349) (lf 3162371) (lf 801717702841630732) (lf 4630585349)) (node (lf 6510092321) (lf 1117024657037197347) (lf 9002893916859104002108) (lf 6510092321)) (node (lf 1663171) (lf 963886874261880884) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 115455096930340) (lf 7315726437) (lf 7315726437))) (node (node (lf 1206980094371930122) (lf 3506491) (lf 909808495569223700) (lf 1206980094371930122)) (node (lf 8633913991695749628042) (lf 1134986279256850448) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912858267791) (lf 1080969471202164800) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449731119) (lf 122609640030256) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 3195235) (lf 1062957271447273508) (lf 12013723795)) (node (lf 64325524332597) (lf 981902372551442456) (lf 64325524332597) (lf 64325524332597)) (node (lf 7852433429) (lf 122606687084582) (lf 7852433429) (lf 7852433429)) (node (lf 139104933028069) (lf 1062957271447494724) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 51129237020685) (lf 138549404860440) (lf 990893079265738800) (lf 51129237020685)) (node (lf 103916399648923) (lf 1116978477548699676) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675210) (lf 105013292859412) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792886373586534460) (lf 6789068426640514777096) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2617319431) (lf 3457297) (lf 76972793659404) (lf 2617319431)) (node (lf 30239724199943) (lf 7822122127965194256400) (lf 9003002014245277368400) (lf 30239724199943)) (node (lf 12027736546106338197510) (lf 9150449851752004452406) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274567) (lf 860285396503117862) (lf 7047274567) (lf 7047274567))) (node (node (lf 5301723147) (lf 3293509) (lf 882796790993436708) (lf 5301723147)) (node (lf 91277957943850287122169894) (lf 954858784151683096) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1513262256791076880) (lf 136353669906516) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 62129722695761) (lf 1004418177570586674) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 83418980840616371656237060) (lf 3482023) (lf 828753594659766310) (lf 83418980840616371656237060)) (node (lf 93696104730989123407855638) (lf 95667980976156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990909030104334484) (lf 860288693024784392) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130775) (lf 1098987168514957382) (lf 16712130775) (lf 16712130775))) (node (node (lf 103914654638221) (lf 116559171977268) (lf 1098986069003108400) (lf 103914654638221)) (node (lf 33539064504349) (lf 864786792409727022) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492374438441861204) (lf 882786897200971796) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345131196) (lf 990866690986508296) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1122313) (lf 3473695) (lf 747678908983590932) (lf 1122313)) (node (lf 3825606695) (lf 79171280076816) (lf 3825606695) (lf 3825606695)) (node (lf 114362498449544) (lf 864793389479493690) (lf 114362498449544) (lf 114362498449544)) (node (lf 7315742795) (lf 1099000915765919782) (lf 7315742795) (lf 7315742795))) (node (node (lf 26939175837705) (lf 3490127) (lf 103358119936036) (lf 26939175837705)) (node (lf 62125695688721) (lf 864791188308672536) (lf 62125695688721) (lf 62125695688721)) (node (lf 102158438020456222074355730) (lf 138555109113976) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1990771) (lf 1062972119954849848) (lf 1990771) (lf 1990771))) (node (node (lf 14429642887) (lf 3416479) (lf 846767996390572070) (lf 14429642887)) (node (lf 3825655861) (lf 8855274910680699322396) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 1062924286098661384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283577) (lf 114356189388880) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 778273) (lf 102265520914490) (lf 1062970465587003440) (lf 778273)) (node (lf 16980123837) (lf 9150548926545760272430) (lf 16980123837) (lf 16980123837)) (node (lf 794719) (lf 1062954525352886292) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 882780298319101960) (lf 2105583) (lf 2105583)))))) (node (node (node (node (node (lf 155653) (lf 2056415) (lf 990866690986606600) (lf 155653)) (node (lf 778255) (lf 963875884313002048) (lf 6936804531906789441586) (lf 778255)) (node (lf 532543) (lf 864791188308672564) (lf 532543) (lf 532543)) (node (lf 1827031) (lf 91263693275172) (lf 1827031) (lf 1827031))) (node (node (lf 9739988966106397196292) (lf 3260709) (lf 846758097833033748) (lf 9739988966106397196292)) (node (lf 7046750217) (lf 7822239221555506102288) (lf 7046750217) (lf 7046750217)) (node (lf 1663051) (lf 12483035194) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 1004410480452206634) (lf 15906726091) (lf 15906726091))) (node (node (lf 82209907429036952849072140) (lf 3293521) (lf 115454224236580) (lf 82209907429036952849072140)) (node (lf 1466419) (lf 864793387331960856) (lf 1466419) (lf 1466419)) (node (lf 120410819158163) (lf 981897974907617358) (lf 120410819158163) (lf 120410819158163)) (node (lf 8255332435) (lf 891816086688284732) (lf 8255332435) (lf 8255332435))) (node (node (lf 2214797333) (lf 3408255) (lf 990883184466690086) (lf 2214797333)) (node (lf 66524816023607) (lf 7896071240443822080028) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510272537) (lf 1004384090159480844) (lf 6510272537) (lf 6510272537)) (node (lf 140754200477880) (lf 1004423677276291154) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 1597575) (lf 8658034753) (lf 8117504215927661133832) (lf 1597575)) (node (lf 8191210140627507527822) (lf 113260637192270) (lf 1098976173398753330) (lf 8191210140627507527822)) (node (lf 869299194305118368) (lf 13825065012) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1876131) (lf 107764957872164) (lf 1876131) (lf 1876131))) (node (node (lf 13624270987) (lf 3375413) (lf 7674674278363839266836) (lf 13624270987)) (node (lf 10994736874783047434250) (lf 136349106503696) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1695823) (lf 136352327729216) (lf 1695823) (lf 1695823)) (node (lf 16980484331) (lf 103360468844592) (lf 16980484331) (lf 16980484331))) (node (node (lf 1204243) (lf 3277149) (lf 101162049536036) (lf 1204243)) (node (lf 31339638579237) (lf 786456) (lf 31339638579237) (lf 31339638579237)) (node (lf 51132995625029) (lf 1117010363385905238) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867093) (lf 1004413780731969604) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14698111123) (lf 286744) (lf 936846584397054000) (lf 14698111123)) (node (lf 136352328261814) (lf 954848889352650780) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357895706) (lf 891789698409218060) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 5460866824533992112136) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 1098955282677268492) (lf 4630683653)) (node (lf 303139) (lf 864770297587499024) (lf 909834883848290372) (lf 303139)) (node (lf 1459221259480481796) (lf 981902372551442484) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315693637) (lf 6980100132) (lf 7315693637) (lf 7315693637))) (node (node (lf 10537246859) (lf 3375425) (lf 8117513229723985657876) (lf 10537246859)) (node (lf 12617859212) (lf 864776894657298456) (lf 12617859212) (lf 12617859212)) (node (lf 8781650092566125297862) (lf 9298276011418640646208) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943823) (lf 134148203995184) (lf 16040943823) (lf 16040943823))) (node (node (lf 7748434236364146507923) (lf 3211625) (lf 114356189265956) (lf 7748434236364146507923)) (node (lf 64325524299813) (lf 119853210615832) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510330785989) (lf 122609103093823) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135043461982863588) (lf 1004413780866187334) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85837127663780156267462668) (lf 10940022812) (lf 909830483788398640) (lf 85837127663780156267462668)) (node (lf 138001260109995) (lf 864786790262145070) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 1004393986301149204) (lf 1810525) (lf 1810525)) (node (lf 139105067180221) (lf 9002677715489687502856) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 79187223900077411688054791) (lf 3277077) (lf 81367081975828) (lf 79187223900077411688054791)) (node (lf 127005875364007) (lf 95667175669776) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893165191) (lf 131953610063926) (lf 13893165191) (lf 13893165191)) (node (lf 16577781959) (lf 1004410480183771174) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745239183) (lf 3260743) (lf 990883183660941348) (lf 11745239183)) (node (lf 131403384971431) (lf 100059182432280) (lf 131403384971431) (lf 131403384971431)) (node (lf 16174948497) (lf 136353804124246) (lf 16174948497) (lf 16174948497)) (node (lf 111225898279995991998988336) (lf 1062972119552196658) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 116558702747794) (lf 3277173) (lf 945847186716229670) (lf 116558702747794)) (node (lf 101717107859607) (lf 954848888547082268) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 1004411577682149384) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 990902975072010314) (lf 16577781943) (lf 16577781943))) (node (node (lf 121508719730837) (lf 138549404860468) (lf 111057654333488) (lf 121508719730837)) (node (lf 68723839311901) (lf 117659421818926) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053766869) (lf 1004413777510744084) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056891) (lf 6567788562548890320904) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 155655) (lf 2023615) (lf 6936777487219280986120) (lf 155655)) (node (lf 1319055) (lf 1135012670153392192) (lf 9002839868166017318962) (lf 1319055)) (node (lf 1581247) (lf 1080963973643681844) (lf 1581247) (lf 1581247)) (node (lf 843877) (lf 105014769303588) (lf 843877) (lf 843877))) (node (node (lf 1138699) (lf 3424553) (lf 945837291111579668) (lf 1138699)) (node (lf 3825508361) (lf 105562780467216) (lf 3825508361) (lf 3825508361)) (node (lf 12175256455500754599946) (lf 9298113878533520130106) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250187) (lf 1004418177033715754) (lf 16846250187) (lf 16846250187))) (node (node (lf 114908697059469) (lf 3277139) (lf 134148203610148) (lf 114908697059469)) (node (lf 92487031301390908245950482) (lf 1135009369000722456) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 133605092909203) (lf 8855401042256591503444) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577896691) (lf 1004418178241675324) (lf 16577896691) (lf 16577896691))) (node (node (lf 84626873552489231146975240) (lf 734172510832263184) (lf 846770192460939306) (lf 84626873552489231146975240)) (node (lf 35737953542169) (lf 9298023790048298139676) (lf 35737953542169) (lf 35737953542169)) (node (lf 8120868889) (lf 1004393985764278284) (lf 8120868889) (lf 8120868889)) (node (lf 8389615675) (lf 1062972121699680338) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1335443) (lf 17249050873) (lf 1062924286098735112) (lf 1335443)) (node (lf 4362346525) (lf 1080980469741125716) (lf 8117414170323392626744) (lf 4362346525)) (node (lf 1153027620231119008) (lf 786484) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892515) (lf 108858027065380) (lf 1892515) (lf 1892515))) (node (node (lf 7453250302387237781643) (lf 3408183) (lf 7231970434992514236436) (lf 7453250302387237781643)) (node (lf 15772016811) (lf 9150539902853831098384) (lf 15772016811) (lf 15772016811)) (node (lf 100949364644900102929465358) (lf 8855392024062220468288) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484325) (lf 122608700391472) (lf 16980484325) (lf 16980484325))) (node (node (lf 5570224147) (lf 3375457) (lf 936852081955274788) (lf 5570224147)) (node (lf 33538661834773) (lf 963883575726948376) (lf 33538661834773) (lf 33538661834773)) (node (lf 46734814781461) (lf 9298276023513268551766) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187077582258228) (lf 990899682979577924) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 8043618171440365453450) (lf 116559171977240) (lf 1098976173398310960) (lf 8043618171440365453450)) (node (lf 33539064487979) (lf 8043744272225569259548) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003542139083) (lf 945832893937762316) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 7231754255613330292744) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13221568645) (lf 3326217) (lf 828739301008605196) (lf 13221568645)) (node (lf 1368227) (lf 79171279847440) (lf 9002956971651933814852) (lf 1368227)) (node (lf 14295801989) (lf 119853210615860) (lf 14295801989) (lf 14295801989)) (node (lf 6778560549) (lf 129757338239012) (lf 6778560549) (lf 6778560549))) (node (node (lf 10537246853) (lf 3506497) (lf 1062930883168501780) (lf 10537246853)) (node (lf 129754989936780) (lf 981870486713761816) (lf 129754989936780) (lf 129754989936780)) (node (lf 8781650092016033906830) (lf 13825212494) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 1004406082942500914) (lf 16040714415) (lf 16040714415))) (node (node (lf 46731190542357) (lf 3195245) (lf 120953259130916) (lf 46731190542357)) (node (lf 93091568025198314593337380) (lf 131948912312344) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 117112149942421) (lf 1004384089891045384) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135043461982748884) (lf 990900776048754758) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 121506572230805) (lf 1080953531236483100) (lf 1062952873400696880) (lf 121506572230805)) (node (lf 9224227824150620029082) (lf 1080959575597154350) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605909) (lf 801722103908155412) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224653533) (lf 801715503818375176) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13355786375) (lf 3375389) (lf 882786895388770324) (lf 13355786375)) (node (lf 1035923583015338118) (lf 8855220860888101011472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023109831) (lf 8855401025763917086774) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584161895) (lf 945860936248999974) (lf 7584161895) (lf 7584161895))) (node (node (lf 11745222791) (lf 3195211) (lf 93461709930532) (lf 11745222791)) (node (lf 1071961176664227982) (lf 116553870114840) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 63228026200147) (lf 136354072559706) (lf 63228026200147) (lf 63228026200147)) (node (lf 141303419347153) (lf 891817741928415288) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1237015) (lf 3424633) (lf 1098969576328527910) (lf 1237015)) (node (lf 7010591510958326464662) (lf 1134992876326256668) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038389123694614) (lf 945830694914506760) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147497) (lf 1062960569982378058) (lf 8121147497) (lf 8121147497))) (node (node (lf 8117414157133615939732) (lf 954863187500105782) (lf 114356189265968) (lf 8117414157133615939732)) (node (lf 12953559227) (lf 136351119769646) (lf 12953559227) (lf 12953559227)) (node (lf 138553297944788) (lf 1004418175557320724) (lf 138553297944788) (lf 138553297944788)) (node (lf 1007735) (lf 7674593206973476683784) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 1106053) (lf 9445859000902036996286) (lf 6936804508817045258248) (lf 1106053)) (node (lf 1269903) (lf 14362894422) (lf 9002857882564526833714) (lf 1269903)) (node (lf 1581121) (lf 102261024309300) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 6375735332) (lf 942183) (lf 942183))) (node (node (lf 5033271307) (lf 3309867) (lf 1098959680723877908) (lf 5033271307)) (node (lf 7046897713) (lf 9150449830861283524624) (lf 7046897713) (lf 7046897713)) (node (lf 129207314800843) (lf 1135009369001033786) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314408036) (lf 1062942977796333610) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 114909770817677) (lf 3211609) (lf 909824986230177828) (lf 114909770817677)) (node (lf 133602945163411) (lf 105559559241752) (lf 133602945163411) (lf 133602945163411)) (node (lf 8929188018558074372242) (lf 1080980466318442580) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 103361073111100) (lf 16577880275) (lf 16577880275))) (node (node (lf 3959644179) (lf 864780748316999696) (lf 93465468076074) (lf 3959644179)) (node (lf 66524279119897) (lf 119857237147676) (lf 66524279119897) (lf 66524279119897)) (node (lf 1549304248285167640) (lf 860285394758287372) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16980599019) (lf 1062970465587028060) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 872488965) (lf 17249018049) (lf 7674512144379207122956) (lf 872488965)) (node (lf 6509830169) (lf 1080983768276009050) (lf 936849884542795832) (lf 6509830169)) (node (lf 680003) (lf 954876376337989684) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 114355585286180) (lf 1990819) (lf 1990819))) (node (node (lf 9887580933094851559428) (lf 3359035) (lf 7748515297854340235284) (lf 9887580933094851559428)) (node (lf 102816082649227) (lf 9298122862643030704144) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405666967755) (lf 8855401031261475225664) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211047) (lf 114362027737136) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403094675) (lf 3514795) (lf 909834881834975268) (lf 10403094675)) (node (lf 64324987412501) (lf 981901273039798296) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241820693) (lf 1135039055815114848) (lf 6241820693) (lf 6241820693)) (node (lf 139104933028083) (lf 107759119622212) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 33537319477269) (lf 10939531288) (lf 909828284765110320) (lf 33537319477269)) (node (lf 94905178124558541550665754) (lf 9150566931048665137180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 120410684874907) (lf 122604942589964) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419772) (lf 6124985639985762959368) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 882786900221427845) (lf 3326221) (lf 936825693676109836) (lf 882786900221427845)) (node (lf 1368103) (lf 702640710196887568) (lf 8117513262709334491216) (lf 1368103)) (node (lf 47834057990151) (lf 1135039055815114804) (lf 47834057990151) (lf 47834057990151)) (node (lf 134156258156740) (lf 1004396186532397094) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 1140973575) (lf 3195205) (lf 801731996492808228) (lf 1140973575)) (node (lf 26941189349391) (lf 95661001654296) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843434513) (lf 119860995244116) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856946257) (lf 1004411580500721714) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 83418980840616371656237074) (lf 3342701) (lf 765703199339659302) (lf 83418980840616371656237074)) (node (lf 30239992635415) (lf 1135039055815114776) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206549) (lf 74773166424072) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986667575) (lf 122608834904134) (lf 7986667575) (lf 7986667575))) (node (node (lf 88521223348365) (lf 102265520603188) (lf 945863679390810160) (lf 88521223348365)) (node (lf 35738222026805) (lf 105564793733166) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555767837) (lf 1004403881905946644) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664395965) (lf 909801896485879816) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13355901063) (lf 3522845) (lf 81370840072212) (lf 13355901063)) (node (lf 3825524773) (lf 9664102416) (lf 3825524773) (lf 3825524773)) (node (lf 14027382921) (lf 7822284280641524072506) (lf 14027382921) (lf 14027382921)) (node (lf 1925227) (lf 122606687420454) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 3342667) (lf 93465468026916) (lf 1187857)) (node (lf 7583703087) (lf 131948911951896) (lf 7583703087) (lf 7583703087)) (node (lf 102157552558725185994768402) (lf 16912449632) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153054011731837136) (lf 1004418177973239864) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12282159251) (lf 3219847) (lf 6936804525309719674918) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 102265050841116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999917328870719638) (lf 105012488110088) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121032761) (lf 1004418179583852624) (lf 8121032761) (lf 8121032761))) (node (node (lf 270363) (lf 1135007172595253302) (lf 115455700910128) (lf 270363)) (node (lf 16980091067) (lf 8855392014166615818286) (lf 16980091067) (lf 16980091067)) (node (lf 1135028616763703452) (lf 105013293416468) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 115457138689183988937637950) (lf 801715503818473480) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1597573) (lf 8658067553) (lf 8117414143935113560072) (lf 1597573)) (node (lf 1564823) (lf 1597536) (lf 9002947954557074407474) (lf 1564823)) (node (lf 96718788228421268019740704) (lf 954868679756480564) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 106994141370981130044981282) (lf 105015708942372) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10403029131) (lf 3506479) (lf 801722104512135188) (lf 10403029131)) (node (lf 1400875) (lf 117657408552976) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 117660629778496) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1639378441399517284) (lf 105015708942384) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 936828446616682632) (lf 3359067) (lf 1098976173398310948) (lf 936828446616682632)) (node (lf 1089971177395601554) (lf 13825064984) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6241820755) (lf 9298276022413756923988) (lf 6241820755) (lf 6241820755)) (node (lf 16309182643) (lf 891820484734795844) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537361547) (lf 1080953530431176720) (lf 828760191729549360) (lf 10537361547)) (node (lf 8120639513) (lf 138548935098396) (lf 8120639513) (lf 8120639513)) (node (lf 51133398278219) (lf 1004406080392364044) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 129757338239080) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 828739301008506892) (lf 1409392645)) (node (lf 10805813393) (lf 702640708586242064) (lf 9002947960054632546364) (lf 10805813393)) (node (lf 1728707) (lf 981901273039798324) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 122609640030244) (lf 7852597349) (lf 7852597349))) (node (node (lf 1206980094170578948) (lf 3522875) (lf 8117504222524730900500) (lf 1206980094170578948)) (node (lf 12684976269) (lf 9150666003643397701648) (lf 12684976269) (lf 12684976269)) (node (lf 131405532717255) (lf 1116998268757999680) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194347) (lf 122610311200816) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161207443) (lf 3260771) (lf 1098986069003108388) (lf 14161207443)) (node (lf 31339638464533) (lf 117654187327512) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327672045637) (lf 122606955520042) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028053) (lf 1098986074036666436) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 51131384569877) (lf 89620667072540) (lf 101162049536048) (lf 51131384569877)) (node (lf 138001394393267) (lf 1134992876326617116) (lf 138001394393267) (lf 138001394393267)) (node (lf 8191345281055680184474) (lf 81370236092436) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245805) (lf 6936642379230459625480) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4764803079) (lf 3490065) (lf 1098955282677366796) (lf 4764803079)) (node (lf 56628540203047) (lf 7895909104260166680592) (lf 1099008059235991656) (lf 56628540203047)) (node (lf 12027736550504384708614) (lf 9298023804341949300790) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274535) (lf 1004400584578973734) (lf 7047274535) (lf 7047274535))) (node (node (lf 5301723143) (lf 3342661) (lf 891803990382395428) (lf 5301723143)) (node (lf 91277957943850287122169870) (lf 963865983540641816) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513271052884099088) (lf 138552693194836) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 62129722695729) (lf 1004423675128807474) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117108525670547) (lf 3506545) (lf 846767993437683750) (lf 117108525670547)) (node (lf 93696104730989123407757334) (lf 819740897712701468) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653364884) (lf 846751503112175624) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130743) (lf 1099000917913403462) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506840682637) (lf 117658683621428) (lf 936857579513495600) (lf 121506840682637)) (node (lf 68723570860085) (lf 8855301942174068244526) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839366271999406669852) (lf 1004410478975811604) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872513900345000124) (lf 74773770305544) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13745036271623) (lf 3490079) (lf 765693303735009300) (lf 13745036271623)) (node (lf 3288653833) (lf 1080943082922737680) (lf 3288653833) (lf 3288653833)) (node (lf 114362498449544) (lf 8855301948771138011194) (lf 114362498449544) (lf 114362498449544)) (node (lf 7315742763) (lf 860285396771553322) (lf 7315742763) (lf 7315742763))) (node (node (lf 44531361882121) (lf 3539279) (lf 107756703318052) (lf 44531361882121)) (node (lf 4362477585) (lf 12214255640) (lf 4362477585) (lf 4362477585)) (node (lf 120410953392339) (lf 954876377143345230) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679251) (lf 1098983324787834936) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429905047) (lf 3441021) (lf 882796793409601574) (lf 14429905047)) (node (lf 31339772813337) (lf 9150422815860589019164) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510272597) (lf 1098953083654496264) (lf 6510272597) (lf 6510272597)) (node (lf 140754200477940) (lf 122609505992784) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 221207) (lf 1080966176089964602) (lf 1098999263142838320) (lf 221207)) (node (lf 139101174472861) (lf 1080959575597514798) (lf 139101174472861) (lf 139101174472861)) (node (lf 778331) (lf 1062930883168428052) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 891787497708060680) (lf 2105567) (lf 2105567)))))) (node (node (node (node (node (lf 286725) (lf 2056383) (lf 74773770403848) (lf 286725)) (node (lf 86441664369572614215221262) (lf 105564055797824) (lf 7674674294856513683506) (lf 86441664369572614215221262)) (node (lf 516155) (lf 12214255668) (lf 516155) (lf 516155)) (node (lf 1827023) (lf 105014500835364) (lf 1827023) (lf 1827023))) (node (node (lf 9731907719) (lf 3309861) (lf 882786895388868628) (lf 9731907719)) (node (lf 3825606693) (lf 9150404794865009737744) (lf 3825606693) (lf 3825606693)) (node (lf 58829979639883) (lf 131953878499386) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726059) (lf 1004411579963850794) (lf 15906726059) (lf 15906726059))) (node (node (lf 82209907429036952849072136) (lf 3162451) (lf 120952453464100) (lf 82209907429036952849072136)) (node (lf 32439284441139) (lf 12482723864) (lf 32439284441139) (lf 32439284441139)) (node (lf 133604958691475) (lf 1117005965339394126) (lf 133604958691475) (lf 133604958691475)) (node (lf 8255332403) (lf 1004411581171810364) (lf 8255332403) (lf 8255332403))) (node (node (lf 1677893641) (lf 3473791) (lf 1062940778773151782) (lf 1677893641)) (node (lf 3825655833) (lf 8043645193033766928412) (lf 3825655833) (lf 3825655833)) (node (lf 8120885273) (lf 105012755988492) (lf 8120885273) (lf 8120885273)) (node (lf 140754200461496) (lf 115461539561554) (lf 140754200461496) (lf 140754200461496)))) (node (node (node (lf 1204363) (lf 8657969249) (lf 936823496263729160) (lf 1204363)) (node (lf 1318945) (lf 1080977171206242382) (lf 7305757431078695960632) (lf 1318945)) (node (lf 1153027620231151800) (lf 14227767348) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 107758515421220) (lf 1925351) (lf 1925351))) (node (node (lf 11476885643) (lf 3391797) (lf 828743702276407316) (lf 11476885643)) (node (lf 10994736881380117200906) (lf 138548129792016) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 44535523139655) (lf 138551351017536) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104396091621) (lf 122608163455024) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1543675923) (lf 3293533) (lf 1062950674377408548) (lf 1543675923)) (node (lf 31339638579221) (lf 16107044888) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327672045651) (lf 1135024762163822678) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867061) (lf 936856481008582724) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12550627467) (lf 1335320) (lf 990889780730806320) (lf 12550627467)) (node (lf 16644513974) (lf 8855392004271011168284) (lf 16644513974) (lf 16644513974)) (node (lf 121510733439179) (lf 1004411577950584844) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 630578717038575624) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 747674507178983436) (lf 4630814725)) (node (lf 319523) (lf 9663873040) (lf 936856481612562500) (lf 319523)) (node (lf 11953940565910645915652) (lf 117654187327540) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693605) (lf 14966128676) (lf 7315693605) (lf 7315693605))) (node (node (lf 86321394720901) (lf 3408193) (lf 9002956945263654748180) (lf 86321394720901)) (node (lf 15839232170) (lf 10469212184) (lf 15839232170) (lf 15839232170)) (node (lf 8191291231262545068174) (lf 116562057658446) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943791) (lf 134155384815664) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220629) (lf 3228009) (lf 1062963868517138468) (lf 1220629)) (node (lf 64325524299797) (lf 1080983764853276696) (lf 64325524299797) (lf 64325524299797)) (node (lf 134705007206611) (lf 14966128703) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135043461982863572) (lf 936857580520210502) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 85837127663781805736230924) (lf 963859940924637212) (lf 936852081955274800) (lf 85837127663781805736230924)) (node (lf 138001260109979) (lf 11677368366) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555817045) (lf 860280997248581652) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224719085) (lf 747672307484622856) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9597689991) (lf 3293461) (lf 801722100888141844) (lf 9597689991)) (node (lf 127005875298439) (lf 7600842263873569800208) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503909063) (lf 136351656640566) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 1004411579695415334) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892722831) (lf 3293511) (lf 91266444738596) (lf 13892722831)) (node (lf 855780147877691534) (lf 102258474123288) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131955422773392) (lf 138552827412566) (lf 131955422773392) (lf 131955422773392)) (node (lf 111225898279995991730552880) (lf 1099000916571226162) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 116558232961156) (lf 3309941) (lf 990883183661023270) (lf 116558232961156)) (node (lf 135802102669479) (lf 981870486713958428) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839151175) (lf 909801897895477256) (lf 5839151175) (lf 5839151175)) (node (lf 16577650871) (lf 1004423676739420234) (lf 16577650871) (lf 16577650871))) (node (node (lf 121508719730829) (lf 864791194952532022) (lf 1098989367538040880) (lf 121508719730829)) (node (lf 68723570810909) (lf 119858445107246) (lf 68723570810909) (lf 68723570810909)) (node (lf 121510733455517) (lf 936830092729516052) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056887) (lf 6789149491433807593480) (lf 1056887) (lf 1056887))))) (node (node (node (node (lf 286727) (lf 1958111) (lf 7674647250169005228040) (lf 286727)) (node (lf 1564833) (lf 14227767331) (lf 7674692309255023198258) (lf 1564833)) (node (lf 1564859) (lf 1116992771199516724) (lf 1564859) (lf 1564859)) (node (lf 876645) (lf 122606955348004) (lf 876645) (lf 876645))) (node (node (lf 1006739467) (lf 3162411) (lf 990873288056373268) (lf 1006739467)) (node (lf 7046897701) (lf 7822284257551779889168) (lf 7046897701) (lf 7046897701)) (node (lf 12175328513094792527882) (lf 963872581281824826) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250155) (lf 1004423674591936554) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697059465) (lf 3342675) (lf 828760191729549348) (lf 114908697059465)) (node (lf 92487031319405306755432466) (lf 12885426200) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 133605361344659) (lf 981901273442500692) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846332147) (lf 990896933999181884) (lf 16846332147) (lf 16846332147))) (node (node (lf 1269787) (lf 89619861766160) (lf 882798990016774186) (lf 1269787)) (node (lf 66524816023605) (lf 113260167282716) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120967193) (lf 860280996711710732) (lf 8120967193) (lf 8120967193)) (node (lf 8255332443) (lf 1099000918718709842) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 1597587) (lf 17249050865) (lf 1098953083654569992) (lf 1597587)) (node (lf 6509830173) (lf 117658683703382) (lf 846777891995222072) (lf 6509830173)) (node (lf 565315) (lf 16107044916) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 122608834625572) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 3424567) (lf 7674692292762348781588) (lf 1155085)) (node (lf 12550758539) (lf 9298113855443775946768) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929432590) (lf 9150539929242110165056) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135039063399416036) (lf 108858027065392) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5570256915) (lf 3408225) (lf 990895278289027108) (lf 5570256915)) (node (lf 64325524299827) (lf 113256140750872) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135158293) (lf 1080983764853325914) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434528969722038816768052) (lf 990899676537126980) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1286173) (lf 117658683621400) (lf 846777889042399280) (lf 1286173)) (node (lf 32439015923739) (lf 963856088607408156) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733373595) (lf 1004418175020449804) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366077) (lf 8117197971152999383048) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 10000375941) (lf 3178765) (lf 846753699786522636) (lf 10000375941)) (node (lf 1400995) (lf 1080943082922508304) (lf 9003002007648207601732) (lf 1400995)) (node (lf 15369543813) (lf 1135026961187029044) (lf 15369543813) (lf 15369543813)) (node (lf 16443613413) (lf 134153237332004) (lf 16443613413) (lf 16443613413))) (node (node (lf 702640716170477700) (lf 3522881) (lf 1098959680724336660) (lf 702640716170477700)) (node (lf 15839232140) (lf 85768349646872) (lf 15839232140) (lf 15839232140)) (node (lf 1712209) (lf 131955220676686) (lf 1712209) (lf 1712209)) (node (lf 8855513644349823500462) (lf 882810542271004722) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46732801155093) (lf 3244397) (lf 1098999263142838308) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 136347495694360) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319253) (lf 74773166325768) (lf 134704470319253) (lf 134704470319253)) (node (lf 2023543) (lf 1004423676470984774) (lf 2023543) (lf 2023543))) (node (node (lf 103914386186381) (lf 1134996726765027356) (lf 1098981670956531760) (lf 103914386186381)) (node (lf 9224227824150619963546) (lf 1135002771930906670) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398294557) (lf 1004400583371014164) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224653501) (lf 828737101985251336) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11208351879) (lf 3391773) (lf 909808493555646484) (lf 11208351879)) (node (lf 1035927981061849222) (lf 819734300642934800) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486466157489704943750) (lf 1080963973644025910) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121032807) (lf 1004418176765280294) (lf 8121032807) (lf 8121032807))) (node (node (lf 13892706439) (lf 3244363) (lf 846770192460890148) (lf 13892706439)) (node (lf 8781505959233624260750) (lf 117653515960344) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 63228026216531) (lf 138553095848026) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153054011731837136) (lf 1004411580903374904) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 3691192343) (lf 3449251) (lf 6936777503711955402790) (lf 3691192343)) (node (lf 9076653869361651925158) (lf 100066027552796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 1004418174752014344) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121131113) (lf 1062972121162809418) (lf 8121131113) (lf 8121131113))) (node (node (lf 8117414157133615939724) (lf 981884785264377910) (lf 1062963868517138480) (lf 8117414157133615939724)) (node (lf 106115557187741) (lf 138550143057966) (lf 106115557187741) (lf 106115557187741)) (node (lf 121510666338460) (lf 990896931314827284) (lf 121510666338460) (lf 121510666338460)) (node (lf 1007727) (lf 8117315064743311228936) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1138821) (lf 2105473) (lf 7674674271766769500168) (lf 1138821)) (node (lf 1564827) (lf 14631067738) (lf 9002893911361545863218) (lf 1564827)) (node (lf 96716463925156082222497824) (lf 1080966172666970164) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 942187) (lf 14965669924) (lf 942187) (lf 942187))) (node (node (lf 2885902347) (lf 3326251) (lf 6936777493816350752788) (lf 2885902347)) (node (lf 7046832137) (lf 9298023783451228373008) (lf 7046832137) (lf 7046832137)) (node (lf 120410416439435) (lf 9298276008120105762874) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788193594314408036) (lf 1099000916034355242) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 114909770817673) (lf 3227993) (lf 936846584397053988) (lf 114909770817673)) (node (lf 133603213598867) (lf 1080969471201902616) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929206032956583854226) (lf 1117009263874277460) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880243) (lf 122608163815484) (lf 16577880243) (lf 16577880243))) (node (node (lf 3959644171) (lf 10939924496) (lf 1098971775351783466) (lf 3959644171)) (node (lf 4362543129) (lf 10469769244) (lf 4362543129) (lf 4362543129)) (node (lf 1549304248956272664) (lf 801717705861644300) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16980599003) (lf 1062972122370768988) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1409359877) (lf 17248952513) (lf 747674506507878412) (lf 1409359877)) (node (lf 4362346513) (lf 131952334995552) (lf 8707800052675719594040) (lf 4362346513)) (node (lf 1614019) (lf 113256140750900) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 122609505796132) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887580933094851559428) (lf 3391803) (lf 8117450179329202356244) (lf 9887580933094851559428)) (node (lf 129204361715851) (lf 1080943082923098128) (lf 129204361715851) (lf 129204361715851)) (node (lf 114912858300559) (lf 9298122889031309770816) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211023) (lf 114355585286192) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 3539297) (lf 936856480001851428) (lf 12013707411)) (node (lf 33538930286629) (lf 116554675683352) (lf 33538930286629) (lf 33538930286629)) (node (lf 7852433477) (lf 1135043453861691488) (lf 7852433477) (lf 7852433477)) (node (lf 136905641320661) (lf 122608700686404) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 51129505521685) (lf 131952334995480) (lf 936849882931986480) (lf 51129505521685)) (node (lf 94905178124558541550600218) (lf 9298140883638609985564) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407855771) (lf 1062926485121916940) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658288700) (lf 666607514862911496) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1105927) (lf 3375377) (lf 945832893065068556) (lf 1105927)) (node (lf 3691372583) (lf 6862891436130552741904) (lf 9002956978249003581520) (lf 3691372583)) (node (lf 12027736550504854511682) (lf 105565330604086) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1892455) (lf 105014500917286) (lf 1892455) (lf 1892455))) (node (node (lf 3154255887) (lf 3227973) (lf 828753594659684388) (lf 3154255887)) (node (lf 25841409253391) (lf 864786790262095896) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192721) (lf 14227865684) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913457) (lf 1004413779524010034) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 83418980840614172431630340) (lf 3285391) (lf 765703203097755686) (lf 83418980840614172431630340)) (node (lf 65424633258023) (lf 1135043453861691416) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470204565) (lf 122604673695752) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130803) (lf 1062958370959122502) (lf 16712130803) (lf 16712130803))) (node (node (lf 103914654638229) (lf 105564055535668) (lf 990899676335603760) (lf 103914654638229)) (node (lf 35738222026781) (lf 7822284274044454305838) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057693) (lf 1004406080929234964) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104127525053) (lf 936823494652755976) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13356032135) (lf 3359007) (lf 1098959680723779604) (lf 13356032135)) (node (lf 2617548809) (lf 954842291477315600) (lf 2617548809) (lf 2617548809)) (node (lf 14027366537) (lf 7896071256936496496698) (lf 14027366537) (lf 14027366537)) (node (lf 7449976939) (lf 1062972118746890278) (lf 7449976939) (lf 7449976939))) (node (node (lf 9346855575561) (lf 3359055) (lf 97859890708516) (lf 9346855575561)) (node (lf 35737416622097) (lf 136347495333912) (lf 35737416622097) (lf 35737416622097)) (node (lf 102158438002440724053245970) (lf 136355548954736) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753663541456) (lf 105015709335608) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14429642899) (lf 3375485) (lf 7674674288259443916838) (lf 14429642899)) (node (lf 1515577) (lf 7822257242551085383708) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951382) (lf 74773770788872) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445950943288) (lf 990906273606893648) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 270359) (lf 864793393975787578) (lf 1098993765584617520) (lf 270359)) (node (lf 139100906021021) (lf 9150539919346505515054) (lf 139100906021021) (lf 139100906021021)) (node (lf 138553297895580) (lf 81370840555540) (lf 138553297895580) (lf 138553297895580)) (node (lf 2105595) (lf 828737101985349640) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1138823) (lf 8658067521) (lf 846751503716155400) (lf 1138823)) (node (lf 1826967) (lf 16107462768) (lf 990889781536456754) (lf 1826967)) (node (lf 106115557171361) (lf 105559559241780) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892581) (lf 122607894986788) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 3162419) (lf 9002812830075578630164) (lf 11476770955)) (node (lf 32438747488267) (lf 119856431841296) (lf 32438747488267) (lf 32438747488267)) (node (lf 1053955576127045770) (lf 119859653066816) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1639378441600868452) (lf 101161445556272) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 936836693155233932) (lf 3391835) (lf 846777889042399268) (lf 936836693155233932)) (node (lf 1089973376418857106) (lf 14227767320) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5704933445) (lf 981902372954128470) (lf 5704933445) (lf 5704933445)) (node (lf 9224480056519836713138) (lf 1004411581708681284) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550643867) (lf 10939170840) (lf 846774590507466800) (lf 12550643867)) (node (lf 136902151184567) (lf 927827291588378652) (lf 136902151184567) (lf 136902151184567)) (node (lf 67626206978123) (lf 882810539720867852) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250203) (lf 134148204068959) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 2483134469) (lf 3195139) (lf 846753699786424332) (lf 2483134469)) (node (lf 12953329821) (lf 783705503086870544) (lf 990895279094595644) (lf 12953329821)) (node (lf 1613893) (lf 116554675683380) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 120952655151140) (lf 7047258181) (lf 7047258181))) (node (node (lf 1206980094371930116) (lf 3178813) (lf 936830093333495828) (lf 1206980094371930116)) (node (lf 15906349227) (lf 9298275985030361579536) (lf 15906349227) (lf 15906349227)) (node (lf 113813078204559) (lf 1135012667535917120) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 6980100144) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013756563) (lf 3309923) (lf 111057654333476) (lf 12013756563)) (node (lf 64325255864357) (lf 1080981565829988376) (lf 64325255864357) (lf 64325255864357)) (node (lf 51132995510293) (lf 14965792816) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641205973) (lf 1098986069003329604) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 51131384569869) (lf 819744752848519196) (lf 1062950674377408560) (lf 51131384569869)) (node (lf 138001394393259) (lf 9298275991627431346204) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029675162) (lf 122605478903828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245789) (lf 7231790284410349322248) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 4764852231) (lf 3522833) (lf 6936804511016068513804) (lf 4764852231)) (node (lf 56628540137479) (lf 702640713149677584) (lf 56628540137479) (lf 56628540137479)) (node (lf 98531217821735768159698950) (lf 116560447045686) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6912794663) (lf 860288695038050342) (lf 6912794663) (lf 6912794663))) (node (node (lf 5301985295) (lf 3162439) (lf 909818389160312868) (lf 5301985295)) (node (lf 91277957943850287122137102) (lf 95663954444312) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1513271053890756624) (lf 119861129461846) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 62129722499121) (lf 105015306682418) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117108525670533) (lf 3539313) (lf 882796790993518630) (lf 117108525670533)) (node (lf 101717107957927) (lf 837755296490618908) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098995421161226388) (lf 882780300131205128) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880279) (lf 936859779543466058) (lf 16577880279) (lf 16577880279))) (node (node (lf 121508719763613) (lf 119857706909748) (lf 108858631045168) (lf 121508719763613)) (node (lf 68723570860061) (lf 9298023799943902789678) (lf 68723570860061) (lf 68723570860061)) (node (lf 105181121531399715726983196) (lf 891794096455729172) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 9445872513899808129212) (lf 1062924286098178056) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1140924423) (lf 3522847) (lf 765693307493105684) (lf 1140924423)) (node (lf 7046832167) (lf 1134986279256490000) (lf 7046832167) (lf 7046832167)) (node (lf 13289160840) (lf 9298023806540972556346) (lf 13289160840) (lf 13289160840)) (node (lf 7181262891) (lf 1004400584847409194) (lf 7181262891) (lf 7181262891))) (node (node (lf 44533509398541) (lf 3178833) (lf 108856349163556) (lf 44533509398541)) (node (lf 7583834161) (lf 954863182198259736) (lf 7583834161) (lf 7583834161)) (node (lf 133605092925651) (lf 8043744299713359953998) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679219) (lf 1099000916973879352) (lf 7852679219) (lf 7852679219))) (node (node (lf 963870385950048390) (lf 3539325) (lf 909818391173873702) (lf 963870385950048390)) (node (lf 66524279136309) (lf 9297996768450533867548) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120885333) (lf 1099000913752653832) (lf 8120885333) (lf 8120885333)) (node (lf 1153058410315284664) (lf 1062963868517261392) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 221199) (lf 1135009371618508858) (lf 129749620686896) (lf 221199)) (node (lf 16980091037) (lf 1116988373153349678) (lf 16980091037) (lf 16980091037)) (node (lf 778327) (lf 1062972117538930708) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 909801896485978120) (lf 2105535) (lf 2105535)))))))
set_option maxRecDepth 524288 in
private def p38932 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e5e09188d2a49b42e4291924ca72b1fe440087d898b710bc0228157269e111a28ac71d0a292c0e62d8b02a72720bc35587daa72318143b184670af14e3e302927f26fe1d8c2bc538da3b6425429691f68a2b050c28a538b88fe120c259846ea71310ec3488636879b103c1e6538780d6022a44bc8c3112d316e1cb838718b52c0e581838116314e1609c8516a7074dec9bf53818042022a9bfc06b04dd4df630186050a214dee333866310294de615483ca861b092c1865377887a04e428a53758f320f329b9cca517360f5c6445371887a14529b7c0d705bd0f3e20783cea6db103c3cc83cea6d7206439387b6a6d308f4065811e85db104c1765367881a08fc212536585d24d8e36586c70c6d4d862b38594888710bc221535f8492024c1534c23890611fc25c846e981f0df41bf8b2895f718fc2234af7a106061c7fb4ae595f62b9457b8c050736303a57bc3830712308a572cafb15ee2b941c28ae8a6bb20043fb8784a6b7206c3db5359808211229abc24901320a9a9aac7470e22156a224c6450891223e322867d085e09240498041054e223c22448db9256236a432c12b00860d2429792a910ca055a433c92b10cd4d4e32787d30e894d4621781bb255e4b649a7c8dd10d3230c434534d8c4e18a43d2527f8cd249fa9a5c15103814d2641887dea68f1ae420582fb01ae0b729a2c0e5023d0ff61fe9343906210aa9a0c81f08314cfe2fd882709ae182a99ec24108551f8e06580c50fc601bc018533b885e191422253398c8600e496053378c861ebc34e5335a51e2202999c6ff0a7604a40ab830d02462182998c4390c0e1814237532f830e14ec0ab489f81320a92091c973113d0476091820d02394cb60c3908694c70bd417f8a62a4a74cb4325864724a54cb689d864322794cae144827d21b54ca687e827722bd4c9e31b87350d5d4c960a1851886b710241ad53238afa4c862c28b1ea5cf1014973531f8076111298ec43900e203c423752f78872181c97b8e6aa6370d7c93f531980624a0c18a8370a62f028424e53158342067424e53138c0a4a14018819b04494c4626b84d115314c3e462889993062262986d06504ee41e2985c92f261325ec43747958f2a1e4c31b5307848203940905305a206458c13b900084db093413653038142127a93fc24d24fd10b62068835073e10b2980c40d08594bfe1208122a5fb064c2d252fb8d720bd437352998c0e03c494c52f981421282264c43905da132497bc07708dd4bd63cd85030b7d4bce2f483ff0fc14bc6072811ca5df17ec11d92e70c164bb64668933926a24ca975c24102414ba61fd87daa5cf08ec20e52e58f2206641da52e38e7a1f72970c71d02860c7296fc0e525bb090408c52db8b3a337a0f9c70d0c6e1d643a441f183e208240f952d9866a150c094815898af0e5c1c38c56a5af197c031845c8c57029c316862b0c4e0aec0d180308deb1b0c37a52d5809e0582969c113019d4b4609b92cf809e4b360f08160a59713a42ac47878f3220523c1c7870ff21e0a964c94f11054b1e3d6869ca58b20f446952c3848a00fc12952c1848a4afe1a28252a57b19f434c52bb8f5e183a95cc445256f1a7495ac8d7129f25a44a752b1868a1ebc398488fa562223a959c76702fa0dc2475c8eb256325cc46952af8c9201142a18448a55b1c6c3d1831ea55714bc0958158a553192c1a48252a54f1d9c0be857690b3041c4bc897b10b12196442895710c94a96103891f12f621e2951c8eb12e6213a94fc1bb017d1a7e36086f482d71e5c2df416582d600640b2469b88764a7a307c69f0c1e1a6a37cd29d02c11bce37987fb0df14a8633d869ca53f1a44055849ea53b04d40998224a537227c4b98962a5331b34264529788261b34176529588260baa934c6070d9a13323f1c1c903aa0314112813324d11f863f087f70fc549a612680cf006207240ea9268a52701d4018527984a249e2948c6070991239e49588e691bf25cc475483d907a237a450c437114143ce33e867b21e54a3e4b9888ea5172384476490d8cfa4a2a422c84512194a360048001128b196c22d484190822512470c84111c14a2e4a5869ca513211c44a48f38d3a23ac4b9894a9143194c2ab845085cf104c1734847908e23ca445c97311152246450896911214a1e498885b92b6216a942c17702f600c2941c17902ea00c2215c40d08554a0606b82f7020d49fe03b826ea4fb22d44c189768837101420d474d826e0c723a3c74d0c461d1a57dd27d24fe0e541bf8afaa4ff49f462d837d163149f61c78379071a2c0a93dc58b0b1215f45a052398dc21b7c91c5279826e1c4c18e5277965233cc2c28ce4a4eb06740d084a0a4e31ffc3fe81cd03b20892906c20d042a07ba887d10f24e24832903d20724ea0c8c19b9116a4eb483c192912ca4e349c48998325242949ce3ff87f7055e0f3a887d10f06760c8c19b911ca4df49bc19d8337221949c6194833f222149b687d8333233d4836936910fa41a0cbc1a2910ea41b44a4195920ca4df43e41a291c0a4db447c90283332461488e93691ab0dc2488a936c6df0db646a2903d20722460cac915526b80de49a60398224a4cf01442285265809e05a2862c51f0a624312931c42f0a72110a930d26124c600d401c9030a4c749847d9803f1f49498601b803d00863e9a92fc23b0831) (ReplayFast.packedGroup 6 0x4fde414841aa7eb217446653f381ca4a529f8c82b08354fbe07293e2a7db20ac20d92eda5da11729f5c06701154fa64ac86e692bf233c4af53e78a6e46c24aec45d126625729f2c0e505524f8e3619294a7c31b3494a53df8d760b7a9eec8f7095d4e369d3938c90e3216c43853db908a23629d9c78b0b454e863dc8961125d4e3e99f9287020d4e2e1429108a707443437e9104a6f3019c0348224a6df081c49e485f820a1b9442f895ea6cb007c04553518c924eea9a0c4610af14cce3c5896ea65f0364083532ba1fa1924886532989ca1bca993c6c305d14c7e45e8936a633050c38e831ea5fb005401081688f7725843dd52f78f6e190c3dc47e3809e1f8a264c41309914bbe21d938aa5c7104498c52d98c9e4c9a95cc42f25710bae12682eaa58f104c9b252c1849a4e0a958c24b26654aa612693b2a53f09349c7524da74e4932940d32b2651498e01b932ea4bf00f494f4afb8c964ac2531c643258d262e20292ee9313180c9d0498780762bea4c2c40b26dd260e209937893030c04531497b880a4d02432c24510c91126217844892f3181497b4975885e4c7a4b9c04526a1227e33f889e92df17f497e4945886225124b4c0432551259632592c092b7011496c49358eb21df2495c82d25c50c2e125830a883b101420e42dd88160b72151c24905450a9e12482a6854b092415244938866124a305c237250111762fd860a88af10c422b4409886211721aec40906b90986123826085bf102c16f448f8866123a1acc40906b10ece20383b285c3102c17042db88160b6a129c24504a50c3e125830e91f7101492f4419880a106220bc405082d1116217844491a301149314441885e110227bc43509ed1166218845888b710c422d445f8862117a279c43509e513ee21a84fa89eb10d427a45a58bfa1692256c6010959212e468884a919f234446748bd91a222f2459c8d11165217e468885e840f24d41034873926a21ca461c93511f5217649a885c8027230c00948899186222242ac8c310a92136461884c924f24ac493491b9256246a482c92b1209214e495885280cb256c032495992b6256247cc95b11f122a64b788a8922325bc488496192f625e248fc97b123d22de4bd88b6914f25ec453493b930624ea424c983109124764c1891c91ef260c47b48b5930622d2455c9831155255e4ab8964924b255c492491992ae2462460c9571181248e4b48922920725a448148ef92d223ba428c96910a124564ba8914920325d4480487f92e621fa41dc9731075241e4b989068feb261c3fa494193161fd249fc9850fe924f64c487f4927726043fa470b92c21c2a30ec93d0c3924e649d861c90ff24e430e487d9282187243dc93f0c39081e43e820690ef21ec103484b90fe081a424c877040d019642580648027212400948439086004a41fc83f002520ee41d801290df08bc2fd860b125e25ec4378191038225e43c687b7125a260c45a833507694afe1228643257d4f66029855308a10ed620383b4876f101c1db45a38bfa168a2b6c5ff0ad912c630084b0895f1804257448d88661232248c4330921122e219848a89f310d427c50c58a7243129d8c43727614e76207939c82d7180c0b5537f849a4dfa933c43724cd4e261279388a6eb103c9ba5385887a4e1298dc66926354cfe11c933ea5cf20ac97353578cfe4d5a9ebc24126894c5621d9314a62f10ec98b53258e3a4c9297cc43b25f14abe21792aea7ab191c96152ad84a24ab2972c40725c94c0e21d9302a5af10c496b52f58c064bd2174c41305d10bbe20982ee899b181c26653d38876499a2ddc6030b75114621b8450894710ec251449d8876127224dc43b09351d36128874c898f181c26344c58c0e1312265c60709950dbe208836e86e710441b9437588220dd2288c43d0a210f4620783d08797103c1e543c9881e0f22137c24d04dd09ae126826a84e30934138431984a20c6218ec2510639146621e85188a2710f42894269849a09a22bdc6050af515e630285788aef18142bb436d88220db21b8c41106e10c8612883208637094418d431f84a20c7a15dc24f057511be21c846e893f10ec24f44a18876128228bc43d0a2d15ce30285728aeb18142ba4427881a109a214c40d0851109620684248b87180c2e145bf8c0616fa2dec6030b79170630185c0a4eb10ec93a53ad88724eb29bec43d26f90ff611f83fca54f181495352e184a24b82959c4112565228602988a0a7a31b0c37b53cfa0ca061c7e553cd8092022a435c96f10d50bae134826f0cc60baa9e5c13902d14f2617380ed01ca022a43cc879040d4f1e0228446a78b4d3c22353c38c521d12446c96f111922be4b788aea7834a6c18653bf8d861bc29dec19f03d14eee397844711b6259a9dcc12918b54ede11f842aa76b219c4b353b380de4eac13653b18ca21142350c6a10d4e18da9d7c06b00ee11fa9d6c0770cd211ba9d5c0ed01d200c2223c42f088d4ea684791c903724162939c1a724e54e9e290853b0a6e42d228ac43d0a294e9611683d7274706440e053a183520384112539f845e24dc0e0887591a221d29cec799079515fe2c685890afe2cf27d7c6bf0d7a18da4b6c96f12d93eae06581f0997332b465a84eb19713e967d58faf037a06fc7d24faf9f8206e47d74fab9f7a3eac0dd901ca73701ac9ccc04b0115)) (q (ReplayFast.packedGroup 6 0x16146984eed9dda159c7794ab18b0e163c5584ab3956629442c28ab8ab0337d41488dba9683159c5a0557f8c02037c103483f91c220faabec6ff2acd55ee20884132af319a403b8270aaef1a1497c52c98c8e094c96492a0aaeb1dbc3975573803e033aab8c4b30d3550eea1d8252aadf196c22b556d8b4e4be2ab5c0990cfe1242ab4c0950179559e3b7853b0e5d5596329855124cd558e207841102861c7419055618d0a1abaaafc94f0d2d557642880b89123000c00282a711220c3aaadc7a70d5d556661082f71799555e31d95558dba1a62aa9c713063530661eb8c18aaa3024c05e554f8aaa078c0b2554d804e059aaa5c7a70e95552633e935e90a321444415547881a0e92aa2c88711b61112aa1c1e324c954d638887d10e9554ce328954096bf2d845af83d916d954c63be876f186139e632d8e6d80ba102272fc7ff101a1e1272dc709026213da703c54f1b8304e40b34af195e62bc42e48af89783103c208840d1cbe381c5e08e5b06364b84a5595310e2639b46e08c051cf221941cb95329caf094c397895711092f067038411081a54d42088e5f081a30142098e571781397e208840d0742397aaa0c04d08a154fe37f872eaa6f1c449c24e5faa6e103472f8381070e2ba2a9ec4112a7710341d055398ffe20343be55379c0e54c472d8411081a54d619295338742397a72bc2f11cad54c62078411063652ac3898dc11cf20d24703552f8822104ca96c06b04d152ee35c94baaa570f8c4bd5529880e1e3449d417387b205cc3aa830706f20d6c4bd952791562312a92c829046e0c0ca0b5523849e0934174552190661bc238bc71b0e2d547e3c687b8a92700c49d59492aa3b1ce43a09362a9371b74a4d847eaa371a1c357461d908a1872a8cc7f910121bc2a8bc4e10de55456229847ea527089409e9292aa2706ac3d185beaa2320b439e8780aa1f03840718030aa1b4fd420e550b83221e341da550987ea4db2a83c76506e9541640e85c908b923f647e88cf03164b9aa81c3f9085551ae11c84d328d554062eb81c2a9ff22bc45c54fd911221f2816d1ff205a0a248a854fb851a4422a7cc64d088d53de41a9300a9eb172467654f3a9e653d48928289237953d614b829121f153ce7fb901905163f3a696c58f0b0a34b2a78d2850af10d761c4816f0ea60d72a77c5870b1a342aa76c17d0af52b4e2e48ad2a9d71e2c9d041418b1e49da09ec141027a0892a74c4fd0ae5539e59585d7158d539611983e3103e0e3420c54e3881e067c112547581de1b04a3a54e1833e0f3aa6fc7f70ded53762688cd0a9b71b3407884caa94705cca5154d9876e535420d54d7876e535645b88c6a9a74c3c16e53f184764fc2a67d4cf154953460cf9374a99f33cc26b8cf6a99b1c4c3a45347846e4d1c4148899118a1072a65c22b09ae209c2ea9456a9934a1c0825463833e518aa63c0ed04c60bb2a62c4fd0aed52d6a5a81a50631530e16083cea983193c3a254bf900616faa52c6cd294952f6173821b06e952d697094b5063552ee17d86e4a92f525c0e054b98666402aa5bccf30bae2e6aa5ac71b0b7d52ce47c8930a963066c0ae81eaa95f0c1c97254ad860e0ed2a55c137063152a60be8578a74320749d054a785da098c1d354a581e20bb2a51c75506b552860108160a93f212c47e549d834a0892a4dc07b020d526610a929090e3041c43881c0a92f21cc45d54958c7e1112437c5d710dd524e1559294a92308542e0548f89fa4a9aa1ac3ed28694f8607893e0a91b1114a45c0b92913215446e548783e248340f7811b0096021ca30548580a24ec2a41c04b26f200c2a40c04b28ff4de4045547d842a04829f6c23b27d951ee09b8166a8f318843178748a8cf0abca33547788c6128aa3ac465099551ce23084789fdb409c7eb82791fd951c648f892ea8df106c0e1946d90e62332a35c0d9020950eea1584468deb20bc35586f4a86b50ec154842b04120834a1a546990065042a33c3110061519641b933ca8c70aa49b65313818e4c4aa19c191286551860cd819d006150ce1ef9432a68709049a1545f834207ba43bc85b10ed51760cd815d03d9516e3fc88010fbd516642a8954a8af4bec99f5455905e514e35586f0a8a31d7c40a47178e2e2052a27c23f289b20dc215544b8d760b72a1bc19f286d512602080bca88f1a3c15d485f81ae1ae442f54458e1a1d22a21c2a9282208549b6544187ca207c20d543f81ae0bdc082543d8bae207422e543b85521fdc3fd83cf042a504297dc93112b2216c49688990602035c35c92fb287326141428106a86f0aa4a1ad41110060f3aa19c78d076d50be40f942ea86320dc37b542f88361ee4a16c961118d1ba606881ff0dd150ae44488dc90af226442b5429a5060dcaa13c7a30b85509637982c30239508e3548636a84303240618030a83f170c2e084fd0bed507626b830327d9506e17b80d7282d506602780cea82f106c9fa8104a82b3ebc37b479d8f3a068c18b83d092ff1ae417c897ea8270394a08c2a9252925fe9fc895f0dc921d643a897ea81f039c090540d83321e441db540b85760b22a04c0e526d1501e035826ca80b09b41ba53a1a7421172a01c1a10b81500632393d525921a729ffc1ab0f4617029fec461098d4fee23084cb0fd320242bc46e9876e0a7494a46e38dd21fa437153f9845a) (q (ReplayFast.packedGroup 6 0x369e6d393ad1b19558e30186072ab71a1424d554b8c061f5c2f655358f4606ac1e754f987ca0f7c58254ed8cf62e1e32295c295a717142e485bf170d2b365668ad3159d2ace41987848f0f20bc3c34ab195622acaa37c63d2acd50ee368955a9f730254ad44fad916e0ed279ecf3d06660cd47d94f3d9f720d247e64f398c2e13e2799c12b03761674aa884f9120e213a796c3b906be0c62790c8330efa3bde40486ee9dbf13dc00684089d9f560c2794ea987e60c7a740c4e90b8a3a02751c76f0b213a062dd8e498b3a3352432c349048a14bc37e812b10ca39244b44e7d8c5209ba727c685093d39264408885120e255cadc4e39963e163c66b4e25848a25a2700c62704d937ee34884a09beb0a5c8864def8c2e124a6ecc4a509b9372e04a80b89b8f17b40d085f69b7717b42fb8d9f8342170a6cac67b1b1f1b6c34c4d87812a19ec2474d8186be09ba6bac35f0639350e3b394ec982711bc03684829813011c12948f3812a19ec479848e980700fc01c8fac979f0abc0d383c8978704c4195830f118323041294b5da7b6111a34bc64d1ded100e2d3938484bb011ca7c40979b76097404b8d8707d2100c34b43e98c9a011c28d943a84bb56ec6dd40979b76025c12e83e89183048c44043e99b3e361c7678dd90662104c1f48bc9057a3a04ad787fe87d3376429d85351e7a0fa4796425d812e36ec6c3825d1b0214e46c38d9506621ffc20884131812095c5e4425d84ba14c412e85391bde0fa429b8e008e0f08b4a37425d857a09746e382bd1cfa0cc4381c64d008e50ea201c3310805097612e8696836b04c40da46978ffe09e46fa425d8c9a011c21784030662094c12e888088071ffc13c8ede87d3103c20681e70faa10020dac70909f1025e6dd809703690a8e3e882a18c9e1d2a12ec7ff048e103c20884131812304c5e48309054106d63ff82731d45025e6dd8d87041e085c04b8d9f1b2a36040f480470c9a0cac1298881111204a42178b5d036a0a8c1d6825d1b1d0a8e21787ff048e103c2098bc304b620ec046959884bb1ffc123840f0826103418483d7178a097412d887d107619d404682ba836b14e45b240979b76361c6018dd91b0e3b3c19587ff081e104c04b8e81075a56bc5e140978252010c1958d752b5a56cc7908f390cea188431784330c8e094c4408889024606d43d38096836b1ffc12384130e963cf437f87af10fa0c3412e8bce812f010c1958d430c8e094c440888511064a3c09188c1129e025c74095b30cea3aa434b86dd1e65025e09487ff08060eb433e82a3054e0c3c1f483eb06161a5c16c82d7012e1c0c3838829036a0d549b74c03881e300c7108dcb0656304c1d68dfa9c43193402383432875300e60185391b95300e1958c030a7237ea70ec64f2a6937ee32680471b8e56b4ad98dfb0cea188431782531106253c99b869d2a963802601c32b075a103c2088c030ffe104c12b8bc292e3233c4b84dbb9b7654f470e4e1392ae254245fc123117d3836412841c980b1a4c16347438c4218bc3a14b5d881e10442068c03180a0f5c5ae4dbb8ffe09ec7094d87ab7a571c6c395631c4a103c2088413063252ac18d80271b761bec31787130576393c7068e210586392433e8e39085e1ffc123887b0cba390a71cc8db255d3886207862f08260aec7068e4f1c7238946dd852d0ffe38841a395c905a6384aae4c40f082610345e48bc3178a15841ec83d7179e17ac5ac55c7ab7a571c3248e24ab8f56f420784112aa6393aae2c019004e033aae1c4472b834ad434c55bf888e4f6c27b55bd8ffe09d43ff8273082210341d08e9cab771ffc1398ea8ab731cbc2c384f6ab6f103c20894aa85430974150887eab6b09cc13a8e9cab67103c2098f86ab6318bc18d55af85a63aa2ad6c40f08261a1c7c355ab8cfa298aad4c59d0921569e05e85d125412aa637b811f0dc203fc554528ba516123aad2c2fb06062b5aaccc40f08262f0616782c50d0e0aea3ffc7ff2b322f02ad1c6270d5d56862078411026e0c82acfc30305f62f5aacec6852605566e46c86ff12ae1cbaaccd57b2a5e11faacbce5f0822103457283a51c394ee62a193b8ab2b1abcac9c62f0e89564638895818272153c9b85545802a00840b34f87813e0aea7a8c09301713bde023954504a535d620784131ab71a4405582ba8fff2f0420884130ffe187c13547ff9782104420987ff04d131863b58b03a4c633840a08b208fff31845e0806b2a7a35d43ff8411101a10343c28d5b0eea2c0a776c0ff1545374633f848e98c32f046e88c609d930c0c17d8bd49ba31ffc4068dd1114238ae3be92629ba355ec6e895631c56159c7c382911c7138ae7a882911c553746abd841108261034ac08269030e00545878afd08a20e04a9e8eed1dee3744764558f80321142931c56524ee160c2c38b2498c32f042078411082631849318451002a006413886290641498e4068bc12af608742bc8b21081e1ffc208926319ca1df439b831a98c320345e0957b043a15e45908187101a2f04abd821d0af22c842088c61081e320c3ff926319ca1df44508c29060e372a931c80d178255ec10e85791dfb163c6704dd18a9a152c6e88efd02520cd4abe93b524c5563620784112aa5562e37e84f6aafb18f419a957cab13102430a84f6ab0f1024ac2c4f72b0721144724ef39692) (ReplayFast.packedGroup 6 0x96c6da8f6b1f423a4c04982492c1a3cdc020842f1742146c77e88d11a8e17e45088f930aaa37e40c281810256558c7ce844911a6237441d88550126010444780bd017206643c8896f01aa4a92508c25b1b6a3e8474980932c1a3cdc0208ba10a36110c46e8855142237e450c8f9d0c8a19f405e85d12571286612d8db51f423a4c049960d1e6e010430186070d0a128c05e8017004e06bc0b04a1184b636d4b068f370082212e0dd95508953180c303931684b72e8412d8f9310962864ae886070c064c5c7b585eb2c1a3cdc77e85551bf201142a38f8b0a3623446a386050bf23df466f8ce71422332446985a10951286630386031742096c7c993171ed6234477e85551bf2061c6bc960d1e6e01142a38f8b085e146c2c285672bee3d547ce806d2662191433d8657088e286467488d309de21fa425cba11dfa2344425873d24c60502425c25b2a563e4a12dcba10a363bf430186071efa234c483825b10963c5c2a7804f1f16159c7aa8b4902c13c5e468825b0b0a161c7be88dd10d21714b068ba10c0a180c6fc855b087a4c947718ba11dfa23443018f17029630c439e8c4d0ba2314a78bc1292c1a3cdc0228ba10a363c5a425c8d104b616147be88d9124a237443485c52c1a3cdc5d0851b0c0a180c0d785dd0bc6212c6fc855b008a10f49928ee302523c5e0ac83311c8d212e5d08efd0c06153c0f08f8b1e2e16743d98f6b2aee3e7212dcf7d11a6241c46f8ba10a363bf4301825b0a9e013c7c5884b02c20784b0795771ed6167427a84f30022185c248484b9dfa2e842a78f8b0a36049409b884aac1f3e742e288050ffa181478b87df0f66339a7bed60d1e6e2e8428d8443008e391a12dc6030b8a58345d0855b0c0a3bf43888519004223446fc81871af2012412d8c6b8226022a12dc6030b8a58345d0855b0c0a3bf43888519004e37e421e93251dc604a41258f37008a10bc4078223043e202c3038f7d0c12340468f8479275a304c73a83750c4e31ac2518f6b091220ec12d82ed17f158365d08efd0a963e2c46885571bf2061c6bc84731eaa159c2a88f930c0a11dc7be96058c1233825d0cefd2c0a3cdc32988a108a201445d0560b8c0a53be2c794ee974336d4b058f171dfa56f47c588d10c0a084410c8df903d206e42918ba0ab77559410882190c062284add560bac163e4c77e96051e6e58344508df8ac1b3bf4b028f372b7a3e2c46886050a52061c6bc84731eaa11dc2b38f7d0c12342ab05cefd0c0658263ea85ecac0b3bf4ade8f8b0a3e58125d0cba10b0a2e92b03c0630cbe116ab02d60519ad212e771870909ed12a63c5881d0b0a08d448384350256060427b80db0e02212c49b894109525412b02c8d10b0a580e3028cd2a76b1bf49da92aa828318140a04843908a210ab00c8ef1b0d3bf677e95fe828305046704efd91a2181477e55ff8ffa1814405877d24ed3bf62c38efcabfb01b499855fb900a1ff430185ed0bde079c3ed55f98a9656f2afbc64f101e1ff47c5855b0ace1f447aa806d2662189c23a86f70d5d57d630484a7199957ce6168b630b9630aaaf8c7d10c0615542f655ef8ca24f62aa5c2110432180c2f7954b03d12ed63018bb30b062ed2af6c54d2b7157ae7c595e98c0a180c303849d0936009caf3c62f0a3157963d38744abc70eac200552b8c0617ca7d0c6030c0e2d2e055869109452cd63ea85f096631c4c18f48d196621e9c59a952b0c0617b42f9851b035e2d2c2a885550a8e3cdc6fc8f8b008a234409595d6965f181c5974b319f422cc4a9588050ffa2cacaf187db0e7a498aaf1cb35165654ac3ea8b4a9f4354ac302860316462c7c2758f8b26fa1454adc87111dc637e47d0833515d557863018607093a126c00b95d98c42114206ec4d1164d036e06d80dd107538ae4ab872a96632cac59a87d11c552cbe5978583166138aea958b4b8ffa202c7154b35966a2d2a578c60315e12b263018ac8ab03181430195b29693009c010813726623b8c31381b5094616747b54b35966a3e4c3018ac7164a172c5914b3587fe3e4ca9588050ffa181410882190c063c5c3ee87df15d6576459a81ef009e55dc7238f6b06563b8c38981372b02059c7c5873d0b3a2d142c18b48966b576440287fd0fba2cd4a95821f0c0a0844405860702ca1cf42a78f8b0ace3d549d695e1026e0dd421583a4abc3181c30293ad2bbf39d40b0804b1c8e09dc6bc55d99e2e3e4c10882191bf207b40de8ac6a76b4ed43984b35966a3e8477c95d915d52d2e7c98b4b164a3aa62e48b2a9697180c5914b359d522baa566cacd166a2d142eb8b4a966b172c2e88b5095932cd459b85cb15913aa677c95df1c8e0cdc19e83251e2e37e47718713026e3aa2aefd52b1c8e3be410f86051016181c19e83251bf23b8c0b292790a9e0dcc9d68f8b0ace3d52a25c0df28955776302860319be172467355db83762e4aaecc33f1c8d575e9a78152abab164cae9c91511a957463028ce0ab9f0ffc3ef53e9a7d2107252ecab507ce2972ae6d4891b954fa69f488caaa571814590542d847620ac3c585c907c654aca1687b6ab97146c28f95b91b5d572609c8518ab5f56bc6da55c786be0e82ae1c587188d56e630286032b7156f6388937cab7707a42f755b98272144aad9c43d264956be6c5828b1b2556b63eb95a983ca17c2ab3c3530619)))) (q (q (ReplayFast.packedGroup 6 0x35fa622c6050c0615647c7859d1a1e160c6844c09808218fc30186150cba196c5db8c090a7a15642238d131a2e23642e48e2a9813010430286030c0e10f499295b90a36111c46c89570e5e30249d68ed5066638ba604ce5d0666382a5dbc6050c0e39ec9d68f5c941f010431f842f0c0a180c5078f710a62111c46988df17462edc21e93251dce092c43f8ced165f181430384871a0e340c2c28b2e976f180c2ac8f8f0b3a344a5d4c6050c0657225d1c6050c06185c37d8fb92b923e3a507c0410c7e20143fe86030a7a111c46988d912ae23c42ac8d131a2e17242e5872b1a3a2ea437d86ff0dfa1f741fb8ba11db523c629e863f085e1814301843d264a04e428c86fb0e561cbc3d687b111e20914199887f1dca3b5c766867f057e39fa478c63f085e38cc7268e1b1c46092c43f867f057e383a278c05b01aa18143018f990c7a13c428d88f1141e3cc45d18f85087a4c9476e86ff0ede4eec1998e409747016c2788a0f25952d2607a86d109cd283e06a8f990ffa202caf68f850efa1dbc302860712de159c7a793ad08e639c41428d7292df181467248f18a3611540008005008200d47988d732bda11cc7c28f4f0dfa159cac348d180a64ec2278d5b91f0a3e6406a87fd10161df4290876f19b5115630286070cba196c73893ad1e9d016e06a805b11a222845a488f11e62010406a863f2b7a3e1404a84330c0a180c303896f19a633546638a0f088e13bc278848711a620ec43f805708aa2eda4b7d5bd0a3e3e12478cb49100a2e8c31f8c090a6223c2447c6030b9e223a478d5bd015e25bc4788f8c981314947404ba3ab7a02bc40282110432180c795859d1d0233a42e985d519de2e541ff81ee969356f40578f631ece3c942928b491ede23c610882190c06335466b85c90b9633744788b90969356f47b18f671e4a149440287fd0c061a4c66a8cd70b92172c66e95cf172123c63e981ee91a356f405782110432180c6f98de503d637b42ce88d10a3a2e8a468cde51be656f46f6859d100a3a04301888f8baa33a202dc0d500b637241458dbe908f0a2c6e4425b8c824b0a097c59d036904b6420867280b7146c05780d5044608642ab854f025a02b412d812f11a219f402d8bad07564d7c44788951e563c9479888471f71016e33e863b012609242a785570a362d244788f631e4a3b5c3848041088e234c46e890700b523c64b78f2b0b3a3ee44788845036a3b4a4b7c041088e234c46e88d711be21544a7896e96933d9c798804129da1b7475e412f81aa146c2ab854f025a096c0498249025e3e147b38f31086a19fc31f8041088e234c46e928f120e2d245d68edd02621c2427b801310fe159c02b8bb78cae4cc47a7412f81aa146c2ab854f025a096c0498249015e086411180ad100a1ff44058bb71ec63c9431f8041088e234c46e89071812185c02d8ed70e262eb41e793531c661e141bb8279025d016e2a78f63086a146c3028607026206d427b80130ace015c7a2933108724eb43168e6900b635a4025847500623d840ae92630c121cf45cb85d119e93026483928f086a024c1248b49175a3b5c098870909ee004c43f856700ae195c9988f44976f19fc5db8f2b0b3a3ee447a88f1112e21140da8ed316922eb25dbc67f0c7e010422388d311be3ee45dace3d05163aea5d6c713174304dc18f4b4987564d7a12dc6050c0e3a147448e8d1d1e18fc020859d088e234c46f89071f72185c27985671d0e4eb470782791ca904b62a785570a361814301812d11a22d247958f2504b63cc25a4c0d50c7610bc9ac88d7129e2d247b3867b2aaa3af25a4c42f26b2235c4a788dd10aa234c46f804101aa18ec4b78e3315a70a2c759496f812a19ec24880952b4d234630286031ede3e5c7c6825b8b3a337c6748585164504b62a785570a3603540968e291c8238f4719863f0082111c2ce809511a623744838855036a386c3898137063e0ee471181bf017904b606a82bf0a36155c2a780af100a1ff430282110432180c0f7812d1e563c947988f030b3a06fc5d68bb3176a1cf45b38bb708560f8c569412d807e1904223803f0c82234c46e88df120e21544448c09051e09e4148825b012a02f405c80f511a23c4c786859d0259096e784832b025d04b639081b5025a04be7348ef11dae0d7c93c412d836a025424680bd092202e430b80f50456036427c812d025e096c468c1bf1ae64e6c738425b8bf235041a788a710f1035606a960d1e6e096c6da80411742146c77e88d11c8e19345a481af12de37e42a78f8b088e234c46e8907111206d46048ee3072249e409b8ef906be577a4b7c96f1693583479b8e470c9a2d246fc8c4501aa583479b825b1b6a01045d0851b1dfa234430185471f1604ac22388d3120e13d42c28ce8988b0354302860304b608445a4821903d62eb4468858517652d2606a960d1e6e096c6da80411742146c77e88d10a9e15547c58f930886234c46e88d9120e215449280bd0bba00442c284f492df035446886050c06052c622858518990356b068f3704b636d40208ba10a363bf4468844311ba22244b78f930aaa37e406a814b1c8e28663268c0881ab2e84b068f3704b636d4020851b01aa110c508c8dd10aa55a24b7d60d1e6e096c6da80411742146c06a844311ba215404a8efd0b3a3e2c2a78df9037602f206acf6b2bd6) (q (ReplayFast.packedGroup 6 0xf3a747ce8f064a0cdc7664e8f9dd20cac7654e85908e001c06a95af051609e414895f11d7a180cabb8e851aae3962742ce890c063a147378e691cd618242ce8c4c9c9314947244e858c0e18149d68e851d623ae42538eb29d1b2bbcae18af295df160c2c78aee9d13153cadc4e858c0e309273fc8a1108d355e6ab8df982264e6a6f2c35f0635347606a87fd0c0a202c68e48479b7e211c06a4dc98cf621fa65cc5472b792e8e0f285f294774ae43d38cb890db10bc29e95ab256a4d6230cc02702d113c630286070cba196c6e444ef804e0582276c8dd00b721547a84007800e558c0038fa1015e0b22003c0d5000e0a2c02d44eb812a06bc05e405b80b613c400384eb007e035432082451d663b0c33d84ef09da3a9c0f28b351d8e21b40b244ef8cf602546da8df90a36154c2aa8e7e89db08443fe83d308564f54147827906563a8472c95c71d3113ae01f80d50c8257bc27584ed1d5a111446e88890c323a9c277825b1d8e0cac5548e988c33180cad644ef868a096a276c28b01a913aeaf780d50a361554145803f1d5a3b1c27582911aad13ae0258db51d7619043b786fd27760d141998ea71d320794004c13702c1001e02d84f109d6010400395ef1c51001e06a880f0ffa1bc46da8e4d1c7a186431d80410012000c00386051e4a3ab4604867b0dba55544a588df10fe124437e84ef09da3d042aa8d0c8c3318ec01a80010c0a38cc70b8d510cf61b7423995551c5e196c2b38ba31a4513ae27586191c9921c63eb85f28c33016c27895ef147637947148e1701aa18f46da8e3d1c6614ac04a8619088e21c471b4e81894e581a6f2c05b09e257bc7148e3300b6035451d863d012a379251dc4f100b6035440787fd14761bc4af795f11ee23d0404a863f1bcb1aac65cc6030bda17cc28d81af088e2d26a4480bc947713ac278805b1c9a28ecaf88ec69477016c27884eb1c9a28ecaf88f70947728ecaf795f11e8128ee04a80d50c7e57c430c8f81088a21c607f948a8c33035431f80950c0e1864273851b01ea522c223461981aa18fc22288dd10aa3792275c4f100b6035440787fd0d261bc430c84eb0a36154c2aa8f711d8e3d0436e94ec89d736d4719887109d61b7470b48718cf6025431d8ebb2aaa254c4298b49017913ae33d80950c761ff430282110c0621c47638b3508563a9c65c86991296254c46f8853092202f41f08c4109d63122438c67b012a18ec301955512a6214c438461980b613c430c8e3301aa18ec301867b147621544aa869d266e55543d395a91d4d28ee04a860310e302f40d785ee8c33035402d84f10a36154c436863b0c26186433d8eb31e4a1b749ac876f025b04b446a486d80b613c42a9851b01aa18ec6da886d1ec63acc79284350dba57049ac486d90161c843fe805b09e21df42a9851b101e1a4c37880d50c7636d42e28433012a28ec22294ed10e2234c46e88d70db61b74369807b11be21544a78ebb1b0e12446e580bd266e168406c80f908fe070422993dd10d928ee31d8f2b18123ab437e876f2aaa1b744a58a3b10fd21c604a863b088a53b446988dd11ae1b6c36e88df10aa253c75d8d870922372c05e93370b42036411588709cff10cc440888711b6111c7958f4118121bf443f4e478c763e045db8dff9b2a129c4a588df1b0d37e630188871106214c4a780bd0d3a37ce0d787a70be137a6025938102cd379630186070bde139c0d780f5017d37267ac93ad1ced2cd60f286030aaa2cd26dac5492b7135e632e865b1a43382c9d68e2e95531c4c5544b49835e0592554c555054513c602d8de509e22d246f484a71bd202bc06a880f04461ff410886071552372243bc877020d2d266908ddd0082035431f844511ae253c46e8855012a02bc30186071af217bc2f6954b035e1e9c6ff80b70cf62d2434a4d799a42035404a86051af21dac3b78e030a8e37b42b38141164135e66ee804101aa18fc22288d51082237442a8d130c0e19cc3688d4789ce03d405c4d219a42350630185512c1256ea690c0d50ffa18144058e031a3b1df43b792769747252c4a6883d108210242c1867289e303546f086070c0a4eb46e282791b7d016e05782110432016c2788df303d62e8a689c6050c0e197432d8dc5275a37825d1ce0301aa1ff4405877d0ede2e8c507cb9b0b9633ca278c05b2bfe13c402d8a0f1a2657b406a876f0c063e3c2ce8ce90c0a180c2c18cde9a2f1dbc3ba8efe9a2703547b88d170ede344a68bc7fd10161df2689d5ed1ec6344c30284711e8a33962b38ce49a273d843048cf29a0f1814303865d0cb639a49d68f449a07527c2564c458c2e184c76f4c098c0a181c32e865b1cca4eb478f4b2f85163ab2421c433025e04c44214a0f89e2016c06a87fd10161df45078f25165e39945d4c2791c512cbe7a0876f0a6618f421986050c06181c9d68f1f0cb62e8c2ce8f2b087a4c945d48ed3165e1bec125887f12c61cbc1998e28974718143018ef31a41283e405805b0ffa1df427880d517461dbc6048a0e974703545d1865d0cb62eda5d1c0d5008218fc298844711a6237c7b88ba3107a10bc40587fd0efa203c3028603141e311409c8ba90c52340c21e93250c6a114c773824b10fe341c73d93af08fe012ca4994069a0f180c96b96070b06161c2438b449a0703543028607176e3d746098475050a) (ReplayFast.packedGroup 6 0x210446e8855012a114c23c8d3b0c0e351c3028ce108aa17e436884e50ce62a743b9823926dd24f62788453109611e423f81130ace25bc28d8e650c7e18747348d3b0862115430285f90c0e110446988d5107a237c420840908ae3114007800b00c2017c255887f09221c043c785a109ce2a7467086d1047219cc1038773127925be4258e650c7e187473484f10c0a180c51d8d8d12de39c4298844111b2255c59d8e6f0ace16746844b3b8c0a180c21e93252b7256f472e8b3b108d28ee4258e650c7e13c43028603000e00f42228bb711b2255c51d8e6f087a4c94ade8e5d167755f473d4a3b8ace334a4b7c84b1cca18fc278845308fe11e422a86030c0e044c27385ef0da206bc0f18847176e011422388dd11aa21a442086731812582c65c8153025639ba425c4f10ffa202c51d8d8d12de39c4ab2877d1812212ca4295fa92df28ec6c6805112de1ff440584510c46194c9be877d1cf63024737852119b525be30e8e6909e21ff44058d07167657b42ab8e6f0efa30242b3896e9677354c27886050c06211c0c38d130a9639bc2b3859d1675344e3fe860510161df460492769477187473484f1042208640578007028e28ec73881eb1a0e06ec6b24a3b800e2edc6a084f10ffa202c3be8c0919b6212e2a28d1312dd1876278843108aa3e8472a8249095236340038bb71096558c73b863b0cfa28ecaf085510a8a39ec737812b0ace1bf430e84f694773e8472a95631cee19f42548d8d0126001c01e8a3b1cc9212e2548d8d000e39c47d08e55176e35e4732863f008a111c25488dd1b1a21544254d79828e39c41088219095236340f581bb1a3a39ac23b8d659aa634860c38ac69a3b18245cb4d138ace39ba683c60708ee57d47354c3b82521bfc9e0957c92d309144b49335113d30263b78e7a912301ac1af8d810c5222425dbcbb7181214e429d8f409813148c5db851b2b7a14e47954bb78a362edc311865326fa3024729852f1c7930262788bb70a36188c9be865318121944afd8c3b2bc211dc2918d1c976f146c2788bb7009a11dc9d892672bc2341c29d85231a3a56f46894d1d8c8236bc7b18f751bfe3e32689cf711b72391c7d14d078a36148c71e853b2b7a394a5dbc51b0c0a180c5db8c3b2b1e144a61dcc3b1ade14bc6a08d7e98770a442918e3c981330247cc852f1f0930262a085291f1d2ede28d8bb72b7a14d429d8f98976f14d42918f8495e318143038d209183194c93344f189e2341a448c31b07720baa336c0430686094a278c6070c0a4eb470586070c0a4eb41458e5888ab195c32e865b08aa224474995fd1cce13c400388471b4e35e4336866f06660cac5db8f0703c237e40b2855708f119b632b865d0cb622447498d790cda0a3c68e466dabfa19b2278c65d0cb6224474984550cae399c6bc8331067a19bc2788d1c91230a446bc466f8c0a181c758466d9cce13c60358d8088ab197432d84551cc22eda22aced70cb6197430686150cae181430184551d4e10f49928e892b7a152c3888d131812146402281250042111c62d933111a6061c7338d651daa048c27844559dae3b0c32d865d0c1a185432b860508aa19b46bc866f108e155c61f8585187519be0958043030e3a4c2398e6726fe0d4c1af8ed511820c32336c4551dae19b46bc865d0cb60a44749466d9d86196c32e86150cae11cc733937f00d636041a98ed51af204c418688a310ce39fc021815689e3559c9bf44559dae183430a8c091dc611542aa8d130256011462d844711a62374483886909ee05642c381af0c0630c439e85f288ab3b8c60484e91dae3b0c30686150c2611542ad8147112235e427880471d0e19b433788d311ae30c4483894f0e7a1a545788c2d0b9216142794ee398123b5c761865b0cba183430a86130c063b8c22a8eef112235e42788047187e30f4743866d0b92557c46b4eef8c1a18547774ee39dc63bbe095804518b6111c469890709ee161461f4ee38c06001c4238da71dbf078c2f74ed78cb6197428d8edf176e56f476b8ea70a3e302276fc65b0cba1484299853b1d4e11546da88469daf146c32d865d2b7a3a9c291851d000e1154ab28da69d87197432d8d1d051e35e275cc04727753ac676a93ad1cb93a9e30286071cde4eb47a54e938c0a181c6b293ad1aa53a1e30684449cc31c843fe880b2a61347630286071dde4eb47304d079c5e0a2c75848919a3a355c00380d50cae197432d8d79176e369c74980d50c0a181c9d682c10cb63b5419986032aee341c30a86131d0e02641618f07075a0a9c448928f110225926d3c6050c0e369a749ce67266201b47564d1d81aa3a9c4238d57000e34746dc8e9304f239ea749c04f026e201410c835f05823a4ca554ead84f20a446a94d1d9aae3472753c847000e03547538d8a9af318143038d789d4f201410c82c30582385c1e794ab06be09fc7054d57908e001c06a88050432180c7448d571c7a362cabb88a12be238cc7148e410c7e149422088d3120e04bc70d8bad0586530a750c28b1d793a160f092649aaf001c73f95af1d0a03544238ea700f63a841458d569d4f0354302860708fe4eb4750c28b04f23962742c0071cfe56bc7428847043e1ff430282111016181c23c848308724eb4609806d0c5a3a841ba82c31d1e10ac1d04ea1809e201410c8137175a00c404f8e93a59a))) (q (ReplayFast.packedGroup 6 0x3aa619a92b09d4f14dc6fc4cdf827e337a5a7c57f169d2b3611c8acc9d3318fc9e34c3b866a30ea3c3c40f0f0d3a5e02084469d1319149504d958c763652743c40b2afd39fe18193469cf70fcca1b4e77846e50fa73ac239283939763268e5c9c3b151c70e46d78a361b5a601c047180539c61ef950a9cdf0fd4a314e6b845a5102734c22f2879399e2179358930f10bc4c3489f8492227a47dc82b11f539962a795369cc31384a3a44ab895639d272ec047088939661048215023d27fe72c8e5d13fe0f5c4e74e5d87b20f944e04e5993ee28341ef89c28c3b14bc30e4e55a9e60a1c14a8fdc9c8f024c33e82a49bff14e42234df98c92111a6d3c5a70941366611e94869b271d9ca544d8d847e540a6b2c5e71ac935e63a9835a9ae70fcc15495349adf027c04d92949ad31174a5984ae9acb13f46a94d57804e006408a81dd019d354e0d085be9a8f0cf41a08fe09a8b2024401871f1f5d34fe109820b03d534f634484a29a772044404860502f615e469cc07104493486a798d1d85260a64a7d4d13847a038c1124d099a120cc41a4921c9a13430c199909a9a0f341c91283492139341e1998331219d340eada87fe99bf086410b8cc98e2e0c7a635c60701ce08924d8c24d087219a43ca49af935e26c431b4a399246242a519ca330b0a28e25b0cb6118d630740a58b1098d705440a68ae896c32b145b0814f170531161ea83d716d12d3e93d8b4f24f61604692434f860e0d3a604c691015617a42504bb7a17a450c1a4925a976b0fec9a14b3b8d8a18da597c80325212b3617d80d709ae532499f498b9056262a564c0d909aa1adc2574a3b8ff6200c3ec48f1905a1df23c7c60329391c0611f84288daf148c29d85391e8256f47954695894e333a30ec04306924ed2256cf711f423a5a0c0c6ff0619023e1a483351c35003e00795f9011e06046a08f848303023c278800f0ace350445095d1108e181425686050c0e332440787fd1ef2129c2688f6719c6558c377408f89e2023c0078605042208642e281810ace22840f584a919c2165630286030b96337a254c605172506062e2808f001e57e410882191b5e001c0a381eb037606046908d6e830311dc68e8f74811f003cafc84f10c0e12a4ab288a1011e16547b1818108ee57d47ba4181801e194cafc84f12aca228404785950302211c02884510c0635bc0c38b2324c62c9439e8ea88303211c302861d030235ba30ec4770c3a3dd22cad5f92aca228404788470952181430185670b2a11dc30e92db1ec1187630296048b2b18142ca81811ad11656302860325b5023e42384a90c0a3e147b38567011e12b623b8d730303061c590408f8c0a181c7bc84a71991003e0c0800f108e3a2400388f10c7e13c40478d991b5e362cae587090262159c243c0472b7d06162b38e5a8303003c4238007095649e41af808f1b160a3c6cd408f89e2114c0078d5708f211fc089880f0ffa181c37884e6801f13c42298479099e003c4788bb709e218fc022844711b2246446e886911a6241c41e84550bf2023c2e28cb9030210242ca8593001a018402f877302a608bc22e892d176a13d40c988491a720a2c69f4181811e32e459d408f801e2edc27881470c0a023c0c0855b165e2cca0c0c6050c0605063888518811f003c4788bb709e218fc022844711ae253c46e8869028e1814092802f18b6054c0d7808f028256042ad8b331592159c7c2414182823b741988e40828318740d7863f0c062b343d387d305161c0472684a90dba38cc33d8694811f051c30286031d7a385c56483310ab64c9474c400f895628ec4788bb709e218fc022844711ba215422986050c06003c65c87110a3200649c380f508f2023c08995e91d7a364c75981bb012a02da047c8f1176e181431f8045088e23544208455011e19cc2c7858709ca348a047ca3b022603d426784f111e22edc0078cb9030a060431f8045088e237442a88d3107a1b5cad7828b011e011438080b6811f17e40058093011e024404a89450282340c7d08d3c828317e404880951a8a340a007c4f1165e302451d88f1176e13c43028ce10c7e011422388d510820614469883d08aa115c204805f2c06003c2c786730d6e1344413845d125a24bc47b8961095a1b440a3855b0862114c302860308f231140898cdf0e42181410882190c06121c43f878f02821cf467385f326b60f4c0f44c458c0e139a604cbb7028e18142e2855b19a62cee2788b2f8ace2ed251dd51509e125be3898d7491e32cbc714484b8e261d12380cd8b0376390230ec61d1c360d0c766461d86620cb471145a18b3a3ce47dc44ab89e2114c30286030c3a39a44258e6508fe18fc4b7851b095610f49928e5d0b42111c46988dd11b221544ab8701108e55f473d8cb90e2239c428c8019004223c46c68095037602dc49ec0f5011523c630184ab0c0a10f49928e5d12de146c278884b1cca18fc2d0844711b2255c30e88d30e02211cabe8e7b0e221464010845308f211fc00c8c6a8e0311546da854f1ce239ec60488f08b43011c70544ab92de146c4258e650c7e13c422a8e6f0ace12ac484884511c2236420480018002111a255c4f11cde159c4b7851b0c3a39a449e8d8d000e04ac27b84f50e021e3c2d084f10c3a39a422a884b1cca18fc003803d088a234c41e84570956102402f806111aa) (q (ReplayFast.packedGroup 6 0x5566aac830305f62f12b13ca7d05f229ca974c8030ff64ba2ad2d6272b4a0c0cb155627ac4e2adaad2ccbb05ee2ff251fd6292b4a291417c8a3eac570bec5ed5629962e293c17b8ae0ac4f29ac17c8a90aa6f2024a9b8b3aac4b13f42f94bfb97f22ffc2c28bfa97f3163c2c38bf8ac4704e42ac5621803600a4067561f88ca01e2b0ed30104160dcaab9c0152ae5586eae2831eaaaf200c3fd9556ac33007cb0154a990062024a5442e181be0b82b0bc3072a9542965b090a70dc24292b0ac64f0d5d487e864914d0662487ab09c2af0159584695383a4ac1f209420c560d971231ec1ef8cbeab73172c64f54b7a96e33ea90ed21d06564522907d12d241e0ccc91e4b5382ca0512584cb53159656e45a64acb8b1e161c691486f8b062bbc5a18b0910de2b2ab05c66108dd5826b0485c298fb1c4c18e4b8b81ce131a5b5cb6b184231f41ed8b8aac13170428285f6abf32dacafc5605847608bc11a8ac4ac071a2c15d55ff847a032c08c55fd804e0c7a7bac20b1ee957ee071817900f157e66618b8b07be31f2a78d52b29e12dfe1ea83e107c62dfaac7c20b2b1d31166228c9516f20f9c60a55f785920b3c1f982baab9f2c541148b88ab5b1c4cae7546d849e0b22611cc230cc211fa0e3c3e12b5a51b40e355f5879a0aeaaf8cca31942134464c5239845e48e260bc5d119d12dee3a08a3a96d72dec5b583d7182d2dee1f083d516f557864088803101e1fecaf055ed8d12127aaf5c09d01360892af4c13f07760c62af0d37b04e12cce2c18b32935f160c4d755df959e0544579547d841251f2ae8c55b0ac61c443a255cfa54a157a68cc43d1a3156f62c795bcab0f082cac355c9a4fa547aae1c16d06e921d63c585d1032621d2ae0c58d19ad56fe2e48c2aab7b163465555bb80d205faadcc583167d54c62f39530a97b093c1268251297956d66098478ab5f1f4c3a555ad845a0f8420c55a98a121c7a45fc6290c5e1b3a43ac1c110ea4daa1f5c8bf07d5569e1b8836f02f209b2ac7c21b0241561e10d811eaaff13fc2bb557d841210aaab3c21302d5557e2b9854b08fd4d2e0c883db2695555e39c87d8aaab0934128836eaa9739c41ef8191292d54de23094de96771b2459d55318a06354aa95c43d087215caa93c17d06ea4a9c952c251087a1c7431b4f3da54a3cf2a8ac46f00ea0dd2a85d07b04e641d2a81c46f08fd5406127824d1eb153ee182871ea9d71c443a454df89fe15caa64c6371cab13fc95342939caa0a4ca7954c381e60892a59c38d18614f062bc93c10ae552a62e182130af5529e457835aa93f0a2c1398ff0a93b3f6c145902a8f772064a7283e30e4e1eeaa49c23d2a1e538aa43d487228a09cc8c05487851609fc8705475852e09f414490e6a8c717a4a015441954250fe2c78a46a87b2fa42698be0a86f05f41ba541d851241d2a0bd41d282e2daaa0ec14b029a3102a0bc14f174d4e7e9cf845ca54b0a5c14492a4a6fb34243708d079a0e4a969be941722a53426684914920e20cd488b4f3d9e7a4a92a0dc06d098d505e19a834922354f767ee833320214f1e11e8c6aa78305dc28b5021a2720a2481053b5a76a0a5c1458fd6a777084c1ba53b5a28a0a2481352ed90564bb447d537d9a0e41d29afc2130b8134362c28d0ca6b34a740bf534788c21b3a9a2d28306e24cde09f82248f771eec463465f8cbe117a99ac1ab0346145a992c17d06e54c2e198921aa5c70fdc3ef5249827e4922966c22d07ca25ea7e2c91f118d3cf679e8fc50662404a965d2cb1f8507160e281f5038d4b2e19890109ee30d247b852398bae39a498581c69ee3150c3814d33903a21ba694d3ad263a0b9a5a9cd3316a616146944c39987229f42698c5098e34d147b84a87852a09ec8734389950e0e24520837f14850e261c4839514dd2a1e5438c3106fa2942606cc71186230341c48af498e331c41ca837f160131c6638837d16a548de91c92370dba48d2961c07304dd3dc67b8811ea4f74c641ba4d198a0200c265ed27b16a634642c58d32995f2c6465e858b195d4b060d583d0a57301dc13652b19f8e09fc7ee4f9380e63e4a952cf3d1fc10d76412823306b932d665d8b170b0a32d293dd27b169a162459c527b8b1e163468a527798a2163c57a524987760c7a866c6dd2491430686086e10dbe4332860d0c10dba42fa8a3c7fb10121e1284dc27f20c53ee6035806906e93e7687590631f330cd486a4f978e8e19527c9c36504dd3e167c986df1f093e4e8a886e1228d3e2e1ba83a09f0b1b748a2435d86ba549c20c4f81806e3f4a7bec13b04493de60f281649eeb086c08c4f7181ce1b3a7b7c24126013dae36684e69ecf04f428c4f638ff620243be4f618efa0ea205fc4b50d3502ee05f80030175399e02095cd1ccd3d7604680b89eb303941734f5585ca1b3a7a7c209042a04627a5c36102760c727a2c23d03d13ce630995569e6f1bfc094830e9e6319ec76e4f2582b23c7e00880bc9e2f08f408c4f1382520602781c6230c3e0d7c6c0802106411f8e12687e289934c7426448438496210a5e1c70917853bf6a9194929df3200ca6f4ef381da529a42fc2fb10bd3bbe11b94169dc71a2425046338c664b8a76ec64525713b5e02084449b1f18ec6c74ed58b9253aa761c22f2a0125fe414897e9d7b08dca0d486f87ba21ba758d52f2581) (ReplayFast.packedGroup 6 0x175c1f28e74adab209c22e4c3789ae135461b52ed84764bb2b69c7350e762ceab68c4110eba2052a11c6a328455b36361815a9bf702ac6fd526ba4d609c284cd6cd06920ccc84c56cf8ec615e2b66d06d066a444ab65c7170635395e3258e56a92f0644a4b943281db03b413747158e321c5440a56c98ebe205438c857a81d303a494a56c79cba240c26c56c5845208ac523527da4fa0eda481c90311ad5b0e387870d10294be697c87a10d220f3a9efc0df27bd5b063ac87570c6d58d63529634aa1b08dca8656bf8ece49eab5ec75b0ef95aee3ad96b988c24d0410d84caad6f372c9518d86ad6b08dc04182fd2a1b543408356b3860653bab58c8351edd1e4e3cb8793100223c439e873b2782119c3ca56afa20e3de483256ad8e7a23c2b55c82d0fb140ee23094daa06340c419a903aad531cd447856a78a961142b52c75b0af158f68fe853123b5567eacf963cad235a44b49d693051e0a0c86956278cca2052aacd5592c4d5a8ea918031275601ac176517984e60a1c8bc42ef849a0bbab50c237293d05062b181410ab55a7e11b841aad3b1c44288453f8a7e475c8fe8543211d549626a9524ad2346f4b4890f8ad3747d48ec852d212153668eb91f30a5a423a456c3f9267907de0fb81f51159300646488c5115e22d4600835aa7ef17ac3f0527b82fa364c95392b924f522de3fb88010ef9226e40187f70de10b7641486b911360b740fc81ff29b1226e44d8899116e23141db81f527ed5a6600780d482b720cc37b415582b600140aa4dc79b8e3d142fb5697837606fc842560d8ca21abaa15c43928553116622960cad2b0b94b3856759a5e34d42e88bb89bff00dc6ff461d8c961872b35c6451dad3d563458f54acbf1934b3a557f83c659aaa98c75f2afd537e3af94de9d4f00ec75354d18f3654c2a31c79728c54c963b39324a57319a495c43f787ee5342a4dc6db29354a4e21c92929847597c6115693a2d209d4884569184f2456aa15c6610c6d33b66768cf6a07b46fc8d8904d21f2191481e942b27a90e761ce8a3319490e761cc839d161d45de91a917704f2448a81ec4451cba010481e52b5a56a1102b47c4ed0889591e089847899db591c6784a0f941e33b2b46c7710eea4802519c397165126e608986f2935f26bc51989b8935f26bc4da8587145d26be2c789aea2d709e48b5566dacda14dc29c9094ad17044c16751aba12647fc8d58c3b24054e9e344849aa49b521cb3e50c7a49a4e9c29c851f218d2f6e5ed8d14ad1347e48fe91a71876423ab43c2f117d559c60359670ad0b200c404857b2d07084c2df56819246235ab3fd05b04f2411ab3dd67b239514fe29f90950a7a421a29fc5410a7e476ab3ed10323da09e48b1567ba1f609e48ae567989ca047280cc0e502313fbe7f79019052209dc8c24fe78cc609aa686cb0f193b161464e4bdb97b62ce45fec57d167d2f6e2c58d0c92bb2f6c17882ff17f91b96413895d0dc93f8e7f38fe292bf257ca774f558cc63d52b3bd0090522442a25cc66109721b3aa4fc95f27ed4ac629e844692bf257c5994dd1813237427f7cfef1fb609e48155019a29a0a148724ff199b2335c2688cc69fcf51d4a4f92b0946326dc5188585146d3f7632592029f8f59dc7f38fdd1f8e0a0c7e74fe79fce0a3c13a8ff09fcf3f9c80c5677acee0a64140828d21cd59deb3b90d7050a4492b3bc29104ee45e2b3ac6450c7e4542b39c6410c8e193492856718cc609b27f3c2791fcd4cae995864b0c9a476ab37c6ff0e6159b68ed853b210d59ae027854927953f8e9c590071fc63f2a9c5d66b2716434ab35c29104ee45a2b34d007051e3f2a724d089211e421c724908c9fc70a4413c8fe2accf1bf43984fe9acce407c7e882791fd1599eb339131050a4362b33c277052245ea247c8eb091d599617a8ad697b732ec17a8bdaab7b0f5cade51818d8a4be45c54fed9fda4604142829121c146068a282772301598e022854326a158b638e962cacb7010c7df560580864b22ae7d65b2b9d57062e58cd4ab7b06443834cafab8233ca588ccaf2b7a2c42ae7d6052b9d5706ae08b24946b08ec11989b4939b27342e58a34a9df20a420e4b1196222c52599c8290dc92c462c48b108aff53bc2bf8b33166d5986105821b0235597e21c843708fd597615580c30591596eb028233045a2b3ab2cc1430abd595e154819f07e60f3a98fce69263e50cab04d4c50be553760d29608a68f537467b49418a0617da45ec661268d22b64568d78880f101c3a9837f060e250445988bd2cab35e4600c1fd07692f7e600830317bd594e2f287d8aca30f74639564f8b162ab2b26c24f0589592e1f682ceac93291c2c78aa49f5b356c16448ad9f5a22b2ae4d5c92865591e2c78b26971b0f6c1ee8b8c94af0f841ea8a56ac8b0124067487587ce21d2b21c3e71929071e0a581c6ac830d0c861559fab3e59046564c0197be0bdc600564185ee2fd2b1fc2290296585ab1eca8f15560be4534563b8d021abab1cc58f1639481685092050662447ab1bd48508f958d63568636ac67163c5205631ab8a4b52b17c4611b2558b60a18516ac5758acb168a95072a2912b16c38d071e2942b15cc3114e60e6c5204d6988020b1a5efccc305f62f7a32fc4d71945018e031865e903b20746b4534987f64d22b14c99d05f22652b13d62714c1))))) (q (q (q (ReplayFast.packedGroup 6 0x33820e3c38d038d125e24b821b098628bc2fe85fb1a621d6c9a04a2f892e086c28d8101099e1dac2308c47288a4d02284c4792a821202261c497098615ec51784cf11fe131424a8763020217ec2848c478ca611e24b8c9710eed28be26184cf092e15ecb8d88ff900215bcb8e457b8442086c2fc84cf102a11842bd85b30989130e24b821b1012130c2bc44978202133c24b88ff145e1c44597c4612e3528be404851b08c24f0247fc4cf11fd241621d864f2e21125e267849711ff1184265450988761c4450d8636892f040426784970ca623fc25e8478892f040426785090e222024a9586c50d92125c31b48ff8202194c47f89051e463cd436d96fe920b24142458f691c621b6cb63490591be234c47689012dea397472248ff8202193c7608f9a8a132024b8d8577097a2cba24bc51b00361144267947288db133c232c7fb0ff25ae221bc6290c5a11b4b8f4101920a23fc21b9719086e5c84b6e810111fe17fc2fd84cf0a1239cc21c846108ca118c5178d0b2e1e15642af971d0b8a17942f381471a4e2ebc6478495092e18dc977871f2d82311c69252ef8bf617fc51781370062012c9774c8f8bfe17ec51781fb284e4a446478809167653ecaa54e73899e10dc23c4509886e5c84b6e81010bf217fc2fd84cf087a5c4c23d8509145e342c28285031676131426584970b6a169c10682212906158a680c5ff0bf611846704437ae425b7408085ff0bf6133c21b97251ce634042308465145e342c2828503089a00c459d849701d64a42680c4370bfe17ec2848a2f1a161414281844d0a8a2ceca4884cb092e3402284c50909fa28acb8f4e73899e5c8408089052dba5c9447f8e732931311e3938c46a93310dc2ff85fb090235dc7c496db08c211942318df7145e342cb87855300a652642df84972e4539ce30085ff08e6536c7a98f892de62424470845725ae195ca038e72ae4b23fc08089052e495ca629d8df6ae4f014c22857258a6614ec7c893d91bed5c8e0d2803089df005c27757218c0217ec666449989fa537ca74857510021d8c10992850c6e12642e1571f96761314265849504365b3c31b4b2f8426086c59785c2ae3b085425f85c2ae3715d42b9821b1012132ab8cc5371e69131e26284c71012086c2bd5491898a131c4019490a93316ec2de88032931509e0d59426a95352a4262570f8f361e7c31b57038d824a429edc0e70995253632493da9293006c01681628c33005c30c490b80a20284067490591fe242c36d863d0c0217ec3b784d9120224144a689490ce6184c34c40038c0217f400157018a663cba748d56f1ac534060778030922b18042ff85fb1a01242e74897032e1e040447f804d08a211cc28d890b122a5c642a29701107a241cab796f31e915c6679f8f4c922b17f42fd85c50aba33a42ff85fb09fa3382485c101009a114428d847311fe4f642a689152dba5c5c48596f31e923cfeab78f3f1d455c5e34186850b75245648a8f829f3f3e7cb79570fae265c3ab8ac53b1a955c4e2ff85fb19c218042fd846119995c463428636ae1f133c240570391fe17fc2fd970f1f2a14cc3b785912e063a42b87ce91020223fc2ff85fb27b237f43b7853b0b225c0e489883d2ade5c0a6bdcd7b1c953a4674896f6922b5bcc48489151d455c3602084db11d61112748c8ff0c7a3a42b7bd6f71c4d5c2e30085fd013219fc2494d058c0217f42ff85fb1a3e11846825709818208f408f56e389165b8cb7556ff8c0217ec24584d9120223b2080c1010ca2133c37996feae0f1b0441986eeae0b20ccb5e56ffadfe23fc3b781012e0a1b6c30085ff099e338c6678cf71ec65aeab82c6511d83392c1458ec09d4717fc2fd8ea2ae07392c7ab84731af70a446bd57018bfe17ec4898ea2adff04043288f9b0bf6133c75f86f30dbe33c2b7ed3391e01040608096fb9c4e3cd4b7bc28b1d555bd630085fb0db6136231cc8d90881000e471883d11de234c24680030889040647f81010c723a462ff85fb0a6e1dbc22095d30b21136e30085fd2dcd040647f96f50c7235dc7488f910a7a136c0808ebe9d2318e401d93db1f12188c2ff85fb1d225bdc6fb8543088e5be646c89191af93a4630085fd0b4e3da44ba88d311be122c2468f9b012a02646d982c11d215bd6b7a88feadef15249c244038a92100ab75c5fd0bf65baab7ad6f51c8a3974469883d11ba222430085ff1c4a37dc9cc805700da5bda9edc52b27b55bde22c8f52adeb14dc07a863909b54f6e22393db2de717f42ff86fd09e5136e30085fb09b6240c22056f1822231aa51cc5fd0bfe1bf429396f1147213cab78c5fd0bf61eb429385daaddf028401856ed813e00c2b70c5fd0bfe14ac37e96e108915bae3d685daadc34f6c27956db8bfe17ec0c385230b265b947cfc90712253d6eac196e49e7f24644724e5181360284948448b8c0217f433d848a9afb061c2c948ff9f3e23fc6be82911ca123fe7cf96e111fe20f4b6d8f3f2ade11cc7ad556f8c0217fcab756e1adc23e7ab74c9190b255b9e04a848cadcb17f42ff812b09e95b8e46f8920adc318042fd84d90dc23b12b6fc13900615b762fe85fb19d150ee02e8458921718042fe85fb1212242c480892309b250ec2ed56db9d8a394430085fb1cba5b1c46a89010602136ab63c6010bf65b1a186c70906195b664188426adaf) (ReplayFast.packedGroup 6 0xd0c1d6896520f645c45549188a2fb11cc86d8e5d11ba215446988df04e60a2c0238475290e01b421c84a522fa53fc86f929722ae1c0cba99049098e09448b882c3065645eaba9c0ff1ea14a5e0368439049e02ac01882bf00961c0c8bd834320f545f623990db08ea521c036801922fa039c045517d894a4a5c8be54ff9ba2455c160904901fe372a8bece5d11aa240446e885504e60a2c023917d209203fc3818f51017613748ab86d105ea0afc8bd83e71af229945da8beea2fb1ffc06a917d20f61c0c1a1917f858645ea8bec049253a044404550dba2fa436c13f9138a2fb0a2c139917ca1bf437c145827322fd437e89f827f21bd532631794fe952709fc8214a6d8872119ca64498193022a4c53657518602328aba7c2fd05e229925eec20d05d92a4e17982f1152529b653682fd17b95d3607380e1093d5d2e21c846702ee15dc2868636a1af45e486b827f22495d2641786f6a2f30a2c8bc5747a24a1dbc89457458e22241230cc0c50c315d0e167809f058d5d063fc88090ded5cfe35582c6ab9b5734221573da57249fc9f092b3275958ce3e89614a4ef49dcb19806d0cd24cc493f92b9049a103423a8439011209049eb80e52e7e4eb4b9e89caae7f1184577573d82fa04f4af58030a4ef0c0493b573ba3da1dbc8f85739aa625cde360960aae6b20044785733a3e214dc8e9415b956620240ad573181ca0bb2b97c75b0aed5cb611785cb08b9168e48e81ff0b455b3627296cca78b2cbcb5e4155a78a0552a1bc767286d5cae8d6833121293496692913cae4b1184b91c4e327b55c7e15887a107a153fe15692c6a9470f7418394af29fe528a4e5c9cb27593b3e7678e78ae3b005c04553f58a8e4fd2700c4a12e3238022d6c68d0b5a1282b8ccdfb27c21272b74d6e911c95c4e05284b709395c4621a805d0ace004c48784f6a7eb1c4490ac5a70a2d425e19983450692425a84fd09f06620d0c90a509fa1660cac84f4103a7ea040a0e1c19107be070a24bc621092d563600b804928153df6598958d1ef95bfe17f8301152d4d569aa874496e707b4ab281e896bf2d7c5bf8b8d16e5097e2d38e648303048c12386ff025221fc41d825f03015bd61fd842aa8a35a64b6154338c0a5142761d43303224c7c45d84cf10e6047c0578ec2addf188c35756df86061354a4f56dd8d8620bc37844c1847e1302b63c5631b4e157ab5cc3a925655a5e0d285050b795a1e2a896858ca61142190c3bb0641595689881e520e907e6292864d1d2d042602596de8207040c0fc8108ab4f569c17e82ff156d569e6558cb30b022c52aa0c5350a664252a92cb2501bb037458e54fb903e064c2e88706a9af0364a92547187520dca2d2c45d28e21692a54c3d727f20644a6b47ed8fda0ed2a4cc837084d52461fd96d8a8e70cd488653c1906e3dba9acc83104820fc421553379fce1bda992c6c328614bbe41a8d8ca5cb187c314874a80cb0f740324701906a1c0292ec30104ae035c35c898510ae041a90bc39f0eba1e12760c6270c5e0c7cad34a039406280401849ab9356269c0184a3394660e3c1cd8aea861b04c41864ea1901259c41b94e738d0a1282720d359044902dea4480b69af335e45ea82f5194535e617f96869a632824a364d25a132485c19890b89a1f191431f864924b9337e03694610ae2089205ac03f016a094a428c03f04b602d642880b4969f2d3c58f8cd30b0e336a600d50f023d282631886250d5d0bbe12782ee93974a9c93f497b9b264ae49924977882205d499b89758eba0dc24b5cfaf0de122ce1e982ce916300f40dc80bc9157012c0b348a5846608dc5264897878e337a43ec67d0d3906f6b4b9033037a413a431cb9119ba175c66b470b8492024c41d43b387663902369c6070226139a32cc4d5199916dea458974891f159c73c4407891e39721d9cea101a90dfe095852f0dfa13e21acc6512ac10d3e02880ce840306940a241f78b6e16c42ad406586fe0c1c3a9878d10321c9c60088ab03ee22944b5897712f60d3c1a687770f6e1ed40a38043048a14d431d85c506b222e473892e5076a0ecc0ff81fd0402063c0ca81970cfa35e420388b111661b4c32c829104f201940a98863129e1a62032c58f0b0e21f403288e511c22114385893890fb272c504823f07f207b2032c065121e21f4385c4f50e15019644b8013054a019435d845686b31c9c3c68819060e0dfc455875312d61ddc452834d115e09e41ac4c8f906e1bc20fbc37f060e07da455c8ab116a5952623c75b0ae52cbe39f87370c6d23fe20986cb102915ee11e80cb03dd06a60d49722898f0124b7744c187f2513224bc62f0e9511b67d7815a887720f422b4101ae4204042368a2e886f090421241018202133c51784370e2210ec23084c6887b052c61f4437945e040426784370ca651ca21dc4cf0af613046238a2e886f133c517857b0876125c2fc85fb086e28ac27e8b2e887710f421d8439295110de59d84372e3e5c3c31b84952522088447f88148af713045178497020217f42fd84cf191e343a260d6dd145e133c26084612921130651784970bf634c410a84c10af6200469285be9a63133c51784970bf6118426596851a4b13f466b4701873e1c02685d70f0c6e12542e04c8f8a8e2cba623c5a7165d28be2fd85ff19c1130e0d587a30799125e2ff85fb092e)) (q (ReplayFast.packedGroup 6 0x18da123c24719b1128e1fc9366884b109437090cc884b491c36f925084bf036c93f825f084720d490b425fa4fe11d4379825f0ece22ac584425f80da19a4998927f04be103421184272602082c1b8808b00320124164969507723322211d27f08ea1bcc455842302fa2c22211c25f0946012445582c924fe0dc42128423059d1096212927f08ea1bcc1dc9319254e2c22455c475114f3e14143923684bf11d42068439011209047b787f90ff61ff406d824d257249fc07293d727e635bc9a2825e90f7062486047f596360f7458247ab8b0a338a3b9c77306020bfc54a4773957a0bf466046778cee2aaa3b6c76d215a14dc859476d8a7214ec91d4679a94a1a6a33bc2fd195919d617e8ca28ccb2dac3328bb915a216145d846658cca34ac69a858516a91996a4b8c9119261614585461b983618265c68b5f09f30f9c63f44df84be047a26cc0190115128e036808a885f42e429990b6869b19943ad846e852b18fc220425f849e01b421c80492dd9096633e8d8e848f2c9c2c58cf0837f0104a4540db88ea11cc0368439037e1bcca4390db2cbe3df436f80db04be09cc14a844111ae253c1a68045048e096402480891dda410a12ccf7d2cbe53b495e90df21ea093c0558030848f009c092801908e6436c1a6804508ea521c0df8f7d2cbe036c12f827304f6435c14a844111aa240446e82470dbe10bc379806d011603d426f84dd0c1212948a684a317b632f40bb972f0286142ca1b8d1118d2095c12c8bf50026039424482ed1a7a437a251d0db028e597c22088d7129e23644ab88d3120e236c86d842f2cbe13642a3914b094605dc953972f074d128e7be846f0946185c34c44a38cae189c013812509f221ec2cd867b0946437a26cd1530abe050c280911b1a0e2bbca9f434d88e6436c23a9487037e3df4b2f80db04be09cc13d90d7052a110446b894f11aa240446989071c86035436f86f300da10e483a804b011603d426f84dd0c1212948a6834d2296136409981372236396c2b28b0917b611bc2aa9507126a20d41d044d9a0ea13642aa9153257659540b044d9945a058c018950f2e110d360258439027215249e58a2d17b608f4a878cde852b146c28f853922960a5483a425f81b611d4a4381bf1efa1b7c23990db2cbe439c72e88d7129e1a6433d90df069a147c29c85310a6e460c83d918504be46221a6c0db21ce45e423990db037e3df423a94871cba23744448a190dbe597c46b894f257a455c127929722f61a6433d90df015619d430b88d51202234c48387ff00da10e41a6907b009604240188c010116460c0928135026613e470e859b28ed0d360558e25066246248b8871307720c7c98c812523060af427c90490b3603fc6ec84a281b709fc1458475290e11cc86d81bf2cbe3df479c90eb1c0a1b7c08080db21b20d3422088d311ba235446b890710d221044a786990c1e365430986170cf219dc3d387ab0f6619cc872876b0eda1d1c49f85470aaa247c8719063025613dc27c80450b0e4ccc0a9434d8a36147c29c90e320c60a5609c88aa81b70a2c13f847321b6036c28d85390a62418c7bc90e481b70f4c23a948708e6436c0df965f1efa3ce4145827f1c0a0a5436f86f308a6110461788d7129e2354480884111a610bc08086990c1e3654309861b0cf219dc33987730eda1fd449f88f9114e25841a8834d0f6e0114094860909b2036c2584f398dbe14dc3b7844111aa235c420894f1e7219ca7becf7d04fe0a2c8744f7da2a209cc8c34e1d9c3a0e9c1d49437048231ac2374e1dae5e11bc635824107422f5e3ae8374837f11cc0df90db0a3e14c429b8bd704fe09cc8a5914d1c3a454a5ebcbd70516460c8c28e1d23112f5e87590e31c3a4392534ca6905e60bc45474a6997ae0bf45344be190663d8c37b4aa98bee17cc49ec5a70abd1246a6e85f2837f06fc1618491155209fc23a9487037e0b0487a82d300924f24898806d17d224f45f58d79060213445328be1267a118441a8b02927b01243558bef127a2f54a32808a927b5d3c1f280cb16b506fe248827f155211cc86d8475290e410c020844311a623744838855037e44c48be82bf21e906fe07f804100da10e405c917d0176023404a90f5037e06e486f824f0d0e453483a8da7009637ec8a580310b3604dc0da911a89232aa423990db08ea521c036843921ce18fc370844111a6237446c88d5251e237c42a895710822404a4990d9092243ac3b786730c2a1cbc395832f068e1ec486a906321ca0944025813701160024a87823d03c6047a248d0d921ce11d4a4386e108e6436c24890d1058240dc02080ff0172137404a84a50d36437a248c47321b611d4a43806d22fa40dc024893d21ce1b8425584dd09be1294304959d21ca437c3e88099113e19fc9ab849105a20eac1d6859b21aa17cc38981d103ba0c7c7be8027021603caa49caa921ce0afc868847321b618fc22088dd10aa11d4a4382c3206e45f60209752980304dc025825100da10e4004808b03ae07846004aa988e6436c23a9487051609cc8bc917d1552455c1278703252e0afc8bd529781aa01b421c8343068a0cac83d918922e2012c5d69279026e022c0048361292545fe2aa8f789553397446a890111ba222442a88d3251e09cc14580470e065d4c824959d21be227c9ab82f505e6137c304918522fe) (q (ReplayFast.packedGroup 6 0x4ae493f84751622272c9d68571084a54c43dd943526324acc1cf8ced29824df45c28c308f771eec63482fd15451eee17f8c68884b2c440368227011600649cd81f715a211d421287bb160b2c1463b47bb939632dc93f92b90d262fd4b7f937d06be4c6438e962d255a1e0cb2b93350ee6393c2e085c519760e543dd90a499770c0417f8a44996f193c656c7110e9531de61082fd14f92fd633b893f0b162ada212cb11275a272c113927f257250d498c92b3073e1d1c2128b8519792ee693b8c50970b11d4113939b26fa2d4e93b830114f52c460368227011600649cd81f715a24ae423a847308c21b34078929928221a1435796150c465b1c18f9371218e33649be830114ed2c1617f830114e5143693f92a725721b0c37b88330cd21432568c06d044e5c72547c2ff151d2ade55b82fd19752ae69b186370d0e4a52212c47525724c9465e83010849199633492b924fe32f49928ab9084a19942bf450d8d521a8c2864ab985fa2c42332c6a90d46143e953850da54a5ae2212cb292c9e2ae2123d41715a2054457a422780da19a412681f708ea10e404492b901ca10949eb8e592b0e089c0188efd055620243fd86c30d9a02b44e593ad2e8a1df412384f98a1a32f2123d4c52ab5089e23a92b901ca109408f82272b0e4f5c21c806d049a55ec3349331011249fc55581f704021a4c239802717724fcca08829d057e091c4e592a725322fd42878b530ab25b1c2e28147026e38042f28cad0eba1df440b8665160a2d7c17f8c1b07b613e2582cb8505fe2c1458dccbf1636161465b4b05ab9231dc63d858516092e1617f8b89158a16145c24cada7ae0ea48878c1b05fe2c225fac9050ec21c4cb6183710ef60ea25a9c24724fe07dc95c808908ea039421295871cb24f5c21c806d049a55ec3349331155611cc2878bf50a1a1e0c98d8b5297eb4a9c5ed8165218d143e9e894230ff21fdc18a871e8a1b0bfc588424788e607dc95c820108ea091c94c806d004e093421c81090cd25d14b638bb927e60afc0a1808908c20394a08842527ae55ec998927f15563804287942317ea1db42868b6a97eb2f6c286d37d05fe306a123c14300da009c1268439021207dc95c8bb927e60afc04480e5282211d4212957b0cd24cc493f8aab040211cc9d687670a021434ba594230c9e2fd49be824697eb4f5c60d8bf518ff0bfc5b54bf58eda309a5dcc475257210949eb824d03ee080440487fb05ca1b344e593ad02865d2cb9e864f1ec1109693f92b9049a01b421c942102ea1092555d461047a089408f80c1250528b63de87c30ac525e63e387cd0ac5229e3ae951089b320b43c242018d021a1c9f941f780da10e455588a703ee02241008a2c884b01b43349331004e0394209847502221e3c09e8e0104bf4a644e54201804e1364453825f08ea036c334931b1f26109410089cb2e324a62212c0db04be19a49bf836700da4cc445381f701ca104c5558439027a0904088823d075225e49f99411059e0ab4212840092f30b9416444d9914e07dc072841304be2aac03684d9027204dc099813512f20bb43308e1c92f3104c23a8473087219a49bf89cb06ce4a649f096f118d61a449eb823d0752059459786758efa19543fb871f2711136645381f701ca0224209825f155601b421c80db02c219a47c99461047a4cc41124425915623c20fbc06d011613640fb847308ea10947c2825f0096036c860931b0d2e0cc491141f783ee0b8e036939883ef229c12f84750de611cc03680db0cd23e4c9bf933106ce19d40458017003201242099435059e0b241fc841f08420b8cb4a8815044a06b40fb82468ceb11d43798aa308ea1bcc33a487ba94a57b443d44d980da13645fa88a704be2aac239847500da10e406d82550cd24c6c9bf897906a6022c9cd8017059e0b245dc82ad083e31fc6569145248e486c85f83310d2d32b6379828b1f0a41c488b91370a7230ec33b8b2f229131fe167841f075131a6ba88a8c98031884ac94bb9a7364dfc1b38f9304aa104c16782c9055a0aa41719695044a2ee41cf83f907f610840d688152e1e07dc7cb4bb9859e1bcc1d48c011a122ee46174c018ef622acb689451080206843d24bb99f0a0c0417f90c105162ee25fac06d27992ee69858a72856f0adc36393f2949f50dc0a192a684bf097c23080db139649fc9598143257201b498c8a4f05524f341644a4f955601b421c8089145b597401848a7a572036a43dc69b05d1097e12f84750de621ec12f828708ea3e143798b0890f748dc58444df8b16348a12fc78301b619a412f8aab08ea1bcc21c92b909be0124025808905920ab45978a2d08c221ec453893f949e0bf458b487b8de621ec33b858b2b4d21ee43d923689bf036c93f92b90f060954b4c914708ea01b404580e527e624fc11e897709bd24fe06d92b900da022c0728aab127d2e362808abc9557093406d493fa28e24fc06d866915552af60bb972e955701b4998914726ba097c95c927f2da220b4a088aab157a0124577c401059d2af612f8401019e0b3a555d14726ba5b44416806d087202240188977080204441674a958f0a20b43a54a2d80da11bc3c192b924fe272c959814305522cc249fc06d0872005c01380db1dfa4ae249ac7110a2d247e51f858b2b49240605582c891f359ccb2f913b0c7644e2455c7350e76) (ReplayFast.packedGroup 6 0xf744eb499d849a26744f390d9051645ea4f3c2e7049e0b4c13990ee939f0dec4cd82e7049a0bc4424964d019627fcb3d499d849a59ea47bca35140e08d44d14849849a26747f1456b8e9e570a258c60111ee54a4424856b09610dee1bd8a2713ea094412783c9033e273c173825713362834178824d22ba0f844f2437b84a2093c1e4819f13360dec4f389c307c626f24f3c99b06f60f94500437b93360b9c4f3825706f5279e128824f0792067c1e58789144e280c17389e713de26fc178822d0ba230121bdc24d144e266c50b837b074245d2602d4fb136e50ba50bc251049e0f240cf89bd049e09441e5878913360b9c6028a1714023f96178822d285d285e50185d1142d30161278c04933749f44cd4a2784a2093412783cb079220049dd499b849e266c93b4a258d26217a4e8c23f28bd26de34980af05992676011801b0115266e41b8d8d151d0b9e4e8824d049e3d64173499984a20934a1b86350c4a18c431690b9135d2646349895e85df09347f142e785ce2744177899109cd0d5e8d283ad23250d561d8835506ae4dba4c8c24d049e4c9a173c9d1049a093c99389d105de54044cd82e7133226742698a2685cf09444e895231006093c12682e7042a0f4440494bd2a02006c9e49305136e0c044c98991131e0c1c7f29116936f09444ce89fd13e626dc51289e293372744a80824d049e006c51b899b060226649e49304940b281c4d185851409403e06c950c944b0c1c041900e933327441778a251332266a512c9d105de135c26a8a24933313444cc49cd939a28da985c6350c4a1d2c3be4a15846e285297dc3d92d3d4b4e1cb96b485df03c436682eea4831adc2688b32a42349048978333242142b6128824f07e642b295dc0cb2c994a6e127973ea52f093c93e962105894a1e126915ca4fb093c5da946524ef282416347ed8462020c0c6435b8fda0d6a501c1ab140549b6412950c99770bfc3388cbaa4d344f4928c78324971d741d05247829a053c5b146798cf23d6291dc31107a148ce36695eca4374d1c67952178e7a5cd265dc23b09a21adc65d520781425062902c6eb0dda5b0a750c6c31d41469e326863f221146160229184a31330fc26b8a76a30f550484747598eb219aa8c2d5d7088d460e1068215019a07aa8bec3e31739288e5118a1b138a28042eb898aa2f349b48e751578666395a509c03b1db906f60de93a89407094412787a307a105ce016801b13b2280c50989f9144605cc4f44a8fac42593234fc4650d3d19de33b8301151d32ee41493e8927f32ec49f51518472217e26b885ea29720cc9df513d90661df289dc5d5269544e635782c6a26f1d741b950e78f320fd49c941f583ea49f285bc90712c6599a85ac8311edd34f611e80cb20312f0e1ef93a29173529c45c4a2190625bd250ed0c5216e148c9254a158d6e5b7a4d5c51d216916662cc95d3088500be16782c907da0aea015c82905f21b9a00ed0e7003900963208bc2803b28540178025005600744d58d3d143a163c51050e9a84e17ca873c02f004a00ac00e8a1d0b0a26aa86bc08324b943461a287029fcb0a241398fe4838308b40c981c0a19b535473850c184322052097c0470c9a2d7409750bfa5361cba85cc75d06dd42b60cf83c8a14b079c96944fb8bfe17f427d509f848a191c33d94fd04a5306641a933c96bf2d7c60c509989ae4bea84bc835084d419e9628446a0bf20043ed50498dea5a4281fc1e50abd3b0e1ef8ec2a06f128c7cbcd8d106a0e9a7c2d097213d3d861b3826e9e731c9c8994eeda50e4cfa74bc23f29ed390e8d391fd0666441a70ec837277d38161fd82ce87e320c41f8957d26e937661ef951e9b1f084c10581ec9a7b1d6ca954857a8d6215ca254d2581e249a20b5cb31263204fc0b54d11873e109a66fc39f0eba0dc4105842c9983187c314896a8a231c642884c77a4fe52925afc3e516bd30665af8b7f183131a655082fd19412fd62ec8b9697bb44f4919833d21712f565ea8345213d2f565ea9077065e419a5eac32d068e44725dcc8150b662c425c2d6090bed240e120842c89bb240c26e4b53ae9e2f541798a8c96231c5428b4ad187e64ef2549c1a72c252a1e1ec951e94af175c11793a0837f06fc74b49b18d1e0efc15d46f5a2f22a1c86b466584fe43d2304c60904e62a4a304d049051640da07fd0991a49036e07f80da8aff0b0c08f450fac2a1df2286c6810d062052264d5eb298510e65ee842a884b187cad1422788ce07de3b3952681ff07dc23a847300da10e4126957b0cd2089c95c927f26624e6c07f86f5084a1ab4352963513621d84b5487730a1e4eb4366881512f215fa212c42508ea4ae407f86f500da089c0458049273607dc334933124fe55ec1268831242e1434304937d0991182641887d30f7a5b641b3881505ca0b12286c83106be0fec21344c9997a2c2421c92a70ae254c4b1a442588ea4ae407f86f524fe089c5828831242e30c45a98bb881ff01b4113808b00924e6c0fb8ad10cd24cc423a8473084a199458892b9264a1b0c37b8833075219a4126843928461aa4351850d2b5a4c74264973d28225c6415f94d1240e295c17e80ff0c12417c143903e94af58ac9028a570c112c4695c86c30dee20cc61893250a1a3a32332c4752572109436186f710661b44113866503ed1096113939b03ee)))) (q (q (ReplayFast.packedGroup 6 0x41e48b686410666022c0b080f5035e078482380b5812602d212bc24d20920b54173802d00360d4c12b907907420fe40b048a3934207e41268fe305ce09444d18257135e010c13c89ad23524804789864b1146239c46d92d7088e477c23991d8935f094488490f7187644324d6c04304f246a490086ff1d523c4c3258587217d268e128824d21a645a48ac916d00861dbc4f949a1828e07e412889f11a0e09e4332d47321ed07e612681f9209113b6126824f232a09e48aa41f9849a09440fc83a7286e0b4e31a86250c6218b44d741f98036093416a816d0faa0b9c128802d0e7a059c169825705b207e4883853513da28ac4d694370b0a28a20fcc25104f246a40fc91f885a70944126915921a6459c83c81f9866214d44ed416d85aa1c8431a802d00461894126824f00361d143a587790ef63f8c04580f502da0b4c8aa90d30cca41e40b0854f0aaa155c0f0916522ce457c82381f9008e13b2332c24d21a609448ac86250c6a3f8c3a5851b066227944cf89e10b0a277433284730e06457a332c24d0ae653a42a389df0b92459a169c24d1fc6006c011808b05aa0b9c17880db05ea1994169906321ba26845028a3109ca363423c86f30a96154416190e321ca18242b395da934309342b996a529d2152c2a38213041611e4872811309ca07ac4e642d3849a3f8c00d80230116036c17382f50cca0bc428d8251051645c4169907b06622784381858521b627742a585728ccb153c2ab857308f2139451842d3849a09448b8802d0036267c4d183311b1a058483d416d85ce093c0b6827305a619920b6c24d1fc6006c011808b05aa00b40b6816103c223dc1d089b3141523de1fc82d482db0b9c12b824d1fc6006c011808b05aa26840b6841f085a274c16c814b07f226fa16cd06504f242420b6c24d1fc6006c011808b05b20ddc16a83d304a20e8447b9437141628140b68417119221ac0c689b3019626d40a589d8936b27242c289c69367561c2728d3093430ddc16a8251049a267c4d089bb136a50dc505839f140a50b44d98a030802179c0658d3e9437010c4f9c6ff22ad27c6128824d13e243ac198917293e3094412683491f3127ae4f889eb09a227ca50bc0410885283610b90c0941709441268bd686db188c1b64a07903e4bea500c22f22750e661cc8cba825f1494097402b8d7200aa4ffc049214927f620a8b5e93f70fd4a2149f987a62f524fbc3e529f527d63ff945093df1e5cb2949e980f634821aac63506a9279e0d1923a93c720d46884321827e0c824b2c03f12c9229611d88a493af08dcb5949d58eae5aa24e7c1011bcd27060808eb6936f0404793499d820235aa4ccc1011ef5265e0808f76932b040476c499382023a2a446c1011c6921be0808daa90bf04047bf485182023d7a319c1011ee515ae0808f468817007416882e727550ec6411886e875f14a4799437b845e4e7a1b6c6292b590d768c093da838f08cc0e343558ec218ca16cd47527150b5e077961e853f0e0c1ae429ba7c234a20b9c173049a13949264173943609441268173286e133c07a81af05aa0f4c065836d139e04749f8807b119222344f482e704a209341278257070245548ac90d3208e0a6c14f830710a105ce16b82d5004600a416c89cf07560fe41b6823b02e50b6616c835486db0b541fc8a0086ab0b541fc8a0485b3133c128824d082a2664065958713f10b5e1ff82d593ea264c16a837b07fa0b5c17382d905ee0bec50542d9ac520b9a16bc24f058e1a4c162899705ae08e411b8a0685af09341b6915d049e46344ce8ea5015e0b5c16c88271052281a16cca0b105628da16bc2e705ae279c1d882d9075e0db4205835510be282c4f9856b146d217e173885f14350db61b68993a5760b524c7c0e725210db64fa82d506f60ff44ca8251049e0dec9ce82e705a226041b6899313fa27544fd82370d720e2c26b89b729dd0db64ca82e7049e0f544f0898f13c60db44e04995849e0b9c4ca8a0b2c9a0b1c0578693140e270e4139150938308ecb2682c7015e28924c6c2e705e20bd450542ef84160dd216ad29705aa0944127837b273a0bbc4e189d713ed0bbe16a8251049e0dec9ce82ef13820f544de42ef84a2093c1bd939d05aa0f5c1f089d485ab0b544f489e705de2a3c07a8a0124fa265a177c251049a0bbc8b78307250e0b9c17c89f513c50b7e9f8930f05bd0bbe4f782ef131a267417382d705b217ec1bd840b049e0ebc18383552e7e0db24c6c23b047208bc4e1927d13190db641389e285df0b544f78251049e0dec9ce82e7081609344fd89c913e206444ce8a8f058e49f44fa8693140e28dc4bf822d10521ae417c810122ba0b5c1aa42d594360b544f789e7075e267216ac9ef05ce093417782d505ae4572177c5fb05de094412682e708162804178823b27e22334103816d06da27e61ba875d075127d694d837a85df008c00d927d01160bba2b5c5fb05ce102c128824d10564fc446688c5040e15ac49d49ef86f627bc9a18a8e93df279c1bd824f058e1aac4f78a0093af0f6c4eb49ef93de0f5c4e249ef85ce093c8c682f9143d279e128824f06f64e744fc41f58f1a207c54381f5285d26de4658959119a2174173824f166626dc73b49cfa15a27e24cec2e704a209341279199233e0b4c8b7499b82023c2a1bdc99b06f6273c50689f7133a) (q (ReplayFast.packedGroup 6 0x167632583332cdd12c637e86ff096238f22cac6050c063b94ad98f8c8963560470d44a981aa0e3e13f82791c2d0be612a8ead050a354210cc0071b5d066646f956a82e3192475c40df8b8a037c0b88199100a181486090d882e305c41ff819981be180c822417182e20f4c06f85c5101e201411187fd0c063d1c2ca90bf07f61cf487187d904761a4c35582bf1efe4a540cc85cb17322d6c35b82f9293d06666758b9512fe2f9a0b8c60302e2283c06f8583095105c606f860307fe57742c190dc81bf24ac65081710dd2037a0b8c38f1256328461690e5190a0f540b8860319d2171410882190c0e07bc786931721dd037e1c7860319d243946428199125632842028171185a181c666860519c2203c11183ff19ea207c3a8929517d2037c35d8eb30b3a12c42fc4eb3901e088c94a8be905e23aea3a8c3ff19ea0f543018ce903321e4414e83b7116a17e659288c529c90e3e8728c85125632840b88c2d0c0633a42e2880f100a088c3fe86070b2a42fc5cb822d1e120e3c679873d0fb21aac15f8cf1252a2fa417c955b1d66167475d438f87aa10143028ce10ea20e3c412960f0bf22312759ceb31256328435582ff19e13c264958ca1185a439464283d502e2180c67485c5100a1ff43038f0d0fbe1674aad8f08a1cb24ac6508171185a180c674821921ca42fc5cb83f52a120f847d08f0d21df167478450e5a1de2fa44958ca102e2180c67485c50422086430383f30af607bc550931705ee439475d50ef900a0864b2b82a92a1242fa0b8c171194224ae3fe8211085636341fd90be82e356048888c85185a1814670840521de0f540b88cf30ea220942fc88c508321ba61198b248bf3180c67481990f22181c66682230bf222d449d83b70d6e1aec14e8cf127c62fa20b8d5812222321461685c5100a1ff4302860302e233d437487dd12565a72374cc2d2b024444642817119ea202c1ff96ad0b2905c61ea84050c0633a40cc87910c0e33343028ce1101e17e459281710466539446688c5040e3a1c45a86e917d144464028219079a0fd41f990bea1df087c405837706e2318c1bc8c2ca1cb167475950e3ab722e0254fcaa70b922a7a86ed4f519f533be6778ce919ea173466b50d9a6462c842c58cd2a18324ac5814cefa182174c2e38ceea18333742e48cd4a17f180c856d0a519ea33a42e88b96a14b3f145ce85c9172941ee39e8b02a08b57742c29031965617245914fc58b96175c6774faf9e4e30ca7cccf8f069238f26e7c08f1c0636fc1998dce811f023c77383311ca53dfe2688b990b9633aa2cac6030b2a3dee7bd85d52b813dee5ca85c717213d1e3018607199633342e58b8e9a07379c629488f80ba3d1a2cacb97111e335a254c59509512b166819596958753e456183d915893dde00b936497ef0124a3f4adb9eee2b6c2c78bf69eef16242c58ae29ee7103441b871483ef07dc7afd2b91b253d1e2b381870256164c489883d120e5622799c54d11a11d7e3af81770ae93c9eadf8c2c9bcf2da42e88c4c8dcf232c4ac881b0d72135c6f386e69d6f20dc75b4f0bad7a1fdc6b249a182e6268405a4efda072412c199905c9db3470487c833323393ade36084e10ded3a9611c81049d1b209c37341938ba2064a745cfcb29723fd273bd43708dd38d627e8574921b55ac46f890c9bcf0bec35c823901ae2334462885d113250e26d5d09521020ccc8324d9985aa0ffc6984d6b8c9e56ba69cc0751a7135160d587a32a2614541e64d29937607aa690ca0503d5344689983352221342e07780309983033406288ae997713f4a6285e52acd064e0c993b31f8a4b322d2c193045e1692602c4d704724e3a3afc5731b261d7c18e43c1878210025ebc135039205825eac7970fb517662ec8cf485c31aec170477f90121fec3bf4b5f87fe07c259dc053027215340b34b338e22152c9b8446d8cc2589a00ec01d08d92ae600e8ab89557007455548ab803a22aa597c01d2c692a3e00e8cc0950f0074a644a37803a4f12084c01d021128d600e8b2e898f00742634a31803a342a515c01d2e1d126600e849892d700744b541a9803a06a2514c01d2829289e00e96a2944b00749894a05803a51823c9c01d0f2527c600e96c093db0074a1449eb803a5b4a4f2c01d2845278600e946693bf0074a9b49dd803a2cea4edc01d1a89276600e8d9893a70074a8e49cd803a3bf24e3c01d2a1d26fe00e936293770074a4149b5803a50824d9c01d25511a8600e86a0935f00747d749ad803a4b1a3f1c01d0fc5268e00e92d883e700740f94795803a1e52473c01d250522be00e9284806300740184637803a18da1adc8c9118a22bc45a835a81d31a6cb8c93a701d1228e7468c308c63396405642d9a062411212bc7190b5214620b9c0230a3607e416a910d0a7614ccb57402383f209347f182d5005a008c127801b1146095c05a910921da4194886863d0116058407a81af03c205cc81c809309da43f41268fe30036008c04586310c5a0b54016816103c2075c23b8c7108e64f6c92682d913d513b602080b7088d0b661268251286e0b547f1801b005a05840f08023011611dcac38a0b05a502d60fc824d1fc60b54128802d0046006c27688e705b209e48d4920101160584199864b01ea06bc0f080b520b5239e27681f9049a3f8c16a8251005a008c00d916922b2) (ReplayFast.packedGroup 6 0x3c707838f1c99084617c9563090a003c140804501aa525446b894f0c7e5a641088fa3095a0e3e36d92bc84230354b4c82110ede0be4ab1800f0502011406a949511aa210431f8455011e19ccb3186db0dfe165217cc2f907d203541c78281008a0354a4a88d912ae023cb4c8e53096251ba1f4c00f0502011406a949511a620f422a828b04f213c4b4c84a708b6002c20386170502011406a949511b2255c047946f1d8d0be67198ad301a90866a4492ae84230a04295863f1d32237446c886912ae0a042a18045028e10fc04780df0766180c27492ab2cce157c6f9415580824d42007c48f050210fc00780df0766203c3fe80d50432084465c8db505f2211c74c88d510820fa40aa94530da50fa614085a508a610fc23c421184320a042d2848f0ace10fc06f83b30ffa18144058e3d07d2078c2f8877d04210fa6140808f01be0ecc30183e90bdd08662d2848f0ace037c1d98219108e001c6da8dae84330a042d2848f0ace08642f880d5011e10d4729876f091110d621a82808be3035406f83b319725a6413c8e3c82ab0a0421f86d7008a18fc22a800f011e037c1d986030da617cc36881af0ce6161c0aa45a581aa13c42d280d509e2003c23a82791c6d169613c8e2e89ef0f949764219850210fc06f83b305f2147c36b8cb90431123e047860518510a063fe848f10161df414044ab8ede339212dd55d04b512a69ea803f2ab9123e3a880d517525a62244c4b12cc5003e0078280890f061c1bc444f81be0ecc71e8db51b7d0be606f83b30dae0be47a08e030a3e36d47c742f98dae037c1d985370a4237746da8f2a801f1ff440580d50efa0be40074435811e1c0a1bcc6491bcd0a0604786051145088e1fc83a8811f0a0404782231aa22bc414280d48447023c140822305220352140c379089e10d414084871db617e47cc92d10431121e0478487091212a422780df07661ff4302880b01aa1df42478b4f1afe35841a485531a9912a6229843f08fd1226243843501be0ecc41e88d309123de4254851b04b912264728919108a23a442688690ace121c1228431011e113c06f86050c0e12ac7018d7f0256148c0c3803702a6017400984f709ea2cf4596808526c2122438284d310461692255c349108d12a621a828101be0ecc0a38f790aa63b4c96880071b45121e1bc844f086a037c1d98e53096238f42b38521095238a424388e5108a13dc0958dbf0aa63de2243c08f1aa20de42438e3c8953023c6a883791c7a113c7298ea711a620f4243c48f01a9088e2f88e92811f088c047884706f2113c21a828101be0ecc0f2804b1ef20584004851b0aa604947738e1b1db63b4c37e864b090d088e1bc84350502037c1d9822303ca012c0048e1b1db6159c2f8866e8447023c42342118abe2d3a047c44f011e10d41088813044612a444884aa8be309e406a4435886a113e06a838f2d3110d621a8e531e360d0c1408ee71c06037c1d980071d1e36e221ac44f05023b3471183491bae04dc06f83b3000e10d46ce444f8502037c1d98345068e386c6df8137000e362c21ac1e325a90de606f83b309d232e46da85f8842308444388eff06f23ba41a28e1e86f3084470f8379042221c477f860301be0ecc1a48ba31ba90de610888711dfe035431e84550c0618141408ecb2b663bd437e843501be0ecc30387a70fae3bec1bc8eeb0a56387c1228349000e366c68b93170e563bc46e4896286f308441bc88711dfe113c1a48e1e889f037c1d993d91ba90de643882111dfe0a0476580df07660de43eb8e1f0caa0d242278dd5026e07947724379842221c477f80df0766180c70f83491baa07942f883790aa61952438c21101aa5a6413c8e1e85030a04197832d0656394c06f83b30c06211c00385551dbe362a140c2810662051c18280df076603546e78cb92d3238f42918e5b05f238bc06d8e168ea3037c6a083b2885318a4a024283949a292c2c18a5085030c141408283108d0c8e00a94a085070a0c19980df076607941bc8b3506450de606f83b30c0621c2191cec70ffa202c3be80d5101e18147d186f10dba2c22141c0071b161ff406f83b3166a202c3be804f01aa079440786051c2e0a5c6a88161004e27fc71b86f70dc22c22140c2810ea2388a140cdd701be0ecc2aa8603000e3b7c6ce421f94860de4522421181be0ecc1408cb906ee087c302880b0c0e08441418b1908520cdc1918b351e1a0dcc2b393ad1e0d10a606f83b3050232e4108828316320cf430286071b8a4eb46f685671bc10a0e14180d484230e2c1c883770ffa1814108930116250a067848e0b0502012c1bb839107160e4c40587fd0f0210a40044b199c7a159c578442981be0ecc3fe821103ca10a458c42819d7235441408af101be0ecc7848db51c7a0e4c1c883770ffa1814405878116813ae619f828d1afd382e75c8ebb1dcd37166e2833d1c153c267848e53068236fa784c33d067e380a772c55302d13a3e02781e300110c8e1bb80df076649e459a8e8f1c360c8c7114de7866a4ee22d0c8df120e16825b3cde70bae17245b34ebb867e386a75cc329064a394a72dc5671256560c72d4eb3859e0b2415884009d5b012c0b047518ea23c6c1958ee69caf0d7c1d34be7808a05649a784429257159c96b4805807e395a3a8c333068a3b322fcc6030c0a373cad98f991bd9))) (q (ReplayFast.packedGroup 6 0x438e06080c721b943861e781a314a20f2a86ec41111ce00c4112813f06e93dee925877c96273434650432186422c4a6a6c4351a99173e7bd8ce919ae173c5cb4211842253ca865c315138d17e62fc96cf0c6d430631f812d08813c4e0bb8f1299571d8c655503f8be640fc2f650bf8d8659c2097d1b1236a46ec8ce91b9025e43e2857d74b138d42a69538b02a14359b42488563208b218cb44501facfe40e213ad10322c609d48db4fdda1fa476c19991a09f47103c1124fa1a5023fea332c66520c93e6677296848fb70b5445587da9d031cf42284e3985f204f42af49739c72336a33fc62708dd13766c98b02894f137499d430da72e0c3204cc67f0132129c9458e80861f25cc1874f8fa1f6472c1488ff884af095c2af4f8da10a0d248e74f8591563d8a7bfcb2b160e019457e4f73938e3c5a7b3c04520c93d86ba083709e8f30c47a0caeb0b1e30b2795c6471fb91d9e3b383a49e4b06240c58fb69e371034003857d0ac11a3634684cc9e2714042ba4bff91ce0e824a0c9410be52fe656f8bf917fd3c3670b90ca9e1302842664f078afa16542af46cf856a1b3a77fc80d043a15e277dc9f10ef928960608a249def22bc1124ef58f464b02778c50d0f493bae4f8913c9dd3193c37c874a9dcf15f4a604ee58d7a37b20bfc01f02fd21d60a588749dbf083c11081189db74294b3a4ed388c2139a766c73104d13b2e75d85a503593b1e11e81ea89e3101c2784ebb822a04341124eb99c1e0a026cdc01f1b353ac686c8cd69d2752942734e8f8742451a6eed1271bba42a2746c82d0961394e9bf90489c9b1b0c16882e7082620cc4f882809c83036c23c4e3d880e09ba71bc36705011d7e970875e9c6715645a74d9b802a366a659d4330ec618da539c5d716c529be5398a41070629ba655c4670cd532a62698c98955b32a49908caa81ab03542c5858119652a2e2728242853f2a945238a8d053e2a0a542caaf14ee2ab45428065151538be23f848309c24eb2714c23514891e869f987fb1edd1e763ce83d10f4218da711c46108fd387e51595a89c3704f49b84e178a7214ec29a924e9c1f1d943b0863685072ac41414e0b8396181a701c1a90b8137ce16882e70d961b1c6f6ca351ec5379e41682d105ce1de430288aa9bc31a341404ddd8662482a576cc3115da163c61f4dd78ef21dec140417f804e05fa6eac4e70901373e9888a7a9b9305142054dc593ea4d4a6dcd417048e2c7a589cb1304491dc66dc87750ee2490a6dfd1472a4136e6918876f245d36d67a78f449b5f199c7b04da3905a1f6a6cec8e70449366e0108a269b1720ac0e34d85842a08340f64d7f83ba07441124d61a31231026a8d3e109cd35360bf82249a834c7423f4d39a4620d248504317862e18da555caab247934a61458289203d347626684e6823f090408f4d1786be55e21a0c3412265344e55987830c9e27c2688c13700613396883870323ad33263d687b3239d2c465888664995b019ca0d4a5b8ca6152c6564a499492296c52081511479296e0a6814f14a929265248a770296296a65cc21b02892fde3ca87d897730cf41a0910c97530cf488142b986220ae40184b2d965a221a5d1c20f0442047a5b3ca2b0b752cd6881833d16692d063fc8ef6966b47ac8f091ef22062d9cb024b2d807a219c4298f24963306b41124b13827605fa588c3492e552bc68dd81bb20992b4e4578574850f24642c8427b84f60a1c8704aab869242ba528c4890639293601f89f290c328ac2e043af8e1200f41d745a1825606ec01e85a110c20562254c0950951292e98c93ff2b65290e1a18345212926ee0d381a3006125de3468a34912305d40a248799f0a3444835481390260a24145902e90330ee498c47b98a62164a398c07300de0892385c215262a49d436284ca86f3050c38e8d74861f192402086ff086204a42a192af06f20cd444888d311b208a49a881b10246255c789830f0e6205bc3c688190f7257244b0870b00be21e24adc6532d4d23fe19a8f129123150c4ad934f1bf121c62bc96a5288921a62aa9542908f15dc0bb81669047012c1c74815847e067c1f781e890274434900880f8522402a405c49f093a1a342df47fd844a28141c747e38a9e32da3c3c76702fa49ec5278031138e069c112475189a6036411c885b12b2526c7464007800e3dca395c0071a711c5e003947e8e2b001c5fb446d800e11b2382c0071a511be600392048daf001cb6544c9800e1322286c0070a191b4e0038bb88cdf001c588464b800e2aaa303c0071c81181600388fe8c07001c4bb45f9800e5b222f8c0071991169600395ea8b2b001c38a457d800e5b0a278c00724d512c600396d0895b001c689448f800e1e1a244c0070e2d1216003929288b7001ca71413d800e04f222ac0071375113e0039480886b001c9bc4407800e4dea1f4c0071d610ece00387e2871f001c37c42f9800e4a72140c00710290896003822484230ddc68e82932cd1037e00387151ecd035658a857d1625023e4f88780801f001c0e486f8800f003c003800f0502023c06a95cb1b09035628d800f01be0ecc3018edf108d023e10884350502023c31f80d4811f0a0406a800f088223644ab844f108e023c06f83b32a9e394c37e9574842310d46c5400f8502011406a949511ae253c17c8fa12ac6084413c82810c7e) (q (ReplayFast.packedGroup 6 0x2a1a1b6c62f06d926b695989aca3031c6c8c041738d0a5d3205ac0b502e54acea808848a55f169c2a286210942009c3118516880f095420343b18b1e0ec22dbc03b0b6d3f961f28fe4a5571a14b634c7189ca31c2954c3032d4107d61ec81f48d3f138434f42478a36091a113c2271b25278612889e093b30b544ec4b2d97ce43f48288b2d04a52f9e3818be7025243da668d64909a658e4668529d951a32a4650516789ba0e9a0fbc1dd03ed1c56024929683ef074438a415b8d52139442489e5135e19aa00ec6f30d521a8c35584e51eee21240ad8833003a27c477c86f70c521b0485f95ed1dca44f42848cb708e6036c60982272e5e3a3c10984c10b8617dc2e7910722ce09e48fc415ba53a056c37986a90d460e9ca1886c30d7e07dc581529d8752056a94dcead026a113a8b9c34922e642420adc4e502b6013494bc08b00d64122949c2f32879056e37986a90d46056c23c904900da4ae4334826f275a4a4c4e5415b82b61b0437b846516054a4e959826525494a2e1a18345215538868d790f923623884841528781e60892942c20b28990c5e0d1831693fb14c44fe4e1799ae331c2698a9a885f385c217527b818a00c293ad5352b65493e87f910121a6440c04c90ec9e1b421c87e8331234127f629b8f0c8c3727f430d4fd1a36246fc87c91b52106011c29c94ec814f0fb420f958d014e1c5a62bc55f0ac6179c28c4b41a3b643f41a49086912f476c8d090fd1436421a1c0cc57070121d611488748aff3ee486e44e58afe2d043ae8833112e4ca427296cd0dee1afc7e89425023a563c16a83751dca4ae4b1b4fd1968220cc27286f7265215fc3ae88971f7202247e890bf01860b0c088810b05aa43725c4d27b17120f8c1f28b68a2330d1419791189fa315fc5a0875d1066225c37b9587217e0dd27b0cd291fa20a5c8984b4189ca15fc93a80c90186493c16a88e71ec2225c5a086a30d520b0470793ef06ea4ae42404b41a4ea493ca32857f0192030c5a0524fa49e49d25a0c89716820ea41b8c3712aaa239a7b0d2750186032444b857f02264a1416a946511ce3d82942d27502260b0c3795275a4ea59e2941c5c30b8215142fb5275912e15fc27292748c6300c44e38630a4eb561cba0837106ea42fca1883a89ec30ea47b0517585920aec865c2c907720b3a750c69b0591225e994857f08221a8c86588331d42030c12880c911ce1aa4707889724ea432a44bc6eb1d76225c14050cb8afe104475080c304a2032447386a90d46383c161946507520dcc10882510222042c035917504493a8612886a32196344c272928321961aa42bf82510d46383cac3811d06e63a8403582c50112278494289cd01ca099418a8ab8a50b501c15d86292bf94a0e15f93ef219615fc4bd8b02a4fb0a2c91a50cb8afe432c35482510d46383c272801d0e2644f25c4cc1f07ce2e2293dcbbd197e0f8462952778802271c9b4527590661aa4128801d0dee1c4c7b150cb8afe0d841af86a904a21a8c7079471106e139497f811f14520224865522f8bee17cc2d5855e9a4f161c69349edaaaa27b28bac13f136945762e1854510c13dfe7bf8b289a330fd415d457f8afe1aac994431785aa0c5c1e74b7188d2346257fc13f04492b0e5928b0716564c7c5634381961e0e0457e49b9872e0e0457f477188320bc4a69457fa6522b0c3b8857f13720b042728b70988b068c75d4b719df22dc2561d24f0afd26e64dc811305860b0477c82d507960f3c09f8087136915feb3c87710afe4f9456147718afe1dc41084ac3aa5a41223b8c57f2782457457293290afe4f0462284010d524574561937f0c520c6c3a2910f1862306c4fe8770988b15fc2728087281209a48244ac3a78245d462293730b1e2b0a8bad175235e09fc917515d8afe45725b8d47d079d01965de8b7100ca2de25eac7e117aa17ba38fca2b0e3d0c5e1588317079949ae457857695872b0c595524f85864ca2925c235161d2a3e3558a8e8aff492c2bf4a8f905e2a3c37886bd1f09492e5da83a0a4871714852969722ad48fe5cd8cfb1a663222053c0a7057548f6016974aa477156c09e814084af095c2b1457f874e13942bf4fab90663eaa8abc8630ba617545ce514d85124532857c9b105913eae74786f09b8f371c7d5457f90665b3499b857f1fc53e6626083a08aff5d0489e923b02da5d0489e808926521aa435188330dee455c7cc933d048242bc2bf523bae8244f404388330dee1b04b05816d1f311a9e3ad84d88d431a9c41786a10f2a50ca1cdc39b296548c608b810f044932ce6598280a41720cc5474b11828e2c42902c9f12d59466612688011c1e0fa28c6c9f111e146264f88efb0f7a0a028c0c3bd063545de054849c84f745dc13d8274a2f71cc4136517384f241e2063c0c1018e00c28b8c69b079d45be1de85f09de3068477841f983f222aa8aec4e502b5455e41984e51d1e1bda8aac22d083928c62318a30a2a31e5c140513b90061f7a899c06b0eb13bc610b8a0d033e3bc280ad22f223e0a4480a478788221e1a7ccc6bf01123e6423c51278c8a4ad434c4b7b96f6449a897c25504d6101e3ff8406a24f555c4d74d43a86e4ae46a1509f8866427a7afcf5f286d4446a98960aa1df0b540f781f100962812872c1a90b794076897901d052248fa2d0c5290b4102de02080b7142d) (ReplayFast.packedGroup 6 0x20f442089450812159414180d90db2161c9368b0e8db319cc36c8ca480b71a6c46e805b23152ff6a9283972be12d3617f8cd881ab035417f84df89be2ff45a644df8b02137a991c2812e6226c2963cb2705fe2c3a55bc93f0b162adc18092c6955b2f6c17f8aac89ab2a8466684d519e14aee36d95f894374aec13c90912402286c8d44897912e1c0c223910d2b3643da2a0d08b220647c48d2853b1435095e845854123e10556b3688970e06095c0aa46d98db2403a990c75b2d4a53c4ac38f76a31f1b6c8b5d16b2215344e6898b98a0a337ec2618d5a937326e44c04f99938e047a62cd2c52c0d26e67088f770116289c4048fb89087140c5b340938126210a12dc9b918b20e1c58f42199f320864828918f0126096a10cc703207244348769065008208647a8452da0f2457c2969164a62f46c4841852d23714c5687e91050a5a4192899c849011644cc31b531390922414982cd2509cd4bee66b8a9b09ae3362402c8052c794b669f391c0a5a33ddc7088a2713014b3617f8ca0a58f0bfc54852c1905a46225c1c2af006100960128b830d2e055429b910c97072e0c01248058a6e14cc8eb4155900a40e4886815521f9201634b9051100a476a5d5c6970a7241925c1c69727052dde5bb8bab07b22e0a8c3d541230e14ec8fe52bba0f245b450d9158a25744ac8ec4171a212476490091a90dfe05c294dc09529194a26b4691bd0ede4702533c2f50602299c2688a6aa48b0c04584521993ba132a8cdc9bf05d94666828803d210d4656881869723a545a6020903897d70bcc1808beaa27f2e645c784d1172d44d6a6389cc804b414487e803f00492cb659690f4a2634d34203425ba0a2421c87e803d04b52f9e9f092b8965b2f9c34b864120a2421c8eb81bb16592f9e81c906521fa441c0dd8be6a257457c13c90fca227336c3388cd8a1eb476434b9108a1e3561c94f8b02a17f46c482691bd231618fc85dc0412d1d0baea97806b2a5a0394175509d84ca18da83fd1b9209a46d48dd85a121052b2e8d8869721f12ac65658301156102668ef9169013247b283ad6151fa31a1c1624fab8c5e5bba7ccd1d90e06442204cd19501324792708c0192701344e67c8ca3032633aa458c6872c19227e95c866905350a7e23984dc84af443437f90f6833313947bb819904ae0a7c41b8c8f277e592cb01429f89ca007412b847510920a7c4198fab0de2364c77285959d62436467085811649110ea788b02853f139400e83a904ae226ca8c84e103321a6c23b84750da20b3c581829f1b2615cc82483e926fe1c44417861f0e890a7e1e9839d07523ddc4248f471606364c2b994f12092206402582551a0e3f4414f828b05fa5d1c652425789ca007427081990d3611dc23a84cf1eee212436886930dda1bac34382bf0d561aa4acc82570ed6344c77d89f10df2375c0ad89e50f124e6c03586570116006401985952a5a31f415483a11dd2363428d8f9920fe110c44f828b2139110e22190c111ba384442a909d208644c483a80951161427685d83430656427285dd213066242c283fcf0d21824244884834323953e665b18c1118660f7c545459589ca212415f95990d0e1aa43768efb0df2279432b8d130dd627c40ad876b0d561b446c9842307820994774851b0b29227e889906d065a44aa2cacb531b8a3c34860836fa122442419891a884af06642728f77057e5664355801d0dd61bb47738199057e1654272801d08ea11dc37686eb1eee566412b904900d64dfc045862900320c748878f4684af0afca4c86a90d0e13944248d931c1e0a0412b815b09120dba12bc4e51092383c44f806b04ae022a44fd39b257516560cc84e51eee0afcacc86a90d561a1c00e86eb0dda11dc23a884907520e9c773944d1b26383c105828107823ee41ba808b2736095e00c825687830d7c244815a804b43f48e191a1004a47520ccc2c90b2a20cc3b584e5003a138423b8475099e3ddc42486d10d261aac72786a30dd61aa46898efb13e20b141e983c107423e6420683ed083e4a6c37c8dd71dd21b5c3d289e502b61e2428d859b0cae54b4168889f03313846922913f1c2a1c0a096c63f0259227e5458e111c2a227c87a8e33a3360cc483f4e15a27e486419890ba9c234304708828b21e2227e44f92892ad5384614591348333146c0cc412d825a111a0ccc19915172d8c6168a5718650f06272801d0b2a21243518d1310661aa477d82c513e21bac7bb84e11c9e1aac3b5847708ea1b442088d93084612c437c8ee913ca056c28d865704ca099c9cd835f06ca03cc1e0822515160fcc9a6859b16a637140cccf0d234e110486088d323ca06648ca4dc5985230b42c28aea87833bc41e047618ef2143451a444fa536072c227430fa58240e470a90fd1c2243dc87f9065061e4432335c4e5109227b43b0876513ca54622cacdc5058a0b2482486a9003a1bac37686a309ca1aac23b847510920e9c2088d931c1e0a04335815b14561c3c2ca903f1c653716272801d08ee11d412a939b2a5e42fc035808b00320b1416486a30dda1aa48cc8281258e0bac10d929f1b894b1e37682810dda364c12a8dc59b8a095e12b8b4ea5831a5c8ec827922bd4af61cf961ca5773ddc02583a913d94ad610581e88573093c15c46e786061b9a55cd2b3157146663fc91989dcb1afc7724a878c42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x89c31b8eb10a2a11b489587bf21891b3e5d193d7048220d408f96b108561df407082c913624c8c99a846d18e10ae6a36929f2b0e39645d182b9131e31ac23184610d8a3d8c11e8e8f146a44ac1ba85f71d62059428a90c4857351b494f958726420dd45c186612c163d8c5278b310c6200c415c86ce9707561c94f837528da5cc47c68b832b693e36313862922ea432cafe4c139f1a43ea0fcc06d1342161c05381990112304c4c784630d8a3d8c0fc961498272e8c94f850f18264c82287c835176a14342874c1397464af4ac38a0b1706304cb05861f0c4e4b042125321874241225c1ca4f2d7e2e0c31852bda5665cc454386cb13463d8a94fc809131e0d3294dd10123460ccc8f3527dacda3ac24d0c9a108f129f684390332112469c94d49a18b0e029c0cc824d174601ac044927f257203943259587253219a4ada875d0aee240c4d08a7ca14304e47564a7dacba0b241678031055a0aa491e84010e7619524d0c24d00d6039432583532526268c8b488b70f063d8c1af89cd027242822c3c587265226822c3c58701b6029c5c58a7c96132ed43574a7dab0e036c53e819914ce4f5c08f8bb5280e03843138425005d29f66c9929e94cf0ea4584839d05fe57c4530d27d22452686720858793424ca44d0829f0b0d26e609b96589343029c72c8ba3033226e453089a1048210d43c349a1875241223c3cf471606268482483a9074e0904044878694c34ae423c49b9a7ae4a641d4839d236e46f490d867119d9160699989b8814f1604026808b195a029c02681991c2229845338ead11423d8c97792d094cf01344248199011601ac530806714fa194c22887372336299ca434a7d9c223ddc0cc8f63144e4b44332840d084620d45288a671a112986026808b00d64ca2332c66505e60c045e6466594fa0bd453045819c82029a227c8350eba4af213ad0cb063d05f672d9104814f05f4239804d1092022c0358cad04ea4ca49909049249a113c32980a708a1113e1678e110b023ab4a9c844e814f2124033806b0e6e466c164953d266a029a2c0c19920ae54943328eb121b2160467046659c2201347bb8f63144e1e0c164876b011601ac28d844b2a7a029c31782b1063e286c33240a7859e0b247bb884913e2029c8ba8fb907414ca614f92d9874e412213ac17d08e6013442481991c22022c0358cad04ea194496c8ead114254e47b1875922d21abc34382c5089f075c22752d98ca2114496c873d0d5e58ec341930fa53a412296cc8491ec61d648b486af0d0e0264927924d20ae45ce13c917322d91fb643587ec9ee30b241678f7125b246527b8d66d20ae4bec5a0855f155a20647b852d9a2064306845834923e105f696c876b02fa38447bb8849033211e447c806d011600cc025930f1422415c16482cf26663c3422288d7129e0dbc86092fb0a7242246ca9092a1831cdc39f90c120924ca493f50c18e7e1cdc28d836f0ed654f4998933524fe18dc32b907921821b6c88553358d1e1a2c6eb53318e7e1cdc9949330a667432c59853318ef21cfc39b8375286e086c8cd89b11bae582c362942aa6532ac495c530facda28447b892fb05920b3c40c855ea5b3066423c806d0cb3022c0258ced1606118432c8a109c43096c71052bb87222c7a83cc27920f20cc48ac529daa7a375a8c4d1011ba243b266dd0910692480244bca47164e135c592417d82fa11e2246d32b2cda225a0bec19900da022c0258a1120ae00cc66d8e11109205f4252929908c6118495c9169209244ac80f91a7088a234c46f848d0ef6268c3bc953d0a1912363b5966d112e4bec1b6856318ae17cc2cd9189253a2a845928b970162052c2469088a53b135c54e8585148d462667887ab164d415e6178a7509ae30b20bec06d0116012c5088cdb109206641a6817d081a20d43be850d0c9e1abc4d18661231128468ca910321160cf4198924d236e4c6c8d2417d80da022c025803319b60664a928bfd02fa46f48d8904d21f2420c8da8acb0c8211140a58a1082fb06645fe929d2a4a01b41a6808b009600cc1d08411257644ac80f91a7088a237446c8855123205f497d966d0b161604327877b19c21434113417d88221dac424851b2d5a1094ada876120ae1594953817d116e158c98c859125b24c3c97352d98aca2e142c881af2cae4c44aa880bb287a512c66752bb909219a44e5931b22d2415c65b966d25f5415e3b5851b1ee21d863bd87609ee34cac44bc8971b572c446d54cdb99b611e213acced160619646c983a704e9336e0cc806d0116012c7a38ced1606118432c91ed23a6422c881924d0ce20d0c29c8f71238e336c8f8927f1caa4d4a32cccd10cb22a823f4c3a9073a46dc8de8ced0ce2533a2fcc7e90bf1414e72c94bf0995411e82390532096396c82b52938c4e0804a03526d841a133277fceff19653ae62088eb8a45346c487c92d90e05414640492d095b721ec8284a6794ce4a4c5514a6b997a0c0417a8adb14d5489eb8c94a51b3636bca74516993aa2cba878c6ad25814276af6849f093a1e7c6eb4c7798ee536a2fac5f52b66157a5a6cb4d19352ac6156909c955b011c8b44695a44e1a5491446d9a37e46dc8de92bb235d161e026806b21e2022a204c0db1eee24fc3b994f11561035606a8aac81b3133c8df904d236246f48d980410c8a111432d88d311aa) (ReplayFast.packedGroup 6 0x9664c792ab1ee100960cc802501b60e841d480a704b211e402686530c9616042848653131a1cdc6bc82c9156219e22c0c1991c22160212cc02501b60ea41d0875d014e066412c804d1ec623c496893db06b23a82246d4db1af10966720802484330134b434025804a086445080a7075209641d084730eba123212ccb3b009a11cc7bb8e111bd2022c75685530aae019c385880b1ec6132a10cc02507420ea41bb82192b0e282c2c38199014e0134325865308e6114439b825913ba4f6a325c6531d020d622c3c37707520e84012821908e61d74053848d83323d8c47893db06b20962130d18717b6161c36d863084b33a84053421988e6364c026875d06a6029c0cc8e110116015c03580671f72086438993330ca63ddc424804d08e61a141ac8e4f13d644ca10cc76b1ec623c43be84cb06b2205c5d4863122d6463c8b9863b196a43fc869865d114a107432d8943128e231441e888b129e22644a2826104b2512a0fad199008a010481941718296423a012c3a1075221ecac38a0b0112396423c806d0eba10440538199004a0864334931b25720394325817121420594953829b0d2228d433a4171941610443b581f502e1086647c80f50cf2407c89583750082111446e885504323d74018421986223eb20fad31b257259740188e01246605142d98dd682e323e4b36815506be407c8958a1711aa210432e8c2f231e43d20aac48d02aa2ab47864025ab0e282c044847900da1d743b580a703321a4c342974d26d20864850816500124a9c28d96ad06ea4eb4b0a92b9097a15649f094130b8a0a74585802522f22e245bf8d0c804b306c619817103ea009210cc68501ea31bc01380ab058a2e2c7b188f12cda273455482192572158c318886322e6441a637c6851c9e12f4b92846313465b1c93e487b88f201b405381991eee3844045804b10f51976318918f22e619cc32e90d2920b15f4482487b88f20ea41d0875d08221dac43d8c6f1ee242743bd84bd05020b244d882ce98df212423c86851c9e12f4b5d846322d2268c638487ba0ae212423c83a907421d74208876b10f648ccb8c866926360d947868c6f19223dc484e8dd7092a16cc51a90c525f5324623c887b0cd248cc42486851c9e268cb5d916918e35b1c0fc4c6f8b5a169c6eb85770abe263a636cbc705ea30ba61cc4a30be530de6009614986b4c4455184d3199d2ee65dc9065067e42525f2d39b06be422c19891a4979b309461784d118592ec61a3910c975330e461b8dce97171f4cb0a4ad1847a2b425c1c32f068a445a5aacc2105e22f32580cba92115263e97d9057271a14546d5463199b644222c3cc35187e134462042db86de43d2100c4972c2907e6357862326e24e3475840a7814e263c5da8587014e07e4100819908e6561cb5282db131e4f5c211952d05925ac408f80e1106a090421583ed13620134a368f9907f20ddc5c594dd0c61263e10082db014e161c5d18199131e20b416482cf0ee225545808d78968f3a341d04b3f86ee1e0a580d731055a3d8c6f39146931f0b6c0cc80a704020b241678b0b1af1080616d80a70b0e07e4239819904024f5c211952d176a20d4120842b1716561cb5293d707f20fb4b5883770846194472c86af0d064a0c318d4872a4a0b8417a8b3e840307e432882db009a161c0cc898d040220b43528e811df508060cc80a70b0e07e416d8b010ca2561c4c68d7901ca0804b98919b13e23d8c8a387131f150b6e05382db176a161c3b581f908e6029c16d93d7084654b40268e5917460904b588377023e038441a842b0c62561cb52819905920fb41fc802f1362580c31093350dae263a526d07920c9263e9418451249a407c28d82e12446463c8848a4d24010b8676d8c2f131e33c216dc631014e07e4026858717460b6c41682c9059e1dc44aa82e126412556035969506291dc63e088b6862b12c471e42e18eba5ab4b4288f085b7029c0fc863105920b3c58583d3053a51b4ac3858708e65a945c5804d174603d40cc82db26425a4c926875d06ea0c54af8952521960c7c1198b3f0802009c20b93692c064c8c46280d1102e22643b8944b168d0b6e23981992a5a501c32b825505b647b482a91dd23de440c8f0803f086218ec33d84a91b960914147884f10aa46dc43f895506be1a748d28723066247c4450908a85b72ff4af895250466105c4628899167e0b6c1708b478d72333a59fcbe50b0a2fa2585d40913e70aa42004631814e161c0fc8473009a066431893d7084654b45da8835048210ac1f682bf2d6219443b58ba308a21094698963b0a361d8436b901f249e026401f827922da27cc8ac463183f2194402685870c621144b56873d24a118c60cc84250c610c561ba8313062a49da318cb0103f2194402684730b0e029c0cc86af1a62021c34382c50ca21abc343863108a21a0c28d9587174603d4585876120912c2e092878307421d741ba89e7263210040d7901f249e026405d8279109e45848b69165120e159cac54b0183f21944053819925261aba527c73d0f05268669a8d2f192631bca518d22931f1b3c59f8b0116aa2c2ca518b468d9f16146368d2b176258fc64841f99c8207e215cc9f3234907e623c8199014e161c4d0806d253e07e4367946d2b0e2e8c04482b9105a5ab44ea88f109b21cec1d0837528f6263c99a82c8931f)) (q (ReplayFast.packedGroup 6 0xa3c83290f703120c9c57540bf804a066427384a508ea11dc69280bf070254b455440bf804a023c0058475228e066427384cd04361e0c708933312e902e6198919e80c3023c00583a1004a11d46c984771c2202e41d084110592018405f8dfb2666375c2d985ad1b8a156c78690c51d61034e16d912b0b022eaa05cc199004a384423b8475011e002c1d082c9059e364c030933301720b6c20893350ef6139c6e28eb11a4a3c344d882bb12aa0fd41f990790bee14c429c90728173104442484e70e6e1cfc69289dd1362375a030c2cf05921dac0aa966d1032017e2af8eb08017009423a8477099e01ec1d4839d1d3e3a6c8d8904d236646fc06c966b0082002c02b805f00c2237404588550096420c05e80b9045606c443b40bb8eba364c0a08a350e6e4ffc3ac831f10064d7c1ba408f811e39cc727802508ee11d4252843b011e1a140cc80bb158a12f205dc02508ee11d4252843b011e1a1470884cf033201ec1bb83a1082258bc3ae84a7265623c43be881703f24e6c756912b203e06bc556844511ba215405d80bd01a6543458941f98d0a24f40fc443b87520e748d891bd23662ab48d3844524c6196c21d88d282e7193c35789a3014f198c960408f804a11d423b8e111092066427384a5011e41241d483a10eba1044b1780a70116019c26686811ec627acb0a40a7809600cc89591a7209211146e288d311be029c0b98eb104f714c429c908e82e75ab42b184250ec1029e80f80a705b641e46d591890fa20afc83a40a7a256029c75885150a72147c84640a7a0925ab41b684250ec218c462b85f522e6166cb739100811f009423a819909ce3494424952f2a5a501cb38962f0c3e189c21292c1160500960b980a712020094047827b08e6029c2c393db29b659c49264587893e1a6caf6862727e6501c926427b809a09ea0b9c08f009a11cc01280a703321a141ac865108a2161c2fc81731612021c4c6865d01560b143e787d31df60ea41ce8a608cbb39cc72780310bca141482945f9811e0134012827a8b0f066404780a706b2013432884510d0a11cc0128eb5220609ecac3817326d2161c013802901563ab4162908b0f9e1f4c2fc91f11df60d24451458782e6561c72c86511ce6393c2f28e3520a64bd49ed854b13ba3d8c169427b811601ac926408f9c82023a08fca49060236e2047c58704f6023c08f80e127ae25dc053458784f6023c08f80e10f0e263a13dc0250b0e09ec8db4587804a46548818479249a2f9493f44bf96aa0bfc17a8bc4811f3904047802522060a3c8f6408f804a440c0479587236e0ea41d08a0b0ed6396407a905523a6010475a91ed0b0e1294635823d1cba465446988dd11b2493441e885512ae01ac1af80b91ea24694005808d232612fc198832b128a422c8e391dd266205922c3c025236e0e841d4808f014e440c3b580f520aa474c0208eb51cba237446c924d10aa255c1af80b9234a023484e84bfa3a619348f89733066654fa25ec783094f1fa4b0a408f811e09ee0128377232a2c049cd827a811f00948db83a1004a47b4012910304f2458c5f2919480b711cc5fe93db228e0e72012c4a7011e016c239802529b64f6cb389048811f129c02d8473004a029c0cc8ea12b0e013434283590ca2393caad869b08a200a41628e350fa61f3c0478b02894f016c0268025252d12363e996d880b73904246805b014e11e425f811f1eee12f4253842318ee25da25ec05b014e123423c84bf023e212423184bd081a00942538835120a1e0a253c48d0cba11e2246c67500b60094b58858708f1016e02d8199091a009433c805b17121e0c43d80e72b0e4fec5d18e5918d608f407a80a728da129423c914726ba118c2538381226e25d474692b927c21a446fd8a350bee14542df44a7a36241348df91bd00821b6c2534b898cf2016c073958727f62c0a246c0db091921ee05386850cf2016c073958727f62e8c012819916061e0c32795610fd3193c3e9873505aa2774960405b9c8219e407a8025014e06645fe91b1209a010487c805b1cb919e60cc887b0cf23ddc01280a708f201b4231808b00961fa25bfc38114991fa63f487831092415c8248e01092a28d497d8b0b07170e441c58b0e961746c429c9082955346c487c91b322b6316472e4a4d9596285e87c9083066246724c7ce4f014d25de1648691005d251e4189150927b1a1432c893d0ac519e606d94db1301196639e961484b319643a54025814e009433c8258861f36ac187468987da356a32cc8bf0af9192e3448de084b3009432c8259073e066443d8c77111509660128659073e19d463b8f77014e066412c8473009a022c03384cb0d123d8c325802e84b309646f480250cb20e7c33a8c772a5a384441a840d014e066423c84bd14a2415c97d912b06de160629c8a4c84b319d44248659014e251c12c84730b01251e34486c91bd9096633a8f77109219643b580a7033211e403684bd08c61184045804b04b225dc94e49438b66156a32cc0250cb2029c33cc40d2b0e39641208c6b023e038433c46598332196406d887b29b6222e5f58aa305ea299243dcf770cf2029a3c3c0e7023d19e634d8e4f059119d60cc84d5986a135232ec4611605196601283a70b0e0a7c23c458780da161c9eb92b90f0d161e239806d03321962285c50b2e5d1606265804d27d5) (q (ReplayFast.packedGroup 6 0x262428c805e81a7009400580611eee11d405dc90309b90186012800b1eee11d408b847703320ea41d08d930eba01842fa80bb0a26069c1b080d2834f1044013923106ea069c59845138822045c013835f06ca48c44c480a90bde144c7248dc51d6214e478640bb87521dec1d0875d1b26104401480272d5a03644c4836106ca1e1c3b882c901564cd405d47718742146c6c985470ee11e1e28686588ee337141b78f0d0c7e110483c88d3120e06122fac3a1004a002c23a8d9308223ddc08b801f01c200a400b8a05044a0d841b285f5004a11dc069c0d31d6117d601281af08ea364c28d85f48e3b192c24d45f580163ddc01280f508ee02346e28f0d016e407a030c02500160e8400f84772cda11d46c98f77022e038401480170bea01842b18eb080c30ea41d0875d11e2104491780608beb0e842088a0500c308941b08dab1b89002e030804b004a002c08b810f010e17d438e8381081a0be441188f700611c76012800b021e045c030808708ea17d4369804b03323a7417c88231b3200c2369c04b074e0e84206883508560be44118e0b02ce1d6ca748c471cca5af22fac00b004a021c030804b022e043c20882f902ce00c4187c51b004506961649335005d0186012847700c105ce3e0874a80c31b4c187817300c2002c0d296b116fe14b638990cb06350696369830f02e617d4030800b004a06941d04327864e14b20d2c40d0ef61de408b810f0112021c23a84e3213a51b401894f1027a3ac438e8d2129b2173c0d285bc8e3b10ac3ea88ad0bed1b4e005806102e61b4c0128117021e180c0d846d3861e01843bd875d001610440b98025022e043c044808728da239c01890dd05921e3c918933512aa5a2c0d1870f0ee21e92347cda70c5e4852187c5f500c2009423a966d1ec622dc3c1830f0742103441a82810d1b1d6c758430facda1a3212dc2eb1eb105ce18785f500c200940058117021e03d40cc8089010e05cc19096b104b60e04585425b9c42096c15f90be86431de41d0840d0a1d05ce0b986a5092d05ce3ae84112c2a1f4c16a817321b90c3eb3686930bea0184012800b022e043c0cc808708ea3d8c45b87830d1a0e8420688350a1e0c5421587570eb60f4c190830e8d1b364c758468195d60e5c60d465daa7a4a7425a909c8bf3157c2b196c70b4e579a2fac0610016021c04485f5004a51b4018847509c6043c08b85ad0bf21cf439b82c90d3619742ad8679827a19d6a9e8ac48cbb51b428d8117021e03d42a3819b0cba0c6c09f813b081e48c232ec8f903ea3c3422388d311ba241c42a818514fa0cc48258dcb2345066e20888e70f1e08940cd85f28bf351b46168aeb006216145c68c288beb0184012800b021e045c04480870b5a1cfc39e81990cb258ec3419293261d16b628d855f0f0654f409e802300610186012847700c200940cc800b08ea16b43a385b3074e42d41ce8b0b222646f22d9cd93169d16b6012847500c259b45a78d930ebe12522c3c8f903ea476482d909123f2111ca44925e80c30184012800b022e043c23b847509ba0e4c2c0cc7d0e2612f609f813b1f460c6a169c39d1d390186012847700c105565dc90f921060d248e0406180c20e9c2af928925c236ac6184061882200940058117021e157c09e8089010e11d40188d9305a5002e01288491c2211dc005840d00c2012c9cd8de91d5a022c11f806900ce115422d81cb039a4d9c21587f9106a0e9c1ba8b31011f4c642ac4061801601840aa808f0b0212f2193cf0d06de1114469883d120e0c9c83c90ff21a6061496b87110aca4dc22c0c835004a11dc7088c7d08ea066403d852d06de0c9c58f858107222932193cf0d0a6214e428f832720ca423c84690790a2e16a41f445818ef220d420684cf163e2a6c66c8c5f046249745f18eb109ce311c36686d31a4914b66138aeb175636349239086897b0e9c1c3d4910e8d03662f98140811f0094708806102aa31f41c3836f08ee023c06c8a4c811f009423b8061011e38440aa8c7d07261cfc39b800b081a11d4424819909ce27746eb84a72a5a1d6431b868f0591129e69297190b5a250a250d6a529d2086c266864b09410e1e0478155004a11dc0308e1118fa0e4c23a84cf033201ec53a8c07185e2bac1c38231207a49745e38df309ce30b46928585244e30a21c9c3a7149a0e4c1b78775094d0e4e618877521e902fe1d380bf149a0e4c253cc0f18cd12561d3928918624aec84191c1066a467221dd62516050c9e314871126fe14b413c931481730d0c05c408f80c2002c206802508ea11dc0cc8155011e08ac19384a709cd0c9e20686830d02125c6eb848c845720d420688490cb2189c34086850ec24c0493684e6811f193c1d3808f091a4d520aac06100161034012847508ee3844115876b106a3d8c528815484570e9c581928918621d7c6d541f9881a107c1f68b18830b43fc882818521ed02fe87a8c310ce230ba047d6330fa23002030c02508ea364c00584231605002e0128199011e002c0308de909ce4e6c23a847703f2451c3c180bf0eb21cfc39b9389059107e6025808b00ce01a47088ead1bd24e6c42483a12a7a1d747dc81f90e7e1cdc4ee91330d1a375a0fcd6a50caa3d8c3be8759099a49c42ac871d0a3212549524061804a023c005806108ee38440d8c7832666062652682db01b3) (ReplayFast.packedGroup 6 0x36206fcf630ac6157c2d580de833b103428d80f50eb6143c47c946d29e2023430481bf21b502de012802909c6021c04480bb022e02b441a842b12061034087800b01b6133c959825b1be60a7434d97311e0e36bc9bf83e92d5a189c1df87a529d206a405b8d4d2d2e17146e28ac3033a318c5cb8c852c7e33d20cecac30b0a320c6738ec31725047e99a8a34817700a404480870332002c4c68025021e045c1d080ad0eba5ab405d8d79017f37cc4e640bb8822009c09e819b0ab502de2f38ec6815b2c0c014805f0112021c05b800b01b63c4c0568f6f0ff62734a9686f4815b009400580db1e2600a4044808709c60664087898d006202b4b2e8d78815b021c04480db1e2600c4a6f80ad12f22cbc51687630c0a35e2056d4c10abe158c27e955b0be606747a282bf015902de00580db09b9017e00580db22cd00a6005819900be00a405b935d0176108c41a83e90de902ee55b8676816f00a402f800b01b6066405b8387017602dca4884a3017e0e241808c0c817f02dc5358cbd286a047c18090ab214614dc54240b7927e1dcc2c686768053017c0128f770016036c0cc8029016e4d748a380bf084620d498083e9041a0bb44bb8d1c817f02dc02f8783228e1dac014851b1c2221240058199130224fc58292d105924ccc01982ad146a195c1c88ddd017e04b685391250662482205fc6dd051604b489040b780be002c0cc80bf064e02dc00580db1b26537ca48822a864f02fc014805f1092002c0cc8981059e0b2415680b701b6364ca6f822b0e821f044e987cb1dfd08ae3a2821d8c3e394a05fc05f0016066405f80b70ac6157c27e9491187102fe2af802900be002c0cc8b05073a1dcc16782c91032341c14597468053017c012800b01b606640148783045600a4012805f0f061cdc00580db0332260498987830e7a1092014c05f0016036c0cc80290c9e02fc2469594817f21244c080b70c9e537c3a289bf145a25e43528efe8053017c0128f770016036c0cc855f0ac64aac3dd84e71a4a00a4a4885f309fa02da02fc05f03320874220800b071602fc41a8d8d023e0c9c01284231c220e4c3bc84451c0a0da412a937f0cc627d430f874a888b20d4206850d04021fa4273444189be2f6a1c9c835084610347b188b714a20fa4683828b21350e2e10e805f0016066406a421d80be02fc0128f770016036c0cc8d930eb6311cb5283a10416087441a842b0efa1c446b582c907da0fec99a82bb0e96187c9bf8e9286d3047c7be81898dba542a07fc8f91b723df486d844511aa235c420894f0d32184c339950a80bf384402f8025017e066400580db1eee03fc0c44327856a0c0416cca7b1482161453c42b598a22bd42c28c4883eb09943ac41898e7a1cdc39f877b0ef254f442484e70f0e277494e84a7130200a4017879f01b103fe39b873f0ef61de4012953d1eee002c06d81991092139c4ee84a080bf00942af80bf0ac63d8ca9e851b1c223ddc00580db033207d4211883514a25af478385190bf2139c0c4859b0b5612942668665041a1c5c0198d0701fe18fc223828b11a60b6402f88df2dcd07d60128e111eee002c06d819913020e846c9818883630b244f982ce831317e498240bf8016036c1d38d93033202da05dcd93016f4914141405fa0de450419a9114805320541fc8bc0801700940058017003e009c0148f7701c2045c23a805f01763ab40b38a05017e02dcb5887830702153c74e8c470c0d02de0058027002e02ec0b3851b1d5a06bc02f8f7701ea009423b808d09460e7482680b7236102fe0058027002e02ec0b3851b1d5a06bc02f8f77004a11d407a8477011a06646c980bf1606240c82480d311f206240d3c38b0d01062682684ed236102fe02f8783160502ee02f800b1eee009423a8477004e02ec0c480bf18fa069c1c940bfacda1e0c24a875f017d062605d805f0016009423a8477004e06646c980bf169e4d748a381b11d1a080205fc783169d02ee0c4805f00163ddc0128477004e06640fa80bb18fa02fcb588381142e37120fac18900be002c7bb802508ea11dc013819929be0c7405f81a7ad622dfa0c4c05f2092002c7bb8025022e1044013847708ea364c02f80bb09ba1cf40d380d9031226220d3c02500163ddc00f847701c2017c20881170052005c5028225209206261b4818881a74a4c32c40bba5121e0c0aa8c3080c348fc679405f804a002c23a8f77022e03d400f847701c200a4013808d002e017c75681670da606bc502851b2a7a364c112836106ca0184ac880ba80c3002c7bb80e1004a045c00f847500be1b4c01380172a7a00a47568a05044a0d846c980f508ee018205dd047016e47448af91a11cb64752030c027002e059c28d81af011a371477e80b71fb9017e0058f77004a11d40cc806100be02ec1d3832101a600940058f77106a11d405d81a7004a002c23b88f9004e3ddc23a80bb18fa07d419341a7acba54b2069c0610332009400580271eee11dc23a805f01760e9c41a8321081a138c08b80f501c21cf406995bb1a9a26240ce80d881a71cf439b851b11f21de40138c7d0aca53a462396a50e3a151c10980ad0b0e4cd406981a71e1a1104469883d20f243fc96b90d2834f07d459640d3aa5a0fa415a87a480bf0184206800b1eee009408b8477004e59b406983a7106a1df43ab875b2b76)))) (q (q (ReplayFast.packedGroup 6 0x54b4175927f105a536c15482c1057a1a6c23c94dd0922016c1c0923716d63b6c916405b8016044c27286d900b62cd484540b7874201ac6d7800b0092022c12689b5005254bc088810b027a2af405d82f90186032c08984e506ca22443c781a31c0203fc1ae8199016e03540c4419980d6501c30f862b0a125ab42128d68831311e41a98abd0ed6045c94a82c1016e17bc28486530a8209848d540b7816e5ab42ae88b70921045e23c8df31ec6194c28440ff84be4ae202dc00b0226139402d91b3237246ec8da856725b500a607f9049074e0a7c014410f857a0baa07fc0ff0016093404389b5021e030c0858111005211cc024824d081a04f45698b02821f043c08b83a90de9045e07f84e5021e002c043802908ee11cc06583a9022e2b94a9682eb18ee0aa416082bd0d3648dc5b586952455045e0058111021654bc272898d136a030c0248d9311ce1e3c1ae8a66821f0ea482483a905a6002c07f810b0222021c0148477049a26d417c813d0176043c572952d05d64dfc84191b9233a31dc160869b0cae1c2487c8a17237e46d4021909e821f002c07f81110216093404389b50176030c01484730092364c1aa837110121d94a0393f31562112c5a740ff801601240459573005203fc00580491eee21242398d8d0ff2110a014c029021e045c00583a7086e0af41759048825b187c9e14117821e002c0898e41073a002c087810b0222021c08984e500520e9c74e91bd2362032c411908303120b548d789b5027a02ec98b919d065a1c0c87c410f80160124045806b25b200a6005811701b6591c08b800b009221247bb8e110116239c014812d022e043c014c3a90051045e08b800b06a6104408980870222042c065882303322ed40618049034a26d4473813d0f1e4a9c0cd923b169d069631282510c6a1d146d5899f137a02d40a680228333032c27283a9073a46f48d890830c7e01140c482d5235e26d409e80bb262e46e48ce8447065a0c320c4d1b1236e0af4161918b237e19f436d8247224d045e07f800b0092022c4248f7711ce384408b812d825a55ca0bfc63122e605ce5d89064825b019c024823f07fa13046c6845b0ff21fec7dc8a27063e18bc31182bb2271045e07f810f8016012404583f92ae503fe1d487150015037e17c882303c20b5406340d396b60bd45cc408981122b841788b16817704ec57f40ada31e493202fc0490392075438b402980160124045806b00d23ddc1b9866b20a1002e005805e804b0be40b3400b804a02b4014800b01b620d421180bb021e045c04386d32d6102ee05680291c223634756405f804a02b420680290176043c08b882300be128a05dc0ad081a00a402588491eee38449cd808b1d5a01a4033823f094636341fc8225074e1fe43fd857f1b36037a056c0290096002c06d8199017602b40b381332d4a035205fc621057502b605d8025015a045c087819900162634014804b01b6021c0698783228e153c2aa8c4701fe02fc3ac8a351cbe0be441187fd006243bc0bf83f30eba3b0207fc029004a02b408b810f0332002c4c6804b2a5e0be43fe8031034a05fa069c0ad010e009405d8117021e0664005898d0052012ca9e83a10ffa0d946bc80bf9be65cc205dc3a92092002c01280ad010e045c0878199131a00a402580db2a5e0be401884dd01a502b60cc800b131a00a40258de913024b444048df3081100a601284770051022617f9664805300a405680bf04fe04b410e96b1031220d40128117085605cc3b5800b0332022405d822b115a03fa0c4c199064103fe30490db008203fa05dc0ad04fe00a410e8199004a002c06d80bf106a02245da8117085622b409681730ed603d46238cb705921a2430490db008203fc05d4089815a09fc09680bf043a20d40128029022e10ac0b9876b0016066412d8089057e22b430490db008203fc758417384aa4dfc33189f502e5022610e80250052045c05f812d04b64acc206810f0016036c62396a5027a01a41558089006103fe86d8f7d01fe14e40c44173a6fe0fa430f8172843b04b413f80bf015a0e8400580db033203543ad8c4709b21c4410e874a84ff04b405f80ad004a00a408b810f001606643c188b71ec60e8420688350efa0fa43ab875b2e62386c863822b88820bd458f8bf30b0a2fc20dfcd07051609fc7ce412d817e02b4014800b01b606644818d9301a902fe01480bf0332002c05684f901120e9c7b787f9216a066400580db169e34c482494f101a754b415582ea817f02b400580db0b6502de39b873f0822466c4df8265023e4a52056c199001602b401480b72d6235e405b80ad004a451c9ae802909c6021c044822b0e7a06fc0cc800b2d62263408b810f01b6104c12d973112aa1a6c06987f90a5a597405f94132d1653c409e84011b3e0ab41c0812d1bba1b7496387ab13410ab660d82ff056908ae05680b70f0506fe0cc800b015a00a405b8025022e043c30196b1131a036c04480870f06451c01881bf21721d645988a3515261a1486541bfad6226340d2cd7904ca0adc51a419d82960dea06fcbc107860b1205dd0df0c12573486d40b7804a00a405d8117015a240c206810f033202dc06f8027027a157c19081a481bf0664012800b01b600a405680bb022e20d404480b7120654b40ce8087081a043c6a680df0e7a0c84456946d0352) (q (ReplayFast.packedGroup 6 0xa4491245b3804236022d6d2ad1aa516ae62185c9187906262e385d3189d05460c4815107c60f5464a457f8ff215fa2d2d2a7169d166e5738af907b22ba20c4c189183d163635c895e8b0f06842de457d890615f423f457f90022024659457d88c6139a2b2d62f09cd131626292108a5b3f848a9828521d514567f0832f1f99144e6198b6307be304210ec21d079f0c6c45f86d6843b0f3c8708215117e0872287c64f0d4a274c02f44f98e721ef42368b2e89db2ef41ee8b7889bf1de43c344c997064872262d119229e0cac91044bd900220244068cb2894f12f418e414188da18da08bc117028245241a39070894307740e884c8892b28ac2e1448da2ae2fd467a445b8cf65002227c1370be1087e10f8a6e888b13945a94443a39e47343d691c8885f026c784441381562b6a204c67d170d0fa60ae81c90e5600c21dfcb4316a2160c5ab43bb92e632bc2c5858916510e4e650858f161d0e46ab9826c87171ce43a086368713033406289ec870f16940674369a0360d247dd435d8d8644d21aacef50be50ca60ae89cc864f30c4190c5890b1a2bca0d6c02103590c3e8d7926f24510c367928af6843b02ec18e41dfa4de077c10e91ce86173f2c3818ffa85e304a418541ad803e06b439840ff81fe1202143c8d90ede0a1a175cd271a6d0b8617c926485b71ccc308872c85a708cca7742b7a46a405c1489122856b113401842ad8b925414602892d03fe24749d9429f89c640ea13fc7d514b509860e5873080ff01fc41d425fa54e49fc2b985750cce4b0a12dc97b04d24ae4135817b2d9d091e19490f6845734e488f421d867e43ea0fbc0bb063d077e93791ae837f0c749708abc834b544c97084c283370f6c1f38c96833327742624193aca2329a0c4cc1507b2314a0bfc3d507c6322a0bed0c5143a14d44d540b78ef615f405b416d93fa10ba06fc0df16ee32c41ef8c7482a331ec1ee8cbe82830d14b204117955644b206fcb7707ca0f5c64640db835245da06ccc9b19ba0f8c61340d582a2053c563406780ce306c5b183e5186502de3d28dd6815b5354a06409996d2313460f819318a5025e5238aa10b0a2a72043c36107760892036d1690cc24b02035c6a521e101a64fc887880cf019c65383e71701019e1f0917c80bf1f1c3de8eb880b7084c95a402983be074c112401d85aa07844a4400b801600a402d801d09ca044c04381110216017c2068835089e5ac4215806900ce036c0358bb505860fb404b85090c46194c18d877d0eb601b204bc44b012e55942a58c470e6e030c065837709ca49340b68f7d136a486436f909d2d2e0b8204bc4e51ec65af436b806da49a3df40df86df056901ae03380db003a591c0054067803a00a402f96b10016044441a842b010e1034034805b089e042c089804900d611cc06580c3176a0af41f6806d0a1217dc329918700cd01b6272851b0896019c39b831b0046486484e924d249e026483c8bcc80cf1dac7b186d700da00c409e806680d70074014805f2d62002c08888350856021c206806900b6113c085811309ca012423c80c3176a0b0c1f68097015a1de49858031017604f455e806b05b502b6b36868d0ef9025e06584e50a36025c0568023136902b639b831b027a2e342ad85c505b628448c782b519e21b3c59340979ec61df42d68e510699017e014801d0016042c088808709ca016c024805f131a030c04583a1228e5cc46bc408b8eba437202fc05b2092017c014801d0016042c088808700b601241d0875d01864374036c625061e1142033ca1b00cd01a6085811101bd017e02f800b003a042c088808700b600a41d084110eba01a441190e303c20b52034c02907421d74208801d0016042c08880870226139402d80490196030c86e825105aa50dc16180690c6a008c70d806b2d3501a616a802d2d5a03645018400803b002c024808b003a00a441a8d8d2ae5007600e805f80b6412200ecf7700160124067801d00be10441d0401d803a0e82033d0ff21a605f487b401d80163ddc02480cf0052007423b80af012e07dc045806d00d25a940338e1100b61d741ba80b70a2a02b406a8b311cf629a486290da81ab00a400580491ec644f496840ad80b600a43ae800b0092022c034837500da5a947bb8e11003a11dc06780af012e07dc05b851500ce02b406a8b31033e351497c8e49225659ec8d390c5008a111c46988dd107a222408b90ff21a624ac88241178686286206ac0291eee38440058049011601b403496a5003a11dc06780af012e07dc02d875d06ea49f405bc55b0ac6050452593190f461972056c0af012e02da00ec00b0092022c036802908f200747bb8049019e2284a9c805e803b0e840058049011600a4034805b08221d7400e837480d702b4220401d803a002c024808b00ce01a40368f770052033c0fb80b700d64b4408b898080d700a40058049003a022c036847900ce016c06a85090ca63d8cb3d84cb00d50356014800b1eee0124067801d011601b423c80692d4a019c708805b01aa2cc4599819f2a264be4656810f89aa493206ac55d1ec622dc525931909961c2c8b840b783b6073c112406ba49a05fc5d4405b8052002c024806b0116044402d8835085a043c215405b80160124035808b0222042ca97824d136a04f417c80cb0052044c2728abd016e451c9ae8603062a) (ReplayFast.packedGroup 6 0x22dc03583590b760e840b0800904861d74099837500a6058409a800906b2194435784252c6203fc343971f0d1206b248fcb670b7a099c0d4491d91a2008a482c3332351240685483a491ef11c468e48d590923eacab0819909a922fe6ba86291b01149e29395a5147e4bb411a8ed527421e3463c42e985d20bb41608260915b3424aac44cb81d6132a43dc069064e2bb226ec4dd074921e643185f7176e309a43bc1a90929131e42495c5098d008e005802289f31f1c27c4841881e3112411c421107106b60d6826c8a33156441185188f0f4cb47fd4277a21a45b413b900a87d307541f4467780d2228a276c4ed0b0a2972276ca5307ce28f21d8cbf917f61e1c571419b9146066c1d884ec86270c4c33b4117822e228a411d6230ac520567f1835f0be9204e40991531bea3f82408c323174239da3fac26d1fc519ae26a8be71fc5028e1358fe28047028c01183fb083e0afc161842509061a247f193af04d917d679e8daa8337066c5df83dd16f913b627683db2c85121680e8fa5037a0a5c2fa42bb852e0a2c7ed40a385aa008c206866b176a1a1499e87fb0ff2090460c8815074e028c16080c30192032c9f982d508fe120c95c810d21ba121440840a3858a015496f92dd0fea1a1c05180e313c20aea40ac0230cd6103440a80cb0e2e120a40ac0230cd630643fa8e571fc51fd696f87f4902311a45a747f5a67a1fdc16292dd1e9e1a1c05195f48cd71fd424146618cc219aa3fec69b05891fd63e28023073e139c3f4d62f16051f1623f87aba4fe3f8a3cfcbbd177613b479c47959c72315a3c3c5830b1e2b723b6c2911f6e0cc47fa46d3852e0a2c7e94635984a30bc53a8a151835171e6898ec90c6a2962293cbdf154d0e462128390865347548ed852723ad02669f08dfb1a4901b601d80451f65008e3b88023065201b42e382a9057e0b0408e84e3049e12e47ba8fe308fe1a1c357961506ee3c0c9d789cb275a36bc30d84e909fa2e1480e8edb214a026496691788b8f1ab4343824f01bf48141d4406d8ee2008c15483291a7a1a1c15f806d2c2a17dc06f406d8652008c160847f1dbe1a1c12786ad00da0ea225ccf4f0da63d1206fc1650c361db406f432fa2f2171c87b832f22190ca619488090ff6200c40884b909063dac194c32909051dce87e91d905223fea194c3290ee311fc2bed2b91fc50ca6749847f00464ebc98d8745055215f434382bf2c2a139c23087710c360ca40348dc48ee337143dd91788653057c194474588fe1cce27384610b2915f624184e70e6611fc2be84610046093c8b48b4e8e67120c01186ad09ce11fc230824f0d0e1cb69028b02890b158c2af922f09091c6e06280cd00610cb619680b921ed008e7f1871b00451a167d584250d0a080238dc2c305aa120c23f93af0e362f9c273471b84aa1ffc2718115021a26d49d6813d157a584238bd2d50e2b58c409981351d75029e12a87ff0d4a1ab405391688e170d7c03446df8e620d94943429b913e0a6a36ec08315bd0a6e4d68629053519de5e786028b1b17ac5af450b957a165226fc21b1b91098610a8029841a07a2011c02314120b1401486770776098402a84df0b1a3b7c7a78f75095a3c5c11e8ec718d6271c2f6850b0dbd163634986dd06ee16341d086f586be3f8a36ccde51fc5137e0118029077608047b19295041a137a130c023058a00a433b83bb03ae1b6413046df884a540a130c2610dbb1de46b5877b0e1e0e8420884b884c354e421282611fc51b66162867703ae137a34ac51d23a9163634a966d1b5635842c64699890612ec23f4677804610941d482c5005205942008201116e3d8c7f183a113ce0d4c02a835f13660f4433b92951e9e1a5648f959e8cef17dcb36904489bf1a2424140299fc61a6402a953d058a008c1d083a90cee0d9436c802900de1a52014c02909be158a36ccdf304ca0e8c94a8b8d1a8119de1d483a106be0b140118a090ced1a66162802314120ea434c8fe28da705740af8f728cef100433b86ce8d331a640ae815f07461b3e95c847e8d33571c19184010cee1a56212826c8cef54f46f992950cee085434a44df8ef6137a25cc4b909051a5645b83d08d1b4ed488191ed05224002130c26d04c24bf21d1cdf308164a520b4d10723f20a4480240a5814a393a05ac62b02ce239c09b837480471a9435682c50fa61f3c1ff80b50d1a0e8c47889d51df61d6c00d802d131a008c9b88169271902d616287cf0fae1f4c35286ad0d1a158c0a383a31df6263405a468d858a1f4c3e287cf07523d8c25844b9897211fa344d0191aa10f1e1b08363078e283411246858ec2530228ac4531591132626485c7065e145486a828522351a063fa83d507c62c3233bc761074219a40fa4673a4f24b842ad466b973a0f745ba4667a4fe29b49d6466381d61332330c3e707b6322a32eca4b06e903ae0758d0a8973143425c82808cb3306c5c083db18e5076608b8ba103b1195e93a93188c6b2a8c546897f14c914b611890d689933fa42e3852c897b12f42bb41d98992483a0e6c1d9039a0892315c0172a99189670f85ee8b1b29dc60e8bc9188208dc2c6460985aa1ab43ca87dc8c0f52ac3a6871b29c10f1e11283c703ed180e47383748bf31ae45e245118f2e14422fad0c90372418206fc0df10c640722e4d13104d9171e19583452026))) (q (ReplayFast.packedGroup 6 0x11fc71786691966279438c92a7097a4a141d2452b85c6019218bd1f30a5647f2171c8490cd6199417186a50d5a4812171c8490f0622dc7b18023001219441ac89e3106a10ac7d5842501da002c1068317225e23dc171466b8cd61ab449f466b90921994335468985160a5c7d9466b8f06008ca4288b10589199635486a31dd5198e6168c270ba630ca2e6cfbd21620a4483542e38572415c7f642b78f1a3f9214cc2e31dad0a3615b828d204e0a3c7eb428d85320a348a2433b93e21e120c4c33b0312314c2e68c4c801f085c007465f8a46223a263d573098d0e8e7e283a283eb1b2c0fa4637a566466a1c8c7f70721095e3b182568c6b032c568462d8c5a482a312c2511a21182642484e5143d17b635b87508b8f209c84c4181866a06022d5c0cb1b8d14be08a8eca8a4f28ac8ae43b3906e3c6a007c209001d0e46401916e86af20b43ed43418d661ad443f433b8b5630fa0f7ca0503dd0ce63fc93b6863b057c0ae8030861f197c54641df863a0c6c09f936c828b102c04cc9bf2529019604c839103be008c32886af0d0e1a0ca70963b001201941ac8fab058a0334a42830f00d2415c0a287dd18220ce44a1866486730d5c8e34145819a21240e88545028a198c65c88f6861f077c01183910ca21abc34380990d0653847d58944845709543ff83b283bf02649b381df18620ce41c883410a4e35cc115830f26ce2c12187d1af238246ec0a887b1067508ae04c833903be4d9c11595ef160a0c3a293c1df01324d9c618833904560e44582852686830ce40ef809926ce30c41c8822b2ab246bc8e0834123761ec41c44527868246ec79383898676314a1a0d5ef061d077e11583911f5602648878ba1026e1d34ad0936703be14bc16294e1076620041c4433b8b1e2be2115c099045630c49b3822b0a4d0ce604c936707390cde6198c1b07b23042115c22b066e0ce41a0906a86730cec19c9076845708ac9459129068e41a21c8c0990b420ff400442e380822d22087c47905c6120a04cc0990b42008c32883590d5e58ec34382c52b8a55cc02880cf139a198c04d83912522043a04cc5c7013252422e3c0090b43002c1084337867a0cdc19f90b2862f0c7418b831a8a5f0aa44c04527960a4a2204cc09909aa1fa41d344c981760c6204cc3a70d4a0194011865101321324113c2271b26345c7af44c980163f8c08bc35f0ced026601186510d4a21241d38e0f001220c4032842b0416083404c811727f6089c6c9939106be199c31b86250c110266206847109ce0264366894683b322f42b9406580122124011865100a65c9c799806507f205741fe83592c761abc7d586630d061a1c49e94e109aa05161fc81d91146363416287f9018a49aa032c009028a108420680230ca20fec357850d2bde3cccb8b8fab07da1094b93805302c201941b3846980163f8a032c7691e2611cc238846109aa14bc85294b71a0601941d1cc1719e90ae62648fe884af119c2b941458046014c0a295c502c10516011865100a6058409982b90046002479988490ca21a9441884bd160504d6414841d25a6232410187ec80d70d247e54009804600241d4806b057e1b640a2835905861dac293868908d204d484590552206095c8f581bb2182168498c83f316c504d601183a900d60afc36c8009028a149c23486511f561094b1d83590d2604d4226855d07460fcc98c8d0916090e8e27483d310920ddc20093ff0b8e26b494a83a306f208543ce41359f5610941ac865108a2006409a83f323060c7c55c88ac826b100443c93ff0b9e145c09a45278ca22354239866a88d3008c36c8425001201ac15f814506b211a48c9908b23e247848818969123a0b44b3e835f2af2501c24044698b8a1b647d580230ca258ec00483a900d60f4c15f814506b21a4c1bb8469089a15142a083f30bce074c29384df935a4a546f284de8a8343a420044698ca21abc3418fab2c760d641e98693276217dc2f6801907e6367c18f93711a125aec31a414586b2194423b84e708e258ec21293e1099a03bc3fa406b804619440a286af0d0e1a0cb1d835900d60ea43b5800910920b14a4280510aba1f74385854125c2292c98c81430962364c234892a928735bc94a8d85019d1f7602888f70cc6085410681ed2b89051603583a9105a22dc3ee406b8046194436c86af0d0e1a0c7d5842506b21c2c0a283a90ed60024035948500a215144a194e10a8225166f2831f1c223f8a2a0c06920ae1502385c6d90046194435786871f5600244248981160a03b438589ac92872124ab988770be51b660118651127e0ea20a2c02307520024328847712860d64b1d86af084a3eac341806b290a01442a288f70cc6085410d83170db205124a1c651127f2124352918c80d7008c1d488490ca23d8ca9c806b05733f443574257a20647c412b82b881db1abc2128fab150e03b455c425784ae47aa2d0d08b23d6478482a90c10b4247a249ec0eb13ba4a42495d27300612476b9d85408d131a2401e804320811a26838803f206914be92c90250522450a09ac13524aa14bc85e452988e2364a09ad0c324ae14a492d40098046247400483a907421d74b5683591ec6002c0ae854d00a6194435784250d0e0e8c09a8fe28cc72124238866309cd04d607f92b913663472004c3a90016008c48e854d00a657bc424953d1ec6) (q (ReplayFast.packedGroup 6 0x228452d8ee90ec2056c778851b089a07d4133889100620234005926116a637141b7876d21ee43fc88290651f96092c09487092e21015e02a8833000e212402b86f71dca002c32886a31df2393441986f70d7e114400a87f480af212400386510d4601544f888330d56016c00582c3057e1a4c26786eb08e219944508a5b056a146c2a8844d2a7a28d439b82810eb2015c20083a10f4607d48568b5302d1015e419884913e20a0462383d307da0e7c20f86d7016e01d476685b90f12002c032809700ae2a2c1b7876d21ee441481c910121da0ebc832405781f6015a03ad3e3042a137a02bc78924c23b3413485b900ae2a2c03a828b1c6638548088fb1012640a203acfd91faa3ecc7d38fcd075e3f22032c16906ba0b6415d921e80ab0ea441b805b07da0e9c35186ab000e194403288d108a21d1c00a80190db2104437585290be20152032c3a9106e016c1118065074e1a8c003865100162124226808b286228a436086bf1caa1204b9b801f004201d4038849f108607e2045c05b0752107c41b822300ca212400386510d460e9c70784110d56002c16186eb09c211c4294808b0782015459d8323014a4394856828280cb1aac2fb80072bde0e9c00585510a8a4a9c37a8055801617d445140078016120c003802300aa212435582b50cc9015602d82c300461a8c00383a9074e0fe40b2800b00aa21243548e0f057e008c35186a9001611fc032832f053501961138b4e800f008c351800b1092001c1d88664800f008c35186ab0d52016c15f8849074e0ea42088e0f07f220dc03286c3264e3b9c1af826513ca1c64003855880cb008c42486a30d56002c032808b09050196053802300b60ea420f83ed07f2212435486a3074e383c00580651caa06b400f8e610646127c2b08a4b021d06b631481a380161fd2087ce550c5210441d985610dd6140c23e81ad02f20dd2053c0230d56016c1d483f90be620dc42486a90d460e9c00580650f363ae4375848280cb008c00588490746279202fc04f02cd016e2d0805b00ca029c42487bd0d4a379c35580230f8e193c087805f1c1e143ca6680db07520b94177842a821f1ef43528de7074d029e2d0806500b61aac32788490046043c39e80a708a201347f1410f87522124032864f00b61a941d38e0f00be104400586ab00461f1c215820b021e11443a494cd002a10a2087c05b0d4a1aac0328849071613e43648dd480b7016c2d040dba90a0b1202dc05b00ca2124011820114b60d6432785510aae10943428b67081a085c107840f16e6036a02dc05b0b4103ce334847e81b7186c8568f0e80b7019402d88a101b61d1c15088330e1e068c08740db90920194351805b11421f8c087808b146a095c450800b1c5e3f8a045c2e32981016e35180650c9e212406d944f00b61d1c1508cb725ca07cc419870f0e26393404582b50dee14243608e8f254e5452045d2e5280e4ae415a848080b7212403286a301b6513c1d488330c9e1cdc51484e10ef23b947788a35001654f41d08dd70626056c65582e908e211ac02d81f11b1e156cace865c80b7513c1d088490d461cdc3bc85e70f4a016c06281dd019a03cc045405b858a016c1e28374862719a41af826708fe152c2a8844d112249ec0f840db8016036c03287471066193c65b82b50dee142436089cb1fc50ad6150870f0e8e20cc0d1c6eb1dd212c4a9d40db80161a8c18988331092019432787371452138406d8ee5146a1de4a9e843908e2152c2a8844d0eb2557c15a839f03ea0d7c133891f048617245e781a2856b0e84a2682090b7a02dc856943502d24074134957306ba121415a84ed14bd10e6189884900ca1a8c1d8ca35074711fc3348fe286271a8c032864f10925304425870d05c612041d483a7289a50c410586c10cce0dd2171c70f0c9e1bb437586f91d72551a15ac2d906261c2a0d1c40f10921b7c717826703460ad2141c35d0505036e98187fc80cb0b8c06d86ab00c90d760b4949d01f70a2414b80fb20850cbe91e835c862712147d281bd01060bcca7386dc83372a7c55040db8016066c295875129320b8c1d3944d041a082c41b944f0cd61a8c3548849065e11341899573019e028406d9431090228a4b819110862719ac42482e30a561aa43518751289e20dca4c83a703360cbc2268e0f289a082c10482c501b650c42408a290d821b0c88885070626586206dc19b0cd62124171852b0d521a8c3a8944f106e52641d3832f1c1e1034375852908e2036a197c4832ba2157c37585f30b523ae20cdc52b0ea2513c191944d041620dc33586a91092066ca1884812e7228a20cdc52b0ea2513cb1884ef10921aa4351949905c60e9c707944d041620dc33584cf0dd6138475c849f0872395c33384bd1b2611342a6855302c2247c0cd943511460a0c1d882f3065d066e45184c50336490c1d1832f1a521e7a21cc2c508720dd41e28bc0897b12f424145078cce4ae498d86c1226a141c558475180160b8c24dc3a90421036e1e08676814b127c00f80db014a126c1c788070b7d11f623e973728611c7e806829724251c662f989410e3d141e28388908e170bcc5ac466b8b420b8c1d4852b0d521a8c1d3800b0cd6120c22880150db350c428486c3044e5cda335c5a105c614ac42483a70cd614a45a7466b80163f8c25ec2550ffe1bac37686a30d52) (ReplayFast.packedGroup 6 0x114400a9485000e002c08e8f751fc611c46d785790b2912263e88488881b0904206800b1fc64b7c7a7917a8cff13bc312466f8e7e1e0a302c6051052207c67c46059946206c6534517859e3464164413daada169c31797130a2e355c09e459ba0ee433c1459094864b0c94302451380ba20fc73c44438d02166a037c2550ffe55cc03780731afd0d76018872b115e34ec289435588860d741aa466b8a621a52333c0c509dd19967cb93668cc33b94a904607860e40321bac60306ea03247ba42e985d230b207fc19f0c0e0f2202dc6610fae0b542f2800b0d4a1ab407f84e300b6199c23f405b8bca198424480ff0fae0b543e187cd080e2cbc527847100b503fe0058483023a1514abb80fe8cc34124244c7cd176a141a1e3c489078d0d9e40087f9080e0d9a32ed4691305196632c865d16ea0f545b1465d87ae0f84608464ba6ba451c18a457f8afe15ca302d1ad223a0a2c91245eb8b4e37ea0b9cc13148605ca2e4c78d07be295a26cc4d90d4e17d406280cd09720ffc16a85c928b653c49358b710775136625c83ff09b2516c2f5859489b3136458141038606040c4eb45f5897217d22e4c5eb077516ce04a8e8928b251222c6c47f0966120a25cc6ab04c2008c2d043a585aa12e2130c3ff074a001c06582612bde27642bd84771e9d09861d2800701960ffc130858d2a6657fa1d2c3a50ca617d42d9854b07fe1724ab28d8f28b615dc83d45f587fe0b3a2f8c9bf2c05172645083a587fe0b3c1ff87e103c64fdc2da92f305aa23c45a78cc10aee58b443d41058b4a0e9205bc1051d4a02da2dcd1d323de422c8f080451e6116d63fc905e8b67033422845af8f324b8a194c6270c4251e45fb4317ad02111a049c32901260c5a2b0c095053114aeaa8945910f9144e2bc85750ff220042e0866e8a0f3dec1d4442189ca001a1e3c3c7094d1046311861f0b6635d21c5d2e12a2652d2047c4e5011d0b860f182e086270bfc1cb841c85b30fcca05420180160472090c3f905aa00bc120800b085620d4090820101c2038c07289c70c4a04e416c42018482103408c80c103923bda090c24107f210ac41a800b05aa00bc18989c7024204641008b4e862709041fc842b106a05745a742d99a860e9a090c00b02410aee0f187168237002c08d400f821a003c75d4201881a10ec16a800b005e0904206851302ba0e9c4e38835023210ec215402f84820aec41a842b0096013c1cf82010716103408e92df00a6005c00a82c9005e141c313875b06250aee1c58411081a012c0278f4f04823dd4635811925be005c27282cf059200bc16c83a708420fb4313862f05762044292c04b00a611fa1c5c05307151046027805309ca008c208402d803600b40b3451382ba057c120840d138e046400780c11b39143e2a48dc0854f19f4153450da19a39aa284c5090dd23282284c23b2495141e34582b326450abe1649743055e1002281c7fb2275119623296bb0d921b1451b43ef8016503a0d2c3ef034913e614083630dad0cd619a8f3689db1bac350446b88d6401a26fd1a91fea0a4487b44bda0ca42441488fb686cf0d9c135449da0723ea4148905a891f1cc46d742db8f5a0b6c70992a085770d9c15d4485a94a1b3471b447d8ce24422235c187212110ee0f08716887322dcb554429863a2d3a208c3f9059d0f06328802287670d7c25343b190060af49f943af89ca32d21d1c0e301ce19fcba643918ac635fc457879487171394011435d8f6233249014355a3f61ebc8fe432f8cc2144a195c6430c764802189c4e32a050bbe325974c85d34fb460d418983123fba172ca950f050b8ea1b950708dd0b6607090ae833306643b942bf8f32368a03bc24d00ee00c215dcf5505010ad66879252854330cc5398c2c853716bc8bb428380460b22133d2171b4509963c894a88497262c60d405585760152113cc2113163142111d3dd205d08062068f4f25be3b320fcc9b51ee907d615e8f74816f229405b8231152107ce1b1848e811f023c0fc4193a1961002047c19303ea26e4100800703e6023c41b95b707224b3c27783a706c60a0435e86c322e9023e0f283ef011d07d6111800703e9088e00381f30326212464782230ab22c0c27f8655135d088e42485490caa276a10bc0070de5080610081f8841f001c16742018326001c41b93b72c620b3a0fcd269075107d60f983a88327001c0f983a9000e064c9748c8e8327001c0f9855f098210ec2b1417f82fe064a05bc8a5016e2c520f9d519227906b62da849c83473e849408fd304e63faa0ccc6d32041056e8d390fd0c8247620a0c0270a0249aa087cd930ebd03b6195908080d73edc035900a817311840cc40b7847238a2053d085017243ea052d3df130a2a62051c80b0b79025e2868140812714f429291f681172024a1b837502f25cda03ac7650c090196625858518a5016ea6f8b0280af0d5420040078016001c1084055a29a40aa004c5d7154d001e02a805b00ca015400386512c761abc3418057253a001c3288055084a002c4248009073e03b4051406587f61f4c0044057800e016c1d380552c1a104400588230a1a0d9c7f14055800e194442486a300aa20cc02b8ef90dee393435f8ee508a200540d1405780b6015c1fc83a10822212400386510d4601544f888330d560b0c37584710a5212c41e086650e1e))))) (q (q (q (ReplayFast.packedGroup 6 0x19d48bd43e98cea0fa210ec6750439073633a81cc889f19d422744a18cea1282352c6751afd07de33a81f68c0f19d435245d98cea4cd22e4c6750e390c5633a83148ae719d491d452f8cea3aea27bc6751c79130633a8ecc895b19d4398446d8cea1caa22ac67508d910d633a870487bb19d425643ab8cea11521c7c67508690cbe33a838e85f319d417c42818cea0a02112c67504490c06a6284fd2d050bf619f859a8527020c58742358cea15ca114c23504522e5a0d4c2a9058d05063a481650b99034e7bf8aea80c3002c14980610ed60ea40d4814100c2034ca1a8b070b1e32120d4c6750016034c18092df04820394030876b074e0bf49598b27185e2ed4aff80c901860e4c67c8b9911ce00c443a878f19d5050633a814100c220841d5800b01a60c0498384cf25be0904072876b074e4acc5da95ff0192030c1c98b2b18660cbc5ce88e7136a052c0c8878f19ea42b41bd414180c23d043c680610ce220841d5800b06021dac1d383dd0cea034c98392df048203941bb876b256657fc06480c311ce08941c981a902820eea1c9c2411de6098c3fd8f59057a10aa0a0c6750e4e1e9c3b590ad0a5e4dac4be896d0eee2c0c3a7814086030184a2082fd00c21dac1808cec85fb0bf441b80d309ca001c9df42fd85fa1394634943f00c10bf617e839300c10d5e2eb84f684631d6ca62406181a60d5c1188cfb00c22a9418082fd19ee329436194311c3a50d426084cf0d2633cc64485c917350186118835701a613940728cf700160bfcaff8ca5260e50d42678061186108c61ab823100161b5c303871702ca17dc2ec8b971722455c92386d28bb317dc38c86d310c6455c2ec471789ca034c5938b2b158e2c9417f8b0f260e4b7ca1a84cf0e920cbc05792388daf002c69e80d28c0f08c400580d301ca37cc9f982692822181c118800b01a6039496e8aee8c0f034c072941127e60af460c86591ec108c606986070f764bbca1a86d7060233e45938b99190e30bc11887170bae33c238bcb270296585caa5871718c91b5e5538a4714b22a2453a96c502961b5cb0b954b15061c5e1828cde8daf175c550460781a61116003914a86af0d5ca2a867506ae034c222882d0e2e1eec1fe800b13f60fec4f186d70e3e0c045cc8c87164e30bc632808307b6181a38fca8914ea296454183db060e1c7a38bc0d300162ed4b9893f304221c5c19bc7350e760cdc1d0471784222ed4304c82d0a0d0d5e06986c306ae111667b82ff060232945da8aa486af034c36386cb25663e12179c62d0de2226c35e835681a71d4406986d10c121394222872905e6163c2c587170eb22a6a179c7510e52163c38b80d30da21824272844505e6162c5f18759800e3b94647475181a6139455082f317d11ca606984e515b20bcc523471781a6139455282f317d9034e069888a8b57032c3af41218b1e2e5a069c5ab02421114005872901a60fe41d245ab888a1d445da8c6d0eb21c5c17a85aa8e2f2fa42c785d717da306448183ed17a258fc5e945ab99e2175c6768c1912060fb4632963f190d048638b844501a62ed41fc84a3024216aa3afc3f90d151ca606580d28e2f1c5c3944751964e0bd456c4729835e1d243948be305ea3362394c1650ea2166c63687290eb333e417a8bee8ea311143a392e512061d2e13584688e9306bc38c8b1f01aa2baa38cc14b029a309a38bcbb50889198627280070cc11c3e00c831106e1096633a8258888b11146bc470da83a3f0a30dc3c90c351aa635490908e1755e495393ac8df304dc43445cd8016173232ecaf907ca2b021e4c2a90792085432e43878cea01441c34647ae86591416746418c8e19048ff42fb85f6035c75246878e821a1a37ac5670de91bde27280070de11bd6ac28e6c8dd71efc3e484068caf20a48aa410f821e195a374c54b29d516362c6869a8dbf13041d441539e3e054a1d6c25f113d0cd63d783ad06690fae04784e68723077405085a72ada04f4b89862f07210cd61f5833485b7190c16d46dd830e3fe236cc22d1c191b4e86482971f811b261b28ecc8d5f1cf413346adaaca120a0cec827032206721e7c4e5063257a41e7813b18d51aa6832829100163eda347d2af0a8a114400b80190d1d1a9e3bd88388c47078c38a88688ae71c54932426f8c8e2192115c0510a9a04e4228861f0c464ddc6c9822b2ae609ba278c7110a8e1d2a05dc2130416086c05d836126da0c620a2d4df0ae64a9c56985751e261fe4400809d013e082c0a284f08d031484b3345f18f9217da02dc7d100b50aee33a82ba891f093c2f8431384660c4a177c80d091d088611082ee828300640a041ad89c25c1a054c0a903590f0635483c084d31394340409984de18a4126861f013209a22e3c2390b8d04d617f8134855b135c15643e9809e0fa205ac02d0169103e20790e08d4b08f45124145a56605120f7c2d503dd1a8e33a8716865b0f4c1964337849e2ac20bfc17f066d1a8645596aa8d2b1cf4b55468b89ca0b3c34082c48d0f226c2728849105e1f6439c896a8d0b014c2a693ca8d03002c34082c102391a0634386810d5e0f042d046818d02002c2718f551fc51a0635682c10d0e093c0058edf2582002c5da849a8c6f0f04357457981ca18da06fc5a10af2001c5da86ad0d4a037c3e987cf0a0d037e16a80de8af31aac2d080230d5a) (q (ReplayFast.packedGroup 6 0xa1e3508649050d0aee3508649008200fc3668db71b6214f4143d6eb124a18e2037c06f050e0aec38f4287807e002c6a4406f80de010438f803f00f60a1c6d08ddb022a043402795ff065d0d1eb7e8e26866b5c043504287850e0cd20a1c64902850a1e350853700761a84753828711b22494b758f90866b00ec36686a11f2a14f418bc2871f350aee08981dd80c235520e8c6a10c9200fc3668db71b62050e18b96ea80df051c020871f0c0217ec0b6856300c7138c67e40418e3e1a842fe85ff0bf601042a1806f0286376c29d80630226357c0c38b37168a13f459e40638a86389c03180410d42150c0a18ddb0a7617fc2fd8e251102221c46f891b02b259146be8d5e82b3028404f8726828701bcabf804080df01042a1806f1bb60aec38f406f8d42150c38c8f292de6241c4b186fd00de51bc79a406f8a861a841a48e2680c7150c35086cd1e76190c02085fd03c6079c6ed8f010a761ebc1a380631e5242dc1bf40638a861a8402081e71e02078c6ed86cd1e760d1c0d7853b02b23a0c19a8ed1019a031406582d503a2077438f839102863c8c018970b00de11b44768e631e3a23840314159868e1ebc30085fd1c4e010c95f861d1102221c4428f2911be219c4ab85eb02b22bec79180111bdd184e7128e268007352c6f180030d61150e2a180410e3e0aec3098705807601146a546138d4214dc1438df911b224643b08d4b0d4214dc02282871aed150e38f80410092150c0f1870502c1150e2a186a10a6e1c7c23a8ddf1e7e37da2a1c6a10a6e1c7c0208113109201243668147008a25341438f9b1f1201f47b48391098d010601f80411b410a562a185ff0bf65be4753407d891623ac2244041807e362401f86a1008e14dc1438db2807f01f435086cd10be00fc4cb888d008218cc29996eb12522494493888912a2259c4b295ab082a266c4c98819132900fe03e86a10d9a217c01f89b70a6e0a544cc403f808218cc3478851111a18046c388f5111221540208633007e3894ab48613139d010602089b71472265c3948553139e09bc44647299472265c29096f3121e22244468e2512ca273c7bc899a80830104b7046858d0a335a392c6010bf6245427e8cfc8d0b17f42ff85fb19c213f46744613835e1a12031c6010bfe018a03ec6cd00fa184c79d80410d9a1a843958f9a8c271b3423b8d7b1f3501f635086010bfe17ec309847108ee01f42cb87250ede16444898917107a237c491956f1b0e5bac3a747258c0217fc7a98d7700ba116447288e3124a23bc6c396eb0e61165e30085ff0b2e239439287291ea51c962ff85fb0ede55bc2c88f9f1e91165e2ff85fb108a2464b7985910ede3e2203ec52100fa13ae6b68f89052238ea03ec6010a6613ac398807d1b0e23bc48b44eb8c02358c6bb8d712ade1a3c47196011acd01f6299853b0c8618042ff85fb006a1cc46c388f32d6e23b439288e10b2e01f422c8ddf00a613aa3a7cf430d1e3d32275c51b0c02361c46f884f09d64f2a398c7311f220a4471f47318d1e3da41488e308c271a8432186010bfa17fc2fd87651e6a0104398874f26765c347a988d311ae3da441e894f08ae184c5318f910b4e33a23b2c6a12dee01043954763852e3aaa3b0c5ff0bf637dcb948d7c8ebf11c479a47519c6238fc3478e3a8e9f1cc435086492e1a010436686010bfa1d646fc875111b23e6c7b489252dd612cc3a78f908eb314dc35047518d420104143474f8b4e332a398c6a1008225347c4872b8a6e0a1a394c45900ba35da393ce832e163c8a38fc06113810a562ff85fb0ede1644ae98294850f17fc2fd82868e3b080400346cd80c21b3238cc5211e511b3636680068e2f37e436cd2c52add0a1e1438df88da72224494437986f211a2366c9c10c0217ec2718ccc8d6318042ff943a8d430184762426ba7e609aa2e7d6dd2a322e122cec38112ea0e7220ac7ad0a66167217fc023059d0a3624092b908d1096e933847e8233096c234407597c61c5c08c841500ea0bfc271828c861b10544c58c7f25d90a369f086cd00164a6463b8dfb051a1e5c74683a885ff0394366941127c2002caff84cf04024a6463b82bd1bf61e5c746839d0752196480a407589ca3fc42728cd719b20464072800b2bfe2c7c1cb86d302ca1c5c20a82e705fe1b642e285cf0f2e0c341d483a1105a12c403a86b10d8e264435047178232039400595ff02ca17dc431871705fe1c64847843d966e10f45d2471789ca2ce45d38d1b1a2a31041cb8357103e071c26787168e33218c58f86d982320bfc1cb898b0b0a1b646694717815e080238ac58519a51b662728be3053e3fc2369c23b04662cda2e4ce490b4b1d245c8439385021e5c2e4411997c6326c1208b1f01ca04641c98bb525de1694613814b1721169600588630bee1b4c8474119804a012c02781188727326c072824105ce002c08c83930f420af421b43938482039408c83a7072626d433c85a48ceb20944b886d88c4719d4311413d8cea04f205dc67501751b2633a86c8872319d41c841458cea0512382c6750e290f3e33a83ce86bb19d41ae46d78cea4f1a012c67500490b8633a82e0801f19d4007457f8cea15fa325c6750c9513b633a84ec887719d421d44f98cea13e21e3c675078d021e33a8086890b19d4242411f8cea047a264c6750991025e33a80968d87) (ReplayFast.packedGroup 6 0x17ec7228e2d00de197c29a8e3b1c7e24d459985f10b5214a414284f71c1105261448eae821314d403740c188ee0772058cd4f05163552009c02d08e200fc23b80c10aa2498405c81b9002635743ea85f6802706e401f85c52db6004c7a4827f1e09004e0c396db086201bc358805d029223a4471884d11de021405884db002609143a840c188ee00b405c81bb1c7e35c41488f908173352c0608df6809b018c4db89cf021202e40168997037600fc32986010bfa17fc2fd8b9f13922ecc5d78461159e06d40268187133906d624c8450817300fc32989cf2d0e006400d804d133a5b6c31987110d1e2ccc05c97208213273c01f85fd0bf604244cb81b5133a5b6c319868f14b6518c67441b5843200fa084c1af036a26744cc82a312420422151c83d2ade11cc2b541b5939e14d401f85fb030e5b6c319854b166d018e01f81b500c611c4b7d428791423c720dac8a1136d042601f85fd0bf617742f0851d0f4e296c3194063801611fc450803e808355bc3588d76805b00fc0208d83005a22846d0402d8546018c6d28287005a36b4084843f0082360c437803f0c0217f42ff8d8904ba234c46f8907036a13cc27a8d970c2e00445d686730926544c9538da9096633fa151c0631b4a00b46d681090082360c437803f0bfa17fc2fd84751b6635244c388d311b2241c48c81b50b22365c3b5825124f205943159545254e10a2143cd890082360c01f917f0aaa00b46d681090c0217f42ff85fb0c9a011c22388d311b2237c4838919036a13cc27a85911b2e185c008876b175a124c3a381650f3253846048da8805b00fc0208d830a9e04240318da50bfa17fc2fd802d1c0e059401981af1b12193422388d311b2237c48c8925050e16446d8876b0bbe1e9c3a3410980c636940208d8310de00fc30085fb0a3614c428f8db11b5a56442b8816502120732031c0411b0600fc15188e311de0aec28d85310a3e36c46d68711080636a4245806285770a8c41e88d304ba3622151d56f1b650a1e0208d8310de00fcac887111cca15bc20185a91b52122cb858db71b22193c3e880970dda546a084c4bb199901f6384813109f501066d9807d0a360a8c46c8919021236c40208da110de17fc2fd82350f720a1c6d242a380823684022807d0a360a8a084c0411b42011403e851b021200fa151cdb3052b18fc22341098a8e36cc6d6863f16ba5b92020c07d0a36010203ec07d1b6221bc2ff85fb0a6a04246d080451b6618fc223823511b2369448c8593050f061c23a8d48821301f46d88535008101f6437807d1b4211dc6a48db30522362203ec5390082368403e8d49021236946d982358db23a62084c47510dd01f60208da1007e17fc2fd96db030e36b42c98711123223646ff864500c70a8c6db404190de11dc2388d4900de369201fc041007e018c38f8d8900fa11dc6a4407d807e018c1488db280c7010438f86a100c601f423b97152e5214ec060c2911b7901f603e8109018108ae2388dde8213010438f84710d420a4479f8e2c81831a8403e8f3f04561c7c02084771ac501f6031871f008237dc2388f5300de11dc6bb406f8bfe17ec0c396e90d61018e38f804108ee01bc28d854d00c601f46b6406f8e3e01bc08a810d05f20104028801d08a208d417084e30c4203040e48915093e0d72031c28700de1c7c02086a10c0217ec7518913107a241cb7981090a9a018a143cebf05123912037c0410e3e11dc03786a1045613a42908596845701040e8c4710e3d01f635080410e3e35dc2908f3f08e2358a037c71f008211dc03e883d08e201bc7488d7680df010438f807d107a04242a684710d9a1a843588f571ea604e42ff85fb2ade38b43b7806f110e246c2c88533028755fc7a641098e3e010423b85ff1ada3e2473c84711e9101f6020871f08ee13ac440871f008211dc36686a10a9a04e4238807d021201bc1488f9a82131c7c02084711c8a0a141158e0880fb35dc6b18f3f0a6655fc6b8406fa6723a141488f1480831a84020806f2e021d64037c10900de010435082870076074414a831700fa050c15d86cd0d4217f42fd9207035e078478c87b1068a177c3698a1880fb01041438109007607440378295062e1b343508f9500fa3d9490381e121a23c4215dc6a10c92111c46c892511a6237c36685fd0bf6050c2ed8f6d0f625c2c78c82bd1d290a560208287021200ec350829505750c5e36686a11c7e050c72542bb8d9a1a846f881431bf90a1e0378041007e1b3435085fd0bf6368479d8f2f0f5a5b8c7918287110224842ef81af240e184c6ed4287807e368435086cd1e76010479796e31e461eb403785fd0bf60aec2ef81af240e0a1a15dc6a10d9a3cec0208f2f2dc63c8c01f8da1021201bc4948889050e481c0f08346850f1a8441e871f0d9a3cec0208f2f2dc63c8c08486010bf61ac478e84b30ac633f2084c06f1092010401f86cd0d4217f42fd82871b423cec7978d5f0f5a0aecb718f23098e06bc08485df1bb624a44448612821317f42fd81af039207542ef838f1242237c48381592de6042479442bb850e010419a42878d4214dc15d806f1092010436686a1050e3e546b883171be238fc023807d1eca028490381e1039207543f08f1107561ebc1a2815d18850c5e020871f0d42011423a8f4d0e2e3e42143c6cd0d420a1c7258047062d))) (q (ReplayFast.packedGroup 6 0x1060008206807f000449d40318f961f04140402d92b2490428a85ec803b00747b390fc803b011c02190868023029c19680ed20c9003622a847e800701841ff800d07fa12e426c8003058e30246fd85030f2e4a741d4400389b200341fe94630006399448084b907fe136400687790e7a518c0018e65059e033442385948007136425c83ff001a17d406282c7002220b439a8003005a39bc1fb85af1e960072016c00d0bb21cd439d848f1f0e4a7417687bf1b09000e0068003109213642ec88ab105a12e41fe86eb080e16bc19b94468023004426c401d89720ffc26c882d05e617d4130800d000621243d387bf0d4a4a7400e89eb0941007607784e709aa16e2009c62506e1003626c800d00230ff41d4400d897223c41ff85b4800b36ac1af81548007032c001800503ca1a2a002c00b1e2e0ffc906400380160ffc6da4001800200147224001800a00046bb8003001a14e40c3804c800b00040018005030e02c2000c00100810016001800d0a7201142ff85fb2baa0a52000c001005a2662000c475000238b40028f52801b000c0008013007e003478e856b00a211dcb428d630a9602e2006c1d1136e11d46af87630ebd000e0008003001a273c1158dda801b000c006801303aa00fc4508030801b000c0098667001a004c027803f0022012401895650ca6155c9e98d05003a4bf487240498a9e4f2a018c9b70d46004a008c00d0026013c01f86010bf607840e481e305aa0fa4703802500223ca44db8f2f0976147467e4011802600fc32993d30b7a3412006c001050e00fa001c003001a004c01f854f0272004402481d524c90046009803f0a9e1c449bb8011109204e4732804f0002026c07580310e4a01c429881428093004c01f854f0e224ddc008804f009202740e480ce8093004c01f854f0e224ddc0088849009e089430c88ae802304e402793cb003a07240ea80c7138e05ec112400d8c0217ec66680011a02377a001c0010006273c6ef8475000637dc0018d4b0e0a37ac28f800d0022062c6e94011807e17f42ff898711a6241c27a807d024a373463e835f0181000e02480030026013c01f86010bfa17fc7c4851f2a9e09745eb88d311be241c27a84f300fa004409286171dc24b3c96a8493175a16b497c8f68809b17fc2fd95d504b900362ff85fb0a3e00342c9404980063912006c5fd0bfe244c48c890711b213cc30884468007000c0068041911a000423a8e2c801b000c006802d85162702006c00108ea00161458eae8007004c01f85fd0bfe000c6b6851f1a9e0974469890709ea01f409280051ab1000e31f803b0006111c46989070522004c01f85fd0bfe38ec27a807d024a3864002c05f175a00b463e4003802600fc28f800c8003000400584eb0016010441e88d3000a004c01f80031332267402e8987139e14c409c8869132d000e02e804900c6013400580051bee18fc001405d8016001429c806f046a35da026c00b000a1c14020883d11a6017431f804d088d0176005805c80c7002c0028705008220f4469803f0a36151c223863f00bb37dc6bb81091f21012601f804900250036298954f1f0500160028001002600fc79489b71e6a55bc47488e3111223bc0ac800d0a8e55fc09e8ddb1e465c2c741805d1abe27fc1608f011c4e23e4336405d800a1d8c79a400d800a00fc0008f2900263cbc0068d5f0212376c024c04f1c0d00360028f35001a398c13c8e26801b26dc009811300924e1a001c013027a55fc00140058026014401f8001000a11dc4ad8632800b00fc329800100262284933851b0a9637ac0378d6c80030004009803f001a146c28e8523000a021403e80631142188c797400d8002003448488e100ba003448488e101f611dc02040fb801a2424470956f1331021648488e1000200fc450805daade3cd2006c0010c0217f42ff96e500fa13d4279800d024a185437d845f11ca24642ff85fb0b2201740428ddb139e37346fb84770eea352c6e98d7501830a146e14085807e155c7689279005a2eb202ec01300be0016009803f1182376a000c6010bfa17fc28f800109ea13cc002805c800318042ff8909108a238446c845708b218340004063802600fc4ca86f9132d0176006861120ce1162026c5390a6237c2009c013087e17fc2fd8ce10c023334230800b08fd00b601f85fd0bfe17ec2aa854f2a264a9c68f4013805a004c0318ddb009a28bc04280c1035e00f42fe85fb19d2179c66b85231e5201742d38f228183004c517972108c201340168063010a376c2fd8f2f1a7e15d429a8684810b376c30085fb199a00fc39081010fe207ec10287eb0bf6138c2308f1d154201845cb81bb03723cbc78087d50bee33d428d87b700de2162009c04d00c6004c04284710b8a34fc01f8653145e15d4b5286e8810b018c0268013007e194c2ff85fb010a1544b438471003603041308ce10afe311c3a140c1807e5a1c00c8551126a17a452d4085802600fc6f88b5f14b63e0c23b96db1ae1017626d92a32ad1004e01f847708e2004c02e851b0aa2152c0428d4b1ac635b47ad8040810b021403780b9adb63d22042c03f0ca617f42ff85fb1bbe37dc6f88deb0d623b3c47286fb123224942c885df0ed6579202ec47724c202e423880c103ba052435888e9109a01740c3808501f60a4475f41dd807e5a1400c801508e2) (q (ReplayFast.packedGroup 6 0x83c1e980610096014c00d801908ce11842ac84fd09fe077c1648275053a2d2c0848023005a023c04a83fb07ea091c60d8c2d2be62f349f642479c864a6c2e5859f194233c4a548c84812b018402981090ab213f404a851b00c2014c0c5cc330ba23392016c08915960c2c0c58aea80470594029855909fa0184025804f005a008c0448c2a83bf27940ef402382ca014c2ac84ff09fa01840278019011e008c13a8c2b012b42b4721402d8ab213f4995820f07a60fec1fa80df26320b245a58ccb18562c8c64f8ce92536022477e8e8b1fba4fc404a808f119623f42db802d19d5022676c8089048e4432107c68b041d091600384e503bd08d6271870b08fd08ae41a89e319be12c41de844e845349fc89a92b8844f18243c1421d8a365a148c342198006042210bca2b1ac903961e780e50991081e0c894ac840b0cc47db41fb89aa07ca0fcd71b13be140426541f780c2472a0f9c00b0d1907be28d853f270a024a0efc0690e390776066847e83a726d4b3041d18396075c11241bb961e2c9c52394d7163901b6023806c808b01140218f8083730bdcb4f41b586923fca0bac82d13dd05463d68ce6822f0d7c448410f99f2135c67a40fb86860d142cd40db80060592063cb470751022619f832480d3168400380df084a01a404480c718310226003806901be109404480c785861032044c00700d20904011847101be2824134805b267a036c3fc844d01120b1406180cb021a53c4197855d021e19da044c0df186d01a606f8069107230dc2834069800e037c1e0963b01f618dc341802308e255841bb8a090016016c267806907a60b0c0e98f750b825a9404490ad07ba3c5c76380e1063a2342044c169011225749768585075e0bd45ec40698046001c00580df078258ec31b8683253a03ec238956106ee1094504826900b6133c1d080c706be09b41e5801508a2045c0a8832300d20a820a8c0cb0749045e80e84c502a212fc12540c7800e09a400595fb01b6031c2268e03215a3fba03cc17503f1016e00582110372001c134800b0782008c23895ef0376016c2a8844d0a8a17cc50484252ac258ec0da8877284e12542d8849101c6084c03c81d303a2306408b826a83a70b0c7a741d1ab9e3eac1bb85c5099e1a4c1d0831f04c601a425f822703a230545e58c1f16d20adc62941d1861a17e437241bb891217da0dcc00701961a2c25c8425001634f411e81d30d8611a2067c051019e001cba1415390a6219c0dd815282d70184841415983e60fc20a4c62d277e1d2a0a1c143013a0da20a1cfcf1a8e3eca09fc07d1f6609cc7da413d8d121c3209dc39d08420ddc6df40c7847a517416a80c703e2057c0f74121a5ea120c240844b1461044eb178c6082231394222410b89ca085a084cac702422e6c5cb810902162b1c2c28b930b162e4409d89c502221d6c1bb80612d5a044c4c58b81073e20d4005875b0efa1eacaaf413b8e7e112c01186548223133c232913e821704445c08ac702122e645cb806102162dbc1c182d3119a24cc1148827173627142c2858b17262e443ad866f2a22044c22e84cf227e277cb5d41138b8a42b418084fd04ae28aa088cb9b106a042c5b78ac7172e2714030909707da2d8c5ba858b06fa0c1c5c8919d0cde56c419d410b972e2b1c114810917322e6c2c2858b17262e446c992a7291e58bc453845309d22e545c7913f173a42b43c586b72a0a20742d1892c82132e6c5cb89c5158e162c3308b9081f709a49f940ed826e3cb2060c65b0de9026604c8468816302c426640b9818202e427288490d7a1afc7b18a35001603a623f865304b5033627280cd2ae6168400380b901d203b407d8c8f07da0e9cb5f9736820309ec29a908681f7168405c83a881db13940038e1d075103a62d080b901d20824a2683a881d3139406684710b42001c1639571113655cc27084751fc603cc9d68d8125723e4c70e96dd0b9e507c856861b2039033605c86df0b41030641986f68177108441984e510923b9437840b9906611d421093bf0af902c620982c6814f00e4b2d400994b20024550409d867a0bf204bc649256101f6144827d20c501c6154955880df018c9a1806f0e760ea2037c06300fa01bc38987991bca15e418f8027288e0b1a037c063268601bc41683a880df01f403187df001601bc356811c80df01bc104820b0a5e01c203ec06f04160824031871304a21f1c3de826903be0d8c04b80b104020444240406f80c613943898251013a01f43e387bd04d201bc10e80bb06c6025c0538225016208040858480816314bc34540a786be094409f800b1e9e57ec4da407d80c61c4c03e81f70b020d8411283c3058d01f603e8071021a042c241409d8af203941d9407d80c64d0c03892670e7a0ea2038c0630d1501be12889dd01ce0f1a031c0710e260fd418f80192d0a1c4c1fa831f004e1f540b5831b26322eb41fd83ff0f961f4c3e0825100fa12c401884f906520dac03187a70a2e5294074806e80fb1c4c1fa831f004e4c643ea816b175a0ffc771806100f9018e389831f02764924031852f010b002c241407d82fa1722037c06100de0e7484191b1209a46fc8da907f029616ca038c71307ea0c6c98c92a720f501be1ce8ac715e2420a031c3f50e26000cb0d405d89ca21244d7404d88da0d32024c2d105ce26fa000c0012a51) (ReplayFast.packedGroup 6 0x270c0658a46814b03f4120813b025e0424592802316562bac0528d3307da2c1a09dcb25005a133c1f780dc814b008c595812f02122bac1f38b2529ce03f40308437183247240698b29014a17ca097c5ab01fb03f45928a47047200b444b802316562c9ca1a83ed15b2171c7349505267e042459185c50ba606943d18b1f0e02359458140fd960e03f40118b2b164a2bac01688971a6604241fc92ef0cca044c59440fd805a225c07bc4e703e5037e0118b2b01ab0f8c575404ba7c22b62011c023161e00b4593806100962ca41ce867101aa1c841d484d9164a04241cc8675163a1d4c0898afc81ab00b4593804b1652008c58780df164a0e6458e80d51606002c07384e32e4a0a7c23093fd101228ec36281d90d1e11ea06acb250046012c1d480df161e00b4593839d00c213640848657119a24cc57583e1006620a452388971cea5cb458185c516464e5465d4033821205940194023805a012c5948bb507f628841058b25112e160c2c481f301be2c8458f84e708c24d047898e350aea516c01185b48097000c01689a700c204240258b0701aa2c9407b873d15d62c7c2ea9359161e0f849f690d9099e54944f596ba81ef012c58380df07ea02b206ac0d50212291c0258b07005a2c9c39e8aeb163e05943a480f70b9a0f84587943515b2532c59240f780960fd458340d580962c1c1fa80958006037c056404b800600b45938b25104e269c0848191012a1cf439a873b15d61d2458f83db0baa0dec44b95250096118486c4095964a04241178191005a2c9c4138061012a2c7c2ea80df015a0f4c575874926960dec98484cf112e5494463800b01ce4fc49758b0e81a70504084409581be02b40ba8b23012a0fec587409595d60f4c0848b25005a2c9c03093f9118a22d404a94af15f902b6416826717a9025610c806115d60f549f888cd10e61d7450096ad163d00b6016809507f6025401686ab1c0a00b4a268209012a2baca278109015a0f6c583936d053a50d456c90e707e22c94a4c84e5148e018405795c510ae31f458e86c102b102b6016944f012a1e9c57584e50da2018435591cd0c1e254c46d8e050c8e43ecb1880cf1ff200e42e691c301aa112204ac09516562bac016883709ca0184a4c944f164a001c08494e707ce47242fb85f3014a2ca42118148814b1dac1d3948f160502565928b2b15d600b42728a4707f20fb40848b071a66134c75b8b1c805b04ec5928b0f00c24b9c4668933105613945238237012a2c0c1dd80a5015a11742678cd10d3e11840168478815b1714818948f09fa544c06940a5812a0eec5818b25161e269c03080a513161714a2a86bf16f613b4042c02d0109029627284cf19a21b04ba44095964a2c3c03092e7119a24cc04a90d9134e198204acb0f164a20ac2728a47046e269cb8280a3012a117426784d3163a1b04b5d40a38eb65c14419879313aa1cec4d78280812b269c59590310ba62c7c39f84fd04ae40c410b94e681230184052408f8c0a14240308b27164a2cac5238b0f15b20f8c373841a80972774b914041891a218a019c74902d500c62b38150805b00b42108068805f01840de81f1021100b632880610842001c100800b01960b0c933947d01be0b5421283590a4e17cc85681688047151c49a401b8cd647cc28f91d68033139403440098062013c1228377009e083c00481d703ca072c1f983f90006006c00b8015063a012c02983d300c200641648023203200bc016874702221d14241402f90320c649538594805b014c0308805009e006c00b8015063a012c0d7932b19362c7c6138a9b080a08cc20b8fdd1d163bf407b88cd0532060c048804080470b2414e83f307f2000c1e982d91362356c31784970b8207bc64d8c81163e335411980ad082d002602580530906013c00480230592012c029858d009e00240b280230aaa146c10780610096014c019802f011e00b43bf90cb032608aca55408f805e00cc029804f001205942a4804b0f8a083c1cf8540805f00cc0308053009e00240b28023005e0b242aa820f0096006400b83fb07ea20b490b808f07d60e8425884852c05023e28d802d114e0c6202dd1bf1fee46c48da867b142500ce017805302ca00242aa804b006600c2006d34d001900ce1f58e23160500c60258210805f013c004816500460b242a48555041e0184025805300663d3c271869b0062016c81f85410b8600bc3fb8f6e80b71e9c1fd839d075246fc8d88f31236900c6027800902ca008c16484e30d3615242aa820f0062089c2a04031805e5ac2011c0070e3a139402d40098a4a012c029848302ca013c12280090a9e006499982c900c2012c0298017002a05a401195710062226c2dd8687215900c6025821100363b4c018866908d100c608f8b02804705a412282c9041e3d3c2719571014642b41fd83f50e7a1f0439c87410f960e74247800d025e00c43b3846e80130594027820f00a60b2400488190ab100260b2851b00c2012c029802d00463714047804f0592008c107806100963bf47458e43012a012c029804f002a0024ab88c2327fe2c0c2008835116e0c54234400983e6047407e8008812b05940ba8b02811f04240b28053011e013c164829d0046018428d820f0036025472185190caa18bc39690ac812b30ac617818b07f60fd460d82651821008e0b2851b009e)))) (q (q (ReplayFast.packedGroup 6 0x2da200dc01b000d03ae004832e808b011483640df89ce0a6c29740dd89ce07ea06cc3b125e103460c8838d045a0f840b7830706b610643f287e71172037203dd0650522424202ac05502d101d647f84de800f0004005807b12e6018466b80eb19360e5c7fb80df01de03641d0800709ca01d466c86b92bfe0344080c2df01e30954234400799ae20ac000839700c22a6c003900f21b258bc6634007800e4bec0d68e1681df17dc020900481bf000c03080de81d725cc00080ef01d501ee4b9800101062a6c03d8c9b01df090448188350856317c61383fb1b1a0fb466e8041021258fc640407b88d200040418a9b09ca336405288c5113201d4168897319ae01ec030825525724f7c66384e32b1e5a9438a40eb92e62a6c0308835001600040418d8d01bf16940b28fb6818b163c00040bf83ba120a05ac27b0202475a058cce3153a135c670401f847a085400f4085847a032ca58800b1e9e57fc0f5815f138d007e07080e3063a07aa00ac015003e098c4f64069800e006600c808480bf0744191404f847e06844e8802503d90136b3b829705163f7a012c0cb009a1b7c06281d5001604140f082d5009e139c02f847f0d320fa4012405f820a139c062804f009a07540e4800b03c20b54238805f074e239c11280eb01e2057412d80b50c3e1b0a02fc04d074e07240ea82ef1002031402782611142041427381e105aa239c1b180bf044901360ea81c9001604140f080b9009a139c23f805f114201a4400880900061d5c3ae82ef0e9a02c405fc00b03c20b540f1804f01d603bc25b815d1c06037a02fc10503aa072400580b9009a139c06281e105aa013c23f88a1116e1df441a805f17fe089202fc04f0392002c03481e105aa03ac078815d026e03dc12d83cd017d0136062810503c20b540e481d5009e0fa4236947b00be00946e0813309762af423789cb009a541c1d088350efa000c97241058016041424041079066108479086ef0e6e1cfc02e4105820a078416a80c507d10416082804f1b82142c0b34105809e37040828b4f03c2013c19c884681fb108405c86f281ef0b1c0f082c881bf0ae40c4404788fe576424f403b8076011c7e5403f872e00fa06ec3db040d035626b82fa817b084c36440b78e7a05d2031c0631095029e02380a68157009c38740a590520c4a047c06105d101fe40a821080fb0184511404b8862144a01fc233026900d611c82ac805b01f4986400f809e003a011c24f023d001619180090cfd00060168b27164a0184011803529ce02945878b2b02120f949f680dd099e39ac4638961119a21cc46296d7148e206c4d3803f16420014583878d0a1a56f46ec93a50f6e1b5401e8ea90eaa0002002c0a5161e2c940118b2b005a2c9c01a81092dae291c03094e707ca4fb400584cf2b1e2bac0308b25004600d4a7380a5161e2cac08483e5134e00b459396d7148e4fb426780dd007e16540058e6b119a21cc08e947d015e27dc0e28b2302421ab40a381550742051c0058b11000a0c4416b89b4807f002c07393fb02ee05ec0e9403580462cac0528b0f01aa00d40528b0f164a00b459380611cea4fb452380dd047a039c06580fc806b012c14e80a5161e1014592802d164e008c595881b00c2171481885d3163e00d425286b709a21a6ca01858727fe1e2427e8b0716420f649f888cd118a230c45a803f076e15a40ff84ae806b008c5958b252062012c14e81af014a1424587802d134a26a403080df0f661ea49f888cd118a217445a80ab15d602dc5238897011e35cc58383b703fe065c0ca8107006a02f403f884e816f02ac0578023165600b459380df0f521ecc58e8b250ba62c7c81881a10b8a012c14e80a5161e269c030823d0dae15eca5881f507e610d458382ab05ba2b62055c0231656037c3d687a90f662c7459285d3163e40c40d085c50096269c03080b7047a1b5c065857b03d652c40fa815f20ba10d470380ab0b0d02de03080a5161e2c949f888c5116a233442e804b053a008c595802d164e291c44b80b70dce07fc08d8ad881bf037c0168b1d01ee225c523802316562c942e98b1f206206842e280a5161e2c9c40d806127e24aa446388cb0dce1fbc4b0895915b21ed437187210ede2ca445b8f0b0b7e2c84274812f0c7a01840528b0f164a4fc446288b5119224440168b270d661ad43f787f300462cac818804b053a06bc4d289a91ae62bac5838723076e0d0449c81fd032e213c470856d251a02f2097c0a5161e2c940118b2b005a2c9c03093f10dce2b6446288b525521fbc025829d10363bbc0ff811b876e35cc58340f7964a008c59585d3163e40c40d085c5134e002c271812081bf008c59580a501aa2c3a025c02d0096549407b802d009654940118b2b01be02945878b25134e018400595ff042a03840718aeb07c64fb42e285d31d8e0c7458f404b81be012c11e80e701fa138c0f940fd899e046a025c0231656029458780d5005a291c0118b2b164e02945878b2500c24fc4373804a81bf0294587802d164e008c595881b015e037c0658a47112e03f40978ebd009504be05780df00462cac0168b27019603f45238b250f662b3402540fd948e02945928023165600b45938061163a06eca3587b31dd9037e0528509161e00b4593806101fa2c74a9286b701be527a07ec0af164a00b459393e115b2) (q (ReplayFast.packedGroup 6 0x6c00f95ff1a7a0384006802f09e2002c00f8d3d006208d4234400d801a00cc00784e500ae1e0c41c4057801a002c00f95ff035e01047ba800f003200c411080570b3a01848e091b5236246fc82686430ac1015e005801f2bfe003407080411e9e3dd41ee823d025e07a431a80e526320dcc0058d3d006208d2006c057001e003428340578016003c00683a1003e57fc07080411e9e3dd41ee86d71a7a006c01980310fee11fc95c82e3025e18d498c96bf0abe0e8c6dd400d8016007caff80e100823d3c7ba83dd0dae34f400d801928da00cc00784e5005e1a9c006402f8c4257da006c00b1a7a00cc01884e504b20c742f3854708fe18d42bb800d08dd007e00f801b0b8a0104019800f003200c400584cf01ea17dc28d802f00c2019c0848001011e1e1c0a590332126399c844402f808200642718ea0803f006c0208033001e0064002801f09c61a6c02b82ca803f0184004801b02ca146c28780410066003c00c803101ea019c2a091c3239a413c73391c4803701040198019006203d403780610036007c004816502c2146cb4b90ad23c6475c8fd8e6720b1007e0848033001e019c0008061099e00bc9ff807a80370064a36800b1e9e00c411e95ff03d6007c08f801a80df01bc00580792bfe038403b407980de01e4018807709de158c0b6800680f3010400c82c9001e00cc3458193001605440d889b128da13942d083a907424a741ba84b51ea901de271849e80df010401884e500de01dc348828280ef18bc3108627003251b40058f4f0066003c018886100c201f4b8f817f00ee57fc00f849700f101de2008076805f00cc007800b005d01f600c800b0c5e00cc00790cb174200be0a6802e80f742b40b8808e80f301840f7800680ef42b48e4406f80320104a36800b0066003c267806f00123acc34582c91a7a02141f9806107a60acc3489447092e51ec044808f280633ba037c0410066003c00c800b029a3aca017c401005d010602082bd001e00cc0658401021a04540758031001601bc2f985f700ae06ac501852f00f20db4253406f801e00cc06584cf0b420ddc03b807d00dd01de00783a080df00cc065800f0082100415e806f021a045407580c3019200c400588e7010e14bc4208603137601dc1318f5f00f615cc074407b801e00c4272856302da2d3403d406f801606ac5018ef50a5e01e41c54041819600cc0078067021a032c08a80eb0016173403086dd000100ce00785a1075200cc001873d02ca018402087d500f5010601980030e7a05942d0806100de0ddc00784cf0142171402085cd0bde130c32c40418082262c5b040a18066000c39e816500c201ee018805b816a001a019c05b001e0e74019405b967e00ce271801900b61a6c163807b07a60ffc1fa8033001e133c2728001015a0422019c3ff00b601ec00780190b8a28ec9ca83930fee20b406385c5000200cc0508301160502862c78a0e80b701ec0078019099e139402d83a90142000405483d307fe042405685c50baa5aac90b8006815b01844c5808f1946067463940a980021abc2c5800680b71e9c00c80310016018402d407b8152003c001801909ca01840008ca1185a33c408480ad05a60f840b588cd09de0c8c439807b0fc24e541fa8c8501a2318c0048012815b00040ac8c2c8153003c30483a880f305e403c40a187ea0afa03dc5c5185a00040848033029607042f28ce8808303bc21e400f814200c400584690082146c2d083a706be0d94056800f0002018426f807b061608147e5407b80c2061c03d4041815a02a45da80cb008102b6234803100164b7c36740a98196002c5da85f700a90286120842d0062002c3e2409fa48e0002018c0310032002c0264047877e34b4175403180020184023814508e20064005809f1606165445b881321fe3f2c0c390650a9a154c8828031220d027e023800b00020184234825f16764f3a023c14105160a440a2800b0b42204c023809f001611c47fe84ab200605140058b4f0a9a01ac451409f8a520e9a023c141028a002c409876f08d21684145829108e2006407a80471ffe028404f849d095201ac74580ed0d15027e00c8471028a0504148828b0b42002c40984690ede011c7ff80a1049a0a3c028809f015a22bc05440adad4a02a62ca851b0016204c00c84cf01960af40568c191f1e2c4c1a287af05b6262c67a40a19ec6002c9f983670efa205c41a82c9015e045405e96a50a5e1654589818f0a360b1c06583d30876042403582db0e0d011e27180190d360b240a28f6309c61a6c9f984710032002c272811500a2028405e8047058e037c297843b01510506234824d08e2002c030800108d6014c0a483bb1606112c2a6814082930184005800108d611c48ef8469049a05144098019116e05242ca854d0aa647d402a80318d2a00c20a4c0532d4a311c0bd817704363dd42a6860702c502a6054855c828b002c45081450aa2053403084bd02d2052439e82a1000205660a5810882a3030c07092dd055d05262d081450a960524581414d847a57fc065821503d5052695383a6828b194c238800b24ce3dd44388594828315d40a28f74809b0134816413b842a102c26041358cd22af498e826c826722843c1406580ca2be2097c0090c4904860be8006823f00246e0411b804a4b52082c0cf059d03beaef814d029e) (ReplayFast.packedGroup 6 0x1542949324806f0e7c01b406d80da1dc2025c00b0095021e88590fb0f5e4432025c0bf010e16841d4804b0b420074a27404b80961682043c0b9012223045f04083802e020a03cc34902d501160498006806b1184a74403380f200040438ca104720184047803319324cbc42d89311a1a162c00380450002021c047858f194a1d6c11c8ab30146329c1d09505291e327a019cca1000200cc2308c9c8067328404380010066328c2c78ca500f20184686858b0eb6311c00384e929d2327c01a96ad194d023e65480330219020e034843880bb02dc003404d810602a201fc095002f00fc04d804d00ba00fc034882d011e1f7c39a873b0e7a499cb42801701320fd424782c881334a742d0408f80d2026c01f804d0e7a000c3e080e50a2204140be405d80c202d201fc03f0e7a000c3ea80d280930e344c5403f8e6a1cec04c805d009203643ea804d0006023c5e680a70b16030c0778c51179600fc2968c1f13c6302a053c08f0e761cd404c805d009201340018ac1017a2bd457994cb15a9023e10c83e10006029cae787350e76026402e804901b21714af880cd011e2c5a066c73d014e000c0b287350e76026402e80490faa01342c5895d0199023e58a808f15ae03464139456819b2024172801188d20e841af8010814f026421187350e7601247f3846881331f543df929d013220b421340998f7e20b43ea80a70e760262053c0030cb1026e39e80da813312c4140840f0562038a04bc20d0275024605c8106811b009407a407f80d24d2201ec03d02a50066087801880f30a4c04340758012059a006c0eb001a0e341be809680db01a470e405b8eb6037202ac3ed2d7e0e9c08c404d8e7a001a025c01d019d011604481f280870c6418d80211cf900e68ba8027266500de034862d22961d2a018c06d014e011200ec061003a0fe4018810b019a03f426e4031805e00740e781e7004a076c018855b001611fc241846d01121a6433c811e806300bc00e81e7004a016a017c00b005e007400181cf03ce00940ed805508d212b41fc811f074211a408b854b0a0a01fc7d7402f803a079c0128051043a001a00ec061003a002c07a82bd01a20384034802f22163f2c8769065006e00c4886956502b611a488490fd117e061c6ff853921ee234c46b8129251e241c4a78c5b230a00e488093f5075a061201cd4ed26ae365474486711a661662018c0f5005e41940058fcb057a03440708469006204bc87e8487117e43da018d10908d2026c04c835306be30ec87b402f803a002c07a82bd01a203840178031025e204c25e809b1c4a2204091846901320d4c1af80748063034407a800b003a00bcb3680311ff601ac3814031acda01e40cc402faaca11a40cc896f09be00bc29c84bc805f01e41028702803b002c07a82bd01a203841e9806900c20074073812f00a2023404d821d005e00c446084690c8202644b7835306ca12f408e84df0086107c198825311020ea4091873d2bc60bc2018c0691e56042401c900520123edc0358043006100e60348291007218c4795804d00aa00c6129888111be00c43d685d1232e55ac8f3403184a6220c4a792c910fa4642017c0692216441c7e590ed20ca44048798249006e10cc0848007036e06cc018910d0c861eb4486869d0b3e252c94788df005e0a9c1528dd1094a3a1c35d889d117602440c083b4806300dc87682490a9611a488483ad220a43fc09585670095007603480b5003a0154018910b1f9643b487e90650cfa061c0848edd0812175c23e85988063066405a80791f6e1c0c018833106f23fd203cc2910e0618c4234896f06dd003e0078078801b003410f4105801a0412097c00d069d02c600680b0824f00342b24121801a1cca051c00f014502460068090819f00340674071801a01c208fc00f0e3504760068386822b00340cd410d801a0c3a07fc00d20ad03d6006963081db003c56940eb801a29ba074c00d1609039e006890a81cb003c3c940e3801e27c2070c00d2ae5037e00789de81bb003ca7840d9801e2772068c00d2b89032e00682428193003453840c7801a29fa061c00d14f502f60068a40815b003455740a9801a29d2050c00d14a9027e0068abe812f0034540408f801a2912044c00d09cd021e0068a8c810b003455d4077801a2ad202bc00d152d00660068aa68027003406e400f90920036006800b023a032c00980850752003c00980850742002c234835f00320f2432c804180ee01040fb401980ae11a2007c00b001a0a34009808507420034005800f2b1e282c15e947d015e01a400c84e501b24fcc7ac93e10d8e1b2c1af8bcd2be244fca9283d1080222ac51d85c51b16071c4148cf0810b00340059307051900ee01d8096802701f400c800b001a139421b82412d624c1c97583fb07f24bfc161947d2602054407380e301921fe45e69525227e052c042801302d60e5490d4085801613047e3407d834e018400589e91fed01ee04f800680af4ae402b407988c207e203bc0611ff101be2728849151d01668ff92010f5a47e202bc00b001a1202020c2971f1d00ce03495168063156c090402f80b2049c41d402985520fcc0cf8e7b01fe00a200fc1870001006600681f2801f002c08e800d801e003400f80190b41007e006800f24a2003c00dc00b093500663bc83a8801b00cc00c800b0082))) (q (ReplayFast.packedGroup 6 0xa2018c02b005a1d34314874a805b00ac03485a100260ad41af800b00c2012c00281af03c2079460188051fde068c13b803b0f5a23640368925018a178a002c005005700ac2d0802d00c61044234402d80561684389800b005a31f48c081bf0042308c94e402d86be11a2015c02d003a00aa016c00b006200ac0018035005a0a2400a8038805b000c03483050016012c05a809900d640cc04d802d20fa0ee40214039801601ac13981b5027d00d6001803505122d0201ac00b1f7e0d24811402b8056002c34b814305120552015c003013a01e45ee4017920a480200ac069012900363258fc6800702a47a38003001a005460d8053185a01a401f8039016e0f4caf98e748007005460d8c2d00a6000cb6b8c328007000c00a805f185a08e4029808700d2011c025801700560134068839d0f661dac01a8af8809b035c02986b90006005402f8c1b020230b2023c003002a306c6168053104e2d645b686e700ce06e2015c053002a306c4eb88cb12b2233442e8087185a209c73f86e701aa182ca5d802b008e2be2006c00d000d005600a92ef1e8d005602980170d72018400a889d01e2261200bc003178d00560298c2d1266013499f4003802a005c2e2804d09460fe4001804f1f5d01362e282a12be61e5c03f40179e8e00542e28083002a3ebc00a82a118363d1c00b8053060600546168239104e021c0d389d7119221ac026950d0206080c05780010b8a30b42c2818d028e34fc1188c28809b01340004017802a003400b8b650072198a00bc00d00a630b403496d70b96310c02e8c3c802b01a46168053002a306c73a83d3267e24dc46780170352306c02980a50885005600a84231e8d005e6168053267e24dc46780172922306c73a89d707a600fc1ce4017802a30b4029933f126e233c1bb89d71836021c0f980571862044c0374015980e30b4029933f126e233c043801518360c0c73a898b07060e1400b8a0707a601a416382a91821005e1e98c31007e2be200ac0151866015c1d39490802b40dc0849435185a014c168800d010e304499f892f12c24c2449688b50472209c3c681c31bb22f0c98f8e7107be4bdc9ad80b30252391c18488951126219c4ab81570b1e1cba006c3270152016c6168053010e01c460d823b2daa24dc4678017001a029456a400d80b630b4029808700e2306c11d96d5126e233c4eb8e7507a6003401c8069002a0e5c221401586ee595c1548381100202ac00a811f0599003602d8c2d00a6021c0388c1b04765b5449b88cf001a028473a89d707a628cc01f80a50cb901c6616800d00e2162c5604071a5de0c9a00bc01700b730b42c48c310b8a146c0418662802f02a40298c2d104e021c11c9456801b30b41178053010e1754b6a8937119e01a4006801718360d5c97388fb13ae01c402d400d801a005e00b832100ae30c200bc1af0a3630b42ea85f702ca018403d908e801b0ddc1908c31185a17540298c1b00e600fc416801707a61e0473a875d001901ce60d8c2d045e014c04385d52daa24dc46781af00e639d42c5865c80e7306c06380731cd501c603883d7019101c61fa8071058d015e1fd803e80931b8405340478c760204295403580060ddc01a804709463312023c39b006b0ddc0018e97006a32fc1c68c52806b0ddc74b803500060e5c02384d703e6012404b8b1a80930e5c00183771d2e31741be839706ee3a5c60d40358006021404f80350b1602b201ac0030032000c977805703e6031c04280490b0a01dc3ad806f006a045202dc09100b500f602c803c806f00dc0584097806e049a047c03705fd006601b801880e300dc038408d806e0a0a044c0370c09021e01b80fe80e700dc0744065806e110202fc037097d016e01b8c5480a700dc6174051806e33c2023c0371985004e009816508d20144334854f075a097c02340518016155c23f401380a201a407b800b0025009601282ce80a3228400580370906048423f4013806e155c23f801308c61184023c023160500f690085a1221200f40298047068a0ccc0fb91a9026e11a41af88bf012e01cc02f404780a600bc82d920100d2012c19593d5008e22144ab868123ea1534347947b23f210548d4403d805e01a4025910920b64804848863108d609bc712853b008e47d4443803d0d1e47e2023c45b23c900be04685a100d202e423b8471003a021c04480cf0006028c028802f1ec610bc02d8064805f112c2d08069017211dc238801d010e0224067800300a200bc2a2804701be10bc076402f8b4200740678003014600bc0474089806e022405c408d8b4202e404684770d52001c05d853b240102ee29d880f2219021e02580870176203c3d78040817748043d781f6817300dc0f985a1014603fa017c5a100d200bc1aa40b586920262053c6db0095028e00e808d02e5026eb3588d7129e237442a88d3251e190c43690bb2a92554443e80f92a9502660058812812b432c021409384c204ba036c2770346111c03688d90c2e38aa021c35f0085024618180c6811f0e24618408b806e004a037c037011101b632292b708910156065832e809747fc005967680730ffc01f4037801600dc2d083a1075200e408580bb0a52165201cc5a1006e0ea408883a11066012c03480bb24d21bdc23f806f092e00e495c808a806f16840258069006e2c0c03682cf074e) (q (ReplayFast.packedGroup 4 0xe2d08061000a000c00386a8800b01840008003000a003c00e8010801f000400d808d004611a400580f2800b1aa4034855f162205cc00e90cb2631000600d801f0266018400f801b167601a40008075157a003c0f9802b0009003e00f801300062cec004800128f601d4092847708e200540028e8b002e008437e852101810006034801f0026002400d844b0aa60004041802703e6022c00c800f00b200dc024858500a1009e000803304660ddc00d801f0aa6020c044841d119222a428d8069002600bc001847708e200f44598b3b00260ddc0a38029004e1bfc18280151d16005c09880c080570124032401f80160184015801f0d5100160029108805700147e54029800a0d2a013c00506a10086002910c802f001487f4015800a4412003c007029e0002002c5a10006005c002800b05120a2c00a80130445005e002800b000600540098e8b0522005a00ac02105120a2c00a4021800a002c3b6800506dd005e0028016802b001400592ca800b002c1088005002a018401785a1003a00842344015802a11a2010c96f0042009c002835f2aa601a416381a9078a5784138929d012604b2002c00b000a000c2d08029002601041a1813d097900a62d08003000a00a400580fb1a5205ca014c1370236023a002c031005600b4a55800503c2) (ReplayFast.packedGroup 2 0x400184a30002007c001806907f20092001c00b003e000c0008835000a0c8c0064005884620d400988b7064613dc2344003803e00240b084690272097c581400180fa006c00180131ec60024000800b00c20e84234847f06ca4ebc1148139026a01540e6815d0089)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38932 : (runProg 6 (evenMask 217) (s38932,get4 s38932 0) p38932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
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
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5894 := (m.poolC false [20] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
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
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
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
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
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
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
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
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h76 h82 h86 h88 h90 h100 h102 h108 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38932 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3253 127),(R Z6799 u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z734 15),(R (R Z4518 u38 38) u102 102),(R (R Z7565 u88 88) u116 116),(R u15 Z734 15)⟩,⟨(R Z1549 u90 90),Z5507,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6166,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨Z152,Z3488,(R Z7082 u88 88),Z152⟩,⟨(R u20 Z978 20),Z4827,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R Z5673 u38 38) u102 102),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u113 Z2727 113),Z6310,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z372,Z3690,(R (R Z7207 u82 82) u88 88),Z372⟩,⟨(R u20 Z1201 20),(R Z4988 u76 76),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2113,(R Z5824 u112 112),Z2113,Z2113⟩,⟨(R u49 Z2926 49),Z6495,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u44 Z569 44),Z3880,(R Z7380 u116 116),(R u44 Z569 44)⟩,⟨(R u20 Z1399 20),(R (R Z5139 u38 38) u102 102),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u44 Z2246 44),Z6030,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3120 u108 108),Z6652,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u63 Z3269 63),(R Z6845 u116 116),(R u65 Z25 65)⟩,⟨(R u79 Z754 79),(R (R Z4616 u38 38) u102 102),Z7629,(R u79 Z754 79)⟩,⟨Z1645,(R Z5539 u90 90),Z1645,Z1645⟩,⟨(R u113 Z2526 113),(R Z6190 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3557,Z7107,(R u65 Z227 65)⟩,⟨Z1038,(R (R (R Z4872 u38 38) u102 102) u112 112),Z1038,Z1038⟩,⟨(R Z1922 u102 102),(R (R (R Z5721 u38 38) u102 102) u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2781,(R Z6356 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R Z404 u88 88),Z3742,(R Z7228 u82 82),(R Z404 u88 88)⟩,⟨Z1287,(R (R (R Z5023 u38 38) u76 76) u102 102),Z1287,Z1287⟩,⟨(R u44 Z2139 44),Z5855,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2965,Z6538,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z648 79),(R Z4070 u76 76),(R Z7491 u88 88),(R u79 Z648 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5172,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2313,Z6063,Z2313,Z2313⟩,⟨(R u127 Z3165 127),(R Z6708 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3320,(R Z6910 u82 82),(R u1 Z42 1)⟩,⟨(R u79 Z792 79),(R (R Z4737 u76 76) u90 90),Z7729,(R u79 Z792 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5569 u90 90),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2545 49),(R Z6220 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z275,Z3602,Z7156,Z275⟩,⟨(R u86 Z1112 86),(R (R Z4907 u76 76) u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2019,Z5750,Z2019,Z2019⟩,⟨(R u127 Z2840 127),(R Z6395 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3774,(R Z7271 u82 82),(R u65 Z450 65)⟩,⟨Z1304,(R Z5045 u76 76),Z1304,Z1304⟩,⟨Z2155,Z5910,Z2155,Z2155⟩,⟨Z3008,Z6568,Z3008,Z3008⟩⟩,⟨⟨Z694,Z4142,(R Z7511 u88 88),Z694⟩,⟨Z1483,(R Z5418 u90 90),Z1483,Z1483⟩,⟨Z2345,Z6106,Z2345,Z2345⟩,⟨Z3210,Z6744,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3412,(R Z7031 u116 116),(R u1 Z103 1)⟩,⟨Z943,(R Z4799 u90 90),Z943,Z943⟩,⟨(R u100 Z1796 100),(R (R Z5619 u38 38) u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2632 113),Z6248,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3644,(R Z7181 u82 82),(R u79 Z328 79)⟩,⟨Z1155,(R Z4963 u76 76),Z1155,Z1155⟩,⟨(R u100 Z2062 100),(R (R (R Z5803 u38 38) u102 102) u112 112),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2878,(R Z6439 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3841,(R Z7311 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨Z1370,(R Z5104 u90 90),Z1370,Z1370⟩,⟨Z2187,Z5992,Z2187,Z2187⟩,⟨(R u127 Z3057 127),Z6604,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z714,(R (R Z4406 u90 90) u112 112),(R Z7539 u88 88),Z714⟩,⟨Z1512,(R (R Z5473 u38 38) u102 102),Z1512,Z1512⟩,⟨(R Z2372 u38 38),Z6136,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3228,(R Z6763 u82 82),Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3257 127),(R Z6804 u88 88),(R u1 Z7 1)⟩,⟨(R u79 Z742 79),(R Z4539 u112 112),(R Z7575 u116 116),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5514 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u44 Z2465 44),(R Z6171 u82 82),(R u44 Z2465 44),(R u44 Z2465 44)⟩⟩,⟨⟨(R u100 Z180 100),Z3496,(R Z7087 u88 88),(R u100 Z180 100)⟩,⟨(R u20 Z982 20),(R (R Z4840 u38 38) u102 102),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1886,(R (R Z5678 u38 38) u102 102),Z1886,Z1886⟩,⟨(R u113 Z2738 113),Z6320,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z379,Z3699,(R (R (R Z7212 u82 82) u88 88) u116 116),Z379⟩,⟨Z1248,(R Z4996 u76 76),Z1248,Z1248⟩,⟨Z2121,Z5838,Z2121,Z2121⟩,⟨(R u49 Z2932 49),Z6504,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u44 Z581 44),Z3885,(R Z7396 u116 116),(R u44 Z581 44)⟩,⟨Z1404,(R Z5144 u112 112),Z1404,Z1404⟩,⟨(R u44 Z2254 44),(R Z6035 u82 82),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3124,(R Z6663 u116 116),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3273 63),(R Z6871 u116 116),(R u65 Z29 65)⟩,⟨(R u15 Z759 15),Z4650,Z7635,(R u15 Z759 15)⟩,⟨Z1655,(R (R (R Z5553 u38 38) u90 90) u102 102),Z1655,Z1655⟩,⟨(R u113 Z2531 113),(R Z6196 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3566,Z7116,(R u65 Z238 65)⟩,⟨(R u86 Z1051 86),Z4880,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1980,Z5732,Z1980,Z1980⟩,⟨(R u86 Z2792 86),(R Z6362 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u1 Z414 1),Z3749,(R Z7237 u82 82),(R u1 Z414 1)⟩,⟨Z1292,(R (R (R Z5027 u38 38) u76 76) u102 102),Z1292,Z1292⟩,⟨Z2143,Z5860,Z2143,Z2143⟩,⟨Z2984,Z6547,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4087 u38 38) u76 76) u102 102),(R (R Z7498 u88 88) u116 116),(R u79 Z659 79)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5176,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2327,Z6071,Z2327,Z2327⟩,⟨Z3185,(R Z6717 u88 88),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3327,(R Z6929 u116 116),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4744 u76 76),Z7752,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1737 u38 38),(R Z5574 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2549 49),(R Z6226 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3616,(R Z7167 u116 116),(R u86 Z285 86)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z4914 u76 76),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2027,(R (R Z5790 u38 38) u102 102),Z2027,Z2027⟩,⟨(R u127 Z2849 127),Z6402,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z466,Z3799,(R Z7277 u82 82),Z466⟩,⟨Z1308,(R Z5049 u76 76),Z1308,Z1308⟩,⟨Z2169,Z5955,Z2169,Z2169⟩,⟨(R Z3015 u90 90),Z6579,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z702,(R Z4174 u112 112),(R Z7518 u88 88),Z702⟩,⟨Z1494,(R Z5424 u90 90),Z1494,Z1494⟩,⟨Z2351,(R Z6116 u88 88),Z2351,Z2351⟩,⟨Z3215,(R Z6749 u82 82),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3420,(R Z7041 u82 82),(R u65 Z116 65)⟩,⟨(R Z964 u84 84),Z4806,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1800 100),Z5635,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2636 113),Z6264,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3651,(R Z7186 u82 82),(R u79 Z340 79)⟩,⟨(R Z1177 u88 88),(R (R Z4968 u76 76) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2083,(R (R (R Z5807 u38 38) u102 102) u112 112),Z2083,Z2083⟩,⟨Z2885,Z6452,Z2885,Z2885⟩⟩,⟨⟨(R Z510 u90 90),Z3854,(R (R Z7317 u88 88) u116 116),(R Z510 u90 90)⟩,⟨Z1381,(R (R Z5111 u90 90) u112 112),Z1381,Z1381⟩,⟨(R u44 Z2197 44),Z6000,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3068,(R Z6619 u116 116),Z3068,Z3068⟩⟩,⟨⟨Z718,(R (R Z4434 u38 38) u102 102),(R Z7546 u88 88),Z718⟩,⟨(R Z1522 u22 22),(R (R (R Z5477 u38 38) u102 102) u112 112),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2384,Z6144,Z2384,Z2384⟩,⟨(R u63 Z3234 63),Z6768,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3261 127),(R Z6815 u116 116),(R u1 Z12 1)⟩,⟨(R u79 Z746 79),(R (R Z4597 u38 38) u102 102),Z7584,(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5523 u38 38) u90 90) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2511 49),(R (R Z6177 u82 82) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3521,(R (R Z7092 u88 88) u116 116),(R u1 Z199 1)⟩,⟨(R u20 Z986 20),(R Z4855 u112 112),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1896 u38 38),Z5695,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2745 113),(R Z6339 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z390,Z3719,(R Z7216 u82 82),Z390⟩,⟨Z1273,(R Z5005 u76 76),Z1273,Z1273⟩,⟨Z2130,Z5844,Z2130,Z2130⟩,⟨(R u113 Z2946 113),Z6519,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z621 15),Z3998,(R Z7403 u88 88),(R u15 Z621 15)⟩,⟨(R u20 Z1408 20),(R (R Z5158 u38 38) u102 102),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6043,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3140 63),(R Z6691 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3294 127),(R Z6884 u82 82),(R u65 Z34 65)⟩,⟨(R u15 Z763 15),Z4682,Z7642,(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5557 u38 38) u90 90) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2536 113),(R Z6203 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z249,Z3577,(R Z7125 u116 116),Z249⟩,⟨(R u86 Z1058 86),(R Z4890 u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2003,Z5737,Z2003,Z2003⟩,⟨Z2806,(R Z6368 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z426 1),Z3761,(R (R Z7245 u82 82) u116 116),(R u1 Z426 1)⟩,⟨Z1296,(R Z5034 u76 76),Z1296,Z1296⟩,⟨(R u44 Z2147 44),(R Z5864 u112 112),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2990,Z6556,Z2990,Z2990⟩⟩,⟨⟨Z676,(R Z4100 u76 76),(R Z7502 u88 88),Z676⟩,⟨Z1465,Z5180,Z1465,Z1465⟩,⟨Z2331,Z6087,Z2331,Z2331⟩,⟨Z3196,(R Z6728 u116 116),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3375,(R Z6949 u88 88),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4749 u76 76),(R Z7766 u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1763 u102 102),(R (R Z5581 u90 90) u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2573 113),(R Z6231 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z300,Z3620,(R Z7173 u82 82),Z300⟩,⟨Z1129,(R Z4918 u76 76),Z1129,Z1129⟩,⟨Z2038,(R (R Z5794 u38 38) u102 102),Z2038,Z2038⟩,⟨Z2859,Z6411,Z2859,Z2859⟩⟩,⟨⟨Z478,Z3814,(R (R Z7290 u82 82) u116 116),Z478⟩,⟨Z1314,(R (R Z5053 u76 76) u112 112),Z1314,Z1314⟩,⟨Z2179,(R Z5964 u82 82),Z2179,Z2179⟩,⟨(R u63 Z3024 63),(R Z6590 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z706,(R (R Z4334 u38 38) u102 102),(R Z7522 u88 88),Z706⟩,⟨Z1499,(R (R Z5434 u38 38) u102 102),Z1499,Z1499⟩,⟨Z2358,Z6122,Z2358,Z2358⟩,⟨Z3220,(R Z6753 u82 82),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3455,(R Z7046 u82 82),(R u65 Z127 65)⟩,⟨Z969,(R Z4814 u90 90),Z969,Z969⟩,⟨(R u100 Z1845 100),Z5650,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u20 Z2665 20),Z6280,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u79 Z346 79),Z3666,(R Z7192 u82 82),(R u79 Z346 79)⟩,⟨(R u20 Z1187 20),(R (R Z4974 u76 76) u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2096,(R (R (R Z5811 u38 38) u102 102) u112 112),Z2096,Z2096⟩,⟨(R (R Z2907 u88 88) u116 116),Z6464,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z519 15),Z3864,(R Z7329 u116 116),(R u15 Z519 15)⟩,⟨Z1390,(R Z5123 u112 112),Z1390,Z1390⟩,⟨Z2230,Z6015,Z2230,Z2230⟩,⟨(R u44 Z3087 44),Z6628,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z722,(R Z4454 u112 112),(R Z7551 u88 88),Z722⟩,⟨Z1530,Z5488,Z1530,Z1530⟩,⟨(R Z2397 u112 112),Z6155,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3239 63),(R Z6776 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3265 63),(R Z6826 u116 116),(R u65 Z21 65)⟩,⟨(R u79 Z750 79),(R (R (R Z4605 u38 38) u102 102) u112 112),(R Z7609 u116 116),(R u79 Z750 79)⟩,⟨Z1629,(R Z5531 u90 90),Z1629,Z1629⟩,⟨(R u49 Z2519 49),(R Z6183 u82 82),(R u49 Z2519 49),(R u49 Z2519 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3536,Z7097,(R u1 Z213 1)⟩,⟨(R u20 Z990 20),(R (R Z4868 u38 38) u102 102),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1917,(R (R Z5717 u38 38) u102 102),Z1917,Z1917⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6352 u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R Z400 u88 88),Z3729,(R Z7223 u82 82),(R Z400 u88 88)⟩,⟨(R Z1282 u90 90),(R Z5010 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2135,Z5850,Z2135,Z2135⟩,⟨(R u113 Z2955 113),Z6527,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z634 15),Z4018,Z7412,(R u15 Z634 15)⟩,⟨(R u20 Z1412 20),(R (R Z5162 u38 38) u102 102),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6052,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u127 Z3154 127),Z6700,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3316 u112 112),(R (R Z6903 u82 82) u88 88),(R u1 Z38 1)⟩,⟨(R u15 Z767 15),(R Z4714 u112 112),(R Z7685 u116 116),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5563 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,(R Z6210 u82 82),Z2541,Z2541⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3593,Z7136,(R (R Z270 u22 22) u38 38)⟩,⟨Z1069,(R Z4899 u112 112),Z1069,Z1069⟩,⟨Z2009,Z5744,Z2009,Z2009⟩,⟨(R u63 Z2815 63),(R Z6376 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3765,(R (R Z7254 u82 82) u116 116),(R u65 Z441 65)⟩,⟨Z1300,(R Z5039 u76 76),Z1300,Z1300⟩,⟨(R u44 Z2151 44),(R Z5886 u82 82),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2997,Z6562,Z2997,Z2997⟩⟩,⟨⟨Z688,(R Z4114 u76 76),(R Z7506 u88 88),Z688⟩,⟨Z1478,(R Z5187 u112 112),Z1478,Z1478⟩,⟨Z2341,Z6100,Z2341,Z2341⟩,⟨Z3201,Z6735,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3393,(R Z6955 u88 88),(R u1 Z90 1)⟩,⟨(R u20 Z925 20),(R (R Z4759 u38 38) u102 102),(R Z7827 u116 116),(R u20 Z925 20)⟩,⟨(R Z1787 u36 36),Z5601,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2595 49),(R Z6240 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3637,(R Z7177 u82 82),(R u15 Z309 15)⟩,⟨Z1142,(R (R (R Z4957 u38 38) u76 76) u102 102),Z1142,Z1142⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5799 u38 38) u102 102),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2870,Z6423,Z2870,Z2870⟩⟩,⟨⟨Z484,Z3829,(R Z7307 u88 88),Z484⟩,⟨Z1363,(R Z5088 u90 90),Z1363,Z1363⟩,⟨(R Z2183 u108 108),Z5979,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3049 127),Z6596,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z710,(R (R (R Z4386 u38 38) u90 90) u102 102),(R (R Z7528 u88 88) u116 116),Z710⟩,⟨Z1504,Z5458,Z1504,Z1504⟩,⟨Z2367,Z6130,Z2367,Z2367⟩,⟨Z3224,(R Z6758 u82 82),Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z139,Z3462,(R Z7054 u88 88),Z139⟩,⟨(R u20 Z974 20),(R Z4820 u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),Z5658,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R u49 Z2705 49),Z6290,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z364,Z3684,(R (R Z7203 u82 82) u88 88),Z364⟩,⟨Z1191,(R (R Z4978 u76 76) u90 90),Z1191,Z1191⟩,⟨Z2108,(R (R Z5815 u38 38) u102 102),Z2108,Z2108⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z6484 u116 116),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z555 79),Z3874,(R Z7340 u116 116),(R u79 Z555 79)⟩,⟨Z1395,(R Z5134 u112 112),Z1395,Z1395⟩,⟨(R Z2240 u108 108),(R Z6020 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3101,Z6640,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4478 u38 38) u102 102),(R (R Z7561 u88 88) u116 116),(R u15 Z728 15)⟩,⟨(R u86 Z1540 86),(R Z5495 u112 112),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2401,(R Z6160 u116 116),Z2401,Z2401⟩,⟨(R u127 Z3249 127),(R Z6795 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3254 127),(R Z6800 u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z735 15),(R (R Z4520 u38 38) u102 102),(R Z7566 u88 88),(R u15 Z735 15)⟩,⟨Z1553,(R Z5509 u90 90),Z1553,Z1553⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6168,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u20 Z158 20),Z3491,(R Z7083 u88 88),(R u20 Z158 20)⟩,⟨(R u20 Z979 20),(R (R Z4829 u38 38) u102 102),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R Z5674 u38 38) u102 102),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R u113 Z2731 113),Z6311,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z376,Z3691,(R (R Z7208 u82 82) u88 88),Z376⟩,⟨Z1202,(R Z4989 u76 76),Z1202,Z1202⟩,⟨Z2115,Z5826,Z2115,Z2115⟩,⟨(R u49 Z2927 49),Z6496,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u44 Z574 44),Z3881,(R Z7385 u116 116),(R u44 Z574 44)⟩,⟨Z1400,Z5141,Z1400,Z1400⟩,⟨(R u44 Z2248 44),Z6031,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6659,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u63 Z3270 63),Z6847,(R u65 Z26 65)⟩,⟨(R u79 Z755 79),(R (R Z4618 u38 38) u102 102),(R Z7630 u116 116),(R u79 Z755 79)⟩,⟨Z1648,(R Z5540 u90 90),Z1648,Z1648⟩,⟨(R u113 Z2527 113),(R Z6192 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3560,Z7108,(R u65 Z232 65)⟩,⟨(R Z1045 u22 22),(R (R Z4873 u38 38) u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1923,(R (R Z5722 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u86 Z2783 86),(R Z6358 u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R Z405 u88 88),Z3745,(R Z7231 u82 82),(R Z405 u88 88)⟩,⟨Z1289,(R (R (R Z5024 u38 38) u76 76) u102 102),Z1289,Z1289⟩,⟨(R u44 Z2140 44),(R Z5857 u112 112),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2972,Z6539,Z2972,Z2972⟩⟩,⟨⟨(R u79 Z656 79),(R Z4078 u76 76),(R Z7493 u88 88),(R u79 Z656 79)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5173,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2318,Z6064,Z2318,Z2318⟩,⟨(R u127 Z3166 127),Z6712,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3323,(R (R Z6914 u82 82) u116 116),(R u1 Z43 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4738 u76 76),(R Z7731 u116 116),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5571 u90 90),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2546 49),(R (R Z6222 u82 82) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3613,Z7157,(R u86 Z276 86)⟩,⟨(R u86 Z1122 86),(R Z4909 u76 76),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2022,Z5751,Z2022,Z2022⟩,⟨(R u127 Z2841 127),(R Z6396 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3793,(R Z7274 u82 82),(R u65 Z452 65)⟩,⟨Z1305,(R Z5046 u76 76),Z1305,Z1305⟩,⟨Z2156,Z5915,Z2156,Z2156⟩,⟨Z3012,Z6571,Z3012,Z3012⟩⟩,⟨⟨Z695,Z4146,(R Z7512 u88 88),Z695⟩,⟨Z1490,(R Z5419 u90 90),Z1490,Z1490⟩,⟨Z2347,Z6107,Z2347,Z2347⟩,⟨Z3211,(R Z6745 u116 116),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3415,(R Z7037 u82 82),(R u1 Z104 1)⟩,⟨Z960,Z4802,Z960,Z960⟩,⟨(R u100 Z1797 100),(R (R (R Z5621 u38 38) u102 102) u112 112),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2633 113),Z6255,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3645,(R Z7182 u82 82),(R u79 Z331 79)⟩,⟨Z1167,(R Z4964 u76 76),Z1167,Z1167⟩,⟨(R u100 Z2063 100),(R (R Z5804 u38 38) u102 102),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z2882,(R Z6440 u116 116),Z2882,Z2882⟩⟩,⟨⟨(R Z507 u76 76),Z3842,(R Z7313 u88 88),(R Z507 u76 76)⟩,⟨Z1371,(R (R (R Z5106 u38 38) u90 90) u102 102),Z1371,Z1371⟩,⟨(R Z2188 u108 108),Z5995,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3061 127),Z6608,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z715,(R Z4410 u90 90),(R Z7542 u88 88),Z715⟩,⟨Z1513,(R (R Z5474 u38 38) u102 102),Z1513,Z1513⟩,⟨(R Z2374 u38 38),Z6139,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3229,(R Z6765 u88 88),Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3258 127),(R Z6805 u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z743 79),Z4542,Z7576,(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5517 u90 90) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2478,(R Z6172 u82 82),Z2478,Z2478⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3498,(R Z7088 u88 88),(R (R Z188 u76 76) u84 84)⟩,⟨(R u20 Z983 20),Z4842,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1892 u38 38),(R (R Z5679 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2739 113),Z6323,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z380,Z3701,(R (R Z7213 u82 82) u88 88),Z380⟩,⟨Z1256,(R Z4999 u76 76),Z1256,Z1256⟩,⟨Z2122,(R Z5839 u112 112),Z2122,Z2122⟩,⟨Z2935,Z6507,Z2935,Z2935⟩⟩,⟨⟨(R u44 Z585 44),Z3886,(R Z7399 u88 88),(R u44 Z585 44)⟩,⟨(R u20 Z1405 20),Z5145,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u44 Z2255 44),(R Z6036 u82 82),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3127 63),(R Z6664 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3274 63),(R Z6878 u116 116),(R u65 Z30 65)⟩,⟨(R u15 Z760 15),(R Z4658 u112 112),Z7636,(R u15 Z760 15)⟩,⟨(R Z1656 u88 88),(R (R (R Z5554 u38 38) u90 90) u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2532 113),(R Z6198 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3572,Z7117,(R u65 Z239 65)⟩,⟨(R u86 Z1052 86),Z4886,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1989,(R Z5734 u112 112),Z1989,Z1989⟩,⟨(R u86 Z2794 86),(R Z6363 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u1 Z415 1),Z3756,(R Z7238 u82 82),(R u1 Z415 1)⟩,⟨Z1293,(R (R (R Z5028 u38 38) u76 76) u102 102),Z1293,Z1293⟩,⟨Z2144,Z5861,Z2144,Z2144⟩,⟨Z2986,Z6548,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4088 u38 38) u76 76) u102 102),(R Z7499 u88 88),(R u79 Z660 79)⟩,⟨Z1447,Z5177,Z1447,Z1447⟩,⟨Z2328,Z6075,Z2328,Z2328⟩,⟨Z3192,Z6720,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3345,(R Z6946 u88 88),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4745 u76 76),Z7755,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1752 100),(R Z5576 u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2550 49),(R Z6227 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3617,Z7169,(R u86 Z287 86)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z4915 u76 76),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2028,(R (R Z5791 u38 38) u102 102),Z2028,Z2028⟩,⟨(R u127 Z2850 127),Z6404,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z471,Z3810,(R (R Z7280 u82 82) u116 116),Z471⟩,⟨Z1309,(R Z5050 u76 76),Z1309,Z1309⟩,⟨Z2170,Z5959,Z2170,Z2170⟩,⟨(R Z3016 u90 90),Z6580,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z703,(R Z4175 u112 112),(R (R Z7519 u88 88) u116 116),Z703⟩,⟨Z1495,(R (R Z5427 u90 90) u112 112),Z1495,Z1495⟩,⟨Z2352,Z6118,Z2352,Z2352⟩,⟨Z3216,(R (R Z6750 u82 82) u88 88),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3434,(R Z7042 u82 82),(R u65 Z117 65)⟩,⟨(R Z965 u84 84),(R Z4809 u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u100 Z1801 100),(R Z5639 u112 112),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R Z2645 u116 116),Z6268,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u79 Z341 79),Z3661,(R Z7187 u82 82),(R u79 Z341 79)⟩,⟨(R Z1179 u88 88),(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2084,(R (R Z5808 u38 38) u102 102),Z2084,Z2084⟩,⟨Z2888,Z6456,Z2888,Z2888⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3858,(R Z7318 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨Z1382,(R Z5112 u90 90),Z1382,Z1382⟩,⟨Z2209,Z6003,Z2209,Z2209⟩,⟨Z3071,(R Z6620 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z719,Z4438,(R Z7548 u88 88),Z719⟩,⟨(R Z1525 u22 22),(R (R Z5478 u38 38) u102 102),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2393,Z6147,Z2393,Z2393⟩,⟨(R u63 Z3235 63),Z6769,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3262 127),Z6817,(R u1 Z18 1)⟩,⟨(R u79 Z747 79),(R (R Z4598 u38 38) u102 102),(R Z7585 u116 116),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5525 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2514 49),(R (R Z6178 u82 82) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3522,(R Z7093 u88 88),(R u1 Z200 1)⟩,⟨(R u20 Z987 20),Z4856,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1897,(R Z5702 u112 112),Z1897,Z1897⟩,⟨Z2753,(R Z6340 u116 116),Z2753,Z2753⟩⟩,⟨⟨Z392,Z3725,(R Z7217 u82 82),Z392⟩,⟨Z1274,(R Z5006 u76 76),Z1274,Z1274⟩,⟨Z2131,Z5845,Z2131,Z2131⟩,⟨(R u113 Z2947 113),Z6520,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z622 15),Z4002,(R Z7404 u88 88),(R u15 Z622 15)⟩,⟨(R u20 Z1409 20),(R (R Z5159 u38 38) u102 102),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6048 u88 88),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3151 127),(R Z6692 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3295 127),(R Z6887 u88 88),Z35⟩,⟨(R u15 Z764 15),Z4686,Z7651,(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5558 u38 38) u90 90) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),(R Z6204 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z258,Z3579,Z7127,Z258⟩,⟨(R u86 Z1059 86),Z4892,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2004,(R Z5739 u112 112),Z2004,Z2004⟩,⟨(R u63 Z2808 63),(R Z6372 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3762,(R Z7247 u82 82),(R u65 Z434 65)⟩,⟨Z1297,(R Z5036 u76 76),Z1297,Z1297⟩,⟨(R u44 Z2148 44),(R Z5869 u112 112),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2991,(R Z6558 u116 116),Z2991,Z2991⟩⟩,⟨⟨Z678,(R Z4102 u76 76),(R Z7503 u88 88),Z678⟩,⟨Z1469,(R Z5183 u112 112),Z1469,Z1469⟩,⟨Z2338,(R Z6091 u116 116),Z2338,Z2338⟩,⟨Z3197,(R Z6731 u82 82),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3378,(R Z6950 u88 88),(R u65 Z70 65)⟩,⟨(R Z889 u22 22),(R Z4750 u76 76),Z7768,(R Z889 u22 22)⟩,⟨Z1765,(R (R Z5583 u90 90) u112 112),Z1765,Z1765⟩,⟨(R u113 Z2575 113),(R Z6232 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3632,(R (R Z7174 u82 82) u88 88),(R u15 Z302 15)⟩,⟨Z1130,(R Z4920 u76 76),Z1130,Z1130⟩,⟨Z2039,(R (R Z5796 u38 38) u102 102),Z2039,Z2039⟩,⟨Z2860,Z6412,Z2860,Z2860⟩⟩,⟨⟨Z481,Z3816,(R (R Z7291 u82 82) u116 116),Z481⟩,⟨Z1341,(R Z5054 u76 76),Z1341,Z1341⟩,⟨Z2180,Z5968,Z2180,Z2180⟩,⟨(R u63 Z3025 63),(R Z6591 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z707,(R Z4370 u90 90),(R Z7524 u88 88),Z707⟩,⟨Z1500,(R (R Z5445 u38 38) u102 102),Z1500,Z1500⟩,⟨Z2360,Z6123,Z2360,Z2360⟩,⟨Z3221,(R Z6754 u82 82),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3456,(R Z7049 u82 82),(R u65 Z128 65)⟩,⟨(R u20 Z971 20),(R Z4815 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u100 Z1848 100),(R (R Z5654 u38 38) u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2668 u36 36),(R Z6283 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z349,Z3668,(R Z7194 u82 82),Z349⟩,⟨(R u20 Z1188 20),(R (R (R Z4975 u76 76) u90 90) u112 112),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2104,(R (R (R Z5812 u38 38) u102 102) u112 112),Z2104,Z2104⟩,⟨(R (R Z2908 u88 88) u116 116),Z6470,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z531 15),Z3866,Z7331,(R u15 Z531 15)⟩,⟨Z1392,Z5127,Z1392,Z1392⟩,⟨(R Z2236 u108 108),Z6016,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3088 44),Z6631,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z723,Z4458,(R Z7553 u88 88),Z723⟩,⟨(R u86 Z1534 86),(R Z5490 u112 112),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6156,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3241 63),Z6778,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3266 63),Z6828,(R u65 Z22 65)⟩,⟨(R u79 Z751 79),(R (R (R Z4606 u38 38) u102 102) u112 112),(R Z7615 u116 116),(R u79 Z751 79)⟩,⟨Z1630,(R (R (R Z5533 u38 38) u90 90) u102 102),Z1630,Z1630⟩,⟨(R u49 Z2520 49),(R Z6184 u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3538,Z7100,(R u65 Z221 65)⟩,⟨(R u20 Z995 20),(R (R Z4869 u38 38) u102 102),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1918 u102 102),(R (R Z5718 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6353 u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z401,Z3730,(R (R Z7224 u82 82) u116 116),Z401⟩,⟨(R Z1283 u90 90),(R Z5011 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2136,Z5851,Z2136,Z2136⟩,⟨(R u113 Z2956 113),Z6532,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4034 u112 112),(R Z7420 u116 116),(R u79 Z645 79)⟩,⟨Z1413,(R (R Z5163 u38 38) u102 102),Z1413,Z1413⟩,⟨Z2295,Z6056,Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R Z6703 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3317,(R Z6904 u82 82),(R u1 Z39 1)⟩,⟨(R u15 Z768 15),Z4721,Z7696,(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5566 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),(R Z6211 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3595,(R Z7149 u116 116),(R (R Z271 u22 22) u38 38)⟩,⟨Z1075,(R Z4900 u112 112),Z1075,Z1075⟩,⟨Z2010,(R Z5747 u112 112),Z2010,Z2010⟩,⟨(R u63 Z2826 63),(R Z6380 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3767,(R Z7255 u82 82),(R u65 Z446 65)⟩,⟨Z1301,(R Z5042 u76 76),Z1301,Z1301⟩,⟨(R u44 Z2152 44),Z5890,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3002,Z6563,Z3002,Z3002⟩⟩,⟨⟨Z689,(R Z4118 u76 76),(R Z7508 u88 88),Z689⟩,⟨Z1479,(R Z5188 u112 112),Z1479,Z1479⟩,⟨Z2342,(R Z6102 u82 82),Z2342,Z2342⟩,⟨Z3203,Z6736,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3395,(R (R Z6956 u88 88) u116 116),(R u1 Z91 1)⟩,⟨Z934,Z4761,Z7829,Z934⟩,⟨(R Z1788 u36 36),Z5606,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2597 49),Z6242,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3639,(R Z7178 u82 82),(R u15 Z315 15)⟩,⟨Z1151,(R Z4959 u76 76),Z1151,Z1151⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5800 u38 38) u102 102),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2871,Z6428,Z2871,Z2871⟩⟩,⟨⟨Z485,Z3830,(R Z7308 u88 88),Z485⟩,⟨Z1364,(R (R Z5093 u38 38) u102 102),Z1364,Z1364⟩,⟨(R Z2184 u108 108),Z5982,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3050 127),Z6599,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z711,(R Z4394 u90 90),(R Z7530 u88 88),Z711⟩,⟨Z1506,(R Z5460 u112 112),Z1506,Z1506⟩,⟨(R Z2369 u38 38),Z6131,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3225,(R Z6760 u82 82),Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z141,Z3464,(R Z7065 u116 116),Z141⟩,⟨(R u20 Z975 20),(R (R Z4822 u90 90) u112 112),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z5659 u112 112),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u49 Z2706 49),Z6292,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z365,Z3686,(R (R Z7204 u82 82) u88 88),Z365⟩,⟨Z1192,(R Z4980 u76 76),Z1192,Z1192⟩,⟨Z2109,(R (R Z5816 u38 38) u102 102),Z2109,Z2109⟩,⟨Z2912,Z6488,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z556 79),Z3875,(R Z7350 u116 116),(R u79 Z556 79)⟩,⟨(R u20 Z1396 20),Z5135,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2241,Z6023,Z2241,Z2241⟩,⟨Z3110,(R Z6643 u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z730 15),(R Z4498 u112 112),(R Z7562 u88 88),(R u15 Z730 15)⟩,⟨(R u86 Z1541 86),Z5497,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6162,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),(R Z6796 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3255 127),(R Z6802 u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z739 15),Z4530,Z7567,(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5510 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6169 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R Z163 u36 36),Z3493,(R Z7084 u88 88),(R Z163 u36 36)⟩,⟨(R u20 Z980 20),Z4831,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1871,(R (R (R Z5676 u38 38) u102 102) u112 112),Z1871,Z1871⟩,⟨(R u113 Z2732 113),Z6312,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z377,Z3694,(R (R Z7209 u82 82) u88 88),Z377⟩,⟨Z1235,(R Z4991 u76 76),Z1235,Z1235⟩,⟨Z2116,(R Z5828 u112 112),Z2116,Z2116⟩,⟨(R u49 Z2929 49),Z6499,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u44 Z578 44),Z3882,(R Z7392 u116 116),(R u44 Z578 44)⟩,⟨Z1401,Z5142,Z1401,Z1401⟩,⟨(R u44 Z2249 44),Z6032,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R (R Z3122 u108 108) u116 116),Z6660,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3271 63),Z6865,(R u65 Z27 65)⟩,⟨(R u79 Z757 79),(R Z4634 u112 112),(R Z7631 u116 116),(R u79 Z757 79)⟩,⟨(R Z1653 u88 88),(R (R (R Z5551 u38 38) u90 90) u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2529 113),(R Z6194 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3563,Z7111,(R u65 Z233 65)⟩,⟨(R Z1046 u22 22),(R (R Z4874 u38 38) u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1977,(R (R Z5723 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u86 Z2788 86),(R Z6359 u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z406,Z3746,(R (R Z7235 u82 82) u116 116),Z406⟩,⟨Z1290,(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),Z1290,Z1290⟩,⟨Z2141,(R Z5858 u112 112),Z2141,Z2141⟩,⟨Z2977,Z6540,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4085 u38 38) u76 76) u102 102),(R Z7494 u88 88),(R u79 Z657 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5174 u112 112),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2319,Z6067,Z2319,Z2319⟩,⟨Z3175,Z6713,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3324,(R Z6916 u82 82),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4740 u76 76),(R Z7745 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5572 u90 90),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2547 49),(R (R Z6223 u82 82) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3614,Z7159,(R u86 Z281 86)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4910 u76 76),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2024,Z5752,Z2024,Z2024⟩,⟨(R u127 Z2846 127),(R Z6399 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z455,Z3794,(R (R Z7275 u82 82) u116 116),Z455⟩,⟨Z1306,(R (R Z5047 u76 76) u112 112),Z1306,Z1306⟩,⟨Z2167,Z5922,Z2167,Z2167⟩,⟨(R Z3013 u90 90),Z6572,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z696,(R (R Z4154 u38 38) u102 102),(R Z7514 u88 88),Z696⟩,⟨Z1491,(R Z5420 u90 90),Z1491,Z1491⟩,⟨Z2348,Z6108,Z2348,Z2348⟩,⟨Z3212,Z6747,Z3212,Z3212⟩⟩⟩,⟨⟨⟨Z113,Z3417,(R (R Z7039 u82 82) u88 88),Z113⟩,⟨Z961,(R (R Z4804 u38 38) u102 102),Z961,Z961⟩,⟨(R u100 Z1798 100),(R (R Z5622 u38 38) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2634 113),Z6256,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3647,(R Z7184 u82 82),(R u79 Z334 79)⟩,⟨Z1168,(R (R Z4966 u76 76) u90 90),Z1168,Z1168⟩,⟨(R u100 Z2075 100),(R (R Z5805 u38 38) u102 102),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2883,Z6444,Z2883,Z2883⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3847,(R Z7314 u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨Z1375,(R Z5108 u90 90),Z1375,Z1375⟩,⟨Z2189,Z5996,Z2189,Z2189⟩,⟨(R u127 Z3062 127),Z6615,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z716,(R Z4418 u90 90),(R (R Z7543 u88 88) u116 116),Z716⟩,⟨Z1516,(R (R Z5475 u38 38) u102 102),Z1516,Z1516⟩,⟨Z2380,Z6140,Z2380,Z2380⟩,⟨(R u63 Z3232 63),Z6766,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3259 127),Z6807,(R u1 Z9 1)⟩,⟨(R u79 Z744 79),Z4550,Z7577,(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5518 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2509 49),(R Z6174 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z194,Z3510,(R Z7089 u88 88),Z194⟩,⟨(R u20 Z984 20),(R (R Z4850 u38 38) u102 102),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z1893 u38 38),Z5692,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2743 113),Z6328,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z383,Z3703,(R (R Z7214 u82 82) u88 88),Z383⟩,⟨Z1259,(R Z5001 u76 76),Z1259,Z1259⟩,⟨Z2125,Z5840,Z2125,Z2125⟩,⟨(R u113 Z2940 113),Z6512,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z586,Z3978,(R Z7400 u88 88),Z586⟩,⟨Z1406,Z5147,Z1406,Z1406⟩,⟨(R u44 Z2258 44),Z6040,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3128 63),Z6668,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3291 127),(R Z6881 u116 116),(R u65 Z31 65)⟩,⟨(R u15 Z761 15),Z4662,Z7639,(R u15 Z761 15)⟩,⟨(R Z1657 u88 88),(R (R (R (R Z5555 u38 38) u90 90) u102 102) u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2533 113),(R Z6199 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z244,Z3574,Z7118,Z244⟩,⟨(R u86 Z1053 86),Z4887,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2001,Z5735,Z2001,Z2001⟩,⟨(R u86 Z2797 86),(R Z6364 u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u1 Z421 1),Z3758,(R Z7241 u82 82),(R u1 Z421 1)⟩,⟨Z1294,(R Z5030 u76 76),Z1294,Z1294⟩,⟨Z2145,Z5862,Z2145,Z2145⟩,⟨Z2988,Z6554,Z2988,Z2988⟩⟩,⟨⟨Z669,(R Z4094 u76 76),(R Z7500 u88 88),Z669⟩,⟨Z1452,Z5178,Z1452,Z1452⟩,⟨Z2329,Z6079,Z2329,Z2329⟩,⟨Z3194,Z6721,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3359,(R Z6947 u88 88),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4747 u76 76) u112 112),Z7758,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1753 100),(R (R Z5577 u90 90) u112 112),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2551 49),(R Z6228 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3618,(R Z7170 u116 116),(R u86 Z290 86)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4916 u76 76),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2029,(R (R (R Z5792 u38 38) u102 102) u112 112),Z2029,Z2029⟩,⟨(R u127 Z2852 127),Z6408,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z472,Z3811,(R (R Z7287 u82 82) u116 116),Z472⟩,⟨Z1310,(R (R Z5051 u76 76) u112 112),Z1310,Z1310⟩,⟨Z2171,Z5960,Z2171,Z2171⟩,⟨(R Z3017 u90 90),Z6587,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z704,Z4178,(R Z7520 u88 88),Z704⟩,⟨Z1496,(R Z5428 u90 90),Z1496,Z1496⟩,⟨Z2354,Z6119,Z2354,Z2354⟩,⟨Z3217,(R Z6751 u82 82),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3451,(R Z7043 u82 82),(R u65 Z118 65)⟩,⟨(R Z966 u84 84),Z4810,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1808,Z5640,Z1808,Z1808⟩,⟨(R u20 Z2654 20),Z6270,(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨(R u79 Z343 79),Z3663,(R (R Z7188 u82 82) u88 88),(R u79 Z343 79)⟩,⟨(R Z1180 u88 88),(R (R Z4972 u76 76) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2089,(R (R Z5809 u38 38) u102 102),Z2089,Z2089⟩,⟨Z2899,Z6458,Z2899,Z2899⟩⟩,⟨⟨Z512,Z3860,(R Z7319 u88 88),Z512⟩,⟨Z1388,(R Z5114 u90 90),Z1388,Z1388⟩,⟨Z2215,Z6007,Z2215,Z2215⟩,⟨(R u44 Z3079 44),Z6623,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z720,Z4442,(R (R Z7549 u88 88) u116 116),Z720⟩,⟨(R u86 Z1528 86),(R (R Z5479 u38 38) u102 102),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6148,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3237 63),Z6772,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3263 127),Z6818,(R u65 Z19 65)⟩,⟨(R u79 Z748 79),(R (R Z4600 u38 38) u102 102),Z7587,(R u79 Z748 79)⟩,⟨Z1606,(R (R Z5528 u90 90) u112 112),Z1606,Z1606⟩,⟨(R u49 Z2515 49),(R (R Z6179 u82 82) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3524,(R Z7094 u88 88),(R u1 Z201 1)⟩,⟨(R u20 Z988 20),Z4857,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1911,(R Z5704 u112 112),Z1911,Z1911⟩,⟨(R Z2774 u38 38),Z6343,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z394,Z3726,(R Z7219 u82 82),Z394⟩,⟨Z1277,(R (R Z5008 u76 76) u112 112),Z1277,Z1277⟩,⟨Z2133,(R Z5847 u112 112),Z2133,Z2133⟩,⟨(R u113 Z2952 113),(R Z6523 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z630 15),Z4006,(R (R Z7408 u88 88) u116 116),(R u15 Z630 15)⟩,⟨Z1410,(R (R Z5160 u38 38) u102 102),Z1410,Z1410⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6050,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3152 127),Z6695,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3297 127),Z6894,(R u1 Z36 1)⟩,⟨(R u15 Z765 15),Z4698,(R Z7670 u116 116),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5559 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),(R Z6207 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3589,Z7131,(R Z268 u22 22)⟩,⟨Z1063,Z4893,Z1063,Z1063⟩,⟨Z2006,Z5740,Z2006,Z2006⟩,⟨(R u63 Z2811 63),(R Z6374 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3763,(R Z7249 u82 82),(R u65 Z437 65)⟩,⟨Z1298,(R Z5037 u76 76),Z1298,Z1298⟩,⟨(R u44 Z2149 44),(R Z5870 u112 112),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2992,(R Z6559 u116 116),Z2992,Z2992⟩⟩,⟨⟨Z683,(R (R Z4106 u76 76) u112 112),(R Z7504 u88 88),Z683⟩,⟨Z1470,Z5185,Z1470,Z1470⟩,⟨Z2339,(R Z6092 u116 116),Z2339,Z2339⟩,⟨Z3199,Z6732,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3380,(R Z6952 u88 88),(R Z87 u82 82)⟩,⟨Z917,(R Z4754 u90 90),Z7819,Z917⟩,⟨Z1783,(R Z5585 u90 90),Z1783,Z1783⟩,⟨(R (R Z2593 u82 82) u116 116),Z6236,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩⟩,⟨⟨(R u15 Z305 15),Z3633,(R Z7175 u82 82),(R u15 Z305 15)⟩,⟨Z1132,(R (R Z4952 u76 76) u90 90),Z1132,Z1132⟩,⟨Z2040,(R (R Z5797 u38 38) u102 102),Z2040,Z2040⟩,⟨Z2862,Z6416,Z2862,Z2862⟩⟩,⟨⟨Z482,Z3817,(R Z7293 u88 88),Z482⟩,⟨Z1355,(R Z5055 u76 76),Z1355,Z1355⟩,⟨Z2181,(R Z5975 u88 88),Z2181,Z2181⟩,⟨(R u63 Z3037 63),(R Z6592 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z708,(R Z4374 u90 90),(R Z7525 u88 88),Z708⟩,⟨Z1501,(R (R Z5455 u38 38) u102 102),Z1501,Z1501⟩,⟨Z2361,Z6124,Z2361,Z2361⟩,⟨Z3222,(R Z6756 u82 82),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3458,(R (R Z7050 u82 82) u116 116),(R u65 Z129 65)⟩,⟨(R u20 Z972 20),(R (R (R Z4817 u38 38) u90 90) u102 102),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u100 Z1851 100),Z5656,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2700,(R Z6284 u116 116),Z2700,Z2700⟩⟩,⟨⟨Z353,Z3670,(R (R Z7199 u82 82) u116 116),Z353⟩,⟨(R u20 Z1189 20),(R (R Z4976 u76 76) u90 90),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2105,(R (R (R Z5813 u38 38) u102 102) u112 112),Z2105,Z2105⟩,⟨(R Z2909 u88 88),Z6472,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u79 Z550 79),Z3868,Z7332,(R u79 Z550 79)⟩,⟨Z1393,(R (R Z5129 u38 38) u102 102),Z1393,Z1393⟩,⟨(R Z2237 u108 108),(R Z6018 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3091 44),Z6632,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z726 15),Z4466,(R (R Z7554 u88 88) u116 116),(R u15 Z726 15)⟩,⟨(R u86 Z1535 86),Z5491,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2399 u102 102),(R Z6158 u116 116),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3247 63),(R Z6793 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3267 63),Z6835,(R u65 Z23 65)⟩,⟨(R u79 Z752 79),(R (R (R Z4608 u38 38) u102 102) u112 112),Z7617,(R u79 Z752 79)⟩,⟨Z1631,(R Z5535 u90 90),Z1631,Z1631⟩,⟨(R u49 Z2524 49),(R Z6186 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3542,(R Z7104 u116 116),(R u65 Z225 65)⟩,⟨Z1023,(R (R Z4870 u38 38) u102 102),Z1023,Z1023⟩,⟨(R Z1919 u102 102),(R (R Z5719 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6354 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R Z402 u88 88),Z3733,(R Z7226 u82 82),(R Z402 u88 88)⟩,⟨(R Z1285 u90 90),(R (R (R Z5021 u38 38) u76 76) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2137 44),Z5852,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2958 113),Z6535,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z646 79),Z4038,(R Z7489 u88 88),(R u79 Z646 79)⟩,⟨(R u20 Z1414 20),(R (R Z5164 u38 38) u102 102),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2300,Z6060,Z2300,Z2300⟩,⟨(R u127 Z3163 127),(R Z6704 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3318,(R Z6905 u82 82),(R u1 Z40 1)⟩,⟨(R u79 Z786 79),(R Z4733 u76 76),Z7717,(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5567 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),(R Z6212 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3596,Z7154,(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 Z1110 86),Z4901,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2015,(R Z5748 u112 112),Z2015,Z2015⟩,⟨(R u127 Z2834 127),(R Z6388 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3771,(R Z7256 u82 82),(R u65 Z447 65)⟩,⟨Z1302,(R (R Z5043 u76 76) u112 112),Z1302,Z1302⟩,⟨Z2153,Z5894,Z2153,Z2153⟩,⟨Z3003,Z6566,Z3003,Z3003⟩⟩,⟨⟨Z690,(R Z4134 u90 90),(R (R Z7509 u88 88) u116 116),Z690⟩,⟨Z1480,(R Z5189 u112 112),Z1480,Z1480⟩,⟨Z2343,(R Z6103 u82 82),Z2343,Z2343⟩,⟨Z3208,Z6737,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3397,(R Z6958 u88 88),(R u1 Z92 1)⟩,⟨Z935,Z4762,(R Z7852 u116 116),Z935⟩,⟨(R Z1789 u36 36),Z5607,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2598 49),Z6244,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3641,(R Z7179 u82 82),(R u15 Z318 15)⟩,⟨Z1153,(R Z4960 u76 76),Z1153,Z1153⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5801 u38 38) u102 102),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2872,Z6436,Z2872,Z2872⟩⟩,⟨⟨Z492,Z3831,(R Z7309 u88 88),Z492⟩,⟨Z1366,(R Z5102 u90 90),Z1366,Z1366⟩,⟨(R Z2185 u108 108),Z5987,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3051 127),Z6600,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z712,(R Z4398 u90 90),(R Z7532 u88 88),Z712⟩,⟨Z1507,Z5461,Z1507,Z1507⟩,⟨(R Z2370 u38 38),Z6132,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3226,(R (R Z6761 u82 82) u116 116),Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z146,Z3465,(R Z7068 u88 88),Z146⟩,⟨(R u20 Z976 20),(R Z4823 u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5660,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u49 Z2707 49),Z6298,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z366,Z3688,(R (R Z7205 u82 82) u88 88),Z366⟩,⟨(R u20 Z1199 20),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2110,(R Z5819 u112 112),Z2110,Z2110⟩,⟨(R u49 Z2920 49),Z6490,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3876,(R Z7359 u116 116),(R u79 Z557 79)⟩,⟨Z1397,Z5136,Z1397,Z1397⟩,⟨(R u44 Z2243 44),Z6027,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6644 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z731 15),Z4502,(R Z7563 u88 88),(R u15 Z731 15)⟩,⟨Z1542,(R Z5503 u112 112),Z1542,Z1542⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6163,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),(R Z6797 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3256 127),(R (R Z6803 u88 88) u116 116),(R u1 Z6 1)⟩,⟨(R u15 Z741 15),(R Z4538 u112 112),Z7571,(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5512 u38 38) u90 90) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6170 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u100 Z174 100),Z3495,(R Z7085 u88 88),(R u100 Z174 100)⟩,⟨(R u20 Z981 20),Z4836,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1885,(R (R Z5677 u38 38) u102 102),Z1885,Z1885⟩,⟨(R u113 Z2733 113),Z6316,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z378,Z3697,(R (R Z7211 u82 82) u88 88),Z378⟩,⟨Z1236,(R (R (R Z4993 u38 38) u76 76) u102 102),Z1236,Z1236⟩,⟨Z2119,(R Z5833 u112 112),Z2119,Z2119⟩,⟨(R u49 Z2930 49),Z6500,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u44 Z580 44),Z3884,(R Z7395 u116 116),(R u44 Z580 44)⟩,⟨(R u20 Z1402 20),Z5143,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u44 Z2252 44),(R Z6034 u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6662 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3272 63),(R Z6866 u116 116),(R u65 Z28 65)⟩,⟨Z758,Z4638,Z7634,Z758⟩,⟨(R Z1654 u88 88),(R (R (R Z5552 u38 38) u90 90) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2530 113),(R Z6195 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3564,(R Z7115 u116 116),(R u65 Z237 65)⟩,⟨(R Z1048 u22 22),(R (R Z4875 u38 38) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1978,(R (R Z5724 u38 38) u102 102),Z1978,Z1978⟩,⟨Z2790,(R Z6360 u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u1 Z408 1),Z3747,(R Z7236 u82 82),(R u1 Z408 1)⟩,⟨Z1291,(R (R (R Z5026 u38 38) u76 76) u102 102),Z1291,Z1291⟩,⟨Z2142,(R Z5859 u112 112),Z2142,Z2142⟩,⟨Z2978,Z6543,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4086 u38 38) u76 76) u102 102),(R Z7497 u88 88),(R u79 Z658 79)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5175,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2326,Z6068,Z2326,Z2326⟩,⟨Z3177,(R Z6714 u82 82),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3326,(R Z6918 u88 88),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4742 u38 38) u76 76) u102 102),(R Z7751 u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1736 u36 36),(R (R Z5573 u90 90) u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2548 49),(R (R Z6224 u82 82) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z284,Z3615,Z7162,Z284⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R (R Z4912 u38 38) u76 76) u102 102),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2025,(R (R Z5789 u38 38) u102 102),Z2025,Z2025⟩,⟨(R u127 Z2847 127),(R Z6400 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z459,Z3795,(R Z7276 u82 82),Z459⟩,⟨Z1307,(R Z5048 u76 76),Z1307,Z1307⟩,⟨Z2168,(R Z5942 u116 116),Z2168,Z2168⟩,⟨(R Z3014 u90 90),Z6575,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z697,Z4166,(R Z7515 u88 88),Z697⟩,⟨Z1492,(R (R (R Z5422 u38 38) u90 90) u102 102),Z1492,Z1492⟩,⟨Z2349,Z6110,Z2349,Z2349⟩,⟨Z3214,(R Z6748 u82 82),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3418,(R Z7040 u82 82),(R u65 Z115 65)⟩,⟨Z963,Z4805,Z963,Z963⟩,⟨(R u100 Z1799 100),(R (R Z5623 u38 38) u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2635 113),Z6260,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3649,(R (R Z7185 u82 82) u116 116),(R u79 Z335 79)⟩,⟨(R Z1176 u88 88),(R (R Z4967 u76 76) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z5806 u38 38) u102 102),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2884,Z6448,Z2884,Z2884⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3848,(R Z7316 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1376,(R Z5110 u90 90),Z1376,Z1376⟩,⟨(R u44 Z2191 44),Z5999,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3063 127),Z6616,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z717,Z4426,(R Z7545 u88 88),Z717⟩,⟨Z1519,(R (R Z5476 u38 38) u102 102),Z1519,Z1519⟩,⟨Z2381,Z6143,Z2381,Z2381⟩,⟨(R u63 Z3233 63),Z6767,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u127 Z3260 127),Z6811,(R u1 Z10 1)⟩,⟨(R u79 Z745 79),(R (R Z4593 u38 38) u102 102),Z7581,(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5519 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2510 49),(R Z6176 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3517,(R Z7091 u88 88),(R u1 Z195 1)⟩,⟨(R u20 Z985 20),Z4852,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z1894 u38 38),(R Z5694 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2744 113),Z6336,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z386,Z3706,(R Z7215 u82 82),Z386⟩,⟨Z1260,(R (R (R Z5003 u38 38) u76 76) u102 102),Z1260,Z1260⟩,⟨Z2128,(R Z5843 u112 112),Z2128,Z2128⟩,⟨(R u113 Z2943 113),Z6518,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z618,(R Z3994 u90 90),(R Z7401 u88 88),Z618⟩,⟨Z1407,(R (R Z5157 u38 38) u102 102),Z1407,Z1407⟩,⟨(R u44 Z2261 44),Z6042,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3136 63),Z6672,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3292 127),(R Z6882 u116 116),(R u65 Z32 65)⟩,⟨(R u15 Z762 15),(R Z4678 u112 112),(R Z7640 u116 116),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5556 u38 38) u90 90) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2534 113),(R Z6200 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z247,Z3575,Z7121,Z247⟩,⟨(R u86 Z1057 86),Z4888,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2002,Z5736,Z2002,Z2002⟩,⟨(R Z2800 u102 102),(R Z6367 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u1 Z424 1),Z3759,(R Z7244 u82 82),(R u1 Z424 1)⟩,⟨Z1295,(R (R Z5032 u76 76) u112 112),Z1295,Z1295⟩,⟨Z2146,(R Z5863 u112 112),Z2146,Z2146⟩,⟨Z2989,Z6555,Z2989,Z2989⟩⟩,⟨⟨Z671,(R Z4098 u76 76),(R Z7501 u88 88),Z671⟩,⟨Z1464,(R Z5179 u112 112),Z1464,Z1464⟩,⟨Z2330,Z6080,Z2330,Z2330⟩,⟨Z3195,Z6727,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3372,(R Z6948 u88 88),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4748 u76 76),Z7765,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1754 100),(R Z5580 u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2572 113),(R Z6230 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3619,(R Z7171 u116 116),(R Z295 u102 102)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R Z4917 u76 76) u112 112),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2030,(R (R Z5793 u38 38) u102 102),Z2030,Z2030⟩,⟨Z2855,Z6410,Z2855,Z2855⟩⟩,⟨⟨Z475,Z3813,(R Z7289 u82 82),Z475⟩,⟨Z1311,(R (R Z5052 u76 76) u112 112),Z1311,Z1311⟩,⟨Z2172,(R Z5963 u82 82),Z2172,Z2172⟩,⟨Z3018,Z6588,Z3018,Z3018⟩⟩,⟨⟨Z705,Z4186,(R Z7521 u88 88),Z705⟩,⟨Z1497,(R Z5430 u90 90),Z1497,Z1497⟩,⟨Z2355,Z6120,Z2355,Z2355⟩,⟨Z3218,(R Z6752 u82 82),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3452,(R Z7045 u82 82),(R u65 Z126 65)⟩,⟨(R Z967 u84 84),(R Z4813 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1817,(R Z5647 u112 112),Z1817,Z1817⟩,⟨(R u20 Z2656 20),Z6272,(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨(R u79 Z344 79),Z3665,(R Z7191 u82 82),(R u79 Z344 79)⟩,⟨Z1181,(R (R Z4973 u76 76) u90 90),Z1181,Z1181⟩,⟨Z2095,(R (R Z5810 u38 38) u102 102),Z2095,Z2095⟩,⟨(R Z2906 u116 116),Z6460,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u15 Z518 15),Z3861,Z7321,(R u15 Z518 15)⟩,⟨Z1389,(R (R Z5118 u38 38) u102 102),Z1389,Z1389⟩,⟨Z2229,Z6008,Z2229,Z2229⟩,⟨(R u44 Z3085 44),Z6624,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z721,Z4450,(R Z7550 u88 88),Z721⟩,⟨Z1529,(R (R Z5480 u38 38) u102 102),Z1529,Z1529⟩,⟨(R (R Z2396 u102 102) u112 112),Z6154,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3238 63),Z6775,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3264,Z6822,(R u65 Z20 65)⟩,⟨(R u79 Z749 79),(R (R Z4602 u38 38) u102 102),Z7596,(R u79 Z749 79)⟩,⟨Z1627,(R Z5529 u90 90),Z1627,Z1627⟩,⟨(R u49 Z2518 49),(R (R Z6180 u82 82) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3525,Z7096,(R u1 Z211 1)⟩,⟨(R u20 Z989 20),Z4858,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1912,Z5707,Z1912,Z1912⟩,⟨(R Z2775 u22 22),Z6348,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z397,Z3727,(R Z7220 u82 82),Z397⟩,⟨Z1280,(R Z5009 u76 76),Z1280,Z1280⟩,⟨Z2134,(R Z5848 u112 112),Z2134,Z2134⟩,⟨(R u113 Z2953 113),(R Z6524 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4014 u38 38) u102 102),(R Z7410 u88 88),(R u15 Z632 15)⟩,⟨(R u20 Z1411 20),(R (R (R Z5161 u38 38) u102 102) u112 112),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6051,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u127 Z3153 127),Z6696,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3299 127),(R Z6901 u82 82),(R u1 Z37 1)⟩,⟨(R u15 Z766 15),(R Z4710 u112 112),Z7671,(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5562 u90 90) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),(R Z6208 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3591,Z7133,(R Z269 u38 38)⟩,⟨Z1065,(R Z4898 u112 112),Z1065,Z1065⟩,⟨Z2007,Z5742,Z2007,Z2007⟩,⟨(R u63 Z2814 63),(R Z6375 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3764,(R Z7250 u82 82),(R u65 Z440 65)⟩,⟨Z1299,(R (R Z5038 u76 76) u112 112),Z1299,Z1299⟩,⟨(R u44 Z2150 44),(R Z5871 u112 112),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2994,(R Z6560 u116 116),Z2994,Z2994⟩⟩,⟨⟨Z684,(R Z4110 u76 76),(R Z7505 u88 88),Z684⟩,⟨Z1471,Z5186,Z1471,Z1471⟩,⟨Z2340,Z6095,Z2340,Z2340⟩,⟨Z3200,(R Z6734 u88 88),Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z88,Z3392,(R Z6953 u88 88),Z88⟩,⟨(R u20 Z922 20),Z4756,Z7822,(R u20 Z922 20)⟩,⟨(R Z1786 u36 36),(R (R Z5599 u38 38) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2594,(R Z6238 u88 88),Z2594,Z2594⟩⟩,⟨⟨(R u15 Z308 15),Z3635,(R Z7176 u82 82),(R u15 Z308 15)⟩,⟨Z1141,(R Z4955 u76 76),Z1141,Z1141⟩,⟨Z2050,(R (R (R Z5798 u38 38) u102 102) u112 112),Z2050,Z2050⟩,⟨Z2866,Z6420,Z2866,Z2866⟩⟩,⟨⟨Z483,Z3823,(R Z7304 u116 116),Z483⟩,⟨Z1356,(R Z5056 u76 76),Z1356,Z1356⟩,⟨Z2182,(R Z5976 u88 88),Z2182,Z2182⟩,⟨(R u127 Z3045 127),Z6595,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z709,(R Z4378 u90 90),(R Z7527 u88 88),Z709⟩,⟨Z1503,Z5457,Z1503,Z1503⟩,⟨Z2364,Z6128,Z2364,Z2364⟩,⟨Z3223,(R Z6757 u82 82),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3460,(R Z7052 u82 82),(R u65 Z130 65)⟩,⟨(R u20 Z973 20),(R Z4819 u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u100 Z1857 100),Z5657,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2701 49),Z6288,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z354,Z3680,(R (R Z7202 u82 82) u88 88),Z354⟩,⟨Z1190,(R (R Z4977 u76 76) u90 90),Z1190,Z1190⟩,⟨Z2107,(R (R Z5814 u38 38) u102 102),Z2107,Z2107⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6482 u116 116),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z551 79),Z3873,Z7336,(R u79 Z551 79)⟩,⟨Z1394,Z5131,Z1394,Z1394⟩,⟨(R Z2238 u108 108),(R Z6019 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3093,Z6639,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z727 15),Z4470,(R Z7556 u88 88),(R u15 Z727 15)⟩,⟨Z1536,Z5492,Z1536,Z1536⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6159 u116 116),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3248 127),(R Z6794 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3268 63),(R Z6836 u116 116),(R u65 Z24 65)⟩,⟨(R u79 Z753 79),(R (R Z4610 u38 38) u102 102),(R Z7627 u116 116),(R u79 Z753 79)⟩,⟨Z1644,(R (R Z5538 u90 90) u112 112),Z1644,Z1644⟩,⟨(R u113 Z2525 113),(R Z6188 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3553,Z7106,(R u65 Z226 65)⟩,⟨Z1037,(R (R Z4871 u38 38) u102 102),Z1037,Z1037⟩,⟨(R Z1920 u102 102),(R (R Z5720 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6355 u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R Z403 u88 88),Z3735,(R Z7227 u82 82),(R Z403 u88 88)⟩,⟨(R Z1286 u90 90),(R (R (R Z5022 u38 38) u76 76) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2138 44),(R Z5853 u112 112),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2961,Z6536,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4066 u76 76) u90 90),(R Z7490 u88 88),(R u79 Z647 79)⟩,⟨Z1427,(R Z5168 u112 112),Z1427,Z1427⟩,⟨Z2303,Z6062,Z2303,Z2303⟩,⟨(R u127 Z3164 127),(R Z6707 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3319,(R Z6906 u82 82),(R u1 Z41 1)⟩,⟨(R u79 Z787 79),(R Z4736 u76 76),(R Z7727 u116 116),(R u79 Z787 79)⟩,⟨Z1712,(R (R Z5568 u90 90) u112 112),Z1712,Z1712⟩,⟨(R u49 Z2544 49),(R Z6219 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3598,(R Z7155 u116 116),(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 Z1111 86),Z4903,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2016,(R Z5749 u112 112),Z2016,Z2016⟩,⟨(R u127 Z2837 127),(R (R Z6391 u88 88) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3773,(R (R Z7269 u82 82) u116 116),(R u65 Z449 65)⟩,⟨Z1303,(R Z5044 u76 76),Z1303,Z1303⟩,⟨Z2154,(R Z5898 u88 88),Z2154,Z2154⟩,⟨Z3005,Z6567,Z3005,Z3005⟩⟩,⟨⟨Z691,Z4138,(R Z7510 u88 88),Z691⟩,⟨Z1482,Z5192,Z1482,Z1482⟩,⟨Z2344,(R Z6104 u82 82),Z2344,Z2344⟩,⟨Z3209,Z6738,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3399,Z6971,(R u1 Z101 1)⟩,⟨Z937,(R Z4764 u112 112),Z937,Z937⟩,⟨Z1791,(R (R Z5618 u38 38) u102 102),Z1791,Z1791⟩,⟨(R u49 Z2610 49),Z6246,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3642,(R Z7180 u82 82),(R u15 Z320 15)⟩,⟨Z1154,(R (R Z4962 u76 76) u112 112),Z1154,Z1154⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5802 u38 38) u102 102),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2875,(R Z6438 u116 116),Z2875,Z2875⟩⟩,⟨⟨Z503,Z3832,(R Z7310 u88 88),Z503⟩,⟨Z1369,(R Z5103 u90 90),Z1369,Z1369⟩,⟨(R Z2186 u108 108),Z5991,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3056 127),Z6603,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z713,(R Z4402 u90 90),(R (R Z7536 u88 88) u116 116),Z713⟩,⟨Z1510,Z5463,Z1510,Z1510⟩,⟨Z2371,Z6135,Z2371,Z2371⟩,⟨Z3227,(R Z6762 u82 82),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3467,(R Z7079 u116 116),(R u20 Z147 20)⟩,⟨(R u20 Z977 20),(R Z4825 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5662,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u49 Z2719 49),Z6300,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z369,Z3689,(R (R Z7206 u82 82) u88 88),Z369⟩,⟨(R u20 Z1200 20),(R Z4984 u76 76),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2112,Z5823,Z2112,Z2112⟩,⟨(R u49 Z2921 49),Z6492,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z562 u76 76),Z3879,(R Z7374 u116 116),(R Z562 u76 76)⟩,⟨Z1398,Z5137,Z1398,Z1398⟩,⟨(R u44 Z2245 44),Z6028,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3119 u116 116),Z6647,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z732 15),Z4510,(R (R Z7564 u88 88) u116 116),(R u15 Z732 15)⟩,⟨(R u86 Z1546 86),(R Z5504 u112 112),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6164,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),(R Z6798 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38932 ok38932)
