import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s33196 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 8707745983091911983112) (lf 57349)) (node (lf 1368103) (lf 14228414548) (lf 7748542346939895201862) (lf 1368103)) (node (lf 15906463941) (lf 11677368366) (lf 15906463941) (lf 15906463941)) (node (lf 16175145189) (lf 1004400584847409194) (lf 16175145189) (lf 16175145189))) (node (node (lf 2885902347) (lf 3342673) (lf 7674755343157132083220) (lf 2885902347)) (node (lf 1071961176664260774) (lf 8855220860888101011472) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605361344659) (lf 8855301946572114755638) (lf 133605361344659) (lf 133605361344659)) (node (lf 7584194641) (lf 936849883938816056) (lf 7584194641) (lf 7584194641))) (node (node (lf 14161207443) (lf 89619861536784) (lf 7674728333653995716650) (lf 14161207443)) (node (lf 35737953558553) (lf 14362001432) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287348761) (lf 8265105231896812109908) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577798329) (lf 1098986074036666436) (lf 16577798329) (lf 16577798329))) (node (node (lf 33537319477269) (lf 837764099630121004) (lf 909828285973217336) (lf 33537319477269)) (node (lf 1135011022429847708) (lf 9298167905236374257692) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 876647) (lf 860288693830090772) (lf 876647) (lf 876647)) (node (lf 2105591) (lf 122609640112210) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597575) (lf 3162419) (lf 9002758786880050085908) (lf 1597575)) (node (lf 15637880969) (lf 1080977173353726030) (lf 936859779342139466) (lf 15637880969)) (node (lf 100949364644899552838074382) (lf 117659421818926) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15772246187) (lf 122606955757610) (lf 15772246187) (lf 15772246187))) (node (node (lf 1417355) (lf 3293529) (lf 8707836061681529323540) (lf 1417355)) (node (lf 1466419) (lf 113259361976336) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 8043735281518988918842) (lf 64327135158293) (lf 64327135158293)) (node (lf 1990771) (lf 1004410481660166204) (lf 1990771) (lf 1990771))) (node (node (lf 83418980840616371454885892) (lf 954852740864573456) (lf 7231952437086679138354) (lf 83418980840616371454885892)) (node (lf 138001394393267) (lf 6420241642551826022428) (lf 138001394393267) (lf 138001394393267)) (node (lf 104576584825608357357961242) (lf 105013293342740) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153055660596461752) (lf 1044957722384859206) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 270363) (lf 864786790463569966) (lf 8707908139066776682552) (lf 270363)) (node (lf 1153027620231151800) (lf 981879282806980652) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 1004417076045676564) (lf 1925283) (lf 1925283)) (node (lf 8658067521) (lf 1062972122102333528) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 6936804515414115024916) (lf 13221568645)) (node (lf 129204361732267) (lf 1080987068958376032) (lf 8707836094666878156880) (lf 129204361732267)) (node (lf 1513271053890756686) (lf 963875879145439284) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 139104396091621) (lf 1004410480989077554) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301723143) (lf 3260771) (lf 7674692302657953431590) (lf 5301723143)) (node (lf 31339638579221) (lf 954848888546885656) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470319253) (lf 9298140903429819285568) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315731) (lf 1044957721713770556) (lf 16846315731) (lf 16846315731))) (node (node (lf 12282159239) (lf 1597464) (lf 8560226096787239862322) (lf 12282159239)) (node (lf 33539064504349) (lf 1134992876326256668) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718556701) (lf 882810539452432392) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889558125) (lf 1044946177043005514) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1564823) (lf 131952334995508) (lf 909830484996472892) (lf 1564823)) (node (lf 11953940565910645915652) (lf 7822284272944942678060) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443580645) (lf 1098959680724262932) (lf 16443580645) (lf 16443580645)) (node (lf 3195139) (lf 1099005860212703327) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208417415) (lf 3293511) (lf 7969840197942238478356) (lf 11208417415)) (node (lf 7315365933) (lf 7822122127965194256400) (lf 9003074085033454960744) (lf 7315365933)) (node (lf 63227757764691) (lf 963886874261880884) (lf 63227757764691) (lf 63227757764691)) (node (lf 16175194319) (lf 1044940128856637490) (lf 16175194319) (lf 16175194319))) (node (node (lf 14026940559) (lf 3228021) (lf 1062940778773053478) (lf 14026940559)) (node (lf 31339772796967) (lf 105557411659800) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215052822) (lf 131956025983066) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443547861) (lf 1004417079266902084) (lf 16443547861) (lf 16443547861))) (node (node (lf 84628054252200188107194376) (lf 864780749122306076) (lf 9002857885863061717048) (lf 84628054252200188107194376)) (node (lf 95509714830349899919687724) (lf 131951865233436) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 53332555800657) (lf 74773166784520) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304224653501) (lf 114355585384528) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10805813393) (lf 13087752250) (lf 1098981670956793916) (lf 10805813393)) (node (lf 963883583311200390) (lf 8043735273822407524396) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638257863) (lf 1004417077253636134) (lf 15638257863) (lf 15638257863)) (node (lf 3375385) (lf 8707628889501600137224) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 90119) (lf 3162407) (lf 8707773004689676255240) (lf 90119)) (node (lf 1324114369164197927) (lf 14631067738) (lf 7748569368537659473990) (lf 1324114369164197927)) (node (lf 1712325) (lf 7084369475098456277038) (lf 1712325) (lf 1712325)) (node (lf 1925227) (lf 1004406082405629994) (lf 1925227) (lf 1925227))) (node (node (lf 1269899) (lf 3277139) (lf 9002920916466635718676) (lf 1269899)) (node (lf 4362461229) (lf 981863889644191760) (lf 4362461229) (lf 4362461229)) (node (lf 8929206032956583854226) (lf 131953610063926) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 132507192107217) (lf 105015709237304) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7748434236364146507923) (lf 774708755769425936) (lf 7674755355251759988778) (lf 7748434236364146507923)) (node (lf 1515703) (lf 16912449560) (lf 1515703) (lf 1515703)) (node (lf 12691792317210438565912) (lf 9298140914424935563348) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16443580633) (lf 909835982755938374) (lf 16443580633) (lf 16443580633))) (node (node (lf 85837127663781805736280084) (lf 13087637548) (lf 7969930289725995352120) (lf 85837127663781805736280084)) (node (lf 516155) (lf 6862972516317008347180) (lf 516155) (lf 516155)) (node (lf 13060808272824844976194) (lf 1004406080929234964) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2056439) (lf 1062964968028889170) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335443) (lf 3359031) (lf 8707628896098669903892) (lf 1335443)) (node (lf 127555698213000) (lf 1008922877850550356) (lf 8707809069770579001418) (lf 127555698213000)) (node (lf 131405532717255) (lf 8043735274921919152174) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727060930605) (lf 1062954526829281322) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11611119761) (lf 3244381) (lf 9003056024455457079316) (lf 11611119761)) (node (lf 11289920813158069854226) (lf 123154966773776) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 64327403610181) (lf 116561118134336) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679219) (lf 909832140706365500) (lf 7852679219) (lf 7852679219))) (node (node (lf 85771907383428) (lf 981891930814890000) (lf 7674692309255023198258) (lf 85771907383428)) (node (lf 138001260044443) (lf 7822194192156302082076) (lf 138001260044443) (lf 138001260044443)) (node (lf 1126021967331868826) (lf 860268901815189512) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8255135803) (lf 1098987173548294214) (lf 8255135803) (lf 8255135803))) (node (node (lf 778267) (lf 981891932828155950) (lf 7969876248729490063420) (lf 778267)) (node (lf 565315) (lf 7084369473998944649260) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 972858889748545556) (lf 1876069) (lf 1876069)) (node (lf 2105597) (lf 127556167467100) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1105927) (lf 3522881) (lf 7674674278363839266836) (lf 1105927)) (node (lf 6862972516324592599178) (lf 774698303697911824) (lf 8707908152260916215888) (lf 6862972516324592599178)) (node (lf 16174948559) (lf 1135012667535654964) (lf 16174948559) (lf 16174948559)) (node (lf 139104396091565) (lf 909832140035276850) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11745239183) (lf 3211625) (lf 7305793449980110340134) (lf 11745239183)) (node (lf 3557187605) (lf 1134992876326060056) (lf 3557187605) (lf 3557187605)) (node (lf 134704470204565) (lf 123159127523406) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 1062972120223285308) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301653) (lf 123158389325848) (lf 9002956961756329164850) (lf 31337759301653)) (node (lf 68723570860061) (lf 102265050841116) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839492372788973043740) (lf 891787499385962504) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68727329366077) (lf 1062960569982378058) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8191210140627507527822) (lf 878304194132918326) (lf 936852082760745020) (lf 8191210140627507527822)) (node (lf 1026937276495052932) (lf 9298023798844391161900) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547845) (lf 1004400584578973734) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 1099008066416705644) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3244363) (lf 9002857866071852417044) (lf 1122313)) (node (lf 15906349229) (lf 774698304234946576) (lf 15906349229) (lf 15906349229)) (node (lf 102157552558725185994768402) (lf 1135023662652096564) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040911055) (lf 1098983324385181746) (lf 16040911055) (lf 16040911055))) (node (node (lf 114909770817673) (lf 3252619) (lf 7674674290458467172394) (lf 114909770817673)) (node (lf 93696104730989123407855638) (lf 123151745187864) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 138554572243056) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 972885284470063172) (lf 7986667575) (lf 7986667575))) (node (node (lf 3959644171) (lf 963859940924637212) (lf 882806688208945208) (lf 3959644171)) (node (lf 139101174472891) (lf 8265069172313467502620) (lf 139101174472891) (lf 139101174472891)) (node (lf 106390194929471084095537184) (lf 1044957718224109576) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1153060609606975676) (lf 1044957723055947856) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 15100813457) (lf 1008913531397734458) (lf 7969903274725300846660) (lf 15100813457)) (node (lf 1663051) (lf 8043744281021662281772) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 972868785353195558) (lf 16577781959) (lf 16577781959)) (node (lf 3375389) (lf 8707691939896383438856) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3326247) (lf 8707836055084459556872) (lf 1106053)) (node (lf 11745419399) (lf 16107462768) (lf 945864779573641286) (lf 11745419399)) (node (lf 1695823) (lf 8855274920576303972398) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 891806191083634730) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476885643) (lf 3408215) (lf 8560226080294565445652) (lf 11476885643)) (node (lf 7583834159) (lf 100065222246416) (lf 7583834159) (lf 7583834159)) (node (lf 48933972369477) (lf 8265105215404137693238) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303419347153) (lf 1044957721445335096) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 46731190542357) (lf 819744752043212816) (lf 8560226092389193351210) (lf 46731190542357)) (node (lf 32439015923739) (lf 1080980466318344216) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101272277) (lf 8855419057754612645974) (lf 15101272277) (lf 15101272277)) (node (lf 17248886969) (lf 1004417079401119814) (lf 17248886969) (lf 17248886969))) (node (node (lf 10537361557) (lf 981879287706239020) (lf 9002947957855609290808) (lf 10537361557)) (node (lf 1564859) (lf 8264925065921484406828) (lf 1564859) (lf 1564859)) (node (lf 1876163) (lf 891817739512496148) (lf 1876163) (lf 1876163)) (node (lf 2023663) (lf 1099000918718709842) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409359877) (lf 3522871) (lf 7231925398996240449556) (lf 1409359877)) (node (lf 32438747504683) (lf 1008923977362178134) (lf 1098989367538188362) (lf 32438747504683)) (node (lf 8781650092566125297806) (lf 12214255668) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788193594314407980) (lf 1098971775352168490) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1286277) (lf 3375457) (lf 6936777503711955402790) (lf 1286277)) (node (lf 133602945163411) (lf 8043735258429244735504) (lf 133602945163411) (lf 133602945163411)) (node (lf 51132995510293) (lf 131954281152576) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255332403) (lf 945860937725395004) (lf 8255332403) (lf 8255332403))) (node (node (lf 954848892909928580) (lf 1080971122617221136) (lf 9002857882564526833714) (lf 954848892909928580)) (node (lf 9224227824150619963546) (lf 95667980976156) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057755) (lf 1004393985495842824) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980598971) (lf 1004417079669555274) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319055) (lf 107214597963828) (lf 9002893916859104002108) (lf 1319055)) (node (lf 1614019) (lf 8264961094718503436332) (lf 1614019) (lf 1614019)) (node (lf 860261) (lf 122605479362580) (lf 860261) (lf 860261)) (node (lf 2105585) (lf 129757338239068) (lf 2105585) (lf 2105585)))) (node (node (node (lf 4764803079) (lf 3227973) (lf 8560117993903508357140) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 9663873040) (lf 9002984000946279481426) (lf 8633913991695749628042)) (node (lf 132505178595473) (lf 14630469684) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980484269) (lf 1004417078058942514) (lf 16980484269) (lf 16980484269))) (node (node (lf 11745222791) (lf 3178861) (lf 9002893904764476096550) (lf 11745222791)) (node (lf 3825639445) (lf 11543085080) (lf 3825639445) (lf 3825639445)) (node (lf 9002984002601856041108) (lf 123159530176596) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13724904574675183108148) (lf 891820491177246788) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 31337759285257) (lf 774708756574732316) (lf 8707908135768241799218) (lf 31337759285257)) (node (lf 35738221912093) (lf 7822284264148849655836) (lf 35738221912093) (lf 35738221912093)) (node (lf 778331) (lf 1004417075240370184) (lf 778331) (lf 778331)) (node (lf 114852675792889672658288700) (lf 1099000918181838922) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4362346525) (lf 954870335600754742) (lf 7969939299124273365052) (lf 4362346525)) (node (lf 56630687883271) (lf 119858310889516) (lf 56630687883271) (lf 56630687883271)) (node (lf 7047274535) (lf 1004406082137194534) (lf 7047274535) (lf 7047274535)) (node (lf 3178761) (lf 7231790284410349322248) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1188963496369373188) (lf 3359055) (lf 9002893894868871446548) (lf 1188963496369373188)) (node (lf 3154436111) (lf 7600833256674315042832) (lf 3154436111) (lf 3154436111)) (node (lf 120410953392339) (lf 1080983764853276724) (lf 120410953392339) (lf 120410953392339)) (node (lf 1974385) (lf 882810542673657912) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 3391869) (lf 7231970447087142141994) (lf 5570207763)) (node (lf 100617327796375) (lf 12482723864) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 8043744299713359953998) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023607) (lf 107758515617860) (lf 2023607) (lf 2023607))) (node (node (lf 14698127515) (lf 1008895937198424092) (lf 7748524324844804292664) (lf 14698127515)) (node (lf 106115557073053) (lf 8855392004271011168284) (lf 106115557073053) (lf 106115557073053)) (node (lf 1153045214564909264) (lf 1098953083654496264) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 1056891) (lf 1098992671106433104) (lf 1056891) (lf 1056891))) (node (node (lf 1466531) (lf 12886237248) (lf 9002947964452679057476) (lf 1466531)) (node (lf 12175328513094792527882) (lf 8855419034664868462636) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1908841) (lf 1044926379995160614) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 846751502910849032) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 7231871355800711905300) (lf 1597573)) (node (lf 8486322024707295297670) (lf 963883580894396494) (lf 1098987168514932806) (lf 8486322024707295297670)) (node (lf 61028197556295) (lf 8855301942174068244526) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943819) (lf 1004417077522071594) (lf 16040943819) (lf 16040943819))) (node (node (lf 11611021451) (lf 3178841) (lf 945837291782946836) (lf 11611021451)) (node (lf 7583670289) (lf 105562780467216) (lf 7583670289) (lf 7583670289)) (node (lf 64327672045651) (lf 117660227125306) (lf 64327672045651) (lf 64327672045651)) (node (lf 1085498367919587536) (lf 1098979471933562936) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 46732801187861) (lf 864780748316999696) (lf 9002983978956046925866) (lf 46732801187861)) (node (lf 94905178124558541550665754) (lf 1008926169741606936) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626206978131) (lf 8855446081551400173658) (lf 67626206978131) (lf 67626206978131)) (node (lf 1153056760913526968) (lf 108858027245638) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 103914654638229) (lf 1080958479508570156) (lf 8707836081472738623544) (lf 103914654638229)) (node (lf 4362575929) (lf 864785690750517292) (lf 4362575929) (lf 4362575929)) (node (lf 1892547) (lf 909808494965243924) (lf 1892547) (lf 1892547)) (node (lf 1958079) (lf 1044953867785855064) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 7969795161945964691476) (lf 4630683653)) (node (lf 10994736874783114616842) (lf 1008926176385433690) (lf 8707809073069113884752) (lf 10994736874783114616842)) (node (lf 62128917192783) (lf 954865381221548084) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177963) (lf 860290894866645042) (lf 16175177963) (lf 16175177963))) (node (node (lf 1171471) (lf 3514795) (lf 7969822193439333613606) (lf 1171471)) (node (lf 1089971177395601554) (lf 774704900767711256) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704738771155) (lf 8043735284817523802176) (lf 134704738771155) (lf 134704738771155)) (node (lf 16443662547) (lf 105015977672764) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838675991) (lf 94568939094040) (lf 7969903264829696196658) (lf 5838675991)) (node (lf 35738222026797) (lf 864776894657495068) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725718605853) (lf 860288693024784392) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250171) (lf 972888576562495562) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269903) (lf 116561319460916) (lf 8560181066288524214332) (lf 1269903)) (node (lf 1613893) (lf 102266124582956) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 1062954525352886292) (lf 7852564549) (lf 7852564549)) (node (lf 17248952513) (lf 1062977068226936936) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11208302727) (lf 3162439) (lf 7305757411287486660628) (lf 11208302727)) (node (lf 4094009387) (lf 6420169578360718196752) (lf 1062968266563747928) (lf 4094009387)) (node (lf 132506252353681) (lf 954876376337989684) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584211023) (lf 972875382422962226) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187857) (lf 3342701) (lf 936839988132839462) (lf 1187857)) (node (lf 7852236853) (lf 1080958476085461016) (lf 7852236853) (lf 7852236853)) (node (lf 48934106587207) (lf 123159664394326) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662549) (lf 909834883244310596) (lf 16443662549) (lf 16443662549))) (node (node (lf 84626873552489231146975240) (lf 107212853116956) (lf 7674692312553558081592) (lf 84626873552489231146975240)) (node (lf 68723570810925) (lf 116558702215196) (lf 68723570810925) (lf 68723570810925)) (node (lf 1827035) (lf 972882532000006152) (lf 1827035) (lf 1827035)) (node (lf 139105067245757) (lf 972891881539829840) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6509830169) (lf 1080963977066709046) (lf 8707836083671761879100) (lf 6509830169)) (node (lf 12027736550504384708614) (lf 8043708252224643252268) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798631) (lf 1004411579695415334) (lf 7986798631) (lf 7986798631)) (node (lf 3178773) (lf 8707610875103090622472) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9731907717) (lf 3211601) (lf 7969885233938512265236) (lf 9731907717)) (node (lf 96218744414351) (lf 783705503489703952) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410819158163) (lf 7822257256844736544822) (lf 120410819158163) (lf 120410819158163)) (node (lf 62129722695761) (lf 1004411580903374904) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403094675) (lf 3383707) (lf 846770194608521258) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1008911876090232856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 8855419053356566134862) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 1044957722250641476) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111115) (lf 1135014318951071772) (lf 9002902921859335503928) (lf 14698111115)) (node (lf 864795044787617948) (lf 9298122869240100470812) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9445746397715736690848) (lf 860280997248581652) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 1007711) (lf 972892974609006674) (lf 1007711) (lf 1007711))) (node (node (lf 160535408967724) (lf 1008911880586788928) (lf 972885277826285636) (lf 160535408967724)) (node (lf 15772278987) (lf 9298239971626505338924) (lf 15772278987) (lf 15772278987)) (node (lf 197919610052708) (lf 1098983323579875366) (lf 197919610052708) (lf 197919610052708)) (node (lf 3490079) (lf 7748515291257270468616) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90117) (lf 3260709) (lf 9002893888271801679880) (lf 90117)) (node (lf 30239724199943) (lf 14228676692) (lf 8560199086184591867974) (lf 30239724199943)) (node (lf 1663173) (lf 954858784151732270) (lf 1663173) (lf 1663173)) (node (lf 16175145189) (lf 860288695306485802) (lf 16175145189) (lf 16175145189))) (node (node (lf 5033385995) (lf 3162451) (lf 7748542319452104507412) (lf 5033385995)) (node (lf 1071961176664260750) (lf 864770297587728400) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206034056162730178) (lf 116560447045686) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7584161873) (lf 1004418177973239864) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013756563) (lf 107212047581200) (lf 8707746001783609655338) (lf 12013756563)) (node (lf 35737953542169) (lf 14630469656) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287332377) (lf 8855401042256591503444) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577667257) (lf 1098986069003329604) (lf 16577667257) (lf 16577667257))) (node (node (lf 51129505521685) (lf 864785697394393132) (lf 8707773031077955321912) (lf 51129505521685)) (node (lf 1135012671898615964) (lf 9298239962830412316700) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 942183) (lf 828743701672427540) (lf 942183) (lf 942183)) (node (lf 2105583) (lf 1044950575089516626) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1204363) (lf 3195187) (lf 6789167512429386874900) (lf 1204363)) (node (lf 12349390984) (lf 963886879429279828) (lf 8560226109981379395658) (lf 12349390984)) (node (lf 114912858300615) (lf 123156980039726) (lf 114912858300615) (lf 114912858300615)) (node (lf 9224444023324234301610) (lf 1044940128319766570) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537279621) (lf 3391835) (lf 9002983966861419020308) (lf 10537279621)) (node (lf 32439284441139) (lf 116557896908816) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133264076869) (lf 8265096210403906191418) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986913395) (lf 891817742196850748) (lf 7986913395) (lf 7986913395))) (node (node (lf 83418980840616371656237060) (lf 954870333050617872) (lf 7674674294856513683506) (lf 83418980840616371656237060)) (node (lf 103916399583387) (lf 774704901304713244) (lf 103916399583387) (lf 103916399583387)) (node (lf 120410684874907) (lf 122606687084582) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056315) (lf 1062958376529264710) (lf 2056315) (lf 2056315))) (node (node (lf 778273) (lf 11678277678) (lf 9003074058645175894072) (lf 778273)) (node (lf 9445602264933595545760) (lf 1008900880973856812) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990851) (lf 945860935041040404) (lf 1990851) (lf 1990851)) (node (lf 8657969249) (lf 1098997069152944216) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1220741) (lf 3408193) (lf 7231952420594004721684) (lf 1220741)) (node (lf 102816082649227) (lf 1135030264486920288) (lf 9002983999846767853648) (lf 102816082649227)) (node (lf 1513262256791076880) (lf 981890277923356724) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16175177957) (lf 891817741525762098) (lf 16175177957) (lf 16175177957))) (node (node (lf 5301985295) (lf 3309923) (lf 846767995585265702) (lf 5301985295)) (node (lf 64325255864371) (lf 981870486713761816) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704738771141) (lf 116562057658446) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846315699) (lf 1062952873400721468) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429642887) (lf 116561319460888) (lf 8707800049377184710706) (lf 14429642887)) (node (lf 68723570860085) (lf 100066027552796) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839492374438441861204) (lf 882780300131205128) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889558109) (lf 1044946171204460618) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1826967) (lf 138549404860468) (lf 8707773033276978577468) (lf 1826967)) (node (lf 11953940565910645915652) (lf 8043645201829859950636) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241477) (lf 1099000914557960212) (lf 15638241477) (lf 15638241477)) (node (lf 3219847) (lf 1099005867393450088) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 3342663) (lf 846758099980615700) (lf 13355901063)) (node (lf 12684992683) (lf 8264843985735028801552) (lf 12684992683) (lf 12684992683)) (node (lf 63228026200147) (lf 981901273039798324) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175194287) (lf 1044957721042681906) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715081) (lf 3277173) (lf 6789203553321033809962) (lf 10805715081)) (node (lf 30239992635415) (lf 426008) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748167) (lf 138553095848026) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513980628) (lf 945863686705791044) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1269787) (lf 10940022812) (lf 7305793459875714990136) (lf 1269787)) (node (lf 95509714816837451367415836) (lf 138548935098396) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 70925010313297) (lf 122604674056200) (lf 70925010313297) (lf 70925010313297)) (node (lf 139104664527037) (lf 122609505894480) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12953329821) (lf 927848738104918074) (lf 8707908141265799938108) (lf 12953329821)) (node (lf 1035941177349128326) (lf 8265096202707324796972) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638257831) (lf 945860936248999974) (lf 15638257831) (lf 15638257831)) (node (lf 3408153) (lf 6789203534629336137736) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 155655) (lf 3211559) (lf 8560226073697495678984) (lf 155655)) (node (lf 1324114368627269638) (lf 14631329882) (lf 936857580318883910) (lf 1324114368627269638)) (node (lf 1941713) (lf 7822239238048180518958) (lf 1941713) (lf 1941713)) (node (lf 7315742795) (lf 882810541734133802) (lf 7315742795) (lf 7315742795))) (node (node (lf 1400971) (lf 3293523) (lf 7748569341049868779540) (lf 1400971)) (node (lf 3154485265) (lf 1008885487811067920) (lf 3154485265) (lf 3154485265)) (node (lf 8929206034056095482002) (lf 138550679928886) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 132507192074449) (lf 122607895281720) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220629) (lf 878297594512916496) (lf 7748569353144496685098) (lf 1220629)) (node (lf 1581241) (lf 954876376337989656) (lf 1581241) (lf 1581241)) (node (lf 123709622509781) (lf 8855446078252865290324) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443580601) (lf 1004413780866187334) (lf 16443580601) (lf 16443580601))) (node (node (lf 10478164998020239958042) (lf 954870334929666092) (lf 936849883737489464) (lf 10478164998020239958042)) (node (lf 516151) (lf 7084333445201925619756) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 882810540257738772) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 1062972121699680338) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597587) (lf 3408183) (lf 9002776801278559600660) (lf 1597587)) (node (lf 127555698213000) (lf 1135023667417153620) (lf 9002956974950468698186) (lf 127555698213000)) (node (lf 131405532684431) (lf 8265123225404600696878) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788193594314408036) (lf 1062942977796333610) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1286289) (lf 3277149) (lf 9003074038853966594068) (lf 1286289)) (node (lf 11289920815357093109778) (lf 131951059927056) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 48933972254741) (lf 117660629778496) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986896979) (lf 909830485197799484) (lf 7986896979) (lf 7986896979))) (node (node (lf 954848892909928580) (lf 1008895936393117712) (lf 7969840214434912895026) (lf 954848892909928580)) (node (lf 7010609527555859234970) (lf 8264916049926136627228) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1126021967331803290) (lf 666607518017028104) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16980599027) (lf 1099000917913403462) (lf 16980599027) (lf 16980599027))) (node (node (lf 86441664369572614215221262) (lf 1008913530592428078) (lf 882808887232200764) (lf 86441664369572614215221262)) (node (lf 581699) (lf 100067101294636) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 1004421474092253204) (lf 7315726437) (lf 7315726437)) (node (lf 17249050865) (lf 127550328922204) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 7748461254658811691028) (lf 1006706695)) (node (lf 8633913991695816810658) (lf 783705503086870544) (lf 9003074071839315427408) (lf 8633913991695816810658)) (node (lf 14027448465) (lf 13825065012) (lf 14027448465) (lf 14027448465)) (node (lf 16175177901) (lf 1004413779524010034) (lf 16175177901) (lf 16175177901))) (node (node (lf 13892722831) (lf 3228009) (lf 7674728331454972461094) (lf 13892722831)) (node (lf 7852171315) (lf 783720896249823256) (lf 7852171315) (lf 7852171315)) (node (lf 1098997070630109380) (lf 131955220676686) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 68727329415253) (lf 1098983325056270396) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 48929945346069) (lf 131952334995480) (lf 972875382221635634) (lf 48929945346069)) (node (lf 35738221977645) (lf 8264979100320919928860) (lf 35738221977645) (lf 35738221977645)) (node (lf 12839492374438441811996) (lf 1004411577682149384) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68727329235005) (lf 1062972121162809418) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1318945) (lf 864791194952532022) (lf 8560226102284798001212) (lf 1318945)) (node (lf 1630279) (lf 113261241024556) (lf 1630279) (lf 1630279)) (node (lf 1099008067021611204) (lf 860288695038050342) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3318163) (lf 6272559592575707807752) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13745036271623) (lf 3260747) (lf 7748515297854340235284) (lf 13745036271623)) (node (lf 129754989961386) (lf 6715389541134645952528) (lf 129754989961386) (lf 129754989961386)) (node (lf 102158438002440724053245970) (lf 981902372551442484) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040911023) (lf 1099000916571226162) (lf 16040911023) (lf 16040911023))) (node (node (lf 936836693155233928) (lf 3449251) (lf 7969822195638356869162) (lf 936836693155233928)) (node (lf 93696104730989123407757334) (lf 131948911951896) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 8043735292514105196622) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023667) (lf 972885278027612228) (lf 2023667) (lf 2023667))) (node (node (lf 6107389979) (lf 963877533110681628) (lf 9002893914660080746552) (lf 6107389979)) (node (lf 103916399599773) (lf 7896161312436369653788) (lf 103916399599773) (lf 103916399599773)) (node (lf 106390194929471084095471648) (lf 1062954524547579912) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1153060609606910140) (lf 1062963874087403600) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 15101075617) (lf 1080966176089964602) (lf 936856480807256132) (lf 15101075617)) (node (lf 58829979639883) (lf 8265105209906579554348) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781927) (lf 1004421475300212774) (lf 16577781927) (lf 16577781927)) (node (lf 3391773) (lf 7231970428395444469768) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 8707908112678497615880) (lf 1138821)) (node (lf 15503581351) (lf 16107724912) (lf 8707809067571555745862) (lf 15503581351)) (node (lf 44535523139655) (lf 105564793733166) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846266603) (lf 1004411579963850794) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624369291) (lf 3424599) (lf 8707800032884510294036) (lf 13624369291)) (node (lf 7583686673) (lf 8855256889685120040976) (lf 7583686673) (lf 7583686673)) (node (lf 64327403610195) (lf 105565599039546) (lf 64327403610195) (lf 64327403610195)) (node (lf 141303419314385) (lf 1062954527768805432) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 29138736029701) (lf 878301992559493136) (lf 8707800044979138199594) (lf 29138736029701)) (node (lf 67623924949035) (lf 1008923970718318616) (lf 67623924949035) (lf 67623924949035)) (node (lf 123159866687700) (lf 9298140915524447191126) (lf 123159866687700) (lf 123159866687700)) (node (lf 17248755897) (lf 1004418178912763974) (lf 17248755897) (lf 17248755897))) (node (node (lf 103914386186389) (lf 981891932693938220) (lf 7969939296925250109496) (lf 103914386186389)) (node (lf 1564855) (lf 8855220876281263800364) (lf 1564855) (lf 1564855)) (node (lf 1876131) (lf 891794096455729172) (lf 1876131) (lf 1876131)) (node (lf 2023647) (lf 118760074346584) (lf 2023647) (lf 2023647)))) (node (node (node (lf 73733) (lf 3359035) (lf 7305712375291212873748) (lf 73733)) (node (lf 25841543503883) (lf 1080981569252753494) (lf 9003074068540780544074) (lf 25841543503883)) (node (lf 8781650092566125265038) (lf 954863182198259764) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429788191944845590572) (lf 1099000916034355242) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1417349) (lf 3408225) (lf 9002812839971183280166) (lf 1417349)) (node (lf 133603213598867) (lf 8265096187314162008080) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045589) (lf 138551351017536) (lf 64327672045589) (lf 64327672045589)) (node (lf 7718199347) (lf 1004418178241675324) (lf 7718199347) (lf 7718199347))) (node (node (lf 116558702747780) (lf 1134996725959720976) (lf 7969876243231931924530) (lf 116558702747780)) (node (lf 9224227823600260169882) (lf 8855220867485170778140) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555816989) (lf 860285394489851912) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315739) (lf 945866978798223434) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564833) (lf 105564055535668) (lf 7674737350748855124028) (lf 1564833)) (node (lf 1630403) (lf 8855256905078282829868) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 1044940126843371540) (lf 7852630117) (lf 7852630117)) (node (lf 2105569) (lf 134153237332060) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4765048839) (lf 3260741) (lf 8707691946493453205524) (lf 4765048839)) (node (lf 1417261) (lf 954842291477086224) (lf 1062964968028864594) (lf 1417261)) (node (lf 16175079633) (lf 15033172020) (lf 16175079633) (lf 16175079633)) (node (lf 9298240007368016167084) (lf 945860937054306354) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13892706439) (lf 3195245) (lf 8707773021182350671910) (lf 13892706439)) (node (lf 7852204085) (lf 954857684640038936) (lf 7852204085) (lf 7852204085)) (node (lf 1098995421161226388) (lf 131955623329876) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 112434676543674628493180980) (lf 891820484734795844) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 48929945329673) (lf 878296495806578716) (lf 9003056040948131495986) (lf 48929945329673)) (node (lf 68723839311917) (lf 8265006121918684200988) (lf 68723839311917) (lf 68723839311917)) (node (lf 778327) (lf 945860934235734024) (lf 778327) (lf 778327)) (node (lf 114852675792889672121417788) (lf 945870283775557712) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6509830173) (lf 963877534855512118) (lf 8707809062073997606972) (lf 6509830173)) (node (lf 12027736550504854511682) (lf 123156845821996) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449927751) (lf 882810541465698342) (lf 7449927751) (lf 7449927751)) (node (lf 3211529) (lf 7748299118475156291592) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188963496839159814) (lf 3490127) (lf 7453376399873705295892) (lf 1188963496839159814)) (node (lf 7449468967) (lf 7822194185559232315408) (lf 7449468967) (lf 7449468967)) (node (lf 133605092925651) (lf 1135026961187029044) (lf 133605092925651) (lf 133605092925651)) (node (lf 62129856946257) (lf 882806688410271800) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5570256915) (lf 3416479) (lf 7305757423382114566186) (lf 5570256915)) (node (lf 9076653869361651925158) (lf 12885426200) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 8265105228598277226574) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880279) (lf 122608700588100) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627475) (lf 1008913529384468508) (lf 7969885253729721565240) (lf 12550627475)) (node (lf 139101174472877) (lf 9298113862040845713436) (lf 139101174472877) (lf 139101174472877)) (node (lf 1013431976446263456) (lf 1099000913752653832) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1056887) (lf 1098992666073096272) (lf 1056887) (lf 1056887))) (node (node (lf 3557138437) (lf 13087801408) (lf 7969939303522319876164) (lf 3557138437)) (node (lf 12175328519691862294538) (lf 9298140892434703007788) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1621357445551800420) (lf 1062954526560845862) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3359007) (lf 8560136001704948105224) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3326251) (lf 7674593213570546450452) (lf 1138823)) (node (lf 12416508041) (lf 1008919577168183374) (lf 9003074066341757288518) (lf 12416508041)) (node (lf 43435743043599) (lf 9298023799943902789678) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943787) (lf 1004418177033715754) (lf 16040943787) (lf 16040943787))) (node (node (lf 1187979) (lf 3211609) (lf 8707809040083765051412) (lf 1187979)) (node (lf 7583834129) (lf 7822284257551779889168) (lf 7583834129) (lf 7583834129)) (node (lf 51132995624981) (lf 119859250413626) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153054011731837136) (lf 1099000916973879352) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 83418980732527781374738436) (lf 10939924496) (lf 8707908131370195288106) (lf 83418980732527781374738436)) (node (lf 94905178124558541550600218) (lf 1135026961187029016) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398278171) (lf 9298167939321234718810) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153056760913395896) (lf 122608834805830) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 12684894365) (lf 1135001675037114412) (lf 9002983986652628320312) (lf 12684894365)) (node (lf 96718788228421268288241696) (lf 11543150636) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892515) (lf 1004413777510744084) (lf 1892515) (lf 1892515)) (node (lf 9445859000902036996286) (lf 1044957723592818776) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 565253) (lf 3522875) (lf 8560090972305744085012) (lf 565253)) (node (lf 10994736881380184383498) (lf 1080983768276009050) (lf 9002956978249003581520) (lf 10994736881380184383498)) (node (lf 53331750412305) (lf 1135009369000722484) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057873069) (lf 1004406082942500914) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3154255887) (lf 3539297) (lf 828753597075750950) (lf 3154255887)) (node (lf 1089973376418857106) (lf 85765396856856) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 119311307530389) (lf 8265096213702441074752) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443662515) (lf 103360469106748) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838921751) (lf 13086654488) (lf 9002920932959310135346) (lf 5838921751)) (node (lf 35738222026781) (lf 10469408796) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057749) (lf 828737104602660872) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846119099) (lf 1004421477716131914) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564827) (lf 117660831105076) (lf 8707755018878469062716) (lf 1564827)) (node (lf 1459221260487139394) (lf 7822257251347178405932) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 958565) (lf 1062930883168428052) (lf 958565) (lf 958565)) (node (lf 17248821441) (lf 1062977062656868447) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355786375) (lf 3211591) (lf 7453331363877431509012) (lf 13355786375)) (node (lf 7315234859) (lf 702640710196887568) (lf 8707908156658962727000) (lf 7315234859)) (node (lf 1080987069898670224) (lf 981897974504865844) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7449731119) (lf 1004421476105519154) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973577) (lf 3285391) (lf 8707800042780114944038) (lf 1140973577)) (node (lf 64325524299797) (lf 864786790262095896) (lf 64325524299797) (lf 64325524299797)) (node (lf 65426781003847) (lf 131955757547606) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664576213) (lf 1004413780731969604) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84628054144109948558278664) (lf 819744752848519196) (lf 7748479288848530505784) (lf 84628054144109948558278664)) (node (lf 68723570810909) (lf 117658213859356) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827031) (lf 972852292678778888) (lf 1827031) (lf 1827031)) (node (lf 139105067180221) (lf 972891875097378896) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 4362346513) (lf 1135014320695902262) (lf 9002983988851651575868) (lf 4362346513)) (node (lf 98531217821735768159698950) (lf 8265069181109560524844) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6912794663) (lf 909818390569893926) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 6789167505832317108232) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79174032212100) (lf 3244369) (lf 891794096254402580) (lf 79174032212100)) (node (lf 131403384971431) (lf 6715398548333900709904) (lf 131403384971431) (lf 131403384971431)) (node (lf 133604958691475) (lf 105565330604086) (lf 133604958691475) (lf 133604958691475)) (node (lf 7584194665) (lf 909832140437930040) (lf 7584194665) (lf 7584194665))) (node (node (lf 12013707411) (lf 3506559) (lf 8560136020396645777450) (lf 12013707411)) (node (lf 1515577) (lf 1080969471201902616) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 9298140911126400680014) (lf 1777753) (lf 1777753)) (node (lf 16577896681) (lf 1062957277017636932) (lf 16577896681) (lf 16577896681))) (node (node (lf 14698373275) (lf 94568939159596) (lf 7674755362948341383224) (lf 14698373275)) (node (lf 1135012671898730668) (lf 8265123215508996046876) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 843877) (lf 1004396185324437524) (lf 843877) (lf 843877)) (node (lf 974959) (lf 1004421478253002834) (lf 974959) (lf 974959))) (node (node (lf 160535408902148) (lf 1080969474624847936) (lf 9002983993249698086980) (lf 160535408902148)) (node (lf 129207314800843) (lf 819750793317351470) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175145191) (lf 1098969576328912934) (lf 16175145191) (lf 16175145191)) (node (lf 3522847) (lf 7969876220142187741192) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 8707754990291166740488) (lf 155653)) (node (lf 56628540203047) (lf 14362632278) (lf 8707773038774536716358) (lf 56628540203047)) (node (lf 1941707) (lf 1080959575597154350) (lf 1941707) (lf 1941707)) (node (lf 1908965) (lf 1004403883382341674) (lf 1908965) (lf 1908965))) (node (node (lf 5033517067) (lf 3195219) (lf 7969903248337021779988) (lf 5033517067)) (node (lf 1071961176664227982) (lf 9664102416) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8043744303020015894674) (lf 117659958689846) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111225898279995991999184976) (lf 972882535221231672) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14161240211) (lf 734172510832263184) (lf 8560181056392919564330) (lf 14161240211)) (node (lf 12953526455) (lf 15033171992) (lf 12953526455) (lf 12953526455)) (node (lf 1549291054346977364) (lf 8265123246295321624660) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 17248985321) (lf 1099000917779185732) (lf 17248985321) (lf 17248985321))) (node (node (lf 51131384569877) (lf 11544059948) (lf 9002920936257845018680) (lf 51131384569877)) (node (lf 1564735) (lf 783720896652492844) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 1004403881905946644) (lf 843843) (lf 843843)) (node (lf 2105567) (lf 1044950569250971730) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1335435) (lf 3227955) (lf 6936741465019331723284) (lf 1335435)) (node (lf 15570763942) (lf 963886881576763476) (lf 8707800062571324244042) (lf 15570763942)) (node (lf 131405666967751) (lf 131953073193006) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941613) (lf 1044928579018416170) (lf 1941613) (lf 1941613))) (node (node (lf 11611021445) (lf 3539291) (lf 1098959680724238356) (lf 11611021445)) (node (lf 63225878470707) (lf 117657408552976) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327672078421) (lf 9298167921729048674362) (lf 64327672078421) (lf 64327672078421)) (node (lf 8255348851) (lf 891816086688284732) (lf 8255348851) (lf 8255348851))) (node (node (lf 117108525670547) (lf 963859940119330832) (lf 7969822200036403380274) (lf 117108525670547)) (node (lf 138001394393259) (lf 7084324429206577840156) (lf 138001394393259) (lf 138001394393259)) (node (lf 1126021967331868874) (lf 107764958093380) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8389615707) (lf 1062958370959122502) (lf 8389615707) (lf 8389615707))) (node (node (lf 221207) (lf 13087653934) (lf 7305793462074738245692) (lf 221207)) (node (lf 1153027620231151776) (lf 1080958476085526572) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990819) (lf 1004418175557320724) (lf 1990819) (lf 1990819)) (node (lf 8657969217) (lf 1098997064119607384) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1613957) (lf 3440961) (lf 7305739396888977145876) (lf 1613957)) (node (lf 129205167055019) (lf 1135039058432458864) (lf 1062963868517236816) (lf 129205167055019)) (node (lf 1513271052884099088) (lf 1008911876090232884) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 132507057823917) (lf 891810589130145842) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731956875) (lf 3342691) (lf 8707709970787567370278) (lf 9731956875)) (node (lf 4094074931) (lf 1008892084880637976) (lf 4094074931) (lf 4094074931)) (node (lf 119311307415701) (lf 117661569302606) (lf 119311307415701) (lf 119311307415701)) (node (lf 16309182643) (lf 1062954528037240892) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429905047) (lf 117658683621400) (lf 9002947954557074407474) (lf 14429905047)) (node (lf 33539064438813) (lf 7822239228152575868956) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839366271999406669852) (lf 1004410478170505224) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889492573) (lf 1044957722653294666) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1564815) (lf 138546787147828) (lf 7748569363040101335100) (lf 1564815)) (node (lf 15369674949) (lf 8265006130714777223212) (lf 15369674949) (lf 15369674949)) (node (lf 16443613413) (lf 1004396186532397094) (lf 16443613413) (lf 16443613413)) (node (lf 3252619) (lf 1099008064269221996) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13356032135) (lf 3162443) (lf 8560136008302017871892) (lf 13356032135)) (node (lf 130304812884139) (lf 8855139796094808195088) (lf 130304812884139) (lf 130304812884139)) (node (lf 63228026216531) (lf 1008922871206674484) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040943823) (lf 1062954527366152242) (lf 16040943823) (lf 16040943823))) (node (node (lf 14026940553) (lf 3309941) (lf 6936777505910978658346) (lf 14026940553)) (node (lf 65424633258023) (lf 116553870114840) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415315) (lf 131956428636256) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023543) (lf 945863680263340100) (lf 2023543) (lf 2023543))) (node (node (lf 3959660571) (lf 13087506460) (lf 7748515317645549535288) (lf 3959660571)) (node (lf 106115557187757) (lf 7822347314543632957468) (lf 106115557187757) (lf 106115557187757)) (node (lf 106390194929471084095537232) (lf 1044940126038065160) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1153060609606975724) (lf 1044949475577888848) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 15100813469) (lf 963872585778118714) (lf 9003074060844199149628) (lf 15100813469)) (node (lf 1035945575395639430) (lf 8855392013067104190508) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 1004418176765280294) (lf 16040911047) (lf 16040911047)) (node (lf 3424537) (lf 9002812823478508863496) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 155659) (lf 3227943) (lf 8707800026287440527368) (lf 155659)) (node (lf 1324114369164140550) (lf 15033720928) (lf 8707800060372300988486) (lf 1324114369164140550)) (node (lf 1941701) (lf 8855256906177794457646) (lf 1941701) (lf 1941701)) (node (lf 7315742763) (lf 1004410480452206634) (lf 7315742763) (lf 7315742763))) (node (node (lf 1663115) (lf 3342675) (lf 7969930269934786052116) (lf 1663115)) (node (lf 7583686701) (lf 1080943082922737680) (lf 7583686701) (lf 7583686701)) (node (lf 1744981) (lf 7896161326730020814902) (lf 1744981) (lf 1744981)) (node (lf 141303419347177) (lf 1044940129259290680) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 46730922074131) (lf 89619861766160) (lf 7969930282029413957674) (lf 46730922074131)) (node (lf 1531963) (lf 981901273039798296) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 9298167936022699835476) (lf 14564384981) (lf 14564384981)) (node (lf 16443449529) (lf 936857586962661446) (lf 16443449529) (lf 16443449529))) (node (node (lf 10478164998020038606868) (lf 963864889196724268) (lf 8560226100085774745656) (lf 10478164998020038606868)) (node (lf 516143) (lf 95669054717996) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 882786897200971796) (lf 1925349) (lf 1925349)) (node (lf 2056415) (lf 1098993770618060882) (lf 2056415) (lf 2056415)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 6789203541226405904404) (lf 7158066364012550996100)) (node (lf 15570763912) (lf 981902379597906006) (lf 8707836091368343273546) (lf 15570763912)) (node (lf 8781650092566125297862) (lf 837769590141796404) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110016824881924623630630956) (lf 1062972119015325738) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1417361) (lf 3293533) (lf 6936741474914936373286) (lf 1417361)) (node (lf 102816619585683) (lf 138548129792016) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327403610133) (lf 119859653066816) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986896947) (lf 1004413780195098684) (lf 7986896947) (lf 7986896947))) (node (node (lf 116558702747794) (lf 1008913528579162128) (lf 846774592655032370) (lf 116558702747794)) (node (lf 9224227824150620029098) (lf 8855211860285916020764) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956382669815962) (lf 1004384089891045384) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 936859785985917002) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319067) (lf 1080971124630487086) (lf 8560172059089269456956) (lf 1319067)) (node (lf 614467) (lf 7822239236948668891180) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 105013293318164) (lf 7852597349) (lf 7852597349)) (node (lf 17249050849) (lf 127558314950748) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1543577607) (lf 3178821) (lf 7969822183543728963604) (lf 1543577607)) (node (lf 8633859947400709554314) (lf 79168327057424) (lf 972892974407680082) (lf 8633859947400709554314)) (node (lf 132506252353743) (lf 14227767348) (lf 132506252353743) (lf 132506252353743)) (node (lf 16980484325) (lf 936853737799548978) (lf 16980484325) (lf 16980484325))) (node (node (lf 11745222795) (lf 3309929) (lf 7748515307749944885286) (lf 11745222795)) (node (lf 64324987412501) (lf 94561490010136) (lf 64324987412501) (lf 64324987412501)) (node (lf 972894631594852500) (lf 117661971955796) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 68727329169461) (lf 1098981670956818492) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31338296188949) (lf 138549404860440) (lf 9002983983354093436978) (lf 31338296188949)) (node (lf 35738221977629) (lf 9297996768450533867548) (lf 35738221977629) (lf 35738221977629)) (node (lf 1826911) (lf 909801897895477256) (lf 1826911) (lf 1826911)) (node (lf 68726792364093) (lf 1098989372571549770) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2214830105) (lf 12215148598) (lf 8707800054874742849596) (lf 2214830105)) (node (lf 56630687948871) (lf 116559775957036) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 1004403883113906214) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 6567707497755597504520) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13745036271621) (lf 3293515) (lf 7969876226739257507860) (lf 13745036271621)) (node (lf 1433647) (lf 7084324422609508073488) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 1008923970718318644) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040714415) (lf 860290895269298232) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 3187075) (lf 8707691958588081111082) (lf 1204243)) (node (lf 101717107957927) (lf 138546787024920) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 8265096221399022469198) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023655) (lf 1004421477313478724) (lf 2023655) (lf 2023655))) (node (node (lf 10537361555) (lf 981874339434151964) (lf 7453376419664914595896) (lf 10537361555)) (node (lf 139100906021037) (lf 8043735265026314502172) (lf 139100906021037) (lf 139100906021037)) (node (lf 106390194929471083827036192) (lf 1062924286098661384) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1139548161054703804) (lf 1062963868517261392) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1368227) (lf 1135009371618508858) (lf 8560226106682844512324) (lf 1368227)) (node (lf 12175328519692063694914) (lf 9298122878036193493036) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15503777959) (lf 122606687322150) (lf 15503777959) (lf 15503777959)) (node (lf 3440925) (lf 7674692286165279014920) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 6789149498030877360148) (lf 1204357)) (node (lf 12282290311) (lf 16913031292) (lf 9002956972751445442630) (lf 12282290311)) (node (lf 61028331806795) (lf 7822284274044454305838) (lf 61028331806795) (lf 61028331806795)) (node (lf 15906726091) (lf 1004413778987139114) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 3490135) (lf 9002947938064399990804) (lf 13624500363)) (node (lf 4362444817) (lf 102264245534736) (lf 4362444817) (lf 4362444817)) (node (lf 48933972369429) (lf 9298023806540972556346) (lf 48933972369429) (lf 48933972369429)) (node (lf 9445818464107210014928) (lf 1062972119954849848) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 46730922074117) (lf 837759150552727568) (lf 9002947950159027896362) (lf 46730922074117)) (node (lf 94902964506261946789871642) (lf 1080981565829988376) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1794139) (lf 8855446079352376918102) (lf 1794139) (lf 1794139)) (node (lf 15638143161) (lf 972886377539240006) (lf 15638143161) (lf 15638143161))) (node (node (lf 12684861595) (lf 1008900885470511148) (lf 945857082992246840) (lf 12684861595)) (node (lf 1564847) (lf 819749693805723692) (lf 1564847) (lf 1564847)) (node (lf 1925351) (lf 1004411578487455764) (lf 1925351) (lf 1925351)) (node (lf 2023615) (lf 118753631895640) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 7674647256766074994708) (lf 4630585349)) (node (lf 58827831894059) (lf 1135024764781297750) (lf 7969939310119389642832) (lf 58827831894059)) (node (lf 8781650092016033906830) (lf 1135007169977434164) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788193594314358828) (lf 860288695843356722) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1417373) (lf 3440993) (lf 7453313359374526644262) (lf 1417373)) (node (lf 837769598262853778) (lf 9298113855443775946768) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327135043605) (lf 7822347334334842257472) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 972882535489667132) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 1135014318145765392) (lf 9002893911361545863218) (lf 1237015)) (node (lf 1548349) (lf 819740897712701468) (lf 1548349) (lf 1548349)) (node (lf 68725718605909) (lf 801715506838388744) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315707) (lf 1004418179181199434) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826977) (lf 1335348) (lf 7969885255928744820796) (lf 1826977)) (node (lf 1663171) (lf 9297978762848117375020) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1044916484390510612) (lf 7315693637) (lf 7315693637)) (node (lf 2105537) (lf 134148203995228) (lf 2105537) (lf 2105537)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 9002839851673342902292) (lf 9597689991)) (node (lf 368683) (lf 1008885487810838544) (lf 1098993765584699474) (lf 368683)) (node (lf 15101206673) (lf 16107044916) (lf 15101206673) (lf 15101206673)) (node (lf 1957999) (lf 1004418177570586674) (lf 1957999) (lf 1957999))) (node (node (lf 13892968591) (lf 3244397) (lf 9002920926362240368678) (lf 13892968591)) (node (lf 64325255864341) (lf 981879282806915096) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098997070629994644) (lf 138552693194836) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 13724936101521842143284) (lf 1004411581708681284) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 48932092846101) (lf 878297595318222876) (lf 9003074055346641010738) (lf 48932092846101)) (node (lf 68723839311901) (lf 9298023790048298139676) (lf 68723839311901) (lf 68723839311901)) (node (lf 778319) (lf 945830694914506760) (lf 778319) (lf 778319)) (node (lf 114852675792886373586534460) (lf 945870277333106768) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2214797329) (lf 981891933365026870) (lf 972880879779774524) (lf 2214797329)) (node (lf 12027664488512300269574) (lf 131952938975276) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449927719) (lf 882796792805621798) (lf 7449927719) (lf 7449927719)) (node (lf 3293449) (lf 8707529810309797806088) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188963496839159812) (lf 3539279) (lf 7674737328758622568468) (lf 1188963496839159812)) (node (lf 25841409253391) (lf 8264916043329066860560) (lf 25841409253391) (lf 25841409253391)) (node (lf 118211795902611) (lf 1135030259721961524) (lf 118211795902611) (lf 118211795902611)) (node (lf 7584211025) (lf 1004410481391730744) (lf 7584211025) (lf 7584211025))) (node (node (lf 5570453523) (lf 3539325) (lf 7453331375972059414570) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 954868679756480536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 8855401038958056620110) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880247) (lf 1044942878508122180) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111123) (lf 1080953531236483100) (lf 891813887463702584) (lf 14698111123)) (node (lf 139101174472861) (lf 8043744272225569259548) (lf 139101174472861) (lf 139101174472861)) (node (lf 1153045214564909216) (lf 860278798225293332) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1056863) (lf 1099000918584492112) (lf 1056863) (lf 1056863))) (node (node (lf 6778429485) (lf 963875884313002048) (lf 945863680062013508) (lf 6778429485)) (node (lf 99740291233317385788735498) (lf 8855446056262632734764) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 197919140266084) (lf 1062940778773078054) (lf 197919140266084) (lf 197919140266084)) (node (lf 3408159) (lf 8707709954294892953608) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3211569) (lf 7748380189865518874644) (lf 1204359)) (node (lf 15637880999) (lf 1008919579315667022) (lf 7748569370736682729546) (lf 15637880999)) (node (lf 100949364644900102929465358) (lf 113261375242286) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250187) (lf 972882534281707562) (lf 16846250187) (lf 16846250187))) (node (node (lf 11611119755) (lf 3227993) (lf 9002956945263654748180) (lf 11611119755)) (node (lf 1369155863667130412) (lf 8043645186436697161744) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 64327135158341) (lf 123157785346106) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011731804368) (lf 882810542942093372) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 83418980840616371656237074) (lf 13087408144) (lf 9003074050948594499626) (lf 83418980840616371656237074)) (node (lf 103916399648939) (lf 1080987063388209176) (lf 103916399648939) (lf 103916399648939)) (node (lf 67626206978123) (lf 9298239996915272777818) (lf 67626206978123) (lf 67626206978123)) (node (lf 1108019664322756792) (lf 1044943978019749958) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 12684861589) (lf 107214061076526) (lf 1062950674377703480) (lf 12684861589)) (node (lf 141300197728441) (lf 954857684640104492) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990891) (lf 936853735786283028) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 1062968272133914712) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1122437) (lf 3277117) (lf 8707664924895688933396) (lf 1122437)) (node (lf 102816082665643) (lf 1135026965952036954) (lf 972891874896052304) (lf 102816082665643)) (node (lf 62127843434513) (lf 12885426228) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980484331) (lf 882810542271004722) (lf 16980484331) (lf 16980484331))) (node (node (lf 5301739535) (lf 3162467) (lf 8707691956389057855526) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 864776894657298456) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704470319301) (lf 9298113881832055013440) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880275) (lf 122608163717180) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159251) (lf 107214866432024) (lf 7748569357542543196210) (lf 12282159251)) (node (lf 68723839311931) (lf 954848888547082268) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555767837) (lf 1004403881100640264) (lf 53332555767837) (lf 53332555767837)) (node (lf 2072701) (lf 111057050501194) (lf 2072701) (lf 2072701))) (node (node (lf 1826971) (lf 119859854393396) (lf 7674755365147364638780) (lf 1826971)) (node (lf 1459212463387459588) (lf 9297996777246626889772) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 827461) (lf 1062972117538930708) (lf 827461) (lf 827461)) (node (lf 3162371) (lf 1062977070374420584) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3227975) (lf 7674692292762348781588) (lf 11208351879)) (node (lf 499757) (lf 7084252365015470014480) (lf 9003074076237361938520) (lf 499757)) (node (lf 1728595) (lf 1008919572671742004) (lf 1728595) (lf 1728595)) (node (lf 16175194347) (lf 105015306584114) (lf 16175194347) (lf 16175194347))) (node (node (lf 5435957257) (lf 3506545) (lf 9002947947960004640806) (lf 5435957257)) (node (lf 7852171285) (lf 11677319192) (lf 7852171285) (lf 7852171285)) (node (lf 47834326425623) (lf 138552827412566) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980549861) (lf 936856487451033668) (lf 16980549861) (lf 16980549861))) (node (node (lf 84628054252200188107210772) (lf 878301993364799516) (lf 7969840217733447778360) (lf 84628054252200188107210772)) (node (lf 68723570745373) (lf 119857237147676) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827023) (lf 1004421473286946824) (lf 1827023) (lf 1827023)) (node (lf 141304224719085) (lf 1004421478118785104) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6509830161) (lf 864793393975787578) (lf 1044938474623041596) (lf 6509830161)) (node (lf 127008023109831) (lf 8855364991469339918380) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040927463) (lf 1004413778718703654) (lf 16040927463) (lf 16040927463)) (node (lf 3293461) (lf 6936741458422261956616) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1138699) (lf 3260753) (lf 8707754996888236507156) (lf 1138699)) (node (lf 131403384938639) (lf 7084333429808762830864) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361377491) (lf 7822284278442500816950) (lf 133605361377491) (lf 133605361377491)) (node (lf 70926084186193) (lf 1004413779926663224) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14161191059) (lf 3539327) (lf 8707709972986590625834) (lf 14161191059)) (node (lf 35737953558581) (lf 13825064984) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348821) (lf 9298167932724164952142) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577896633) (lf 1062957271447494724) (lf 16577896633) (lf 16577896633))) (node (node (lf 1286173) (lf 107213926858796) (lf 7748542339243313807416) (lf 1286173)) (node (lf 1135012671898730652) (lf 9298140883638609985564) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 876645) (lf 860285395295158292) (lf 876645) (lf 876645)) (node (lf 115457138689183988937637950) (lf 115461539463250) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 160535408967684) (lf 1135012670153392192) (lf 1098986069003305028) (lf 160535408967684)) (node (lf 8634058124478159274122) (lf 837765192095268910) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175145191) (lf 1099000915765919782) (lf 16175145191) (lf 16175145191)) (node (lf 3178789) (lf 882780299929878536) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 548869) (lf 3326245) (lf 8560199052099731406856) (lf 548869)) (node (lf 1324087980348203014) (lf 14362894422) (lf 9002920943954426413126) (lf 1324087980348203014)) (node (lf 15906513093) (lf 1135002771930906670) (lf 15906513093) (lf 15906513093)) (node (lf 1974505) (lf 860290894329774122) (lf 1974505) (lf 1974505))) (node (node (lf 1171595) (lf 3227987) (lf 8707773011286746021908) (lf 1171595)) (node (lf 8781505959233624260750) (lf 954842291477315600) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 123157516910646) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192107241) (lf 1004421476508172344) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161436819) (lf 878287698908119056) (lf 8707755008982864412714) (lf 14161436819)) (node (lf 12953526455) (lf 16107044888) (lf 12953526455) (lf 12953526455)) (node (lf 12691792317210438565912) (lf 8855419056655101018196) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 17248985273) (lf 909835989198389318) (lf 17248985273) (lf 17248985273))) (node (node (lf 10478020867438799962132) (lf 11543273516) (lf 7748569360841078079544) (lf 10478020867438799962132)) (node (lf 532543) (lf 6715398563727063498796) (lf 532543) (lf 532543)) (node (lf 942187) (lf 860290892853379092) (lf 942187) (lf 942187)) (node (lf 2105535) (lf 1044957723190165586) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597579) (lf 3309875) (lf 7969759133148945661972) (lf 1597579)) (node (lf 15570616456) (lf 981901280086278228) (lf 9002947967751213940810) (lf 15570616456)) (node (lf 114912858267791) (lf 138550143057966) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727060930661) (lf 1044957720505810986) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1187973) (lf 3178845) (lf 8707908119275567382548) (lf 1187973)) (node (lf 11289668611578937106450) (lf 119856431841296) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 51133264076821) (lf 113262583201856) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852679251) (lf 1004411581171810364) (lf 7852679251) (lf 7852679251))) (node (node (lf 117108525670533) (lf 981874338628845584) (lf 9002839868166017318962) (lf 117108525670533)) (node (lf 138001260109995) (lf 94568469331996) (lf 138001260109995) (lf 138001260109995)) (node (lf 999919527894007962) (lf 127558314950719) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8389615675) (lf 1062972120894373958) (lf 8389615675) (lf 8389615675))) (node (node (lf 221199) (lf 954870335063883822) (lf 7674728343549600366652) (lf 221199)) (node (lf 1153027620231119008) (lf 1135001672419278892) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8929278100447367282850) (lf 972882532805312532) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657838145) (lf 1099000919121363032) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13221666949) (lf 3506497) (lf 7453313349478921994260) (lf 13221666949)) (node (lf 129204361715851) (lf 702640708586242064) (lf 1098992666073071696) (lf 129204361715851)) (node (lf 15101206735) (lf 1080969471201902644) (lf 15101206735) (lf 15101206735)) (node (lf 16980517101) (lf 1004411580500721714) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731956871) (lf 3178857) (lf 9002857875967457067046) (lf 9731956871)) (node (lf 33538661834773) (lf 1080949679992307736) (lf 33538661834773) (lf 33538661834773)) (node (lf 134704738771093) (lf 119860592590926) (lf 134704738771093) (lf 134704738771093)) (node (lf 9224480056519836713138) (lf 1062952873400983612) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 963870385950048390) (lf 117660831105048) (lf 7969939293626715226162) (lf 963870385950048390)) (node (lf 68723570860077) (lf 7084387479601361141788) (lf 68723570860077) (lf 68723570860077)) (node (lf 12839492374438441861148) (lf 891817738707189768) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329366109) (lf 1062960575552520266) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826959) (lf 138551552344116) (lf 7969930291925018607676) (lf 1826959)) (node (lf 14295801989) (lf 8855301941074556616748) (lf 14295801989) (lf 14295801989)) (node (lf 15906676933) (lf 860285396503117862) (lf 15906676933) (lf 15906676933)) (node (lf 3285391) (lf 1099008059235991647) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7305658333200028598407) (lf 3195211) (lf 8707709960891962720276) (lf 7305658333200028598407)) (node (lf 15906218155) (lf 6420241635954756255760) (lf 15906218155) (lf 15906218155)) (node (lf 102158438020456222141603906) (lf 1080980466318344244) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040943791) (lf 1062972119552196658) (lf 16040943791) (lf 16040943791))) (node (node (lf 14027071633) (lf 3342709) (lf 8707664936990316838954) (lf 14027071633)) (node (lf 93694038668630720082395158) (lf 119852807651352) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748119) (lf 138553498501216) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798647) (lf 1004418178778546244) (lf 7986798647) (lf 7986798647))) (node (node (lf 6107144219) (lf 954870333855924252) (lf 7969876246530466807864) (lf 6107144219)) (node (lf 106115557187741) (lf 8043708243428550230044) (lf 106115557187741) (lf 106115557187741)) (node (lf 106389051217826615441096736) (lf 1044909887320743944) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 9445872513900345131196) (lf 1044949469739343952) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12953329809) (lf 981891933633462330) (lf 7674737355146901635140) (lf 12953329809)) (node (lf 8486466157489704943750) (lf 9298113870836938735660) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 972882534013272102) (lf 16040911015) (lf 16040911015)) (node (lf 3490073) (lf 7231952413996934955016) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 9518817189505810874372) (lf 3309863) (lf 9002956938666584981512) (lf 9518817189505810874372)) (node (lf 12282355879) (lf 15033983072) (lf 9002947965552190685254) (lf 12282355879)) (node (lf 129756332376260) (lf 102266258800686) (lf 129756332376260) (lf 129756332376260)) (node (lf 7181262891) (lf 891817740988891178) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 3359063) (lf 936830092528189460) (lf 11476787339)) (node (lf 4362461201) (lf 7084369458605781860368) (lf 4362461201) (lf 4362461201)) (node (lf 51133264076883) (lf 8265096208204882935862) (lf 51133264076883) (lf 51133264076883)) (node (lf 132507057856721) (lf 1044936275599810616) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 29139004497941) (lf 107212047810576) (lf 936842187156095018) (lf 29139004497941)) (node (lf 33539064487979) (lf 1008922871206674456) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272279) (lf 8265123247394833252438) (lf 15101272279) (lf 15101272279)) (node (lf 17248887001) (lf 936857580520210502) (lf 17248887001) (lf 17248887001))) (node (node (lf 10478164998020239958036) (lf 963877534184423468) (lf 8707800052675719594040) (lf 10478164998020239958036)) (node (lf 1581247) (lf 7822203208151649861676) (lf 1581247) (lf 1581247)) (node (lf 1990885) (lf 1004410478975811604) (lf 1990885) (lf 1990885)) (node (lf 2056383) (lf 1098993765584724050) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1089541) (lf 3506487) (lf 6936777493816350752788) (lf 1089541)) (node (lf 1400875) (lf 1008923975214694486) (lf 9002983996548232970314) (lf 1400875)) (node (lf 8191291231262545068174) (lf 864791188308672564) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429734148749317144620) (lf 1098983323848310826) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11611119749) (lf 3318163) (lf 6789203551122010554406) (lf 11611119749)) (node (lf 133603213631667) (lf 8855364976076177129488) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045637) (lf 123158187999296) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255332435) (lf 1004417078730031164) (lf 8255332435) (lf 8255332435))) (node (node (lf 116558232961156) (lf 1080953530431176720) (lf 8707709977384637136946) (lf 116558232961156)) (node (lf 9224227824150620029082) (lf 783712100559470620) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555817045) (lf 860278797419986952) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599003) (lf 936859779543466058) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319063) (lf 1135014320159031342) (lf 8707746011679214305340) (lf 1319063)) (node (lf 680003) (lf 7896026213243641315372) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 81370236551188) (lf 7047258181) (lf 7047258181)) (node (lf 17249050817) (lf 129749620613212) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 828743701471100948) (lf 2617319431)) (node (lf 8633913990596238000266) (lf 864770297587499024) (lf 8707836095766389784658) (lf 8633913990596238000266)) (node (lf 123709085573265) (lf 14362001460) (lf 123709085573265) (lf 123709085573265)) (node (lf 15906676909) (lf 936846585403932722) (lf 15906676909) (lf 15906676909))) (node (node (lf 13892706443) (lf 3342697) (lf 8707745999584586399782) (lf 13892706443)) (node (lf 4094107701) (lf 864785690750451736) (lf 4094107701) (lf 4094107701)) (node (lf 1098997070630109332) (lf 119860995244116) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 13724936101522781798484) (lf 1099000917242314812) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 48930482233365) (lf 138551552344088) (lf 1098976173398655026) (lf 48930482233365)) (node (lf 68723839311925) (lf 105563585773596) (lf 68723839311925) (lf 68723839311925)) (node (lf 794719) (lf 936823495659749384) (lf 794719) (lf 794719)) (node (lf 114852675792889672658419772) (lf 1098989367538212938) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2214830097) (lf 13087719478) (lf 9002947960054632546364) (lf 2214830097)) (node (lf 47834057990151) (lf 117659287601196) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274567) (lf 860290894061338662) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 6936642379230459625480) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188959098322862084) (lf 3342667) (lf 882786896999645204) (lf 1188959098322862084)) (node (lf 3154468903) (lf 94567664025616) (lf 3154468903) (lf 3154468903)) (node (lf 102158438020456222074355730) (lf 1008926169741606964) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8855513644349823500462) (lf 1004406083345154104) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422724115) (lf 3219847) (lf 9002839863767970807850) (lf 3422724115)) (node (lf 101717107859607) (lf 12214255640) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 9298113889528636407886) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023639) (lf 107764958068804) (lf 2023639) (lf 2023639))) (node (node (lf 12550643867) (lf 981891931620196380) (lf 7674737348549831868472) (lf 12550643867)) (node (lf 139100906021021) (lf 8265096193911231774748) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709622460577) (lf 1098983321566609416) (lf 123709622460577) (lf 123709622460577)) (node (lf 1153060609204256956) (lf 1062972121565462608) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1400995) (lf 1135014320964337722) (lf 8707800059272789360708) (lf 1400995)) (node (lf 12175256455500754599946) (lf 8265123224305089069100) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9076870068535266164902) (lf 1044940128051331110) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490077) (lf 7969840191345168711688) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 6936723450620822208532) (lf 1335429)) (node (lf 15503646887) (lf 954876383787122766) (lf 1062958370959097926) (lf 15503646887)) (node (lf 61028331806791) (lf 8265006131814288850990) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726059) (lf 936842187357421610) (lf 15906726059) (lf 15906726059))) (node (node (lf 10537279627) (lf 3539287) (lf 7969939277134040809492) (lf 10537279627)) (node (lf 7583834157) (lf 7822257235954015617040) (lf 7583834157) (lf 7583834157)) (node (lf 51132995625029) (lf 116560715481146) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153054011731837160) (lf 1098983324787834936) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 46732801155093) (lf 878304191582781456) (lf 8707836073776157229098) (lf 46732801155093)) (node (lf 94905178124558541550665770) (lf 1135024762163740696) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398278219) (lf 9298167937122211463254) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153056760913527000) (lf 1004421477447696454) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10805813397) (lf 1008913530458210348) (lf 9002956965054864048184) (lf 10805813397)) (node (lf 1581121) (lf 837764092583641132) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 909832138022010900) (lf 1990887) (lf 1990887)) (node (lf 1958111) (lf 122610042765400) (lf 1958111) (lf 1958111)))) (node (node (node (lf 172037) (lf 3440955) (lf 7748434233061047418900) (lf 172037)) (node (lf 10994736881380318609451) (lf 1135024766928781398) (lf 945870277131780176) (lf 10994736881380318609451)) (node (lf 1712209) (lf 12482723892) (lf 1712209) (lf 1712209)) (node (lf 139104396091627) (lf 1004403883919212594) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 774704907479498884) (lf 3490145) (lf 7674674288259443916838) (lf 774704907479498884)) (node (lf 1089973376620322978) (lf 9298140877041540218896) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 119311307530437) (lf 7896161332227578953792) (lf 119311307530437) (lf 119311307530437)) (node (lf 16846332147) (lf 972880879981101116) (lf 16846332147) (lf 16846332147))) (node (node (lf 3691192343) (lf 89620666875928) (lf 9002902918560800620594) (lf 3691192343)) (node (lf 35738222026805) (lf 837755296490618908) (lf 35738222026805) (lf 35738222026805)) (node (lf 51133398294557) (lf 1004400582565707784) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250203) (lf 972888583004946506) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269911) (lf 1597492) (lf 891816086486958140) (lf 1269911)) (node (lf 1728707) (lf 7084387488397454164012) (lf 1728707) (lf 1728707)) (node (lf 893029) (lf 1044957719029415956) (lf 893029) (lf 893029)) (node (lf 17248952545) (lf 134155384815708) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 7231970434992514236436) (lf 10134560903)) (node (lf 4094009387) (lf 1080943082922508304) (lf 9003074072938827055186) (lf 4094009387)) (node (lf 16174948497) (lf 16912449588) (lf 16174948497) (lf 16174948497)) (node (lf 7584211047) (lf 972882534818578482) (lf 7584211047) (lf 7584211047))) (node (node (lf 7600842263877932630150) (lf 3309933) (lf 7748569350945473429542) (lf 7600842263877932630150)) (node (lf 4094074901) (lf 1008900880973791256) (lf 4094074901) (lf 4094074901)) (node (lf 1761367) (lf 119861129461846) (lf 1761367) (lf 1761367)) (node (lf 16980549875) (lf 909834889686761540) (lf 16980549875) (lf 16980549875))) (node (node (lf 48932092846089) (lf 89620667072540) (lf 7231970454783723536440) (lf 48932092846089)) (node (lf 33538661785629) (lf 113260167282716) (lf 33538661785629) (lf 33538661785629)) (node (lf 1843423) (lf 1004418174752014344) (lf 1843423) (lf 1843423)) (node (lf 139105067245805) (lf 1004418179583852624) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 4362346521) (lf 1008913531129298998) (lf 8560262131081817030716) (lf 4362346521)) (node (lf 12027736546106338197510) (lf 138550008840236) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986798663) (lf 1004410480183771174) (lf 7986798663) (lf 7986798663)) (node (lf 3326217) (lf 9002677715489687502856) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9731907719) (lf 3178833) (lf 7748524305053594992660) (lf 9731907719)) (node (lf 61026049810471) (lf 8855211853688846254096) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605361361107) (lf 102266795671606) (lf 133605361361107) (lf 133605361361107)) (node (lf 70926084186217) (lf 891813887665029176) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10134659219) (lf 3359103) (lf 7674692304856976687146) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 981890277923356696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 8265123242996786741326) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 1044942872669577284) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627467) (lf 1134996726765027356) (lf 8707755016679445807160) (lf 12550627467)) (node (lf 139100905906333) (lf 8265105201110486532124) (lf 139100905906333) (lf 139100905906333)) (node (lf 1153045214564843680) (lf 1004393986301149204) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1007735) (lf 972892981051457618) (lf 1007735) (lf 1007735))) (node (node (lf 160532187676676) (lf 981890282822516800) (lf 9002956971651933814852) (lf 160532187676676)) (node (lf 14698537163) (lf 9298167914032467279916) (lf 14698537163) (lf 14698537163)) (node (lf 197919610052710) (lf 1062972118746890278) (lf 197919610052710) (lf 197919610052710)) (node (lf 3440927) (lf 7674728314962298044424) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3244337) (lf 747678908178284564) (lf 1335431)) (node (lf 15637733513) (lf 1080977171206242382) (lf 7969930299621600002122) (lf 15637733513)) (node (lf 100949364644900102929432590) (lf 116559910174766) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250155) (lf 105014769713194) (lf 16846250155) (lf 16846250155))) (node (node (lf 1286283) (lf 3277145) (lf 972858889547218964) (lf 1286283)) (node (lf 1369155862459154448) (lf 8855301925681393827856) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 46734814781461) (lf 131953878499386) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153054011597586640) (lf 882808887433527356) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 83418980840614172431630340) (lf 927831143100301328) (lf 6936804531906789441586) (lf 83418980840614172431630340)) (node (lf 103916399648923) (lf 1135030259721961496) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398212635) (lf 9298240000213807661152) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153056760108089528) (lf 1044943972181205062) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 846764701413228692) (lf 878301994572759086) (lf 1098979471933538360) (lf 846764701413228692)) (node (lf 869299194305118368) (lf 963864884029063212) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1925315) (lf 936830092729516052) (lf 1925315) (lf 1925315)) (node (lf 8658067553) (lf 1062968266563772504) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 9002812830075578630164) (lf 10000343173)) (node (lf 96218878664843) (lf 1080987066810892384) (lf 8560262142076933308496) (lf 96218878664843)) (node (lf 62128917192721) (lf 954868679756480564) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906726061) (lf 882803389875388466) (lf 15906726061) (lf 15906726061))) (node (node (lf 5301723147) (lf 3228003) (lf 9002839861568947552294) (lf 5301723147)) (node (lf 3825639475) (lf 10469212184) (lf 3825639475) (lf 3825639475)) (node (lf 117112149942421) (lf 8265105220901695832128) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880243) (lf 1044940129527726140) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642899) (lf 105564055535640) (lf 936846585202606130) (lf 14429642899)) (node (lf 33539064504365) (lf 1080949679992504348) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057693) (lf 846751503112175624) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732084829) (lf 122609103241290) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1237135) (lf 123158389325876) (lf 7969903270327254335548) (lf 1237135)) (node (lf 1459221259480481796) (lf 105564659515436) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906709733) (lf 1098983322371915796) (lf 15906709733) (lf 15906709733)) (node (lf 3187075) (lf 1099005865245966440) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3260743) (lf 7748479269057321205780) (lf 13355835527)) (node (lf 892973) (lf 85771570872336) (lf 1099008059235991644) (lf 892973)) (node (lf 50033618231379) (lf 1135020364117164084) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194343) (lf 122607492628530) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956873) (lf 3178869) (lf 9002956955159259398182) (lf 9731956873)) (node (lf 1499191) (lf 1080959575597105176) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 123159932829786) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549845) (lf 936856481008582724) (lf 16980549845) (lf 16980549845))) (node (node (lf 84628054252200188107210760) (lf 837759151358033948) (lf 8707709980683172020280) (lf 84628054252200188107210760)) (node (lf 95507501207548606221221916) (lf 123155772080156) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1843297) (lf 105012488011784) (lf 1843297) (lf 1843297)) (node (lf 141304224719037) (lf 114362027835472) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6510092321) (lf 12483584058) (lf 1062952873400959036) (lf 6510092321)) (node (lf 1035945575865442498) (lf 7896161321232462676012) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577798375) (lf 936839988334166054) (lf 16577798375) (lf 16577798375)) (node (lf 3326229) (lf 8560054936911655288840) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2885804043) (lf 3293521) (lf 9002902902068126203924) (lf 2885804043)) (node (lf 855780147877691534) (lf 95667175669776) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605092909203) (lf 7896071254737473241142) (lf 133605092909203) (lf 133605092909203)) (node (lf 8657969261) (lf 936853738202202168) (lf 8657969261) (lf 8657969261))) (node (node (lf 12013723795) (lf 117658683621443) (lf 9002857878166480322602) (lf 12013723795)) (node (lf 31339772813337) (lf 14227767320) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106603545) (lf 8043744303011894837332) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577798361) (lf 1062972120760156228) (lf 16577798361) (lf 16577798361))) (node (node (lf 51129237069845) (lf 819749701120606252) (lf 7969903268128231079992) (lf 51129237069845)) (node (lf 9298023808194401632412) (lf 8855446047466539712540) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 942181) (lf 1004400583371014164) (lf 942181) (lf 942181)) (node (lf 2105595) (lf 115455097012306) (lf 2105595) (lf 2105595))) (node (node (lf 1315106070263595012) (lf 13826023502) (lf 9003074065242245660740) (lf 1315106070263595012)) (node (lf 1712331) (lf 864786790262145070) (lf 1712331) (lf 1712331)) (node (lf 1908967) (lf 860285396771553322) (lf 1908967) (lf 1908967)) (node (lf 3195173) (lf 8560172030501967134728) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p33196 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10be2ae842e885b157421644338aba10ca179c39305e50bde1c982f685f30e4c17c4483876e120a199c39106650cb61c8832c86570e44195421983da0862127c1ef049d0ad60f882b4857307c415c448b876e122a242c3b709090f961d983e489f3156c27c44f78ab613da27ac55b09e90bd61c982f4857b07c415e42b783e20ada15dc1f1057509460f7825087cf0ecc1f343e387660f8a1efc3b307bd0f861d983e089130edc24444f18ab613c2279c55b09e50e861c783a087470e3c1d1439f871e0e7a296c5590a5914a62ac85288a4f1564293452b8ab214aa2b9c5570ae515c62ab85708aef155c2bb537787664dda9b1c3b726c54d4e0f79352a667078c99952a78ab64a9a978c1f125e14ae61c992b8a71305749c3c8b50fcb23ac3f2538581fa04c23fac7f503554e0e01c83c0a67b4cf41e0489591722252416c8eb10594e063318696a1a31b441e0885511c9406680c90d0a6ff078c1d2537d8fba23929bdc6370c82169a9bcc79b04fa07229bbc0650bda0f9a9bac0d1019a00b21e0c3a9078143362a787a70ad1407680e8493095a12a4835501da03a128424e906ca03b425c25a91f2a033406480e84b521994066250849d20314dce1ca80c9026547d625091f48fe3212c3f8537182d61ca422f8520a6df1cc4196456d8a9e15b21e4c04107914db632f865d0b4d4dae2a781d30a7a15a292ad07123f612548fb51fda14a47f424f9254a6d31e043c48764a1bf0ea401c811f267a0f02868d02121be127c8685367876a18842d3432f87220cba40dc83f10354d9607e8488a6c715642ad84828bd717ac2f3879aa6c308f41964487876e03f4243535f8e620cba97ac7ab25e94d763d783a2a6b70edc2435359919a1f5645787d4a6af0ecc2f083e286630e44198535587221cc419853538c4202541274285872a0a129a8c38f03c60e7a9a7c5af0be94d36140934b8cd6199c2d343bd87520ef21d3c7bb074d408e2d783c09fb73f6c811815321d54d263c4877f0e3d4d1e1c886b70d760cca40cc3ad0c1e20649a2c08504750f0e2da83c290ab22bc42a5343a542047a3eec8af0fb94d062dd933f910623b446f86d0a67b215c3efc83f0fbd4cee2df85e3260d4ce61c787bb03d60e8a99bc7af0ed54cd63dd81eb07494cce1ba93318f5e0e92997c7a107354cb62a787a3087e15aa995c1e707494ca61d485b5077d4b8e2d9803325c54a462d99290a64f204c3fe53258d023fda991c8210fb14c8698387a90f354c7e1d9855d0ab60f9a98ec1e926054c6e38087110f354c660a984ad023d4c5e0428238904323b441051ff8b7616dc8ff5315820e122a174c38b05d14c4e3e9884ea62300d41df530f8766017c06a83e6856300b493c82b105e94c362ad927b005a05b40e4530b91664c2647987eaa60f1cb439585a6a60b079c981c0c901d54c061c787b5060e0e9a97fc38f074d10c62ae80d508614bf642388b7917222da97dc1e701d54be602180f900594bde394816b06314bd632e879a8aeb155c2ba52f38dbe1da2978c6c5020e0ae2977c2cd096a03bc09052ed8b6207f2975c5db00a60f62974c1fb25cf01bc972c7ff0fa723bc3e952e385b209840ff52e181f64b7e02192dd833a04a296dc64d07051c8646385f48e3b1c843c0871ca5b31eac3b252d783f618c496ac8d510014b4e44788f90fc14b463df884ca59f09540fd52cd8e8e12cc36952cb8cf24b26305862ea58f0b6412c81fea58b02dc0c8819703914b0e19181c8a5830efc319885111ab23a446a52bf8336038c05b52bd8e921b4a95dc67b0be51f1e3e388e30da54ae637c814505e9219643288ed10991f163e288d5256f19ec31752b58036004c03d52b38036004c958c0e500f54abe2dc8039096a0f0a956c68d0d0e1e6a955c4a101e20482954c5bb05ba07fa953c6f9028a13d2952c1d3035615a43f988f911614a8e09092a190061f6e46d87daa53f1bec382879aa53b131c096529b836206bc142879105ed04ce3318284825b04cc00a812ca533022c05b45798aae15e231ac6ff0e1e1e6a318c6350afa18c234fc0f902511a6634c87830d3d4a5e3058632a51316042f940f981f203dc0e444318cda10c2141c39505051dbe2ae866d08691db63b6877f0edd49ae0f8926a800f001c00192889023157421847cf8f9e2042430c8af10c1216647688648f7f1efc42c481391da204a94ac85b10cd4a4e001860d04714a463a48632a51f02dc011812891131f1c444528d800e0004945c5cf07ad23262fa87c38f86232242dc7c310b54a2630583f0a50f21a447488869017202c477882290330fc43e5c7cb10314a1643288ed11a14a0e941820a90db23bc405427f872a09fa3e5c7cb10d94a0e40588ef10294a062628824901323b4404482587620f2240bc82511d2205a93fc79f0f4618aa93ec0fd097604c293dc13f028600b293cc141027a00b21d2c38f074949de39781710a5149d634d85bf0d3949ce07d82b8a4e301dc03c802ca3431a0c34091a0a4d703ec35d82b8935b26b49359270a4db49b416782bf225149ae16982bf226126b61679272926349ac4d6828f126149c6938927385b20b148935271a23e0b2c8b0526f8d021a0c8f151518d021a0c8a8526da2460b148ac526b85220a6c485526980ba01840e45267808604c2932c49109464262931c1df0735) (ReplayFast.packedGroup 6 0x20be09d86e9035620bc174545d807a02daa2dc47109e94cbe2a7850102724cbc2b640db82ca0e240e781870fda1fa43f287cd01b60562a27d44f02ea0ad2a2cc04f041950e63369438a8af09fc0df82f8a89f4bc4a2782b6a8ab187c1275453821e07340c454518e4a1d4a3f3c15f0fce20ba9d7d3af031d20e641c8188a89f1b0c294544d807e01eaa25d31900f505b60b68125033e02d41bd544985464bdaa23c2a3063150fe09d943ea88b03ec15a5443828a13daa20d3410ea150fe2a983890dd20a8c17488310ef950f69ba8284a8770edc1da8526a873035414254378dd20ba2a1ac01d025150c61fb9430a8671b3408c90a490eb1fdc43a54318efe1e0ca17c52b285b06e4408542b860a4bfca14c7810f065072a13c8f5031520e63f78838a757059439393ab03151fce3f287f2a84b23d43a85423808602da3f5c53f0fd5450633d9140a84308fc141541f837214aaa0dc20f050209fc3c8941aa83b083c142941b837e0bdaa0cc5ed00ca0f929f2c36527c9505e11e937181aa4dc2a0ac5f528271f0c42754118f1e1daa9fcc39127f1503e8ed9061096a46a2a06c1b901d54e8639793a0a8171324412540981f604ba3ddc7bb03d615daa03c8a3116550163f78846a8074f141e053a98f5a4ea29f2d3e9047a0e940d681b127c950063c593b0a6571ee499553ff847a4d52986c0a326190c6e0b2831aa70f05cc0e4431b86920c6a998c1e7266105862b6938702c14ff63c087890ed54fee32d841ca7f31cd419793f78d7e1e6a9fac7b907494fce2fa93f18f861ffa9f7c847116e15b29f3c16f27cd4fb602d807aa7d715ac373c3490dcd15ae29f879f0ad54fa611e877f0f060cc40dc93b0a7cf08f49f2d3b127c71e2c198431b8e4e0c6a9f0c61704954f7e2e48824a7bb1edc9d453db8f721a729ecc20f05ee06fc09953d782e24e829eac56d270e057a9e9c7c311a54f461008226a79f1eb49c753cd84fe0a14333824ea79716f49e4c03b278f0eec0fe93c5900e215a9e1c39b271a057a9e0d27905ed4efe061841ea77b1cec29646458c8a169a052c0a5013200b29ddc13b09c14ee632586988dcf059429f81d32729195e41088bd05521b9c32b88c0a76f1edc9c753b5802a0ae29d9c73502e60acc19953b1847a0a0a9d7c7ed0fca05729d6d3090fe94eae3a988f58fe223d29d4c1e50aed4e9e0b8852aa74b11c429253a38cb210729d0c3f70a554e7e96a8632a73b05ec39d852aa73704440c4539983a615aa9cbc0c905054e56985818aa72703249bc5391a5fa15aa9c7c1e908aa15da9c6c7e7108d14860b3872508be14829bcc66305054dc63368282a6c311542bc534d9112214a9a0c8db11650e9e1c783a6a6770efc42a87f89037206c3fd532f8f9a22c298cc05500ae072298bc1ab11854c462dc90d0a5eb23142c452f38cc60a0241dc83b11754bbe08386c505754ba6008801d02614b3e3f2815e8e4316e439052cd872a4de2962c04325890ac61c982b0a54b153c95252c187524b02963c39526994afe1699340a55300cc9745255a03a495294dc03126314a2e2d992cca4c715449b85023806a408a47ec72d25e92066042881891f70e549b048f983da4cea47bc387265d0f0e1d483c291e70ea498848f18c1e4c5a477c1b3253523b61d5928a91d700dc95448e98b764b1a471c03d257d22e601c92ee915f1ea497948738b624b3a1fac3ad07e915ae2a7856a87a70eac1e943d987560f62175c38b05d50fc61d683f085cf0e2c173431787120c5a425c38724c50e6e1c3839a877f0ea41df43bb87520eea235c3af08d50f561d583d487af0eac1eb43db87560f6a233c3af08cd11be1d7846e88d30ebc234441d8aaa10723fbc84b0fed212642588489077212c41d4831909620c20d5c8b903551fbe45c87ee907f22e443947e791721f9a007c83f001d201e41f88068faf20fc3eb47c9915e1f22456c8af1159228645788a090ff22bc43f488b915e222a449c8eb1125236e47988f0914723cc451483591e620d2460c8f911811f3647c87cc911f23e4447487191f221c2419c8f9106520a647c8828918b236c47148ab91b622aa44fc8db113d20f646d883c915323a4454487b91d221ea434c8e910d1207e474881e913723bc44d487991de21e240ec8ef103922f647688bc8f7b23b43de488391da220a3bec8fd0ef9230e47d877c918323dc3be45899182162245fc8bf0b1122f645e85888ff723142c447f9918616220d5c7f903551fde3fd81aa8fe71fdc0d547cd8fe606aa007c7cd001d1f263e4800e8f831f0400747bd8f7a003a3f5c1d30a9e15ac45988f30fd605940c488f10e4e1d4445888f910660b3418c431587120c5218cc38906310c6e1c4831a8a43154429044df8aa6137a270c55309c110862aa8420883f155420f43ef875a0fba1f9c3ad07e50fb61d683ec88db0ebc23645698a9e15a22b2c54f0ac9159e2a78566a4cb12ac93250cd83be43329b7c39126dd0f261d883c8a6bb0e3c9ae43a783d60e9a9b3c1ef26cd4d7e1c8935ea6cb0edc9b2532d83ba4cb29a2c60f26894c563629314a55f0ea4957538b83ca15d297bc38925ed4bae1d592ea82670e5409952818b864a02140c39505010a1e1ca8286886b157421a424983de0922126c1ef0499092e0f7824a8a4b156429243fd876a0ff2939c1f124e5)) (q (ReplayFast.packedGroup 6 0x87410f803b0b7a558469c8d6f24d634cc15f8df2aac316f41c98d2f072a00ec2f18219003a0124008821d077e215c3eb880700e207f4a9d812f2ae655842638157057e395aab9ce97057e39a2ab8c59d04a155be12982552a22382aab6c0f12ad155ae15f953b1af955a61c8839329fa0af435d8f8caacf1a9c36855659c1654ac76b5563806a0f04989806eaac3087401d85bd2aba557ea7881faaabb094c12a95111c05556e10e803b0b7a3604aad880503fa0b24a9d8e34aab721541e084b11d11556643087f8aaaf213c3e1934e9b2301bc03a805102a23642aaad53b1cc154461c88393072a092ca888248aaa716c42de8ef4aaa30e441c980fb0579553e072944caa9b214c354954b918a1b42aa1c03b2a8607f2aa2c05100e1525601b815129293ca6263871e9d470e441c7953b1d4638f4aa282c505923c0474e8f291b1555263b1954caa671ae407e84c126b53ca63b1819d06f93a8e1c8838f2a9254cc16282bf1e521714aa58ea32a9b09a41bd4ebf891a0f02758c011003a04ba751c03b2a2e3afc7518e6d0e1a3ad4a0a83c1091a124437186b91d61552e01d95170ec63afc7518e6d1d721c3475a84a3282a0f02794c03b2a2e3ca47df85cf28c954cea9d95171cd254cc730954b0076550c0fd554b87220e3c12994f31bfe0964a608e38aa9300eca9d95170596390c730954303f621cc12994f31bfd54f6a9d9517059600ec7218e652a7a551e12f81faaa8b0b2c71e55438ffe55063e194e4aa7f0544038551daa2e38f47218e65007654f4976551baa2e0e441ca95332a6a54ec732803b2a3a1654a9e81fb04a6096ca8d553d8b9e1ffca97c7c32575547601d839107260e5410c801b00b234cca9781fb04a6096ca8e553b87220e4c1ca9539856e0ad42cb9537803a0862a9ac39107263c046f18e3caa670e441c98e431bc63ca2a98c08b04a1351ea8b8393072a17342e7821900b2351aa97c80510aa23caa0ac5cf282954b61c8838f25da07ec16482c504a636e46e98ec4aa570e441ca95298c420254128552780660b2c9764e538d521a9c72b84b71ca554963de87fd03f9548e2d893f325d954862dd82cb03f9547e97281fa8357155406181aaaa3b09246ff551b849637fa944c0ef05924a22a8cc88b1009545e1c983952a2b17b40328218aa2700dc1688151251154462ca801b0431543e2db81ff2a1b4b5494b550b82ae01c2a84c5cf07a5541e271950580b60f92a81c0850c1e0fcaa80c05b256153fe0be873d06fd53f61c88393020e1b1415e54fb808e4a0240bc003000a08ec40b82aaa9f31a74a7bc40b0d2d53d61c88395299553ce1c8839527c152f612b830f177952de623828f180937e62d592b69bc71aec15b4dcf867630ea6e3c023025d35d639e86e29a5f378c6e38d2f05920b141658d751b9e37e46f7c19d07220e3ca5c812c9ba706741bc4dcb808e502a697cdcb1bde1c546e58def044234bc0198de31b8e374c3858df90b761aa494dd4cf03f9379e2e188249ba753cc6e98dcb1bde088469780331bce20140fe85bb296d379e24685c30fba531c6f382211a5e35d4a5e929b296d53ce6e58def044234bc01985bd1be753c40fe4def9bde16c46f98dd300764bb4a78c80529df21541df54ed96722cdc19e8b409be737bc2d8840d1be54a2608f92a125d937ce6f9825f0cf607e440087ff11aa1f0c944862ea9d7173c02883d8a9d300dca73c11f254207f2a72c5cf269d538e2718486a9c3138c2f083e4a9ab1acc07a846a9b9753546e554df807e537626094db81fa04baa6ccae915ce14c457654d78b92130c1e454d587260e3ca69cc3115c60c0461e54bf807e131c9ef540b8b92502a6f1c39107260adc97894450d76378c6ba8df909420b7401b85bb03fa200c46294bea9a307fca67c6d1299b231440154cb81160922a64c4c9298f011c41254c58b920f22a61c6a90da153063b1837aa97f0e441c982b70d421aec3688df8a97b0e441c980ed01de0ad46e354bb8b860f229b2c6b926c952e636f837ca96f1c2c6fc54b5869e23daa59d4b3187a0cf461b54b386860d3c64954b1867a04ec37482a305fa0ba447b8829108152bea5794b1199210f455454b1887e10e455054af9556332c21d8ce4a95b00eca55c3bb29534f140fd447f8b2e0f8c23f54a783de07b4140447f88fe13e2a52c7b10c0e1a5a9fbc6c327ed528e82482dd2321508601693752841528601b81f6a93f0a0c14282410426169aa4ec78109ed526e0f484590f6e15e29fdc0c327f552663c087910d2d525e01985bb05a6525603892e503f9524e027803500e24c4c1de549182f61cec294548f8f521b7c38d548d8f661c6a062c0c5018e00b2a45c7b3271552260b287270631521e1b69354a90b1ecc2ba548386e20e92a40c6e902760baaa3fc1e728ef0c2ca3b547d8a7e062aa3dc82d106d1c8645e8720a8f3201c3fd54778f6a4bfa9d5c349275520c641888baa5f3022c0f792f8a72b10e45b0475583a6059c29993950ad118a63148754a8eb051427c53d583b24f52564c531159151ce09b8139175d51c60828101039151be0eb834f0f420c0c1cd546d872205bc0e4546b8efe1cd439c92750b4d51a633680d5086550de09d9436a8cf20d442154638116518aa32d415077d518e30b824ca8c3022c126545f82de4d7a9ffc16f27fd) (ReplayFast.packedGroup 6 0x1ffc3e18d6e9c8700bc69795171c853a362e780510be601bc21e83d69ab300bc6978e8d2a56097c6ac8f070c1a3b72783c3f1005e34bca8b8d911c853b76a9d8dfe9d1b00bc69795171d1a390ea9d8e429da307e496a862e9d1b00bc1f88d2f1ab2097c6c8860b2a7639226accd2f005e354ea9d8e4c805f0fc42d8802f1ab2354c022840908063a341d585cf03f61ff440087ff11aa1f0c7688e231e5a3d7c3059297117a1d1c3598f711ea6172425e88249da3354c01783f10b6207ec3ff87c31d1a3564204840d1ade3daa746cd59080610242068d53005e0fc42d88d2f2a2e3c8c7868f070cf2182c730c62f2a162362711c5cf1c1f19e42f94d6f8b9e35926a9cd590772354a6afc5cf0be9356601783f10b6234bca8b8d591abe3b442e781fb10021ffc46a87c31cc2102c76e8d658d0617ca6afcd59005e0fc42d881fb07e216c4a784d59805e35641f885b1077e215c4038d2f04a6544401783f10b622e1ca8b941525da383c751825b2a593566ab78d2e805f00bc01d8d5384be3562017c02f07e216c46a98d4710c6201c0fc4d479a5e0fc40198d4700760004a8b840d1da210142058ed71aca3b726a9c02f07e216c471181f8805f00cc01d802f057e0b2c6af8d531a82502c6b74d5f970e34bc3c38795043639c46af8e97297e1c7a711c03b100223547118e6187e216c477d92b70c1a182cab24e238ffe1f0c3fe87bf07e234bc0198d470b62102420192bb1a5e0fc40198d470002545c7918f6b1e8e359620983d6955f055408f43f1955e2e1c6b28fb9251a16dc7468d2f07e207e440088d50c661cf41c9839500b208642e695171e3a0eac3fe88bd0b2e162c10d87870f2a54ec73086a90d663efc7c186e309721c7a6b2ce8d1c463592746cb871a5e0fc410d8e8d057e5552711cb870076103477a4d65955e2e1c0fb880510aa52a420692e4955f2e1c697825304aa4f4a1f8cb871a5e545c78e8799038a0e541c78d65006652a41f88fb9081a10142058ea31dea10d47a08f6511e6104c60e8ca710ae201c14481fe87e32e1c69783f104a6096c9e943f1970e3594a5483f11dea23cc42b8807006607ea1f8cb87251a52a469795171e3a359401983b90812100c7b28f4108262abc711808504b654fc1f84aaf9a5e54440568aaeaa7f21bca85c80703f552a65c395530b6e10347dc53d3aa22388a972c3bf1de94a36306860b1c4654ac7a04e538826001c94a928c955f2e1c77a8aaf08063d0260cc28b052a3062557c7991a5e545c0e283e9086a1e1c5c386250d2e3bd478e8d6508123d94340841301ba2aba71ac5cf0be538a602c944c9b2316ac2e786790be64f4c3174d39aa82213a699c2930536304a694c29305362b6a5c3cb871a5e0e4c1ca85e304320124008821d043e354c6af8d330b7a16ec2db8d5903ee201469c87d51b1634a46c08dbf2502542c6d34d599a5e094ca8882552ade10347144d399a5e2e1c1c98395043a357c6998d390b6e16f410f8d530bc6086402488051ab235042068d6a9ab31f54a9f4d39843a357c10f8d391ab2394c97294a09abf54ec6af8d81059238d26afc2d12ad5356610e955c9a6734bc10f8b871aa634cc0fe4d53806e00cc6944d339abe2e1c6978393072a178c10c801d0022087410f951703821e5440287dd10aa364469c8d291ade00dc1df8d411a664a0427b8d5902aa047c24684951aa6525635c935aa503170426188249a6703bc07895691a653646402885511e634bc5c388050faa394c1c983950066178c10c80492a2e52546c88d8b01ba10246ce4e5387260e5401985e30432012410e955b2501357e5c38d2f043a357c01994a91ca607f2a54c2d305ba3602729cd5f100a215447987d5072634bc1ca80330bc60864024821d1ca64a06738806f081255e2729c803118a394c6af8b871a5e0e4c1ca85e304320124a4a8d8a9ca734bc1c983950bc6086400885c3104a12343648d2f043a1e1c3ca871b0b860e4c69783950bc6086400e8011072213ec41286d10d420af47294d5f970e34bc1c983950bc60864008821d043e34e469482d3006e07f43fe88051006220c3ee8855118a4abc6a085c32ac2209424684b71aa6357c35380f125561b4c29c846c970f34bc10e821f170e16ec94094a91a8234e401d82d31be552a60199281170e16ec6978393072a178c10c804929520b4c0fe880510021f5442a88d500de23ccab780dd1dba102c1ff8efb1dae3bbc3a39296a95300cc9408b870b7634bc10e8e712aba52a4479557981ba39faab9c7472a1d4a066978393072a178c10c801125022e1cab0cd2f0f0e1e5410e86c90e354b063a392c0a97b1e1c3ca871a970f0e4c6978395043e178c10c80112ac2006c5c38253038a06cc204840d01d602dc0ce825d04be3b125c3c3931a5e0e5410e81b3043e178c10c80112ac24a0400e81c50f0e1e54204840d01d62e1c05a812b09921c6a5c3c393072a178c10c801b00220874a8880b7033a1e1c3c7876b07222e1c7368e032ae63a24749874d297955de3a6950eaaeb13240974b87872655d45c3828f14920c045354b8787260e545658301170d55d61ca838f171629b41498607178d55ce1c98e9724d638d2ab0d5611a5e0e4c1ca85e304320074008821d1ce23c04ab7926b1c7a0afc738838f0252067405a8e9d07322e62ab0cd2f0726))) (q (q (ReplayFast.packedGroup 6 0x362c07782c9006e2e1a0fbc2c9006e080c74e8c0304ea07da601c0ef170f123440287dd024206147774203806e0b24077802f170e202a0c0cd2f005e06041018e3d1b1630b401b82c901de382c6a38c0304de202a6d6c5bb0d5207f41548d6b90421ff2405cd6b0ffa07f42bf857b0552202c1044d6b901220846b54c0398063ba46978e3d005e0b847388dad0e1a3c026d6c4b31ddd2e1e6168b86980736b46978e3d05920e546014d479a5e38f46c582c9072a351c6018dad985a365e705826f005d360601b85bb1c9207f26a3cd8b094e3bba101c1811a5e080c71782031a8e36046cb84b1095e128c6d98dbf0e12369a6cbc2031a8e36046d684ab096a3ecc7d487091f25360670f8dad005e17442de803b095e128c6df8da70e1a360417082bf03fa1ff44048d969c3f16f401d82c9096212ac25a81fd0ffa20247d98f930e1a00bc2e88e8905c2365e13782089a8f30b46bc84b11c3d080e61682031af230b46ff82c91a8e365a724c391071e201440187dd118a0484a7f86d29b2f0e541c78c3f18060a245ce4d47985a37fc16485bd00763972616c26329e9080e616802f040635f473482dd072a09bc6014c2d840608d42de803b1859302e15482ab05c20c440c5940511ed08d616582c91b7d080e2de803b07220e3c6a382030782215c40387fb04a6096c1bd87631b71080e042802f072a1ac46cb82c901de08d46058c030b7a00ec1d482032a49302e1c88393072a31e460582311759365e1c8838f2a9239926a3cd470b7a00ec7248d97059239ec7a3825b1ae939ee1c8838f2a91351e35884051b7239942de803b059230b6a01825503fd08d62de803b0752094c11a4b978076096ca55436181ea0d823fdc5bd007607ea358c25b0d5908d60ff82350ff91ab62de94ac86c31acc23641819a5e060471c8e9d1b0e00ec2de82c903fa201442a86ad1d8a0f0c1b08d86835706ac46142a58b8a1b8a11ac02f07220e4c1ca8c331872300c15282348d5b361c01d85bd1c720b240fe87fd07e2381c409802f04aa09bc47884051d510d862588eb8840b00bc1c88395040a080c3fd87bd0c1201f412842a787220e3c5cb8b9906762c8a0c0cd2f185a06046c5427584a60964a7a8e0a830334bc71e82c5005e0e441ca81811e1a382a0c0c0ef006e0b14a9583f11a8e3b5c77d86090b1a16741d685b703fa1ff4403882104ea1cf40c04275805e0e543718f010d521d243fd82a9040a301a0c0c037058a34942db826103fa1ff440188011026208441e88d50302382c76e8d46830303bc0178385061e183411b823b05560d841b182a70c5a09dc13a80810d5a1ac43d2818105c64c5a72ec2531aeb500c0ff4c2d872230b472e8d7d058a30e41878d749cbb0e441c782d7187230fc19c833b173a02d459e4c2d985a38be6be84b11cb9380e3068632985b00bc1c88393071e0b1478e8d75096a12c42558e0305c230b46178ecb067202d45ca4e039d2616f401d8e2f1cf609840ff880111aa380a749c3f11c3d39ee7e28e930e1a3e72701c60b1c0538be70f952b1e9a3cdc3868e7a9c073a5c7178e030e1a387274bc6330e7a351c2c6859d0dc63a5c7d192b70e2a3efa6bac5bd007635e4a7a83f11a8e094c6dc86090b1a16740ff880111aa4a443198d751b7d3c76162802f07220e54786c30f04de2ff2783c03d2a0109ce017838504e209cc98b4edd8c1218ca765c39107260e3c6168c2f06762cd26d1c51708d91f3e3e788569ad708242c182a89aa720241054d2f854234bc2de85bb2a6934be6978d531ad6368c7658edd05ba00ec7834edd9d463efa765c03b1d960b747834ecb807653f478e83c1109a215c42988830fbe201c4558edd1d461c547d194fd1f1a3c341c88393071e07f40fd82d704a60adc76583790d420dec0be846b0e7a046c7d985010a953b7601d8edd03f93c76255849f1eee1c247c64edd87220e4c1688edc9b470e441c982b729fa368c7518dbf093a16746a38d7900760954a554f0d81da55b2783c1fd100a3b8e42a92ae9dbb378c74b4ea387220e4c6f14d6b9aa635ac6c54e8d8c661d347774e4389421a9c95e4d6b806e53f47718d5904a607ec40188c5100a1f743fe888301e235ac16e84a10d4e4aac369846d0a723bba6b5c2a12a693566017839529ea382c12a826f1719354e1c88393288908d610282351179351e1c883952a6134be1c88393288a34bca7e83910726354c6d18d47093a378c6df4d4780760e441c98395056a0adc011859d04a2351c6bc4d539a5e00ec6a992ed100a2154957803b25da53f41c883931ab2378c7c64d59900a215424f83c09aa734bc01d94fd07220e4c1ca82dd056a0adc011859d0d7609447178f8d093e351ea0188729a5f0a841c883931a5e5114a9a82dd1b1534bea7e8ee3075e00bc2e8839107260e5415a9445056e008c6c586a10b3a00dc12892ed1c161ff445e860d0c1e3bec2028ed6970f09bc70543f187220e5430b9530805f34bca9d8d47170e00bc1f885b11a5e38f4205951d2a7a546a6a3c409170f34bc5c382532a2200bc76e8255170f00bc6978d5307e216c47218b87006607ec3fe88050ffe1efc3ea87c31d192e1e6ac83f10b622e1c6978f07006e35ac6a38863100e07e42068ea29ad700bc6978393072a39946b58db900b255442cb82189e0f0fc472185b103f6) (ReplayFast.packedGroup 6 0x3c8426c8403081a10247a286951ed2145c6784e9181e63bbc77c85c91ed603cc7778ef90b922aec7488f9b02a60f246b44e919dde3be40798abb298a35a438681511d213bbe0798e7b1f0e3bbc24b8fac882f105c2b1877ca72b014c2ed83d69f87398c359846a9ddf2aec2ab855b0a26333466885011f352ba63538eef255503ce7e1878d0f0a15640798ef9272a3e6c7d68ae9096e3e1c201840d1e8a3ef43b293c78a2e1d1c6714ae995d24e563c9878509f61c5a7b2c5590aba104c28b8b6695ab12149b1801d0b2e4c7a079cfc301e6123456a40f380763f0c7b286a701e616e41e08853118a1b3c7d685170e8e4df67a284051f793d967e185b90782214c462855b0ab23e1c1db93151cc61aa416586d081e73f0c2dc83c110a623142ad855901e63e1c1db93151cc61aa47b293231b6e0b34368532389763992079c0f31f59326e09c81d90a021e7c9c4856881e73f0c2dc83c1109a220c353846d01e236dc07680f30e7f04b4058812e81e73f0c22e83b9099616e41e086a710a6231436884fb0b720f0442688830d4e11b407880f31576119c09c836110a60b4c991873f0e963b0455d85570ab2337c0ec853f02ba1f843f28833108a0c64a378c9b16ba0d9c6565323918a16e436752e590ca0f0a95ec60b110e2224434885307e6000c1e152b780b64c7a56ac4b5093a2b546db529d8fbe046a946c5170e8e34227e6c60b0a2e0fb27e2c48526c63efe00a858f10493ee625e8e7a9f53156c2ae8e2e8f8f1f1c4294f838872341a7b5d4c71b6d3d963c287930e2d3c7625f8e649e031674245429d853a215a587c5570ab22dcc68485331a192c2e2ac855d012a18841fe44dd8d760aea20cc4dd09b6106c20c931695d33e6c572c5570ab6144a56ace651f0d03062ab855d161e2c2c21c8b10817f02fc06087bc95772b5455d8b0895ab3eb42ab855915762b0c57280b515a92b965748f011d820d645724f019f5a155c2ac8abb15863c0457382551c4e067418e8db70592398a780c25f1f7a3c0412a8e269e03094c30b8aed8116093a574cfad0aae156455d8ac315d236dc0ce8aec95ab155c2ac8ad50a622b5a576cfad15762b9c7e182d91d812ba67d68abb1f860b74573c5570ab2536255dcf1d1b6e2b9c57282c91cc63c0455d836f0d760adc1848aec95cf2aec0be8f1d1b6e00dc39e8fad1f8616ec25982dd02461f7447286d495773c746db8fad0aae15647b28fc305ba2ba4573853315753d9678e8db71f5a2b941648e631e9a3e1c24d86df1583155c2ac8ac09ebf145c5814f4d8ab6156472e4f419e423c8e2ad85590aba0f7c1f0859500360ff278ecf011f5a3b742ac855d1e4604b42468f410ec64a7426084c91f7a3e6c7c38ef90b6e136401d83c11e42213478e88831e8f008c00e80fb263e398c2ca836107fa145c7a24f419e463eb43c687850ab23f0c3b28043080a04a47a280fd01f63e1c731851705962b9a796c6510ec93c8e0ce8f018f1a1e14760876915ca3c0402182c51cc603ec36f812e9e3b15742ad812900220f82780c78d0f0a1da45728ec105ae36da777d37d0da52de63c9871895db1e143c9871916f22b92561cac315da2c6429f8b1a95db14cc29c8b1e95832c34587853315812b967d685570ab22ba457385310a5e2bb436f8ae496f33a4476e81c30ab61e4c2ae8b7905a20afc6db8e63253a04b49358f9b09823bbc17b4b799d222de41678ec096f33a440ce8b789ddf4ddc7c384d91e412de61688db696eb2dd42ad855916f13ba6205876496f3344c2998b7896eb156c2ac85310a7e2dd2688c5071137226c4274cf18aae156c2ac855d1a1e344421c8cf09dbb156c5804ecb88163ef2754d51f00e93a5e137820a9d2703f42454e89a9de2332732c55b0ab2399273dc6b926c5399607e84849cbb0edc98a4e4985ba07f271cc84f0f86215c3eb85cf00a217cc14c806e9c5f016c1f04e1f8b5e52b26ffc7ad27152db62988b6c9b731cec0bd83309b67114c9ee4d8b83da0892564d39516ad2b0e5618ac91589361e25e83c89b0303bc35482cd023e4c8c1554d7da82617ca6bcc7b3271d35ae029820a9a8f0b2c16e8fcc98171a9caa54c038e8e1b3a5c3c46b00160f624d0c72f0a4920362d58e2327e207ea3a0c6ef0a251ac62e7805107ad195e2e8945887e30bb415c429d8fbe047a13ac6f928e909ce07a82c5055635ac0ff423584160a7c40f880c84074d341e041f780760ef20c0cd2f030207dc101823504e60b141648d86846b16f401d848d1afa38e416b93c6840707dc0c08d2f040608d41394203891a0e441c78c2d04e6552410142738b7a00ec24693c6846b08d46be82dd1cd1080e1018db905923992101c5bd00760f0442b8807040635e412d87fa84070b243588dfe83ef06042468d2f005e0e441c78e3d1b1600dc16480ef03ee0b8c1728203185a382c13a83f11df6096c0ff88050fba04840be827329723c02139c0371a5e38f407782c9185a382c12d81ff100a1f74090811f039a200440f8803118a1ff4410860d066a34940178385072a0e3c35482ab0da64a2c18883130e82302c0c5827313421fa432b829c87e303bc164826907e23c043548d8087e30e441c794c084eb0e441c785bb0b6e3c04aa48efa840738f46c582c9006e3a7410181fd0b6e3bec1f88e0b04b25282101ce9d1c7a)) (q (ReplayFast.packedGroup 6 0x502aa09d4030f8a155c2ac855d098e333c66f8cc7092e14ec7708ce30872191c67054038f8a1714a6453d38f8a02fc9e98fc5080a103476d8ee71de6145ca0184051db6225c2d8840b1dc2104c76a85f5119e201c0fe80331f523512a05c48f1dd9500e2ac855d18b533ee675853b19f54f4e93f80bea583145c67c527f8b6237ce01d8df29f8b130473247c5817e349c2d887c51b7a10346c7803b077e213c3e1840b1b4235962d88d648f8b02fc2d8927f0f8a370c7e28d9b1616100c6bd8d8f04b636c401d92c09f8b49fc3e28dc31f8a02fc69385b1075a1fe442a93d31b4210246c793dd80760efa9e9d27f1a4e370c7e283ad117e235433c862b0e8e36c23e2d27f0f894df62ac855d011a0ff293fc60b0c1a366c5858d7a8f8b02fc93f8da51cf612f42468d8f04be16c43e283baa4ff189405f87970f0a156493f8d8f1b62100c6cd851708121a546d0867919c149fe2d8803b077e215c40395469f8b156c2ac86a70d52369472e8d7e9f8715747c58f571e6a3c4c33c8fbd8826332a7d6c3031f3705749c6839a9f0f3d2c28b8f8a9ed7102c7984f6988163d8a7a3c69d0ca51f163e288509e8b1fc43be4f41804604c2790c55b0aba17442e78db69df3013c9544bf197e22cb2777c64707052fc62ab855917ea14cc5f84ecb81f604a2749c41327293a462e8804f0415398e2d881fa9c4f156c2ae8051009e36de79393771bed35de30b824e9ad30b846eb4d278ab615742e885cf1aee4ddc6ca4cf98ab215742098cc699e3156c2ac8b87896e3f125bac4c515c92aee2ad855d0ba2173c6ee93771e1521d643a841c9187161c2c08b86912f156c2ae85d10b9e22566eb93771da9147628f851d262d19f62ad855d1bd64ddc78b46738ab615746fe93771e55174e2ad85591d25152e2e3882489c3156c2ae85d10b9e37b49bb8f1a89b7125c2478ae51dd9119630b8652882b155c66843d18b92531a1e7c51706c103ce35d80fb057502fe74880f30a963e6c7d684b91f0e0f447b483ff1e8a145c1e88f6907fe3d146788ef901e63a442a58f9b098e36dc01c848d077a2134441885915762dd409c84b91f0e03c41d48d270aae15342ac846d0b0e1aac20a80bf07e6020c1e784e1112e337c0ec87f6879f3a4424680f30a963e6c25c8f8719e23be42638db700723eb41de884d110603c423683a910ae2dd420a83cf001e1abc2bf858707a23da455d8d270a9a020c765841790a2235442988ab082e15142a181cd0e8a106220bc1d924fe106220ace91091a03cc2a58f9b09723e1c6788ef9098e36dc01c83bd109a220c078846d0b0e0f447b4885907da0ffc7a243d199e23be40798e910a963e6c2638db700723eb424683bd109a220c42c84b91f0e03c420a83d11e8a145c209846d0b0e0fb21e8ccf11df203cc748854b1f36131c6db80391f5a12341de8415109e21e4426888310ae2aec5ba813909723e1c07883a91a4e15345858e27082e11942c183d1079a11b4007851b00fe1fdc0ec81d50885119620b8cf11df215642028797086e1e1434a8e9101e6152c7cd84b91f0e2dd42638db700723eb424683bd10a622ac4268abb027203c41d48d270aae15342ae846509b6151467b81cd02fe02fc3fb44db8ab215746708439198d105e6788ef90ab210147de85b51616389c3068797086e1e1434a8e9101e6152c7cd84b91f0e2dd42638db700723eb424683bd082a136c427887910a622ac426888301e20ea4693854d0aba174c23288bd0d5e19f42b184170efa19cc67c467d8aae15342ac85431a321d14339877c8ba7136c2c185d3079a11b428c877d0ac619f422044159d2203cc2a58f9b1f5a12e47c38f21082a145c7918f44882b3c8442988ab109a220c42c8abb16ea04e46788ef901e63a442a58f9b098e36dc01c8fad09723e1c07883a9091a349c2a6846d0b0e1abc35584e1112e22547918f4507da0fcc05f84150106230c3fb8563039a1512232cb751d2203cc2a58f9b1f5a12e47c38cf11df20ea428b84651e8a2c2c2028e271f7a18342da88bc96eb33c477c80f31d22152c7cd84c71b6e00e425c8f8701e212343cb878516ea3d1420283ff1f7a3da434a83c3109a1efc441846b0b063d041e98bed8aae156c66c843919b52dd66788ef901e63a442a58f9b098e36dc01c8fad09723e1c078848d0a2e11a444488530779152e7d68e91091a03cc2ac855d1dde21344418b750a962fb426080431f0e13647908f4702512fb655d8b750a023bbc42b87df09f633c4748855b0ab236dc26683b7262a398c74880f31576155c2ac8bed021e1b7c637853918e92fb60778cf11df200e4748848d1ad1152e55d8b750a023bbc42988ab10ae1f7c27d8cf11df23a44246855b0ab205f42a2854b17da36dc2668039076e4c547318ec181de35a6164812097db3a4407984c1033a3e1c76085170e9a4df25baceef109a220c42c8e91091a03cc6b484c100863e1c5f68129033a2dd42028f450a2e11a4233800d0b0e0fca5f6c0f31d2213047c3848d01da03ec7e14b759f7a1e343c285570ab63b043b5874d04c2345c5f680b516e93bbe6788ef91d2212340fb4d698ab213ec6788e91099a156c07986b90916007455d8db702a635a401e92b10ab6155c7b4856119b133c674880f315761e5c3c284bd098613247d68f871f3636dc0a98d691f52) (q (ReplayFast.packedGroup 6 0x4adc3c287930be249fc76a8719112f1e143c98b9f0e3d1fe60788495155d13862d88d6527e207f211dc5cd0ba2173c11d8b79256e376444b8d4b0ff2138244bc5f10b9a17442e7823b16f24adc70487c5157615ec9e98585170e3da41678673091a132475386bb01e6225c7a3831d1e422e5c7094e098ba2173c11d8b79157637645bac2d109c3086c2c2423b8ba2173c2708d4b0ff216145ba8e09157615ec2f882c905961f1411d86731e42372c44b825f29591fe615f8aba89c32dd427d87850f2617c438f8b7509f61e143c985f10e2e138455d86bb05ae17442e785cd0ff2300e3cb81c71bb23a9c17682b9056e007418e8283043113862e785d10b9a17c43e2823b09c219cc93582ed295513860198f2116ea38242bd858304be07ec40188c5180613825bacabb0b9e17442e685f1282a19cc5ba87c500860b2c16c8d4b01f604a40ce87f91d4d2dd62e785d1282a2dd43394d4b8ab615746a554158b9e174433e870d0b9e174433e8abb0386156c3c9855d0be216145c38673282a1f1426382bf1ed24ddc17b94b9a4d63722a0ac5cf0ba216141688aba9ed32aec2e785f10f8a0afc1678e4728263a9a5c3c2d315752dd616e8abb8b9e17442e685f115763da433e9415112e1fe46ec821b16f22e1c5ba87c4970f173c2e894b90ce63da433e9415112e15ec2c1855b0ab200c40fe8803118a53245c38c5ea993128436854c1830a1d2c57454b98b9e17447b4867d0e1a2aeaa0ac5cf0ba25054a5c848d096a127ca5fc6731cf6317aa5ccabb0b9e17447b4867d29721c3433954b9a82a00e42bd858321a150562e785d11ed219f455d857b0b0617c43e293230e1a00ec62f8673093a4342a01d4cd03f93da62e785d11ed219cc40bc4fb102d3da67048abb0b9e17442ab855b0be23da4a0a94030f8a1324632850118c152a636f8382a82b3da4a0a94a8a9571fe46ec54a98ba2173c5bc85c91c1215ec2f8803303fa20143ee87d500e2002ca0594c90f89505655d85cf0ba24f4aa05c037023d500e0a98b7927a73ea498fc21b1bb13dae75393771ba13da644b8e090af64f2275fc8d50c5538262e785d11d7e38243394ebf894a1382704c48d0b9e174473d8c5f091e13826e2c03b21a1352e72393771b912aee55d8d278f2617c43c2871e98bf156c2ae8de526ee3c4a5cfc4c30f0a1e4ca62871895772aec69380370af607f440288550af61e142ab855b0f2617c42898719091a130c1e0889696f3156c2ae8d4b26ee34c255dc5570ab623a4263851291d317c4445c78516f1205e36487850f2617c438b47f98ab615741ef45858ab6157473c93771b9908ee39082090f8a02fc2e685850af617442e78673080a2aec11d8dd91b924c7c024801b00b634c401995270ffa20143ea885500de03643fc8dc5010a1ef407a8de51e3a399475f88968ff3010c3c681bd0c2e099c1279299033a0cba11dc043017e1e340e3855b036a06f42ae93770476185c133808b049e0cbc0ce92990816086c075423b8b9e391c16584051576160c2c08e13010a1fe4753830f04b208ec40b88130ffa23a23fcc5570ab209a40ce84e104aa2e845d1853316451c8605f87210ba208242e786730b061f1407d80430ff24b742d880fb0f1a06f4198944505da37146e8825905b207e440188c5025e123436847f9808602fc2e885cf0ce616142e685b101f6185c5cf826701163764127931f063a016c6e88d3105b200cc0fe880510aa04bc246840d2046225a390c0bf0b621f1407d8f4d04121e5c0e387211f22010c2028f5118be04a4097819d091a3edc28b87f904ce0a14a3147f99d9e3d347c883af0f1a06f471983310c1e096415d86a1117a1fe43fe888b03f600142364c5f808603ec3c681bd05da2e7ca0a94448e431f1407d8797038e1c841769273288a165c62f831d0506086400892dc98bf1f1417694450f1a06f41988b9f84ce3daca3147218f8a03ec17d8f69008604a405a8f4d0f8a03ec05f85b10412518c62f80fb1e9a1e343c281bd00861014094819d06621da415d86a1081a2e7c75983af0e412e7e2ab855b05b209647048acd173e2e8c3a58c9a8e4316c47568ea10c1e1c82704c2d904b22e9a62fc78d0f0a386c02186a7025204bc0ce848d1c421da470482d90e96101470a83ad0ab215743698c7318be237c1f588bc9ed7022c02180fb03e20bb493985a3042200b27b4c797038e0a127a3c5c50f0a1e4c3b18f290dc508263e280bf0f0a1e4c9e982091e8e3a2c15f82cf1cbe3af407d819d1e52499a7a3c40d1de600ec7e28f8109c216c43868f9709220f0442787c31aca3da2104d3d3017e16c43e29403080a0824a058edb0076125c1e0884f0f86101455d8d651ed5082605f85b11f8a1e143c98ee700760efc426880929261c7c02185c5017e1e5c3c68785037a08243b1819d04d20e0409480fb0666102c30b8f4684133f143c681bd1d660b1472a80f324d60cc416f82ed0c2e099c0458de5049a17441368208a9273f14263870d1d060afc1678e551d66504e07d819d24cd502e2058517280602fc2d885570ab615642ae94132816337c66b8cc729524ddc1f08fa90092524c7768f5d1aba10ecab154938ac214047708de129263542a54c51728ea13642b08f10a8eb3d7467c8f16a8b3010c3c681bd01f603cc016808b282b4b74198540b892e) (ReplayFast.packedGroup 6 0x394c76d8b0b26fa3834304825b1b2103ce2d88e23119e201c40692ed04b6098415f8e0d1d4203cc7204721890a00dc12f880c8d5f531c3e2446389862b921ecc5f107b21f12079c31d01e510661648d36830712146388183083219cc01c84628cef0b440fe44638b5e0f0442787c3047617cc6b7867b1eae102c7c544198b5e17c43e294932a85060e24285f1030611843e282090e1a131c74a8419057e0b3c73394131d91118601c85af0ce60f0442787c3047617d220cc5af2a85060e3868182882f22f4304937c830716bc11d85f103060f643e28039078254bc42743d9898e2b920c1c4850be2123433984970f8a010c01d81831d160afc1678e5f1c123af20c1c4970b5e0eac11d818307b222f42ad855908c2118c63543d9909a0efa0c1c6090c164df479f411b890a0eac11d81c30f2617c41ec8deb02361f1499185b11bca060c20c86770e1a0bdc9358dc90d66105c6eb803b041207f46fb87fd1d4e22f220bc5f102360f646f587c52646379420c84170cef37f424c8dec88330f646f585f102361f149918de50b6212141d5823b083237f435386770d5e375c01d83c1109a220c45e8ded0c123a9c9be8df71bba1c841e78dc88d5f37f49918de50f1a1e142ac84c5080610346ee8ded1bee1d94946467791d210661ec8deb0be2046c3e281830b6210649e48dd6883317c41ec8deb082f1c34a6b82288307010c0c18dfd05960b646e48dd101f64b720c1c1c30f261c346e682f7057e52e208dcded0ce612145028dd7007616bc1e0885111aa215c3ef884d1106216440b8de51806348c2a68b971bba145c234846d0b0e1abc1f983ed0106104c6f0840b1bee105c08d8183083219dc3a2862a972f19cc5028dd7007616bc1e0884f0f8608ec1ff84051bc2383c6fb4a058812205c6f28ded090a378496084031bb9230e2098517198d205e33983d91bd633c46eb85af007633c46eb855b0ab20edc98a8dc9102e12e46fe82cd0d52434240bccf11bae156c2ac83b7262a372473d93631bfa1a8416690d087b312143c2855b0f2617c427d83d91bae230c33988171a62054c57f8b0109b2379425e87169187156c2ae87c51e3a100c6f28ddd09b2331420984091bc10f6624284fb04761e143c985f10b5e00ec5cb87c507b2379473284c10e2d0f661d5855b09b212445028a07078221343df888311860f6445e80490d4e1acc6fe94591b912e5e5cb8dec9807156c2ac80f101de379472e8dc8972f00ec24285af0ce60f0442687bf0476155c2ad8559172e335c66c83d90a6601240288b5b1a6202c45cfc0ab00f52e5e01d84850b5e19cc1e088570fbe155c2ad855909b237941db93151b9203bc7608b970592437a5cbc50116f3043c6294ad580020f0240bc485102e37f42018ddd0ab615642e48ded1b0e2b546f24abb91d64c9c478414b85ba0b440a58dfd04363a6a0a5c2d10296535c3868e7482970b4455d814b1bae21d610d8e7482971e143c985f10e3e1724020814b1049053e11e9486829712f4242814b043637920a5c4d90f2e071c10d82851a4637b42ab855b0a9a15642ae8b011842331466b8cd90296053c061865b0a2e146c2b0887495ab136428b8cd695770b44743821b1bd519ce2468ae5091a19cc73d88971f6e12b47cb48978966129c7d346738ce62256253849b1ef519ce7c084951f2d161616d94c08927156c2ac8ad4890b1214339889716f200cc2d8823b0be222542498abb03fa549c16e82d31a961c842c24abb8b6208ec9f94895806616c495d825f0cfb233c4038e628927156c2ae8db6890b121462f83af112e2de401985b1047617c433e87c50926082455d84c9112a408c42b884f0fae201c3e18e630be64aec14c8e2700dd2aee2f887970f0a19f444b849304121a5c2ad855d15764ddc793867b19a52aee2f882268cfb19f42468abb1c9119f644b8b79172e544c2c2870d112e2de45cb95130b0a00cc2d8855b0aba17c433e81532512539c6a582d70d762e7c9bb8226973f2e7c44b8b790066376460182ed0b2a0adc9be830d063a3c2c709887304aa4c9c9a24485912e2de4019855b0ab217c41db93151a9612143398e7b1f8a123425c87c52512054c33e44858ab615641db93151a963c44790848d096a12149b18fbf11293c8644b8b792a4e200c46282cb0d5216c43684f11912e2de42ad8559076e4c546a595271006231416586a90b62124c3684ea78c12182c9be8ddc912b156c2ae88949c13067407d8130892717c43e2855b0aba12347328c5f09264ddc7048ed5092e3c6a704c5f10f8a12347328c5f0aba156c249937707a219cc24c8f1a892717c43e2848d1cca317c704867309263926572867c9c1317c43e2848d1cca317c0218e091bae125c6f64e09891a4f7a638c4b91cf52e5e07880ef172e317c3628d4a973f156c2ae8f6a96eb4a84a054abb891a12b424a94be912f3ea444b8f1101ca3ea444b8f110aae157422d8fa9112e3c443cb87850be253da44bcfa90d061e1421b85f10f2e1a746ec8abb112e16542ac8b750f8a3f149be8c5f1e363c2c28b8c71042e086c9358585057e352a5bacfa91bb200dc5ba823b09c12e5e2ad855901da03c42458c5e970f0674a114abb9f521e143c985f1263e1c62557c0371c91225e9e98585256e08ec2f885b1155e0b4c33988971daa00eca324aafa7a6))))) (q (q (q (ReplayFast.packedGroup 6 0x218633688609b4719b43cc879709d236dc00d80d11b45429e3418681214d4246849867b2121536638685caa9ab102407554c997362efc1818ad0a9830c745764195832a02da947c043251d51ae2c6858b28d54b0e0318da3a79a4b0c13f48619b6e0f7c00d80d11b464f34191827e901f203c43092eaa97f300c1c154b98b1e29b29f7c1df27dd1096212806507c5355e6ab8a6ea95b115498e54ab88aa4bf60f4858d0b164c7497e549f81ba558a9b0c1e926c151663cc879705720adc18f80ff03914b3ea2c8a6e975f13ec0eb839b27de21145d792cea927022c13f54898362066c94c827e975f04e409b8baf0a1e2ec2a43c10f290b4e242b65483822e0572a3ec19d025951d63cc8797033a1a7a534ca6905362e62a35d30525fb03ac065866ea19b433497e884aa7df1e9c9f7884aa6b34d6403754658f161e0c107876514d9518e0f392fea59b01449f94a6d84f61e2c3cb87830f220dec1c1816f033629b4966545985262e32947c19d251d4f4e5c68291177d4ebe08781cd275d29b69e9833294cf299c149829114d9299e5c5829b14cd510e0558382a867051410782f6a843045c59453f3806a4fcaa0ac05b26ad504e96888f2a7ff10ec5ee53f380de4f9e98988f2a76b03b40944ee38f161e0c1d2937f060a06b40f380b7276a0cba5e4c0c904fd209e0dc827e85570c341558ee3104d2ef63c18bbc97270a3c5c94bbd8f221c625dbcbb7069e0cdc5de4bb7976e0d0c5e453dd8192078407553238b1e16342c5878b26460bb415c801d02e6086413d8330a7a703fc15c53838d062f529b2c05b07c535f66be83bea677112c337532f8ba217ca993c01b04994c8e3c5832d065e09ec98fc09104994c563c587830ed53b462db8ed084e71acc13952cb8a225212960d4a728414aee9a5949e905f154c417416183b2058295bc78b28d54a8e0ec932e8563168c158458589361612707c5ab1c1d390e16d8e429b5b0b2c6d652a18b564aea944c037251118a63ce8628a51b074ca3e4dcd8a8250ca3f5c3430fd517762ee8dcc984316f46104b978a662e5a33bc0370ced052e24d814aa4ff16bc9c14e238b56388a93bc5ab2595437e1b593e68a4314dc29050d18b7a4f7210ac7b925fd05060a08214a07700cc7314d878b92361a81ac349291140ce25d94e2a0470db49ff456b83a615aa7e2c3a92045212e3d3884a98e3111c6384fc384ce518a7dfc4c126c93e5e288948a9ed7156493b4f6984ba095487d49ed9ed23dac4f6833b12ed3dae19e835512bd3da64ee89fd069225827a3c25d04aa43da790c37b070605bc1994f118b5e23ca574c4a115d13b062dc83c09d4f4f341244e8b81f204c2724c03f025d389e37c94428bbf17742ef879a9bd7078ca414de58116021c1414de199be2a9c21d8cc69bbb07942b94dd980c60f8223fc01d027e11fa6e8c61907f9373630885bf0b4d36de2f283e29b471e643c8855b028613dc6bac05f0391085610a82f69aaf0a6414d8bbe9a97352c16482dd2289352e84a82cb206934c669882cb059241fa698d03305ba44da693cd2722a60b7481d4d2785960b248544d238aba032c0e4494783ae05724a2c945128e169a57ac8a9110d2b866918ae1187e043c57a4ae1823204445704d23957a2ce408b8b5099f3117c29b909899eb19942d34c7187ee31aea188577035a06c42958c5f8f162042627c0bd087a196420f4c21807635d2601c7830f161d925f6c7a90e2d0e8e0f183a2972f059c0e9818a95d300dc16e8ae891d33d445858e3288c31aa4154411b8aae156466f8b5d0a7e338a079c11b1f72121407984030f2e1e142ad855d0be21034204869508c23d8c7c08f3f1f6219e420984d919e9118623087970f0a17c434a83cb0ab615747e184d90a2e33145f68f3088c3156c2ac846109b2335a230c7970f0a17c434a85570ab23e2c7ab86790ac23462079c0f302363e5c2018f3b1f723dec28b84850796100c79d840928e9052e0788da2823703cc24283ab047617c40a585af08c21f141048fc511d2046c7d08f7b1cb600ec359933b0c12182c9be8f3a823723a42f884610f8a3f14079814b1806121408d8d27043616bc01d83bf109a215c44187d7172e55146ab8d3709b25352601c5af090a155c2ad94e5119a215401d83c10a0613fc66c4b978922128c7c04a05833a022c131942291d317c423087c501e6046c93582ed1a4d21d607880ef1ca9205e2ad85590d72122a390c05900f51186230814a8ce733342808cd087b31aec1f8414b81e6155c2ac8eed07b219cc0a58d4502a62bfc5818b050dbe2c242988ef282970f64079855b0ab21c8477386b9091603b433985b1006e052ca73811b1dda055443a472187b2052c24280f31dda13642ad8c4e87b303cc77684850be21f147e28ee709b23bcc2ab855b0ab2336466b85610a2e3b841ff8eda830700dc95181fc81e7060c23180f31dfe12142028edb08163b846388ee719f2145c77940f38306118c2d88c711dce046c24283ab047603cc77083d90ce603c401b825f03f61ff43908e0d07fe3b6c04287bd009201446a28745807a4ac2390c03718e23b9c12f81fb100a1f743fe8b0b1db6182c45e86a10d66390401b8c711dce03c43908ea105ae04840c28ef28e43022c18e8263056e083c12440f38306118c24285f10e421f143868e7501e6) (ReplayFast.packedGroup 6 0x86c5e4807900d2164c2c8858d0f321e2c3cb878301ca038c0458aed24e205cc0e4813524f603fc19795012a1613ec2bc4c7f8cda03642d48605044e0804108827b1dc636dc88d8033220e30be02893591c69305e5368629084a095412f83e70b1e16342c587830cde032c53e8c7f03ce0c141d29459182b01e42c6858b0cde032ca30947521ce3154164902894fb10941f38605044e30545404a6d8f060f9ca318629084a095412f8a6d14fa089413d820f21da32c41808c8894fb29f410f8bc90b8201dc06485930b2216343cc878b0f2e038ca498aed25f249c40b981c901fe0cbc8f38c5494db1e0c1f3946318fd18a63148c2f07ce10941468297182e0c2c53680e51ffe32ba536c60504aa097c12e858f044e29b413d86dd28ca43f260bc30b0b1a162c3378c17089e3ffa71cc0e528c2444a63fca81084930be31482fb084a0a5c2c587830f221e8c302830b0612401c540866d1836089c034936502c213ec28187170dc232a20b0c16127aa04d409b8139185e31fc08b84f70a1a31f260dc66d04aa097c2d482010436084413d8ee32a8a36dc88d91070066102471c8f11220530562c6858b0cde079c10d844b28d518a62128297051a09741f3858f0b1a162c3c1879128c6181438f8719045a089427d86c90dc21b74536866f0c52305c0f4844f1fbd18a614b828d18361e740ec90070c524d042b64a6d84aa097c12e827b041e29b487e4629982a306c29d8628a013518c5405007852e10e4a7f866d194d3aa60198ea88fe71fcc0ae4425884a2f52802c7a127853f7e06f807900ee164c2c8858d0b161e643cb87910cde0864274927124f20bd477cc103039113a606584e8884b10941f38ef91fbe0a443d28b8d0cda2f2c0c78bd308724006568822105f601a43c1879106122eac09b93d509f6140c38b86e117993f7e7ef83e69fff07a43c185769ffb1e643cb80e525f2424277cc3e7084a01a43c1879128c6181438f8719044a1b745688bbf29922e6c5eb82910f4a46841a78b8d041e2eba464c30306022e52274c089011a348c274842e884b2f544648437084a29f25c8c291172123261f392fd119220565e98439179619b40658b8d01d60a4440a47d58bb60f6a212c3e7084a08742e185c10faa2e341488fde8fab0f9c06c85a90cda3ffc3ea878b0f0654c47fe876520061d1c5eb47d580663be40fd88050faa2154037804900a236dc47990c89fff3ffca9890009fff3be4a9890ce91931814212c58d0b16109413682910cde112c4644fdfa8fe2efa464c0cb01d620560f38bbe884b089c06c858d0b16402c99d83ff0b16109410085a904f6205433d88c91fbe401c47888130ffa07ec01d84091ffd232601981fb0ffa201440987d500de014488288f1240520561ff85a9201a3b8c80290132012173c47888c91029403601981fb0ffa201440987d500de014488388f12409402e06c8b8d044e16a433682111b6e403433d900aa01b4924806920d220300cc81d805125cd3fde0a282f69fb300ec0fe4d539aa61ff26a3d2c31aad0f9ea978d4707ce3f6412a825f153e19b4a9f8d47061619b411183a704f652bc8894fd99a8e0f9c5ea4ee39fc209ec7ec4d478f06512c95a937f28b90f9e6a3825f259e55046a3825f259e351c33d868104be16a480595310b861704136858f0b1a16a42c5932523e200cc0fd87fd1002202446a911122022bb4045827b04463fdc1f38ee2a22316a430686330e8e47aa805c26d044e402c13d8033222207ec3fe881311e2488c201953123d9351e8f78299051a09546a38a7f0b1e1634336845b266a0e9c0f58305251e552411385c12a8d552613d827d2052516454282c921cd351e8f78299051a29fc8f7829904aa163433695450b82170c6a394af266a4a3caa3d1e71509351e2d4911304f6351c86d5545844e09ec88995438d06446a8f7d1ef259e5506336953f88b654f618583a6a3df4b3c2d4866d2a76170c8f78bcb087a29ba8f7d53123dd54ee185822caa6b0dbc3b555318076557a317c60d0c5e4a4e46888d91026201c94981faaa5f4b0ca974d6b8bb635aaa97cd5717a954b60e8835511ed536638a94d8aa57059ca1394509a8f4034a7791ee8343351c7eb82c91fc9063e3c1938e831b06340d0818eaa4f00dc0fd4f458a9e3d149465525834a06228f3d1e705ba0b2488e94c122a9479e855902905962bb418e903ca19714fc2b5930b031d3fde8f390cb1fee01442ed820aaa3f1e7c3f5551d87c6034413f551b8bb6014c407820aaa2f32c46448301160d544e0b9927094fb18141164a5994b2292c0878a7890c3218414b8299051a29f28c6d1a1231e19ec8c653c383ae4f0aa85cb0719b654042808ce4aa030cd46588b0703ae057c3f2884511ee212c67493cf19c94b0ea7392c2832b02240ca544ba56a00f40ca92b50f321e5c01e88e328952a0654094ff852e0a3460954f78e7a1b4aa78ccdb19ca1404583548982f60cca989d31300e90f9e336948907cd524e0669492a9df013c9f954e785320a5c54c5489a6ae0044a44530fa7de342a6d1ca5705162b7a60cca8d05163012274c06309d20f9254fcaab05163092540ccb1051230923aac7a70ea9218660c8a9f05122a021f3c8611b460f9a961caab052a32c21f3c66d0f321e5c1f3930f00364b0a848d0a7212148fe91f867b2481)) (q (ReplayFast.packedGroup 6 0x1a40ac47c188e613d2041c38d10e2030c9df93fb0f9a014404187c0975f0abc9e9947f175d11de23b83f70a49479e0218128a3431844329515183da07c4179511d8c36518288dc78b0f061da288bc1cd0ad222d445987e5261254940ae4839a06a0d240b2883896430a445904f9b971e0a445e04b999732355e1488b8499eb19a467a4baf855e2eba5dcc791131d0abe157866317a90abe3c182af271e2ee23f0c3030fc12ee6157953d1aad1f860eb87e0919f0bf4467498f8a1a2ee2447c13703b20bfca4348298db21c6a157c2af17a51f86087834d1f35137e37481370f161e443f087e51052223c42282e909be51bc150845d17ee1b5c36342af95a2263c88882ae98ff0bfc5cc498f98fe199c335866d02c21e4415784fb131e140c6ab8ad30b4e2f345dcc473172713d4278814307c50abe63f82af119205846ab8b93177123264648bbe97732b4c0ec8a6711762124333866b177e26249f785a7066a2e6c3c5878328de2f5c36b876895b70edc1d984f0855f199c33581610f22083c18482f31fee07c45df898915b62f3c5cd83030b4e0abc5dc8501066e4fba864c1f1076e1b142d34c7f8cda265c8648bd30f462b4463f91118a022f3a63fc8ef175631fc17f8b9a98ff51dc3c1830b07420cd40f18b2718fe2e6a477c3052856083c47750c98cda265c333866b02c21e44864947f28ee0c2c0e581af03c6445c5e987a32221445e9b283e30422088a888c54f09ee13e427d83b70ada26145e58ad1175629bc59388b10b4e0e2c09b80bd08fa1f340b38bd0932f2f4c21c8bca932b26544cb85a6a1930c14a1948938dd204ec3c58791112620b486451078a060764088938926d5441635c8716964716dc0fd498f876e0ecc4cb84f10a02263a569c1ef03da2f2255ccb23159a2b4c08c8ab8a20749ec27b50c989be50dc22e82a10d8d304e60982892191304e609828b1531439e5c6828f14dd433e321900a81af035c0e450c994fe0a54609501386de1d9a806c08f0499402e22b8698a00f097c80347258e4a059c3a888f591ea0622803c25522251fd641a87f4a0031c9c18b4fff905a0ba27f0c25504be445a71cc34f219905860b08e390c02400271cce3908ae0582771c2551fc138e67718e3902c229bc3318a99051229fa0c6c11103193b8e71c81610cc63b8c5df828f17193b8e14a828b182538e60b08603200e3b8c5428ee314a23f7c0b086031ffe38e48054fff82c2180c7ff8ee31551402e3c18ee306164bfc0e58a5f20122ab2771c1610c06401c7715009821e351a771cee3051605843318add02c2180c7ff8ee30516198c6118fdf02c2180c771866303aa0a2c6008b31021e351c71c8c269dc705843018ee3200f10dc800c6430d313ffe32184530d313b8e7718ad09ffb4e242b34ee397363b8c5938fdf83c651da771c1610c06190c34c845317a63b8c71c8bd69dc7043c0ea8d469c731b7460b4d4786b6432a681c13b09bd2cfe6a38d03167d351e087811118cd340e08b8b709647340ca108b229a07043c0888b9c98ff07642b688b32612043ca4281a5030d29c621f8a709867083c1124b35860e1c62538c43914e12cce985856887cf2cd40888c3282c305841f385c50b7e305a532ca6505162cca60dc05b085d305e3c1879106161c625d7d2cf04fb0a3414c8a7e831f09f457d416182c2063c583427d852a295a0c7cbaf02c209f41f38c17052a306c0c78aaa983716fc2e287910f061c5c27d871905f60c240348ce518aa32243d3834b026e4f0a60bc16119612ebe0b08bd482bf4b4c0af4acb8a7e0d5486641619a8e063c565829702c2401c657416195960a5c657827d15960a5c03483e70b7e17142c587830f221e8c38c83090e2e0bec27d94ff0cda4d940b08af295972b2c5c9cbd315b710e49e9866d17952b2e1f385c50b7e09f40348bbf0f4a1e2c3c187910e320c2438b82fb15962b5c5d18baf069e0cd43b48bf695971e9480047d3826e4f5217cc1b705f11f0603787d30f81251e1a593ee8fd71e9c9c8884a84fb09f496183e70b7e18a411682fb044e083c13e87eb0b8a1e443c1871709f632c420592fd01562c1c62a8c8919ca2d8409b834b021e212c9c689468fd709f43f594e694cf1e8c2b647eb87ce16fc116827d0c52089c107864d29724c8ca55864d052e19b40558caf194e30f45a78c9319661e8c21c87ea902b4bd4369427d97aa355c5ea827d08160f9a13ec62907ce16fc113827d045a0bec2e287830f224bf407581e10e2e13ec5df8bd3102a2c9c5cd88cf869a4fba430c86114ce29dc5c98bc68c532a049e98bd4884b2b3c565829115b10f9e2c8858f0f060f9c212825f0c52233c03b8adb0192305ca3181e7060a0e94110821b28b22f245838ae301ca3ff416491512285305e3148425182b305c5834adb8b1e0f9c2128629119e29f40f3858d0b1619bc065878328c60c141d294590442095412f94611c72550c60a4a7d94fa0a3414b8ada94fb2bec1448ade919f10943148a7d07ce233c3028226982f0a5c57948cf84be095460b866d01b216a4100821d042209ec7718db7223600cc88380750fae233c60d8e34982f19b411682230b820804108827b223a3b8c6db90ed292e01448834a7d884a0f9c3c18a7d201129b62808d028c530f9ca3f83e7182e032453682fb0c52109412a825f18fe) (ReplayFast.packedGroup 6 0x519c18b45658f3e14ec366872728821592742ce871d0a0722abec6ed0dd6169aabdc64929494dee3d8937b0dd61b5c38c55798dde143438b54638f6a518aab6c7a32ad955be3d48764aadb077421f856caad71b5c5f640758dde13da039c075000201ca6f3c0451bcd55a630a83fc9a5317a43cd4a799a5229e2992d419050a19b49925565a94e00b49ba805905090a1e0f68286aac3145c6704a6994d22e92aafc6b9090526164c28989005955762cb9104aab7162c2ca8652aaab0ddc328876caaa7184c3295475908a2104416883328ea0ba2aa8c78b0efe1a5aaa4c5fd0c064c1aaa3c0f3017d551630381238f621a7208ec123000a0472574c5bb15d1390e2d98e42a3ff18948ff4a5d83aa29723e0c6f30f8111fe379847ea74f00cc9764ff78e5e4e9a37cc6f91fed517e1b7945e8a3b154428e554399ca33842998b60aa83039434c553f80b636da685d255203a12ac248909c94db29b46854b5199762d442998cb8aa4b533436a48a9915221426f9c5bd1be52c4643c88d30c6129b65368b11162b13f458a4a6d8a0629b240dc60f103623c24cbc99717a94b9e2d8805125cd2cce0e981111665544e26f8b06a9ff16eca7f500f895e4c42801c1ef04d53fe68219055093a412a7e9cfd3096a127c8cb4fd3a2d612848b24fd19ff23f447e9849d1fad3fe67fc84b5093e403a7fcd00309423fe2a87c6a90da5542e35386d2aa03336427f8b04a9ff013c97350c984f64322973c03325ce07f2989c8f3006a4c4a9dfc1f1277d30263628c08a78b00dca8751ff8b6a47fa98fcff523c646bc01a8f11278a4bb2562c4e30a252af65628abd263d539e84c849d20dd532628b8a0aa95732bca558cb0a97316f4a7754b78a662822a55c439194d525e1fb842e958b2af40eb81d11589521e11e816f06d60cc23a9c72702ca1d4a47ac23d06da09aa3a9c8f50ea520ee2b5883b063551d60d28318980330f41478c00a8e701ec113546ba5de09d2a32c05304194e6e2a0939a98470a4c6004a8d8526308a53dca8d14f52d561a0834316a932961ad8ca4a4c31a0c340926094bb075c0e68a5ca7f7073408793fa95bf10fc5834a8d95be0a6c54653bfa77e00b2a2ec22d28b30894390c03d0e414cde1b98651266d320607d91e69813041c2444adf9812320253fcadf14fd515e2de95308fab014c3ea4a93807a01ea53dca8f14f62a4a604c2931811512e14789f29a6724bc1488918951b0a3c6064a7b852229ea53cca8d14f11eee22387ba9a5352dc14d829317fd2a365468291150530961478af2957709bc55d4a7f953229fc5554adf9a66309253fc29114fd295e52b8d29149e0a445254a5795f6295c1478adea8672944583829315b950ae07e84ca915f1d341b143e7915e0f9aa10cc23051e2aa2612cc25051e32c2a06c60b1da14fee151883889bf137c58253d38682324a991c2a30a7e4c8a9dfc7990f2e03fc77c539182ee544a9c6c7a507354e260f8810324e14dfe2cd85a10cdd4dae09b82e6a6cb473433d91caa6831aec15c4819861e206281ec2cb2079019e0638066a4b709bc6b5447588ea13d291fd23f0d061a0492d4abd83be074c0ec8abca677315c629853118a14c9e30d8250a64b17941ef4c85827204dc64242b182820ac2881cadb22052d3619b834d069e2d328f7c1af23dd4c8e0878838a63f2be40e68b5297731aec5dc50cb83a6432a952c0fb24cd445e1a68b6288f71e2c3c885a30d8e11ec0164ffd8f321e2c3cb87831ff90226044808703910c7e081831f0569441602f83e2a193186c1265029854650da240c4810a513ff62f582189a8f074c6a34c17a7660de25e7c1ad28192ee686484d0976300ac01493b326d92ebe0dc8332968b0d5c1ae8c489667140c29e8ffc95fb14cc0b392a4930f14fc599928c915f043c08b8b4491270a6454844df88722bf2157c25f04aa40a208ac53d222d04360f781ed03e2515a041cbaf01064c7c08a8bd302c22ebc04186070cbe19743c18791021a4c8c38c410d95a20abc5d7865f0cc2020c0b08607182e0bec184810d17721e443c186d90e2e13ec5df86d90f162eac5cd8bcf11262114425946f066a22bc5eb408382c20abc5d786070f061e44041931f09be1c7c08693b70a26181c4c344df95a2137c27d949b17a5137e3038c1705f60c240868987179a4edca398bc517462ec45f581d7022e137c0ae49878cbe19845e987830f22143c8828b92810705841578baf263e2b4432e86610cbe261c2af86070f221e0c38f8513264a305c5e684fb1192020a992c79102824ae40a28db7219213e24c3cbcd130e38e62818ad0930f2b4460b82fb06122f34041cbbf0c0e020c21b8b9b0d3238e43238bd681071e9c06c86610caa07645e58b8d130e2eac09b8082821b197c32e810ca63f05841578baf21ce305e303865f0cc2197460b931f26471b64086531f86161e0c1d087910e3e51dc0f181af035a305ca9e8513021a1e4436b86b9070213e49a3932707c50456288949a821b26244c285a68107140c2a7856d290a4f54458810d022a020a985c78b0f061a243b252fd83a20d341cd52f583da088a969c1dd087615b271cc53b1c71439e8738bbea59f165c2ce866ea51f36dc27c4baf975e2f52924c34d12a5488e196931f065d480e3cf810f0a7e445a8f7c1bf01d547b61a080daa3d7))) (q (q (ReplayFast.packedGroup 6 0x33f60bd93bc89cb31ac9428eab0882151c039872f0a4a14ac0dd848d0aa6153c2aa8cf308fa13943978a1d1436153467e870f0eca17743cd528598d615442a7928526521434682532998d64a142aa854f265214346765329886e3aac9429329102210b40dc84e30a4d4ca675592850f164e94635854f19a14a162a9854f19b231ae28793b51d5610dc635850f26511cce39987370b4d3d062dd84990e960b64a854eab8aa6155475583f7198a143c2aa854f1d560fdc6644cfd8aaa153c67e8cec9e67032c2194eaba76a3a662a8854f0a1e337a67ecfab095e12cc77b94c71b6931762a8854f19bd2c4667e86cd18b923ae00b8029025521fe0098f4090a319e442845ad80824fb2220c073088216b443f487bab3e21e442790d0888301cca3384411dfa21ec2578fae90f716b477e88eb1f3e10dc1dd884d0f7e220ca848e991e4a56847c44441a8ce21ec22084052b1d110620284fb00e616b42a385550aa2153cad483bb109a215c429884f0f7e220c40388ab10f2542474c84410ce24a1479e8eab1e123ccc2a1873d0ca6556c5889507269a3532942d28500e556a625792851e793e3e2aa85511f1d21eea33887b00e53e967d28eeaab371294778558d807e4fb243dc5ad080a56344758ef1094a21eaac6ceeb250a3ce2a33c40d28cd151643588ab0a89519e20188771e9121f6022882490f715542a7887b10f94e7e3d98570a50b16b42aa854f250a56341df52858aaa15442a7800307de519c4334eab84a609a479e8eab095e40ce16c8c209623167430a8f331e123ce48198d988c1f15542a880850c1e0fd2315c60b2b324a1431548a7ab32229c6e0487f8cf215542a7844110fe23342fc48518aaa153cacc844110f2219a2a3c8511622151a712c5550aa6153c67986610f621a52588c5c70b8610dc34c86830aaa15442a78ccb19ca31c4670487d8aa6153c282454790a2170c2e38fbb0b5201cc2aa85510a9e01142018fab1e861d1cacc886b10ce2164455887911a2151c221929702fa0364129825b25323892428c85100e621f477b85bf1dfa3bc43a385550a9e1a0412f8b1108812276306939e90fb214443e807290f7227443d959a90fb3bc4ac7858f10fa101477e558f9db221de2aa85510a9e1a0c220887710fe216446683ed0b02359257ac879088521f62aa854f0cf22bd42208ee510ee21f43df88ab2a12370476984b3094a36348198eea90a3563c42855a189c64ed420783f72651567e2aa854f2b41563e2aa854f21a25636427946790f2566a9dac5510aa6335a9a6c2dd274d4ca62aa855319893e3e42e87bf10d221341f78003077d23ae2a9854f09520eec44dc89b0a09214603988eb269a16fc42885a911e635b401d932890a3214c45588511ada35842578dc090a321343df858f0b5215542a980351f1e214425484af096a3e547bf8daf2066564478c48518b5221429a6c5a91ace3eac257885181ba2142475c8eb00e53f062548fa5895e3e526e0c5510a9e3702475c8eb0d02519a475c5a900763e3cac790d128ce213442b8859100e1efc7d285bf1f123f049a688eb1b754d362c985910aaa154401f80fd005a01f41f7808d1e913f062aa85530092016c1ea8f249f4b434442b880711d636d42d4803b1f1e3e1401f90d110a622ac2a8854f1f563e9425785451f3205f493e4fa5a1a2214c44f85530a9e12a428248eb853223aa7c7c49d07824d3474cc5510aa61a9c23348518aaa153c22188510775348e0718d2295eb15442a986a709323a6457a84669d3315442a787470932150a6fdc08d005937063a3854280e701ccacf8fc080e7563478180731ae201046fd8e99276a37042aa85530a9e170ca5d8f8f091a10347d28fc702aa141c44e887b2b471a042204881900e19da039c5550a9e568c6fd8e99276a37040a888810fae0374039559d810e02344084dfbab1a3c0c6fd887710b210347e3959908063d3aaccc5550aa2182c1f64dfb9bf656747e04dfba76a3704acc8d71006215542a7821d1bf6037402795a78886569603787d71101568e06e8442ab335664ad1887f119a5634781840d1f8e19e42d585f30ba2086c6fd55098aaa154ca8455a3ab3a56661108fc09f1f10347e385550aa22094201848d096e3d3c7c7860b07da4a1cac9c5510aa603c423448a790b2229a9dad3b51f8e56342068f02a76b5634781959f1f82170cac98f4f008e20942aa85510c160fb443588892b32229c02385530a9e123425f8fb51f1e1514234817d2769568633c8440ab3f563478195931e9e566443b959d8aaa153cacdc683088156662aa855110b20fb4305840d1f8d565e07e802cab2b15542a78cc8ab2756342018f02ab2301441ea558f8aaa153c8688851088556362de85550a9e4344a33884f10f2110c14c9530a8cf15542a7946685531acc154558b8f5e0e821f9c60b07e51fae0ef87ea8dcb1b5c36e8cf48c8b0e4c378879a85d71b943c882eb04020a1231dc63b0c8956263319544ab0b0194ac2527582c249d2934d2690431561e16e82cb206156162f683e28def1bdc27b5455864a5152ac1c663026655feabf8280ab034fdc15b54d18b76534235ec6c10d7a1e6aabfc0cd049d519e8688851088144169ab85e1220a0194099485190f6214235ac6b70d6a1e6a23bc73308ed510639883329d0f04940939374862f) (ReplayFast.packedGroup 6 0x561c89a82c920e117568b39193093e41321c2d1b5238e104c8df428783de0a1a12bc6070f620c2438f4237872604f477c86f105e9081e9b686968103144438e407f805e2ecc5c58d41009e34bc71e82571df62e14705860d1b2e35641298d2507220e141ca838f030209ac2db92930066067458981fb0ef20df4040807f0ffa17642ea873d102620243168237040e19fc18982e305461df45978bff03a21fda5d9cd2f1c7a2e146cb82571df60e443cc878707260e5477a86970cf6304460682a318092e2e1108b851a5e38f46cb802f07260e5473882e1057e2fea5c4c42328292e166ac8c2d1d3a34bc71e82c504a6095c77d85b703f2200446a8395072254a476b860b1d192dde5d9830115b1095e1c88395071e2ddc5fe94f31c16365c12b8b8b17120cdc5c24bfd97fa099c6cb4bfd96ee2ff41338e0a97fb0e441ca8d2f1c7a0c3c1628bfc96ef3a741348e9d07220e3c6e981809627382c0178d9704712c46269851294f70bfc53d44e189b24baa155cb111de62ddc58980bf05562c447798c5d1e363ea46b1903b100223542018f3f24ee138262ecb13017e2c4477984031e7e0aac2068fb116ee2f76729880c96272c4c5888ef308063cfc15585570aba10247b18c411e36104c2068fb1295e02b43408bdc9883156c2ae854696ef10247b14b1396223bcc2068b111de610243cb87850d352c462de82ab2a6128be20984d919890aae5bb8b110556358c5178ef30b7a1e5c0e3855b0aba3f0c14293771e36014420593f301ba3d8a155c55d05563c6c2ad8e2e85570aac5899547017e08ec5178ef30b7a4344426884f10121f0c6b5828d0be52c4e5898f63145e3bcc12f8fb1080a3cfc20990d1109a1efc9ca821f1bd92c4e2ab855d01ca116c3478b7685570aac588c2551c410aae1558a2f84be13862068fb08557022c58982531de60aac72f831d1aee2dda155c4e11f6e28bc588825316ee0b741558d7689c32c4c7db82530f2e071c0da8db109c202fc5bb808b033a3f0ca1182850816087c0754b798b76500ca8544e184a613845bbc25f1f611386045823b1aee1034205831d1de63d8c72f803b05961382589c25d1d7928be07880ef145d2c4635486a7145f397c7a68f8091471e5c3c28697080e1a72448c0f1094221ee353846c90ef21dc81f849d206d21de25a849f229108e643b857d0af64a0c11c487783f61de43fe8581102608e2428c5b120764fc46af47799aa607ea3bac7b90d2d1d4628885748e5f1bbc27846e591462242332c6e10db2169a2bcc3950cd61e6a285d36d0d3901ce0398c6b0a15151e2f083de8a1710dc9cf807282f305e47d2447d807a37ea1eed4270ea101ceaca83dd00e610dca18444183ce0e7a1eec3dd18b90fde0f4857287bb1ecc03941a396be2de45824073834631741ee81a300e6153c21b83f716220fee2388cd087bb068ca3341a9a94200dc0779342834710dc0d185710a1601cc2a88c71199d068e63893b480e70fec1ee85530a9e2c4c1ee83fb0aa2153c2a98d0f00e6068c5bb8c6d022e06a468b8f6b2a66348423e41a98e7a154c1fd854f07ba01cc636811703462ddc2a88d0f091a06a437186b727ad06a603985530a9e10dc2e485c50b82389468a86811dfa36eca998f89092e3eba0d1c5530a9e31b42a9854f088232fc1c7811102fa123436487790352068c3ba812d08fa345c1ad854688fb154c2a78a2f14621544687854d0e5e1b94322879b19221bf417f8d82888304440be85530a9e28bc51885511a1e12343bc854d0352068c3ba83970882345c39786e518da04b41818d211b061bf43cd44418d92151c1ad835518810fee63883fa88531784a8243fba76a0f7621b83fb03620f7462e850f0af10f76214843707ee10b41ee83b307f631c40e2854d00e61ad4246854f0dde1e6c39b847d081e171450685a688574bfc1be442987f606fc0dc80730d921de40d481a30eea153c3c8878b085613dc2878b0527ae4e845af8ce70a8e0d6c62943fb888210dca0f844107f6199427184292699199621b94968a8f1504a12939a88fb172441280170b4d110674c83fb87f610dc2b88c5c87f710dca0f83fb07ee11f21fdc073086e110435c879115b6199433483fb0b4d11f603985c90b8211f42a38ed910a23bda2a3c5472b3221ec7a1454790b2139642690d088fb01cc2e085c51e9221dc7dd44418f224e9427a842918bd0fee2a78c71141901ce21b84e507f615c4220843709ca3aac1fd958f0f024a14a1780730aaa11f46614441886e139475583fb2b1e1e04942942f0882151c0398555104a00440238573035e13dc9ab942d19854a16942945aab1f15542a98cc5285f0fec6388eaaa85b3e642568db49f4b05d4016447d9f4a12a4acd43fb8aaa153c6648eab09ca151c2a78437285a0edca33847d141a33d4ac783dd0e66169c1fd942eab1f33d4216843307f606fc37b85a6aab71e0c110871aa8cf154c2a78cd8a85b3aac1fb843716223aaa62fc1b7037e317c296541f87ee20429d2c4f309e206fc3c88432a50b06bc2b94eab98ba139421b939e89cb31ac2a8854f09ca337a562c42d085e1e440df84f889cb13947558437265231ac9d29285091a2b129dec72f0a594e962728eab269b10dc5885329885a10bc3c5941e96231494293878b285913962aa854f18d601cc94284e51621)) (q (ReplayFast.packedGroup 6 0x1c6a710c5db28c91f3e6b587cf21a1342e1d883b7203a47ec627d0a3093e4942589c9db04ea28da56dc38b071a267a521c3b5076e4ef2520c4fb1a1528e622483b3076a37b2514c53f03a61e7c27e8521280e15a2510c51106e511361d983b50cc2113421649ef8f6a0e920c5c18b13d351fc4f949e7881603aa317c7b51bd50e4e317839293c704dc1c593ad28a5275e28093d4939300ac0108027003226124a7c3b5076e278467e8a0a927b0ecc1db81370272275c13a8a30831724744f98fdf0315230628686269037078c1ba935c831727cc0138019016e062c4b2437380560ec400c83b70bad062ea9e88ef039e4f9421a8a2103160dcc4f189c9017a206c37389ee9037153c2b588b311764c2440d8335129e24f44f381670fed206e9468b9711810dce21a8a2111de0dcc40d49498cc621c632594a49037153c373887113b51b9e1858b1286e71b9c2b5418b91de073c9f289e913ae0dcc521881b03161fa44199035054626fa1b9c02b076a0edc4d0837323ce26fc51c8949021e0d046e74a2187620ed421b840f0c962884520843d1439288621d843f1441253e1da83b7287614940d6877f074923064f38163287521c64e38979129e0bfc09b810f23d9206e43889730a62206c4b748718a7214fc51c881ba87606b4a3b46cb8d96150429f8a288d97259c29d89728c4f1bbc56d45d7825213321eec34902ca1c9c1c4879d0cb210f405e85550a82062c9d583dd0fd2189c419887111821b2c18d93a3189e175c40d4e1d8dde143c56d49a1876a0edc4d044358cda0ecc1da80d50869382e1d983b50cc210d26fdc3b1076e49348fc849f213d37b6330842c82e305c4a1d476f87660ed405d80bd0edd374e2058576942f0ecc1db81370272274413a8a248edf285c3b789a69b9f416c831851720bd36de18386f105ea06bc9804db18d324c2c34b45fb8b16165c2fd820685b70d5416d4b4d85b62d346e74da7a3220b3c8e743178e4e0c5a6cbd06705ba47926c1d4391b6e0a126b1c5c515d5357e22595849ab31ea438c871f0dbe144a6a9c5e90dde54126a0c5c50e2d349630886130f35035e04480d69a43428c16590389a2b0b4c16791da9a1f193c31f85a6997f09e49c38d7695d74d2c2d3861705052b1e59f8ac702322baa648c6110c2e4e5a638c533219929de53b93ff17e9057e374813902be4eea636c5031a2931ae09f8c3488eb1bbc23a4c5f8dae1b742d34c5d86e24d42624c43f2a3d12a6a078c4920ae12a48344c49895612b48d84c3ba4de4d9253dc78b0501295e53d8a56986b1bbc27a4c2d8f62142a608c285026605848d0424b8c2e092a4e2c59d1389303601c83be980f1eac34e4c05813a21fa5ffc7810f221a72125cd770496023c1424bfda5de4ae25fdc0c905092ece065866108a220425d3c61704ce2bb25aac647168f1eac9c04b39a67a047259bd5571e21271612092c6915f0d0c151944928f650da44ec0e925691806300957c8c5f0b2c16c82dd205d0e4e1c982c905ae44c21c9d069058a40fa1b1c20f0509062e0b2834903150c3e29c952a858f51ac95c42738b1a1674371420586c63e741028eb5185a3874139807f005e10247ac82a784b616dc13786810c5d08160d981bb066a22746d3819f040a06147c94205840a0c3c19a878f07221e1c1c78b3716720ce43b58651054d0816102889d1b4e0b1c7518e56861f22746d38335072206cc0dd838f1f26067c0c282dba9da2d345aa8b46840b22746d3839107260e547d182db006e16ec45781fd0ffa200c40388c506c63e743a48e431876271461a8c071eee53f472b80ef0d520c3c10248af8f1e0cd43c38768913b3e4c139807f113a13242e483910726511472b82c50f1e1e1c0d981bb0aea2e9c457874d081a3e725d3c27300fe0cd43c78787081a1daa457c6e318d231d435c852f0a5231ca44ec3910726511472b82c504e601fc02383350f1e1e1c1c78fa3113a3ddc07e84bf02623e4c3b4874b1876312419c80b5174d08161028e1c913b3e8c1c88393288a395c162878f0f0e0e3c7c985bb066a1d2c7a087691892239c61d8807067207e21b1c273081a01fa139c89d1f3a0ee41398bb3030109ce1b188af1cae3ad444e8f9d17f6171401d85bd07720e540c08fc31c3a0c3c12c82731eee1ae426086e286c722bc72b8eb5058a2fec01d85bd113a3e741dc83950e7a06047e181fd1c3a200c1878259107a09cc1b18f7702fa03f4260926697f73e8c4578e57059622747ce802f07220e545fe8fc31c3a2ecc7868eb497670e441c782691ba522be1dc8d2e913b0e441c98bb31f4622746f18e56913b2ffc70e85b5077200ec12d8181113a07fc401883d17f605f40ce8eb51f260c3c4574bfb97fe387412d85b5007622740ff880111aa380c39e8bfb1d6a1d347c9489d877206045ff8e1d04b600ec2da8391071e0b1475a819d06fa1cf444e81fa97ff00ec6168eb5072a0e44a948f3729ea094c16295771f252ff61dc818097f70e441c7837c97672ecc2578f9297672ecc70e94f5185a094c8198eb497670e441c9825b18420b741658da7288a395a23cd3f705790c560b2831482eb05d423c8526971703e40974b85807e565a3fbc38b026e1fda3bbc77706312cbe3dc83a096270dccac5477d9fa63fe2154c0f5055119fe30386988c5b17fc30285a68bb3) (q (ReplayFast.packedGroup 6 0x15a6418948083d70c240f543a384c651520f5c1eb0de20e8c50993d9137114862298a0e8747284c010801913120e8c03d8457079f181c9dc43a38c0e08b215dc7b507420d9415d41eb83d6181c50941eb845a27cc010801928fe01ea05dc94101760beca3181eb13e50aee2d1802b057636da05dc0bb05f6168c01583a303160c044e7820f079d0e8e1d189a50176168c01582bb0a4236dca2545218176168c01582bb121e36dc18189f2886b05ac0b28944879f0aec4d343a390ee273a05dc0bb03d70c0c4db40bb85f627cc3da80bb0741056e37882f681770bec4f987b50746062c1b280bb12a62554a3f828b120d02ee1db83b519fa0ecc0c589f305f62d343da83a30a420d942c88275106e0cd40e681eb021e518c1e7816702b6189c4d78935071a02ec3e687e9030d0f3e4d489290516264a0adc10f039a0dcc0b3853928a61fb43f493090fca22cc1e7815b127a288450b415b86e6056c21a8069070a14444c589230ede1f321e7c79f0ad107ae1db83b519fa0ecc13a89f3169a1ed40c589c7137a26744dd813925fe0f3c1b981eb03ce26fc487879f01762bf22c8c3350b221fc443bc2ff136d1fc60e68adb13b627444ea89b1133e14e4460855102ce274ca2981390fd251fc3e680bb122516464ac82ff12b90e8e1b383a28a4300ac246801902560bec5a689f3076e0ed467e85a30b220ecc371887704ea148408b87f112f225bc4b586cd08be42723f8c02b091a006409585a30b221b8c1db8dcd147a33e451b4521938e25644de89bb039a059c2908a29114a26fc3f89339066a4e6a43bc5a305f62d3424685910dc600ac00c812b031600841d88599076e0ae410c901919360bfc170895910ee04448184c9b8b4600ac15c82fb169a12342c886e3003204ac4ed895d13621b3408882bf207d2d365a689f28edf02e43b74b4d86d2562a038c03500e1262e1c3838d131506ae1c681aa9627281c22f894e94731e243b44a3188be340a516c3b3076a0edc841908b082641da4d5c1d9290925ce48e843b087e27fc496ca39142510d64b989ab125a059c21a87cc944b07340ea8906943b03241b149b9851226924a2ca0b02e2259241bc5530aa228b232dc387071a3af221ac0bd017610d2313c3b3076e04e409b8b128357196c0d5437389f6189c1b945d79ffe20da1b9c4fb13720dcc518948b09f600ac1d88019076e175c4dc837312d6167c2cc85910b46251401583b100320edc512812b02224994837848f20d50dce27d8a1d06e62d3250ec4fb2916283a4d5c387071a062c4d54435943a10d44d54b4d928213fc5014a2b86aa514ca02946e9373281c280894092771bc438d46cb821e25921e7c387071a062c4ce4203837a1e6a0fac03b0b7a080a0f9ca2b03e60f3c0fa83b1076e26e431384cd0dbe26ec08589c706e624ec0b88f97137a326c4df41f580560064246812f07620edc0fa8dfb093612c48f943cf83e600ac1d88019076e132c4dc812f1a1507ce16481f303eb0ec41da83b720da13348429097213e145c24b86ca83e704c40f982c503ea0b241e7802b00324b721e7c02b076200641da83b7235247448df9061025e12348ea820384060f3a515c2bf136d289e2de8fd8934f1bc41794995901238824c5c18b134d25f60b7832a88df154c2a8846e92cf16dc305947903fd1b2e1da83b7144e2684a1d81710a4a28ac0d6877f0aea1b2a4a1d24912f9204e16c82d721450b6e16d8b4c82633bcc19a85a3005616442cf83b10b320ed41db8131102637fc1b7837706ea3fdc15d897d132a264c4f98ef5057e4fbc86684370a5e103c4c587630995204e2d1859107620edc40986e3033a1332409c3b1076e132c19a838500d200ac00c812f1a1626e44c58a2b1286204c1b88a1705f640144f941318b4600ac2c8801906e604c44b386e31d31259e1d880191de60dcc1c28021076a26dc4b387632562103a4b3c019005604c42d18d0b1316259c4a1836d021e0aec69048138b4600ac1d883b510260b4c15f914d245e47ec15d90d1061a0c744268e9d2231204e2d1802b07620ed477d916705764344186831d109a204c77c4efba24a0b2c8cd4ef9a2fe4d148754ef387623bcca2b91a89de726dc77982c505ae515c1d8801922663b2c8364ef5876a0edc8a591470a2e44e2779c3b1076a3bd4779945723d13bd61d883b728ae47ca779c17129920ec4a2b91f89d6b21548684e6180663982746c60b04be39862db8e60870b0ec41c28eb522ce0c247464eb587620e14015801905f63ad48d492dd07620e147fd906d05a2054449d4385870a062c4d289f30056008401380191dae2614145947f12393b5e12994568eab0c2c59743858eaa515c1d983b5052a0a5c48e8a131766115c4ff838501560d444b247559dae253c19a9457052a0a5c48e8a130156526c4b28755141d3b5e0158021004e006476b8965016a02ac4c2829512393b5e0be830d1dae2474056839700560084013859f00322614127837f052e3f843238a129daf0a54a2b49878f3e261a75ec18b13493ad619a839913e63aae3da83a09d47097ca064e9d90264d1274ccd0b14053a361db83b123e60ed48f489b70b4600ac4e782b922660a8c4a7851723f1095e3788256993714c464d4e7186120ae272fc5b511e5395e16593109c7b4b441e04071a7ce01c2712c7890efe) (ReplayFast.packedGroup 6 0x27f44c18311076a277405d832b05f211344fb81631396154427b828712c2019c01481ed002e26cc49f8129039a043c4f18271202d13de29c80b512c110760f881ed07b90ed614381f103da0ed44e583dd8612269a1e5d0c704de43fa1dac287067a0a8c4d9433d80ce07c40f681ef21ca09bc858431383da088c05683b486230a1c4c18311050e260c4fe844d12c20d6c4d94311816a27b217cc1f103da07bc196832b0f120be2171d0ad04b64312143c30b1d55019e4d181ed03de2f24033410d8f0606c497f406793460a1c1ee80670b3e116a033c9a30622019c5698591062610ec2cf892e80cf0c444d1833d03e207b40f78ad3294e4bcc13f87910caa1e2c49780b9037206c40df810d066651dc3d1891900ce0a5c48440679232077c48a89110a9e0f2c17184f71266243403382fd0fd64fbc298853b09f6107227bc1df07160ddc486890505fa0a8c0b288cf0fd620bc27d853d0a66249420ec92128b6249a171c38b03e207b40f7912921ee0b8c86043cb816a166219ec9a3067a27c40f781ed04fe0e1e0d89476867b0c444d185a305360c341cb81ef0626167c1c38335067a14841db8a44870f02f40ee81ed03de529c13f87910caa1e2c0dc81bf021a27641c3830112950e1e3d3838710961fac9f7884709f620fc20f841d07960fa427b852b146628ec374813b0a39168e4d1829b03e207b40f794a725e609fc3c58baf13d50c4e14381ed03de4bcc50f431187ba268c2cf8a3f03da07bc569827f125606c414d947713f10b8e188831305c60b9498b459f83da07bc979459187ba268c143859f0b2224aa2cfc3dd13460a1c21f843d1435166648c8915067624122c8c439123d0ce619c89510676260219cc33906a2257a1a3c98313fa0d1c4ee4521933227ec19c89ea891314442b8428781aa19b414343dd93462b4ca5383dd003e1e0c0f68017271601ec11381ed0e2a088a1eec9a3294e07bc0f6827f03621e0c1ee83ff0aed0f764d18ad31236268ca53878303de07b413f81b10f1606e42ba84fb0a561e44086852103e20ccc1ee8963139a1ba45048a0113be28c429b86e524c50f764d194a703da50e40f7827f036214843c581b9003e06fc2d280290a5612242c88a2312d2073c4d181ed03de4bcc51988ff03e209fc0dc94a70f160ccc4f2943914322b4c0128017016e094c1ee8a3505364cdc4fa45918f224a3a290c7830ea114561358625061d1166286945a889b07c40f7836b12f910d60f783b78ca209aa174c77705d102ee0bd80ba876b005c00f807a8767138ca0c43b1865e0cac30f946086e71a2434886b4857716bc0298e890be610e44768275a5a20efa115cce716be14e466f41f38ba216c42fa41eb8f221e0c38b418b999e325c66a8ccd115e320a0b8d01d24aa2904627415d84b22062098d4b7141904be16594d0818714dc2a0853d1a3502ee0f881ef0e760cca033c91112322434499891529622492015c02b069e0d345b9402b98d20d5459e40278422019a010c0190db21b8495d4019936e008400c8297018500864f4801901860a3414c82970316242a00cc02700420062013c15d06e6030c05d83b3076a0edc13a8e1d11822b144e78a0313fe283c4a081370f4610e40f9402182ba0dcc05d83b5076e1454292943b02e226843bf81ad0aee253c4b28a15141e25041a09202803300641b98131018602ec0108511141e262450389410f4625cc05a81390d9626aa010c373025e04c200cc02b0042009c00c80ad130905761b9813103d6144470e815d02e204be00c802b025e02ec1d883b7140e25045018a0b022e117c825906b21321c34257909c82bb11542888965003200ac0978e1d01760dcc1db8a071282280c09c8a25021e33e40ae8a0b129e1f8c4d0843506824c249cd8a1483d707ac50741f3822e26aa0f5c9c903e607ac4f441f3886e030c115818b13e61ed41858deb057607cc14989a48457030c33880bb06e64fbc498829b069e0d3419b8935120e408c48b41f381861e8c1b989031226223c48341eb886e02ec1b993ef015a02ac4a1416b8616181c11240c39282284c29081eb0042166410c86070032030c4f9830b28fe08aa061c92d13fe284c29089a5018611340f589cf026e26dc0f9837303ae05ac50a834f0f4251bc3f08fad108e259408b88b70152280c48e851125a6283a0b5c1d7125a27fc2aa81eb139e04dc5098521134a030c4db85a300560ae42c8896528be05ac19b89e0818702e40618e0b13fd11362268a0f0a9e009c0158021003226144db81eb139e168c15c813703b2116450a859112ca517c0b5833f13c1164632d80bb06e6043c3f9816302ce290c505416b936e07ac4e7865b0b4600ac15c83b728be3dac4f08a0b02d61fd4a244459889a283c013802b004200644c28521136e02ec1b983591372480c4f98fdf12c9113629080270b3e09340158021003226144d289b703d6273c50985a3057207cc70e844d0a22281c4a089ff025e280c08b8459145a117c5898a0b061a0a8c118833f134205c41c090e488b300640f580210b32148410c8a130c0e1164a394521942626dc05d83730056008401380190316562421b8591130a251c29045919292284a1c2c7b1270108ae03d822a83e707ac2d1802b05720dcc0f98131070a02ec0108019224a0c2c10d807b13e60a244d293731425)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14d46f049218aae156c2ac8d171a36117c686491f8aba247c297853119de10ec55a491f8ab2157448f843b19f5247e558853b156d246e0da81bd033e399405a80ab0f1a1e142ab855d0ed6102c2028647081a52bc48d491d8ab215747c18cea923715647578f311dc23d5c28b849704ba2f8248cc517092e3412374c6e905fa0a8ca3a839a922f3ab4725819d0592366a48acf3b0a2e3dea36dc6db0b4504e609c89aa92270b2472d491185ba3e42487c90d1b860b2c6bf490d85ba0b2473545d389aa174c265490b9e9a3902376c6ed0dd61e4431d94a492130b7481e46398c72190c2d149078c7a241632687cc91f300e41de47c78b7212bc3a387c7078513c6278813f09e5005e47c80168623019c0f881ed062209bc85f82cb215d240e16e902c92031bbc38d431183e207bc87182cb21dd09de0b38310802f005c13b48ff839a4c8a00bc01f002e0c2c03d92f491f3007c0f680170c0e51ca229c453079d23de2e086e291db16fc329406380c635d2310c7a32731034e04a8621049902be069802c813b02bc04e85f491b710c4ac248c18b6200cc452c05101ba4d646b746f384be515a278c4f11c4e1bcc15c4877aab20f5a407c80f1c4117e62f181ed0b821c1494f86b50c3e168a2fbc5f90af617da2f2c5e51a51006600c8c2c9087006457548378032358a418c01918bd20be00c8d0e8bf700642fd4819803250f2300c0190c011fd600c89c48fe700645c2462d803218b2332c0190cc911f600c847c8e67006439942078032081a0bcc01902f1142e00c850a8fe30064ab247ed80323a1a3f4c01926191f8e00c95488fc300649bd47cd803255f23d7c019278118ee00c863a8eef00649df476f80324e423a9c01927111d4600c8cf48bbb00642ee474f80324b02062c01901891c9600c92ba8deb006497c46e580324d2a365c019256d029600c80a48d2300649634689803223e232dc0192641195600c93068c4f006493c45f5803249ea2d3c01924e100b600c802c8b4700642d345a18a06520a174c845108220b441982e88b3f04e43d389d68b33006494f861f0cc916463a386308a4300dc097c6a9025d14763c5869c840706ec101428b8b1e0a2a27bc1d3130d009e03b802683eb125c0fa42db872e0b6a118c5a5046105be375816e89131ecc24444758a1a11d223dc66306c511362d88676886b1bacab543a381160e8a039c0731b3d10760398ede879701cc6a743b580e63d9a1d0c0731ec10e360398dde871701cc727435d80e63a021a4c0731c2d0d1e0398f6c868b01cc797433d80e63d5219cc0731ee50cb60398f0e862701cc7ad42f9803209b4033937485cb0d243a942b18b4a11ea145c597177109c629c872484631bd4158416f8b2e263a0b5c35b2405058e0e6900881770e2c417402583de0a2c033816f004a08c40b580bb04be09c2012c025016a0b940b1890882d705ac172c0ab004905ae01280bb266605aa13bc06704ee0a3c14989fa84ef34cc033416b83de05ac13b806712120a4c4cc428b804a02ac14542e381962042145c02501764ccc14582e3066e26d2171c28b03e207bc05d936f00ce0a3c48a428b804a07c40f780bb26de27744d9833f016a260a0b7c1f103de02ec9b789de82d709ac32880ba804b009405d865120060096012825503e207bc05d936f1302058c484933113060ce419e841d12fe0a8c5cd416380ce07b41478293130605ac4cc4025817600943d7830b074100960128163015a00940f881ef01764dbc4c1833921ca00a400b897b059204a4226416380ce058c4c1828f1211058e21a80ba804b07c40f780bb26de00940b182e513b9058e0f881ef01764dbc033816f05162452012c0bb004a4cc40f78163068a02ec0338289051a097c4fd82718c8e43f20b7d3310175058e012806702c60a344ba416380ce4cac1448960804b094c0128017016d02ee012801704e2094c17180b7017609c40338163276e05bc11889de82df164c2d0827104a6194c1a381ef02dd058e171816306260a1c17c89610a7e27e217cc27105cb0a2403342e3815609c4143827780ce0a24145891882c7019c13882870176058c14489dc82c70d1c138806703de08c487c40bb84e2019c14481ef068e09c40f680bb05c60d1c13881ef02c605be12f90fc82c709bc03340bb83e207bc195816f050e258418980bb13ee14e417c89cb035a058c196877f0e460d1c033838d03da102c2bb912d21f2430c4fc82e504ee1e7c7a24347862609c4129828703e207bc1a9835d068e25f44b0431384e2019c143828913f90c4629c945284e309c4188899b06260bec0f6830912fe25ec49c8137069e0ed4a3781d7067a0f2c42282c90e161f948f58226862709c418880671b16181c1488998862309c41898029002e0c444e180b512ee0d34094894d021e11321e5c06703da07bc1e54311816a0c421dac2cb06790c4617d81ef04d613dc1da8311015a192c486829b13810c4619e81ef04d60b2ca96884311b61e8431283110e9d113603381ed03de40941379016876b13dc19e87a105f607bc135862512ae0c244ad83b5054623dc4af88430176236c4b694510a62113227bc34f06aa255a226c1f103de0cb4195844d0efe06b46e98970876b076c0eb8901015224da188c1f103de1c8c393832d015a192c48a829b13d509c614381f103de) (ReplayFast.packedGroup 6 0x30c6c281571a59030e0a981551a79030620482730f8a2b941b381df018602a43cb8c0701823d741b080b081830a941b381df02a6354406080b086cf077c0548ac086c3155c2ae810f167e2dbc21c8b648183077c05485570ac203040878b6e854b531405d427387a202ea0efc0bb03be126c2478273054a1c242e494c71b550a9605d82730b92077c24d86ae84e7136c0efc0bb1cf602a40ef8ee7096204b46d241df817639ec2e481df298e36920efc0bb1cf6118c44a40bb8f0a1e340618765080a02ea061c0a9018609cc58740c38aae156406181df0a5e14d45c041df8ab2155c0618b7d0a762dea05dc0a90aae156405d81df054a0d84061853d0c8e34621b0c55916b90a9629785350a6e2e043238b7e83bf02ec2ab855903be14dc29e8cde83bf02ec0ef80a90aae0a9421c8b5e854b155c2ac855d16d214bc5b341df86ce0a9473283610966077a1b0cdc31eea12c41b043678932125c7ba8361880e3c12152cf911eae12bc2038ee6817702a42ab81b50ab209cc58786510c8e02ec1528b7116520a5ca3b8b50854b1e343c280a904e62c3c3b486470ca218942ab855b0ab2157420a853303a62f8467f8ceb123a341c3d1829716a20da4650838902ca0a9420d92a316190a963d185590ab633fc15288dd116e15b42808b0c854b15642ae8ceb0cb21e8c3cb8685053212141468ab104022fec61442738152155c2ac827316da2dba139c5570ab214fc29c8d04817702a47a880b105ba0b2c6cd92a51c9502c605485570ab231946318533167902a63c687850aae15642ae80ab016209cc05d80a9054a31946318c59150e14c421d8c691dd23cc2152c0b104e602a47a882dd06e102a613980bb01620dc4054817d161610149be84030b3a4d8c152836101e2386c12d8f8a86c300e42de83bb10ae1f7c09082dd11d2096c7e442a59e0a3b9c77f874715d109ce05883711cf609cc24d84b11e6a100c773427386c202c405583350aae09cc20584050ec60a9479886bb123e245c632427386c239ec1b880ab015215741e6836707d611ec12f8f8726fa0ffc1398f6f06ea2a6c21d8cb486cf02ac05483610aae0d9a1e6c361016202a412983350aae1cf4139937d1e960f3412d8c651c2a530448b40bb86e2117c44b40b186e2155c2ac80b1017614ec29a8c6f022e2c6205dc371016202ac05483610aae02ec249851f18ea045c58f451f8aae0dd4622811715f1124e14a85571516045c52a40bb86e202c425380ab06c20cd42ab85590aba14bc05d8ab715120dd41688a9d1bc24fba05dc0a9052a14bc1b883610ab202ec08b8af706c215641ba8b1a817731cc1ba8c42816302ac054836101620fac0588371036a02ac05483610aae145c28f836708f651dc2ad855d196e32d461f8a9b05ba0b4416481dd017a02ec63e83091d3639ec741447b88f60a54543447b866a0b44164884b108220cc97b8295156a0dbc54b4367956634341ba847a81630dc405580b1013e02a41b085570ab20f345598c651a0a0b4428b836708f70a5465d43678ab6155c68085591a0a0d9c65188af191e0c1411893631d050f360da80ab015215642988ab1052a51dc65c437188f602ac05485570ab215743e28371079a36942498d9b0a2e34146758ab108763684303845a89272c2c2028d7b04b636f21f5c559156234241ba829519710f361b8847b0aae156c2ac855d1e9a557c24184931b861a842ce8d9526fa0eac6cd890f18c231946318c590b7614c41e683eb10290dc623d80b10ab6156448d8da52abe370c0efc37103bd246e3e28499091e125c6e18dab2502363a394c0372a451ba62dc8dc488bf11ec1b884b3093612c47c88cf11e090dc66e18499095e36946788d8e83bf12946d540a988f6077c1b8853501520d843cb878d0f0a155c05880ab016a29d45fb845f06ea2f1414d8bf50c8e1d9473d8da5094e12c47bd8ee708124a04603447b833a0d821b8c0a90aae156405a8bee8153077c1b085590a7614bc23d86e901521ca45f9837119811ca61bb837517851ba62ad85591a260ddc5f4447b98e60ddc5d040a983be14bc1b080a906ee15645e840a983be13f4297853b06c20cd42ac8bf301524fbc1818b1a815302a448f41df83be156466741df9236077c05a8be683bf155c1b0891b12420cd40e3855b06de0ddc1ba8b9d17762f7c5e0872903be1e9c3748bad015629cc14d828f17ca11ec5c7492197c60ddc686491b8a62105248cce5509b2391a1b0c559016a246c48c836112422f9c2988be0924314ec2978bf286c306f40da819f0162246c491891906c2248429d852f0f0a06d42ac8c7306960e946604921837a06d40cf80b11236248c48c83610f0a24842988c6906960e9465e49218ab234241ac8c6286c339947598eaf08120ffc2058ea11d5a3b2424b8517257a0d84a048e3a9233248c05a85570ab2249422f89211d5e10241ff8ea112323ab222fc5570ab615645f58bef08be2f8a490c91b124a24842ab8359124e14d463249278aae156463749259246246c0da81bd033e399405a85571d663d5c49483ff08163e1c3a6826117ed248e48d81b5037a067c73280b50156155c48f89231d6624a44938be3124a3432494c5570ab22fbc68d835918dd249e2ab853519cd248e48d80ab123e155c4918cd0924b0d646324923923e24842ab85590aba)) (q (ReplayFast.packedGroup 6 0x1c5407980a90f2e1e343c285570ab2157409884b70806102420686950eca046c05594af1eea3d5c79893c71edd04c60608715017e08042428131015212342d781839a720eea0afc0a9091a0eec42988c510ae1f7c16686a911721b4c0be873d023504c638a80c101e63c146a280bf02620b2c16e82d91c821f149708ea0826300cc11d952281e708043849546818303cc05f870b018103ce06080a903be130c0af85570ab615642ae80f30262314466f8cd7021e14045ae8409015637847ae41319f7202a42f887970f0a155c2ae86df0236100c204840d01561a54a578f570a2e3cc2079c0c102be077c07986bb0ab615740c1813107c2007473841838ab22c0a098c0c103be02a47dc84c3057604c4789840306c210247ab41318a2e077c76e84d908063c2a079cfb90152130c01b80f3091a155c2ad855910ea04c49448e5b1caa060c48c8e4719ae33649758533253a218a0c1c5591e463d7c72541319f7202a426183c5078e08ec0988fa90306054c20c8728830708ec4898728826321d401b85b101e608ec2f880a9091a1e5c3c985ef037a244c7bd8e5b02624bb40c183af0d66007c3fe817d117a046c30486da837b08ec0f98729118e0b243df8e5509c2391a098c875038606f40858109006e16c4054848d0aae15644898f7b1e2e4bb40c183af00a61ff409887bd00fa00b20efc15f018203cc0ef870d0181057e06080a90be21f1426480f302be067436f811a83bf07cc466885521a208ec054810b0e521334164890a82bf02fc11d85b103e62334465885511aa4344750815f1dfe082416b872882bf09843a692971c0609ca060c0c102be0a940ef80a90e2a132c07e8043015604a208dc5570ab208ac08d85330a622d8a0efc38902be077c06080a9091a155c2ae845b295e1c541108f751dc2132c2dc8f4d06ce4f221c4c60701810d9e2dd82cb1c8237247288d3700a6527a152c15f01820a9405443618aae156c1b084131e763cd42b084d919b10d862ab85590aba332466385611229057e206815e83bf057c20680c103be1c5479585bb1daa02a424683bb10ae201c01d84cb1e9a548472341df988203020afc0c10ab615740af81df0a8e3caa0efc15f03be0304054848d0b760d841b38c411b2a3c9c78e87471e261a9c36788df10b2220c2018f0b0a2e0dc61f9800d10f50d9e2ad855d0a8e3b521b0c15f0182156c2ae83610e8e151c79343618b7602a424683bb10a623141dc815f01820d841b3871509950d9e2ad855d1e9a151c72343618b760b2ca87415f83be030405d836106ce1c541d580a90996174c22e8f4d0d42057c2ed8df71bae372401d82cb0f8d057e2dd80a9091a057c1dd8eff1c820b2c36988df117a182c30682739db62c2c706415f8b76213442988bd118a1b4c165815f0c1618341398b0b1c010d9e06081df01760eac054848d1bfa3f2478285db23fe0eec42687150ba61a841b3436181821c540ef80bb075602a424685d30d420d848ff87471bfa3c142ed83bb109a0d9e45e860b0c1a23a21b0c1df017602a42e986a1099611742468fc91dfe057c01d8e5681771e143c687650152155c2ad83611b7a3c742628f8b1f4213641b380ba86c302a43c2878d0eca15641b084c5096e370c3a38ce31b4a145c2018d9a86c31e143c687650aae156c1b08dc31f4e3c7405d8f9109b20d9e1b3853119b10d9e2ad855919ad0d862ac8747017636ac78e8ce30577100c48a40bb8aae156c15d8d1701762c5a15dc55719ce140458441df83be16dc2dd8fc883bf042c06081df1f920aec7a6890f04be3d3473580ef006e02a42468c2103fe3c1440284b70fba3e9c08f8153044235ca15dc10b057602a20efc10b018202a40ef845d05771c5426742a58e2a1352139c55b0ab2392c72e8f3483bf02a416e8037091a07f440188c503be1d1ca61815e83bf02a424686d482bf156c2ac8e671cba3e2a061c2d90185044e40387fa818709840fc88031002231446a86d30b0e4a42060c0c10f2e1e14a7c40c1838e1e5c14280c1018602fc08985570aba116c07282268227044c7e1840502be3b8470c825528ad057e0e38557036a1574a57868301d602b40558fa917e209542ae8e151f7a384a089c5570aba103c5858113295e1a0c05680ab17e2097c12a8e2c82273b848039456818702fc3c687850aae15644518409081a1d940618f6f04be19ec3a38bf91a3e347405a85331705030e204840d0806071c2ab81b50aba52bc34180eb015a02ac7d48bf104be3d2c7de8f26818302fc2d880c11e0a228c2ab855d081210347ba8fc9295e498412f80ad01562fc2060c0a9091a0eec01d8857100e21cc3fd8e3304be3f0c7e440bb8a023372058d2af00720a72054cae50176030caa380bf047603040ef80a90f0a155c2ad87930ab21c7c05882fb04e601a4185830916a20d9c0968abd0f8a0f9c089810f16de2dac280815f0b3e0aec776427383be02c406180bf0476030405485570ab60d9c09687c5021e2dbc5b585011dda2cdc6ae40c381761c242ac855703be02a43c281b501864bfc5a880c10ab6181c058827306ce29b41818e75052e515a139c1df016215642ab80a90f0a06d406192ff16a2071c0e181bd1d0a0c0c1b340c38e1602ea060c0c103862b940da8273054a0d9c05d81c7037a030c6ae8dab02a21c2c74240c38e16) (ReplayFast.packedGroup 6 0x17921b9c00f06e50f9e007859887a3003cac043cd801e32fa06bc00f01ad0ef60078d24875f003c5c543ab801e11e21d4c00f0af108de00782368113003c0444389801e1af21b3c00f0d690d860079268861f003c32242d5801e3a2a166c00f0bbd0b0e00793f68557003ca3642a9801e1bd2152c00f28e10a7600793f884e7003c98c423b801e4b12119c00f11f9083600785ea83eb003c98d41c9801e196a0e3c00f253d070e00792ac837b003c31a41b5801e1a7a07cc00f01f106ae007879a82ff003c0e4415f8f9a1c6a0a6c00f03221a7a0a4c41300a25694222411f8d02077a08dc00f0c361662007c00f0555030696a92c8817f1ffc3e18e348177540427e8503160102c6655850115e502a624886ac80fb008c1274031802250d2007c11b00fa003c01887c5017602fc11d80a905fe1ca2054c0a90162130c05d8031017e551c00787c502a21234060927f10ae201c22640c19a8a16c433b8fa90ffa265476a40bb8152123401887c5017e030405d8e7524fe213c3e180c1017639d401880bf04764d3a05dc031018202a43c28793029202c601880c10f0a1e4c38f400f8062030405487850f2601f405880c1023e02a42468031017e01f4aa3814d251238dc08585b10ab2156c72e8e8301e253a415287930386080417b86bb056e0c7470283af006e02ec69e8e7507763ea442688571cf2202440380531ad607ec119800e829b047c0608793038600c403e954704020bdc05f85b1047602a4246855b0f8a1324a99926b1cea3a0c71b83a9077607d4359884d082e39f208fc031023e03043c981c3006201f4aa3820105ee02fc2d880a9091a19dc16894e9100a03b43ee881710ea1aec166414989861c6205dc0310176047e3e2811b8062030405487850f263ca438c40bb818200c405f823b01521e142ab855b0f2601f438f8d59166e130c57382d11ce902c6261871e80fb00c4060888a806302a40da8031096e13142618c41018212340588e791e56365478982d5006e01f45bc40b18176047c0a4807d023602c20a4c037036a02a401884b7098612344888f911f1616ec3a3952503f902ee05481b5006212dc26284c31b4a052405d411b829a06d4054803109861e143c686250eca046c2018f5082372ba40be811a829b06d4054803109861e143c686250eca156428b8ce28163047c05841498062101c20081b50152131462085590aba36546d088c31b35047e2068030816301f40da80a90062131426180c1091a3f246de8e950d4e0b542dd950b11be220c201814b1e9501f60da80a900621314060848d081a100c03e86a70e8e36f474a8f4b257e052a03ec031080610240da80a9098631042ab85590aba3cac7ba8f510a2e104c6f08cf7015614fc7b24031836a0304054848d0062131c25d807d1cea3b9c78286a7016200fc2dd82d30da2237c410811f1d9605243a5819d1d41052601881b5016200fc060807d015212ec7738e75098e3c1416986a7091a16ec36888df1042047c765817d11c2235447288ad0a92145c76d8b0b1c1a0aec2028efe823f39d4720821f1ad20aa2058c1b5015200c4263807d1e0a030473a82d300fa35140da80a90062131c78284bb1dce1a9c24680330b764a6a03ec07d036a02a401884c7091a16f49e482d3057e0b3c73592e11d9d01f605481b50062131c0608e9b00fa0b2c16c8e3725c239ba03ec031036a02a426380c11d3612ec74186a7091a1ba2018c1bd018202a413984d31e9a01f4018811f121a057c08f80391e9a087c054848d016239ac6fe82e1077a265442640b1843e06d4054848d0ab615642dc92af10a6231405880ed09161a8436840b1815212349578853118a215c3ef85b9007213ec3cb81c70aae15342ac855d016204840a4814d02fe061436886d5050a1a9435187430e8e13dc1878c2b035633da08fc0c11e9a02a42468d851b8635fc2dc82c32a9a0eea018c07d018202a413984d31e9a00c408f8d851b8635fc35482c3201d047e7a680c1023e057e74d8e370b72057a08fcf4d023e0b541608e6a823f3d34054848d0aae156c2ac811f01da03bc2458d371cd61a840a885b9255e2ce4429817d118a53dc561411f823e02a42468d371cd60544058411f8152123410686a9023d0836054848d1ae6054414e88f8823f16e4957954b10a501f606080a904e6134c7a681bd075612342ac855d1cea363c7828e4105aa03bc3548361041a351402881511b02047c18687d90fba1ef4472807d25163bfcab48edb010a2e9c706420d81de030473a82d5037a087c6eb85db00a60b84230882310da08321b0c0371b1d00c60188039006a34b2018cd8f00623512166d40b01da0ae443a42bb84b6380a152c2a51b0a0b3c6c442a585a20b5c73742738e1206d20dec1b518823b540608e79015212342de803b0782215c40386772792365416984c71e5506d630381bd038e1e5c1428785036a030497f80a90f26523c08d8209815629fa0dec0c10152155c3c9855d043e06f4303845b291e02ac08d41df84be39820dec0c1036a07b40548797038e1e143c992ff01d606f434d952f14fe008438d41bd838e06d4075878501824bfc2f181ed037a030405487850f2620a20dec639105e54ba079c03f0251030607980c10f0a1e4c0de8717043a03020dec2010e16551a098cf0107f903ce060821b0182))) (q (q (ReplayFast.packedGroup 6 0x4642031c003043e0884a5d848d282a018c20183cf0812412485b916f097e176c8c5918706e210348c743cf881245ea031c003043e0884a0a94bb00c60f3c2019180879f0f3c26dc403208d0f3e26284bf09b613841e7840322f91386201916c89b7100c8bf43cf881a100c8c190b50d02097c270885d11aa1642031c3ad0006087c1109415297616ec03183cf0d4e45d485d8413081a014c2ed919d0c1621da1e7d04f097e4652031c4370006087c11094152976018c0fe846d097e45c41e79192846b158411a446d886e413482283cf8ac2104c11accc907ee15c20fed4fb096e412a031c003043e0884a5d848d282a018ca7d9015208a176c206837120a5018e001821f044252ec2469415081a145c03183f32172177c8cc40638b7645cc8bb85610d02097c3a392c90a8622b446b4003843e52ec2469415046a131426484bf0ada103403180030b760b4c27981fd079e1a9c28b84db0be2237c4738883100e157423644db8a2e0fa421b841318b6149c29281ad0efe1e2c2b9869b0871124e04d85a687e7104c21b8492879f10dc927859f242507f690b925921c2494c26c857909c1000ea0a80032432179492f4003886e000c90a83cf24ad000e28b81fd0d02097c2db92c911a2236442c880707e6000c0fd41fd886e486c26d925c80c710342b694bb046a1324a0a806303fa102492541fd899207f4204920e83fb1324262848d0a9a000c00281fd0a92145c1f9886b111211a426c84092485152626484090a9115362db825f03f61ff424681fd0812152492184d90a2e174a0fec409248d018e206856d297608d425f84c5091a505403182d30b7617ac0fe81f9000a097c20482d30b76153491c84d90d4e4cfc23545eb85a616ec40188c50bd61024ab392388bd7200446a8803118a16ec12f860b0c661d1c20482d30b76559c91b406385a616ec204920d04be17c4a6680628b3f104c2b08489199115b6a5d8235097e1234a0a859f0b760b4c2f5856d0806480435386d111ce201c0fc825f081a48122f8c6d10daa1a9c9088747242517ae2cf94bb046a12fc20185ea8a9b490491a923d0e8e15322f5c2d32976123420685bb0812487491286a704be533c031456d8b3e0b4ca5d8235097e131410f848d0bd6100c20685bb2452434c91686a709b215b497545eb85a616ec340825f00c63b4440185872a95167ea5d8235099250542f5859f080648c22f5c403240d167ea5d8235097e13242cf84032455167ea5d8235099213142cf8403245d167ea5d82350992167c2018409244d167ea5d82350992087c24685610b3e103420192328b3f136412f840321aa1384407886310be201c44f859f00c5179634084130c0e332a2efc5db06e1167e17f850889b7104c2494235881252ec11a855709b515662db85bb2155136e26d821f282a41d480d85db0ab2100c8404559a97612dc84584c3212a423c2468371081a424a26dd4bb091a136c2cf8559211a422c26c840d211e422c849825f0b6e100c84085170ba61ff40fd8003000a0fcc94384688ba7216444183f3001a11a22acc2350ab1124e5178561092633222cfc235297650542cf4571874e15cc2b881b10f061edc1428a7e8b3f155c83a44f38d023a8a26dd4bb1b0e117411a840d0806155c2a4908f212642042dd82d304be1d1ca8681f8879f104c340825f19960f3c5e54235843e505403b823520ea406c2ed94bb091a103405680df0136100c0719093211e420412f84db098612dc84a83712115136e6ce94bb008213cc22e8d870a92136c169897a89e74234840908f20ea422c26c85170b3e05d4293802d036e13cc4c6459f97d226442fa84f2846b087c11094152976010411a9281097a0fdc20680ad0136100c2e981b70a4e167c0db85270bbe41ec83e907720e6158412f851717dd177e2ef825f055e426c84381ef0bea28ba2efc607132d167e83c909f212e4284842825f0b3d174e303947f02b6545ca5584390606137a2cfc4130a2e2f6211ac235081a0b4c0568589055e2e6a2ccc0ff02fd1626071809b01be02b403b821f2976170c02081ef29ea169c26d8ea70ede05fc07f858917f60ac43724589a9ea518488e8588846b103406c90ab0d02087c810941520fe176c029825f046a09b4153902b03de36fc03b94bb008202b406f80e328c2447426d85898c3e06f22bcc5bb05a61a9c2b6c86310be201c444856c8a0b158426c84e110be227c282456d88d6157600281fc8ab719940af4559a976155e2448607295d15362dd8b792a16001446f8883080621ec28b921e8a9348ec25f90948a6f0b748ed452b9ee239342908d9c8a3f1ccc29543718b66182c1d685170d4e22fc2c4886911120dc227ecd2105ba0b248a6443998aa312c21c8c5289ef14fc2988b5c89b7026c26782a5005913361c8878f0eca0dfa265c151262512ee3e185f6892715cc2b881af2939122e2028bb2890b1ec4303938088f70c24a0d42ab83c20aaa08ac503022e0c0c3d3834d022905de121817727c60a0a1f8c1070d8a0fc223cd1e51b2e12d49e5446385a237ca230c2d508bf06440bf443b807e06d220dc41b08764274257906a8877125c24c90708837539c8524419812205fa20bc6f11669105607382a8880f16ec16494c31102239a200c5bf0d12554a031c5b703f1003e007806287fb003c2fc43eb801e) (ReplayFast.packedGroup 6 0x86c1e680ff065e11463c4877f0e3111061ca827b0bc60e7a203d35f06bf029c326802d0566168a14ac0d304a60d7c14a43f398220a1432686e50dae446a068c0d115250d7e105861701a60e54012825304f60d7c2df85e30763194c1cfc7cd03910d7e12987212a7654ba14ad52f06160a52124c24908b50ab63ae8366852b0e7cac581b11821082e12a825d01a64dc420290f504164e4c9bc92f3036256149fa90f3055a3da43478f4708262a8414a8ca6855b19c420690f10076173c118420b81a60094129820b01a64dc4129840b1e8e09d6a578249a66a54ba105cc91272e2f240b091a10bce20c488d406f809e00d403787d10fae202442b820b0af623ca118c5af1af9034e118825f04aa09740698253049243f4762911d28c2187c0fa42498462095412e80d31f8610342058f4721e2088410e8fdd215a0374a5c42318462092407389ef04ba097c13a91e3046209240728ff5006616c406c8a810ce211441139585185e46ea13ac40b0461092606982378616304a118c2310616034a118c2311f861a6454042319826097c12a825d01a643f47a390fb081a43c45408237044e09d41184237843642b42e88d651d6a2332118c25504ba3d1c87d8fdd118243ca069c4bf088208c412e825f046e088c1af825301a63f0c8e1911d239a0b8cac291bb082630741448ca6846f12fc1298231004a53d488e94610116038c06f82ad0c3e092403b82250b4e1dbc0de8237054a0ec40bf8c6b0a990ab601e805928c2022c2ca82ad049109d6245958484630974012825504be381c87e82310b7e103487885bd097e110413a82231fba178c54086870d1a101cac294192a2a2ecc95c86150586168a13ac4bf0882097412a825f21fa08c410f80e51e8e2a04856840d21e200ec2de83f321e6101487a82751d2512fe7558c12880f036496690f284630094129822d044a00f402c8a930882039454087b12a8a49d42858ffd013608c21f9c48b28290f3e1068218875b016c5494399841a168a14ec0250bfa16fc346829d0b450d7e22b8a80855b0094016821902e60ab41d8430d80aa306a08cc30d06be293408c8a4686bf044408b8a5a861b294c543810f14c10aee05680ab29510476826904b209e41141f99046810b137415b813d02b5018e6ab8ba480070474a3f8607081a0214031821f0006042c2048d7905762f2418694ab08720c0c26f8a7d15b10c3680382d117322e9215dc5ff297607bca7a85890236199208ec607010a018c17d821f0006010425f92b500f602dc7ef801d002e082440c808305a2545c08e8297150509be21b855684a32cbc10a92b511c507fe5ba94a0830b17d427c412182f214a208ec2950532311a042d4bb010a10dc056855681df1ccc2924085881a094c03182fb043e000ca5d848d282a01042048403016a02b40ff84bf01de12f408e808504c600dc17d926d04de04843ed880304a1048607887f9024248f40c291c684df48dc91c921d2aee4712042c03705a209443fe880510121f7427080852412435c92d910a810b0eb43ee82d1006e03c43fc8571010a4432128c2d129410476a5d8409080602d402082fb015a12fc07786bb015a15cc15c40ef84a6042c24682d1099e03bc922923d24424364905924702aa0eb42ed80370b6e53a44b3840701da1a8415c913e81df094c08e82630a564bc416880370576437488a914504de03bc170880a823b0b443b6811d04a246f41e791ce84a306143a68b40823b49048e68155030a04720ffc403081210341298063043e000ca0a94bb098612dc168857904c60944186803703fe492c91c9245239a16ec2c241ff806e16dc0ff88031002231441e88d506be0e6491b8e4323910e663a3928b0b0e18ca1afd1cf248e0e640c2835e8af30b4429580370b6e07fc3fe880905764374907925b22290aee01b85b703fe200446a82bb221e55cc88442bb8b6e0aec3a3922115764362295d0db2496489455d911284a3018ca5d84c3096e02b400b80a105f6087c2e1804104a214ac3c8878b0f5e2a4c37286c7003a0ad2295c28500aa2a4a128c21f014252ec001810b0986018c17d8409015a010412893270b3a187c29584bf056d14ae129848d0a5606f22b9c01d152515c63e4804900f515b6286854c8abb02443a9454d81fe051a270d21d0ff2487a25fc15b00ae01ea08ec11d0fb6200ca5043cf8e8e4f12031c2210806018c00184bf079e1034282880111aa1384204918e89c316ec305825f0c661d1c204918a897f018c10f8003282a12fc27091810a0a200446a8549081a460a2a4c7470d02097c31844e1881a138485e82dd09e5138627087fd0a0b16ec55744e18f7e3a4a25fd16d081a1382031c21f0806000ca5d848d282a01040318235250212f4204916f22f6462c8c49187006e145c26c80f108d22234403840d231e11b612f8b22846b10248c84063a9761234a0a804100c646148b690b523024a0425e917f0a0a45f2031c003282a52ec20684e1082612fc03184c3096e468c11a919680c7104c031846d1b0e466a25fc4bf233913868bb84bf806e1a04746446d8826018c8c99199046b3f34340885904be16dc46892c880c710dc11a4003a82a52ec0208221043e000c031840909c2100c25f9047209e4154940846c897f131426484bf233645e48cb918507e6467a270d0490992)) (q (ReplayFast.packedGroup 6 0x83c116809100964e5c1d18de505f60804064826d00ce0e5412983f308d602c421b80e701a61bbc0c140d3982a137c0ec84790976122c63d8569195502c660a84df03b203241ca804b04a647bc9ee80d307060a5c91f87a901621bbc0d5418383561fa43d483828247193425f4091881a024205bc24b05010246221826d00ce0e540258253012254bc222830b28ee1ed4a9e92b5044a048c0d8821304220a0c03d8617097e35dca2a803f016e16a418e81ab1a4e176438e8d530e8234c424681828123110c136806704a60324648807900ee51fc285822502460804109820f016e1c7427d825300964e5c0488c1508d632440648069072a03946f280e3174e0aa40bf8323063a352c69381350d0632246588cdb2a2e075c3f394808a17032413680670096094c10d8bfb18220584372876309c32fec3c5879100ee01e4064826d00ce0e54a4980e30b4e1ddc15286c689bf32bc14b8ce489bb224c64444d78046051a265c25521d112fe1368067072a185c13d83b0864709b40338395049e17d425f4091864602446bb44bf864605fa25dc297128e3392245ccb114ce32ba23cc0b1052e53c2058c0b1195d11ae62a8297187911660258335052e4c3a221c22d0616110a222cc5505322a12221c227042209b4033804b04a654bc221816104f61b9405380ab0136305c01644438816012c129952f04da019c648822704260e549ee92db0761105659f8ac715fd101e3ad876103550fce381871303550f6663d82ff15e50f360d981c501d50ee63c387990d2d0d4e75f88ca86a3055c58342ad8f9a1c6214ed0531fd2054c8cc42958bde195213ad01104924662091c66b024509765de94a48463545c0c7829705322a3c17f8a82831f08c414b818e8493055c0a890a08463293c14c8afa84170804017817f0c4e0d820f9c7a90ecd04ce068813281a7080467280d319622c1c5b0820f045a1e9c64482fb073604dc4228847220e20b43f78cd329020bac5cb8cdb08b233820e1c1b90362067a0a5c14b168a2d3a0a5c35306a22d8a091c7910f06058430891a110621c62069cb6106a232c205bc3950b8a20dc1568652809b0c2ca97404b81a60094129825d04aa097c09190fd029602dc064804b050a058402686e482931e2c012803d01c601dc3b78777065d013606482850f16022c75390c52872036402691af008a10240018bcf01d63fd419781e10d763b2c8f28d9729fd0136862943901b209b42de81c329de3fd2025c0d3016e03640a5825f04ba095409190fd009646bc20491cd043e3fd49828033080610c48e195852376104c0a48297194d012e13d80c901b20e542de81f31fea012c073804d23760144ab1848d0462010c20a806108c1013613d80c9072a019420a8230809707cc7fa85bd04f6032406c91cd01d6072c1dc84110866506426b85bd1d863b1c10590d127e6477c8ec884d109e002c026804b0766220c43c91d30886111424b846908d6158c33a85190a361aac98b420ba1a2477c427856115e907ce13d80c901160e5401e805901c61fc415482a520ce082c8e940b78296097c12e8255024643f40698253016e50e40f98485049107cea1c91cd052a46bc00184031fea470c06e8275154244140f94295a18a50e413685bd03863fd4027823b81ba4fca0e1d4150f9e46ea05bc39504f209ec0e18409235e37cc04580b7047608c61fe8294838709e410f8ff5072a473406e81c3235e100c21891c32b0a2a840f9c4132375070e06e808b0b7a37cc05b823b043a419c265915e8297097c12e812301a609b48f1814b287243140e180c9050a08c440488c703e508c67488d6b1fea54fc8dd41c384be0974091825301a6052ca1c90c5038610248d7803b23c6174411886710491070e12e825f04a6473434c82748297052c12f825d04aa048c87e80d323c616c414e8ff50066070c8d784091fea478c8e688a52376100c46d41c3853a3fd48f185b10386036422583b9a7e6561402891ba83870a748f191cd0d063fd48f181c31e210a7613d827923c6022c1ca803d01ca01643f8954101c6473415482a50d06419c8e9820b235e100c8ef91c30936145c669817519c1082e24f93cb04360b448af414b84be0974091825304aa43f4105814b0d31082e12f825d0246094c12a90fd0416052e20491af01a609e41ca872102950a5623c906682970ee47fa91e301160ffc98f8f112386477c4268883016e08ec83382d10592457c89783f123a6052c2c18b368477022c11d819700c20aa205bc0b7284600548338d9705a20b248af83d9225d082e09180d304ba097c8f191cd04a6082c8d78403086209d2105c68321a2070e25d884e8247034c1058617052a198c5d38123038604cc0dc829c83871a3c5d38617072a00942f186cb0c02070a091c40b02450e668b082dd20810dce32087ab06e61d5c1cc412381a60a543318122852b082c30b80d3004a094c14a80c907e60f342df84410ca50fce01283f2879b102c105808b174e034c14a8617004a094c109821109160f345e78406879b022c5d38395004a038c3b785a7079a03fc9af448b81a609741058295081a03641298465080a16a42189585091612fc8d391ad1fd623048d244bf84ba434442787c3097e3fcc96691b8897f53942fb86832365122e5d3808b004a0844053802d02e611942e2839501c6) (q (ReplayFast.packedGroup 6 0x6e5c392e1003636dc10c421586ce14aa0f1c1e30429068603782228337037c07c85a6804f51fc013406f8bc60d82013c05d033616fc06382890096094c13a83950192324432987610ec61d6c1668843004e087c27040278336012c02e85bf018e094c13a8c910ca61d841ca875b059a026c05580a708160a245e78379004e1c541118211053a00b41af84dc804f066c12980c7051209d41ca805d0b7e012c64886530ec21d6c16687cd01560de4202840b179e147c8f780c9108610c49c7840d0136029c3b180d90e3608745e4831d004e06840378c1483430a24881847880df09b46c1932500621f040378d4b08d501bea558439052e06842ec8b3f00de550c80f40278096066c02e85bf018e094c13a8c910ca61d8c14480c90ec20e543ad82cd10861f3405583790e3608745e4831d0d8e0bec20591ef080a10c49c7809b014e0ac4013846b005a03f427e42b19b064c9401887c109fa10e422c908c855f53d4157429d8746022c86481bc84bf0e549b8866d074606f2124c25f04920a72157c3a3223a06f2140c27b0445066e063828900ba012c12980ab0136066c10f80e301be169c3028275072a2fec5e482a508861e443c586e505021b1a13ac0c71501066e04d80ab014e031c144805d0096094c0cd8275072a181438a837f04460de4372827b04224ecc0164275833602ac05380c705120174025825314fa1c541118201005e0dfc3c58379223a0e1c26b8151055e4b8419981ad03720532122c38709ae0544157419b8156066c0638a81048a10dc0738455182a11e47f0827504f6088c17d84a084eb012c7f083a301920e5402e8bfb03ea084412f82a904e909160cd805d018e2a0406493250c0a026c05580a70512012c12983f723de009c01682450f221e2c1bc86e527660acc13d82230e161b1c158938508f213f42354245818e01742ff8a810156012c1298245272d13363c887830e35066e05580c705120174053809b0bea066c10f807701c6037c2d386050dde11d441283cd09f2360c54043cd8fe60604152419b8336031c144805d0096094c3878709099a52fc1bfc6050dfe17fc0e481bd06fe094639a87390c59066e02e80c70512029c04d85f50336012c12986ef00ea0944302844b2b0a088c385837907060e44187cc030391094604d80c70512029c2fa805d03361bbc03a86050096094c1e68bcf04a20de4187870b297d0c3e3c182230e36561486493470ea1094637781c90705066e2f086f6832b1cd419940c78c0e0176063804b04a615742b1805d0772058202ec55d0c8e094c2b180c70096157402e819a82c300f40ca92b502c1066e01e8195002e1ec4205869d03360c2c128419b8f3200f41bd8383033609cc18745898f9a1c5a2b1c55d20161574323825328fe510c025455d8ac615722c2c7630b8a0a361de86528513019c14682888abb017413e805d153d0a26033828913f5147639d948889af097c12a90ec861f190c7e1809f176200b2099c133061d08de0b9817f01fe0cca063c0c700ba08dc11641f18036135a063c0ab0aba402c2ae86470aba161402e8fc30096094c1c081e708ae433c04d80a7179e14749ed80eb06662ec406381f100591616025855d04a63bba28ec77f0a3915e66d18299051a292a2b8cbfd254d15a62b48c191b46043c532456985320a3452c44178f6a105a2aed53b0ab9158ea3f855d80ba2a02278c20d06c10e1e12f8ee285eb54440d8900d0b2a0d82099c78906420bd2048d2f109e10176048805d02660e1c9bc405d8122012c129805d0aba4e043d5837a8abb0174048804b04a6191c1bd45578962106a192c41b096a47f202ec05d090a024202ec09102664bcc192937900ba4e4c5494325864a04cc04892f304264de40dc866304da019c1ca87b10aae0ccc16186388aaf1e246a0850a864b024409992f30426198c1368067072a08b419283f30a17184c39a85a2864b190c048413381222d54048866302664f6c3ba855704a60c9430b95831aee086c44e8214864b024409987b90cc60e54025832503561dd430b826d00ce1f3404881330cc6190c3ba41338aba155c04881330aba142c2ab455d8096094ca214557aa7602445aa83950096094c1bd82270122198c116832507e6084c1368067294a1ec40c187170dd618e2239c6c7054a11cc0a3452b8712134a294c831177913769d983330e72168a222c44509ce0bfc26e424984923f540aa901088b32b8414b8ac708b1146e20d8fd102a21df228cc2a526b5137e26f84b1096645aa26fd169096a467a1f5c4af209d0f8e1f583e28943012c19a8c1509be11ac9f78cb119562d3c3d1810f027102c6827919f09424652048c09101620894116850b84222a4a058c30b0161139e5288299160d12fe13680670cd6199c33281ea8977116ca579006891718740d542818dae0e0a0b0c8e304e62a4a058d2c3012351fc05880910096094c0b08281044a084c0558245874609b4033838306f21ea412288310ec90a060558280888715742cc432389ce1b1a140c26d00ce094c10d8bfb0cce19ac140804a82c309b4033804b04a62f249cb821b0f1605843728bbd0d761b5c79040b1a8fe089c04880b104a6012c333821304da019c0558281870620c460141838dfa1c1c0d540b180964e5c11680b107460e541f980d38f664d82058c2270422) (ReplayFast.packedGroup 6 0x8742b2882714fd120e0cb84828acb00942ff82cd0a3e08aca2b91aa8a5b50ac26a44f78d5a01fa015c30b00550eae17c827e864f0c9c1a08ca486670c14199402b84d200ac11342b1816a0b32015c0ad0055033e246812d095100ae53f80cf00561c342ba402b819e083c10986510c3e094c27b85110a1e506413380b5059a04b415885650a5a0eac16a802a8acb04b41c98565189913de3d984f70e2d18d6254839318990e7e059802c819f099c067437f83de084c13d839e84f3080401781ef04f2084411f837e8c670a6c64440cf816a02b4205864f0ca209a412982cd14fe4dc431380ce867730dc61e833b167518c6a0c92a72a29189e9b895850556557413f4625840200ba30fc1ed044d18761c7839105b5186e5428c3d05363152067d4af23963fb442891b2815f033c0574619866e2d2230ac7811471184e542843f18a5004e0098dc68c2301fc7b8849d1ea518366548cd305362a8a304ca87187e0a6c63345fb8d5a469a015c02b0bf5180628783e08bf717ec66a8b590a72333a2fdc6ad2355159662b8541167514c6634853118c514be297853b18e514b66048db925dd0eae6dc944e8687515c89a432797020d0c5a542d989a24bc41c942c5864e0b64162914c864f476c165912a80fb187c193807d075513e6399852c883319543b342558036439a047c08f0831052e0a5825487c71f8c96c43d98a260f8c27c43b9a9a60ee41ec44df91922b42166c5df05990fae26f904307d6415202ed4f500ba2bb2241c1250322003c01641cf839e29521c4c1dd03a6291a197c389090506560ca8263065d02ee05d85648be3170ca63457588164e7a28cc1b10ae913be277851887bf56141ef45e98be2448a2f2cd150bc90f9e0f783e70bd50f7e37c83df1bb217a417b45f98c36187c0e345f785b245622f8c2cb232117ae38286fb03920d9c47b45e7819240322f2d15d05b2466a2efc5df19660d6c5a745df869e445a015c02b19510a56601829489bb00940ce88ea851b0ef4146911b076111160b984dc883734bc07f437f805a03fe07f837e85ab0b5420d84b30889174e3ca87870e3116a662b8c3710762cea2aec55d0cc9168600d8b9a8a6714cc536459f84fa06aa2ccc01b1c3d018e61e801b00c505869a086bb020603fc0b082b684e3297413845918036515a2bcc7a90e3115a696783668917186424545658ce62bfa086c42f021a10b22b1c27d080d03ce07e80f28abb187c30d818284e3043c138455b80ea092212ac255177d155e3d48768857b55c415e45338a662c5458e453389fe31b2295c53d0a762d8a293c7890efe1c5a28dc78b0d8e1d4227ecac916bd13de375882e89eb1b9414244e791e21f2ca8141398a0204e2010c495004113860ec85a08513098c14442f584f20bd226bd4a71031134e2c687f48517167414544cb803637e225dc4950e490aae24a8690853f006c14f41778d860aaa066c0cd02ed128600d87fa88eb04fc23a449595a6005a106c201041911fe0eb8fac88f31e44aad446b8686159216bc2d705b2415222cc459208612548b24459892212ac8254027804e528a16dc2db296632ca22bcaf3021e2d3a222c49b0aae47da221d1510f5d100635691668467181c32482328773534c17e830315dd0e8e6438b05060232ba1c3c39f106252f21bfc10302fd0dce185837c86bf0ad423f82b686ab475c7f792e723690c86303832085630ac47f84333aa2a089a192c5f509e90c863d585fb0d2e197441881ea85ab47f419291f508350b3659d8c3d06aa315a158d1dd10a246da156c0ad05610976303825d1b1608cc15682248467362c3d583b9046509763d5869d059a1a62119d4990bf609741198830855b080401787ab0c8218dc1b982ac859b197c5de87e10ec6009212fcbbf04be0912159c7b10bf50ac622b8082855f2b445d587d317a5020e00d80832a890aae19082b68147025c051802c853b0e0c155837a852f1ec434e827d8036020a13acbcd1c722f4a12fcb27069a2e6a12acbd706aa2c9a124cad122222f4a106c02f041909165df93ef17a508ae11584f716c614cc67141d582f2149a0cdc53f16b100663d88bff0032171438c418f8cca1c5a0b0c39102fd055e02182d4818f0b4c9e5405d8c3e06aa025c0e30335009e16882d32129006e129804b004e006c02e839502c1017600d8253004e031c430838f02c2012a026c1d514c5006e0638027009a0914a9e830b00364dc4477845b295e1114265401b80ba0914185822328ee06c47ef85ff009a031c013857904a601740c7840100960e3c3da840d080a006c20581570e121bfc0de83bd0cde10bc1d984d30a3609f46694157818e009c2bc82551fb6055c2b4902682af05540ab8fca809b031c02e818f0b7e009c00b804b04a6185c2328249088201341114249a7c20da44304245818e09d20c7c0c7004e094c026818e846310246a5418f80ba09141ca80c7004e012c12981610446063c1d38231053a097c25d4231804e031c12484e6831f0914129804b00ba009c1ca81610446083c063818f04920a7411884d68493094c025805d004e09141ca81610c0a17fc00b8249170e06746f2887f0f06199c2ad4289863a0adc2ce8aec84eb009c961424584a6009c0638861071e012c0b080c7004e094c430857900ba0c2c2ff804b0446006c12482af0489))))) (q (q (q (ReplayFast.packedGroup 6 0x31e03f8f711cfe1844063413b80ee01e406580e302761c2437d825f004600a41e683250852032c146843284bf124c055813b004a07a4a3f828d04bd0a4615680ad0b0a103a146c0ad04f9097e01281c70eb219aa0f4cdef030104ee03b8221027607a43cc8613030252f4799847d09ba143421441e9844251fc2ff813b00f201dc071825f005a02b4033801b03d1097eace84e9099904ee07180cb0836032c03b80e300460f3403c86050052097c799842908ea354c17180770196038c0118029079a087ca1c828d0f1e1b1c09d428d80ee038c01183cd005251fc156804b015a0b541a9425f8f221ddc28d417585c236b209dc3f90c5904c652b8a788247125c0fb40e197aa29bc21f8bd28057192401540d395ba309452840bb8176097c0698715015610348f3852d0259034e17d80bb0612097c070828d01a651fc07340d3815a51fc08582ad263a02ac5e7812d0086101420691e71d9610c423a81750a5a13ec16681310276034c09194ab073a544a146c0ab0176038412f947f06120a3431e864d05221d843ad8031079d0a46056947f01562f3c113837925c20dfca20428d815a510a070c0e10175097ea3f80bb008602b405580e1025204b47658475091219043b6814b04be1c5400d8249058a2e6a12fc2ad1876034a0dac24904bd038602180ab01c1039e05682ad0c51038607080e70369034e00d8bd4817702ec10e829128fe17fc302871506121c0438880d3004a0ab4056828d015602b4012841902960d545e7839305ea006c16c8b9a8727052c012840310fa147c26792f107264cec2564355815a102426a82f480c709f45fd806285eb12a42ea42ed855a18640878424852351fc144c0ad01761c04a218563085d07ce00d8bc517222fd20f4c9830522189a075c1e90196113c0754177804a2fb4293890703e5048e6298b3b187a31c462840bb815602eca3f8177015a0ab4113911b051218a43d482ad04264e5c09185ca851310343b64177817602b4a3f83790e621ea41848227041a05dc14482ed086a07ac15c93972a6d0bb605d80ad28fe0de4398827d07e505de23f80bb015a51fc1bc87310f52089c0f68bcf2882022c86481ab120e1d9205dc47f0c6a05dc05680bb03ce0c141d2930525f6089c5e7877f2a720bd419840bb815a05dc31a847f05da052c06c822723de0fc461a83f703d614cc268941901760d52299c2ad01b210342018c3b05c6133c9bb853306a90bb63818713061202b431a82ad0c5209f42b241778c6a11fc0568383044e0bb40f3930502ed18d605686690c6912b600d91d5095a18e2335c0ad070519a60568643a8fe0e0a2b2c565272d18d61c985a088ff102c31a439d8f4a11fa0bbc39d02ed18d6a3f8634812302442a6463588aa18d22bbc2630aed18d61138643015a19a46af852703e603640558409029613541aa80bb012218d2334c0ab09f602b421b82fb0261196e293956e8c8702b431fd443085f02ac31f4355885e0d5230cc01b0cb62c922eac2ad0ba9109600d82ad08490a563b29369052904ee6428b0102762bba1a9c01b06a5175600d827d17822f945fd8291171d116622c85d4859b0b349af833b8676190c1a686188b9700942e584188ccf006c5e641a1834208b232dcb2116590d4e7cd8be4865316ac33c83531c45080e101832900b9194e4849155059242aa327c1ed00ca00b2298c78b0a61191601286550aad190e9e98b4e8a471e1ca0841318036097a049c1050126148c098424fa9224d4c12787370a4919061c1863f86f21cc4ab74639a3c2418c290912c839f07340e740919c4e02421b1c27d06c6218231bc20f2871166e13e8861072a06aa2cac54f0aa6155467943a990621f341d44535841a0862298c1ab0bde1cca297c64b0ae906ee298852f18ea14d4637414d8376053208dc5950235030e3a480c2832b1cd40ca44f5892a13d2222c02908890cfe19f8bb685eb06e417a42b38b360aca269c49509a518c600b82ad1421189e00b82ad133111ce0df8472879b00a41e640858d760212220c1ed0881006600c8698841707b4105437189320dc20a4c0df029111860218460829b06b40a6411b83de046a061c5b3018514c62988c648c3f0b5c76589ac86b329dc5388a75087a2f6a1a5c285016e06e49af433f86960cfc1ac8c9486af187c1ab834d1789187e595834b16a517de13e80b710c1159603e81aa871307641c4410385720adc08193548733006c53442d785ee0b5c1cc45378a6e0b4c6d345378bee369a17bc2d1059e0b4c8344217842e0bda217c8130a6d0f3e1e78226885b10b421787830ac9184e0e28799102112b683184ad23c114de29b906089e32044217866907c90c7e3098c5482ef05dc18f84f08aef4ecc1be4575881a00aa28cc2110e9d0aaeac284310c6100ae18580ad0056099c1558a7e8a172a146118c5489f302bc21940998132012a0bcc17909f10dce43f938506490ac635691f0855700f4549821b003a0eaa134c38f072a29fa132d515019f4dc406741f585564ecc1d540cf8c4e56142c5951c805700ac38a8269291602b432882690056033c132863f002e16fc10e85ff06e60e4428581f5056219bc223939e85631ecc28c827e819f09a401586510e164cd415880cf0c1a102c2444565836215da134c0ad00561944185826904ce094c05a84050b7e) (ReplayFast.packedGroup 6 0x4d9a0d9c4490005055e34790ab0ce22e24060908882570afc01f409f8a1e01d203fc0430046027c094402f8256055c7d9802f003601fc02184f7091a12740f14157805e01fc09584a1100a215400d804309ee048c24684af29b63e32017c1f102ae04ac0e2878703661e54017871704425354134402f808653ec262812d1d622e7c9e8802e83e304aca5e94fb0ba5055e3cc87870c0e53e2095c12b04061e3c3c38795071e055c303859a82af055c095802f040200a411141578e1604ae01782010256081438682248257372c03f801b02ae13dc251849103e1037e021812b0ae600a406f42039b963b5c03f41f18086078ea6d8f7c82af123426484f681bf038c06f81570c4a0892031c2ad00c5067e2618de6823f02ec116408f83e2023a086c7b5060e24ea05fd40111f502562e484c310f901960a28264807f043401d9135017e043401f91530b62019485985d1012a451433c85f31196235401d9135007e454c04a9145003649dc0f1410d80ca42cc01f91530ba202548a28071803619f46b2403f812a45140328e6900e200fc08680d9023e44d4a7d914d0be2122405d947f224e269c8a785610745047e03290b3007e52e47f2410d80ca42cc01f8fe5009e02548a2810d226a16f411d410d80e202548a285c329f6531c137914d012a45148a78561007e3f9403290b3009e00cc20880dd2b4d00fe0388095005200fc2c8913529f6000c23c93ed002e00fc2b984f880e340fc086848d00e23f94a5d91350442118c8934071821a40fc03290b3009e047c0389134823f04342468de680e316f403881171be5043600d810d0d5a44d2086c10d023e00a42d6411f812a45147f28403227610348aa860b023d043600d86ad226a04342db80be821b02548a291370036019485986ad226a014c2ed903f006e1de4136814d1fca00a40018221224e0b442018ded021a29e20a6c01b01ba4aa2060c5b7003603042504099807e49f204ac591081244d2032c06522a616c404c913500361fec4028855012a03640a68e29033d05360329153013244d400d87fb100a21547888fe48133026405fc40d22a9026603291530036026405f9137029a45144068e5303c505362048098817f026405f8409228902fe201913b00ca454c00d927711a2097446c409980ca454c2d8801b2a6244d204ac06522a616c400d823722aa19ec04c91350ff620043ff88d50f864b2489d8e35012a44da04cc40900ca454c11b91550cf6080c7f2801b03da39a48a2869904be44ec04a9137017e05345558099207d02561018fe5043601948a9823722aa19ec02c85b1003607b473485ed07ca4ae4a8a826504da025414f881d0ffe07e4a9389ad207e098c0258b8684bf08dc8aa806522a6006c93b860b1b22234446c913704bb21644038007ab0a398c2088006840739a40348065045a02ec8a9801b220244dc81d87ff0f86200446a881f0406455495085810995080e00d8a6f045a080c13683330c9629fa101c29f0ce215d2032c25d0036019489b80510406455420683428407006c2db92a901ba4514204834280cb019410185e3003639a4ac283e5043a449c95c951504ca0354045826304be40fc5c382a903ce137a12fc2d102a22b3212ec21f1fc9080e1019155046f10342c89134840744c400d85b70b2244d4204821f228a3f948a7868100661d3496b40bf8b6202fca9341e988121a620f1c4032275067e606903e829b006c9c1403180620154008814d032e09ca0c2c2ad015a2f520c0d2b5170d05d62638e4882e31b5c31640d79b66035a08dc7312a69035e0b880d7275237fc2b787ad0236067c3b693fd262a02d4386881b040606e4141820882374ea422a8377023504863b281210e5a1cac316417188164ea20a4c8a9078104ee0ce876c824311443b240d79bfe143c3d6819d2752102c3b5872d1bfe1db42638523262a4ff40c88455002e111c2b788310e121cfc75880f701ae0f8410985ee82370dd4a9740f985062182065c4ef02fd026e1c081e306f501e613e94a510c101de185825c8053088403c807728fe00a400194bb0156112c0658403015a026c27882e30a1a11d4266802d29520092031c063178d00a6072802881e716ec2de916a818f09f41d84063855a2dda014c13b0c0a51fc6bc82ad0156018c0148181018e1694012849526fe071c3ac82bb0dc5031e10f8d790156018c37d802903021c1409d860528fe17fc06385eb01e61b5c41885dd091617e4148826b04f903ce0c080df00ee01e415686e30ad2524c01680f3029202b49e640f38aee0e0a063cd790156018c37d802903021c1407180df28fe17fc03b86650dbe046c1de80c729520df40528739046d031e06f8605043e018c36c84f528fe0ab413586288053038c06f807700f2479c096843b01e600a436f878f03d21874090822b1d71018e055813b282a35e410f822101c6037ca3f82ad018e018ca8994ab087202b404d830306f20c441c885a7009603fc2c885d880c7031c07180df00c64b8496f843b01da00bc03f8f711cfe393401d817480c751fc01380ad055a018a063c09b004a038c06f947f00ee01e415685a7079a06140639513295613f421c8303069a0b5c736804a818f031c07c80ff003605c20c2c6ef030905c612f848d0a2605c212fc537056216ec0fc8803118a1b44a6186a72279)) (q (ReplayFast.packedGroup 6 0x7c406540c783e2031a144c1f1051102ee0f880ba856707c418741a183e20682158c1f10ab9039e0f880e6855307c419741b383e206ca03ec1f100f9055e0f8815681c707c407140ff83e203fa153c1f109150a960f88406842b07c410a406f83e201ba0c1c1f103050a7e0f883f2801f07c4007429183e20ff2147c1f107a10a360f883bc84f707c41d7427383e2348a044c1f1011109c60f88360839307c40e441c783e2071a0dec1f1037906ae0f881aa82ff07c40bf426fa392470427991de8153455c8ae80a922b509ae0f8827b07f908ee258823a84d3130c9ef426380362e34537829317a9097eabf84f484bb0dac11e826a84ab0dac05f424f83e212543768607090a1ec4331871906ce18ec1098224849b13ec9e1423f841e506c11f84428497146426b42058f521b7c0f886ef0a1a55e438d80290175077e0878c4c8083506423a864e8007092c82b840920ba081483385b700361a040018fcf006607ec40088d508064b2482d40038082419412590570812417410290670d02006c2db800304421044201904120c6416c27992c905ee23446c388591f9a417a020c04104aa4172020c0411f9e077c11bc01b2075077e020820520ce3f3c33c87ff0f86383c2c081de80830814833824b20ae418c201905b0c16095482e8041009e1d1c11b832904990106125905720c6100c12a905d008208dc102906729ae361c8308dcf0ac20974129825b204a4a64045824f1bba337a12ec25520ba092c82b840320b60814833823717ba093212ac24b0812415a126c5ad20b1092e10286f320cd08ee257804e846f02b400d823728ae415a11bc2370812417211bc2ad040a419c00d868117a908162068204846709f4a979397018108162c890568227044c43741f5847a07d2101c50d0e5d02fe11e832b037202fa0fcc211075507c61ca838f018107be271949483d700a403d41e98dde0922025c78b09023742017c02f0095079e017846083c7011caba4031805e00c20eac5b5259101f63bf807c83a700bc15441cf872e03020e2c1d3039d01c615680708383065c017845e83671d041ec418f838211ca0bbc35b04e1055e2e085ea823f23ac1b940e78086120a03ec78b00f9038e2e083e681a7140c23540c181ce030453f82550c96095405a8a7f04aa047c0ab8a7f169e038c33f84371966058c069415794fe095400b8649046655ec190870d1805047e2298cae8183095453f811f01c6095453f80170f621bb40ab80c101a5055e071825514fe005c0ab8aad0c9208cc19080b50cfe0c2427d8a5f086e233c548415794fe181c00b82550dda1ec4071834f02ae0acca52867f0cba10dc0bb87eb27de14ec27d818f154505de071830301a5055e53f864b04a904c617e8a9081c7300454240c184aa29fc43881db06060a3c00b8a7f04aa030461394b5108e22dc3d086070cbe19743308c1d01c6047e229942081c74b4c27d85030e2e199460f40c18c0e192411983212aa21c343b2407184ce0304232811f0052038c03881770052185c0f787610b110306133864d018202ac32140c184ce038c2c7811f005201c40ab821b0c2e0c240f5852717f6092c0609222823f3f0c133811f0c2e179c0d989e7035e04c414e41b383ce279a08fc11f0262099c9f08071023e0616398855682af00a438e40e39af23f0c0ab80e30261055e071811f9f860e54038861704ce23b408f40e384ce3f0c0ab807108ca171c1ca80c903de2e9c04580e282af3f0c038861703de2414064865104fa0a1410d80290af104c61ca80710c2e02ec11682230b7e1102071c0e30ede169c025817f027e0a9458840c1849a008c15c40718b8a099c23281ef0b8a1ea430b87570f9a53cc2cf4053960a2b7c528404f803604c4204807100a63f5c84a80c1081a42ac0ab840d0ab201c40298fd7212a0874810804f0299055e3408184818301c484a80c100a6088c038815720fe50642868de682af01c40298fd70b86014420190890826103443e90ab214a12dc84e8fcd10ce216c1eb857b0299030638a80718812103485581571fae010485480c1212a19e485281b3214615840388ce507ee4fb20d9c1571fae06cc1e485930b1642a420690ab212a19e420181c5214a422402080c100e2541c84e81d52ac101c6854840d21564254201908920fe173c7298070838b422484a80c100b60c347de907e836742548528403211242a420690ab0cf2055c7eb8041018236fc1e284b7213a145c3188ce103aa149402d80590f121dfc2984185a14603041a8905482af061406e8156830b42a420690ab0cf6006c0c280c11555055e2049094818303047eb801b02ae156401981fb10022354855867103664b2484441b38366100c83841b382ae1bcc855415780361034098d45720e10306029859120e210340f4405380a61644838405380a64254001821f044250e48109055003610348558559054e030481581f905ae0afc01f8263063a532a060c80111aa006c2db86812592100c844405380a610248384053818200a410f82212042415425087fd101215cc95a815720fe014c2ed8d6b1c423a5c13682df05c240ac01f82bd063a3aac098415780520eb2060c21f0d261a2c34790ab036641c40ab907f2042176c029801b0ce236fc11085fd0c0641543fd80c10ffa42244048e211d2e0b84815803f0586) (q (ReplayFast.packedGroup 6 0xb8c00483b485c700d4002803105c60cf4a6f807285c70024a84426189463dfa004c00d04b60bd41ff8008806b0034000825b04c23e6401a82cb89623e52134c40b1f3d098600684ab006a00042de81f705c621340aa87bf1d1e0bdc10d8df0801b0004134841d1dee0b2ca84400184d20cac000809310ce216c006400186560ffc17a825b000200263df884d04c2002479c426190ba21a42aa85511f1e15f41f640099e923cf42da84a30775000619583ff0aaa15442a9826105ee0f541e98009000215ec1df884d10b20fbc6a6821f1bb50cae17a825b04d2107418983470b6a0cac1d084a3077621343df82f7043e0e3217ac25b04d215542a885530816101420e831307420d1425182f50afa15ec1f6929507a50bd62aa85510aa63e3c17a83d500120fba195c269083a0f2c2da941304c10c663fe885901250b2e42e88690127102c1ff80931df9096e18c82cb04d200c420583ff1dfa3b64acc886710b6542412d431986560b2c2aa85510aa609841ea83d300120004024857b077e213442c83ef0e8a0c64165432b8f7e1392165c2cb0f7e213419542cb80625424165432b84d2434420e4269800a002e01885c910fa102425e833c800b002c002826908120c4a134c005013301141348030800b002c00280311dd60cac6c684c701310cae195800b000a3bac20e85552b26221442d8321065e3bdc07286b11a850cbe19082f71baa155477b86b11a86086ca2c432b800a123404c80f509363bc204cc00b000a3bac20e809900ae221442d82f71baa0cac1a48d42865700c42a994eb04b71c2477b4099821638fc07d817480170014005848f07421024778400b8016221c434888510b600142aa800d081a10241a383a108063f341a2400daa12096c77b400b800a00c42aa85510aa6564c2348467001a002c2c3858307b6217443483f501ea372c04c841c82eb1cfc07acd8d081201ca002c5550aa2154c07a849102ea11a42338005065d05d62aa8553110a222442d885307a60f542bd8ad481eb03d424b8f9501ea125c24f848d02ea015c442885b068505d60ba82610f7e2134788832a82eb35846d7803d02ea50241c5417581ca15cc0ba40f581ea21343df888304c20bdca849593066503d62a88553067203d20bac17500610ce6442885b04c20bdc19c950906670ccc1a1d50905ee00c41a187091b6a0ed46f8834981ca38a21a1c32102910ce6442885b05ee0984018803506660ce43848d66867300d401882cb007200d4442885b05ee223440383391be2086c74785bd0ced0ce617b821f08160f0c6fa43339ab637a410f8f98865f002c2bf8e3d07a90cae1908faa86531c3401843258956128c6d743218e1200c2188c49f2b250c3e943805685c31ecc300938b02590b6624d9592859b33642238cc485971c241da425b85ee09846ea821f1a8507066e58030829354241308d6681eb119c234857f000a0f0202bc6b301ea11ba01ac2d924fd00c60188409061d00c618782cd04b600c401a848d00ae3bf477884b31b1a05243fe92e328fa3a7a0a4c85907fe024eacc8ed880af00d42468031061e0b3412d84af093a0b2c7e08faf1efe015c3fe87bf10b20984acc8f1901263cf202bd2e328fa3aea01ac057006200d419481c1061e0b341ff81491f5e0c4479e414984b616e41e088531156213442c82cd0aa2153c0a485431e921d2c3078ec7140a38aa0e0c057006200d412d81c1255e215c403850483830b3412d8daf029236ea02bc30f059a096c77e81c11de100c618782cd04b600c477e8ef100ae0706453809987fe3b6202bc0311a863bc4194825b094a12cc24c8eeb1b1a015c77240318652096c01884af093a0b2c7e08d611efe015ea26809900ab015c02a81c080630c3c16680311f5e00ec188832480630b3412d8031007205246b682cd04b600e40a4832905c23eec10f8df5007a0cac792832105ed0cae19493ec85c300f412d803902920b3417093ed1e4900c618782cd04b600ec0a48dbb1ada00c4aa74329861e15542a7801b08aa112c0568bda864b0ffc79e41498b720522190d2d1255d0c661ff8d4c829305246e042e38aaa154c2a785071132227c3df885305c50c469729598861f096c166834707420c3c188841d1b8222ac42981f686230e8418782cd068e096c20188a706890c3e166834704b61d1c2d984af094a12cc20e831300e653ec1da8403068a19ec315430d8aaa153c2ca847119d90bde2aa85530fa9024e271842307c21654049856f001d0bd62aa855310ce216442d884d05c72b541ea42e19d820b66968950885ab143c3d98900859b096c133840b080a10341a48345083a0e8430784af10b221340fb42cb895e12d46d742678036102c7e182670aaa1544202843117b24e745d3425b84b63f1c205833884c315542a9959084b70ce412d87fd10b25664130425b84b600cc236425b9ae20ce412d84091e05096e19c825b04c30ffc7a7425b807a0ce4072825b022715542a8860b02260fb212dc3390aaa15442a7825304b609841ff8e311d9a3d3c94c8409033a182c0be8f031f6a0fb411d8544829b2194acc405180a20532162c0ad0ccd0b0e021827a83530b240d440f984fa03e212fc21304bd0a5600b82270b5a0a5215ec2bd009e0b2401f42bd8596240a15dc165063107c61b6823d076d023e0f8808e8197) (ReplayFast.packedGroup 6 0x2ac0c181c728b9003eaaa80ab001e4ccc0098860801f003c015c0b504f9003e05a802b001e507410793690c2a0dbc05b402b8056003c0558017005e241c152402f8f520482015c0b50eda00ac2cb821306960a1493981c28057185400786450c0a15e2009c6470156005c1f187ab1b61003e0078647266602ac00786510612005c430827d0f5218f43268907018e0a940d5859704260d2c03e8102801f02ac00b80130156196c3818031006a003c3d48017005e0a52007c3090f5200ac2c782b70b1a00d45a38031016a003c055933301ae0e64576801b26e20d641184035816a02ac99980788063555432d87030f5200ac05580172666536403c827d053e0724395872d04bd00be10982b280571cc4809400f801e04ea009c6050bfe1c04159400f881a02ac01593330c8e193400780130c8a084c4304013801e19340558615223619142ff82272b1a17ba007c013024a193431e8647081a02ac015800f26660dbc0cc81930ec21d6c0bf802f00c217da017c017289a00c4113862d06121f34a22818e8027191c20680ab0056003c999802f06de004c6bb80f880630874177820d288a051c2d187cd06461622017c40d0c8e02ac015800f266603e40c28ba6801f003c05a80ab2666191c02380170a961fb4430400f815600ac99986472a5d003627d855a80170c2417d801b00160734088800d166614f428181a5026e159c53588b32612062419a8b9502d604545da93311751003600d8a7500360ab4088848d02fa09f40968ba3061607cc1ab8bfb0006086c1c1837905121cc40c1400b80362b5c29e82fb003629241568ad90f46188445d8849159a4bf41858ace801300246738b5f0a823342004c52b03363352002c40b0c0e192c14b400180620004002870900110016002800b062609a4002800b0626006c1ff81131e71002e19080018002002c196859108123b4a005c591001a002c034800901323bc40078ee5076608a2007c00901323bdc00585b1001a39cc0078d8d005e03ec71f82bf00ae54649d3402f8062002404c8d8d098e05d2007c2d102a203c424d94e8801b00c4006870d00110036005800506523e640068f790b32125c7ca400d800a00c40068da900865372006c005059600147e293cb109a0b244048e5925e20fc416f86571bd1002e0028031001600343868d5a801b00140008031001a1c3478a400d800a00c4783870d0625002e000800b1a760d747838e768017002c00685af000a0004018800f1ab635246b0802f100a21540fb8123091a12c46aa8d2b0d72538a017c0051ab600c45138677057e0b3c6958d351a7e010c2638e08801f002c00685af000a003c18980e5007600bc437880703f6289c33b8253059e36a40c08eb6805f001418983ff1e725664134400f807a003400580010062003c196805b005e01cc22687fd11060c4419e84b909c607bc7178101020a09cc03d402f8062131ca2684dd01be025c017400f800200c4783800f1b26131caa7805525d1003e006800100163c1c226880510aa003c2588f18801f002c93f800d80023c7c1da8f071acd002e00080310012002ca6b841d1e0e3b4a005c009006202546a14009800a0c4c2048eea800b0014004800d001e34ec1688155001612ac2a9854f0036528440288a10a11003e007800d0012359c38580308013001400584ab02a60022007c005001612ac2cc400d801e001400584ab001a16641da400d9e0e0032007c03d00524fb4006c001001a3524002800b095600240aa8e770442166478f400d80020cb4002800b095600e42a9854f02a6141c44c889f10b2214c1e085b51e4a099c1ff8e110c1e3c22005c001001a002c20e800f1e0e350a007c00b0062003c77b80050e1639cc168841d00360c64a50400f846e002c00281530aa6153c40288a10a0e129c778400b800a10241d08555081a100c0058347068a3f3494382d8800b001407a8005001e065c01a8030801f001403f8031001e00d66e5841d008600c4a6e8ecb1dca38fc1878092801f00d402180310aaa153c0ce8191004a003c07394dd04f60704772841d1de2109c24782e119d900d6000800d9da610241964005800200c400286b9001a010c26084870092017c01a8089010e13b4752819d270900d6021803109821ae42438035002e03f4758802c810f00c426086b9090e010c0008555011a022ca04808909da3914708815d1e11017e0f29384809300c426080fd00be01240cb926680bf00c426086b9090e00d400b80fd1f7e010c0008087015e00b4186805f09463c62024c031098201240db81e6809300c426086b9090e00d400b804309f600042a7817f0196050c27685f5023e074c78c8c05033a38442518ea504b22f8a01ac0fd00864e1426e8191032e028c062814302fd00360028073001a00d419285510aa6153c66c83fb19bd00d607285550aa2154c0758149198900360068d2b006a00142aa8551009205266638471064a330a024c0011b2601cc2118d99081636ec0a68e5e806b01cc2aa85530a9e0b32006c001075a364a002c5530a9e001444d81f68013154c2a78d1103ed0016248826080030004002825b02921efc426800d00120c4c1da83cb1f8a128c1d04009800200140048148800b000400285550aa600f401a82e31f0a0ed46da80e501fa005c17a83d500924acc01642f58002)))) (q (q (ReplayFast.packedGroup 6 0x511a00ec12d15c2001a00ac6650e39004e0098037005a087c011801503da1c2437d80332206006c003803d0d5a10040d48b0122c6448426c810722c9004e01b80270b8200742f18219002a07b441287050df61b6413584bd0cca004c14682a70dca06e4311810904a2378a01bc02d043e00ec00d8039046a001c01b80150b86209407682dd0a4207fca6886a7008e10248c34047820e12dc7f18153224900e6016801b000e00e4356916a8073006c01b812f0d5a44840839165007245a201dc437005a007430385e30432087c0118015003600ec2e1882509120104a3494af015a265a01dc01b008e00ec06e803b000e03cc35695271d5245ac401803d05ba53846059164808f006c3568fe722c603cc028403d8802001c0a9803b8d5a3f9a016c605005a123400a882507d500b600e85c1091a178c10c8015004e07b401686e500761c2401984590e0a071c03a8733055100ee2e08824805b12342e080150d7220943848458804f181c01d8027189a00ec016821d008e001c030803d05aa01240a38605002a04044128fd28093012c03081ed027a029401381af28ee083c53c403d807600b4025802700c207b401e8145027a144c086820f014a29e201ec03d007600b4025821d008e009c0df81af036e178c0f6806f0c0a12ec37580490d8e1ccc32a81bb0161012602581af00c251dc01d821d008e001c0f68101028e029404e8066807b00ec025821d008e001c03081bf035e06dc0f682f101fe0ae415a806f014a1b0c9f2948700cd00ee303804b004e01840d781b70bc607b4a3b803b04e229e409e80a4807700ec302802d0096011c03081bf035e083c25d86eb007a063c3bf878b042900f62b6828a8077012c0d794770c0a181c10f802d043a011c003802700c206fca6a8a79041e12ec01e86c50a9a080c01d83c704f100f6375821f035e06fc30294d50c0e1234030821d0bc607b40c7877f0caa094471286c10a22143418f814702da102421582db007900b601381bf035e00b4024821f0c0e004ca3b94d514f101266f3802d809606bc0db802d028a04fc024806e805b170402581bf035e06dc016806f09761adc0e3802d009617040df81b7035e01bc25d86d90e1208740d78061005a1e0c97f81470202181c023802708b20b14304402d83da04f4025806100be0284016405f8166012e01385a0808f087c07b8061043a06fc0d781b703da011c0d0804303a600b40df8283014209f2023c2f1041e36dc060403b80ca5062013c21f0c0e018410e81bf035e06dc2f181ed00760bc407f92f10572058415a81a1028e1b0c35f8047290e08f49b880a517261434287812d08b652bc0134047807608740db81af043e0bc40d080610bc606fc07f804b0122011c15c86bf0b1e167415a816125e207b41329477099a52341c3831d04860b5c2f2801b005a09d405481270295011e0d781bf01fe0bc415a816100c208740f68265063a090c16b80470059012e0d781bf01fe0ae4361827d037900ee10e804b057a03dc01d404b837e06bc0db85e300be0054011820b009609f413582828097087402f80f7002a178c0d781bf036e008c105813d027e04042e0806103da12ec35b81950e1209ac00986d7038e4dc443e804b08b205e40c5406782322b8414d841480bf181c030821d037e06bc0db85e303da1c24a3b805f00e609f40ab801300ce09c2039c73f03c64b7c8f384c103a6006c36f897d067e02a2033c00706c6028c176405f835e51dc06080498e12170403081bf041e12ec0a380330d721cba01dc9ad25be0af2009c5c104d61b640098282806754541358264805f0b4c0954025a39a006c0618fed04de46f40199572803f09440de4007800e4124205802f003e413c829801b208600ec0249051004a4b547314049a086006c3848048805f007c821904f209a128c00d86ac804b001c824801b0cf6017a00fc00708124122003c5912086136c2c89043000e170c43e85912086007c82584bd009e413c20690530e8e10dc00385c3004a07f48268561005e104420990450bc2151c275939f0566339a017c5912086007c82584bd009e413c2069053005e21e44698548805f1644821904f000e007c0fe904d0ac21034ad19052803f413c2c89043000e00bc027819f209a158428b845d07d2170c0228437081a414c03380730bc20aac9cf807901de007c0f5822280f31a0468c4073a09e41342b083e9086e0474216932919bd019e3038006805f413c28b845d07d2164482180070b861b2420690530e8e019c01280ef005e338a012c025002e02b4a3f863e80cf164482185cd00cd001e2c89043086e001a033c403209e0dc4823405f83aa0ffc8234007a0a2103420190530b564124341801b208e182c93b8d9111a22364469904510b2201c3e1932f000e4052015c6fd00561b5c36e86e480b723fc6744059a9f6372c38d405780e24e5a02ac12d03c20b0a002c607000a0e1406082ad06165172024c23b0d5900f68e491cf238a00e601b8505100a1f743fe888305ba2de444885392555004e13680670dc9003e00780132666191c1044035844a08b402c8534801f004c00780ab0b8a1d5c3ae80170c7a0ea2000c0010fed00c600080da80571d7c3ac81aa802700aca52802b016a003c055801726661ea436e86d70236004c396865504be2182009c00f0056) (ReplayFast.packedGroup 6 0x186c674853914560182008c3970056013414d81cf2a5e08f40ed8017019a00bc198817300220e7a017c23d0e6233a43d0851480570e5c01c4029955a003c52f4027801e000402080052a5e030447a82fb004b00640264023aa36007e273842080070004002800f009a186ca9780c100060bec020830911ea00660308015801a004c00481370c6631ea009cc930536327a006ca911532008c54a400380060004002861b2a5e030400b8223045a083c0b882d7005e0db415a83b90025000e00080050c3654bc060800303e21ea400b800d0c0a17fc0b886551e5900366198225042614a4006400380020014007804d0c3654bc060801700820c242b988f50442018415a833b021e000c0158d270ca619ec6588c9f00463222006c7a91062011a000c0011fbe54f403b801b001a020c5688bd3164e2f5c5cd843702c50036000800d06161ee4127864b0c0e554401a400da8ee06bc185953d00ee1d543dc8607002e095c6db86f1082e015c0a086bb003200341b2863b25de554410384490dc206ca006c27d0266026a000c025003e0034000953d1fbe2aa4643801516be04dc17f800919390096000953d18a5007e00088ef060a0e9c03340158036019c9f28bd2801b0004a9e8b048013043c1a080308003006c0068b9b001a2b8c1858eab28ee072c7ef80090abe52bc01486e706ca312c5428c37167623bc62b80bd02ca30c4000856a801b0c2c7558fdf001a1b9c1b28015160e29445788abf18922c2200ac00d005223bc1858eab06ca1b9c7ef80090abe52bc22d801516862d845ab8b4916c60bfc32c87a305461c9ca1f912306be2d6a00ac00d005223bc1858eab06ca1b9c004855f295e116c00a8c8b2a3e31da00ac10f061651dc0d88fdf026e0bfc5998007007a32040108024801b51dc0d881af1fbe00242af94af003609f41318bd515a22c9c47782850f462eacac2800d111d002600d800904fa098c5cd8bd515a2011431b937117561eec0708bd3002a1e8c7ef87b5164e223c27d81e9003d00260148637282e0024a9e862f0dce2aa46298b050346321c64e8b5f064e009a004c02926e208bca0b855f00b60024528805315e2077431786e7157e4fac584405b8abe0c7c31786e70b5100260149371045e50e410094170c6e00245488a95026e0bfc15182e70c5e1b9c4158a5f155a20d418d4009805218dca0b94390402016c9b88241008a19b406a80170c5e0c2c3738009116a1f94416805d19162d0c6248c7680bb1ed409b82ff09c24dac1759481007a0a8c00f850d193100262af932d2ada002411584fb0cca11dc02e405b9912327c7ef86e700b62d82014c0630dce00a2031c0632a7a019a031c30b0f3e50cc0ec850b18ba0194087853f1d560d9403193fb2a3e20e417282a10d0236dc644406799ca2a34554406594be2d841498b3080c7327c54a8293181d01865798b0705362942005c0ad0015017e1be82db00050176316871c80af0c2410b405588ae30f2005d47f00150146174946e809b2d8452f829b169d012e11e851c809332c421e8a98807b3f7c5ac953d1fbe2bfc01e8aa30096334409681df19a60c2c003843f15fe0a4c60f828711de0134280956d11664c2419a801b2196061c0b2804927ca0da45f3404d991a0bfc630404baa7a33441438aa319a610fc7ef804b06d20d940268051173a2ae46a38be680a3334c14c8aa2809b0a64593404b825a2d6419a8cd30dde1ed402583070ae20b1c95c84fb07be0a84ab688b11066325c15d8723035619b41498c1e80972bfc0248c4d19062bfc0878335004f0bfc0134049987231e408782ff0616001a023c28f005d008e0b2830303a20d3409b82a305d20e6c3b887730bae008a020c041081614bc0414045842650e2020c04506160102022c57528fe01c411940418a5e54ba01ec1c50712013201dd46f108e1fbc2a0818c805f0af4169802e807302d4a9740238682008a01bc35b04ed004600881f8806705f40bb402f809e00fc16082bc805b2a140988a988003000445d402999d22ab41498c26804f04dc018400b80160302012c02f0bd1007e0d5934901c61c6a00ac30b2a5e002e13e8a1d004e002c00a947f0036003c59382ad15a2137c5ea8bbf17a604dc3d29107058a00a410281b4802b4f3c005c01b15a235e4005827d17f6084c9cb8495002a007c15880ba803f0054005827d17f608449cb80c9092a0094981822d03a60a44204801f09a90096012800b03c200a40d7827d17f62874a3f801b089656140164025801600540f08029035e1234a3f827d17f64e5c0648057003608b41488025053a052c2fd401f8e1e007c37f805c804b12342018045053a052c30f8025239d00b600684df02960912014c27d17f6006c6f28437055a265c79980a70081005600a827d17f6086c014947f143a015c00d802d09be463200ac27d17f6086c0148069001651fc1099397143a125400d843701d200b400a85a708ea092426f8bbf0f4a0aba00ac08f048e143400a402d855a2f52005c0c900aa0b14013947f04fa2fec50e8057003600cc0558b27022200b4a56801b164e0444a3f800b006d00b610e802c8017036400d90a70016137c0034037855a2fd45e38bf900c6140c5654033a8fe0ab400d802904362f5426f80e5231900b600d8007060231fa013c01b04fa28745d5402382ca)) (q (ReplayFast.packedGroup 5 0x32aa007c0010c360304a9784d3002e18b400680032872329c32c801318f6003c17d870b004e0184659879d0032115c08b80110c1a324c0b78727287e32aa00cc00d0002000c659879d0c360304a1c8ca7009254bc02786cd0c1a05bc6558139195e3e5c965805f036208f413f400f80260004001800f07720154003400f80020304a9784d3002e18b40019439001a003c0088cb319261e7439380010c3600340018ca70cb2004c63d80610772001ca1f8117195605bc30640138002030423d86f1061250740a08a930501004611e8a7b290d003600180011961000e1cb8061072e186c00180112a5e073c006823d08f600b40178aad296a211c41f87ef108a20b4548941700260a8412a804b009a00dc553401395562a8432c80cf04da50dc9b58aa50402546c13f80b9037e107c04f94ae801b000c0088aab072e186c0e7826d00362a5419b800d26e211ec5508a91005a1964151938d002621144238841105a20fc41990292892018409b936b05d2546c0d3801e80230e5c0eb8060801b000c1cb861b045e0044006806080270e5c30d82a3066e000c5558023271a2ab4420800f10660c54026400d95222a541cb81d7001a008c0144011839e0e5ca9782410c36000c54a833715561e9400b820f06121bc40ad942905e60184112813504460c0c302808500d209340af4003872e186ca9781cf002e076c14d802b0022004c19b8019045e0904012820f06121bc40ad942905e6018411281350006088c1818605010a33a4034815f0f420932012c39719120bf4011802519d1008e15182fd066e0c5ca5a4019872e186c0088013066e0a6c0ed81cf04da006c9b8847b1996322405e82fd054600645b0800f19d21c9ca5a94b1108a211c4209475105a20fc419877b28924004030802326d5004614d83970c3654bc0e7823d002211ec017834f19d100be0a7836d0e6206b40dc80bf27d205843b44025801e0092015c043072e186c555952f039e00ac07d82f904961e4401794450022437c1a6804c805f0c2411f402b839e00ac10783dc80570e5c55581cf2a5e186c01780110026042c0ed826d0036322417e82a3005606940b2816916c2003c6748061296a211442087e5105a20cc0ac936b200201ac0368238805f0cd419b80bf193d00ae1cb861b19120bf45558011002600ac013806119d204dc028402b872e186c64482fd223e00ac0ce8b6080570e5c55580110c36322417e801880230e5ca97829b03b6073c11e80cf0056013423d8c89002233840bd804b029e186c97882a119d20bf43d0839b108a20b4a1b8cdb0406018401d860c80230e5c015804d02ce0a6ca97801106da) (q (ReplayFast.packedGroup 4 0x4c63d8a9900c204dc006804d0c360ee4004400d800200e2003c0010182003c10980132a5e000c00b823d001a08743028251290e0ee402a8007008604a407d8444801b0034020945c801b004400080c12a5e505c009800d00060ee48c6845b016a0074965808103620082008c001018254bc30d8003282e329c024801305f6009c12e80611966013402a85df219632bc00893b1002a144425f4015801a00040018013018254bc30d802719661e7412e8055009a0184306812d0d9a424401983ff273a32b2008c0030002004c63d8137018254bc11e80cf036206fc965809f0c1a32ac27f8541275d003e000952f0182003c008823d04fe03441134011801a00040018013001e186c008802719661e74030804105f60304a1c8ca70cb2012463d8c93002a0a8c3938b4f287e32ac1af80191f2e116c8a091428033004c00080c12872000c00882fb1926003430d802719661e7463d8ca70cb21c9ca1f8cab06be018400a8b4f0546012430686cd01a600fc657870d0e0e4e2a008c225001f0004060952f09a6005c31686eb0c0a000ca1c801318f6186c007804303ea324ca2282a300220ee40008003194e012400d912308b61ecc02c9457224100460018001002631ec151800d194e196417d870b004e00fc65986cd0f3a1c9c306943f02de) (ReplayFast.packedGroup 0 0xb000a000400180071926)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33196 : (runProg 6 (evenMask 217) (s33196,get4 s33196 0) p33196).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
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
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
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
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h24 h36 h70 h76 h82 h84 h88 h90 h100 h102 h110 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s33196 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,Z6846,(R u1 Z3 1)⟩,⟨Z917,(R (R Z4562 u36 36) u100 100),Z7770,Z917⟩,⟨(R u102 Z1956 102),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u124 Z2684 124),Z6300,(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨(R u1 Z211 1),Z3696,Z7145,(R u1 Z211 1)⟩,⟨(R Z1177 u88 88),Z4810,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2128,Z5605,Z2128,Z2128⟩,⟨(R u24 Z2875 24),Z6467,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3974 u76 76),Z7446,(R u65 Z447 65)⟩,⟨Z1400,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1400,Z1400⟩,⟨Z2249,Z5839,Z2249,Z2249⟩,⟨(R u124 Z3106 124),Z6566,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨Z683,Z4266,(R Z7663 u110 110),Z683⟩,⟨(R Z1551 u90 90),Z5189,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2514 49),Z6122,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3249 127),(R Z6660 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3553,Z7067,(R u65 Z27 65)⟩,⟨(R u84 Z1016 84),Z4640,(R Z7799 u110 110),(R u84 Z1016 84)⟩,⟨Z2003,(R (R Z5467 u36 36) u100 100),Z2003,Z2003⟩,⟨(R u113 Z2745 113),(R Z6336 u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z3730,Z7165,(R u102 (R u70 Z283 70) 102)⟩,⟨Z1235,(R (R Z4860 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2146,Z5688,Z2146,Z2146⟩,⟨Z2912,Z6496,Z2912,Z2912⟩⟩,⟨⟨Z484,Z4022,Z7568,Z484⟩,⟨Z1480,Z5073,Z1480,Z1480⟩,⟨Z2318,Z5883,Z2318,Z2318⟩,⟨(R u124 Z3123 124),Z6592,(R u124 Z3123 124),(R u124 Z3123 124)⟩⟩,⟨⟨(R u15 Z726 15),Z4327,Z7685,(R u15 Z726 15)⟩,⟨(R Z1654 u88 88),(R Z5335 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2536 113),Z6144,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3268 63),Z6684,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,Z7107,(R u65 Z65 65)⟩,⟨Z1053,Z4712,Z7825,Z1053⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5536 u90 90),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2790,Z6412,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z318 15),Z3771,Z7346,(R u15 Z318 15)⟩,⟨Z1291,(R Z4914 u76 76),Z1291,Z1291⟩,⟨Z2172,Z5746,Z2172,Z2172⟩,⟨(R u113 Z2955 113),Z6524,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4084 u36 36) u76 76) u100 100),Z7615,(R u79 Z555 79)⟩,⟨Z1506,(R Z5114 u90 90),Z1506,Z1506⟩,⟨Z2367,Z5990,Z2367,Z2367⟩,⟨Z3188,Z6618,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z752 79),(R Z4410 u90 90),(R Z7708 u110 110),(R u79 Z752 79)⟩,⟨(R Z1736 u36 36),Z5366,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2569 113),Z6167,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3319,Z6707,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,Z7123,(R u65 Z128 65)⟩,⟨(R u18 Z1094 18),Z4761,Z7852,(R u18 Z1094 18)⟩,⟨Z2086,(R Z5566 u90 90),Z2086,Z2086⟩,⟨(R u127 Z2840 127),Z6438,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u70 Z383 70),Z3845,(R Z7393 u110 110),(R u70 Z383 70)⟩,⟨Z1343,(R (R Z4968 u76 76) u90 90),Z1343,Z1343⟩,⟨Z2214,(R (R Z5780 u36 36) u100 100),Z2214,Z2214⟩,⟨(R u124 Z3005 124),Z6544,(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨Z591,Z4146,Z7642,Z591⟩,⟨Z1522,(R (R Z5154 u36 36) u100 100),Z1522,Z1522⟩,⟨Z2465,(R Z6015 u110 110),Z2465,Z2465⟩,⟨Z3218,(R Z6639 u110 110),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4476 u36 36) u100 100),(R Z7729 u110 110),(R u79 Z786 79)⟩,⟨(R Z1813 u100 100),Z5398,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2623 113),Z6268,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3432,Z6791,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3498,Z6861,(R u1 Z8 1)⟩,⟨(R (R Z939 u17 17) u20 20),(R (R Z4570 u36 36) u100 100),Z7776,(R (R Z939 u17 17) u20 20)⟩,⟨(R u102 (R u70 Z1963 70) 102),Z5432,(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨Z2700,Z6308,Z2700,Z2700⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3703,Z7151,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u24 Z1184 24),(R Z4821 u90 90),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2134,(R (R Z5614 u36 36) u100 100),Z2134,Z2134⟩,⟨Z2888,(R Z6478 u110 110),Z2888,Z2888⟩⟩,⟨⟨Z455,Z3986,Z7461,Z455⟩,⟨(R u124 (R u84 Z1429 84) 124),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u124 (R u84 Z1429 84) 124),(R u124 (R u84 Z1429 84) 124)⟩,⟨(R Z2265 u60 60),Z5846,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u124 Z3111 124),Z6571,(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨Z694,(R (R Z4276 u36 36) u100 100),Z7668,Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5315,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6128,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3253 127),Z6667,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,Z7080,(R u65 Z31 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4660,Z7806,(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2015,Z5489,Z2015,Z2015⟩,⟨Z2768,Z6342,Z2768,Z2768⟩⟩,⟨⟨(R u70 Z287 70),Z3745,Z7171,(R u70 Z287 70)⟩,⟨(R Z1259 u17 17),(R (R Z4864 u36 36) u100 100),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2150,(R (R Z5710 u36 36) u100 100),Z2150,Z2150⟩,⟨(R u49 Z2921 49),Z6502,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4032,Z7581,(R (R Z506 u76 76) u90 90)⟩,⟨Z1493,Z5081,Z1493,Z1493⟩,⟨(R Z2344 u110 110),Z5958,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3140 63),Z6598,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4352,Z7692,(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5341,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2541,Z6151,Z2541,Z2541⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z6690 u110 110),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3619,Z7111,Z88⟩,⟨Z1070,(R Z4735 u76 76),Z7830,Z1070⟩,⟨(R u102 Z2059 102),(R Z5541 u90 90),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2794,Z6418,Z2794,Z2794⟩⟩,⟨⟨(R u79 Z334 79),Z3794,Z7353,(R u79 Z334 79)⟩,⟨(R u18 Z1296 18),(R Z4920 u76 76),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2182,(R (R Z5764 u36 36) u100 100),Z2182,Z2182⟩,⟨Z2965,Z6528,Z2965,Z2965⟩⟩,⟨⟨Z568,(R Z4108 u76 76),Z7622,Z568⟩,⟨Z1510,(R (R Z5128 u36 36) u100 100),Z1510,Z1510⟩,⟨(R Z2373 u38 38),Z5995,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3195,Z6623,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z757 79),Z4424,(R Z7714 u110 110),(R u79 Z757 79)⟩,⟨(R Z1762 u100 100),Z5372,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2575 113),Z6244,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3325,Z6712,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3665,Z7127,Z141⟩,⟨(R u70 Z1122 70),(R Z4785 u90 90),(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z2105,(R Z5571 u90 90),Z2105,Z2105⟩,⟨(R u127 Z2849 127),Z6446,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z397,Z3854,Z7427,Z397⟩,⟨Z1364,(R (R Z4975 u76 76) u90 90),Z1364,Z1364⟩,⟨Z2224,(R (R Z5787 u36 36) u100 100),Z2224,Z2224⟩,⟨(R u63 Z3037 63),Z6550,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4166,(R Z7648 u110 110),(R u15 Z632 15)⟩,⟨Z1530,Z5168,Z1530,Z1530⟩,⟨Z2477,Z6020,Z2477,Z2477⟩,⟨(R Z3226 u110 110),Z6644,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z793 79),Z4500,Z7743,(R u79 Z793 79)⟩,⟨Z1871,Z5403,Z1871,Z1871⟩,⟨(R u113 Z2634 113),Z6275,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3451,Z6827,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3506,Z6876,(R u65 Z19 65)⟩,⟨(R u84 Z949 84),(R (R Z4578 u36 36) u100 100),(R Z7783 u110 110),(R u84 Z949 84)⟩,⟨Z1977,Z5451,Z1977,Z1977⟩,⟨(R u113 Z2727 113),Z6315,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3718,Z7155,(R u65 Z237 65)⟩,⟨(R u24 Z1191 24),(R (R Z4828 u36 36) u100 100),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2138,Z5639,Z2138,Z2138⟩,⟨Z2899,Z6484,Z2899,Z2899⟩⟩,⟨⟨Z472,Z3998,Z7471,Z472⟩,⟨Z1464,(R Z5039 u76 76),Z1464,Z1464⟩,⟨(R u124 Z2280 124),Z5854,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3115 124),Z6576,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u70 Z702 70),Z4294,Z7672,(R u70 Z702 70)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5323,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2528 113),Z6134,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3257 127),Z6672,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3579,Z7097,(R u1 Z37 1)⟩,⟨Z1025,Z4680,(R Z7814 u110 110),Z1025⟩,⟨Z2027,(R (R (R Z5511 u36 36) u90 90) u100 100),Z2027,Z2027⟩,⟨(R Z2777 u38 38),Z6347,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z3758,Z7321,(R u102 (R u70 Z291 70) 102)⟩,⟨Z1277,Z4884,Z1277,Z1277⟩,⟨Z2154,(R (R Z5714 u36 36) u100 100),Z2154,Z2154⟩,⟨(R u49 Z2930 49),Z6510,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z510 u90 90),Z4040,Z7587,(R Z510 u90 90)⟩,⟨Z1497,(R (R Z5092 u36 36) u100 100),Z1497,Z1497⟩,⟨Z2351,Z5968,Z2351,Z2351⟩,⟨(R u127 Z3154 127),Z6604,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4372 u90 90),Z7696,(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5348,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6156 u110 110),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z6696 u110 110),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,Z7115,(R u1 Z92 1)⟩,⟨Z1075,(R (R (R Z4741 u36 36) u76 76) u100 100),Z7836,Z1075⟩,⟨Z2066,(R (R (R Z5546 u36 36) u90 90) u100 100),Z2066,Z2066⟩,⟨(R u102 Z2799 102),Z6424,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3810,Z7361,(R u79 Z343 79)⟩,⟨(R u18 Z1302 18),(R (R (R Z4942 u36 36) u76 76) u100 100),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2186,(R (R Z5770 u36 36) u100 100),Z2186,Z2186⟩,⟨(R Z2989 u60 60),Z6534,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨Z579,Z4126,Z7630,Z579⟩,⟨Z1514,Z5141,Z1514,Z1514⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6004,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3200,Z6628,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z761 15),Z4444,Z7718,(R u15 Z761 15)⟩,⟨Z1785,(R (R Z5377 u36 36) u100 100),Z1785,Z1785⟩,⟨(R u49 Z2598 49),Z6252,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3351,Z6738,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3680,Z7136,(R (R Z165 u20 20) u36 36)⟩,⟨(R u24 Z1135 24),Z4791,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2110,(R Z5578 u90 90),Z2110,Z2110⟩,⟨Z2859,Z6454,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z415 1),Z3874,Z7434,(R u1 Z415 1)⟩,⟨Z1381,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1381,Z1381⟩,⟨Z2236,Z5823,Z2236,Z2236⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6555 u110 110),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4174,Z7654,(R u79 Z648 79)⟩,⟨Z1540,Z5175,Z1540,Z1540⟩,⟨(R Z2501 u110 110),Z6027,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨(R u63 Z3232 63),Z6650,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4514 u36 36) u100 100),Z7753,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1894 u38 38),Z5409,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2647,Z6283,Z2647,Z2647⟩,⟨Z3458,(R Z6835 u110 110),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,Z7058,(R u65 Z23 65)⟩,⟨Z969,Z4626,(R Z7793 u110 110),Z969⟩,⟨Z1989,Z5461,Z1989,Z1989⟩,⟨(R u113 Z2738 113),Z6324,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u70 Z276 70),Z3725,(R Z7159 u110 110),(R u70 Z276 70)⟩,⟨(R u24 Z1198 24),(R (R Z4849 u36 36) u100 100),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2142,(R (R Z5666 u36 36) u100 100),Z2142,Z2142⟩,⟨(R Z2908 u88 88),Z6491,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z478,Z4006,Z7482,Z478⟩,⟨Z1470,(R Z5047 u76 76),Z1470,Z1470⟩,⟨Z2301,Z5863,Z2301,Z2301⟩,⟨(R u124 Z3119 124),(R Z6587 u110 110),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨Z709,Z4302,Z7680,Z709⟩,⟨(R u24 Z1617 24),(R Z5329 u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2532 113),Z6139,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3261 127),Z6679,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,Z7102,(R u1 Z44 1)⟩,⟨(R Z1046 u17 17),Z4696,Z7821,(R Z1046 u17 17)⟩,⟨Z2038,(R Z5525 u90 90),Z2038,Z2038⟩,⟨(R u102 Z2782 102),Z6406,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z300,Z3763,Z7338,Z300⟩,⟨(R Z1285 u90 90),(R Z4905 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2165,Z5733,Z2165,Z2165⟩,⟨(R u113 Z2946 113),(R Z6518 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4058 u76 76),Z7607,(R u15 Z519 15)⟩,⟨Z1502,(R Z5104 u90 90),Z1502,Z1502⟩,⟨Z2358,Z5982,Z2358,Z2358⟩,⟨(R u127 Z3165 127),Z6611,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4396 u90 90),Z7702,(R u79 Z748 79)⟩,⟨Z1712,(R (R Z5353 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u49 Z2549 49),Z6162,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3299 127),Z6702,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,Z7119,(R u65 Z117 65)⟩,⟨(R u18 Z1081 18),Z4753,(R Z7844 u110 110),(R u18 Z1081 18)⟩,⟨Z2076,(R Z5559 u90 90),Z2076,Z2076⟩,⟨(R u63 Z2814 63),Z6431,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z353,Z3817,(R Z7379 u110 110),Z353⟩,⟨(R u18 Z1306 18),(R Z4949 u76 76),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2191,(R (R Z5775 u36 36) u100 100),Z2191,Z2191⟩,⟨(R u124 Z2994 124),Z6539,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨Z586,(R Z4136 u90 90),Z7636,Z586⟩,⟨Z1518,(R (R Z5150 u36 36) u100 100),Z1518,Z1518⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6010,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3210,Z6634,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z765 15),Z4458,Z7725,(R u15 Z765 15)⟩,⟨(R Z1789 u36 36),Z5392,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2609 49),Z6260,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3412,Z6777,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3690,Z7140,(R u84 Z179 84)⟩,⟨Z1167,(R Z4799 u90 90),Z1167,Z1167⟩,⟨Z2116,Z5591,Z2116,Z2116⟩,⟨Z2871,Z6460,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z437 65),Z3881,(R Z7440 u110 110),(R u65 Z437 65)⟩,⟨Z1393,(R Z5008 u76 76),Z1393,Z1393⟩,⟨Z2241,Z5829,Z2241,Z2241⟩,⟨(R u127 Z3063 127),Z6560,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4188,Z7659,(R u79 Z659 79)⟩,⟨(R Z1547 u90 90),Z5182,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2505,Z6110,Z2505,Z2505⟩,⟨(R u63 Z3239 63),Z6655,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u20 20),Z4538,(R Z7759 u110 110),(R (R u18 (R Z886 u17 17) 18) u20 20)⟩,⟨(R u102 Z1900 102),Z5416,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R (R Z2673 u20 20) u36 36) u60 60),Z6290,(R (R (R Z2673 u20 20) u36 36) u60 60),(R (R (R Z2673 u20 20) u36 36) u60 60)⟩,⟨Z3465,Z6842,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,Z6847,(R u1 Z4 1)⟩,⟨Z934,(R (R Z4564 u36 36) u100 100),Z7773,Z934⟩,⟨(R u102 (R u70 Z1957 70) 102),(R Z5424 u90 90),(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u84 Z2686 84),Z6302,(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨(R u1 Z212 1),Z3697,Z7146,(R u1 Z212 1)⟩,⟨(R Z1179 u88 88),(R Z4815 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2130,(R (R Z5610 u36 36) u100 100),Z2130,Z2130⟩,⟨(R u24 Z2878 24),Z6472,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3976 u76 76),Z7451,(R u65 Z449 65)⟩,⟨Z1406,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1406,Z1406⟩,⟨Z2255,Z5840,Z2255,Z2255⟩,⟨(R u124 Z3107 124),Z6567,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨Z684,Z4270,Z7665,Z684⟩,⟨(R Z1552 u90 90),Z5191,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2515 49),Z6123,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3250 127),Z6662,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3555,Z7070,(R u65 Z28 65)⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u88 88),Z4650,Z7800,(R (R u84 (R Z1017 u82 82) 84) u88 88)⟩,⟨Z2004,(R (R Z5469 u36 36) u100 100),Z2004,Z2004⟩,⟨Z2750,Z6338,Z2750,Z2750⟩⟩,⟨⟨(R u70 Z284 70),Z3735,Z7166,(R u70 Z284 70)⟩,⟨Z1236,(R (R Z4861 u36 36) u100 100),Z1236,Z1236⟩,⟨Z2147,Z5689,Z2147,Z2147⟩,⟨(R u49 Z2914 49),Z6498,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z485,Z4024,Z7571,Z485⟩,⟨Z1481,(R Z5074 u90 90),Z1481,Z1481⟩,⟨Z2339,Z5890,Z2339,Z2339⟩,⟨Z3124,Z6594,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4330 u36 36) u100 100),Z7687,(R u15 Z730 15)⟩,⟨Z1655,(R Z5336 u90 90),Z1655,Z1655⟩,⟨(R u113 Z2537 113),Z6146,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3272 63),Z6686,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3615,Z7108,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1063,Z4720,Z7826,Z1063⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5537 u90 90),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u102 Z2791 102),Z6414,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3773,(R Z7349 u110 110),(R u15 Z320 15)⟩,⟨Z1292,(R Z4916 u76 76),Z1292,Z1292⟩,⟨Z2176,(R (R Z5761 u36 36) u100 100),Z2176,Z2176⟩,⟨(R u113 Z2956 113),Z6525,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4096 u76 76),Z7616,(R u79 Z556 79)⟩,⟨Z1507,(R (R Z5117 u36 36) u100 100),Z1507,Z1507⟩,⟨(R Z2369 u38 38),Z5991,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3189,Z6619,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z753 79),(R Z4418 u90 90),Z7710,(R u79 Z753 79)⟩,⟨(R Z1737 u38 38),Z5368,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2570 113),Z6168,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3320,Z6708,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,(R Z7124 u110 110),(R u65 Z129 65)⟩,⟨(R u70 Z1110 70),Z4764,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2089,(R Z5567 u90 90),Z2089,Z2089⟩,⟨(R u127 Z2841 127),Z6440,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u70 Z390 70),Z3847,Z7411,(R u70 Z390 70)⟩,⟨Z1355,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z1355,Z1355⟩,⟨Z2217,(R (R Z5782 u36 36) u100 100),Z2217,Z2217⟩,⟨(R Z3016 u90 90),Z6546,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z618,(R (R Z4150 u36 36) u100 100),Z7643,Z618⟩,⟨Z1525,(R (R Z5156 u36 36) u100 100),Z1525,Z1525⟩,⟨Z2468,(R Z6016 u110 110),Z2468,Z2468⟩,⟨Z3221,(R Z6640 u110 110),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z787 79),Z4484,Z7730,(R u79 Z787 79)⟩,⟨(R Z1814 u100 100),Z5399,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2624 113),Z6270,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3433,Z6806,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3500,Z6866,(R u1 Z9 1)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z4572 u36 36) u100 100),(R Z7778 u110 110),(R (R Z940 u17 17) u20 20)⟩,⟨(R u102 (R u70 Z1966 70) 102),Z5436,(R u102 (R u70 Z1966 70) 102),(R u102 (R u70 Z1966 70) 102)⟩,⟨(R u49 Z2706 49),Z6310,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3704,Z7152,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u24 Z1185 24),(R Z4822 u90 90),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2135,(R (R Z5616 u36 36) u100 100),Z2135,Z2135⟩,⟨Z2891,(R Z6480 u110 110),Z2891,Z2891⟩⟩,⟨⟨Z459,Z3992,Z7468,Z459⟩,⟨(R u124 (R u84 Z1438 84) 124),(R Z5029 u76 76),(R u124 (R u84 Z1438 84) 124),(R u124 (R u84 Z1438 84) 124)⟩,⟨Z2269,Z5847,Z2269,Z2269⟩,⟨(R u124 Z3112 124),Z6572,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R Z695 u6 6),Z4288,(R Z7669 u110 110),(R Z695 u6 6)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5316,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),Z6130,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),Z6668,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,Z7081,(R u65 Z32 65)⟩,⟨(R (R u84 Z1021 84) u88 88),Z4672,Z7807,(R (R u84 Z1021 84) u88 88)⟩,⟨Z2022,Z5499,Z2022,Z2022⟩,⟨(R Z2774 u38 38),Z6343,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z3746,Z7172,(R u102 (R u70 Z288 70) 102)⟩,⟨(R Z1260 u17 17),(R (R Z4865 u36 36) u100 100),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2151,(R (R Z5711 u36 36) u100 100),Z2151,Z2151⟩,⟨(R u49 Z2926 49),Z6503,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z507 u76 76),Z4034,Z7583,(R Z507 u76 76)⟩,⟨Z1494,Z5084,Z1494,Z1494⟩,⟨(R Z2345 u110 110),Z5959,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3151 127),Z6600,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4356,(R Z7693 u110 110),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5342 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2542 49),Z6152,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3292 127),(R Z6691 u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,Z7112,(R u1 Z89 1)⟩,⟨Z1071,(R Z4736 u76 76),Z7832,Z1071⟩,⟨(R u102 Z2060 102),(R (R (R Z5543 u36 36) u90 90) u100 100),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u102 Z2795 102),Z6420,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3795,Z7355,(R u79 Z335 79)⟩,⟨(R u18 Z1297 18),(R Z4937 u76 76),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R Z2183 u110 110),(R (R Z5765 u36 36) u100 100),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2971,Z6530,Z2971,Z2971⟩⟩,⟨⟨Z569,(R Z4110 u76 76),(R Z7623 u110 110),Z569⟩,⟨Z1511,Z5134,Z1511,Z1511⟩,⟨(R Z2374 u38 38),Z5996,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3196,Z6624,Z3196,Z3196⟩⟩,⟨⟨Z758,Z4426,Z7715,Z758⟩,⟨Z1765,(R (R Z5374 u36 36) u100 100),Z1765,Z1765⟩,⟨(R Z2593 u82 82),Z6246,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3326,Z6733,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z146,Z3666,Z7131,Z146⟩,⟨(R (R Z1124 u82 82) u88 88),Z4786,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2107,(R Z5572 u90 90),Z2107,Z2107⟩,⟨(R u127 Z2850 127),Z6448,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z404 u88 88),Z3861,Z7429,(R Z404 u88 88)⟩,⟨Z1366,(R (R Z4976 u76 76) u90 90),Z1366,Z1366⟩,⟨Z2229,Z5818,Z2229,Z2229⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6551,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4168,Z7651,(R u15 Z634 15)⟩,⟨Z1534,Z5172,Z1534,Z1534⟩,⟨Z2478,Z6022,Z2478,Z2478⟩,⟨(R Z3227 u110 110),Z6646,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u79 Z794 79),Z4502,(R Z7750 u110 110),(R u79 Z794 79)⟩,⟨Z1885,Z5404,Z1885,Z1885⟩,⟨(R u113 Z2635 113),Z6276,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3452,Z6829,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,Z6881,(R u65 Z20 65)⟩,⟨(R u84 Z950 84),(R (R Z4580 u36 36) u100 100),Z7785,(R u84 Z950 84)⟩,⟨Z1978,(R (R Z5454 u36 36) u100 100),Z1978,Z1978⟩,⟨(R u113 Z2731 113),Z6316,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3719,Z7156,(R u65 Z238 65)⟩,⟨(R u24 Z1192 24),Z4835,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2139,(R (R Z5653 u36 36) u100 100),Z2139,Z2139⟩,⟨Z2902,Z6486,Z2902,Z2902⟩⟩,⟨⟨Z473,Z4000,Z7472,Z473⟩,⟨Z1465,(R Z5043 u76 76),Z1465,Z1465⟩,⟨(R (R Z2290 u76 76) u100 100),Z5856,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u124 Z3116 124),Z6580,(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨Z703,Z4296,Z7673,Z703⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5324,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2529 113),Z6135,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3258 127),(R Z6674 u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3589,Z7098,(R u18 (R u1 Z38 1) 18)⟩,⟨Z1026,Z4682,Z7817,Z1026⟩,⟨Z2028,(R Z5514 u90 90),Z2028,Z2028⟩,⟨(R Z2778 u38 38),Z6348,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z3759,Z7331,(R u102 (R u70 Z292 70) 102)⟩,⟨Z1280,Z4885,Z1280,Z1280⟩,⟨Z2155,(R (R Z5716 u36 36) u100 100),Z2155,Z2155⟩,⟨(R u49 Z2932 49),Z6512,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4046,Z7592,(R (R Z511 u76 76) u90 90)⟩,⟨Z1499,Z5099,Z1499,Z1499⟩,⟨Z2352,Z5978,Z2352,Z2352⟩,⟨(R u127 Z3162 127),Z6607,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4378 u90 90),Z7698,(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5349,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2546 49),Z6158,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z6698 u110 110),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,Z7116,(R u1 Z104 1)⟩,⟨Z1076,(R Z4744 u76 76),(R Z7838 u110 110),Z1076⟩,⟨(R u102 Z2070 102),(R (R (R Z5547 u36 36) u90 90) u100 100),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2801,Z6426,Z2801,Z2801⟩⟩,⟨⟨(R u79 Z344 79),Z3811,Z7375,(R u79 Z344 79)⟩,⟨(R u18 Z1303 18),(R Z4945 u76 76),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R Z2187 u110 110),(R (R Z5771 u36 36) u100 100),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z2990,Z6535,Z2990,Z2990⟩⟩,⟨⟨Z580,Z4128,Z7631,Z580⟩,⟨Z1515,Z5144,Z1515,Z1515⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6006,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3201,Z6630,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z762 15),Z4448,Z7721,(R u15 Z762 15)⟩,⟨(R Z1786 u36 36),(R (R Z5378 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2606 49),Z6254,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3352,Z6742,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3686,Z7137,(R (R Z166 u20 20) u36 36)⟩,⟨(R u24 Z1136 24),Z4792,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2112,(R Z5580 u90 90),Z2112,Z2112⟩,⟨Z2862,Z6455,Z2862,Z2862⟩⟩,⟨⟨(R u1 Z424 1),Z3875,Z7435,(R u1 Z424 1)⟩,⟨Z1389,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1389,Z1389⟩,⟨Z2237,Z5824,Z2237,Z2237⟩,⟨(R u127 Z3056 127),(R Z6556 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4176,Z7655,(R u79 Z656 79)⟩,⟨Z1541,Z5177,Z1541,Z1541⟩,⟨(R Z2502 u110 110),Z6028,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨(R u63 Z3233 63),Z6651,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u18 Z881 18),(R (R Z4516 u36 36) u100 100),Z7754,(R u18 Z881 18)⟩,⟨(R Z1896 u38 38),Z5411,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6286,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3460,Z6836,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3525,Z7061,(R u65 Z24 65)⟩,⟨(R u84 Z1004 84),Z4634,Z7796,(R u84 Z1004 84)⟩,⟨Z1990,Z5463,Z1990,Z1990⟩,⟨(R u113 Z2739 113),Z6328,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z3726,Z7161,(R u102 (R u70 Z277 70) 102)⟩,⟨(R u24 Z1202 24),Z4852,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2143,(R (R Z5667 u36 36) u100 100),Z2143,Z2143⟩,⟨(R Z2909 u88 88),Z6492,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z481,(R (R Z4010 u36 36) u100 100),Z7486,Z481⟩,⟨Z1471,(R Z5050 u76 76),Z1471,Z1471⟩,⟨Z2302,Z5865,Z2302,Z2302⟩,⟨(R u124 Z3120 124),(R Z6588 u110 110),(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u70 Z711 70),Z4310,Z7681,(R u70 Z711 70)⟩,⟨Z1629,(R (R (R Z5330 u36 36) u90 90) u100 100),Z1629,Z1629⟩,⟨(R u113 Z2533 113),Z6140,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3263 127),Z6680,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3596,Z7104,(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1048 u17 17),Z4698,Z7822,(R Z1048 u17 17)⟩,⟨Z2039,(R Z5531 u90 90),Z2039,Z2039⟩,⟨Z2783,Z6408,Z2783,Z2783⟩⟩,⟨⟨(R u15 Z308 15),Z3764,(R Z7339 u110 110),(R u15 Z308 15)⟩,⟨(R Z1286 u90 90),(R (R Z4907 u76 76) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2166,Z5734,Z2166,Z2166⟩,⟨(R u113 Z2947 113),(R Z6519 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4068 u76 76) u90 90),Z7611,(R u15 Z531 15)⟩,⟨Z1503,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1503,Z1503⟩,⟨Z2360,Z5983,Z2360,Z2360⟩,⟨(R u127 Z3166 127),Z6612,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4400 u90 90),Z7703,(R u79 Z749 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5356,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6163,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 Z3300 127),Z6703,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,Z7120,(R u65 Z118 65)⟩,⟨(R u18 Z1083 18),(R Z4754 u90 90),Z7846,(R u18 Z1083 18)⟩,⟨(R Z2081 u100 100),(R Z5561 u90 90),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z2826 63),Z6432,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u24 Z359 24),Z3823,Z7381,(R u24 Z359 24)⟩,⟨Z1307,(R Z4955 u76 76),Z1307,Z1307⟩,⟨Z2203,(R (R Z5776 u36 36) u100 100),Z2203,Z2203⟩,⟨Z2997,Z6540,Z2997,Z2997⟩⟩,⟨⟨Z587,Z4138,Z7637,Z587⟩,⟨Z1519,(R (R Z5151 u36 36) u100 100),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6011,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3212,Z6635,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z766 15),Z4468,Z7726,(R u15 Z766 15)⟩,⟨Z1791,Z5393,Z1791,Z1791⟩,⟨(R u49 Z2610 49),Z6263,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,Z6781,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3691,(R Z7141 u110 110),(R (R Z189 u76 76) u100 100)⟩,⟨Z1168,Z4800,Z1168,Z1168⟩,⟨Z2119,(R (R Z5598 u36 36) u100 100),Z2119,Z2119⟩,⟨(R u24 Z2872 24),Z6462,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z440 65),Z3885,Z7441,(R u65 Z440 65)⟩,⟨Z1394,(R Z5009 u76 76),Z1394,Z1394⟩,⟨Z2242,Z5831,Z2242,Z2242⟩,⟨(R u124 Z3099 124),Z6562,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4258 u90 90),Z7660,(R u79 Z660 79)⟩,⟨(R Z1548 u90 90),Z5183,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2509 49),Z6112,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3241 63),Z6656,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u20 20),Z4542,Z7762,(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨Z1911,(R Z5418 u90 90),Z1911,Z1911⟩,⟨(R u124 Z2678 124),Z6291,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3467,Z6843,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,Z6854,(R u1 Z5 1)⟩,⟨Z935,(R (R Z4566 u36 36) u100 100),Z7774,Z935⟩,⟨(R u102 (R u70 Z1960 70) 102),(R Z5428 u90 90),(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R u124 (R u84 Z2688 84) 124),Z6304,(R u124 (R u84 Z2688 84) 124),(R u124 (R u84 Z2688 84) 124)⟩⟩,⟨⟨(R u1 Z213 1),Z3699,Z7147,(R u1 Z213 1)⟩,⟨(R Z1180 u88 88),(R (R (R Z4816 u36 36) u90 90) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2131,(R (R Z5611 u36 36) u100 100),Z2131,Z2131⟩,⟨Z2880,Z6474,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z450 65),Z3978,Z7458,(R u65 Z450 65)⟩,⟨(R u84 Z1425 84),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2263 u36 36) u60 60),Z5843,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u124 Z3108 124),Z6568,(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨Z690,(R (R Z4274 u36 36) u100 100),Z7666,Z690⟩,⟨Z1553,(R Z5313 u90 90),Z1553,Z1553⟩,⟨(R u49 Z2516 49),Z6124,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3251 127),Z6663,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3557,Z7071,(R u65 Z29 65)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u88 88),Z4652,Z7801,(R (R u84 (R Z1018 u82 82) 84) u88 88)⟩,⟨Z2009,(R (R Z5470 u36 36) u100 100),Z2009,Z2009⟩,⟨Z2753,Z6339,Z2753,Z2753⟩⟩,⟨⟨(R u70 Z285 70),Z3741,(R Z7169 u110 110),(R u70 Z285 70)⟩,⟨Z1248,(R (R Z4862 u36 36) u100 100),Z1248,Z1248⟩,⟨Z2148,Z5704,Z2148,Z2148⟩,⟨(R u49 Z2917 49),Z6499,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z492,Z4026,Z7573,Z492⟩,⟨Z1482,Z5077,Z1482,Z1482⟩,⟨(R Z2342 u110 110),Z5915,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3127 63),Z6595,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4332 u36 36) u100 100),Z7688,(R u15 Z731 15)⟩,⟨(R Z1656 u88 88),(R Z5337 u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2538 113),Z6148,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3273 63),Z6687,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3616,Z7109,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1064,Z4726,(R Z7828 u110 110),Z1064⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5538 u90 90),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2792,Z6415,Z2792,Z2792⟩⟩,⟨⟨(R u79 Z328 79),Z3774,Z7351,(R u79 Z328 79)⟩,⟨(R u18 Z1293 18),(R Z4917 u76 76),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2177,(R (R Z5762 u36 36) u100 100),Z2177,Z2177⟩,⟨(R u113 Z2958 113),Z6526,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4098 u76 76),Z7617,(R u79 Z557 79)⟩,⟨Z1508,Z5120,Z1508,Z1508⟩,⟨(R Z2370 u38 38),Z5992,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3191,Z6620,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z754 79),(R Z4419 u90 90),Z7712,(R u79 Z754 79)⟩,⟨(R u102 Z1755 102),Z5369,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2572 113),Z6236,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3322,Z6710,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3661,Z7125,(R u65 Z130 65)⟩,⟨Z1111,Z4765,Z1111,Z1111⟩,⟨Z2095,(R Z5568 u90 90),Z2095,Z2095⟩,⟨(R u127 Z2846 127),Z6442,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u70 Z392 70),Z3848,Z7412,(R u70 Z392 70)⟩,⟨Z1356,(R (R Z4972 u76 76) u90 90),Z1356,Z1356⟩,⟨Z2218,(R (R Z5783 u36 36) u100 100),Z2218,Z2218⟩,⟨Z3018,Z6547,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4152 u36 36) u100 100),Z7646,(R u15 Z621 15)⟩,⟨Z1528,Z5165,Z1528,Z1528⟩,⟨Z2475,Z6018,Z2475,Z2475⟩,⟨(R Z3224 u110 110),Z6642,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z788 79),Z4490,Z7732,(R u79 Z788 79)⟩,⟨(R Z1815 u100 100),Z5400,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2632 113),Z6272,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3434,Z6817,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,Z6867,(R u1 Z12 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z4574 u36 36) u100 100),Z7780,(R (R Z941 u17 17) u20 20)⟩,⟨(R u102 (R u70 Z1969 70) 102),Z5440,(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R u49 Z2707 49),Z6312,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3706,Z7153,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u24 Z1186 24),(R Z4823 u90 90),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2136,Z5632,Z2136,Z2136⟩,⟨Z2896,Z6482,Z2896,Z2896⟩⟩,⟨⟨Z463,(R Z3994 u90 90),Z7469,Z463⟩,⟨Z1447,(R Z5037 u76 76),Z1447,Z1447⟩,⟨(R u124 Z2271 124),Z5849,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3113 124),Z6574,(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R Z696 u6 6),Z4290,Z7670,(R Z696 u6 6)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5317 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),Z6131,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3255 127),Z6670,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,Z7095,(R u65 Z34 65)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u88 88),Z4676,Z7810,(R (R u84 (R Z1022 u82 82) 84) u88 88)⟩,⟨Z2024,(R Z5509 u90 90),Z2024,Z2024⟩,⟨Z2775,Z6344,Z2775,Z2775⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z3747,Z7296,(R u102 (R u70 Z289 70) 102)⟩,⟨Z1273,(R (R Z4867 u36 36) u100 100),Z1273,Z1273⟩,⟨Z2152,(R (R Z5712 u36 36) u100 100),Z2152,Z2152⟩,⟨(R u49 Z2927 49),Z6504,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4036,(R Z7584 u110 110),(R (R Z508 u76 76) u90 90)⟩,⟨Z1495,Z5085,Z1495,Z1495⟩,⟨Z2347,Z5960,Z2347,Z2347⟩,⟨(R u127 Z3152 127),Z6602,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4360,Z7694,(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5345,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2543 49),(R Z6154 u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3293 127),(R Z6692 u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3632,Z7113,(R u1 Z90 1)⟩,⟨Z1072,(R (R Z4737 u76 76) u90 90),(R Z7833 u110 110),Z1072⟩,⟨Z2064,(R (R (R Z5544 u36 36) u90 90) u100 100),Z2064,Z2064⟩,⟨(R u102 Z2796 102),Z6422,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3799,Z7356,(R u79 Z340 79)⟩,⟨Z1298,(R (R Z4938 u76 76) u90 90),Z1298,Z1298⟩,⟨(R Z2184 u110 110),(R (R Z5768 u36 36) u100 100),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z2984,Z6531,Z2984,Z2984⟩⟩,⟨⟨Z577,(R Z4118 u76 76),Z7626,Z577⟩,⟨Z1512,Z5137,Z1512,Z1512⟩,⟨Z2401,Z5999,Z2401,Z2401⟩,⟨Z3197,Z6626,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4430 u36 36) u100 100),Z7716,(R u15 Z759 15)⟩,⟨Z1782,(R (R Z5375 u36 36) u100 100),Z1782,Z1782⟩,⟨Z2594,Z6248,Z2594,Z2594⟩,⟨Z3327,Z6735,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z152,Z3668,Z7132,Z152⟩,⟨Z1129,Z4788,Z1129,Z1129⟩,⟨Z2108,(R Z5573 u90 90),Z2108,Z2108⟩,⟨(R u127 Z2852 127),Z6450,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z3866,Z7432,Z406⟩,⟨Z1369,(R (R Z4978 u76 76) u90 90),Z1369,Z1369⟩,⟨Z2230,Z5819,Z2230,Z2230⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6552,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4170,Z7652,(R u79 Z645 79)⟩,⟨Z1535,Z5173,Z1535,Z1535⟩,⟨Z2479,Z6023,Z2479,Z2479⟩,⟨(R Z3228 u110 110),Z6647,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4510,Z7751,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1892 u38 38),Z5407,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2636 113),(R Z6280 u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3454,Z6832,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,Z7056,(R u65 Z21 65)⟩,⟨(R u84 Z951 84),(R (R Z4588 u36 36) u100 100),Z7786,(R u84 Z951 84)⟩,⟨Z1980,Z5457,Z1980,Z1980⟩,⟨(R u113 Z2732 113),Z6320,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3722,Z7157,(R u65 Z239 65)⟩,⟨(R u24 Z1196 24),(R (R Z4839 u36 36) u100 100),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2140,Z5662,Z2140,Z2140⟩,⟨Z2906,Z6488,Z2906,Z2906⟩⟩,⟨⟨Z474,Z4002,Z7473,Z474⟩,⟨Z1468,(R Z5044 u76 76),Z1468,Z1468⟩,⟨Z2295,Z5857,Z2295,Z2295⟩,⟨(R u124 Z3117 124),Z6583,(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨(R u70 Z705 70),Z4298,(R Z7674 u110 110),(R u70 Z705 70)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5327 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2530 113),Z6136,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3259 127),(R Z6675 u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,Z7100,(R u1 Z39 1)⟩,⟨Z1038,Z4690,Z7818,Z1038⟩,⟨Z2029,(R Z5520 u90 90),Z2029,Z2029⟩,⟨(R Z2779 u38 38),Z6402,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z3760,Z7335,(R u102 (R u70 Z293 70) 102)⟩,⟨(R Z1282 u90 90),Z4888,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2156,Z5725,Z2156,Z2156⟩,⟨(R u113 Z2940 113),Z6514,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z512,Z4048,Z7596,Z512⟩,⟨Z1500,(R Z5102 u90 90),Z1500,Z1500⟩,⟨Z2354,Z5979,Z2354,Z2354⟩,⟨(R u127 Z3163 127),Z6608,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4382 u36 36) u90 90) u100 100),Z7700,(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5351,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2547 49),Z6159,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z6699 u110 110),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,Z7117,(R u65 Z115 65)⟩,⟨(R u24 (R u18 Z1077 18) 24),(R Z4747 u76 76),(R Z7839 u110 110),(R u24 (R u18 Z1077 18) 24)⟩,⟨(R u102 Z2071 102),(R (R (R Z5548 u36 36) u90 90) u100 100),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2806,Z6428,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z346 79),Z3813,Z7376,(R u79 Z346 79)⟩,⟨Z1304,(R Z4947 u76 76),Z1304,Z1304⟩,⟨(R Z2188 u110 110),(R (R Z5773 u36 36) u100 100),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z2991 u60 60),Z6536,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨Z581,Z4132,Z7632,Z581⟩,⟨Z1516,Z5147,Z1516,Z1516⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6007,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3203,Z6631,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z763 15),Z4452,(R Z7723 u110 110),(R u15 Z763 15)⟩,⟨(R Z1787 u36 36),(R (R Z5379 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2607 49),Z6255,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3357,Z6746,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3688,Z7138,(R (R Z167 u20 20) u36 36)⟩,⟨Z1141,Z4795,Z1141,Z1141⟩,⟨Z2113,(R Z5583 u90 90),Z2113,Z2113⟩,⟨(R u24 Z2869 24),Z6456,(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R u1 Z426 1),Z3879,Z7436,(R u1 Z426 1)⟩,⟨Z1390,(R Z5005 u76 76),Z1390,Z1390⟩,⟨Z2238,Z5825,Z2238,Z2238⟩,⟨(R u127 Z3057 127),Z6558,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4178,(R Z7656 u110 110),(R u79 Z657 79)⟩,⟨Z1542,Z5178,Z1542,Z1542⟩,⟨(R Z2503 u110 110),Z6106,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u63 Z3235 63),Z6652,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u18 Z882 18),Z4530,(R Z7755 u110 110),(R u18 Z882 18)⟩,⟨Z1897,Z5412,Z1897,Z1897⟩,⟨(R (R (R Z2671 u20 20) u36 36) u60 60),Z6287,(R (R (R Z2671 u20 20) u36 36) u60 60),(R (R (R Z2671 u20 20) u36 36) u60 60)⟩,⟨Z3462,Z6837,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3546,Z7062,(R u65 Z25 65)⟩,⟨(R u84 Z1005 84),Z4636,Z7797,(R u84 Z1005 84)⟩,⟨Z2001,(R (R Z5465 u36 36) u100 100),Z2001,Z2001⟩,⟨(R u113 Z2743 113),Z6330,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u70 Z281 70),Z3727,Z7162,(R u70 Z281 70)⟩,⟨(R u24 (R Z1204 u20 20) 24),Z4854,(R u24 (R Z1204 u20 20) 24),(R u24 (R Z1204 u20 20) 24)⟩,⟨Z2144,(R (R Z5668 u36 36) u100 100),Z2144,Z2144⟩,⟨(R Z2910 u88 88),Z6494,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z482,(R (R Z4012 u36 36) u100 100),Z7488,Z482⟩,⟨Z1478,(R Z5051 u76 76),Z1478,Z1478⟩,⟨Z2303,Z5867,Z2303,Z2303⟩,⟨(R u124 Z3121 124),Z6590,(R u124 Z3121 124),(R u124 Z3121 124)⟩⟩,⟨⟨(R u70 Z714 70),(R Z4316 u90 90),(R Z7683 u110 110),(R u70 Z714 70)⟩,⟨Z1645,(R Z5333 u90 90),Z1645,Z1645⟩,⟨(R u113 Z2534 113),Z6142,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),Z6682,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3602,Z7105,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1051,Z4708,(R Z7823 u110 110),Z1051⟩,⟨Z2040,(R (R (R Z5532 u36 36) u90 90) u100 100),Z2040,Z2040⟩,⟨(R u102 Z2787 102),Z6410,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3765,Z7341,(R u15 Z309 15)⟩,⟨Z1287,(R Z4910 u76 76),Z1287,Z1287⟩,⟨Z2170,Z5737,Z2170,Z2170⟩,⟨(R u113 Z2952 113),(R Z6520 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4076 u76 76),Z7612,(R u79 Z550 79)⟩,⟨Z1504,(R Z5108 u90 90),Z1504,Z1504⟩,⟨Z2361,Z5984,Z2361,Z2361⟩,⟨Z3177,(R Z6615 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z750 79),(R Z4404 u90 90),Z7705,(R u79 Z750 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5362,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6164,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3317,Z6704,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,Z7121,(R u65 Z126 65)⟩,⟨(R u24 (R u18 Z1087 18) 24),Z4757,Z7848,(R u24 (R u18 Z1087 18) 24)⟩,⟨Z2083,(R Z5562 u90 90),Z2083,Z2083⟩,⟨(R u127 Z2834 127),(R Z6434 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u24 Z372 24),Z3831,Z7382,(R u24 Z372 24)⟩,⟨(R u18 Z1308 18),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2204,(R (R Z5778 u36 36) u100 100),Z2204,Z2204⟩,⟨(R u124 Z3002 124),Z6542,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z588,Z4140,Z7638,Z588⟩,⟨Z1520,(R (R Z5152 u36 36) u100 100),Z1520,Z1520⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6012,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3214,Z6636,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z767 15),Z4470,(R Z7727 u110 110),(R u15 Z767 15)⟩,⟨Z1808,Z5394,Z1808,Z1808⟩,⟨(R u113 Z2621 113),Z6264,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3418,Z6782,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z194,Z3692,Z7143,Z194⟩,⟨Z1174,Z4802,Z1174,Z1174⟩,⟨Z2121,Z5601,Z2121,Z2121⟩,⟨Z2873,Z6464,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z441 65),Z3886,Z7442,(R u65 Z441 65)⟩,⟨Z1395,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1395,Z1395⟩,⟨Z2243,Z5834,Z2243,Z2243⟩,⟨(R u124 Z3101 124),Z6563,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z671,(R Z4260 u90 90),Z7661,Z671⟩,⟨(R Z1549 u90 90),Z5186,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2510 49),Z6118,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3247 63),(R Z6658 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u20 20),Z4550,(R Z7765 u110 110),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨Z1923,(R Z5419 u90 90),Z1923,Z1923⟩,⟨(R u84 Z2680 84),Z6292,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3488,(R Z6844 u110 110),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3496,Z6860,(R u1 Z7 1)⟩,⟨(R (R Z938 u17 17) u20 20),(R (R Z4568 u36 36) u100 100),Z7775,(R (R Z938 u17 17) u20 20)⟩,⟨(R u102 Z1962 102),(R Z5430 u90 90),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u124 (R u84 Z2691 84) 124),Z6306,(R u124 (R u84 Z2691 84) 124),(R u124 (R u84 Z2691 84) 124)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3701,Z7150,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1181,(R Z4819 u90 90),Z1181,Z1181⟩,⟨Z2133,(R (R Z5613 u36 36) u100 100),Z2133,Z2133⟩,⟨Z2886,Z6476,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z452 65),Z3980,Z7459,(R u65 Z452 65)⟩,⟨(R u124 Z1427 124),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2264 u36 36),Z5844,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u124 Z3110 124),Z6570,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z4275 u36 36) u100 100),Z7667,(R Z692 u6 6)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5314,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2518 49),Z6126,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3252 127),Z6664,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3560,Z7077,(R u65 Z30 65)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),Z4656,Z7802,(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,⟨Z2010,(R (R Z5472 u36 36) u100 100),Z2010,Z2010⟩,⟨Z2764,Z6340,Z2764,Z2764⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z3742,Z7170,(R u102 (R u70 Z286 70) 102)⟩,⟨(R Z1256 u17 17),(R (R Z4863 u36 36) u100 100),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2149,(R (R Z5709 u36 36) u100 100),Z2149,Z2149⟩,⟨(R u49 Z2920 49),Z6500,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z503,Z4030,Z7577,Z503⟩,⟨Z1491,(R (R Z5078 u36 36) u100 100),Z1491,Z1491⟩,⟨(R Z2343 u110 110),Z5942,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3128 63),Z6596,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4344,Z7690,(R u15 Z732 15)⟩,⟨(R Z1657 u88 88),(R Z5339 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2540 113),Z6150,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3274 63),Z6688,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,Z7110,(R u65 Z70 65)⟩,⟨Z1065,(R Z4733 u76 76),(R Z7829 u110 110),Z1065⟩,⟨(R u102 Z2058 102),(R Z5539 u90 90),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u102 Z2793 102),Z6416,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3793,Z7352,(R u79 Z331 79)⟩,⟨Z1294,(R Z4918 u76 76),Z1294,Z1294⟩,⟨Z2178,(R (R Z5763 u36 36) u100 100),Z2178,Z2178⟩,⟨Z2961,Z6527,Z2961,Z2961⟩⟩,⟨⟨(R Z562 u76 76),(R Z4100 u76 76),Z7618,(R Z562 u76 76)⟩,⟨Z1509,Z5127,Z1509,Z1509⟩,⟨(R Z2372 u38 38),Z5994,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3194,Z6622,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z755 79),(R Z4420 u90 90),Z7713,(R u79 Z755 79)⟩,⟨(R u102 Z1756 102),Z5370,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2573 113),Z6242,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3324,Z6711,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z139,Z3663,Z7126,Z139⟩,⟨(R u70 Z1112 70),Z4784,(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2104,(R Z5569 u90 90),Z2104,Z2104⟩,⟨(R u127 Z2847 127),Z6444,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u70 Z394 70),Z3849,Z7421,(R u70 Z394 70)⟩,⟨Z1362,(R (R Z4974 u76 76) u90 90),Z1362,Z1362⟩,⟨Z2219,(R (R Z5785 u36 36) u100 100),Z2219,Z2219⟩,⟨(R u63 Z3036 63),Z6548,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4164,Z7647,(R u15 Z622 15)⟩,⟨Z1529,Z5167,Z1529,Z1529⟩,⟨Z2476,Z6019,Z2476,Z2476⟩,⟨Z3225,Z6643,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z792 79),Z4496,Z7734,(R u79 Z792 79)⟩,⟨Z1817,Z5402,Z1817,Z1817⟩,⟨(R u113 Z2633 113),Z6274,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3437,Z6819,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3505,Z6873,(R (R u1 Z18 1) u17 17)⟩,⟨(R u84 Z948 84),(R (R Z4576 u36 36) u100 100),Z7781,(R u84 Z948 84)⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R Z5444 u36 36) u100 100),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u49 Z2719 49),Z6314,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3716,(R Z7154 u110 110),(R u65 Z232 65)⟩,⟨(R u24 Z1190 24),Z4827,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2137,Z5634,Z2137,Z2137⟩,⟨Z2897,Z6483,Z2897,Z2897⟩⟩,⟨⟨Z471,(R Z3996 u90 90),(R Z7470 u110 110),Z471⟩,⟨Z1452,(R Z5038 u76 76),Z1452,Z1452⟩,⟨(R u124 Z2274 124),Z5853,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3114 124),Z6575,(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨(R Z697 u6 6),Z4292,Z7671,(R Z697 u6 6)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5320,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2527 113),Z6132,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3256 127),Z6671,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z35,Z3578,Z7096,Z35⟩,⟨Z1023,Z4678,Z7811,Z1023⟩,⟨Z2025,(R Z5510 u90 90),Z2025,Z2025⟩,⟨(R Z2776 u38 38),Z6346,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u70 Z290 70),Z3756,Z7320,(R u70 Z290 70)⟩,⟨Z1274,Z4880,Z1274,Z1274⟩,⟨Z2153,(R (R Z5713 u36 36) u100 100),Z2153,Z2153⟩,⟨(R u49 Z2929 49),Z6508,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4038,Z7586,(R (R Z509 u76 76) u90 90)⟩,⟨Z1496,(R Z5088 u90 90),Z1496,Z1496⟩,⟨Z2349,Z5966,Z2349,Z2349⟩,⟨(R u127 Z3153 127),Z6603,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4368,Z7695,(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5346,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2544 49),(R Z6155 u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3294 127),(R Z6695 u110 110),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,(R Z7114 u110 110),(R u1 Z91 1)⟩,⟨Z1074,(R Z4740 u76 76),Z7835,Z1074⟩,⟨Z2065,(R (R (R Z5545 u36 36) u90 90) u100 100),Z2065,Z2065⟩,⟨(R u102 Z2798 102),Z6423,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3800,Z7360,(R u79 Z341 79)⟩,⟨(R u18 Z1299 18),(R Z4941 u76 76),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R Z2185 u110 110),(R (R Z5769 u36 36) u100 100),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z2986 u60 60),Z6532,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z578,(R Z4120 u76 76),(R Z7629 u110 110),Z578⟩,⟨Z1513,(R (R Z5138 u36 36) u100 100),Z1513,Z1513⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6003,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3199,Z6627,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4432 u36 36) u100 100),Z7717,(R u15 Z760 15)⟩,⟨Z1783,(R (R Z5376 u36 36) u100 100),Z1783,Z1783⟩,⟨(R u49 Z2597 49),Z6250,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3328,Z6737,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3670,(R Z7133 u110 110),(R (R Z164 u20 20) u36 36)⟩,⟨(R u24 Z1130 24),(R (R Z4789 u36 36) u100 100),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2109,(R Z5577 u90 90),Z2109,Z2109⟩,⟨Z2855,Z6452,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z414 1),Z3868,Z7433,(R u1 Z414 1)⟩,⟨Z1375,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1375,Z1375⟩,⟨Z2231,Z5822,Z2231,Z2231⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6554 u110 110),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4172,Z7653,(R u79 Z647 79)⟩,⟨Z1536,Z5174,Z1536,Z1536⟩,⟨Z2498,Z6026,Z2498,Z2498⟩,⟨(R Z3229 u110 110),Z6648,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4512,Z7752,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1893 u38 38),Z5408,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2645,Z6282,Z2645,Z2645⟩,⟨Z3456,Z6834,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,Z7057,(R u65 Z22 65)⟩,⟨(R u84 Z952 84),Z4624,(R Z7792 u110 110),(R u84 Z952 84)⟩,⟨Z1983,Z5460,Z1983,Z1983⟩,⟨(R u113 Z2733 113),Z6323,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u70 Z275 70),Z3724,Z7158,(R u70 Z275 70)⟩,⟨(R u24 Z1197 24),Z4842,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2141,(R (R Z5665 u36 36) u100 100),Z2141,Z2141⟩,⟨(R Z2907 u88 88),Z6490,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z475,Z4004,Z7481,Z475⟩,⟨Z1469,(R Z5046 u76 76),Z1469,Z1469⟩,⟨Z2300,Z5859,Z2300,Z2300⟩,⟨(R u124 Z3118 124),Z6584,(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨(R u70 Z708 70),Z4300,Z7677,(R u70 Z708 70)⟩,⟨Z1606,(R Z5328 u90 90),Z1606,Z1606⟩,⟨(R u113 Z2531 113),Z6138,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3260 127),(R Z6676 u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3593,Z7101,(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1045 u17 17),Z4692,(R Z7819 u110 110),(R Z1045 u17 17)⟩,⟨Z2030,(R (R (R Z5522 u36 36) u90 90) u100 100),Z2030,Z2030⟩,⟨Z2781,Z6404,Z2781,Z2781⟩⟩,⟨⟨(R u70 Z294 70),Z3762,Z7336,(R u70 Z294 70)⟩,⟨(R Z1283 u90 90),Z4897,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2164,Z5732,Z2164,Z2164⟩,⟨(R u113 Z2943 113),Z6515,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4050 u76 76),Z7604,(R u15 Z518 15)⟩,⟨Z1501,(R Z5103 u90 90),Z1501,Z1501⟩,⟨Z2355,Z5980,Z2355,Z2355⟩,⟨(R u127 Z3164 127),Z6610,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4384 u36 36) u90 90) u100 100),(R Z7701 u110 110),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5352,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6160,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 Z3298 127),(R Z6700 u110 110),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,Z7118,(R u65 Z116 65)⟩,⟨(R u24 Z1078 24),(R Z4748 u76 76),Z7842,(R u24 Z1078 24)⟩,⟨(R u102 Z2072 102),(R (R (R Z5550 u36 36) u90 90) u100 100),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u63 Z2811 63),Z6430,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z349,Z3816,Z7377,Z349⟩,⟨(R u18 Z1305 18),(R Z4948 u76 76),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2189,(R (R Z5774 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u124 Z2992 124),Z6538,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z585,(R Z4134 u90 90),Z7633,Z585⟩,⟨Z1517,(R (R Z5149 u36 36) u100 100),Z1517,Z1517⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6008,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3208,Z6632,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z764 15),Z4456,Z7724,(R u15 Z764 15)⟩,⟨(R Z1788 u36 36),(R (R Z5381 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2608 49),Z6256,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3359,Z6747,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3689,Z7139,(R u84 Z173 84)⟩,⟨Z1142,Z4796,Z1142,Z1142⟩,⟨Z2115,(R (R Z5588 u36 36) u100 100),Z2115,Z2115⟩,⟨Z2870,Z6459,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z434 65),Z3880,Z7437,(R u65 Z434 65)⟩,⟨Z1392,(R Z5007 u76 76),Z1392,Z1392⟩,⟨Z2240,Z5828,Z2240,Z2240⟩,⟨(R u127 Z3061 127),Z6559,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4186,Z7658,(R u79 Z658 79)⟩,⟨Z1546,Z5179,Z1546,Z1546⟩,⟨(R Z2504 u110 110),Z6108,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u63 Z3237 63),Z6654,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u20 20),Z4534,Z7758,(R (R u18 (R Z885 u17 17) 18) u20 20)⟩,⟨(R u102 Z1899 102),Z5414,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R (R Z2672 u20 20) u36 36) u60 60),Z6288,(R (R (R Z2672 u20 20) u36 36) u60 60),(R (R (R Z2672 u20 20) u36 36) u60 60)⟩,⟨Z3463,Z6841,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3547,(R Z7064 u110 110),(R u65 Z26 65)⟩,⟨(R u84 Z1006 84),Z4638,Z7798,(R u84 Z1006 84)⟩,⟨Z2002,(R (R Z5466 u36 36) u100 100),Z2002,Z2002⟩,⟨(R u113 Z2744 113),(R Z6334 u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3729,(R Z7163 u110 110),(R u102 (R u70 Z282 70) 102)⟩,⟨(R u24 (R Z1205 u20 20) 24),Z4856,(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨Z2145,(R (R Z5669 u36 36) u100 100),Z2145,Z2145⟩,⟨(R Z2911 u88 88),Z6495,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z483,Z4018,Z7567,Z483⟩,⟨Z1479,(R Z5053 u76 76),Z1479,Z1479⟩,⟨Z2304,Z5870,Z2304,Z2304⟩,⟨(R u124 Z3122 124),Z6591,(R u124 Z3122 124),(R u124 Z3122 124)⟩⟩,⟨⟨(R Z720 u110 110),Z4320,(R Z7684 u110 110),(R Z720 u110 110)⟩,⟨(R Z1653 u88 88),(R Z5334 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2535 113),Z6143,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3267 63),Z6683,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,Z7106,(R u65 Z63 65)⟩,⟨Z1052,Z4710,Z7824,Z1052⟩,⟨Z2050,(R Z5535 u90 90),Z2050,Z2050⟩,⟨(R u102 Z2789 102),Z6411,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u15 Z315 15),Z3769,Z7342,(R u15 Z315 15)⟩,⟨(R u18 Z1290 18),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2171,Z5739,Z2171,Z2171⟩,⟨(R u113 Z2953 113),Z6522,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4078 u76 76),(R Z7614 u110 110),(R u79 Z551 79)⟩,⟨Z1505,(R Z5112 u90 90),Z1505,Z1505⟩,⟨Z2364,Z5987,Z2364,Z2364⟩,⟨Z3183,(R Z6616 u110 110),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z751 79),(R Z4408 u90 90),Z7707,(R u79 Z751 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5363 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2568 113),Z6166,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3318,Z6706,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3647,Z7122,(R u65 Z127 65)⟩,⟨(R u24 (R u18 Z1089 18) 24),(R (R Z4758 u36 36) u100 100),(R Z7851 u110 110),(R u24 (R u18 Z1089 18) 24)⟩,⟨Z2084,(R Z5565 u90 90),Z2084,Z2084⟩,⟨(R u127 Z2837 127),(R Z6436 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u70 Z380 70),Z3842,Z7387,(R u70 Z380 70)⟩,⟨Z1341,(R Z4963 u76 76),Z1341,Z1341⟩,⟨Z2212,(R (R Z5779 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u124 Z3003 124),Z6543,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨Z590,Z4142,Z7641,Z590⟩,⟨Z1521,(R (R Z5153 u36 36) u100 100),Z1521,Z1521⟩,⟨Z2454,(R Z6014 u110 110),Z2454,Z2454⟩,⟨Z3216,(R Z6638 u110 110),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4474 u36 36) u100 100),(R Z7728 u110 110),(R u15 Z768 15)⟩,⟨(R Z1812 u100 100),Z5397,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2622 113),Z6267,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3420,Z6790,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3694,Z7144,(R u1 Z206 1)⟩,⟨(R Z1176 u88 88),(R (R Z4803 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2125,Z5602,Z2125,Z2125⟩,⟨(R u24 Z2874 24),Z6466,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u65 Z446 65),Z3951,Z7443,(R u65 Z446 65)⟩,⟨Z1397,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1397,Z1397⟩,⟨Z2246,Z5838,Z2246,Z2246⟩,⟨(R u124 Z3105 124),Z6564,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z678,Z4262,Z7662,Z678⟩,⟨Z1550,Z5187,Z1550,Z1550⟩,⟨(R u49 Z2511 49),Z6120,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3248 127),(R Z6659 u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R (R Z4560 u36 36) u100 100),Z7768,(R u18 (R Z889 u17 17) 18)⟩,⟨(R u102 (R u70 Z1954 70) 102),(R Z5420 u90 90),(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨(R u124 (R u84 Z2682 84) 124),Z6298,(R u124 (R u84 Z2682 84) 124),(R u124 (R u84 Z2682 84) 124)⟩,⟨Z3489,Z6845,Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33196 ok33196)
