import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s25130 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116999922186387510) (lf 57349) (lf 57349)) (node (lf 11363716799950966136882) (lf 1135026961187029068) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 876579) (lf 765686706262540296) (lf 876579) (lf 876579)) (node (lf 2023615) (lf 1098976173398392882) (lf 2023615) (lf 2023615))) (node (node (lf 9887580933094851559428) (lf 105557411561500) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11806208975238779568160) (lf 882782499154460684) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1117024664621465828) (lf 882782497342259212) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162407) (lf 945866977925742652) (lf 3162407) (lf 3162407))) (node (node (lf 3959644179) (lf 16912449576) (lf 3959644179) (lf 3959644179)) (node (lf 59929625469003) (lf 1062972119015325738) (lf 59929625469003) (lf 59929625469003)) (node (lf 8255348851) (lf 9003056020057410568204) (lf 8255348851) (lf 8255348851)) (lf 3293529)) (node (node (lf 22542605918217) (lf 123158187999296) (lf 22542605918217) (lf 22542605918217)) (node (lf 66526963769431) (lf 1004413780866187334) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058410315284712) (lf 1062977062656868388) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 13087408144))) (node (node (node (lf 2483101701) (lf 1008919579315667022) (lf 2483101701) (lf 2483101701)) (node (lf 35737953558581) (lf 8855419057754612645974) (lf 35737953558581) (lf 35737953558581)) (node (lf 8929278100447367282850) (lf 8117315064743311228936) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050865) (lf 9003001997752602951730) (lf 17249050865) (lf 17249050865))) (node (node (lf 11745239183) (lf 14630469660) (lf 11745239183) (lf 11745239183)) (node (lf 1728707) (lf 1099000914021089292) (lf 1728707) (lf 1728707)) (node (lf 9224444023324234301610) (lf 801717703512834060) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391797) (lf 7453376426261984362564) (lf 3391797) (lf 3391797))) (node (node (lf 86441664369572614215221262) (lf 1116998268757737512) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13893197967) (lf 1099000916571226162) (lf 13893197967) (lf 13893197967)) (node (lf 2007157) (lf 828760191729549348) (lf 2007157) (lf 2007157)) (lf 3162467)) (node (node (lf 129204361715851) (lf 138552290541646) (lf 129204361715851) (lf 129204361715851)) (node (lf 138003407790235) (lf 122609103208522) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315707) (lf 7748461264554416341030) (lf 16846315707) (lf 16846315707)) (lf 13086851100))) (node (node (node (lf 13355835527) (lf 1135043458626453624) (lf 13355835527) (lf 13355835527)) (node (lf 33539064487979) (lf 1004379691844468744) (lf 33539064487979) (lf 33539064487979)) (node (lf 15906676933) (lf 8117396129536604045320) (lf 15906676933) (lf 15906676933)) (node (lf 3326211) (lf 9002893914660080746552) (lf 3326211) (lf 3326211))) (node (node (lf 9731956877) (lf 117653516156956) (lf 9731956877) (lf 9731956877)) (node (lf 14430036103) (lf 122610311200804) (lf 14430036103) (lf 14430036103)) (node (lf 138554573168868) (lf 1062926485121630220) (lf 138554573168868) (lf 138554573168868)) (node (lf 3522881) (lf 8707908145663846449220) (lf 3522881) (lf 3522881))) (node (node (lf 2214830097) (lf 1135030259721961512) (lf 2214830097) (lf 2214830097)) (node (lf 12470512453668972421186) (lf 108856349286460) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2023543) (lf 107756703416356) (lf 2023543) (lf 2023543)) (lf 3375473)) (node (node (lf 131403384971407) (lf 1080969471201902644) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725718491165) (lf 1098993765584617535) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792889672121417788) (lf 8707773021182350671910) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1335372))) (node (node (node (lf 2885902347) (lf 123154966773776) (lf 2885902347) (lf 2885902347)) (node (lf 33539064504349) (lf 990866691188293640) (lf 33539064504349) (lf 33539064504349)) (node (lf 9076870068535266164902) (lf 9002893888271801679880) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424531) (lf 8707908139066776682552) (lf 3424531) (lf 3424531))) (node (node (lf 1499287) (lf 1135030259721961500) (lf 1499287) (lf 1499287)) (node (lf 99740291233317385855918146) (lf 122606687289382) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 62129856946281) (lf 7748542315054057996300) (lf 62129856946281) (lf 62129856946281)) (node (lf 3244363) (lf 9003074068540780544074) (lf 3244363) (lf 3244363))) (node (node (lf 1466531) (lf 16912449588) (lf 1466531) (lf 1466531)) (node (lf 134155184259268) (lf 909834883244310596) (lf 134155184259268) (lf 134155184259268)) (node (lf 66528306077785) (lf 909835981346619428) (lf 66528306077785) (lf 66528306077785)) (lf 3449251)) (node (node (lf 92487031319405306755432466) (lf 9298167921729048674362) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1827023) (lf 1099005867393450088) (lf 1827023) (lf 1827023)) (node (lf 1056891) (lf 8707691958588081111082) (lf 1056891) (lf 1056891)) (lf 107214061076526)))) (node (node (node (node (lf 90119) (lf 1008913531397734458) (lf 90119) (lf 90119)) (node (lf 93696104730989123407757334) (lf 1117024657037197388) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990885) (lf 882780298319003656) (lf 1990885) (lf 1990885)) (node (lf 2105473) (lf 882803389405626418) (lf 2105473) (lf 2105473))) (node (node (lf 9664831626) (lf 123151745089564) (lf 9664831626) (lf 9664831626)) (node (lf 11806492703664705568800) (lf 909804096918732812) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449960523) (lf 76971719819276) (lf 7449960523) (lf 7449960523)) (node (lf 3162411) (lf 1098989367538040892) (lf 3162411) (lf 3162411))) (node (node (lf 14698373275) (lf 5100699688) (lf 14698373275) (lf 14698373275)) (node (lf 51132458639373) (lf 105015306321970) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986896947) (lf 828753594659684388) (lf 7986896947) (lf 7986896947)) (lf 3490139)) (node (node (lf 57727112241161) (lf 13825065036) (lf 57727112241161) (lf 57727112241161)) (node (lf 189124053827673) (lf 122608834773062) (lf 189124053827673) (lf 189124053827673)) (node (lf 1153058410315186360) (lf 765703200144965670) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 1008913528579162128))) (node (node (node (lf 4630814725) (lf 1008923977362178134) (lf 4630814725) (lf 4630814725)) (node (lf 66524816023607) (lf 9150593984532266614870) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047258181) (lf 6789167505832317108232) (lf 7047258181) (lf 7047258181)) (node (lf 17249018081) (lf 882806686598266936) (lf 17249018081) (lf 17249018081))) (node (node (lf 11745222791) (lf 16912449564) (lf 11745222791) (lf 11745222791)) (node (lf 11953940561512599404548) (lf 122607894986788) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 110016824881924623630630988) (lf 7453313345080875483148) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3506487) (lf 7748542345840383574084) (lf 3506487) (lf 3506487))) (node (node (lf 1564833) (lf 119852807847976) (lf 1564833) (lf 1564833)) (node (lf 1974479) (lf 1004410481391730744) (lf 1974479) (lf 1974479)) (node (lf 13724936103172250681444) (lf 990889780730806308) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3342691)) (node (node (lf 1053944578863022218) (lf 131956025983066) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9224371956933029609626) (lf 1044957722653294666) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 8707691956389057855526) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1335336))) (node (node (node (lf 7305658333200028598407) (lf 79169937702928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816351084699) (lf 1004396184519131144) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047274567) (lf 882780298319200264) (lf 7047274567) (lf 7047274567)) (node (lf 3227913) (lf 8117477220718175928376) (lf 3227913) (lf 3227913))) (node (node (lf 10805715085) (lf 138546787221532) (lf 10805715085) (lf 10805715085)) (node (lf 13356277897) (lf 129757338239012) (lf 13356277897) (lf 13356277897)) (node (lf 7584211023) (lf 7748515293456293724172) (lf 7584211023) (lf 7584211023)) (node (lf 3227973) (lf 8707773038774536716358) (lf 3227973) (lf 3227973))) (node (node (lf 6509830161) (lf 117659421818926) (lf 6509830161) (lf 6509830161)) (node (lf 14698602707) (lf 115455096930364) (lf 14698602707) (lf 14698602707)) (node (lf 16712130803) (lf 5906071588) (lf 16712130803) (lf 16712130803)) (lf 3482023)) (node (node (lf 16174669969) (lf 138546787221556) (lf 16174669969) (lf 16174669969)) (node (lf 139103322218715) (lf 127558314950744) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067245789) (lf 9003056034351061729318) (lf 139105067245789) (lf 139105067245789)) (lf 14362632278))) (node (node (node (lf 11476770955) (lf 963849490866274320) (lf 11476770955) (lf 11476770955)) (node (lf 68723839311925) (lf 1062924286098661384) (lf 68723839311925) (lf 68723839311925)) (node (lf 13282196226605860044900) (lf 9002920909869565952008) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490077) (lf 909834881834975292) (lf 3490077) (lf 3490077))) (node (node (lf 1237129) (lf 11677319208) (lf 1237129) (lf 1237129)) (node (lf 99740291233317385788735498) (lf 1098969576328912934) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200723052) (lf 8707773006888699510796) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3440975) (lf 1062970465587003480) (lf 3440975) (lf 3440975))) (node (node (lf 10773348927598900822020) (lf 131953610063926) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48934106587159) (lf 1004418178778546244) (lf 48934106587159) (lf 48934106587159)) (node (lf 66527500640313) (lf 111056580591652) (lf 66527500640313) (lf 66527500640313)) (lf 3219847)) (node (node (lf 133053122240674) (lf 1135012667535753280) (lf 133053122240674) (lf 133053122240674)) (node (lf 106390194929471084095537184) (lf 6124949611188743929864) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 974959) (lf 990885382684606506) (lf 974959) (lf 974959)) (lf 1116999921649516590)))) (node (node (node (node (lf 286739) (lf 117653516156995) (lf 286739) (lf 286739)) (node (lf 101717107859607) (lf 8855401038958056620110) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990887) (lf 1044909887320260616) (lf 1990887) (lf 1990887)) (node (lf 8658067521) (lf 8117459203021131530290) (lf 8658067521) (lf 8658067521))) (node (node (lf 1179789) (lf 11677319196) (lf 1179789) (lf 1179789)) (node (lf 1597507) (lf 76972190007308) (lf 1597507) (lf 1597507)) (node (lf 16846266603) (lf 1098955282677268492) (lf 16846266603) (lf 16846266603)) (node (lf 3326251) (lf 127550328864828) (lf 3326251) (lf 3326251))) (node (node (lf 10478164982626875817996) (lf 123151745187880) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 61028197556295) (lf 1004410480989077554) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846332147) (lf 91265370996772) (lf 16846332147) (lf 16846332147)) (lf 3318163)) (node (node (lf 57728185999369) (lf 16107044940) (lf 57728185999369) (lf 57728185999369)) (node (lf 104575551798932480008470554) (lf 1044957722384859206) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615675) (lf 801731997163995174) (lf 8389615675) (lf 8389615675)) (lf 286748))) (node (node (node (lf 4764852231) (lf 1008926176385433690) (lf 4764852231) (lf 4764852231)) (node (lf 66524279119913) (lf 9298276025712291807322) (lf 66524279119913) (lf 66524279119913)) (node (lf 7315693605) (lf 6789203534629336137736) (lf 7315693605) (lf 7315693605)) (node (lf 17248821441) (lf 1098979471933276216) (lf 17248821441) (lf 17248821441))) (node (node (lf 1187857) (lf 131948911951900) (lf 1187857) (lf 1187857)) (node (lf 1630279) (lf 122608834625572) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314358860) (lf 8707691942095406694412) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3506491) (lf 8707773037675025088580) (lf 3506491) (lf 3506491))) (node (node (lf 1564827) (lf 1008919572671741992) (lf 1564827) (lf 1564827)) (node (lf 16174932113) (lf 122607895248952) (lf 16174932113) (lf 16174932113)) (node (lf 139104933028083) (lf 882806686598234148) (lf 139104933028083) (lf 139104933028083)) (lf 3309929)) (node (node (lf 61026049810471) (lf 138553498501216) (lf 61026049810471) (lf 61026049810471)) (node (lf 68725987057755) (lf 1099000918181838922) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732019261) (lf 990883183661121574) (lf 68727732019261) (lf 68727732019261)) (lf 11678277678))) (node (node (node (lf 9740061023700435124228) (lf 864770297587630096) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 855786745484361882) (lf 882780300131205128) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16577798375) (lf 74772696760328) (lf 16577798375) (lf 16577798375)) (node (lf 3293453) (lf 8707809059874974351416) (lf 3293453) (lf 3293453))) (node (node (lf 5570224147) (lf 981902372551442460) (lf 5570224147) (lf 5570224147)) (node (lf 1908933) (lf 1004400584578973734) (lf 1908933) (lf 1908933)) (node (lf 16175194343) (lf 8707745985290935238668) (lf 16175194343) (lf 16175194343)) (node (lf 3162439) (lf 1062958370959065158) (lf 3162439) (lf 3162439))) (node (node (lf 1843361) (lf 12885426228) (lf 1843361) (lf 1843361)) (node (lf 16443482323) (lf 127550328922172) (lf 16443482323) (lf 16443482323)) (node (lf 16577880279) (lf 134148203708452) (lf 16577880279) (lf 16577880279)) (lf 3195253)) (node (node (lf 16107552912) (lf 1080981565829988404) (lf 16107552912) (lf 16107552912)) (node (lf 1826911) (lf 1044956066809110620) (lf 1826911) (lf 1826911)) (node (lf 141304224653533) (lf 8560090984400371990570) (lf 141304224653533) (lf 141304224653533)) (lf 15033720928))) (node (node (node (lf 11476885643) (lf 1134986279256686608) (lf 11476885643) (lf 11476885643)) (node (lf 516155) (lf 76972189581324) (lf 516155) (lf 516155)) (node (lf 13282196226605860028456) (lf 8560280116893024223240) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3490079) (lf 1044942872669356092) (lf 3490079) (lf 3490079))) (node (node (lf 1515681) (lf 12885426216) (lf 1515681) (lf 1515681)) (node (lf 1053962173398212802) (lf 1004410480452206634) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974511) (lf 8707809035685718540300) (lf 1974511) (lf 1974511)) (node (lf 3162451) (lf 8707908158857985982556) (lf 3162451) (lf 3162451))) (node (node (lf 88859811120682653817520134) (lf 123157785346106) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 47834326425623) (lf 1004423676336767044) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445145505848) (lf 1098989367538040868) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 3506557)) (node (node (lf 64325255864371) (lf 1008919572671742028) (lf 64325255864371) (lf 64325255864371)) (node (lf 1153045214564941984) (lf 7231754255613330292744) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105583) (lf 8707691962986127622194) (lf 2105583) (lf 2105583)) (lf 117660831105076)))) (node (node (node (node (lf 1335435) (lf 131954482479180) (lf 1335435) (lf 1335435)) (node (lf 9076653869361651925142) (lf 9150593980134220103758) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925315) (lf 6789149491433807593480) (lf 1925315) (lf 1925315)) (node (lf 8657969249) (lf 9002956961756329164850) (lf 8657969249) (lf 8657969249))) (node (node (lf 5301739535) (lf 12885426204) (lf 5301739535) (lf 5301739535)) (node (lf 680003) (lf 1044957718492545036) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 7231871351402665394188) (lf 16040943787) (lf 16040943787)) (node (lf 3162419) (lf 1062970465587003452) (lf 3162419) (lf 3162419))) (node (node (lf 270351) (lf 105558217064488) (lf 270351) (lf 270351)) (node (lf 12322920488879339945998) (lf 1004423675128807474) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880243) (lf 1098969576328445988) (lf 16577880243) (lf 16577880243)) (lf 3473761)) (node (node (lf 10994736874783047434250) (lf 119860592590926) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 138003542139083) (lf 1099000917913403462) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 9002812839971183280166) (lf 16980599019) (lf 16980599019)) (lf 107214061027356))) (node (node (node (lf 10134560903) (lf 1117015865977405536) (lf 10134560903) (lf 10134560903)) (node (lf 16711622839) (lf 14965792828) (lf 16711622839) (lf 16711622839)) (node (lf 15906709733) (lf 9002812823478508863496) (lf 15906709733) (lf 15906709733)) (node (lf 3252619) (lf 882806687940509752) (lf 3252619) (lf 3252619))) (node (node (lf 1224988445433233416) (lf 1116994970222805020) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12027736546106338197510) (lf 122609640030244) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1135039063399416036) (lf 945832893065166860) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3408193) (lf 9002956971651933814852) (lf 3408193) (lf 3408193))) (node (node (lf 1826967) (lf 1117010363385823272) (lf 1826967) (lf 1826967)) (node (lf 16175079569) (lf 1098979471933562936) (lf 16175079569) (lf 16175079569)) (node (lf 16980582645) (lf 990893079265738788) (lf 16980582645) (lf 16980582645)) (lf 3260781)) (node (node (lf 11745452175) (lf 963865983540690990) (lf 11745452175) (lf 11745452175)) (node (lf 68725718605853) (lf 1044950569250971730) (lf 68725718605853) (lf 68725718605853)) (node (lf 68726792364093) (lf 7453367402570055188518) (lf 68726792364093) (lf 68726792364093)) (lf 12215148598))) (node (node (node (lf 1187977) (lf 9664102416) (lf 1187977) (lf 1187977)) (node (lf 9224227823600260169882) (lf 1004413776705437704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911015) (lf 1098953083654209544) (lf 16040911015) (lf 16040911015)) (node (lf 3457297) (lf 1098979471933505592) (lf 3457297) (lf 3457297))) (node (node (lf 1237015) (lf 1135024762163740700) (lf 1237015) (lf 1237015)) (node (lf 127556637982856) (lf 1004410480183771174) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040911023) (lf 8117459182130410602508) (lf 16040911023) (lf 16040911023)) (node (lf 3293511) (lf 8560280153176907939914) (lf 3293511) (lf 3293511))) (node (node (lf 352291) (lf 14630469684) (lf 352291) (lf 352291)) (node (lf 2007251) (lf 134148203995196) (lf 2007251) (lf 2007251)) (node (lf 16577650871) (lf 990899676335603748) (lf 16577650871) (lf 16577650871)) (lf 3342709)) (node (node (lf 32439284441139) (lf 8855401025763917086774) (lf 32439284441139) (lf 32439284441139)) (node (lf 778319) (lf 1099000919389798492) (lf 778319) (lf 778319)) (node (lf 1153060609606975708) (lf 7453313361573549899818) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 16644333688))) (node (node (node (lf 1155085) (lf 9298167898639304491024) (lf 1155085) (lf 1155085)) (node (lf 1564859) (lf 1004400582834143244) (lf 1564859) (lf 1564859)) (node (lf 136905372803301) (lf 747674506507878412) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227941) (lf 990900775847247932) (lf 3227941) (lf 3227941))) (node (node (lf 1269787) (lf 14630469672) (lf 1269787) (lf 1269787)) (node (lf 8634058124478159274122) (lf 93464864423978) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952553) (lf 1062926485121859596) (lf 17248952553) (lf 17248952553)) (lf 3342675)) (node (node (lf 1035927981531652258) (lf 12885524544) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1108007568553951430) (lf 1062972120760156228) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956283625) (lf 129749620555812) (lf 141303956283625) (lf 141303956283625)) (lf 3408255)) (node (node (lf 33538930286629) (lf 1117010363385823308) (lf 33538930286629) (lf 33538930286629)) (node (lf 942183) (lf 8559919828922833928200) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 97862440943666) (lf 2056431) (lf 2056431)) (lf 138551552344116))))) (node (node (node (node (node (lf 90117) (lf 1135014320695902262) (lf 90117) (lf 90117)) (node (lf 1499191) (lf 1080987063388209228) (lf 1499191) (lf 1499191)) (node (lf 106994141370981130044981282) (lf 801715503818375176) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958111) (lf 7305793456577180106802) (lf 1958111) (lf 1958111))) (node (node (lf 81000833945388945089052676) (lf 5100601372) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11806492703664705601592) (lf 1004410478438940684) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925227) (lf 891789696731217932) (lf 1925227) (lf 1925227)) (node (lf 3211559) (lf 111056580591676) (lf 3211559) (lf 3211559))) (node (node (lf 6107389979) (lf 95661001654312) (lf 6107389979) (lf 6107389979)) (node (lf 51132458688525) (lf 1098971775352168490) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852679251) (lf 9003074034455920082956) (lf 7852679251) (lf 7852679251)) (lf 3359067)) (node (node (lf 57727112241189) (lf 131954281152576) (lf 57727112241189) (lf 57727112241189)) (node (lf 1549304248956297302) (lf 945864779774967878) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 9445854497302812360888) (lf 1099005860212703268) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 107212047810576))) (node (node (node (lf 4630585349) (lf 1117005970372755534) (lf 4630585349) (lf 4630585349)) (node (lf 31339772813353) (lf 9150566962934502342742) (lf 31339772813353) (lf 31339772813353)) (node (lf 1876069) (lf 8560036922513145774088) (lf 1876069) (lf 1876069)) (node (lf 17249050849) (lf 8707908135768241799218) (lf 17249050849) (lf 17249050849))) (node (node (lf 13892722831) (lf 15033171996) (lf 13892722831) (lf 13892722831)) (node (lf 1613893) (lf 122606686879780) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 8560090967907697573900) (lf 1941613) (lf 1941613)) (node (lf 3424565) (lf 7748524331441874059332) (lf 3424565) (lf 3424565))) (node (node (lf 1319067) (lf 1135012667535654952) (lf 1319067) (lf 1319067)) (node (lf 16040714439) (lf 122607895019576) (lf 16040714439) (lf 16040714439)) (node (lf 66528306159669) (lf 97860561813540) (lf 66528306159669) (lf 66528306159669)) (lf 3195235)) (node (node (lf 837765199679471754) (lf 131955757547606) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9224371956933029675210) (lf 990902975072010314) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 828753596807315494) (lf 16846250203) (lf 16846250203)) (lf 119859854393372))) (node (node (node (lf 11208417415) (lf 79167521783824) (lf 11208417415) (lf 11208417415)) (node (lf 67623924949035) (lf 74773166325768) (lf 67623924949035) (lf 67623924949035)) (node (lf 16443547845) (lf 8560117987306438590472) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 891813887195267128) (lf 3350935) (lf 3350935))) (node (node (lf 1187983) (lf 119852807847964) (lf 1187983) (lf 1187983)) (node (lf 15503777927) (lf 127550328922148) (lf 15503777927) (lf 15503777927)) (node (lf 1957999) (lf 1098955282677465100) (lf 1957999) (lf 1957999)) (node (lf 3547567) (lf 9003056050843736145988) (lf 3547567) (lf 3547567))) (node (node (lf 4362346525) (lf 1135039055815114792) (lf 4362346525) (lf 4362346525)) (node (lf 12470404365078690807826) (lf 122608834625596) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147479) (lf 108856349261860) (lf 8121147479) (lf 8121147479)) (lf 3408241)) (node (node (lf 8781505959233624260750) (lf 117653516156980) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12839492374438441861196) (lf 1099000918718709842) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 114852565098911132447113276) (lf 1044926379995103270) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 1597516))) (node (node (node (lf 5033517067) (lf 131951059927056) (lf 5033517067) (lf 5033517067)) (node (lf 68723570860085) (lf 1004423672310235144) (lf 68723570860085) (lf 68723570860085)) (node (lf 1908841) (lf 909801897425715208) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 9003056044246666379320) (lf 3375389) (lf 3375389))) (node (node (lf 1761431) (lf 1117024657037197340) (lf 1761431) (lf 1761431)) (node (lf 99739700883462732043010058) (lf 1004423674323501094) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 70926084186217) (lf 909804096448970764) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342667) (lf 990907372917162066) (lf 3342667) (lf 3342667))) (node (node (lf 10773348927599102173218) (lf 105565330604086) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1761367) (lf 1004413780731969604) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 945864778902454308) (lf 66528306077753) (lf 66528306077753)) (lf 3473785)) (node (node (lf 133603213631667) (lf 9298276008120105762874) (lf 133603213631667) (lf 133603213631667)) (node (lf 1843297) (lf 1099008059235991647) (lf 1843297) (lf 1843297)) (node (lf 1056879) (lf 909820588183748650) (lf 1056879) (lf 1056879)) (lf 107214061273134)))) (node (node (node (node (lf 155655) (lf 1135014320964337722) (lf 155655) (lf 155655)) (node (lf 101717107957927) (lf 1135043453861691468) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876163) (lf 909801896485879816) (lf 1876163) (lf 1876163)) (node (lf 8658067577) (lf 8117450195821876772914) (lf 8658067577) (lf 8658067577))) (node (node (lf 9664831626) (lf 131948911853596) (lf 9664831626) (lf 9664831626)) (node (lf 12953526433) (lf 1004413776973873164) (lf 12953526433) (lf 12953526433)) (node (lf 8255266891) (lf 990868890009763852) (lf 8255266891) (lf 8255266891)) (node (lf 3195179) (lf 1044950569250865212) (lf 3195179) (lf 3195179))) (node (node (lf 119859250946186) (lf 113254932578344) (lf 119859250946186) (lf 119859250946186)) (node (lf 59928551661581) (lf 122607492366386) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255332403) (lf 91263491948580) (lf 8255332403) (lf 8255332403)) (lf 3178845)) (node (node (lf 31338833158153) (lf 14362001484) (lf 31338833158153) (lf 31338833158153)) (node (lf 1794139) (lf 990900776048754758) (lf 1794139) (lf 1794139)) (node (lf 1153058410180968632) (lf 7231889380094826070054) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 1116999919636250640))) (node (node (node (lf 1105927) (lf 1080981571400237142) (lf 1105927) (lf 1105927)) (node (lf 66524279136297) (lf 9298239994716249522262) (lf 66524279136297) (lf 66524279136297)) (node (lf 7047258149) (lf 765686707470549000) (lf 7047258149) (lf 7047258149)) (node (lf 17249018049) (lf 101160975827000) (lf 17249018049) (lf 17249018049))) (node (node (lf 13892706439) (lf 5100699676) (lf 13892706439) (lf 13892706439)) (node (lf 1459221259480481796) (lf 14965768228) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429734148749317144652) (lf 828739303156154380) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3359035) (lf 909834882774548548) (lf 3359035) (lf 3359035))) (node (node (lf 1826977) (lf 123151745384488) (lf 1826977) (lf 1826977)) (node (lf 1695889) (lf 1004411580903374904) (lf 1695889) (lf 1695889)) (node (lf 13724918087124272316468) (lf 1044932977064558628) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3178857)) (node (node (lf 8633913991695749628042) (lf 138553095848026) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9224371956382669815962) (lf 1062960569982378058) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 882796790993616934) (lf 2072701) (lf 2072701)) (lf 123156241842216))) (node (node (node (lf 1122313) (lf 1008885487810871312) (lf 1122313) (lf 1122313)) (node (lf 138001260109995) (lf 1004403881100640264) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047274535) (lf 891787497708158984) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 8560199078488010473528) (lf 3293449) (lf 3293449))) (node (node (lf 1187981) (lf 963883575726948380) (lf 1187981) (lf 1187981)) (node (lf 1908935) (lf 134148203995172) (lf 1908935) (lf 1908935)) (node (lf 7584210991) (lf 882782498684698636) (lf 7584210991) (lf 7584210991)) (node (lf 3260741) (lf 9002920943954426413126) (lf 3260741) (lf 3260741))) (node (node (lf 6510092321) (lf 123156980039726) (lf 6510092321) (lf 6510092321)) (node (lf 16309215443) (lf 122609640030268) (lf 16309215443) (lf 16309215443)) (node (lf 16712130791) (lf 120952453562404) (lf 16712130791) (lf 16712130791)) (lf 3506545)) (node (node (lf 16174817425) (lf 963883575726948404) (lf 16174817425) (lf 16174817425)) (node (lf 16980353243) (lf 129749620613208) (lf 16980353243) (lf 16980353243)) (node (lf 139105067180253) (lf 6789203553321033809962) (lf 139105067180253) (lf 139105067180253)) (lf 14362894422))) (node (node (node (lf 13624254603) (lf 8265006115321614434320) (lf 13624254603) (lf 13624254603)) (node (lf 68723839311901) (lf 1062972116733624328) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282160193960349040680) (lf 990866690986934280) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3522845) (lf 945863679390810172) (lf 3522845) (lf 3522845))) (node (node (lf 1515671) (lf 426024) (lf 1515671) (lf 1515671)) (node (lf 129207314800843) (lf 1099000915765919782) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200723048) (lf 9002920912068589207564) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3457359) (lf 1098999263142838360) (lf 3457359) (lf 3457359))) (node (node (lf 1368103) (lf 136351656640566) (lf 1368103) (lf 1368103)) (node (lf 65426915254343) (lf 107758515585092) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955258445950943320) (lf 990902974870536228) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 3375485)) (node (node (lf 133053390676130) (lf 9298239982621621616704) (lf 133053390676130) (lf 133053390676130)) (node (lf 12987084341976450695200) (lf 6567671468958578475016) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 115457138689183988937637950) (lf 828760191998033970) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 1135014320159031342)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117660831105100) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 135802102669479) (lf 9150548944137946316878) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892547) (lf 1062924286098178056) (lf 1892547) (lf 1892547)) (node (lf 8658034801) (lf 9002902918560800620594) (lf 8658034801) (lf 8658034801))) (node (node (lf 1171471) (lf 426012) (lf 1171471) (lf 1171471)) (node (lf 565315) (lf 122604942458892) (lf 565315) (lf 565315)) (node (lf 15906726091) (lf 6567788564747913576460) (lf 15906726091) (lf 15906726091)) (node (lf 3359023) (lf 129749620555836) (lf 3359023) (lf 3359023))) (node (node (lf 10478164998020239958042) (lf 864793387331960872) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 43435743043599) (lf 1004411580500721714) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662547) (lf 990883183660941348) (lf 16443662547) (lf 16443662547)) (lf 3375457)) (node (node (lf 10920940896786378440740) (lf 16643981388) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 104576584825608357357961242) (lf 1062958370959122502) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255332443) (lf 7231925408891845099558) (lf 8255332443) (lf 8255332443)) (lf 1335324))) (node (node (node (lf 4764917767) (lf 1117012567442522202) (lf 4764917767) (lf 4764917767)) (node (lf 66524816023593) (lf 9298276029010826690656) (lf 66524816023593) (lf 66524816023593)) (node (lf 7852564549) (lf 801715504489578504) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 7305793459875714990136) (lf 3162371) (lf 3162371))) (node (node (lf 9346855575561) (lf 1080963973643681820) (lf 9346855575561) (lf 9346855575561)) (node (lf 47834057990151) (lf 111057050353700) (lf 47834057990151) (lf 47834057990151)) (node (lf 139104396091627) (lf 882782497342455820) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522875) (lf 9002920942854914785348) (lf 3522875) (lf 3522875))) (node (node (lf 1826971) (lf 1135020364117164072) (lf 1826971) (lf 1826971)) (node (lf 1974497) (lf 1004423675531460664) (lf 1974497) (lf 1974497)) (node (lf 16712114419) (lf 909828284765110308) (lf 16712114419) (lf 16712114419)) (lf 3342697)) (node (node (lf 11142328850567594852366) (lf 136355548954736) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53332555816989) (lf 115455096979538) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366109) (lf 1044926379994873894) (lf 68727329366109) (lf 68727329366109)) (lf 13087653934))) (node (node (node (lf 1188972292462395396) (lf 79169937801232) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1126004372998078634) (lf 1004410478170505224) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15638257863) (lf 990866690986704904) (lf 15638257863) (lf 15638257863)) (node (lf 3326221) (lf 990893079266000952) (lf 3326221) (lf 3326221))) (node (node (lf 5570256915) (lf 1008923970718318620) (lf 5570256915) (lf 5570256915)) (node (lf 1613961) (lf 1004403883113906214) (lf 1613961) (lf 1613961)) (node (lf 16175194319) (lf 9002893890470824935436) (lf 16175194319) (lf 16175194319)) (node (lf 3211591) (lf 8707809069770579001418) (lf 3211591) (lf 3211591))) (node (node (lf 15101075617) (lf 622644) (lf 15101075617) (lf 15101075617)) (node (lf 1810643) (lf 127558314950716) (lf 1810643) (lf 1810643)) (node (lf 16577880247) (lf 891820483057057828) (lf 16577880247) (lf 16577880247)) (lf 3228021)) (node (node (lf 131954281660560) (lf 1117010363385823284) (lf 131954281660560) (lf 131954281660560)) (node (lf 794719) (lf 1044957723861254236) (lf 794719) (lf 794719)) (node (lf 139104664527069) (lf 9002812842170206535722) (lf 139104664527069) (lf 139104664527069)) (lf 15033983072))) (node (node (node (lf 13624369291) (lf 7896134284241535614992) (lf 13624369291) (lf 13624369291)) (node (lf 516151) (lf 122604942032908) (lf 516151) (lf 516151)) (node (lf 136905372803303) (lf 8707908112678497615880) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522847) (lf 1062957271447273532) (lf 3522847) (lf 3522847))) (node (node (lf 1515657) (lf 622632) (lf 1515657) (lf 1515657)) (node (lf 981897982089117834) (lf 891806191083634730) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175177961) (lf 9002956940865608237068) (lf 16175177961) (lf 16175177961)) (node (lf 3195219) (lf 9003056064037875679324) (lf 3195219) (lf 3195219))) (node (node (lf 100617059360903) (lf 131953878499386) (lf 100617059360903) (lf 100617059360903)) (node (lf 65426780905495) (lf 1044942872669577284) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775554793) (lf 1098993765584617508) (lf 136905775554793) (lf 136905775554793)) (lf 3539325)) (node (node (lf 33538661834789) (lf 981902372551442508) (lf 33538661834789) (lf 33538661834789)) (node (lf 843877) (lf 7453115184498247565320) (lf 843877) (lf 843877)) (node (lf 2105567) (lf 9002839868166017318962) (lf 2105567) (lf 2105567)) (lf 119859854393396)))) (node (node (node (node (lf 1597579) (lf 136352529055820) (lf 1597579) (lf 1597579)) (node (lf 9076653869361651826838) (lf 9150666037728258162766) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925283) (lf 747672308961034248) (lf 1925283) (lf 1925283)) (node (lf 8657969217) (lf 990889780731117618) (lf 8657969217) (lf 8657969217))) (node (node (lf 5301985295) (lf 622620) (lf 5301985295) (lf 5301985295)) (node (lf 1614019) (lf 1062926485121916940) (lf 1614019) (lf 1614019)) (node (lf 16846250187) (lf 7453232280287582666764) (lf 16846250187) (lf 16846250187)) (node (lf 3227955) (lf 1098999263142838332) (lf 3227955) (lf 3227955))) (node (node (lf 221207) (lf 963875879145439272) (lf 221207) (lf 221207)) (node (lf 12322920488879339913230) (lf 1044957721042681906) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315731) (lf 828755793682972708) (lf 16846315731) (lf 16846315731)) (lf 3490145)) (node (node (lf 10994736881380117200906) (lf 123159127523406) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121510733373595) (lf 945866978798223434) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599003) (lf 828753594928267302) (lf 16980599003) (lf 16980599003)) (lf 13086654492))) (node (node (node (lf 11208302727) (lf 1135030264486920288) (lf 11208302727) (lf 11208302727)) (node (lf 16711688377) (lf 127558314950719) (lf 16711688377) (lf 16711688377)) (node (lf 16443580645) (lf 828737102253850632) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 8117450199120411656248) (lf 3285391) (lf 3285391))) (node (node (lf 1224996691971784716) (lf 105558217064476) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12027736550504384708614) (lf 6376063012) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131957302051044) (lf 76971720015884) (lf 131957302051044) (lf 131957302051044)) (node (lf 3440961) (lf 1062957271447437380) (lf 3440961) (lf 3440961))) (node (node (lf 1826959) (lf 1008926169741606952) (lf 1826959) (lf 1826959)) (node (lf 131956429406352) (lf 1099000916973879352) (lf 131956429406352) (lf 131956429406352)) (node (lf 16712114405) (lf 1044936275599491108) (lf 16712114405) (lf 16712114405)) (lf 3309933)) (node (node (lf 16040452267) (lf 963870381587218484) (lf 16040452267) (lf 16040452267)) (node (lf 68725987057741) (lf 1044957723190165586) (lf 68725987057741) (lf 68725987057741)) (node (lf 114852675792889672658419804) (lf 8560172046994641551398) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 12483584058))) (node (node (node (lf 1138699) (lf 105562780467216) (lf 1138699) (lf 1138699)) (node (lf 35738222026805) (lf 945830694914506760) (lf 35738222026805) (lf 35738222026805)) (node (lf 16577781959) (lf 7453367386077380771848) (lf 16577781959) (lf 16577781959)) (node (lf 3490065) (lf 8560280143281303289912) (lf 3490065) (lf 3490065))) (node (node (lf 5838659591) (lf 1008926169741606940) (lf 5838659591) (lf 5838659591)) (node (lf 50033081294923) (lf 1004411579695415334) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040714415) (lf 8560181039900245147660) (lf 16040714415) (lf 16040714415)) (node (lf 3342663) (lf 8707854105766852788298) (lf 3342663) (lf 3342663))) (node (node (lf 417827) (lf 15033172020) (lf 417827) (lf 417827)) (node (lf 1810629) (lf 134155384815676) (lf 1810629) (lf 1810629)) (node (lf 9150697582724241866934) (lf 1044942872669356068) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3252619)) (node (node (lf 30240126951443) (lf 9150566945342316298294) (lf 30240126951443) (lf 30240126951443)) (node (lf 1843423) (lf 1062977062656868447) (lf 1843423) (lf 1843423)) (node (lf 1153060609606910172) (lf 7748461266753439596586) (lf 1153060609606910172) (lf 1153060609606910172)) (lf 16644595832))) (node (node (node (lf 15944059559947) (lf 327708) (lf 15944059559947) (lf 15944059559947)) (node (lf 1564855) (lf 828739303625916428) (lf 1564855) (lf 1564855)) (node (lf 16175145189) (lf 801717702841630732) (lf 16175145189) (lf 16175145189)) (node (lf 3260709) (lf 1044943972181000252) (lf 3260709) (lf 3260709))) (node (node (lf 1946378259) (lf 15033172008) (lf 1946378259) (lf 1946378259)) (node (lf 51132458688581) (lf 122606955724842) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974505) (lf 8560280119092047478796) (lf 1974505) (lf 1974505)) (lf 3178841)) (node (node (lf 1035923583015338118) (lf 113262583201856) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 999917328870719638) (lf 1098986069003329604) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303956283577) (lf 134148203937828) (lf 141303956283577) (lf 141303956283577)) (lf 3506559)) (node (node (lf 64325524332597) (lf 1135024762163740748) (lf 64325524332597) (lf 64325524332597)) (node (lf 843843) (lf 8707493781512778776584) (lf 843843) (lf 843843)) (node (lf 2056415) (lf 990889780730888242) (lf 2056415) (lf 2056415)) (lf 107214598144054))))) (node (node (node (node (node (lf 155653) (lf 107214866579514) (lf 155653) (lf 155653)) (node (lf 31339772796967) (lf 1117015860944044108) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892581) (lf 828737101985251336) (lf 1892581) (lf 1892581)) (node (lf 1827007) (lf 7453367409167124955186) (lf 1827007) (lf 1827007))) (node (node (lf 9887797105876965343236) (lf 117653515862044) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 96718788228421268288241696) (lf 891789698409218060) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742795) (lf 909804095509135372) (lf 7315742795) (lf 7315742795)) (node (lf 3326247) (lf 1044946171204288572) (lf 3326247) (lf 3326247))) (node (node (lf 12550627467) (lf 102258474123304) (lf 12550627467) (lf 12550627467)) (node (lf 59928551710733) (lf 1099000916034355242) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679219) (lf 765703198936973348) (lf 7852679219) (lf 7852679219)) (lf 3391835)) (node (node (lf 31338833174537) (lf 136352327729216) (lf 31338833174537) (lf 31338833174537)) (node (lf 189122443157590) (lf 1004418178912763974) (lf 189122443157590) (lf 189122443157590)) (node (lf 1153058410315284664) (lf 1099008059235991588) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 107212048007184))) (node (node (node (lf 2483134469) (lf 1135020368882270286) (lf 2483134469) (lf 2483134469)) (node (lf 66524279136309) (lf 9298140915524447191126) (lf 66524279136309) (lf 66524279136309)) (node (lf 7315726437) (lf 8707610875103090622472) (lf 7315726437) (lf 7315726437)) (node (lf 17249050817) (lf 9003056040948131495986) (lf 17249050817) (lf 17249050817))) (node (node (lf 11745222795) (lf 16107044892) (lf 11745222795) (lf 11745222795)) (node (lf 1459221259950268482) (lf 122606955348004) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 68727060930667) (lf 9002812825677532119052) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359031) (lf 8707755023276515573828) (lf 3359031) (lf 3359031))) (node (node (lf 1319063) (lf 113254932774952) (lf 1319063) (lf 1319063)) (node (lf 8781650092016033906830) (lf 882806686598291512) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329415221) (lf 882803388063301668) (lf 68727329415221) (lf 68727329415221)) (lf 3260771)) (node (node (lf 1053944579064422562) (lf 138552827412566) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8191345281055680184474) (lf 1004423676739420234) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 8117396146029278461990) (lf 16846250171) (lf 16846250171)) (lf 123158389325852))) (node (node (node (lf 13355901063) (lf 9663905808) (lf 13355901063) (lf 13355901063)) (node (lf 94905178124558541550665754) (lf 122604673597448) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1099008067021611204) (lf 8707691939896383438856) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3178761) (lf 9002902921859335503928) (lf 3178761) (lf 3178761))) (node (node (lf 9731940489) (lf 123151745384476) (lf 9731940489) (lf 9731940489)) (node (lf 8486466157489704943750) (lf 127558314950692) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211051) (lf 7305793435686459179020) (lf 7584211051) (lf 7584211051)) (node (lf 3178821) (lf 9003074065242245660740) (lf 3178821) (lf 3178821))) (node (node (lf 6509830173) (lf 11677368366) (lf 6509830173) (lf 6509830173)) (node (lf 12470512451469747699730) (lf 111057050353724) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147447) (lf 111055640952868) (lf 8121147447) (lf 8121147447)) (lf 3441009)) (node (node (lf 12953444497) (lf 119852807847988) (lf 12953444497) (lf 12953444497)) (node (lf 12839492374438441861148) (lf 120952655151192) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792886373586534460) (lf 8560280133385698639910) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 13825761358))) (node (node (node (lf 9597722763) (lf 136349106503696) (lf 9597722763) (lf 9597722763)) (node (lf 68723570860061) (lf 1044909887320743944) (lf 68723570860061) (lf 68723570860061)) (node (lf 62129454243881) (lf 8560199052099731406856) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391773) (lf 9003074058645175894072) (lf 3391773) (lf 3391773))) (node (node (lf 12282159239) (lf 1135039055815114780) (lf 12282159239) (lf 12282159239)) (node (lf 99740291179273090748661770) (lf 1044957720237375526) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13577380161132323242088) (lf 8117477196528920117260) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3359055) (lf 8560280157574954451026) (lf 3359055) (lf 3359055))) (node (node (lf 10773348921001831055364) (lf 12214435894) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 48934106587207) (lf 945863679390810175) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528305946681) (lf 1098987168514752548) (lf 66528305946681) (lf 66528305946681)) (lf 3539321)) (node (node (lf 102266796662946) (lf 1008911876090331200) (lf 102266796662946) (lf 102266796662946)) (node (lf 12987084341976450695256) (lf 1099008066416705644) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1007735) (lf 990885382684377130) (lf 1007735) (lf 1007735)) (lf 963877534318641198)))) (node (node (node (node (lf 286727) (lf 113262784528460) (lf 286727) (lf 286727)) (node (lf 101717107957911) (lf 8043744299713359953998) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876131) (lf 74772696563720) (lf 1876131) (lf 1876131)) (node (lf 8658067569) (lf 8560172053591711318066) (lf 8658067569) (lf 8658067569))) (node (node (lf 9664831626) (lf 136347495235612) (lf 9664831626) (lf 9664831626)) (node (lf 17248559289) (lf 945832893937762316) (lf 17248559289) (lf 17248559289)) (node (lf 7181262891) (lf 1044912086343516172) (lf 7181262891) (lf 7181262891)) (node (lf 3244331) (lf 1098993765584617532) (lf 3244331) (lf 3244331))) (node (node (lf 33537051025421) (lf 117653515960360) (lf 33537051025421) (lf 33537051025421)) (node (lf 59929625468941) (lf 882803388063408178) (lf 59929625468941) (lf 59929625468941)) (node (lf 7718199347) (lf 882796790993436708) (lf 7718199347) (lf 7718199347)) (lf 3244381)) (node (node (lf 57728185999397) (lf 14630469708) (lf 57728185999397) (lf 57728185999397)) (node (lf 51133398278219) (lf 1004423676470984774) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 8560054953404329705510) (lf 2056315) (lf 2056315)) (lf 1135014318145765392))) (node (node (node (lf 2617319431) (lf 1117010368419266646) (lf 2617319431) (lf 2617319431)) (node (lf 35737953542185) (lf 9298167939321234718810) (lf 35737953542185) (lf 35737953542185)) (node (lf 7852630117) (lf 7231889363602151653384) (lf 7852630117) (lf 7852630117)) (node (lf 17248952545) (lf 990893079265771576) (lf 17248952545) (lf 17248952545))) (node (node (lf 13892968591) (lf 117653515960348) (lf 13892968591) (lf 13892968591)) (node (lf 11953940561512599404548) (lf 107758515421220) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13429788193594314408012) (lf 8117396131735627300876) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3391803) (lf 8117477227315245695044) (lf 3391803) (lf 3391803))) (node (node (lf 1269911) (lf 136347495530536) (lf 1269911) (lf 1269911)) (node (lf 16175079631) (lf 1004413779926663224) (lf 16175079631) (lf 16175079631)) (node (lf 13724936101522781798452) (lf 1098976173398310948) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3211625)) (node (node (lf 1433647) (lf 131956428636256) (lf 1433647) (lf 1433647)) (node (lf 1810525) (lf 1062972121162809418) (lf 1810525) (lf 1810525)) (node (lf 68727732084845) (lf 909818389160493094) (lf 68727732084845) (lf 68727732084845)) (lf 123158389325864))) (node (node (node (lf 22541129293831) (lf 1134986279256293392) (lf 22541129293831) (lf 22541129293831)) (node (lf 138001260109979) (lf 74771019038728) (lf 138001260109979) (lf 138001260109979)) (node (lf 6912794663) (lf 909801896486076424) (lf 6912794663) (lf 6912794663)) (node (lf 3326217) (lf 8707773031077955321912) (lf 3326217) (lf 3326217))) (node (node (lf 1187977) (lf 1080977167783411740) (lf 1187977) (lf 1187977)) (node (lf 1630345) (lf 134155384815652) (lf 1630345) (lf 1630345)) (node (lf 7449731119) (lf 8117450174931155845132) (lf 7449731119) (lf 7449731119)) (node (lf 3293509) (lf 9002956972751445442630) (lf 3293509) (lf 3293509))) (node (node (lf 1319057) (lf 12214255668) (lf 1319057) (lf 1319057)) (node (lf 1089990970954113218) (lf 14965997628) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130775) (lf 127550328635428) (lf 16712130775) (lf 16712130775)) (lf 3539313)) (node (node (lf 12886327440) (lf 981902372551442484) (lf 12886327440) (lf 12886327440)) (node (lf 16980386013) (lf 129757338239064) (lf 16980386013) (lf 16980386013)) (node (lf 141304224719085) (lf 801734196187250730) (lf 141304224719085) (lf 141304224719085)) (lf 14631067738))) (node (node (node (lf 11476787339) (lf 963849490866470928) (lf 11476787339) (lf 11476787339)) (node (lf 68723570810909) (lf 1098953083654496264) (lf 68723570810909) (lf 68723570810909)) (node (lf 13282196222757368004648) (lf 1044909887320686600) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359007) (lf 107758045659196) (lf 3359007) (lf 3359007))) (node (node (lf 12416376969) (lf 12214255656) (lf 12416376969) (lf 12416376969)) (node (lf 120410416439435) (lf 1004403883382341674) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200706664) (lf 8117513225325939146764) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3490127) (lf 1062977062656868440) (lf 3490127) (lf 3490127))) (node (node (lf 30239724216359) (lf 105565599039546) (lf 30239724216359) (lf 30239724216359)) (node (lf 48934106488855) (lf 122608700555332) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643749955258445950943288) (lf 1044946171204288548) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 3391869)) (node (node (lf 33538930286643) (lf 963883575726948428) (lf 33538930286643) (lf 33538930286643)) (node (lf 12987084341976450662432) (lf 6789032397843495747592) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105595) (lf 7231952437086679138354) (lf 2105595) (lf 2105595)) (lf 13086851124)))) (node (node (node (node (lf 1138823) (lf 119859854393420) (lf 1138823) (lf 1138823)) (node (lf 7010591510958326464662) (lf 8265123242996786741326) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892515) (lf 1098953083654012936) (lf 1892515) (lf 1892515)) (node (lf 8658034785) (lf 9002920932959310135346) (lf 8658034785) (lf 8658034785))) (node (node (lf 1140973575) (lf 12214255644) (lf 1140973575) (lf 1140973575)) (node (lf 581699) (lf 990868890211549196) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 6789149493632830849036) (lf 15906726059) (lf 15906726059)) (node (lf 3506479) (lf 134148203937852) (lf 3506479) (lf 3506479))) (node (node (lf 85837127663781805736280076) (lf 102259682132008) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12322920488879339946054) (lf 1004413779524010034) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16443662515) (lf 1044926379994693668) (lf 16443662515) (lf 16443662515)) (lf 3408225)) (node (node (lf 1400875) (lf 16912449612) (lf 1400875) (lf 1400875)) (node (lf 104576584825608357357895706) (lf 1062972120894373958) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 8560090982201348735014) (lf 8255135803) (lf 8255135803)) (lf 548892))) (node (node (node (lf 4765048839) (lf 1135026965952036954) (lf 4765048839) (lf 4765048839)) (node (lf 12953526455) (lf 14965792804) (lf 12953526455) (lf 12953526455)) (node (lf 7852564517) (lf 7231925392399170682888) (lf 7852564517) (lf 7852564517)) (node (lf 3187075) (lf 7453367412465659838520) (lf 3187075) (lf 3187075))) (node (node (lf 18143082815497) (lf 1008908577555300380) (lf 18143082815497) (lf 18143082815497)) (node (lf 12027736550504854511682) (lf 122609103093796) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104396091621) (lf 891789696731414540) (lf 139104396091621) (lf 139104396091621)) (node (lf 3350935) (lf 8560235113882099269700) (lf 3350935) (lf 3350935))) (node (node (lf 1237135) (lf 981902372551442472) (lf 1237135) (lf 1237135)) (node (lf 1843345) (lf 1044957721445335096) (lf 1843345) (lf 1843345)) (node (lf 16980549875) (lf 945857082320945188) (lf 16980549875) (lf 16980549875)) (lf 3178861)) (node (node (lf 11142328850567594819598) (lf 138554572243056) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 68725718605901) (lf 122609640079442) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727329366077) (lf 1062940778772791334) (lf 68727329366077) (lf 68727329366077)) (lf 1335348))) (node (node (node (lf 9731907719) (lf 1008885487810969616) (lf 9731907719) (lf 9731907719)) (node (lf 1126004372998078618) (lf 1004411577682149384) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15638257831) (lf 1044909887320457224) (lf 15638257831) (lf 15638257831)) (node (lf 3375377) (lf 1044936275599753272) (lf 3375377) (lf 3375377))) (node (node (lf 5570453523) (lf 1080981565829988380) (lf 5570453523) (lf 5570453523)) (node (lf 15637979273) (lf 122606687060006) (lf 15637979273) (lf 15637979273)) (node (lf 16175194287) (lf 7453376395475658784780) (lf 16175194287) (lf 16175194287)) (node (lf 3227975) (lf 9002956974950468698186) (lf 3227975) (lf 3227975))) (node (node (lf 303139) (lf 13825065012) (lf 303139) (lf 303139)) (node (lf 16443400389) (lf 129749620613180) (lf 16443400389) (lf 16443400389)) (node (lf 16577781975) (lf 909834881834975268) (lf 16577781975) (lf 16577781975)) (lf 3277173)) (node (node (lf 16107700368) (lf 1080987063388209204) (lf 16107700368) (lf 16107700368)) (node (lf 778331) (lf 1062970465587028060) (lf 778331) (lf 778331)) (node (lf 9445872513900345131228) (lf 828755793951522858) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 16107462768))) (node (node (node (lf 13624500363) (lf 8043744265628499492880) (lf 13624500363) (lf 13624500363)) (node (lf 516143) (lf 1004393985764278284) (lf 516143) (lf 516143)) (node (lf 16175145191) (lf 9003056017858387312648) (lf 16175145191) (lf 16175145191)) (node (lf 3178789) (lf 1098986069003108412) (lf 3178789) (lf 3178789))) (node (node (lf 12416458889) (lf 13825065000) (lf 12416458889) (lf 12416458889)) (node (lf 1053955576127045770) (lf 1004411579963850794) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175177961) (lf 990868890010189836) (lf 16175177961) (lf 16175177961)) (node (lf 3277139) (lf 9003074085033454960744) (lf 3277139) (lf 3277139))) (node (node (lf 127005875364007) (lf 136351925076026) (lf 127005875364007) (lf 127005875364007)) (node (lf 135804116164807) (lf 1044957722250641476) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554745) (lf 120952453791780) (lf 136905775554745) (lf 136905775554745)) (lf 3359103)) (node (node (lf 64325524299827) (lf 1008923970718318668) (lf 64325524299827) (lf 64325524299827)) (node (lf 876645) (lf 630578720528236552) (lf 876645) (lf 876645)) (node (lf 2105535) (lf 882803388063383602) (lf 2105535) (lf 2105535)) (lf 123158389325876)))) (node (node (node (node (lf 106663500660870) (lf 138551552344140) (lf 106663500660870) (lf 106663500660870)) (node (lf 9076653868811560468630) (lf 9298276019115222040654) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990851) (lf 7231871349203642138632) (lf 1990851) (lf 1990851)) (node (lf 8657838145) (lf 1098976173398622258) (lf 8657838145) (lf 8657838145))) (node (node (lf 9731956875) (lf 13825064988) (lf 9731956875) (lf 9731956875)) (node (lf 1630403) (lf 1062972117002059788) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 8560036924712169029644) (lf 16846250155) (lf 16846250155)) (node (lf 3326259) (lf 1062977062656868412) (lf 3326259) (lf 3326259))) (node (node (lf 221199) (lf 1008911876090232872) (lf 221199) (lf 221199)) (node (lf 13893198023) (lf 1062972119552196658) (lf 13893198023) (lf 13893198023)) (node (lf 16846315699) (lf 93462515236900) (lf 16846315699) (lf 16846315699)) (lf 3514795)) (node (node (lf 102816082649227) (lf 131955220676686) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410684874907) (lf 1004418179181199434) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 7231952430489609371686) (lf 16980598971) (lf 16980598971)) (lf 107214597963804))) (node (node (node (lf 13355786375) (lf 1117024662070427760) (lf 13355786375) (lf 13355786375)) (node (lf 136352328261814) (lf 134155384815679) (lf 136352328261814) (lf 136352328261814)) (node (lf 15638241477) (lf 7231952413996934955016) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 8560172056890246201400) (lf 3293443) (lf 3293443))) (node (node (lf 1224996691971784712) (lf 1008911876090232860) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 14430101703) (lf 14965997604) (lf 14430101703) (lf 14430101703)) (node (lf 138554573168874) (lf 990868890009960460) (lf 138554573168874) (lf 138554573168874)) (node (lf 3473729) (lf 8560280149878373056580) (lf 3473729) (lf 3473729))) (node (node (lf 8191210140627507527822) (lf 1080987063388209192) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728595) (lf 107758515421244) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 1062950674377408548) (lf 16980549861) (lf 16980549861)) (lf 3342701)) (node (node (lf 11745419407) (lf 105558217064500) (lf 11745419407) (lf 11745419407)) (node (lf 53332555702301) (lf 1062964968028889170) (lf 53332555702301) (lf 53332555702301)) (node (lf 114852675792889672658419772) (lf 8707745999584586399782) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 12886237248))) (node (node (node (lf 2885787659) (lf 9664299024) (lf 2885787659) (lf 2885787659)) (node (lf 35738222026781) (lf 74773166751752) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577781927) (lf 8560172030501967134728) (lf 16577781927) (lf 16577781927)) (node (lf 3522833) (lf 8707854095871248138296) (lf 3522833) (lf 3522833))) (node (node (lf 5838921751) (lf 1117012562409111580) (lf 5838921751) (lf 5838921751)) (node (lf 58829174317131) (lf 1004413778718703654) (lf 58829174317131) (lf 58829174317131)) (node (lf 8855513644349823500462) (lf 8707754992490189996044) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162443) (lf 8707908148962381332554) (lf 3162443) (lf 3162443))) (node (node (lf 1368227) (lf 16107044916) (lf 1368227) (lf 1368227)) (node (lf 2007261) (lf 891820484734795844) (lf 2007261) (lf 2007261)) (node (lf 2039929) (lf 1062957271447273508) (lf 2039929) (lf 2039929)) (lf 3408249)) (node (node (lf 32439150206995) (lf 1116994970222952506) (lf 32439150206995) (lf 32439150206995)) (node (lf 1827035) (lf 1062977070374420584) (lf 1827035) (lf 1827035)) (node (lf 1139548161054703836) (lf 828755795830571050) (lf 1139548161054703836) (lf 1139548161054703836)) (lf 16912769148))) (node (node (node (lf 15944059559941) (lf 3489988636) (lf 15944059559941) (lf 15944059559941)) (node (lf 1564847) (lf 1004403881369075724) (lf 1564847) (lf 1564847)) (node (lf 16712016101) (lf 828739301008506892) (lf 16712016101) (lf 16712016101)) (node (lf 3309861) (lf 1062958370958917692) (lf 3309861) (lf 3309861))) (node (node (lf 3959660571) (lf 16107044904) (lf 3959660571) (lf 3959660571)) (node (lf 59928551710789) (lf 1004423674591936554) (lf 59928551710789) (lf 59928551710789)) (node (lf 2105585) (lf 8707854071681992327180) (lf 2105585) (lf 2105585)) (lf 3211609)) (node (node (lf 1035927981061849222) (lf 117660629778496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1108007568553951382) (lf 1099000917779185732) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641238713) (lf 1044956066809085988) (lf 136905641238713) (lf 136905641238713)) (lf 3539327)) (node (node (lf 64325255864357) (lf 1008926169741606988) (lf 64325255864357) (lf 64325255864357)) (node (lf 843811) (lf 9002641686692668473352) (lf 843811) (lf 843811)) (node (lf 2023663) (lf 1044932977064640562) (lf 2023663) (lf 2023663)) (lf 1008906383028650038))))) (node (node (node (node (node (lf 286725) (lf 963877535123947578) (lf 286725) (lf 286725)) (node (lf 93696104730989123407855638) (lf 1135030259721961548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925349) (lf 74770817515528) (lf 1925349) (lf 1925349)) (node (lf 9445859000902036996286) (lf 7748515314347014651954) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 9887797112474035109892) (lf 119852807553052) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11806492703664705601568) (lf 1004411577950584844) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742763) (lf 945832893064970252) (lf 7315742763) (lf 7315742763)) (node (lf 3424553) (lf 1062960569982206012) (lf 3424553) (lf 3424553))) (node (node (lf 14698111115) (lf 105557411659816) (lf 14698111115) (lf 14698111115)) (node (lf 59929625468997) (lf 1004403883919212594) (lf 59929625468997) (lf 59929625468997)) (node (lf 7986896979) (lf 801731996492808228) (lf 7986896979) (lf 7986896979)) (lf 3473755)) (node (node (lf 57728185999399) (lf 138551351017536) (lf 57728185999399) (lf 57728185999399)) (node (lf 189124053770326) (lf 108858027212870) (lf 189124053770326) (lf 189124053770326)) (node (lf 1121531563521933496) (lf 6789167522324991524902) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 963877532305375248))) (node (node (node (lf 4630618117) (lf 981902379597906006) (lf 4630618117) (lf 4630618117)) (node (lf 35737953558569) (lf 8855446079352376918102) (lf 35737953558569) (lf 35737953558569)) (node (lf 7852597349) (lf 9002758780282980319240) (lf 7852597349) (lf 7852597349)) (node (lf 17249018097) (lf 9003074055346641010738) (lf 17249018097) (lf 17249018097))) (node (node (lf 13892706443) (lf 16643981340) (lf 13892706443) (lf 13892706443)) (node (lf 1459208065340948484) (lf 122607492284452) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 68727060930637) (lf 7231952416195958210572) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424567) (lf 9002902928456405270596) (lf 3424567) (lf 3424567))) (node (node (lf 1319055) (lf 117653516156968) (lf 1319055) (lf 1319055)) (node (lf 1843407) (lf 882806688410271800) (lf 1843407) (lf 1843407)) (node (lf 68727597867061) (lf 97862440861732) (lf 68727597867061) (lf 68727597867061)) (lf 3309923)) (node (node (lf 1053937981793255562) (lf 123159932829786) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 9224371956933029675162) (lf 1044946171204460618) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 8560118003799113007142) (lf 16846119099) (lf 16846119099)) (lf 138551552344092))) (node (node (node (lf 13356032135) (lf 864770297587531792) (lf 13356032135) (lf 13356032135)) (node (lf 94905178124558541550600218) (lf 1004393985495842824) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892455) (lf 9002839845076273135624) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 909828285704781880) (lf 3211529) (lf 3211529))) (node (node (lf 9731940489) (lf 136347495530524) (lf 9731940489) (lf 9731940489)) (node (lf 1630405) (lf 129749620613156) (lf 1630405) (lf 1630405)) (node (lf 7584211047) (lf 7453367388276404027404) (lf 7584211047) (lf 7584211047)) (node (lf 3195205) (lf 909835982286176326) (lf 3195205) (lf 3195205))) (node (node (lf 4362346513) (lf 11677564974) (lf 4362346513) (lf 4362346513)) (node (lf 12470512453668770955282) (lf 122609103093820) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986667575) (lf 115454224334884) (lf 7986667575) (lf 7986667575)) (lf 3457393)) (node (node (lf 16174817455) (lf 123151745384500) (lf 16174817455) (lf 16174817455)) (node (lf 15101305051) (lf 122610311200856) (lf 15101305051) (lf 15101305051)) (node (lf 139105067245805) (lf 8707908129171172032550) (lf 139105067245805) (lf 139105067245805)) (lf 13826023502))) (node (node (node (lf 10403029131) (lf 138548129792016) (lf 10403029131) (lf 10403029131)) (node (lf 35738221977629) (lf 1044957718224109576) (lf 35738221977629) (lf 35738221977629)) (node (lf 66528037642281) (lf 8707773004689676255240) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473693) (lf 891820483057057852) (lf 3473693) (lf 3473693))) (node (node (lf 14429905047) (lf 1135043453861691420) (lf 14429905047) (lf 14429905047)) (node (lf 99740291233316286277107722) (lf 1062972118746890278) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657386792662171752) (lf 8560199054298754662412) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3408207) (lf 1044956066809086040) (lf 3408207) (lf 3408207))) (node (node (lf 88255274414891845003001860) (lf 123157516910646) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 65426915254355) (lf 945863680263340100) (lf 65426915254355) (lf 65426915254355)) (node (lf 70926621024345) (lf 945866977925742628) (lf 70926621024345) (lf 70926621024345)) (lf 3187075)) (node (node (lf 1089973376620322978) (lf 1116998268757835840) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12986944728738600517664) (lf 630578717038575624) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1007727) (lf 1044928579018129450) (lf 1007727) (lf 1007727)) (lf 1008913530592428078)))) (node (node (node (node (lf 155659) (lf 117653516156963) (lf 155659) (lf 155659)) (node (lf 135802102669491) (lf 8265105228598277226574) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925351) (lf 990866690986508296) (lf 1925351) (lf 1925351)) (node (lf 8658067553) (lf 9002893911361545863218) (lf 8658067553) (lf 8658067553))) (node (node (lf 1155210) (lf 138546786926620) (lf 1155210) (lf 1155210)) (node (lf 1153027620231119008) (lf 1004418175020449804) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040960235) (lf 1062926485121433612) (lf 16040960235) (lf 16040960235)) (node (lf 3309867) (lf 120952453791804) (lf 3309867) (lf 3309867))) (node (node (lf 51131384569869) (lf 119852807651368) (lf 51131384569869) (lf 51131384569869)) (node (lf 1695823) (lf 882803389875388466) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 909818389160312868) (lf 16577896691) (lf 16577896691)) (lf 3277149)) (node (node (lf 57727112224777) (lf 15033172044) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033349713947) (lf 1044943972181205062) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615707) (lf 6789203551122010554406) (lf 8389615707) (lf 8389615707)) (lf 13086556188))) (node (node (node (lf 4764803079) (lf 1135024766928781398) (lf 4764803079) (lf 4764803079)) (node (lf 66524816023605) (lf 9150666044325327929434) (lf 66524816023605) (lf 66524816023605)) (node (lf 7315693637) (lf 8560054936911655288840) (lf 7315693637) (lf 7315693637)) (node (lf 17248952513) (lf 1044936275599523896) (lf 17248952513) (lf 17248952513))) (node (node (lf 7600842263877932630150) (lf 119852807651356) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1876165) (lf 122608700391460) (lf 1876165) (lf 1876165)) (node (lf 13429788191944845590604) (lf 8560117989505461846028) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3440955) (lf 8560199085085080240196) (lf 3440955) (lf 3440955))) (node (node (lf 1269903) (lf 138546787221544) (lf 1269903) (lf 1269903)) (node (lf 15101190289) (lf 1004418177973239864) (lf 15101190289) (lf 15101190289)) (node (lf 13724936103172250566708) (lf 101159096746020) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3260777)) (node (node (lf 25841409253391) (lf 136354475212896) (lf 25841409253391) (lf 25841409253391)) (node (lf 53332555817037) (lf 1098989367538212938) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727732084797) (lf 91265371176998) (lf 68727732084797) (lf 68727732084797)) (lf 138551552344104))) (node (node (node (lf 1188959098322862084) (lf 9664004112) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 138001260044443) (lf 122604673794056) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040927463) (lf 945830694041911304) (lf 16040927463) (lf 16040927463)) (node (lf 3244301) (lf 945857082723811384) (lf 3244301) (lf 3244301))) (node (node (lf 1319057) (lf 1117005965339246620) (lf 1319057) (lf 1319057)) (node (lf 15637995657) (lf 1004396186532397094) (lf 15637995657) (lf 15637995657)) (node (lf 16175194347) (lf 8560172032700990390284) (lf 16175194347) (lf 16175194347)) (node (lf 3342661) (lf 990900775847395398) (lf 3342661) (lf 3342661))) (node (node (lf 1581217) (lf 12482723892) (lf 1581217) (lf 1581217)) (node (lf 14832787653) (lf 122610311200828) (lf 14832787653) (lf 14832787653)) (node (lf 16712130743) (lf 129749620326436) (lf 16712130743) (lf 16712130743)) (lf 3178869)) (node (node (lf 16107700398) (lf 1008923970718318644) (lf 16107700398) (lf 16107700398)) (node (lf 138553499295962) (lf 134155384815704) (lf 138553499295962) (lf 138553499295962)) (node (lf 141304224719069) (lf 7231925411090868355114) (lf 141304224719069) (lf 141304224719069)) (lf 14631329882))) (node (node (node (lf 13624270987) (lf 1008885487811264528) (lf 13624270987) (lf 13624270987)) (node (lf 532543) (lf 1099000913752653832) (lf 532543) (lf 532543)) (node (lf 13282196226605860044840) (lf 1062924286098604040) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3408159) (lf 990899676335603772) (lf 3408159) (lf 3408159))) (node (node (lf 1319049) (lf 12482723880) (lf 1319049) (lf 1319049)) (node (lf 129207314768011) (lf 882798991828877354) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194345) (lf 8560235083095773691916) (lf 16175194345) (lf 16175194345)) (node (lf 3539279) (lf 1099008059235991640) (lf 3539279) (lf 3539279))) (node (node (lf 88859811084653856798556166) (lf 12482871354) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 65426915254295) (lf 990899676537126980) (lf 65426915254295) (lf 65426915254295)) (node (lf 113643749955258445950812216) (lf 1062960569982205988) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 3416479)) (node (node (lf 31339638579237) (lf 981897974504865868) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101304993) (lf 630578718649188360) (lf 15101304993) (lf 15101304993)) (node (lf 2105591) (lf 8117396152626348228658) (lf 2105591) (lf 2105591)) (lf 113262784528436)))) (node (node (node (node (lf 1597575) (lf 123158389325900) (lf 1597575) (lf 1597575)) (node (lf 9076653869361651925158) (lf 9150566958536455831630) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990891) (lf 6272640657369000624136) (lf 1990891) (lf 1990891)) (node (lf 8658034753) (lf 8117513246216660074546) (lf 8658034753) (lf 8658034753))) (node (node (lf 3154255887) (lf 12482723868) (lf 3154255887) (lf 3154255887)) (node (lf 614467) (lf 1004423672578670604) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 747674507984289804) (lf 16040943819) (lf 16040943819)) (node (lf 3522863) (lf 1044956066809086012) (lf 3522863) (lf 3522863))) (node (node (lf 10478164998020239958028) (lf 1135009369000722472) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12322848423038629232654) (lf 122607492595762) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577880275) (lf 1062940778772611108) (lf 16577880275) (lf 16577880275)) (lf 3440993)) (node (node (lf 10994736881380318601250) (lf 117661569302606) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 121510733439179) (lf 1098987168514957382) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599027) (lf 8707664934791293583398) (lf 16980599027) (lf 16980599027)) (lf 1597468))) (node (node (node (lf 9597689991) (lf 1080987068958376032) (lf 9597689991) (lf 9597689991)) (node (lf 136902151184567) (lf 122606687084582) (lf 136902151184567) (lf 136902151184567)) (node (lf 6778560549) (lf 8560090965708674318344) (lf 6778560549) (lf 6778560549)) (node (lf 3219847) (lf 7748515317645549535288) (lf 3219847) (lf 3219847))) (node (node (lf 10035172900632860393480) (lf 1080966172666970140) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12027664488512300269574) (lf 115455096930340) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1135039063399416036) (lf 909804095509331980) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3375425) (lf 8707809066472044118084) (lf 3375425) (lf 3375425))) (node (node (lf 1564823) (lf 1008923970718318632) (lf 1564823) (lf 1564823)) (node (lf 1974417) (lf 1062972119954849848) (lf 1974417) (lf 1974417)) (node (lf 139104933028069) (lf 101160975794212) (lf 139104933028069) (lf 139104933028069)) (lf 3244397)) (node (node (lf 11745452199) (lf 138555109113976) (lf 11745452199) (lf 11745452199)) (node (lf 51133398229021) (lf 1004423677276291154) (lf 51133398229021) (lf 51133398229021)) (node (lf 68727329235005) (lf 1098969576328626214) (lf 68727329235005) (lf 68727329235005)) (lf 1597492))) (node (node (node (lf 1122439) (lf 1134986279256391696) (lf 1122439) (lf 1122439)) (node (lf 1126004372998013082) (lf 909801897895477256) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16040911047) (lf 1062924286098374664) (lf 16040911047) (lf 16040911047)) (node (lf 3408145) (lf 1062950674377670712) (lf 3408145) (lf 3408145))) (node (node (lf 10109185075051814371347) (lf 1117010363385823260) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1908873) (lf 882796792805621798) (lf 1908873) (lf 1908873)) (node (lf 16040943791) (lf 891789697939456012) (lf 16040943791) (lf 16040943791)) (node (lf 3260743) (lf 1062960569982320714) (lf 3260743) (lf 3260743))) (node (node (lf 319523) (lf 14362001460) (lf 319523) (lf 319523)) (node (lf 1728709) (lf 129757338239036) (lf 1728709) (lf 1728709)) (node (lf 16577781943) (lf 945863679390810148) (lf 16577781943) (lf 16577781943)) (lf 3309941)) (node (node (lf 1466419) (lf 8855274924974350483510) (lf 1466419) (lf 1466419)) (node (lf 778327) (lf 1062972122370768988) (lf 778327) (lf 778327)) (node (lf 1153060609606975724) (lf 7231952432688632627242) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 16107724912))) (node (node (node (lf 7453250302387237781643) (lf 8265105194513416765456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1581247) (lf 765688908842614796) (lf 1581247) (lf 1581247)) (node (lf 16712016103) (lf 9003074032256896827400) (lf 16712016103) (lf 16712016103)) (node (lf 3195173) (lf 909835981346619452) (lf 3195173) (lf 3195173))) (node (node (lf 101165808402568) (lf 14362001448) (lf 101165808402568) (lf 101165808402568)) (node (lf 1053962173196812426) (lf 1004418177033715754) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974509) (lf 1044912086343942156) (lf 1974509) (lf 1974509)) (lf 3293523)) (node (node (lf 819750800901554310) (lf 138550948364346) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 118211661586583) (lf 1062957271447494724) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456441) (lf 127550328864804) (lf 136905775456441) (lf 136905775456441)) (lf 3383707)) (node (node (lf 64324987412517) (lf 1080981565829988428) (lf 64324987412517) (lf 64324987412517)) (node (lf 876647) (lf 8117197971152999383048) (lf 876647) (lf 876647)) (node (lf 2056439) (lf 909824986230259762) (lf 2056439) (lf 2056439)) (lf 138546787147828)))) (node (node (node (node (lf 872488965) (lf 963883583041880142) (lf 872488965) (lf 872488965)) (node (lf 1515577) (lf 8265123247394833252438) (lf 1515577) (lf 1515577)) (node (lf 1990819) (lf 747672310840082440) (lf 1990819) (lf 1990819)) (node (lf 17249050873) (lf 8560280139982768406578) (lf 17249050873) (lf 17249050873))) (node (node (lf 9731956871) (lf 14362001436) (lf 9731956871) (lf 9731956871)) (node (lf 1663171) (lf 1098955282677751820) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 8707610877302113878028) (lf 15772246187) (lf 15772246187)) (node (lf 3375413) (lf 1099005860212703292) (lf 3375413) (lf 3375413))) (node (node (lf 188431) (lf 1080969471201902632) (lf 188431) (lf 188431)) (node (lf 16040714443) (lf 1098983324385181746) (lf 16040714443) (lf 16040714443)) (node (lf 16309182643) (lf 1044928579017981988) (lf 16309182643) (lf 16309182643)) (lf 3539297)) (node (node (lf 129205167055019) (lf 136353267253326) (lf 129205167055019) (lf 129205167055019)) (node (lf 138003407855771) (lf 111057050468426) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315739) (lf 7453313359374526644262) (lf 16846315739) (lf 16846315739)) (lf 107214866432028))) (node (node (node (lf 11208351879) (lf 1135039060579942512) (lf 11208351879) (lf 11208351879)) (node (lf 1531963) (lf 630578720997998600) (lf 1531963) (lf 1531963)) (node (lf 16443613413) (lf 828737104132898824) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 8707746009480191049784) (lf 3318163) (lf 3318163))) (node (node (lf 1224996691971768328) (lf 1135012667535654940) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 15503909063) (lf 120952655151140) (lf 15503909063) (lf 15503909063)) (node (lf 138554371817700) (lf 1044912086343712780) (lf 138554371817700) (lf 138554371817700)) (node (lf 3506497) (lf 8707854102468317904964) (lf 3506497) (lf 3506497))) (node (node (lf 1318945) (lf 1117015860944044072) (lf 1318945) (lf 1318945)) (node (lf 50033618214931) (lf 122608700391484) (lf 50033618214931) (lf 50033618214931)) (node (lf 1135043461982863588) (lf 1098979471933243428) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3285391)) (node (node (lf 16040452263) (lf 963875879145439284) (lf 16040452263) (lf 16040452263)) (node (lf 68725987057693) (lf 1062972121699680338) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658288700) (lf 9002893904764476096550) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 13087801408))) (node (node (node (lf 5033271307) (lf 117657408552976) (lf 5033271307) (lf 5033271307)) (node (lf 68723839311931) (lf 122604674023432) (lf 68723839311931) (lf 68723839311931)) (node (lf 15503777959) (lf 8707745983091911983112) (lf 15503777959) (lf 15503777959)) (node (lf 3391763) (lf 9003002001051137835064) (lf 3391763) (lf 3391763))) (node (node (lf 1237127) (lf 1117015860944044060) (lf 1237127) (lf 1237127)) (node (lf 58829979639883) (lf 1004418176765280294) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 9002902897670079692812) (lf 1974385) (lf 1974385)) (node (lf 3195211) (lf 9003056054142271029322) (lf 3195211) (lf 3195211))) (node (node (lf 1400995) (lf 16643981364) (lf 1400995) (lf 1400995)) (node (lf 2007237) (lf 1004411581708681284) (lf 2007237) (lf 2007237)) (node (lf 66528440295513) (lf 1098986069003108388) (lf 66528440295513) (lf 66528440295513)) (lf 3424633)) (node (node (lf 63225878454323) (lf 8855401027962940342330) (lf 63225878454323) (lf 63225878454323)) (node (lf 1827031) (lf 1099005860212703327) (lf 1827031) (lf 1827031)) (node (lf 1153060609204256988) (lf 8117396148228301717546) (lf 1153060609204256988) (lf 1153060609204256988)) (lf 16913031292))) (node (node (node (lf 42333143965709) (lf 102258474024988) (lf 42333143965709) (lf 42333143965709)) (node (lf 1581121) (lf 122604942229516) (lf 1581121) (lf 1581121)) (node (lf 16712081641) (lf 76969840771084) (lf 16712081641) (lf 16712081641)) (node (lf 3326245) (lf 1098987168514752572) (lf 3326245) (lf 3326245))) (node (node (lf 6107144219) (lf 16643981352) (lf 6107144219) (lf 6107144219)) (node (lf 42336231399437) (lf 1044928579018416170) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990771) (lf 8707908114877520871436) (lf 1990771) (lf 1990771)) (lf 3277145)) (node (node (lf 31338833174565) (lf 119859653066816) (lf 31338833174565) (lf 31338833174565)) (node (lf 1108007568553853078) (lf 909835982755938374) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956185273) (lf 1098999263142838308) (lf 141303956185273) (lf 141303956185273)) (lf 10939924496)) (node (node (lf 64325524299813) (lf 1117012562409111628) (lf 64325524299813) (lf 64325524299813)) (node (lf 942187) (lf 747672307484622856) (lf 942187) (lf 942187)) (node (lf 2023647) (lf 1062947375842558002) (lf 2023647) (lf 2023647)) (lf 1008913531129298998))))))
set_option maxRecDepth 524288 in
private def p25130 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x54431183f084ab09e412a4fd182a20fc27e7c48700ba100c0cc87290d231ad43484fcd9f923f2e01d817c9f93117422c86069f8f167412a4fc58c4a0a3a7e1c449005e3f062368fbf80a63ef6398864b8e22192a7ddc14d01ed3d960ae845502f13c5613b814f051d1a4e04b8273099618647b284eb1e2a1a4a7dcc0970369095e13c82569f6f09e42ce82569f6b127c03a81a89f67182c29385be9f6310a42364cfd89b2135c2104ce986ca0e1a668c15900ba066a666c2d906460b12663ccc719a2333417e8cfc99a3331c67482fb19a13ebe21482aa99d30c04663cce919ca0c1c6634fad8bee17b42c44fab8c1a16fa7d4c0e306f93afe18182ff1d7d3e9e01382ac9f4b0564031819a855b10bc1564f31861610bc243829302b201740138f308d9b1c443664fa3824604b407b4fa182c2037c0be841103d13be622f8ef89f3f10e422a85969f3b09dc3188153051d3e6e31285da9f33132c13a809703653e5e30882849f2b0f4c30c83ea9f2710b40108f4c9f2310c4243815900ba3d4c0cc8f8f9e1619d27c6c5970c3e181a7c5c29d07c20f7c1624f898aee15fc3034f87838601bc05682f49f0b018c0cc46998ece1a627c1c98f094e26c27c0cf81031606146864f819b3a06046984f7f9efe10d42188ec49eff35742168d5e840f09cc103444388861b1a7a7c26f1e9d0aa601182a89efb01ac1794f7b8eee1a4a088c3d307d604447bcc7151eef1dbc3324f75829e3dce07180f69ee318641e984c9063613ac78a86e48b2f16642cb84209edf0ecc4c6417b82ba05ea77cc15d1df13db624d82f505e200642cf84209ed710ec2be84809ed3047405d494990be07144a44f67899613aa7b2c4cb02da06d27b1c06b05ed3d8621c849309753d7e1e9814b1e9e0fac7aec6bf0e371c7438d4f5584e6089c7a7c14b05113d16070814f046a03da79ec5950206091279dc2790b4a133c3034f3787ba09e42d386069e6714e42ec4e598a3e07a2727c4031eaa12ba323c42b02cd18fe2268035057518ee0b2863980a218d633b84438ed2191a211c4230886395421e843b1a6e38e472c80291e9e38ac33e863f0d9a19ec31d87550886395421e8e39052634dc0148423055a110c72a843b1cb210f471c84391cae34dc211840b080e0bf479e83071c8e394c17b8f09072e140c7274443855e3cdc61f8e390c7218d4723829708463d1479b8c3f1a6e063c0aa8639088639642118f328da302c40e8458b8b3a181a2c3c58b0bde161a31cc0211a6d18d631c840b080e18d414a8e43063a0bd231ac6391e6e30fc211840b080e34dc0c782f502ca19d431a86d11e753d6e79c86788c733cdc61f842300d632ac00f86391c720a4c1558f37187e01ac655801f08461b3431f867d1a6e1cde0c781648c733cdc61f806b1956007c03a8ddd02b2110c72c8423088234dc72b818f090e059433a86790c6a18e439087371eb2394c1a78e4f0532140c2018449058e390a7acc5b3061a12ba7abcf110d893d1633e863f0d9a0aaa79bcf571cae34dc7a284431cb2108c7158f4d0cfa18fc3668f571cae110471c82931e8a3cda152c29305493d5e251844308c60b4c2224f558e6a1d9c390416382aa058a7a9c155004a05a27a8c48509553d3e7158f4d82aa3d2e0ff81689e930a4c1564f47890e12aa7a2c4411a6e00a471c40c5818a3c827a1c2a91e8312bc79fc6c91e731d6c39b4f339e66059a796c0c501193c260ff85b50a59110e79c8f091a6e110c71c8029084605940c1818f1b4630fc01d8f3e8d133cb43444f3f881a102c00e4f099a6e110c71c8029052610fc72b84231e7a0aa469b843f1cae016c00a84431c7200a40aa8423081a101436286cd0c6a18fc344867d02ca060c6d1817b036e06b47848ddc9e7b0bf41858e4700d632aa79dc30f063a390c224802f05713ce633e863f0d9a34dc2218e3900520a4c79bc42305553cd631d87550a593cce0ff8e2a9e63066c34486350d8a0ab2797c55901ce086236ec6dd1e5b1d9c3624f2b8dba1d9c33a4f2981de03a409e4f278a3a169c0f54f258ab2039c1be4657813212bc255860d0b7e02f43b6876f0cad15e609087050ede19ba2b9c5730af2181a791c59b074d3c8603480889e330a7c78c44b188aa0844021817c895b12c41fa84ac9e3f03c478ec0eb02793c6e2428301095d3c6624f807505e93c3603481b7034d1a0678686808bbf0f8426d83248bbb17742f685de9cd3058473446858e5611b2321c6430d091b6638886d89e2f06dc0e84f158eee1d02789c7670db93c4631a86d09e1f1b44786c7670e553c2e3b386888dbf1b4c36f4007800e000c784c48703311cb6071813c8deb18ec37a46378c6e1cb2783c46d07f214a2369c6370da53c1636e87670e693c0e30684ea8d071a0c3b4868a9e031d9c340469b8d361a363ad868c9dff112c23646598e3213063a48658897b130420384bc9dfb039400e4efb81be007277cc04702f90a1e13782869cd314540f44e499cd238ec17f8e489cd30c0c1848e349bd737ac726830b1c6937ae18282ff1c7d34861858e6882cb05540b241ed83da34846f54ca1994231fc0fb8cc29a433be46a881ef1c0107b669081fb03da07e46964ef983e207f46914deb9bd6348677c81f503fe348277ccd3f03e637ca6f5cd2f1bd607dc71842a785260a9a77bc14b0509) (q (ReplayFast.packedGroup 6 0xd241d385f706f940d63119034a0c3025c2658f9ea07b09ac81e505fa03202ea824c2652091417604b80baa0b70efc30783ea9ecf1c643a384c10e263dec04b84cb1ece1db40c480bc848f16441235059892a0692396c3df0e59415e14385c120ab1cfc35c4fb982963ee2810d02109d1414e33f86cea0a3165416d8394a09f026c18d504d82860efc7dc504b8b4e0eaa07dc0fb0225412607e83bf1fcd411e0708218a08b0a1c81780baa06f40942744773894e18341e080ff0b1e0b6c2e09037072919ae3358772a023045480880baa087038410d5041807605ea7f4cfe907d540fe22a817aa07b1844143503b89920c6281cc58f072940de35a877089db3d6c25743a98212169c1d444e789da178c273503582a63afa819c61b050d40c62e085e709d140be32d86bea05b18741434fb98c3a3ee27e7c0991f9d40ae3a384eaa05301ac0475027822a3de41f550258d821d32811c6330d89408680d83eca03f1324275501d87d6406e38d874aa0331b9432a5017899a06d280ac4551f95404e32e84eaa023130433350078dea1b2a7fec58f07253fbe09a80f69fd317047f1c73f0e293f668078fcf8cb202f27dccfb9050d3f361428fb98d7e1c6c1f54faf8d9a19b201cc037007204f27d3c43909013da67b481149f4304843924f9f817613a432ec65d0e993e5e21990009f0f0af41bf4f85813202f2359c6b30e3d3db628f81ea9ebf05647e74f4385263d0a783c4271e0d3d660ae90069eab05747e64111828a04427a6c29f1f0d3cce0ae8ffc9e1310d47844f0d885a3d6277bc26f1ebd3afe1ed8fee8efb0f747f4477b84fa3f8a3bcc3051d7d1dde1858fa68eeb008c7d7476f82ba3f623b6c2751f711da60708fa08ecf05747cf476184de3e5a156c29305590aa614982a88eb712347c24755886a3d32323c1550c8d1d2630e8f548e3b0a7c7b647118c3e3cca384c15f1e190a261378288836709d40d9419782b2065a0cdc159033506660ac819885d30a5c17443eb87a60faa15ac29505690aee14a82ba841309cc104417182ae05c20b7c15702dd06d613a81b485cb0a5c172416782aa059a0b4c15502d107860ad81e08d8709bc77b428584de0a12141c26f05050a061378280868b0a641a242b7852a0ada15cc29505710d0614c834086870a641a1439187aa0e421cac3d507290c661ec83188cc31b0c33046c18d861b02359c6c30d651a5e36186968cbb1b0c32e41218e3a0482334c71d0cd11bb638e86ec8d6b1c74384465b8e3a196a009c6b5002519fe35a867e8ca71ad4329464d8d6a193234ec6b50d3918f6388863c8e031c4438046518e22194237bc7110ded1d1e3a487468dd71d2437540d78ec2035a351c7610d4519063b786408e7f1dbc3b647058ede1c12356c76f0d591a863b786a08e471ddc391465f8eee197a381c7770e051b963bb86e48d571ddc35546a58eee1a92394c73f0ea91c3e39f870e8dff1cfc37f470d8eb61c32370c75b0dc1193e3ad864e8dfb1da437e46738ece19ca319c7670c651bc63b386f08bd71df42f547278ef217aa392c77b0bd51c8e3ba85ea88071c9420147218e46100a339c721080519c639484028cdb1c9c20141218ce20482330c6730241197e336812081af198406b46418cbe035a009c641002518f631e80128c6718cc0094665828a0f4c1f587150ede19947f54f4b82aa10b47a5424584e20912123c271048d0e4e1ea8392862f0f6418b431587b20c5218dc3d906350b8e14b82e285cf0a5c17342e1852e0b821a3c299068d0fa61e983e887cb0f4c1f243e787a60f9a7ffc15f1ffd3fe61ee8ff89fcb09e47f24f2387ba3c8a7e2c2771f893f461ed8fd09f9705747e54fa987be3ea27e3c2791f8d403e0a48f949e9f18747a74fa5891a3e927bec29f1ef90d3628f834c9ec70a7c7b1500d88623d4a793c1611e4d3cf61388f3c8c7f0a5431f41c384fa070a192c3e10649068e0af81a2834f057c0d341a582be06921d1c3dd07450be614f82f885e70a7c17942f1853e0bc210bc27b042d086e13d821a843b09ec10e425984f20962129c27904a5094613c825082fb05740be417982ba05e20d4c15f035107960b081e483d305840f4500b85420d320bbc15d02ed0dfe1ef837e86fb0f7c1be421584f6085210cc27b0431079e0b081e683d705840f541ab82be06aa162c29d05890bd614f82f485ef0a7c17b437987be0de21bdc3df06f50a3e13b828e87e30f6c1f843ab87ba0eaa1d3c3dd074d0e961ee83a487530f741d44ff5853a3fd27f8c2391fe13ed60af8fb49e4b0f7c7924e5982c23962797c27b1e5d12c60ae84b0a01310ec29f50079df205f422a82d88cdf19bc090500588761204801c4110a7d1a1e3b086868d4f1d8435350018a560aac36687569fff06e403681a69ffb00fc7f9817a9ff712cc25a84209ff3041c7914ff78076011c16c4ff5808e117c1624ff38152029400e42ab85260aaa00bc413002e05ea7f8c27b0a9e038410c4fef879a0fc27f6c0e31fa93fae07e81129fd3041c04e813c9fcf051438f81130cd71b0c3354fe58b3a094a7f1c19f04a50fb61e983ec9fc3134426784209fbf09ec07082149fbb1c5c3afc7610ebd3f6e22a84809fb306dc0d24fd7837e13bc0e74ceb85fa0c2c675497592ea229a7eac3df0aaa0afc1bf4975930a09744ba4fd387b6) (ReplayFast.packedGroup 6 0x3df48db8a9917ba0c3418591bb17a519264fb861907be0f741f086491efa2ea451082db1422265e1f083dd1efa2ea451082db00f20f7c4cb88c0944301e41ef83e113da0ebc465899781fe0442324c3e100b2299c4fb80b107be2a644cb861907be1324275874b0e3619241f583af14230ecc46046498c321324275874b0dda007c08c81451ee20c6401782db00be013c041864f0c9127de1ed83df07ba0f845138a1113ee28848e0c2db075e2ea45e98f7d236e2a645ee830b23770d6c5ba502ba0560a22863c619201e406e80d84ea9e7b16548638f3ca36b186c141502ba0561af277fc14b0c3a163c1d8826921ca29fe82a85be8e630f7c1f08a9908522a4c8dd87310ad229f48e082ab0d9e19340798a4114fe2a1c7fa8a75005a014a53fc6cf0c9a44c2398ca7f23762a642148eff0e621b3415291b7236a0d7454b51bb953246ec53e8a73031e03cc5204a7f95262a642f985ff154216042b08a7ea38300a45394a7f92be29fc0ff8a72a37f11a426f84b8a37b0a841a651bb831a29ca8dcca871fea29d28dbc3dd07c243e624982f09dff10a41ef83e121f22a1c7fa8eff14e946d617d8309151546ce02c81d4a363169c0848256a0af18442c79056a35f12148abc42f22ad46b631385888b1718842c551aba11a11aa8d4c429234f15a40c3846ca34b00d40b751a388aa45f28d0c4f70979452602f83032291467e20b81a8a33b0d148cdc00b0575446688c8340a33315841c151978b360e8a8cac495097d464e24a84baa32313dc25d518f89260bd28c6c529094e11a28c5c56108d14626207817aa30f127c17b5185a0d605928c1c05f060a0212172c05f090a0b928c0c44922ff00bc15c517d841605f28bdc59d0bad05c62258170a2f3112423642e5860a0b928bbc20b03d145d61858f48a2e700a40b45171804a00845f8516981aa07cc0f0916902d145be8038f48a2db10dc886516b8c3a0faa8b4c6990ce942060a19080a2cf032c048516581aa14341a3516385fa12142575161929e254412e8892801f003c0f0515f84be25423b2c6c10ec91ce639487388d3b078434e8670a2bb0e5c179515b89ea12ea8accf0102dd455e7a48f3f0955455678490f31e95454e1559007068945461eb83449f4b121c25782651f49453e2048417097d45362538f9ea297121c7865149871a0b9a7adcf5b0955451e1208002a28b11242355143882e06aa8a0c443055544fe3268052a27b1a247a4513b9e16066a89cc4f7039d44de20784b6a26b101420784baa267137c2355131805e014a897c4170a7d44b613d82770be944a613c827b04fa44a2895c02920f6059a894c1e7082205e2893c05d010943ae01490eaa24b00a483d8164a247127c03a81aaa24300840fb8646a127424c236511fa0d611aa88ec4870ce5419e83386a8a2370aec1a291198dea1b5a31ac63502c93f0e21385611f85445e2868672a22b11fc2c04f6389263d8a875cf4921d61b3a83fd07f0225444e02f867d0ca2021a888c31d1e31443e215910d805241ec0b4510b88920ad2884c063091a0b9a883c05f010d441624984b68d373cd433d4003800600140cd869b03c1440e13c827d20b1440602e8086a1ff121c66850fd8ac2257a87dc449005e0aea87cc4491f6143de01490c2a1eb143406a8344a1e71ca433d50f184fa09dc877c1cd066e073a2fac5f5047943b6295875921d719fc0b445f58bea18042c050e984f609f4873c03b02ed43961348760a1c709c42c88722a08b186c0a39044a1c300a486fc2a520a6059228cc51d0a3117062c885c0a1bb14d429e8cfca1b7054407183f10bde0dfa837c09b20dd100e37a8402a13f1854088505b8762163c307814520b609b484f50d9805a008c0298443054d435e08485a7074d435630f85390b09428630790a0813b027404f801ca05f40bc14450d381fa164412250d18aae0872867c60f07620faa866c14920f9432e0a483eca193151c06e8208a18f1ab439350c58cfe19c2861c43705553f8e7f185c4a03f132427446678e8e199a7c1cf8313593b6e76d8e610aca3bd276dc5610ad239924d5cedb13560ecc4544edb87620efc4504ed788ce407a75dc5430add3ab666387791d5a0c2c76d4cf99dae33e417f8ebaa1830d241bc509b81ba426a85fc069217b12540d3502d829640b2830c1410c1a01fc8304f698282196c3348f68a17701fc0a0905b2173196405d50b781ba151c09086a9040d42d61a4837ca16710fc29f4171805a05c2858c14520b542be2c785c08d631ac408948dfa15a237c1e08a04a15b0efc1dd88c6a1571bac38c4f3d83b23cf2854c1d90489429e3a584e8a14b039c1bf50a381c60dfa850c3e9213f3f8c2df4fe98c1e3fa284ec2a1053e0e9284dc547040d426633086eea033406405e50978cd60452358c6690d6119961df8664a12b038c7c350938c6e1c82848c3491e49423e04286530d9d423631b86c6a1171ad407f858f02420da41c95089a0be0c62843c74709cd41761f5865920b942163828714a10740bc7a75081850e045483fc6690d7d41f604c80baa0f7414c1555061894e4182123c0fd04ca091a83cc7050dcd41de0b98048a0eb17bc2fb85da8e7b194c39e50738aa2181a838c2db20df133418c45198a32181a836c4cd036541ae31b8676a0d31afc833c71b07d941962d28256a0c7))) (q (ReplayFast.packedGroup 6 0x2ca20abc44b02ae15842138297071a2da45a982df09fe1c8431b846d03062aba467cb7d16da1584213829707be0f741f08ff516be1124467838d16d20a841a68b5316220b7c27f815b0ce61d3c29581f7155d233e09c83df0bfe0f744198361069a2d4c20880f304323f2a323c05900be0a5c1ef83e114a6007c3238ad90e5f3fd416c464796da2df42b0842707be0f740ab844b031200b4236872b0e5e3c04319872902e20d84150834d16a62c4427f81db0a55157e2ff80d10be6160446b80590852009c25486cf0cfe157c46785630ac22cc45a78abd0306191c0fb8937162d2d3e1ef83e115c23fd45c848cf804e10a425486c70c6e2dd44674a3d87be0f845708ff51711157e02c855f0896112458d455f80b22f3c013842909521b147898bb1169e1b1c31b86cf0c9a0a4c2ff85f30b02233c2b3855f0ad22cec1b08b53082228f41588b9181e60b6251eca3d1e0201641e88b1b1732055c339848d0912122c2f586971f160b340158a6f031211ac0288f9902dd2dd621483f90896112458d802707be0f8425486cb0e5214a42db8ad51fea2d0a58dc3df07c22bac7fa8b98919f0c24013842905260f7c1ee8b1b176212a43628f13169e0d84150834d1642056c33989ff05bf0f6c1f082df14320ecc4674b5387be0f748054b4f87be0f741ff84ff2292402c5e14b1b804e10a425486cb0e520d84572c42907be0f74150834d201613fc20b84090a5214ac2d585b315ca07dc8df8b1c95cb10a48df8ac891af034402c83df07ba2e945ec842715ca2c6c5b888d7176e0a841a68b19178e14142b0900103ee2b0246bcba501a201645ec8ae51636235a59ac0b109be0cea58dc05917b2109c2f985ff06ae2edc2c08bc70ac22b141ef83e114260d945c68ff505922b8c531802d03123f0258ac64b00a5284e1ef83dd07c2288c50982db13f12b965628001000a009c00f8b7114c60d5c1648bb7178e2e34281836522352b161ef83e10896112454ccae31fea2e32330c0b50cc1299e2158f5294770e348b24a398a2a07aa068c35f00b203445578ac1156a10a401383090952017c36786531556043c04340d180b20d7c1ac83dd01a22da45b18b71167e0e34513c10f11410346012842b0556009421586c50d9e3c4c37886530cfe45cc0b2818d0306063c51c82ff00be021c5138b4f16960e340684a39968e07cc51c40d18a4245940688a3995ba2cb458a86a1841639a2068d16505fe017c171808705ce02141ff814101320d1c06880d30d42289e0878a2194c603cc59946a187a228e410086a10cdd284621b9172941b0f741f08f7c93ef3c44378834506860fe416d82b493a70ffc17349cf806a113415c4997818e0242439cfdd0ae116e601e8f8a810744fc338405990e601641af8b7480b32f2443985b91752016409c83df0bfe0f841ae835917a62eec17d8ac5071a0d940148b91054e3fd43628ae50de2459458d8e69043603cc041487387b60f745f0887317a60d6c5ba843306a60f3c5dd85ab158a140c5a98029144207fc79a86ca90e7265c5ba8bc900b20d5c4394997875a16e45d483db07ba0a8c17d8ac5132e27164e388ab076627124cbcbe103ee2c6c49bc64906c124d617f8f4891af0cf41b048d387be0f741f082f1082e402a2dcc3dd07c216e47be8a98919708d414748ad86ba175a2dcd1b7158a2d4c5ee85fb0be622b41ae8bd30bb616e408788a8915b2d4c5ee85fb0be62f842eb81ff0b6a258243bc3dd07c201d424f82f890eb0c4c1888fa090e72eec1b282c717211cee39485288c930f7c1ee91bc8107020c53344a986123d22041c18121b1016602c864906b62dd41d68b350be60f6c2ff83dd079e16ac04185d317c2160c5a981fb10e9020e4398ba907b60f7c1ee83e117ba121421782fd13ea27cc4f68083153221dc254873b0d9a0a9243bc619132d020e17e842f090a0a4c01387770d9e1b243298f39010612a2439c3dd07c23df417882f3236e2a64241840f002a2f747c58b91052a10bc4398f410eed21d659a83df179215944e9408380be1324041480f813641b2324c05917a62cd41ef83dd10ea1924407887717c214e445683b3144608c449a48ad91ae08c4442480f87be0f744e683b31159192632483df07ba203a43acb3507b60f7c43a89ce90ef07f456248758be60f6c1ef85ff0b1228a411889368107431c30c80831023051480d83ea901f28941d988d88c930f7c1ee83b1077e234202cc059066e0f6c1ef83dd07c219244078a0f143e27d416d8ba91efa2a6403f88d2901f203c1ef83e113da0f7450683af17a619241ee83e107be28341d785f30bfe0d74465858101fe01fc84f8a12901f19240a483e1147617cc1ef83d10bfe0f7404c8875102227cc40780f314ce23041d980ff17a60d741ad83530b022dd416c8bbb13f23fd430a8ae507d60444389807b0cbe034403e82a7005a408a43ac87517a60ebc508487586b62dd44398ba905fe024454c487387ba0f847be91b715320c2c5ee464987c20f6c1ef83dd10ee21b443991c110e901661ed83e1067602c4324805914ce0f741ef89f307c227dc5ba82d900463fd4572802d009e19343678a1117a628861ae82ab08662f82508c3df07ba0f6c50f83bd11a127de1ef83dd07b6287c4f9835b11a20ef45e9464987b60f7c1ee83e10c92283c4fa82db1752) (q (ReplayFast.packedGroup 6 0xf843e74a4987ba3d8c55a8aa5091a056421386491572140c14c86730e561d3c55e856108d214a426f8a48960313dc0e84af7892a1c22398ca670e6127de4fb8f1123352bc6010802d1f812bb632686da958b0f7c1ee856914470d9451147318e622a0a068c07701a2299e1ed83e109ee1a72524c5ab097928d61ee83e100d60be234ec0cb06751a6e0ac842522390346398835f150502ce06a850d0d3901de03b91b701a2025403b887700b22a940598ac10d362abc1ab8ab9157a28d41af8acc946b10942b0850322961ce432b469b83c22b34013830d090e01742128f431e923cc436286cf047e1bc43298a39010e2a9c1dc916506b22ae2059c877154a121c212835b155e009c18580b2894b129423440b39e8616ac05946578b6614a2254cfaf0eed0786149914b1e7e1dda068cac9012b01dc02c80d103c212a404a865711a62efa04ac3df07c2112c22480948caf1a6c215815507ba0f8432b848305e11a6e012842b0cea059439b818d14d603cc59b465785323c2c3398cd10a1a140c11f8b1d14722f92254c1e1090e01dc012805908560f6c1ee83e111a60bcc1788015081e3e2c32b8a3502ca1cdc0c681830952292434d84ab09be0cec7a480b114971b3c329912694930d7c1ad82d314c6452c5374a35890e0f6c1f0867d0cf2194479c9127166a12aa32bc487004a10ac0aa830d0616195c1af835b05a62f645628bb714c6140c14c876fa18a1cda32bc025085605545af82df16d20a5432b867502ca1cdc0c6869a8caf121c785867321fe1434281823f162228e45be44a980ba1cd47858199035a05ec52380f315a5078603b80d110ee2c0402c8657004a10ac0aa83dd07c21dbc57e88d305e60bc457b80150906103c14c8f8b15ea11240f086750cfa19cc366850309522c141af8af08edf0164215887707b60f741f082f1079e120c1ad85ab1e862bc232bc30d06162bf41ad8af083c300942158165031a2bb4012873701e62922068d1b700ed02d684682aa81670f6c1ee83ce80ef03441ed83e100ee07843b780b5060a28d41ad8657155e02cc8d78a4509be1cbe066833a8caf0784242876f00b210941a983df07c2055452581650e6e195c0c1872f148d292e14b86750cfa1b3449a8b6916fa0b7c28186728caf012c0aa81e1060a121402f82970ede016421283ad02ca40340c6869b055646bc36286cf0d92119478986730ca63ce47a182e505ce460c043858f0a4a050413686568167034403b80b501662aba51ac35d01a11a6e52980f3165102d63b781e1156a0d7402c8bb1168e0d4c5ce8503084a16d47a581ff0d3502ce02c80d100ee0784182848500be012c3b78425075a0aa47a186c50d9e1b247858f011e26194c79c82e505ce460c04384ab01fe02d405984e106ba0b64158831b0dce1bbc7bb8697022616d47d28b1b20da27e6225802d031205ba3b7c025004e0d6c55741e183c2009456441e1975a017c1a98bbf00b20d6c1ae81e116f22f945e686cf0d9610a417f85030ac2194c39480870a5614a41368b568e6f10ac39b41e180b20d6c5bc80db88520aaa04acb951fea2b9a03bc0d106b601640f0809500ee10a45574095804e2aba03bc0d103c20d6c557807705fe2ad203bc0d103c21dbc367835b00ee1b1455786cb0e521bc402c865306ba0a4c1a983ad07a22a9c5668ab9146a2ad40ad80d50a1a459402f838f00260d140438085012a036c0a0865f157a198c2b0811303ea14aa46bc49503511dbe0f0835b05562aba0f0c35306ba009402c842b06b607845be82ab0d9e19fc0b2818d031e2cec0798a6e83c3009402c842b00ee078415586cf0cfe299c323c1ff03ee2c2a0f0c02500b210ac0aa807706b617cc2ff8b6316d20b7c588829701aa14340fb8a670cea19f434c86730d9a0784241848d047e2bc43b78ad90306191a461c48d0ce51f3e225844902772a8c7fa8ab080ef01dc1ae835b00b217cc2ff8581155e2b3455a8abd05fe15844c9407780b20d6c03b813b0f9e060c0c780f3148d1f3e1ae835b00b210ac01281650cfa1b342f985ff0c8f16041ef88f707b623ec47f838116da24d45d0413b804a016421581390be617fc10d8e690b0604ec5948b2d15a60bfc0c190de827717cc095818d11da23fc114828f11e101de012842b02aa19240b0835b00f204ec1ef813307ba0f847fa88c300ee235c0c6818f13f22ca45978b2d1656292c14982ff00be00ec7a4801d0d8a1f3c3e386470f9527e62fd81330416276e12b81e491af009421581650cfa1b3446b82ab16c5235e1ee88f907c223d416d88f2918717cc09581b7217a00540bb820b051e44e20abc5612125034606888d702ae276c46183030be617fc2c083db13f2281650283b3118d27e61ee89fe9187235c068815713b60c0c1ab805913f215845da838d07ba230c0878b4c93f30f6c1ee8bcf17860e344fe83df07ba0e044f949db80b22ec44fc89db0ac22e824fcc5f30bfe16024edcba106ae2e741ed83df07ba0b1c5c08365144628a41d789f8926f0f7c1f0844b08922b747fa8b80919f426418c483387fe0fdc8ce4647867e0acc319455f8852063c23642df87be0f842258449040b2b647fa8b5e82af235c06880590be617fc2c0855f16c62df45b685610c8e233c56c815715b204e41ef85ff07ba20cc1b0834d1622087407989db040a) (ReplayFast.packedGroup 6 0x2d47d840c788522a4c55e8bcd16622834014818d17420bf47a486cf0cfe059c0fc8b4c81670ecc4f9403396da000c1588463155e0d645b4836505b22db42f983df0bfe118c0798589165215a40c689388063143434d400d95c2080c56c8429001a00c415586cb0d8e1ca431b82df06a60d645718aeb01662b92018c029154500361018ad90852000c16f8adf06ca003437986f50da61b2c15d80010555003656f846302ae000c1b2820315b210a4158846305b2058c56e82df07b60f84063800d05fa0cec57384df13ee1cac23480d10165003600182b108c6080c16c80c706ca2b64214816315ba28dc14a82df07b60f7c1e883e1054a1b143638f111e2618dc15d82b510660034004803300620c4433982e70a0e164c1c7833b10da27d426f814908d204842b387248407058c56e80030be617fc231835706be2b7c2c080b306ca284a0b1c463141a055e03b8a748277100c1a240b395d61584570403d836e095a001c00307be0f8409d4003807a0ff40c7842b07be0f74001868105420d341ac8357126e2c6c04a81f72255000e2318077040600f41fe80210856055416f829902c62c6c281800315b6055c33986750165055e2418a350b722e02001c1631636140c14c842b02aa00f41fe82df0bf617cc1ef83e11fea081400186730906055c33e86cd0eea02541ad84410bb212fa0abc03d07fa008421580b382ae291a001c46300ee080c01e83fd004210ac33a8a4703fa000c059420582c62c6c281829908c601dc101803d07fa0084215815505be2b9c3b78483090a28d456e41638532058c1af809482c700f41fe80210eea1b3c33f8736812b0f7c1f0820480d3082c11e403d859a058c2078ab1012a080c51a8b81085600f423182d316be03440148b9505fa3d24367867f07f2059201ec163082a104c20782df07be0f842318b1b084e1f3c1fd8ff5059200f456c829300ee080c5518a3502aa00a400e8add055601a436288c3159d1f3e1ef83dd0a061414340834d126d0fee558815515b62c6c21381630822103c16f846307f601dc1018b53146a1a045c082990ce616e6246870915e90fee39583f9084e0b7c51e856108d90fe60c687ce82c716e455883f9126e276c05985b914920fe449b89db0166063421581550c921a0414c85b905be0fec57a8ad116be02541018a0d170212341af8b1b0a0619cc33a8162812b118c04a4ad187f224dc4ed80b3031a10ac3248681053216e401481670cfa19dc366863715a2080c49a8777170246dc5ca4ad187f224dc4ed80b3031a10ac16f8aa587b60f840638a55a2660cea1fdc46300ee031410143f98b722b6c01d81390bfe075c079821902f90b7e225844905be0ff41fc893707f61f3e07980b287f3111c225844905be0ff42dc87cf07f2276c0598a4983f22d0a4edc5b913b50b7e16f818f0f9d0fee1fc81ef0f9d0b7e224844b07e61f3c0108a4916360b7c33e816485bf0fec366877506be0b7a524c7cf089611241fc815783fe055a49bc3df07c224da523c18f02cd276e56d803b22f90fe6225844913b60fe458d49db86be0b7c88787ce926f2c4c7fa8ad08d030f7c1f08adf1fea2e121fec3df07c229547fa8a4687f31484224844b0be617fc231858121fa28f20abcb4307be0f847fa8ad481670f7c1f08b2b1fea2b4a001c3dd1ec6000c04180d10bf604cc059849500d20fe2059c05916360ff402c8b1b02ae109c5518add15b62b445678155052e3e2c0fb848d08222d4c56f80b304822b521fec42707be0f847fa8ab117022c4c57a8155052e141424686710cfe0ff40798a5487fb063c8904157884e0f7c1f081571fea00ec5588b8116262bd452a8155052e1414246818f07f9055e2138aa315ba2b6c5688acf02aa0a5c01e8505091a055c52383fd8ce219fc89040038106034403b805907ba111c1fe83fb07e6112c22487cf1636080c7b1893700062b6c5688f8b0056005401e8157148e008489086750cfa1b343408acf00c618cc06a8adf06ae0aac16f46818bf604cc24a83f984aa06a2001c05907be0f847fa8af708922c4c0fb83dd1ec624dc1fc83f715ea018c5a182410336000c78586750ea9080e1ef83e12371020e03b805907be0f84041844b089246e402c8083089603442248b1b088e1a04101842b0bf604cc12b81e504162b6c56a8f8b03fe00ac01e8157148e058c0108b150cf9080e02c844b08922c6c223842b149201a456d8f8b005600f456a8157148e07fc01081670cfa192c028817181620232041c0590d02034403b80831542276c575818307ba3d8c5d8864917860a64215815501e629bc010802d00a61914780816f02e206b410181e9217e13fc4618b0493b717ec099820b1492276a041c083041607a420484172321292610581e9082e1c22041c68101a201dc02c85f30bfe03cc2c08af102ae020c85f81ad154a2924010802d00a605bc57dcf010c89292652f8a49149d055e0c1818f148d020e1ee8f6300b210ac0aa864901062b7c56e8acf15c20a64281848d02ad020e1ee8f6301e6016421581550c9223fc2b08afb17422ed452f8297091a140c010802d01052bc62158a75152629040c1856115e12a9656a8ae1149307fc87e468181a201dc02c8a73159a1f3c5248495217e06b43848aa30f9e109c0798abd148a15840c4802d08da1a040b747cf87be)))) (q (q (ReplayFast.packedGroup 6 0x35f40c48d129a2b10dc014907a9a1f10cc6c14c439ada06246874c239a2e06246c04c19846608ac4b14c11a0a61dba5ffcd15183230445ff81871809306660c818d02fe308a60ccc191885345669d8191030a062c68a4d3b9b4e34240c48d3a9b4f063c0c08da6a04f10bc2148d809d8310ac21884371d81408e22c81bf02f530660c18c18a043008c7cb500183024002807c6c51e260b9a617cd5b1a1a06246044c17985e060c60b4d8d8a0614b260dcd8d18aa301c0c18c1a9b1b36346a681891a1536360c0818f1b65347e61f8d370302368a682cd1f0312063c6824d1f9a3e06046c65001805a18e6010863902cd3bee77d80f69fcf10bc7bf4fe38c32406a7e6c25d12dd15c62a18570811f006404742898c360a227e3c2ff1f8310dc8704fb1a0d23d3a7d7c61920413e960a5861d07da3d748164ee19fca3b847e34fa18c3613a27ccc29d05360b62359d0b10d66091a758d0b5079d0f4624b831f05e1046e1e8811b0489331e1e585d48e4f0524393486f878221ba3bcccc71d5a1de418683091d611c9e03f83bd204d1ab60ec87270d5a21b27b8c3c702a53a0e09283f08cd709b433549e184da2782595c14b07d921ce30e8b2a816f02dc1f546358c2a150c1c088728c2f18d402942858c2e0a1265dccbb1d060bfc73645718c2e15c204fc09f009118ee010863a9ec710147b14ccd999a115c16c4f63880e13727aac3c1077227f27a6c49705e90196033806502793d0e0ec909a9e8301c409e4f3d85420a6c1b040d981b20872335c58f077203fc33543e78a4e18541f34f35877a0442795c16d21913c8e2f885fd222925fe208841709b925ee4bd897905b625fa335c1130cd63eca12dc25b112609744a74ef784ce1e5a12dc26704b6225a777c219042e03940bd4a7584a629d412a4ee1820a069a762d18f07453a1e1a5837c9ce704b47914d6f891e12e2681c15d02c2085a1f3c3e707d13306227848098cb21b413280fd0d612f9624784ba97c3008431c873697bb229413589b495b33a1c56c8e7297a7006c0474bc984da22625ddce571c720c2c6554bb5a1560c525d4c7d90fb610823e9c7d10fa610822cac0e104723eea081c59502060e4a5c8c34b1f512e1611690e4908f05144234b2b8296099c595456f81c642d21f3c7170e2a1d7c39f856f0bca3eca063c0c707cd2dd603681a6926f24dc83c893896bf163c07f85bf0cd6044a5abd0e30cc5081e353820696a709ac4514b4f8a8a2cd61ea8b34968f18541f640e781ce08725a1c3bf216209b47f14b378be217f42c04b3584e63cf2598cfe707d5031e7bc80c695db00bc87d8aed00a1048e09183a6965f04b410e4b2b877a3f32594c61d1f991d7639f875c963b18641f64b1b9bd632c465382fd195116b62d68722962f31cc632830517f10ab617e82ac962b008439b802f0c7119668ac8674816f196405b4b13889a4692583cedd19fe0bfc7604761828609ac3b046b98e0a1ae2582c0ff212e42ba57bcf2b05cd045e1df90b11ef2045a332c60f0cc92bd6021817c95e3357464782ff1add1d9608482588d07011c0bd4571850a1d942b8416f8d0605ba361c14b0d852b9e4b084a712a51b0e30e90690d852b962b18eee90e721cc1f64adf8ebe1d124bbcadf04d2096c4bb4adf92da098c4c34add996e0bf46594adb95b635541828c8095b70c2c17e8c8495b30bfc6604ad39d8a3b8417f8d0295a346ac7a44acf92022b1643d826b11e129e600a81a694eb01c40d34a738a1a45a2524c3d7216d291e2178f428caf10b432b4a3d85fa46ba332c2630cc928de8748f54946b09f47a6431182920c42509c42b148d27de0128164926b009c49a458b84f2162a4f9c44b2351276e21791629273026c8384937820641423b7c4370edd1cde0108736918700a48b8486d84ca434a419c14320791f3e0a88f728ef716943bd477785261dda3bac2930ee91d6e0ac875a8d871874361476f80523d22340c429055116e621b90ea8b2701742b3c4870331100e21982aa87fb0e5c17b43fb8ab242921fcc44f08a2181a1e8c545040d0c6e1f590ab06350106020813c871f14640f5434d83b20802188c0972172403a16ec61d1ded081604c84c90635054e0a9863107e1080e039839b05ed058e30f858082af0ebc807413b828a044a08ac149219d031e0a2811480673c4433982dd230100361af8003052a0b7c1ee83e108c600cc214807701a20d6400680c715262af45e68bb5162e0554014850d027619cc3628f4905fa3df45d0413b8906121451a8ba0818f0034231835900ee00cc2148003018e29e45478a730a1a03541b2802922a5031e006846306b2000c068803308520a5415882df05b22834063815500520aac36286c70de218dc079813b031a2cbc5968b07166e121488b413b86b20b7c7d8856906ba2cbc5968b0714762cca063c295154e2ae45648ab502b60d9428680d5090a04ea05ac36521e9003623180d100ee00cc0068e690416031c0ab842905be29cc53e8029031a15a405a4157800600cc231807701a20034734820b06b2031c21482df141a055c5548b2f166e2cb40148365090a0bf415586c51e223c4c15d800905ce0e341ae8b3282af000c231803300ee03441ac800d1cd2082c50680c70bfe17cc2c4815715722ad4562838d06ba2b020abc56908520b7c014818d016b) (q (ReplayFast.packedGroup 6 0x2ede2ce8f9a94f305e40bb840f14f1046e131811a974b068c0368f40971b08cc7a74b718996186480d90ca963310dc2158e3c95fb10a468744b7887212dc571c40f080e1202560c415081a1202552c419081612da54cc15f21a52a5e7928ef894c7153c10c4a2188623d6c5c8487784f209ec0f2473d890e12ba241c73d22010b260ac805d0c65035656088771442016416480d516e20f6c1f082d30676298c0588a9917c10b26164843108562f5c27a80588593137c06a8b7109062c6406a8b7105be11ac39587331e2219fc0b287370002298c1648357171a2edc15d8365178d21de06a91d6890703545b882d11441035606a843710ee298c54b84df154a2e9415490e10d92060479c8ae309ea2f5c7a384ab15fa120c3844ba587ba0f847be8ba509e60bf45eb4aa5952e137c43b8a63086e016451082df223e1cda54bc0d507b60f8434e4877886e00a406a82d700b2288416f81650cee18dc55240d581aa298c43b82d7144121de54b91d1152e009421b81650cfa1b3449a8ba50eee476206aca97004a03545ec843520d63f1c5d2887702ca19f436691db05562dc28edc02502ca19d40aa83dd07c20bc44698483176e0a6433982d105be016243bca2110ee475e1688b7090ef21dc57e805d086a00948eb908f061647668db8bd6a11f423c15451d787c228841ed91d69f8f03545ec8435152e00941ed83e100be3f1c51082d116e20bfc15486cf0ca602148ebc0b123ab13ec19d4fc79f8e47465b88b3385a201da06ac0d515330f7c1f0802d005e2a6206aca9723a203545d282ff1665035601283dd07c246dc17888d305e62f5c2078bb700b60054218830b1f160a6406a8b71171a1b6c1688bc700b2474e1b290faa3a34744599c35f16e12c66168805881ab055433f801302ca03540c0818b16322b8c3508b32a3a310dc8708a210302062c5718b3308aa13ec7b5515b887212548ad4a2180b206340c78a20a0d714142818b190c922eda352c441220905be02e86a507ea0fcc0b781988d4b059432c867507ee3c2c0cc469f8856063c39b906b22f1196632c8164823708940ec85910a4e046c34f834c82371a94355811aa1430efc0a290a09ebb432c7ae8288a39f14ec299842097d72fac5fe81f717cd041e083801ca39b01bc17a51cb86a63ea28e4c43f096d471e08485a704a93c5611d8f14a38b15347c351bf853e10fc8df50eba1d61082825c1092095167e2cf85a3084145f6219917ca38706dc22f51c18922124c1d15169a2d245ca8dfc493084146ee1a489eea373009c8af86dd1e9146be1ec83d500c61234174470ba2c61c2c8b851178c4e445a8d5c06b1e5946a61a98bbca30f461c7c8519987ae0f4c8cc51a580d602328afc3d907aa457a8cec3531519466e2c99187835a07428bec2ab200e45ca1a0c503068145ce28183d507ae0d028b8c3d507a616cc1e151698de21bea8b2c6ff0dad458e1ec83d5090a0b82885c3d907ae442a8afc05f05c51c2e789870a820300bc15b40619e1601840cd81010c65015602a8fbaa2b312141735153803e01428a4c6db227f19fc39b46298c523f420dac09b03692ca60a58b28a27309ec2a7860688f301d48c3447388f211cc2105137803202327c7cf8f02d144ce2aa837ea1db14640f346b1886a43b2123c0fd0d62091a28dc51b0a2e181a3aec45502f914463ae8fb28a1f14442878606a02f026c80b5121899a05b43b64fb18c3a052c7d8511d8a961524210502f828e40ba88dc2392085445e2a68580a05f40bc05e50fd88ee43f2865c619219543f623e8596a1eb187c2ea47cf8a9a08ec85182cd0f9d15ae30990cb0e2e1c643af87470ad643ce2f484eaa1d7006417b50e98a62058a872c54d06fd437e22d8606a1b318a41f850d382ba070a84fcfb503850a1e0a38286836b1334837909f0369433e81780baa18b1b343b75037899240da85fc405226d2b7e56f84eaa17b253c8af8960a16f126c17850af892212e2855c47508f6165a852c53902c5427e3768694801b003402c50378c3640dc14150998872103c2488f890901204630c881089cb0b6c264860d094e0ed42c784e50e961ad43768395212f047418c509384be21fa845c31f1e31244e440892304ca244a4f5c6190c1e27aa813c437204d3f9e2518fe69d0f15447434ebf82a23afa827c4cd209d3f8e0118402942700845094b91886227da341c5511721117e22f86829f330f5484548cf87b2233a666cf991999344e7f18b1c87d318541f44a4b94963d22502c187031a344a4ffca0513fd41e66d28e5b030634e21bbc37720153f364bc8fcd113541c615e83fa9b5f3a446d781831a9114be879852ea0db04b41d3470d8e1a1b221cec073073a042a81ed03d18fd407664c8c810306333a69dc1431f41303e6078d3b031e06046e2445988b205e2274c619203a13a27d0cfa1051141a624284871bb118e6215802f0c71414e4bc822712c930966128d3d20a6304a612d06920a605fc6125069988a06046d450538316061468b505198da307c0c18c0c98e7246416e892a9847308c6e38d81030231ca611cc231826060c6124c23831e308a6e1cdc3030235da819cfa1206540960a5814511013e868128fa0a07b350417f8d4498433fe48c74c0f9842303c0c18c709b4f32340c08c9c97f32fa40c18bf89adb32340c48c789a77) (ReplayFast.packedGroup 6 0xe6c039847905e6373c1878329065603d415a433f8616129418683531c1501460308047061612948788b11061a382c1828e0500960144703839706420b6418e82f305e201cc20b837702790146252830b00a2383c186835d1c15014614c833d061612940308e0d084a0c14702850300a2380c888831d1c12373c2b082b91b26112c0c4869b0d090ae654b8ff480a3140c18584a500c23834028802f08920a6400f8425060a0c2c2528e05071611e46e7815900ba121c390866d0da618f419f90fa80a3129418580611c1a00bc22485030532007c2128b0d161e0c1470280d706e242148c0830f1e32373c0ac805d090e1a6c7af866d0c8a06d40d7906f0c7a062437780d30cc2014206bd11921f5018618584a5061a382c1828e0505ae0b2c61a8e091c0600bc030849f00ea3c6423c83fd061e0e2c7038365056e1b5c37a8341094a0c2c16b8c351c120b2c70183051c0a0c347058061093e01d41fe8e071e320c3c0178365056e1b6c33f83291c2e422c21e8d930cde3492030c4a506160c347058353094a0c2c1658e031b9e035c6c9844d00c202c427d82d7186a00bc7048e0706ca0aec07ac6db0d22466a06bc30b094a13ec1658e0305ae30d400f8e09008e43c4588830d1c160c1470280d70d1e1b6437b864b01ea06fc15c838b072e0e64703843d06ca0d0215cc45509f60b2c70182d7186a00bc70482b91eb22bd400a82f305ee0c3c20b8ae3056e43941b2900b1c0d0ae658890f109f603d40df81bd0596380c16b8c35005e0ae42588ded00a6062c69242b9827a01cc1018e1715c63e2453140f588aa3d940bd8015008600fc70b813d0736080c1e88ae3227215fc53140d780c202c427d80cfa0e60742030c48700ba0564252830b0596380c14a82d7186a00bc00f8e09061a382c1828e0501ea19147858f1100c218cc2c990ff035a08fc06b8d9320d611547b280cf056e0fec77783650aa6190c70340d7939e18fc837836d06ca035c37440cf808e0c2c25290f116220c3470583051c0a11542589019019e05ea07ac30b094a0b2c70182d7186a00bc00f804e819f00fc09e839b0215011e18584a51c120c2c25280f50572364c023803b05b211a407a84a506160ae46c9803b008e0b64067830d1c160fbc7018c3521a60cec187802b024a0c147028f0b1e2241cc15b81d31eca0d8c1b2828b0432381c28b8643872e402a234c30b094a0c14702830d1c1603d400a8e170572364c0238e03007630d486980cf07de0cec18f843d003e19d46fa87551a4910f68788b111c1e10f42b98fda85730c2c25280cf061a382c1f783051c0a0ae470182cd05960c7461a8e0d0676109426f8732857305ac07a801506161294067830d1c160fbc0938125060a3814158844d00920b5c7048e0d084a0ae4788872b234e37b414582ed06520752176c33b05e6137c1cb84691c0d0ae631f89cf06ca0c3c8ae8e0681eb129418582ed186a0b3470180f51b2600d416b8e0d0892109470480cf0d160c3c19482b90db63c44321872b234e37b414581d3035a34940c18b128d17129418580f51b260bb461a82d71c1a0b347018e09019e0c3470583ef0676137c8708469884a0d9431f8f110e56432c8a240f5894a0c2c06790f116220c3470583051c0a03d485b817b065213f42078fc907320bc207ac4a506160bb461a82cd1c060b5c7068449084a3824067830d1c160fbc839868f0d161b6431b9101061e0cec26f84690ad203d46f6510188920ad41b290e186a6381a85bd0e102ed420614581d485db129418583051c0a033c1868e0b07de420419d831d1c0600bc187801f05da273c36d86430c9a42dc06791011bda0a2c0e95101830a014a85bc1ad1626111e0c08d2485db129418583051c0a033c1868e0b07de420419d831d1c0600bc1878d9305da05dc0be9073088e1a3c36c82b885db129418583051c0a033c1868e0b07de420419d831d1c06364c0178125216e0bb4870c12502f6074c22e828b04310bb60ae84a506160c14702831d1c0600bc18f830f053e43c458890730d1e1b648c082b71c1a00741768e0906ca381c80584090a36145c7ed857f043142de252830b060a3814067830d1c160fbc19d831d1c060c3c1b18f2f056e0a2c36d81d30d2241ca840c04b061612948788b11061a382c1828e0509be13ec278832909fa383421290d31c061ccc6c98ff51eb215647928607072e42da399c44b031211ac8408732a1a7129427d804b05620b62865c1831a49421636d90818cfe1cdc692506b860a0c2c2528e05061e06d478c906aa0e7129418581ad036e41ae2c98dcea0330c1418584a51c0a005403a817b1b9e387e0d685929c2f126c1cc82f69c2301d424f81a6864301bc19082f28cdf06045c846418c8219ba252c2d11c220c341af835b1c42387c70d842d00220d5c70b401186ca112414a85610a064064008800b05761b5c78886d30e521cac39084a50a51384618682c706b63842822c5030d6140662818449085a0d942b083450de61bc431b874f23193f1e1698c38887b10ec21e8e0e9e83153c88d4f059e0a45622e2c26d0a4e1712582c3b916093c563158f14962b063c58a470987be41ca08cc60d229902fe0db91890e1102e605c8119017d343e30880ff077242025ecc09920892f1e1d782db178d2f5e04c901904092f1e1f590850729))) (q (q (ReplayFast.packedGroup 6 0x1bc439482e722b20fd41ff84890916034c7f485291d1a206c29c881c81a705141eb83ad06ca0d9c1a38b4101a6044c331835d0e4639fc307852886230a6c14e82a106210da614d829d053e0a84418904b0796202440b883b04ca1b9c32f82ff062339ac1b28e6681471c1431e87cb0c7a0e2c07f87d306220eb43c580a31f72099c3f785170fc1028e1d683690fd2099c41687ef1002028c3c14801853a0a7c19285fd21aa087c16e47e9875a3ee232fc29d054232d41b28cb886d3025c30e826f028a03fc1ea83ad0fd2099c1b4865f0e26033a1b4c29b053a0a841b4836d10651fa683f82868f1718740a283ad10460cac28b878b0fd2206c03f905c862305141d685d10f7e0c4478a87e910460cac0a78275107a025c4008fc5079d200610f823514922002188c5d10fca207c19587870652204c415807f062120f678a878a905b09ac13387f88fa718f41d683910e0b1074205841908261f4a373c29d053e0a8473b83651d010e4607f81450722206c78a87bf0c3a1fb41338b308723051407f83910f7e1b9c78a809b10590e4616d814501fe18741f587130e061c1437283908e0b18740a28b3104ce20f2373c5d10f7e3c543f44391872a0e442f383650629026e16d82751272133404d86e7119e1c141b48390952f050c07f81129423163c30885be939f017c17f8025086e12347a4913b0d8924d614e82a11c320d9470948419c2a329417f8e0e907b18f43f848339d460a74150916d1ac51f7e1d687a1102a20740a180ff20fe20ca3ebc1330c0d1f1e014843705f645bc51d47c389ee07523dbc437126919be0fc8a10811b1f0c046829b053e03bc0798bd30f021f1c3378fc50f7e3bdc3db44bf8ba612fa3e3c29b053e32ea3c0ccf90f023aac1828cca8f673f4c314853e8f030bf43c0416f804a05ba3c0c30b19c51cce0c781891a211b6621b81648957132c26483e58fc6145c40640bb885e12ac79f82a8811b0a7414d82d908c613ec3eb841d0816006c20c829b08260a7c25d87c307ca145c2e887c70c361324275874b0e36196c3768b2b0fa60cd4046878119f2051c04c80bb060a40ea1f2c7c30816106425d87d7083a0a6c209829f0f66132c36c833501961f4c3bc8619075a0f9236cc7b30f86102c20c84bb0fae107400d829b08260a7c04687810ef233e45b886d90fa60f343ef4725871a4422031c063091a403a390c5f70bad1bde1d789368ddf052405d439386ce0e4a374c1490af342e41f5436f8e4a0d9c1b78579072519be27b8aa487630ec433787a68ba317440e287be8db3129c3e145d18ba21e5a34dc14f046a3f12322c1c7067517463df85d10f02191403f87c28c8b145c3e380990fbe05040e387d7099204643e145d18f7e1744322468b9ada063c6d345d1838e0f342e843e5a0360f92342c6851072186441e46858c26185441b46458f7e006c04486448cdf20ec1d988348cdb196c05e41f19afe34a40f88d388cc30a7c1509196818f01fc0a0829d053e0a841de872719ca33b466c80c70c2a183c16d8365108220d4417854d21811916322840b0832071c25d464585360a7c3bc87c28c87412485843b187620ee41df883087631e941d887a28c7b0a7415085df81c60dea2e0c2650b81174628b833a8a6f188c75f45318a723cf228bc4db053a0a7c05683248a2703cc2c344e985360a7c7568816894b02b42ef421783fe349a072c2370a9e09ec10c8217027203948118606893f11fc88b4469894e13a222dcadb15e1113617f8e84887b17442e5860687fb0c748c743ef846a3f7a1e8c14507662cc21ccc48f0922181a1bbc43722490dc6203912e868717f42f8858886833b048138d5d084a356a19fc5310a6e1082177cae51dd90bb613e80a500e604f2175c62522f5068e0d381a3093a095215dc45b0a9a0b120cdc513237d003e120800f03350ad621b912a81eb174c88240ed8ba64722073c0e30a9a0df2067c14507660faa030cf570edd01460a48b46808f038457a40398ab2039a005c30b094a0c1470280611c1a014461a82cd1c12380c224833f1c0e0d94175803905760ad4005830f05e20e2c02386f90685011e252830b00a230d41668e0300c238342248e09067e381c1b28039056a03b4348906a8073129418580ed1b2603d402390f116220c1470280cf00de04f40288c3500721b6c348907301c205da076c0f5008e0c2c25290f116220c1470280cf00de04f40288c35059a380c704833f1c0e0d9407640cf85d612941858051186a0b347018e09067e381c1b280611c1a11241828e0505ea0c3c15a86db0cfe033c6c98d2503062e42067c4a50616014461a82cd1c06018470684491c120cfc7038365060a381417582f5061e0ad436d869106560ca406742eb894a0c2c0288c351c12018470682cd1c060cfc703836508920c14702840f093e373c1a0838b05d6364c82081ad0b261a3c36c86f70576002c1a142eb860a0c2c2528e0506820bbc1758051186a38240308e0d059a380c1868e0b019a0f1c1764341860a0c2c2528e05081e43c40238051186a2c4407a82cd1c06382419f8e0706ca0c8409e83411b2603b631f8f0f01d90d060708fca81db0c2c2528051186a018470682cd1c0611247048425234e03b46f640f5894a0c2c0288c351c12018470682cd1c060cfc703836508920c3470583051c0a) (ReplayFast.packedGroup 6 0x438c2a083470f7a18c47e890a3075a1e4c13887c8868f097c143432f894e1f72189c0ad09b62a62138c0fd04e205041ec85910c1a17043b8876b0dda0484391837304090c460c18cbe85cf103420d919085673a6c6a581f71bf50a9e1de8fb8854318bc14742078212081a14fc4d703850a7600b85390bee43f40b1420182961324100429b836e073a142c61114fe0a0a137c2691191096600b85a10b4a11ca122c14502860504435420782c2057c2d38258816f05141de807f016d080630d902a827708ec0ea41178c4e4452086c5f90bb103e60a78fc481bb392465640d38bee1762051cad319d63acc1828cd2813705247e78050811b1bb435a82db212e40e200dc2651fd5005e046863d0146006c14d82a1002e026c31487a506c2037429087f5107609b4069883701f20ec4418858f021a19a43b88a110b861efc25181cb011213a2086c0ff152e044c3df814103961e2207cc0170146026c31480dd10761e943fa826d05420a6c1b08521083a0a7c825880903d63fc43ff81d910da1abc351834d04461eb2069c0170146026c31480dd10761fd413787a50f960f5c20e829f05420a7430680d320960e8c40481eb0b1a3fc43ff85470d59034e00b80a3013618a406e883b0c1a0a743d287f504da0a8414d83610a4209bc3e583d7076220c407f858f1f561dc43b586b507261c8a04dc01701360b9c3fa409b8f96034c2a1801701461074205829b05420d8417385210a7e1e943d68661046203e42e887e7013620dc342829d08ce2b7c2b6409b883a102c29f80170146198441880170f4a0cdc3c4814101fe1f2c194881710420edc04d40f9906208c40a18267050a1afc3348a97076e205a069c01705ce20e200bc7cb083a102c20c84130702005c5d440c784463caa00bc0a3083a0a6c14f82a1018e0d8406e878f0a421e6c3d3810d01a617443df8799002e08ec7a0879d03d2088c0b68da51b1e367c6d08d9d0f8e3422069c29f0542052c5c2822d0d763bfc35187a30402412c0eb879f1fe207643ce40c7818e0acc78a87bf04ce03743fc40c781a6028c150829b06c2148407c83b301fe04ec7bb871501ba051400d8f95107e0cdc3c6832901162074063882481f30ecc0a2860f16bd0376051853081a703e406e861d01a503e60518f3c81bb14e429087cb01460a7c1508117209642741d18311147203e42c683bf1fe21fe4405880303b203742a387af048a088c10386ae822f05143e588350fe6045c5a1807909460a9c40a43118a420a7c150904b213a0e8c51c80f90b1a3fc409d86630cd21aac3b885bf0ff2202c854880285cf0a84051829b06c2107420587b2852309ac68740a397a6028c14882a70816106425d8291014613dc15342b384d6034a137c26f04ea17443f3429d8992132c41085170fcd028e159829106c6028c1d688170702206c173853907961e8440a829d08c611fc40c84ab218e1e14195839110190a7614d829d0a260b62173c1d71fe21fec1e7829f0542412c40281d90fd90ace1488333079a2a941538311079a0a441998aa5054e207419a8785103212ac30683c7102a163c15983d7075a1e840a080ff1f320dba159c099012e0f92153c29b053a0a8415382e705660c141978cc8854f0a741508313054e0bfc678836519b90cbe1b28cc485670a6c14e829f05420aca173c30b05fa0b9a189c29b053a0a8475b83651d490c4613782750ba21f8a173c29d053e0a8466a836519c10b8e17f8e888147028c3cb42a7853a0a7c1508ed306ca3b22086cf150f7e09a43cd40a3821a028c14882a705c610741e683c7103a0d743ef87ed0f7e149c7ce8935046a07a2086c2e305220b9c08687ed00fe0cd43c142e784ce09b42e88335064e0f3440e83ad079a0f1c3f5878d104a20d40a080ff01350b8e051829107021c12153c6e70cbe0bfc18842918c7a1f2a051c63d053e028c14883cd078e204c4178827054e0b8c40f82db0ee632dc415807f06721e1a171c517065e0cb43f2878720c220aa153c26d0fe10a4614880a3079a0a9c3df8f150fb50a9e1358267103a043419a807f0f190a4605186e70cbe0c4417f881b078e0f343ef80d39e2a1efa051c63d075a0a7c15080a301a620a4413814520960f2c4038c65105d034e051829d05420da4069865f021a0a441b28c8303fe0d7466f4291990e07fc1ae8cf2821b0a6c150810d06ca321c8b68cc8821b0a6c14e8cc522da320a069c29b053a0a7c15080d3021a0a44153916d05673aa41b28ea0854f0a7414f82a11ac20d946b34291853e0a8414883651ace07fc1ae8ed485230a7414f8d6103fe0d74765410d821a0d741b2829b053a0a446a98ea703fe0094822429180be107414e802705fe0a9c36286cf0d963c4c33f872905ce0fd41ff8291126a3594886866f04ce39140f482350f7d0a467cb826d0a51043614d829d05420d740868ecd1ac63a8c0ff916c821b017c086814507ae0a841b5836d0522183c13682b3004e0bfc8b682a71ae61b147cb8f1313a50ace02f829b0542355c5b28eb9004a16bc3aa86b10cea0ffc789887505d10a4614d82a10522355c75c81ff004a10d429787548523017c1eb82910542009c17f82a70d8a1b2c789872905ce0b8c1fa83ff08020acc18985290c662f0432040d3828a0eb414e82a10dce017c188802705fe0a9c36286cb1e26)) (q (ReplayFast.packedGroup 6 0x16416f846b0e563c448e983571739003627b84fb00b20bec1808b7905a629ac006818f15910036180852d05f62de41638b9505a629ac5e6801909f6137c1d686050c0617ec2f985ff0066118400685d50a7e0d5c5df403380b22b2416f803309fe0abc1884033852e0554215846b00661caa2a1cb89058e2db2296c4f70a5914fe1ed83df07ba0e341b28a250776287a298c5030a0a2da43248b108a5b180c2fd8513094214b428b452f860e0c045b1452d866e3c8228bc517153a0c0c5d64517861a0c045454513881e0f741f088d31efa0bcc28980151f16145c296830d150e2a84547842d05a201640088a928a5b144c5998a9c8a2f0d7c289c51316f20c345414513860e0c2454e44e9818e413c37686a8843b07ac10e44ab87762ca2055c2770c5e146a007c505085a16d4243852d0e9e3c2c34c800e814f029c055801c80c70bf4031876e89171b2c36387290c6e3c1a244c1090b4e46c412a8e111cb2412a239c4a71f4110761dc841c808b0d241bd4041808a0102238c47d08ee0c42237c07f1ed111a63068527045e16f482a91b488433a141808e96801b05ac7e484550019107e1a490b5079639ca20ec0ff1ffa1ae43b0441b82923f6220cc37907f615440f4408d876a13240464415878e0fc409290b488270eec23443f388e20fcc237433f88ae437a00bc017067d103600b91ce8817005c2cf4107802e041a200c01722390fd600b90aa87df005c77d43e5802e437204ec01701390f3600b8cfc8793005c799438b802e3fea1b5c0171fc10d9e00b87668673005c7c64331802e165a189c0171df9007600b801c8623005c2104285876a1324253860d0b1e02343b885ba84ff16cc2564275a2961ce432b4271860a0c2c6dc42439a0a305c600420788fe15348d641cf992a060c657413182621f5a072c62b01c9073617f91b88397166c66341b382963d720d8c0290db106be0128754824310dc57e405581be015207ec54921d1036630e89ea816f005c0d681c91fe5023e0c78be08073063c31c4019803214dc1034019803205840af82071fca0f3200cc7d10f2605140b0815f040e3f943dd80fd016e00640b0815f040e3f943dd8d23048607240ae8d0b035e06c401c87b9011e0f943de408f87a6072413a816102ba187481686bf0d6e048406c872280730a140e44019802e1f443c98145083e103420d815d082a006401c81b3039607346d881cf011e1f0425d90eb192e36d41828dac839f0f2c10341cd8faa1ea4103815d082a0eb41d987cd0b363e6c3888fa706261f620d9c7930f7a0a9c3e04039839207340b0815d00721f240d983e5079106ce0e587bd0f5205fc0c183ef0fb20e042b84019803207240d981cd850a1ee20d9c1c9035a0f940e64019803202243bf879302ba325c03f87c0816f073c0e4827103961e4c3e887a90efe025c13f83110d2a06cc2f180b70f810c463d481cb0efe09fc0e480970f260514336427f82c2057c1038fe5079a0e2a138c7a9039e05840af82071fca07240ae83cd1b1209fc0b687b8839f05840af82071fca07240d687bd0fa207340e7836b0c3a09c435b8f7b08010a0635f828084bf0c4463f42078672081c1b381c9035a1ef43ee87a90f761f44308825f205a1adc7bd83c9039a0fd480b833087eb3dec0e483f50803203c198c3310f890fd60b0815d039205b43dc87d107a606c487185410507038410e40d98a820362138c16102ba0a0c816821f04e21eaa19cc367039206b41e4833903990fbe0e4815d02da3d043dc43c9839206b40e742078fba1e4c1b3820704d61ef2128c50d228e29ca103c1c904a2081c142c16d0f51081e0ae8d0b02c236440af8d8904a61634103823f06ce1ef43d487cd0f26089c1dc81431a1e0a1482b802503ee10d47c790fe86cf05840af87a90792094c2f68366879307241f787a902da05840ae87bb07921ed40ec8d9084a309443dc43ef87ca1ee213fc40d02ba10540af8d891a3a060c0bf8de704fe3752128c16102ba057c12982510bee2cba1f2c16102ba0fba1c5c15d02be36240c08d1c86cf072420f8161081a05743ee814f1e2a0a3c3ec853f0f6a08d429387b902da36646db81f31a310d5627d81d08627119c6d9427f846e1202138c2271fbe1ff20e4c2710fa21ec413f81c506ce1ea43d8827f01422a6426181c5019603340e487d50f7a18640a5902d1f7240cc35e874709d6118c1c58354830b0614688427f84e21ec4189864504fd0f363da87bb04c21e4a1e4c7b50fba098c3dd427f8f620d9c13f439181c6439213fc27f07221ef21d8c5390b0d0e4e30c84c9202643321c8c7b1062609c4322427f84fe075481686bf0cb63ee40a587b102ba057c26a84f709f6070c04991370efe02f43d4804b02ba1a2c611838b861a1f021b9c099205d0dbe6d48e61030634f21b6cda3030639521b3c3670f7a0dae3c9825d0f750a260a3828886d3421c3b1436782c2057c1288253025e17e454c42718f621f04199827086ab05741a6c68b17f22f9a1a3c4c91a750cbe64a8c7d03022fb2138c33508360c4c00c82f5081a44dc25d82710faa0cbc3bf8793062601fc0a087c50f9a132404c82db21110cbe31183c90b361de41d183550ba909c63ea832f06261dfc3e287dd01320f64264860d203e1d2c3a0874d0dda1b04102903b05620b6c3e682070f76) (ReplayFast.packedGroup 6 0x180c2b18e9f0aca3a422b1c5630ad23a52301ce311c5e158471545ff8bb217dc23083308bf704f425c45f38c3e175a2e8c9210702246a2e1c4df228912fe21f84be8193112406445499fc615842a486c6827b100409e45c18b9a106a245c441097510a62b0848b1fc503262148ad081830324060803c8b7f16fc6478425191916fe215843119fd16f608383a68817102c1d145afa1ae448a2cfd1650705165e37f8382801b10340064591890a2bda2c5c07300de0f722b9c33903d10be61d0849b05f10e7e1cf81308357093c0d545718b36042a12cc27904b201621d4cf6d075246f22afc1050039152631b83f28a8709ec070803c8a7f0534050803c8a630194045452d816e070a295c1b71c2100fe021803f0079147e28f91768a370bec392451980e200f2289c59104ca4282287c2f505e6126c1d340ab88720d9c8574003800602aa020c00300810cfe001833e88eb000c87642ed80060bb21ccc003073110f6001843c8887000c5d2438f80060e3a032c00300c910d6001851a8837000c28743f9800642621efc00322710f760018f2887b7000c1fc43d18006162a19cc0030a310b7e0018fc8856b000c51b425180063e2209ec003067104ae001857281ab000c79d409580063c7a03bc0031e3901660018606807b000c09e40398006146c805400d88021612001c00300720b5c01c8077132e2a4a001c12b0006265c01c4003800602541b2800d01aa01dc1a98a8e800704ac01c82cd00b2000c5588251007a060c15a409580720f741e8809505ae0f6c1ef85f30bfe016416f8a0d0ae21604514856100ee2a8216fc00d01aa0d7402c85f307b60f7c2ff8581176215845144095812a0f741e8803905ae00e402c807701e6106c2b482de88372cb45068a7c85bf00f44af4095807217cc2ff82df01290f8601d903e85bf0f741e8803d07be0f844df8237121a26ec0da89b9038e07144e882df10d106d60b681b487c3087c00682dc87bb00f41ef83e113950f461e8803d07be270a1e8c03d07be0f7416d89cc84a3165c5b6803905ae094402c42df8072012c00682de84a315c45be84270ac214c401e852b0ea218dc12884df00720f6c1f0872e85bf026420d412b85ae00e204ac2d70b1100e6095809514be2af41ed83e100720f4416f91d500b10b7e21b803d07b60f8416f818f142619dc31b8a5487a300f41ed83e116da150c16880590676063c509842b09be0b3e33b8637228900e652f8abd007a02c41678b6d0a860b4401c8058859f0cdc0588a5f157a008401e83df07c20a8c21b900115c23fd416c84551ed62f3c0658a93059e19f436690c2859f06bc5a64095812a291401e859722da294a04ac095007a003406a835d06b6144c56641fb81fe0f4204ac03d025602541ed895f0ac20164290800d01aa17ec2f983dd03f6151c21c840f08ea12ea0b3c409090102562ae803d001a0354167857d08860084168852d086a14fc298852b0eae1d64380867f02ce060404a835319d22da229fc03d22d914b601e8513a2da2df2221c03d159a14b48108597155d0b3e2f985ff0ae2160209cc38112bd04ae09c812b01ed07ee2eb83ce8267008486184430a7d020e1858fc0807b15c40418acd0abe2f3c2a48b210b5e07ec00680d506b62df4014859f007a29bc1678b9921861b14788852f0a262baa01ec083159a157c2a48b2103f617ec0998181007a2baa2afc1fb001a035402c835b01e62df4537818f06ed020e0fd80f30105144e01d91a28107020c00680d50a260d6c59f45138106144c5278fe30d9e19345558549161607ec2fd81330a7e00f456a453f804200b40c080528a272aac0fd800d01aa016416f835b01e62d3459f8a4f0ac23f8c846855e810716bc28181fb0a9207fc5538597155e10cc2898059157a03cc2b08a4501063f8c56486cb0b6a1cea289c1ff0b2e2abc2a48aa703f616f43628f110a7e2a8c22a820b1f96144a2dec1fb1fc603cc52245bb804e0aaa29fc1ff157a16bc28982cf0a5e2ac2289c1ff148a16bc2cb8aaf0a922a9c0fd85fb0266144c7f186c51e2214fc551803d84163d9401e81e48b5f16bc55c8bc303fe2d2a2d7c00d06a603520fdc1fb0ae22cec59181ff155115262a481f503e615c4566454983ae15222cbc00d06b603522a4c5710a922aaa0fdc5710b2e15c456681fb1555167e00680d506b60ddc5be459783fa07e45ad4571801a0d7406a45519fee05f22a4c64716b607cc590425185be462a120c24104a1151e27a8fa68a7f14bc1658ab08a5f0d9431f452d8a06141455c8649154d145e06581d08a272d3455e81ff179d003600683db131e144c00683dd1edd144e006889a81a30ecc1df8a008067105c20484ba801b00cc289800d0a5900ce17d8301060600345bc8a671505003616885130a2e0c0c01987310066144c28b8303001a0b1c5338a86801b00cc2898517060600341698a671481003601980d10066144c28b830300b200342f983db0bfe0f841ab8581067602c4297853f031e00845768a6706ca2a3a29fc3df07ba2b3455c8561071a288a297ca67152500ce019851387ba0f848db851305e114b62978b63175a0c245338a8a8a2f00cc5338077151500ce00683db07c21a7428b400d87ba0f8426f852d05e2003427d805909ee2eb42978425058e0b4c5d08b8114b200cc0c78ab48067))))) (q (q (q (ReplayFast.packedGroup 6 0x75487780a108fa118c3ff8c2501960cac1009053065e3c643f087f908e311c4299864c865f116c0bf818b04e22fa2100c74d06560cbc1858991131225e4100898e88f743bc07090431f7603dc2fe81d5024e11ec0d085528fe304cc40980e309f607543f687550fe21eba409c1331f761f6a0d0c1a1003904ce0a78f4501ee037c099868b0eba0612099cf15026504d623b847d01be04d4006801d09ae06860d081c28267053c07b80df1eea3d1409c813317fe3d643b4835f03d9203e657818f18f904ce1688f75029e3d1409c880d01ee037c3ae8019003a13ec25c8c2500b61d348b3832f06161ddc01386c50d9e3c2c3298085016207440d682cb0b261ed468d8d87026630a23dac0750f692036118822312d512e657184391f8a12e2405cfc52009202647d8fb111e102b626d84a5015a427a403c2c707f5201631c87f890073ee44bc480187b60c420c2c1851a3d1ffe8c98be503851fd626d87fe8fdf1fd4311473b866e0242345c73b0d1606343f747ff815a070a311c62305b11ff616c832905891fee0db8a78867f016419f855a809f008c02747e1a1de1f840ea410b8492042a3fcc1d521de030c0e147f585b23cbc77c45978d9615842cb47f39cc231140c78d3c8fe3309416880cb0e9a0c2c19747ef831631b23f6cae30cc11fae102809920bd1fa62fc85d68fcf129c4794739838a23a4265841311e5061639c81848fcb0b744a847e3980a311c0fb857318611f86050829e8fbf3c9477c837906f6117457a47dd8c561f720c2c18518191f7631381d48fb713ec0ea47d9a1ae39648e347d784c209b44f147d38fa6094a3eac335066607523e9c19d003916862d0825284df041c3c4426b84de26f4455826b13911f463e681ff03e6383a3e6cd5f03ea3492137c26f13d209b445d426f84ce09ba101c49304051f1e202900281bb392406e87c705f632a23e5c57b05e1125e24b849b04a22b8a3b3c6250ecd15ee24b857a8f933dac31285c707b51c767a6871c8c730f7c31c4581897a187c1cc85808f8f392465347c59926002c6cb47c19b7a09c464c47bf8c3e176238ec71d00b1168e7a682f505e6168c2ba47bd87f219823ddc2492286079a2abc55720811ee62fb85ed0b01059e20881668f6b129419d46478c3e191a1ccc43f0b9a0e6425d46118c220dca380c7010f6a35641818c808f6b0bec17f8c8a8e0332146aa83091ad514fe4ca898f12a6226c332896e84b3189c12c421d81c20872007c1f5001d02ee18580ba81a30ef4068451d84fa14fa25ac51d0e0112ce25a84b300320c423d9c023211d02ee24380ba8023109c00845c58c263b5a247c60b0b89091e132824687f3123c1fc47b1931e3ec44bc47738ee626123d7c993131e0e044c547ad80da01c41ee463d8c7a24aa3d5c1ff03ea34a2189c9e9077e22ea10cc2191a060c4a3d4c7a90f5608bc3bf892c8f57246411889e68f5324243bf89bc82f700540bd463b9c8630fc017863a8f4f0e5c8de463b9cae30fc69b84310c751e9649586c3123118f631e892e8b07189c2c1425d8f4a244c135825d122d1e96447909311011e8e64483051ad10dae29e836a8f371e6c62947a19dce35d47678b1518d51e7e4638a0b0cca27723cec79d17e60bf45fd479d86160bfc633479b9d2e352c34f8e788e130eec1de88be871712d4310838b06621c223ccc2d3187d1dae4b0876b12a11e5e4bb90bc808f1d8c5e48986807f011c0a6803f0a7e05ea3b2c76513011e3e04f801c8f1b0b744bd46478802191c2e380588f1708c43bf89848f1301cc17947879a9216e4736478582da25323c1c01901f91dfe116823312bd1dce453826b136d03f607e8539214a17dc2a5838b0cc51dae13588928ecf166c02c476596a626c2399d0510e66370a3b1c26904ce22a23b0c7610ec635340c58c548ec706340c88c068ec338bc697818f18751c963928d2f1a16061c6a647258e4a06340bf8db28eaf263c7d289788eab30644c2822712d51d367c08c3c8e7734dc72a818f187d1ce60c5817f183d0b7e87882de8273256c09c89568e63103c20b855b01a91aa64c7894b11f6259c4cd86a9134d1cbe31384ef0aee0962267c4d1099d1c966cd81831c5d1c566a58c53031e3a5a382c3af077a221a35bc3bb0d6d1c0612681e68def15cc12946e7879e0d8236ccc410d8f396c0c78d388d7324ec1db88888d6f0f0444446b592122414485891112061bdc48742bf8622155415f46b39b3a34c40c18e3c8d63061c0c68d0c839f073c63e40178032005c2eb46af84a6042a356cc431815097e12f8c968d570b0400e46a985b606d234ac6950d331a6456e46a392823e94491469d92563e9448c4699860a348234acdb518ae062474e468b9aee06446064685877a0b72336c4510ab5198e31085d68b4b154c82345a18b4a16842384661887212ea32fc433086e3f9c6c2464d8bfa17c42c2464988a644ca230c27900b203542304647880216022d3c5a70ec9191621f83710971133e267840d1e45190601f81768c7f143c3bc463d91061acc48a463985be05f2318c21300b1106672c841888c3168418842bf857e1182029cafb00a5188e1948ff48c37169418842ef9db60bba303ccb119520c0465645538aae154c18844d9835a072426c84d7081a2cda2bdc49b00b115d62ba857b00b1181624a83108c07) (q (ReplayFast.packedGroup 6 0x35346a485611aa102166508533004e328429981210d9e194c04291270755180e131887e82ef05dc7b28ff68bb340f4650853305fe0b8c0fb8df6885336ac0c08c4887df1f341f781f51a5610a460145bb8702249a086c5f1021916c638286b881a717bc0694283850608f22d4cc2121f1165660d851908c115e670a82ff19490b8e1718cc28ae301fc1a64447986a111c6c94563983a060c62e454b830230b21f7c3ef192109ce3c382731cd90cc619885d88a6735046fa81f71ce914660f981ff1872063c712450f8e2a352c1bb8e6e89cf352c2dc8e6e86cf1efc1b3816289bb039c792823c89af119c27344b98fea0cea238d12908e111ee6af8c61030236fa159cff702ed0a8615082b288e305e432084b505bd118660a8d8303123462227cc1503ea300a08cc4c90231104e20981e712fe11d2209c6f712fe07a2090c1210b75103e2b08c8c880b0dfc02285f70d5d0fbe17f8d708757017c6f1432f91c2098c45a42a18f5635fc0f98e20842f0a8419781f5042d0cbe70e81f31af50a8674a8df903ee3522139d16d19120c246ba425785fe0c2c76e41a5865e069212ac17905be16741154247880a103c20881eb0b4908ae878817902ee190416f80150ae105d6016844b02e9081e440807f10a10806430807f114507ee87784f10385069647888ff045e23aa036c041007a01b400e41a180da14620cec207101a257c115894c807f092c01f4135890e04d2057c0af033a0c241858e5c833b32c41838cac832b38f461e818f1a6105d67df846a827f14d429e8310827b21445948854826f24ac48c888312520ecc16e40af9c7e38ec1868ca680df01bc057413588623d6c0b440fd92122454441892f0cca24aa06cc34906ea1f2a054c8fd0fce240202ac5d30979006e00d8f9d0fa900fe24e85a8803703f402a8337003602a401f8587087e3eb41a180d90252006409a86470c3e1254402403f807e23fc06c88f1015221ec4758267045e180c697835f06ee38a207ec0d901fa0752099cccd026504d607e84bd003503f627b801a81b3006c06f814f1f8a12f200dc0a900360d0c09b81350b0e165473480551f5a03f4094803f1f46095406c87f90c72187c12e88fb10f623c4826890081b302a400d85870a7204dc054801b026a3e8c7d6858706b2165473482551f6a0eac07e803f04ba23ec43d88f901b207ea09bc0fd03aa04d678a801a82670cfc16c401b81fa04d409e81331f46053c14785ed04ae3f1409a803f0656213c47d887b120223bc0a483bf00363de48584135826603f401f813501fa00fc7d1814f1e8a0a3c7e286090bda095c47d88ff11fa23d443d88ed120223bc1e984c9028a15141df8b57003504ce07e8133026e04f619581d4826f053c7e281330032065407e803f0656074447d887b1202213c0a483bf048e23bc0ce83ee826703f401f8133026b07547dd80e1026904ce0ca80fd007e3e8c0a78f451eea0a3c7e286090bda23ec47f88fd11ea21ec47688f712020f4c264814504e615141c083bf048e42c47d7881111de1c5c38982550d4e1c8c0eb8e690b62158c84d40fd865204dc07e80a9235a15342a583430b0e00640998175027a070c00a90ef029e0fba07ec137032a02a42c391ad0a9a152c39d803f1f4604f400a858706b20d0c3138fad07be39a412a835f003203f41ae863f0c7904f61af87fc826f037c19b8133007e3e8c09b8543027e23ec47f884f11ea21ec479861501320ef403f8578826f00fc09ac8fb11fe23c443d88ed11e608a434240df829e0a82054c0df0152165402a875d026a13ec23b8019026e43bc10087f8826f3c5405440df826a13ec0548133003207540e8814f1e8a03dc06f875d053e11c40e14135815204a423b847d007e04cc27d813500aa0cac78a90ef037616543fd88fb204a057c09b813d11fa23d448088f30992104a09bc15f034104d627d81d5029e03dc05481d1036e18ac0af8134825304a409b80f68153118c01f84fb015207547dd80e101c623ec47f88f111da23dc0a582290c6902a627d8ae30152113c23081c50349081e47f820711d9118627d80a903a2061626d833a815306147a2814f01ee037c3ae84fb097204cc7ba803f0386074405882cb015223fc476863b040f089447540a982ce053c40581e903da02a20d2c32b09b906160a784fb02ce3d145718fa3030a07140d2828f0bda07a412a418589f6053c07b80df03a20b2c56087b5003904ce0938fee815324344af8381122100fe099803f0152161c5ff817503aa165402a835f1eb105d62c3820706be188a054c0a9007e05d402a8fbb01c2038c7ac868b06be1da40f6813882eb04cc0ea84f7026643bc054818502ea00fc34581d5037e43c404884fd08c20b1c1fd87af06b604e43c587f308f61032230c15d0c461fbc2ac8f2508c20d64222446188c20e3a0c2c13303aa00fc0548ef909fa13dc19482d90d1602443aa87f3081a06147f6835b0f5e11ee18686d8830b00fc09980a921de1d5477c82d9037e43c40be8015030910364078bec830b1fcc1af868b1f460d6c1ab85df0a1e04e43d787e30c0e0c3436340a997fe00fe09990f11f4602a40c28455007e1f6a197c77f0f162542100c64d09ae1032054c0a908aa3e8c878803f02661f6a054c13321de080406f80a905960122100c2d10266006423d87f108fe) (ReplayFast.packedGroup 6 0x53419b82a1225a01dc0248685026602cc11a81c5051a09542ff40b3866e087c0594133a17e1a9420540b389460a8410b84bd0976034c2d491c10b0202ca024c2a1042e177c0658019066e177406890d7020e012429f8133046a08ec3e487db05c63e0c1dd8381134904ce15085dd01a2435c3cb8ca101a2435c3cb90ef02e608f429f855d061a3a746a78c570d3e39f2059c3f501660e0409943f58f561c141fa432193820b744ea42e386420b8c6c0432186423bd40fb8e228643063c19043b7934e0edc4c743f593ca280c81b89f086eb16c409b42419bd23a3c70d8ee91aea3b8c24382408627386c6358ee91dd633d47478d750a0a007c8aa42bb9afa3bcc0ff8e96821701c4085425d857612d420940d584ba0dd434580d50fb60c4c49583c1128103562e8891d127a24c406a903686eb0dd474943d192a204e47d8895a857f23ac15f88f2866323fc47b833110110c4e18985ba86eb03543d286a30d86129c48f42a7930a229c4c982a7135d0cc61c088fa864331bc2b08c7685e3158429442e39af215846c242bf91e221ec43988fa85771eec01e424ba17e156a115cd7d02fe371209ec4bd1f061d9474c413387c61d544ff40b3826602cc4604133877a0ebc46841178e2e1c643af874721e615b206cc4e10b59035649e892b094e2502001c0030c4213ec06a84f101b1035607980d5096e000c19482d90cc617743c185f706a60ae414140d990ee0e3c2b9820f07a1035625b80030c42072c2d5801905d603c4079823503ca071c33185dd04560fd42cc83ad06520bc4198855080df0c843c4872c8083105c0994003896e0ccc19480eb01e203cc00188770a62010443b84df09fa13c41c785730d72083c1e780d10f9601643bc824b04d6379474c8e6f197a02ec62940418c5e08d427885728007000c037836101e603c40758329066612dc10f84fb09fa17d416c853100820d2406c80d10ef231cc1358714808303ac078800309f617d4298806f06c213f4278843501e60b641948333096e402c31191c70f2e0354336839d008103563bc8c1b01f9000e037836101e612dc00c862f046a15c427d84f1038e122416c80030566111480582bf06ea0352037c353022d010604a804100dd045e19983cf238e03ac07880f30ae21e5c1d6832909be12dc10f84dd09f617d416c86230a62182408b82bb00820e6c3e887810d2a0b8c09e87ef040e01fc7dc88888fdf32cc5f78549197d1fb64838fb9122118262fa83ad043e08f486882c500820e6c30487d1983631ca304c7810d2a18242e8893e8ae308ec11a84fb038e0acc2b883ab0f9109ce10b82728f871efc43d46b99e6e083c8e346af8d72257a20ec995113625e420e898c87db183c1f6466d85b20ca478c80d90c4614b2205c40b01a1106662f8c5b060a2fc21fdc3fb083119960f482168a671f44299433fa26a156c1cc413380b204cc19f866d1fee0122099c66d0265103e2078c908ae719942b946058aa2174e357895a8aa325544a9894512b224dc4a744b7896e08ec3e144b9866612f204dc98f1312217404d8992896f1f0c27b91a10fda12dc2e98153046a10fc27b81d10aa214d425c455189ee44d225cc5510c0a12e23f6c4f706451f26477890111da046c47f44b784ee1f2425b47579f9a1d5a2d3c5a7041e3cda3f3c3d307ae0f645074247a082091c87347db91be1f6c50547e3877e24ba3f0c3bf077a21c23ebc84b10920eec42644e78faa139a35bc6b70fae223a068c0d11356231447083b511b5174659485d08fb7237c47383bd14650c4e1de8313070212ac46c470599420c0c38247d7877a25023d6c7ad00390036200858908ee00323eacd4b1bf607bc716463f9ca632ac1848e3881a3034431f47bb80e21eea0e0c49903810be603982f882c3058400e460582be1812234c141202109a61348468848307cc12040178c3e005a177c21f05dd0d2e26284c70ce50afe1a582be8f9b3d8c34245ff8c4a17fa3dfc26d12011ed613088ee8f5f258444983bf12b51eae4518267130106ce44c88a3114a06cc42243b7876e228a3c5c4951dc241623c3c07f11e51dfe81a81d48b970cec25281d0864712f429b83228ae30244475885912a615c444943318122085c1d583ef11e50c8e0ea84bd01f208d407987ed003244d4312833101d609dc0198322868f25444ae8893068e2552191c3230bee172c2cd833b1f0e191a1f7c5d90c9a0fba198c44106b60cc2191c2d906760c8c15e833e8db341c419d41c183822dd2206c5d90c9a1c020cac6d9032a0c2420646038c06245c130888e8ed30b2c19247678292211a3aac3bd075e23723a6c5ef1d051c2666c8cfb19161a7c5fb463f9eaa18fa1d5c3ab18351c166fb8e8903ee3512363ce8f1dd607fc6ba46af8d5e271235cc9c70702270a357c3af077a22ba345c889111a0e044424685821a35ba2a9c553047917d613d85f48ccb09e40f2464d83fe07cc4204647a0160d8231fca07076e28b2131c7d711ce098c45c432f865e09844f041f59a5635340fa8d828c7b09dc3b383cb01a5182665d844d85c6158465f844d1ce10b8e1718e7486271c2418945538aa60a0a2cac5950c11180e136860286d3184c23383690ad918ee1a982b88c1307fc303cc75030237222cac1ff0a33063c0c18c268757165428c81f5089e341c0c48d2a8243))) (q (q (ReplayFast.packedGroup 6 0x129c43d84d7054f3c5445340478b56053c0a88047113212ac451429b8886093c038849914e9087610e805885070fe42fd4273928a1e14475426f9c723f0469b4123878e0d2420a83f10bee048a12ec0210c2d095e109817884970bfc6de42498266063c22d42158c2a085210ec49d034d085630c89b28407228c7d2889880db0834036803c82c715340b141c997ba260a0e2c3bd076d035612d80d522c100fe19c803f00b106ae4bc8b29131d06a62f887e882e717942b6414d842a155c823413f886213b45c8413d8ef214fa09bc1f30f8904ce3ce841882630c9404fc073013e04c2038c071026212740d5410d80be4562085c65f1efd041647587b510f5027e1d082f6813b08b41118962810b06fc318406d80e209248cf81ea809f113c0f981ff18710126023876a80830c1c7e04039809e008c8a040178196033400b801a806705fc6dd4017819a0cd400b81c5047608d413b80eb0092053419b8019013a01dc0198f6502ce2b8c19582cb03d2198404f801d020e09bc08286a90c0a00e43bc82af067e116a01cc9471322226c4c9896512de263426586190a8a098459a4033802e09dc0a680490032027403b828d038a08ec11a80eb043e0cdc020832b056604cc01984bd0b561e2c7f28039075a0d7410183cb010a042c1d5855080730cdc02484bd038a1e2c7f282b305b20cac251801904ee00e4160810704de043429083990a8204dc0368701027a0d3460786a9075e289a09ec6b50b6207cc1bb8e0a826f306c47985b10a1d0436042840d0c0900e613b825d0071042e47583ef0cc9021647983ab12a501b6479899306d2264201cc27706c21f3401c84350c7a092c1cf4041802e09dc0a68019013a01dc0e2823501d6010474381e900da0d4c7d485df05e20b0408383ce80db0064024806d0ef23844039801d05821012036c01900920b6415982c1003a04144a988f3113625bc1308c1a8083005c13b814d0092006404e8077051a071411d823501d601b4020835d010a079419580a1055e116c3c0864d027102861cd8788810b0bac24483ce808301243bc807306560be417a8f4d008101b600b8235038a012419582d90562262c4a988f3128e2624274896480d3095c1828eae802f0cd400b80eb00da01a4324854705960e42034c06d066e12f400b90ef014213741ac834906a6053419b810d01a6429411e808500d2042c3fc40858092005c26e835306b203ac877851d01a642941a4821f066e0a0c14d8fe5073a0afc0429161081a3f32042c0b104e60a9c38a844d010a174a06ac96d04c22262036c049002e03ac10f814d066e01b432490ef09ba43c47b5833d06a60d242ee80d50ef2107206ac2ed092e0bda036c01701d643bc0d6851d039201b406a80710d5501b60758049002e3a1c87781ad039213741ac8445079a0d4c2ee8349043e0cdc3fc917701a204f415087e4802f005c075833721e20b2c06a87bd00d9035687781ad0392147419b82e280db005c0a682cb21de06b40e480eb0a3a43c4195804900da035411c857d08fa15dc2bf8477026e1e5c29f82af05da1c7209bc5a12362396437340d5835a072419b823d02ce402406a810702e6027a06ac3cf0c8d01b600b90ef035a0724036857d01870a742f9406d802e0b2c17890ef035a0724075851d0656087c0248337047a0f440b3806d03d60d9c10e8fdb02e610ec13785d90c9a116a036c0eb1fca0414034878e802f0cac02480c31e32057c16c8ff501d6087c0a68337002e128c89a84bd0066125488182c5027e01b400a88d70212092432383ad01aa0eac1a340d58b5604dc47d82dd120e0fbc10b40178186057c195804905b23fd4075821f066e43bc28e8071003a0b0c06a8321057e306c00b879681ab3c6410f81a901aa042406883cf181e1de463940d581aa1e5c60d41a9847a01c417882bb0352105c10e429f925a1a742dd892a81870cac02482d91fea087c19b80c305ce44d425e8033058a00548c790ef0ff20f942fe84d9050607ac8d8810d075a0afc1e88c1b0b2a1eac3c686ac81870cac02482d91fea030c10f833721de1fe40d6829f0be217e422b84d903920afc1e88c1b0626011a1b3c993131e262c1c08756867f0d74326432185e24292189c13f0bad0bc62f785f7115a41d2171c29b00e21e3a00bc249238e1dec127801701a22b3c1e78c0e857706b40e482490ef6154c09f8444855f1a6456c425d8c8a00cc19f410b8216150a115c22b20f10126066804900350936878803c8167109c1784049803202740a6804910ee01dc1ad8335055e0d5c07980eb06be0b4419582c7026602cc12685d31e4e1df47628312849b0fec10f833705c60c848b0824d068e0f443888ae6816703ac00c809d10ee053403b813301e60cdc0598019043e43bc12e82bb06ea034460d85dd01a60d9c03442bba1ae041c83b81e48167006404e80cb01e60cdc36382bb0166097687780470bba00cc8bb87fe8267053419b8235038a0a3412e40b3997a39e474d8c530e2a007c7e1404986b60abc1ab835f00320cd407980eb029a0cdc168832b058e012489680b30ba61df41898133231e465a189c5dd0f5d02ce2ef821f066e02c405987a107ea128c1a340b38196087c2ee831301660fd611d813881670cdc059832085c71c543f640b395ce0d1a024c5df0196006404e80f301d6) (ReplayFast.packedGroup 6 0x34b40c7842b08be384c2e181d082f315a44af40438086329427d8516808740fc02183e1187211540bc8b1f045e002c71384f50a8e1ef4531422f849e34b41198e2704561a3c366876f045d093e00b8354845706b40db822a845b017c02e822d1c2908ce6968b1f09ea08cc0c587bd1be508ce6968fc1045f0b44707422d8a56374a115c5931ba508a64f98e1c840b45147de913084070bf4796806b1c29079e06682d3096d075e02e868d0c9e3ce487f808704ca1cf20d9c31d05b105b62f7872082af173c2e4841b100104ee016818104b904a63868f48822f009488989f681cf110400b84b701cd04566db8d0b03ee3642073c4f7002e10fc21c85870645031e83c8a050455025e1a68c0f021e011a046c267008d01661e083bd1361000e19b800280a313cc3304047802e01440ea887b011a014444c8047002e211402c88a30c3a0dcc15f408d80a22264116889280b3014444c8047002e211429b832d1152184444e4051854e0144454853700b10146028833300b30bb4451405190f6229444d8117094e228c26b8f710e960c9c450808d1139011e023889f00a2224c15d821f012e228c02c88a7047208ec43d889511320b747a783ad0d761a9c84d80c71e8643240eb8891112e05ac13e80b70386471c04a824f0e2226aa04bc53711520aec10f8893002e0ccc44d88a501ce025c293813b114d039e45285371152005c422815311320c9c0a382851139025e29b88a904aa0b8a02cc381012d011e025801701ce229402385df06b20d5c001801a808f039c45283331146016445380e31faa012c00b80510f26224c08a8f751ee604a444c889b012208bc02388a907160b7416383ad015d045644982bd113a016445380e7114a0ccc451861501c6045444c815704fa180413d8279112242d444a889704b613345a788a082af045444c80f1043e224c07388a50666228c0718fd50d06005c3c985311136055c25988a90ec612aa0abc0f105820af400b82c700060d641ae8fa90ef217dc2de806e822b039c45283331146016417b40e780b2229c3418017108a039c2fb86010ab2225408a81e902ae22740b682b1040a1b943a085c510f505b602c88a701ce17dc3008559112a045434181e902ae005c26f85df06a6436c19d415781c601443c982bd014e011419285df0e5a11e4129839c822b184c0718017108a053c0a88899114608a416e82890d7e1af432d8115113a0af4022816d114104563a38017108a433480f830d1135039e85182b1002e21140718f87113a08143728713216a228402c88a71126039c45485371146055c44d40e78a4e079a02cc0e3002e211487280590a9a039c8e282b1115242d444e88a10366229410286e50e26045445183530c5106ce0738359093d0166073854d00a21e4c30f829d07be01644498e59112a09dc13c8899112e096c0ec8b08812f005c42281490366229411988a907da1c4c7bd80970406005c4228891112a0b0c43d42038366229410181c71131080e04b8895002e21140a4823311520fb438f86c10e9221ea04bc23307c6025c0248202812f005c4228149046622a41f68719098206cc4528235012d08ce0d988a50c420c4c1198899029e232a119c31310f63ec411982e7114d0c4e44a887b1126088c7d888991e2a0bde45382ed822e226a0d9c2ed0b5606cc4538017108a052458e871f0d821c643a387950f2221ec5c684d708ce2264689856b022e1314263842d1c9e148c44942ed915206cc4538017108a052458e87190e8e21ec26b84a7113506ce00b884502922c7438f86c109be0f8c17688951e2a22640d9822111250bb630c82e71e2a005c422889900920a1a173c54f04724352159d0f100b10a16264847284ab0f1c45081e7850a226a028c79304aa229402884cf114d01460f3801704aa229419988a300a2227212ac1e7113a17c426184df04aa184c15988a31fa2226c29b83c711522284253808d214d0ace26f825503ce227400b805180a2211212ac8a70566118c45285f103ce227412a8fd10a6e0f1c44d88a909ca2282159c2b3114d0b8e193889c84ab005c42280991146229430c84c304aa0acc23184eb07261d2c37683190606226a159c01709b2074212ac87b1146186400b88450292130c7ca90c71ece118c26c889083cf134c26d86d1002e2112028c1490132079c028871f0d82226c08b8899171a21ea0f3c615098617f41c0889f1f52428c1a482b111420c6c0b6c3af1135045e43d8615002e053c422814905662294317811711520eec1f5828f0e26071c11a8f7b05c5045e15988a50c5e053c08b83ad075e228434d81c71122224c00b8845029221ec30a889504aa05b40f3889f0702419c06341e7912a224c00b80910d060d247f690d70966225c0f381d90f890ace00b8845029221ec23382b31152045c44983ad075e08c445086350b36227c1a49091083e435c1d383a30fbe22542fe812f1f6a1a4c0e18890822f185400b884502920fac38c87470e263dec43d811709ae229407c81c7046a0b8e44882c31129045e25188930462185400b884502920fac3898f7b0c4a03e411a8895022e22940e388910587448415fc3291139045e38c8747002e21140a4861508ce171408b8635113a148444f87212129025e0e38891012e02f415dc04b00350ace42283bb0c1e05241f587190e8e)) (q (ReplayFast.packedGroup 6 0x7321b4c3d907a60ccc194899a85c30f541e989a680c301845654063885e45d2030c2e106d22dec0318a9f06160dcc5cb806102010dce0318a9f06d22dec1708083031e0b2c5ef406386d22dec68a806282030f641eb810082cb0bf48b1406386e62f7c1b48b7b05c2008421883d5019613ec0b2818115d23c5c5818063234a2eba1b9c73705c10da61b482d117bd0da617083d90e6e19d47889181058e2e5a170ca6d05c22a7c1698b7b06162d64608866f01e62ce2170c2e105a62dea170c2e123562eba170c3d907aa121417e82e11e261b143b7436780ce43ba1aacd31061634f213fc30704fd0d1e4d88b29130d0d160a390ce865b0cb401943138566166c189433f8a4e398a19ccd331a6a0e3469c41cf9e0a12b2072c339039d00ce35980e5006505fe1a2817f031a371a19cc33f02fe063464e432d86720cb419f830b068b36040c38d16867f32340c38c7886730dbc18581ce865b05fc0c68c9d0616371a13dd0f104f50c96878858a853743c414d41a1a1e206820abd0f102ad010e878804280db43c40364085a1e20212037d0f100dd0c8687887ac863743c41c74319a1e215ea189d0f10f950c4687885a285ef43c42ba42eda1e21902173d0f10b810b8e878847484b343c42214065a1e20192128d0f1083508e687883dc841b43c41ed41e3a1e2094204ad0f1012901de87880768383071c22f4179a16a0d24836412b85a6006a035cff1025628e478a806a825704ac78a82390a9e005c0bc858303a905e67a08f150a9e005c00c8fd702f104ae7f881e31e8208e400c853b038211540958311079a126483283e11f45070678a82390a9e005c8d681d4825743c422a861b025505e612c81d480d7153c11c801702f2075201fc1c1007e07040dd82e6807f43c42bf8251071e1674878806b0ae60e3c35c803e838301ac07881c105c60a3411e41c1a1e2083403681a11ffe06e40e084f915c50b9e0af90ef046e005c0f2872f03a10b8e0f4857309de059a16fc62d02a10b5608d88e2859f07cc7a942c9885e0bf489e875a8587039c14142bf892a12fa153c49303d9087600b81d0834f43c40d341c1a1e2070410e418589aa061214ec67d0d9a1dda144c38107d10a161828f508507124c8c8427d88f2471c7da427b84221902061c539018509e61de899084ef0ef4023426592a609b44ca41738bc205ca12ec1dd0591096e3948f08800b32341af8d01000a07fc65f4005858e336c67b825b06be3404218835b06ae33ec67785b30a0636343a787590de219fc1a2800502d1096e1b2835719dd01a603482fd060a096c1328cce84b701a417e826504b63b0c1ae825c84b701a417e826504ba096c4cb83531d6a140c62e802122aa39c2132c35b04bb01a4180825b05fa3af4218835f1de60b4c63884211f2607fc2da867b0e5236341ab8ee484b701a41808d7d00d20bf41ad8d5a80d3459c673830d1db2128c1ad8068827f10c409f406b8bfa01aa12bcf2104ab0cdc101414b8296005c3b3423384f21bda117d0f10a6108b600c87d284570474393415182a20f1c1f841a78342069a114c0470f0e213a101c0e723250036313800c83f714ec23e8586806700cc6ad41ef9f5a0d0c250413f860a017c5c88591090a0c1408b83b9027d07b607384ba83cf07bc00441c5808e0edc0e28f6e82f3189c2c2417183f607520b7ce371c760d4472040e58d621aca060c54b1b1502ae2078c888113124c24540818bee17bc16f825680d717bc107857280cf037c0e840439f5a0d0c31c403d843e006a004c0091b3234b401e8181030630e416b8e24807b34b40338e0f005200f4713843120f6010a033c067058e384a033c0430cea3c440048d9906ae38742978e18807b00f41698c391a5a0b1c1688e130466389201ec03d22ce329201ece0f007a02c4035403d80ce389416b8c39008619f4325803d0596384a035c0091b32383c0358dd31a5a019c71282d7187200b40b781ad1601019e02186770c6e19f436680091b321dd4033406b80f2010c33e86cd0cea3c040048d9922b638940358df303ce30e434089f90af206b4708406b91d6087c0f640438086389469682d10362383a033cc3903ce08a46f940439a5a06c439b8fc71c1d00f6017915280130024712803d05ae30e201ec043163e05740df80091c4a115404080ab1c4e12c40de806b194a0304065803d00ce0222060c00909f6389201ecb1f0182420401e40ab89ea10e414185468103006c0558ca500123894696808103da389c16a8e0f040616e2055c0091c4a010c0db8dd3035a34b415d8c3905a2383c0408e270b26002c047d0c50d1d02060048e25202a033422a84f50a8e075405580e480d70024712800b045d00260bc8d2d04aa30e400482331c25002669682551872010c0db8dd3035a1cdc33a8f0b0eb638540408ca500d608ac7138487033200240b8808e845701ac1fe40819a5a095461c818f004210ac02181b71ba606fc0d68b1f045a27dc33a867d0cee3c2c32886370456066471383f708da11ac2ae84df046612f47098ef9042610f47008e21021e0204058832284ab03cc0bcc1ed1be6118c70e858702f1094e3448592849f10ac0c782cf0e6d08ce215818f005e0972021c24f1872010c7128d2d08be384c39b8b150cee02c4119424fa082439c22e80f3208d08ce31b80431c4a) (ReplayFast.packedGroup 6 0xc2c1848bd4816717b40bc409180c60244059800106be0b34528810f01cd02ce000835f155a00041af86751e2603145b0831d01661bc4785911115de032c06b90ff16ee10fc1b480f481af000411f8a39161e077c0ee915106a22d9a065c00106be19d478980c516c2444457780e7059a29442158679003e2dbc0658b77061a075c59e40cb863a000421f83fd06d2441487c83591ff102ce1ec895481230004048835f16b902460008091019610ec08086db0cfe035c5bb80b309e62d84249910501da171c2e68019041a066c8df85a9063e0b9a080c1010251035e04880d702530b5c52840d78122000427d8aad086227dc0c58181164e2b5c22a8f6a819702445b9910b0db619fc06b8b7701962944087c7371559035e0488b7322161b5c38780b301ae2d82059c0010daa1b8405940d789ee124c000843f07aa0f4c88280ed0b562dbc59e810f0789032e5b9910b0db619fc2128aad13ee06340798b26818b0004059c3d922be46bc172830315de2ddc15f8b6e81230d7c00040638002018c1af8a8080c72a441eb83d3070a1bfc36590f714e101861ae800180020b4c16880b300c2018c04880c517b62b0c8b986f90cfe3e4c5a8408b811603ac0788064818b000416882d300c60244030850307aa0f5c06580c501ae2e1a062c33d0189032e16380008123018428180010166299452e8a690ac245cc378874f06b6195c53040638002018c788835700020b4c16883d714b62ee487d82c71705018e00082d30166018433a806314b62ef455b8f931691018e1ab8001835e032c00080b300c2018c011816502c604a48d28bab05f602420b1c00100c606bc0118165019602cc0b18bd4812301842198f490d961c3c05983d507a604a41e185b716a9018e0318a81019602420d7c0cb0002018c0598061035e2a045bb8b6f039a46945b041cd86021c2a0d7c1af0196000405981cd17aa2afc014816382c646945d141cd839a080c0148aba840702cc0308129179507360598061039a29a4563802904ae0b5c5ed41cd80c210cc18382030e1e1b2c15241af8002018c0b2802914e1032e0d780cb00c60dca0d7c00100c606bc0e64129886604a20d7c023035d080e1839170839b032c54041af81960596030843300c602cc54d8a9502530c1c094917080030d4c03080b300022ddc5b3850322e61bc43a78b3d1e122ab2000c165000201840d783532052295c5cd802322f906be03080b3035e008c0b1917d235106be0598a6902c600a45214165932e000603180011501058e0b286dd05590006031919d00c6018419e8000818b0f641eb80c50dae058c1c68b8e82c70f5c1e9856122160e0c8b48b82818b0f5c1e986f50dfe45cc1c185611771018e03180b300c203145e58b77058e0b441698b9317b629a488584270ac23c443959179031e2b1a062c06300c20f641eb80c501ce06bc16882d3171e299401782b70dae1bd4168917317720d3c0b1830d17a106be07383d907ae2d745b982d714a200bc15b86db0cfe007c5568f4b1679039e16382cb16e5031607382c700c2018c062856107b20f541eb83d307061bec78986f105ca45cc5b08b67063a058c1868b6f072e2662073c06100c603142b083d707a6039c5ae83830df61bc48b98b83069e058c1868b8a81cf03142b083d707a60dd2062cb6b058e0b4c5c38a5d22161b6c33f87371575018e0598061004e039c062825717962e1c1618062818b039c06280270166018420186c51e22058c1858bdb17260b5c0808a6882c70f5c1e98163064e0b841a489f482c70f641ea83d7237627b2073c0c500c210cc0e6802701660f641ea82cb0806058c3658bdb174e1c3c1859171063a039c5e8416380c210cc0e6802701660f641ea840304ae1b2c5e58b9f0e1e0c2c8b8831d178a039e1cb89ee818b0184013917d01662ef403186c51e2203145c182cb1772095c5d940c5a21604045dc82d714b502ce03091670166058c21980c50002009c0e6836922fa0a9c5cd400187b20f5c546917d22e6000401186f3147e1b4c16682b71509031603091670166031427b81af096e29ec1eb83d301ce080c54884bb14ee1594249838315121bec78991ae835f0f641ea83d3035d031606282e986d20a9a0d7c335065628541a487e6818b01840598163086607340138b4508061b3c33f81af156502ce220916700c20b1c16880b305060e2a059c2d1058e11041ec83d507ae0f4c0628b87150a2e3c02f856107061bec37e8f130ea246bc1748af307fe46542d580b2818b0b4c1ec83d7018a442c1c6c2b7005e2992062c6d70daa1bfc37091af071a46640628afe871b031457c438b87ae0f4c5d38b7f173e15841bac59f2215058e1ec83d701ce058c16b82cb14a22d7401782b70daa1b8427991931ec22bbc8d78b6082c72dac03083d916e615840b18335064e12dc2c3899e82c70f4c0b184b70b0e26ba0b1c3d907a60cdc19584bd0fce058c50c4373819a28fa12bc3d707a6095a161cf572215095e2cb8402818b13dc101406180c22f8c06282c3175d03160308be3018a2f7c16b82cb087213cc5368b9702021b543709193235e2c0a062c373153e095c53682cd018a2e5c581910b0dbe46ba12bcacb04ae2c0c8d7913f0dc5095e1b98a9f00c2095c5f1437395960dcc5bd82d3058e0b445368b9717be45248854373886e)))) (q (q (ReplayFast.packedGroup 6 0x2c2067c08d12ba011c4d680b31346034c4da83bf023e033c1c08f151365047e00b8863029202cc4d1821f047626cc1c083e681a7257400b88630166268c07c821f011608ec4d983810163011c4c88189077a02c467a40cf8136066c47e408d935a25744c1808d008e09e44d68fb9130502ce059835706b60d7c7d485ef1fa226b4069811e8167005c43180cf135a011c29b80b3136a26a40c8898303120a420c8c0cf135a02cc4d48537136a011c3e789b30207005c43181410cd62572067c11f002e218c02380cf079626a44c8818901fe040c2a682151e69040e023801710c6047c0678991079626a40c8814901c60dfc1588241212a2672067c047023e08244d4819107c6005c07186d9067642548e282bd0bde17dc10a85df019e0cf4389870301a6176c081853d1cd2464c7f28972841300642b783490bde17f42aa919706c20884178419184f2011a08fc047002e218c4da895d03222642058c99110e6260c78a8191136a05241d689b3042a0fac38b87190d36130447e896901721bbc8668545023a047c058419b8462088c4d9806b12d10646136822a831306bc4c840b18ebe1a9c025814901620eb40c888cd00363d1410f823b1166238c0cd81890c2a18d42b688d50a4205b484a41918096006c11d8215022106260c88189041107760ee895284ef181c230426988021622080c2770d6e0cd413b86b7075a09a444783b5110e054c080426984ee1adc1d683c110ae01fc0a98acf051104064218881028e18a416f88ff1116129c440887d158a040413442899246215c193893317b20ccc4a1427784ee14dc47d40f781ee015c101417182e223ec1d6828911e23ee41e58ace851305c41e582888457183c11590ba8513011c47d89010c1e0a2442788f3045242ec08e8f34851305c402388fb028a0cdc47e83cb0e7224020b8c1710507005c42741718162011c47d822902e2187430a88f11e2a23fa0b8c8fb11f203fc1d681108117005c0454037806e00ec0b8427b9926328c0c18c7a84df16bc23c42579ae2063c634425586024562128c3811d763f7414442479db60bbc04d424185b603fc1208bc7072a178c38386eb062909062f085e7176a033a0bdc01902f5045e1828116844f10c47a3412d825a09ea061c0190185027e18c809e839714e40e5417f81e6091a098c12f02610006271800082fb05fc1b7400d83f600320abc43b02ad0536070814c82bf057c190415d82ba10440be84170a2a1692110c251237d08460d7886483bb06bc42c41a583e23e8a0bdc1a90a6a0daa091c8f31326263c4c583810e65007e09188c31812007c64040bf89aa1344269817b1e99018e05f8062834713dc0d2833a8343260c19b885a824f1fec0db90ef024e1d84108821304160a3414581a10536068a093d0ef01e6019e00b806681eb13dc19640859f3a08640e88085064610fc25d849301ea1292042c3b11f8a049c21c8221010a0772110cfc5024e10e40e884db05061da210cc017067507763ff81d0810b005c0e886250442101c2488219010a3be481a81dc844312ec22084b704333e7419d420d86b2313a05ac0b5200e43da101c325003907c602b855e836303ac07881a6835f01fc02341658296091445e40bf843e06bc0f8409b857630fc16980bf1cae026c71c82bb187e06c469b8029019a07440d681b71bba05948d282c91c8d059605f82bb187e06c4066809b03a206dc6ee81ad1cae38e469b8437005232ac10c913d0b2502fe0d882bb187e108c04d8e391a6e0334141816522ce07447238ddd195606b43ad868f0d9a1eda04dc4f703620aec61f803b09f613f40218e57066e137c71c8d3700520ca4199809b017e46948348e4705fa455a04dc2bb0432026a0d8c1b105761e620d8cd37057630fc16b836d041a395c71c81b10cfa1b3410187771955080e69b82bb187e033416b836d1c7206c433e86cd0052083472b91a50405083615d8c3f05a6459c110863f05ae0832110c4f700a9086615d8c3f05a62eea106cd3706da09ba101c2ad1c8d080627b808881670f1c05941e781c6418a0e5c61f0395077e0348ef083bb12ec19d8493094902261638089034a005c2e541af83fa079a02ac01700aa066c0d78587039b0b5c00d41af86b612da0d2c335097213dc3bf419b80aa0c8a0c5cee91dd610b4120417989063d1a08bc431022d059612a81b706cd058e8e98f0f22f104a68a790b28247009c011802917cd043e2e485cf056504062f3903281eb0b3400d40ed89e20aca073c7a31af103663eb87e110de21e2056c0ad03a1035e07580e90035000600080d8819700042f540c580021c8a04ec161043102460d2809100d60274478822111d902464758951034a089c035894c80c7397c69c81f71bdd00068b3800080c308044c74001818a0244030800107ae0f4c1ae835900c60e8c1d285f7025a42d44fa40c58122018400083d507a60d7403189fc81230c9c030800106ba018c1ec83d7012202cc4f6409180c200041ae806307b20f544f740638122018c17f83091745018603082e9018a00041ea83d306b2032c06b80e7063a0de41bd85f7025a0e9c4fe40e780c20ba4062800106b2032c06b83d907a627c206bc3d907aa035c18e89ef0167048c2f780b281af0de43a6837a81970f641eb80cb064e27b2065c3d707a627d2062c09100c6) (q (ReplayFast.packedGroup 6 0x2bc62481d1035a3d7c14a8112800f138452680b90a16138c28480cb0d2e14346278c070306001c1ab8c48817313fc2318c330ec245dc60d40af852612a2003c30b084a13843bb81370eda094a000c0010ec202246038c1b002e001c0e88c1b180e1d840448001000e01c600a90ee800f315c0d681b718563e445f7873b011900063b0808918ae00bc603842b1836005c26f846508ce01c46158107043a06b40df895f01720004057800705260a546248113858e312a000c08918ae138c270842b149a03142c682f718b217cc28080010fee001a05cc0170caa02e442c40af8a12141c619851f189d001e24381550ce619c433a8691000e02ba038c1b70102074c4af828b0c5608dc176845900e1041e8c38c2a81f710ac39b89f717dd037e08783130ef1037600a823c819f005406f40c9802e075205dc0dd17f501560948048809b01341008d4e809b0b441638d4306b6352c0178425094635241698c0706be0d5c6a881210bba351c2d9816300220d9460d87df13f501060208055009a314c06480bb185503261858027090e455a05dcc070a56049c09f8c4c80ab0c2c4c8404d86160eb4013804d03820ccc083404d89fa13c40178c4b0192455c3b08485090e31346158fb508f206dc0408f3680830c2c01784250d0202ec36286cf0d923c4433f8f390e6e34748e18d4323020c3c78c82851a8900be0178e7102ee015471780891d3a1ddc3648f390d9e194c3628f130616353404180cf18aa055402080270526044c742805f147a0b94883918313b613240a0804d1e0618cc3a5866901f5044e02a8e2f01123a740bb802f1ce2353404180411d2e033c60d82d9036618ea067c05501e638ba020c3ad005e39c402a8e2f01123a746a681130082306c0678de7238605ec0af8e9e82f700bc738817700aa38bc0448e9d022635341d680411836033c6f387770d923ce418585b9036e005c13f81f709be37f403581d282bf39ec0178e7100aa38bc3508e911bfa02d41ac8e8a819f044c0bb80551c5e022474e802f1ce20eb40208c1b18aa35341858027085e0a4c02e81e1053a3a7c80686a11bfa1ddc3d98f31019e1b12089cd4d005e044c738402f85a605dc03c80551c5e02240af802e82ef32fc02a808b1c5d01066a680411d2d015601e8055043e353474e82d31ce2265c65f830b02ed01561698e7109ee015474b81131a9905de0bb85b88227044c2dc80f302ef38bc0fe80911d3e03e401b411385a639c418482fb197e46ac742402f997e353474e8b910cea19e47888f39022605ec6f3817705a60b1c78c8c551cf63a44187835f005e0adc8bf8e9f06ca0fdc7868e8b069e3a5a0bdcb910cf23ce40418e7106be3a7c8a5835b1d2d05de0418e7082272e4433c8f390cfa194433a8f13086200947428069027e017c2429183220e0b9414284af22b2050407f84c90226199c781415f8ec2022474e8c1b06be0d5c1ad8e911d3e3a2c3ef87150bba16cc0458cbf061a0b1c73d836513f5055e0a490831f0904f614682350ae504e603f907c826f009c525412981d617ca083c803131d0376647818f19fd033612480b780d22c1a057c43102d101ae105828b051a11c2028c0af01ba124c028801700d606540808229195901ae06680af034602bc06e8493065207b201bc01701de03a4117852101e600641af835d06b200dc0358f9d051e17b402b80f70b7a1de4023899512a6263c82d898c80d7005c1ae81d5026e43bc05b823906be012401b80ef01d208bc079801900ae03dc0d28107055e28e406884e6806f04a478a853900920d7407790d906b20d7c0358e6901e6029c7d680370263015c0af4037802e03cc00c813101a200dc2de41319d2e352c73787d5221d03c61aa8c7c814f0b5c00d807789f615f421d8cc10afa13ec80280770afa13ec00c8ae302ad01de2be84fb200a13ec00b808900ee3e6c0ea4077802e13ec29b85ed067603c427d857d08761204229845119822b8c00c8131014e01da09bc62d1fa1048e2378280823f2edc7e2808989ee022408f40eb81aa167402440cf809a0972037c2dd1111005609c8003047603ac1b887c7023e08d427d8329038e05dc8b383330c5e053c07982d909e20d641ae8e69036201bc1628123002a04da037c0191f520b042fb80cf046601bc09e40eb81e604e408f817b047608d400184fb0652071c0bb9167066618bc075835906ba0bc41be83130ef2048a09cc62f046a13dc27882c70ae60ccc0e3862f046a08ec0a780eb06be0d5c1ad85dd0bbe066c0238139038a0164244853e82730a8409c818a826f0d0400b82f508b604cc0c8813b026d066e12c8731034d04de09b82ae832307744a9894504e625344aa88eb203a327c17e81b4831318ac134414d8f8623aa0a1c143076645aa08fc017096d010e021847f00363c548d94043803601ac3ee805700860d0c2964043a02a010a081c14d21cd033e08381e68167361405980f31cc902ce10f82d71dea0634123858711fd00160028cfe811b005c431808d0a6e26d405989b30c16033c0e48983050e1afc023899101a70f0423740cf816626cc04680470a6e26d47b88103135102ce00b8863011a011c29b89b50c520f1c4d481890522260c058c23b1f3902364d6801710c602cc4d1804712ba02340a780cf04da3c544da89b31f8a1a6c1c0819d0116) (ReplayFast.packedGroup 6 0x13dc26f80cd003e0d0405b80a3026615240ba86230f81000e1998073001a01c4001800d002a01bc02384fb043e030c003892b0fc631ca038c047001a00544bc8073002e13ec06e8071100e1abc1338007053d020612b8ede80e70b4c038c0030019005e01f873b09ee01c43c0807109f600fc27b84df030a01cc169842b002e093c39b86791e720b1c39d84f709be335c76882851d8d01ce39d84f701cd01c6199800d002a087c3d8406f818609aa033c329131101562b088fe801b003400d40518e7613dc0338c12802f1cec27b8190801b033c87782d705a6012c01f873b09ee005c0db800d00a20abc1d880f5159d003606783290666012c03080cf05ae0ccc02a83b1001a00ec0cf872501f9015606787a8802f033c19482d705a60ccc025803f002e01543d4806080ab1cec27b8b1b02e61e04157856912ea1dcc07b8fb680a31cec27b8b1b02e61e042b488ff02fe061c020cc9b193e0bf464c403f8652015401f806f05a6012c19984fb0e76033c020806100a2028487781bd04710186038898e8083010439d80e501ea0184038c979007a055c4c4406f819e024202cc101010e04a403f806e80ab00fc00d40418e7623cc0b88050807f3c64039807109aa28d40e180a509360bcc07685ef02a2005403884d51e3201cc51a849b01da17bc0e180a505e6024c10f873b09f600fc06e85590b4e0cc406a825f1836018408e804b1b5e0e0430a897d205e010201fcf19002a01c426a8073146a126c0e1812f014a0bcc10f84f705ee01540e5804720ca066c02c803e809f013c0004073817e01cc317828b038e02040928319013e0592039c0bf09ee02d411e8ef90aba189c04a80730f120e6c1d08109062218a487a81e3056a0354023853f00b21e6a04ad0ef037a025205ad0ef037a084c07682f90129021e08382dd016901e6000818f005d019e5f38305181501761ab8c86807f011c199803f068e03641158123130100ee0618048806734e40638fc08063265c00d4025839a04ac00d80bd006204ac0428e3f1a622c6403c80251bd600cc01a8dd700ba06b401d8f9080bb021c01ac1b700ce43ba019c031025602146f58e3f1c6a12146988b191b3a00cc4fb81170506288433a814109be3c04789821d05ca06b45898bd6806300c4095801b006a01746eb4087810a38fc6eb84871a62329c0128b19043a137c0bc8227026a1cd47858cd104c238a202ec05d00eb087402fc0cf21dd01760428e3f2356329c6988025163206b47c8803b008e46ac02882cd194e01fc719809b07f601041b287a71c6d00ee243805d035a066478587350d1e1944043873d04da38a201ac12b1a62006c8d58ca7004a2c6471e852b1c22367401981ad0896196401a81a2806304ac00d805f2356329c6f680851c7e34c458c8e3d007619d433c8f0b1e72031401880330a56375c70f8102806306948d58ca702aa01d40d68e111bae121c08682990061043671b83591c823c340b74075804a3e446eb852b00ea367432c802b003903166f68d3103e638a201dc0851c7e34c45c88033007605ea02fc12b0036017c05ec997194d017e09580851c7e38d424282971bda34c458c8e3d02aa2c940128deb00be069c33a867d0cf23c4c3288f3905ca043404391831ea212bc04c858f028202f427184e117ae195406284490a1219ca0d3cd3116320b3c714416f859a38cc14a84490ce614140b741a58892068e1668e32834306b411f813e8307367c69981831c950436182810c811f023c2c9419b931e2654321896e828f182c23381470bd2179c288856c828f182c27587450e861d7c39f8146832b063c6dd419198c62fd41828c6e80d301a400281df06063b720b2d1cd0499046604c811882bb06bc0d5414b8c2a094209cc04d207904b60a08138824b049409640c3810a030a059c0b318ed049e204815c81db13f407640d989be032c06c81a0807f049c0a5803f02c904760bf8992810b13dc25e84f701120214064411182220474374418b809a35020b9cb1705a602da0a3c1731f65036606c8b28807f051c01f41899166239445882d5116d06160348eec803300640c440f780320692021c01901ed005e00b804282ff005c1084165802e05920bdc0190405021600b808482ef00640f84163802e0772056c0170159018600b806082bf005c1144159802e0612006c0190019036600b80d8827f00640bf4137802e08ba094c017040d049e00b8244803b006400e4113802e214a083c01710a103ee00b886681b7005c42c40cb802e218205cc01710c902d600b88548083005c42f403f802e212a01ec01710b9009e0248000800f0004017818f009900060008c49000e080462b4007a2ce2fbc0038c53007a00bc212800118920d7c6288c590ac216cc1ab8c4f0a06301c32b82750eb21d4c615867f1e722e4478d8c1b189a06dc137400780020d6c6244001980e459c5f7803d004e1d8460d808918ae010401e87610112315c0008c1b22ce2fbc017801709be001c61591c3036e312c0e9806b186607dc62c8c51016a0832013d167007a00bc07d867d0d9a2fbc01380da807b00f4045803f007b00f461d403f815e2fbc1688c49180e022403b84fb18ae316418587770b721b140fb81671e1600fc61940af89f63c54064403f83d608fc87f803f1855001e212848702b2137c2328017000e))) (q (q (ReplayFast.packedGroup 6 0x12201fc23500a9003e003801d22da00fc223804108f6003c0604031805a00c403b805a8063007402e8067002e3c5416c88ff0562184c0af828311e6011c018810102220c9c47d405d805a0d7c02dc08b000e00240af8ca080ab3be416c4053803a230c0858007003a16e40b48447008200fc23d867b0a0a096a028c0071bfe023c6e64049803a230c0038e0d186e328c7118f4903021b246ca81d7036e374201bc009009e060408a4009800e07fc0044007803a006c00b8037000d010e146820b00d606fc2b9403786b6054c09e815900e9001e003803700b200940f48235002d00de057800780ea0074012802d002e0a3401b804b000e39a42b981bf0b29001e0168037009607fc01280170516022403a81ad003a082c0248c230086001c121808b1472121c1a6823f00de065a01bc025002e0a340168089068201d411a805103ca15cc02382eb037e1efc01b4051802e08d4734404b803a01e2024c1b900d9010e02181810329010e00e8562806f00740008c1b06ee00da020c01d18be06046de403f803a10a201bc13b1b55009600d801d81e600b401281f903fa03bc02a89971f8a00dc1698085003a012c66180b3010639d2002c0050081007601680f3004a06340fc801c80770efc0a28527007e012401d8225029500fe293811b0a260e0401f40278c1a129c1e080268067053c06b81368063019c023828311ea05043f5402781a61d2c3b890308043054c1d68141016214dc10f83270042019c47f8613004e24bc499807f0132132402e8f9e804f019c01688f304da11bc2538771091d00860a983ad005a0084019802d02a60eb4010853700ce00c402180271341010e01680310a6e2652019c53700ce00b413689a104ca009e096865d0b8900860588537004209b44db4021816214dc0108a0b143a01fc04c846901fe3dc45184021816200cc010805100fe026423480ff1ee2009a019c0b1132618340a080b100fe129c08c8b051ee2285a018c527028d00b60338953005a0c9c4aa80db008e01fc0188141023100c6016853712c100b64ad80db00ce00b430c804702c60442016c95b008e0ef44a9402993f200b402940258032006a00ec2d7005d00660258025010a015c07480ef003234f487b837722da1b14785801d1cca07dc6f88161008604c402d80651c9a0b5c6f08cb102fa12344e781a1033100760258025010a006469e90f70d8a3c4c07480ef06b23944021813106ba39346f0851b1cb900660258025085e021400c8031054a1b147898057005203bc074801d00860d741ac805b1a6634e419c825480630094151803101e100a6014804b004a10bc15286c91e72006402b89db02f634ca014c0191a7e16d469740198096009407780e900ae0a8c04d8085005243dc36586ff003a010c0988065163641a42dc8fc122ae291c00c82d70b0e00cc1c3838906c601c41b083a9215a018a038c3e30b560d4c1e7904b0f3d00ce233833e803303bc0748057003a01940258025054602140218b1b005204c48348a471f82016c87b86c50de23c4c785835906ba0b5c0238033024e0064126817703d604fc0d685671bb2377c6e58a3b1bb500662d583c900321f1a019c03303060ee412a401981de03a4042804305ae04c40fd81ef0032005a037c6890eed01a60d680748007000c0c4406780060232030c0030429017e00180ac80bb000c05440598006059a02ac003236501460018a1a8093000c4ef403f8006276201dc00313ad009e0018a2e8043000c504401f800628aa00bc003019100561758625046a0b8a008c003043100260f98008801b062c6af85b51ab9001e230851904ed0016138824b1b81000e001835f0006003400a84fb007e1cec27b8005000e033402b84fd09e20ca402f82af009200ec07580d501be0374107822c800f001c1998329001a012c00a821f00c1001e006801512f213ec10f84df000e019c01e833305b202644c782b11e9e187435f83450e361bb402390b102860c5c03d81ce800f011c27d84f7000a308c39d80bb001a00544bc821f007a254c194833305b2188c133815d05720d240e24005800a044c006801512f2087c1948333124a24ac04c861d02be0d12002c00d01e613dc39d803f08b613ec05b834109be007c002855d230a0fca002c03f09ee1cec09984df09f602dc1a0801f02ea000c0068015043e0374070833300b2010439d84f7007e13c43bc84fb001a188c109810f1d61000e00b84fb007e1cec27b80730006001c00280cd016e01540514005801a00540398017000e0374199800309f600fc39d84f7000a014458b80110042009c04083050165009e01f873b09f613dc58b80170ac20472010cbf917fa082c2b08beb12bd004639d84fb007e13dc58b8017001a087c47f80590ac22ff2002c2c7000613ec01f873b09ee00141ad8068800b00140398017000e000c27d803f09ee063c008811d0ac202041828d848023005c27d873b09ee02ec6488c8300220172002c00d002a005c0038333000613ec10f873b09ee137c47f8059000a16fc055856100420b1c1028cde800f000c039800d002a13ec27b86270f72001c1ad85d5004e0b1c27b807300060ccc003803f0e7613ec1ad80690aba003400a821f00de040402c870880df13dc31384fb0f72175401f873b031e012409c4007802e13ec88b803f0e76) (ReplayFast.packedGroup 4 0x21416b80008007005c034802d003600640ce814f00ae038414780330bde011c10d809d04da00d41928003001601f4004401d9e2a005a006c16b00390016002800c803f0014691401d800a064a009c0051b09003e0028d508017001463f4007800a353a001c005031500060798017047600041ae80170002000c0058075046a0a34016800703520bac00a83ab0209001e002808b005a053461183ab069a15cc0f2835b037608fc6178f310485000600b800300ea0a2c0d680010116025c0a6811f020900060028c1b0316000401180068017001460d812111fd000e001801706b60b647a28ef8801300146a78d1d05923512001c0170476005c0a9802d00863d1477c82d906ae1f7c1af8005009a07d410b85dd054203443ec860304c60cbc2338381000600ec00f4007800a00bc00080291a15001604280250062005c11d8017000e0074009800905a201dc01b80070066014c002827d001d001600e813303020012004c01300ea001c00e804b1846019c218802d001207cc045835f04f6002c0204013802e00cc03a81b7002e06b4003801d007e0b4403b88c3005a002465082d1000e01dc2998293003a013c004810b02aa08d4023875d00560aac01c86cf00fe01ec009896503b6014201fc017003a012c016800906be00fa020c99308ce)) (q (ReplayFast.packedGroup 3 0x11a002c003005a0a0c00d801d017208c400c4003802e021400e8005043e000423180a7001201840a480030bba0bac1d683eb05961c5c343801102e2003402f4003802e0214001801d000a087c0008463005a029c02c8009029226dc11a863503d2269407182cb0bbe01141a980d10541002600b8085000a0004053802d000626c40d482eb12e208d400a8967008e0764130801e800f0c6c10b4005802e0074001802d0036006407c89b704622402001c017010a019c016801d0006000423182d1014e0164002810b052608d400481e9009e011c1368027000e003c00f82a90a4a149c2d9815b0d8a0d2c86389ae8013) (ReplayFast.packedGroup 2 0x5c0168067000614dc058800501120004053800701f602e401e8527094e004a003c0170042011a002c0171f3a000e00b802d010a000c0658005051a00040348f15014e02e400480fb035205b42ee82eb000e0e048e589488013005c0018005010a000478a80b9014e00b4293800f04da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25130 : (runProg 6 (evenMask 217) (s25130,get4 s25130 0) p25130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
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
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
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
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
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
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h74 h76 h82 h84 h86 h88 h94 h100 h102 h104 h106 h108
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u90 := (R u106 (R u76 (R u74 Z501 74) 76) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25130 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4464,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1311 u10 10),(R Z5810 u102 102),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u49 Z2520 49),(R Z6749 u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3259 127),(R Z7587 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z5062 u78 78) u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1627 u24 24),Z6063,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2695 u84 84),(R Z6907 u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3498,(R Z7706 u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1932,Z6344,Z1932,Z1932⟩,⟨(R u49 Z2917 49),Z7035,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3730⟩,⟨⟨Z973,(R (R Z5369 u22 22) u86 86),Z973,Z973⟩,⟨Z2248,Z6572,Z2248,Z2248⟩,⟨(R Z3118 u108 108),(R Z7290 u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R (R Z3988 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4636,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1395,Z5854,Z1395,Z1395⟩,⟨(R u113 Z2540 113),Z6775,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3292 127),Z7629,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5083 u22 22) u78 78) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6100,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2750,(R Z6960 u94 94),Z2750,Z2750⟩,⟨Z3564,Z7733,Z3564,Z3564⟩⟩,⟨⟨(R u15 Z741 15),(R Z5266 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z2007 104),Z6448,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2965,(R Z7215 u82 82),Z2965,Z2965⟩,Z3765⟩,⟨⟨Z1065,(R (R Z5396 u22 22) u86 86),Z1065,Z1065⟩,⟨Z2341,(R Z6612 u108 108),Z2341,Z2341⟩,⟨(R u127 Z3163 127),Z7337,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4156 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4732,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1452,Z5956,Z1452,Z1452⟩,⟨(R u113 Z2573 113),Z6825,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3327,Z7651,Z3327,Z3327⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z5159 u78 78) u102 102),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u100 Z1800 100),(R Z6220 u82 82),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6990 u94 94),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3619,Z7766,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z760 15),(R Z5309 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2104 u42 42),(R Z6497 u94 94),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3018,(R (R Z7238 u82 82) u94 94),Z3018,Z3018⟩,Z3826⟩,⟨⟨Z1171,(R Z5539 u90 90),Z1171,Z1171⟩,⟨Z2368,Z6669,Z2368,Z2368⟩,⟨Z3201,Z7375,Z3201,Z3201⟩,(R (R (R Z4278 u22 22) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4795 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1506,Z6015,Z1506,Z1506⟩,⟨Z2645,Z6847,Z2645,Z2645⟩,⟨Z3405,Z7685,Z3405,Z3405⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5189 u78 78),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1892,(R Z6276 u108 108),Z1892,Z1892⟩,⟨Z2860,Z7010,Z2860,Z2860⟩,⟨Z3665,Z7817,Z3665,Z3665⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5339 u22 22) u86 86) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u106 Z2183 106) u108 108),Z6539,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3085,(R Z7257 u82 82),Z3085,Z3085⟩,Z3861⟩,⟨⟨Z1260,Z5704,Z1260,Z1260⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6708,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3232 63),Z7432,(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4316 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4500,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1366,(R Z5814 u102 102),Z1366,Z1366⟩,⟨(R u113 Z2527 113),(R Z6754 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3264,(R Z7592 u108 108),Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z294 u66 66) u78 78) u86 86),(R (R Z5069 u78 78) u84 84),(R (R (R Z294 u66 66) u78 78) u86 86),(R (R (R Z294 u66 66) u78 78) u86 86)⟩,⟨(R Z1631 u24 24),Z6071,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2712 49),(R (R Z6912 u82 82) u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3517,(R Z7711 u94 94),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5226 u84 84) u90 90) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1942,(R Z6406 u94 94),Z1942,Z1942⟩,⟨(R u49 Z2927 49),(R Z7176 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3739⟩,⟨⟨Z980,(R (R (R Z5382 u22 22) u86 86) u102 102),Z980,Z980⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),(R Z6584 u108 108),(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨(R Z3122 u108 108),(R Z7296 u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩,Z4036⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4680,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1401,Z5858,Z1401,Z1401⟩,⟨(R u49 Z2544 49),Z6781,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3296 127),(R Z7633 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5087 u22 22) u78 78) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1735 u36 36),(R Z6188 u82 82),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2774,Z6974,Z2774,Z2774⟩,⟨Z3578,Z7742,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5280 u84 84) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6456,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R Z2986 u42 42),(R Z7223 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3774⟩,⟨⟨(R Z1074 u86 86),(R (R Z5409 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2345,Z6620,Z2345,Z2345⟩,⟨Z3175,Z7341,Z3175,Z3175⟩,(R (R (R Z4190 u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨Z139,(R (R Z4759 u78 78) u102 102),Z139,Z139⟩,⟨Z1490,Z5972,Z1490,Z1490⟩,⟨(R u49 Z2597 49),(R Z6829 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3353,Z7663,Z3353,Z3353⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z5164 u78 78) u102 102),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u100 Z1848 100),(R Z6228 u82 82),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2814 63),Z6995,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3635,Z7774,Z3635,Z3635⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5321 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u106 Z2110 106),(R Z6511 u94 94),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3045 127),(R (R (R Z7243 u82 82) u94 94) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3830⟩,⟨⟨(R u88 Z1218 88),(R (R Z5558 u90 90) u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2377,(R Z6680 u108 108),Z2377,Z2377⟩,⟨Z3209,Z7396,Z3209,Z3209⟩,(R (R Z4290 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4820 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1513,Z6023,Z1513,Z1513⟩,⟨(R Z2668 u36 36),Z6862,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3456,(R Z7689 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R (R (R Z5193 u22 22) u84 84) u86 86),(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨Z1897,Z6291,Z1897,Z1897⟩,⟨(R (R Z2883 u24 24) u40 40),Z7014,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3683,(R Z7844 u108 108),Z3683,Z3683⟩⟩,⟨⟨(R Z889 u22 22),(R (R Z5349 u22 22) u86 86),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2193,Z6548,Z2193,Z2193⟩,⟨Z3091,(R (R Z7267 u82 82) u108 108),Z3091,Z3091⟩,Z3868⟩,⟨⟨(R (R Z1285 u73 73) u90 90),(R Z5724 u102 102),(R (R Z1285 u73 73) u90 90),(R (R Z1285 u73 73) u90 90)⟩,⟨Z2477,Z6715,Z2477,Z2477⟩,⟨(R u63 Z3241 63),(R Z7479 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4599 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1375,Z5825,Z1375,Z1375⟩,⟨(R u113 Z2531 113),(R Z6761 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3268 63),Z7601,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R (R (R Z299 u66 66) u78 78) u86 86) u102 102),(R (R (R Z5073 u22 22) u78 78) u86 86),(R (R (R (R Z299 u66 66) u78 78) u86 86) u102 102),(R (R (R (R Z299 u66 66) u78 78) u86 86) u102 102)⟩,⟨Z1659,(R Z6083 u108 108),Z1659,Z1659⟩,⟨(R u113 Z2731 113),(R Z6916 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3525,(R (R Z7724 u94 94) u108 108),Z3525,Z3525⟩⟩,⟨⟨(R Z693 u10 10),(R (R Z5231 u84 84) u90 90),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1989,Z6412,Z1989,Z1989⟩,⟨(R u113 Z2943 113),(R (R Z7183 u82 82) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3756⟩,⟨⟨Z990,(R (R (R Z5387 u22 22) u86 86) u102 102),Z990,Z990⟩,⟨Z2317,Z6592,Z2317,Z2317⟩,⟨(R u63 Z3128 63),(R Z7321 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R (R Z4125 u22 22) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4696,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1409,Z5868,Z1409,Z1409⟩,⟨(R u49 Z2548 49),Z6806,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3300 127),(R Z7642 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z353,(R (R Z5112 u78 78) u90 90),Z353,Z353⟩,⟨Z1765,(R Z6200 u82 82),Z1765,Z1765⟩,⟨(R Z2779 u22 22),Z6980,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3595,Z7746,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z749 79),(R Z5288 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2066 104),(R Z6476 u108 108),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2992,(R Z7228 u82 82),Z2992,Z2992⟩,Z3799⟩,⟨⟨Z1142,(R (R Z5414 u22 22) u86 86),Z1142,Z1142⟩,⟨Z2351,Z6628,Z2351,Z2351⟩,⟨Z3186,(R Z7349 u94 94),Z3186,Z3186⟩,(R (R Z4254 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4773 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1494 u94 94),Z5991,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2622 113),(R (R Z6834 u94 94) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3378,Z7676,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z421 1),(R Z5178 u78 78),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6244,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u127 Z2837 127),Z6999,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3642,(R Z7789 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R (R Z5329 u22 22) u86 86) u90 90),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u106 Z2168 106),(R Z6523 u94 94),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3056 127),(R (R Z7247 u82 82) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3843⟩,⟨⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5574 u90 90),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2401,Z6691,Z2401,Z2401⟩,⟨Z3217,Z7420,Z3217,Z3217⟩,(R (R Z4298 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4875 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6035 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2673 u36 36),Z6878,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3465,(R Z7694 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R (R (R Z5197 u22 22) u84 84) u86 86),(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨(R Z1918 u102 102),Z6312,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7025,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3697,Z7849,Z3697,Z3697⟩⟩,⟨⟨Z941,(R (R Z5359 u22 22) u86 86),Z941,Z941⟩,⟨Z2204,Z6556,Z2204,Z2204⟩,⟨Z3096,(R Z7271 u82 82),Z3096,Z3096⟩,Z3878⟩,⟨⟨Z1292,(R Z5792 u102 102),Z1292,Z1292⟩,⟨(R Z2503 u108 108),Z6721,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3250 127),Z7576,(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4400 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4612 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1390,Z5833,Z1390,Z1390⟩,⟨(R u113 Z2535 113),Z6767,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3272 63),Z7622,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z5077 u22 22) u78 78) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6092,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2739 113),Z6922,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3553,(R Z7728 u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5259 u84 84) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2001 u40 40),Z6436,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2953 113),(R Z7187 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3761⟩,⟨⟨(R Z1046 u22 22),(R (R Z5392 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2329,Z6600,Z2329,Z2329⟩,⟨(R u127 Z3152 127),Z7331,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4716,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u76 Z1430 76),(R Z5910 u94 94),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2568 113),Z6817,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3322,(R Z7647 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5136 u78 78),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1788 u36 36),(R Z6212 u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2801 u86 86),(R Z6986 u94 94),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3615,Z7758,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z753 79),(R Z5301 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2076 104),Z6491,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u106 Z3003 106),(R Z7234 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3814⟩,⟨⟨(R u88 Z1158 88),(R Z5425 u90 90),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2358,Z6663,Z2358,Z2358⟩,⟨Z3197,Z7354,Z3197,Z3197⟩,(R (R Z4262 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R (R (R Z4785 u22 22) u86 86) u90 90),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1499,Z6000,Z1499,Z1499⟩,⟨(R u113 Z2633 113),(R Z6838 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3395,(R Z7681 u108 108),Z3395,Z3395⟩⟩,⟨⟨Z512,(R Z5182 u78 78),Z512,Z512⟩,⟨(R (R u100 Z1868 100) u108 108),Z6256,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u127 Z2850 127),Z7005,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3649,Z7812,Z3649,Z3649⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5335 u22 22) u86 86) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 (R u74 Z2172 74) 106),(R Z6531 u94 94),(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨(R u127 Z3063 127),(R Z7253 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3849⟩,⟨⟨Z1236,Z5640,Z1236,Z1236⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6700,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3226 u94 94),Z7426,(R Z3226 u94 94),(R Z3226 u94 94)⟩,(R (R Z4306 u22 22) u86 86)⟩⟩,⟨⟨⟨Z247,Z4900,Z247,Z247⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6052,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2684,(R Z6901 u82 82),Z2684,Z2684⟩,⟨Z3491,(R Z7701 u94 94),Z3491,Z3491⟩⟩,⟨⟨Z618,(R (R (R Z5203 u22 22) u84 84) u86 86),Z618,Z618⟩,⟨Z1923,(R Z6331 u108 108),Z1923,Z1923⟩,⟨(R u88 Z2903 88),(R Z7029 u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3706⟩,⟨⟨(R Z965 u84 84),(R (R (R Z5364 u22 22) u86 86) u102 102),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2236 u108 108),Z6564,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3108,(R (R Z7285 u82 82) u108 108),Z3108,Z3108⟩,Z3882⟩,⟨⟨Z1299,(R Z5805 u102 102),Z1299,Z1299⟩,⟨(R u49 Z2515 49),Z6728,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),(R (R Z7583 u94 94) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4420 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4468,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1341,(R Z5811 u102 102),Z1341,Z1341⟩,⟨(R u49 Z2524 49),(R Z6751 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3260 127),Z7588,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z269,(R (R (R Z5064 u78 78) u84 84) u102 102),Z269,Z269⟩,⟨(R Z1628 u24 24),Z6064,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2700,(R Z6908 u82 82),Z2700,Z2700⟩,⟨Z3500,(R (R Z7707 u94 94) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5208 u84 84) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1933,Z6347,Z1933,Z1933⟩,⟨(R u49 Z2920 49),Z7036,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3733⟩,⟨⟨Z974,(R (R Z5370 u22 22) u86 86),Z974,Z974⟩,⟨(R (R Z2263 u36 36) u42 42),Z6579,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3119,(R Z7291 u82 82),Z3119,Z3119⟩,(R Z3996 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4644,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1396,Z5855,Z1396,Z1396⟩,⟨Z2541,Z6776,Z2541,Z2541⟩,⟨(R u127 Z3293 127),Z7630,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5084 u22 22) u78 78) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1712,(R Z6172 u82 82),Z1712,Z1712⟩,⟨Z2753,Z6968,Z2753,Z2753⟩,⟨Z3566,Z7735,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z742 79),(R Z5267 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2009 104),(R Z6452 u94 94),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2969,(R (R Z7216 u82 82) u94 94),Z2969,Z2969⟩,Z3767⟩,⟨⟨(R Z1070 u86 86),(R (R Z5405 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2342,Z6615,Z2342,Z2342⟩,⟨(R u127 Z3164 127),(R Z7338 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4751 u78 78) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1465,(R Z5963 u82 82),Z1465,Z1465⟩,⟨(R u113 Z2575 113),Z6826,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3328,(R Z7655 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z5160 u78 78) u102 102),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u100 Z1801 100),(R Z6223 u82 82),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2806,(R Z6991 u94 94),Z2806,Z2806⟩,⟨Z3620,Z7767,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z761 15),(R Z5311 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2105 u42 42),(R Z6500 u94 94),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3024 63),(R (R Z7239 u82 82) u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3827⟩,⟨⟨Z1181,(R (R Z5553 u90 90) u102 102),Z1181,Z1181⟩,⟨(R Z2369 u42 42),Z6672,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3202,(R Z7389 u108 108),Z3202,Z3202⟩,(R (R (R Z4280 u22 22) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4796 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1507,Z6016,Z1507,Z1507⟩,⟨Z2647,(R Z6858 u108 108),Z2647,Z2647⟩,⟨Z3451,Z7686,Z3451,Z3451⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5190 u78 78),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1893,Z6280,Z1893,Z1893⟩,⟨Z2870,(R Z7011 u108 108),Z2870,Z2870⟩,⟨Z3670,(R Z7833 u108 108),Z3670,Z3670⟩⟩,⟨⟨(R Z886 u22 22),(R (R Z5341 u22 22) u86 86),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z2189,Z6540,Z2189,Z2189⟩,⟨Z3086,(R Z7259 u82 82),Z3086,Z3086⟩,Z3862⟩,⟨⟨Z1274,Z5707,Z1274,Z1274⟩,⟨Z2454,Z6711,Z2454,Z2454⟩,⟨(R u63 Z3234 63),(R Z7436 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4336 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4512,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1369,(R Z5816 u102 102),Z1369,Z1369⟩,⟨(R u113 Z2528 113),(R Z6756 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3265 63),Z7593,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u78 78) u102 102),(R (R Z5070 u78 78) u84 84),(R (R (R Z295 u66 66) u78 78) u102 102),(R (R (R Z295 u66 66) u78 78) u102 102)⟩,⟨(R u88 Z1649 88),Z6072,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2717 49),(R Z6913 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3519,(R Z7720 u94 94),Z3519,Z3519⟩⟩,⟨⟨(R (R Z669 u73 73) u78 78),(R (R Z5227 u84 84) u90 90),(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,⟨Z1943,(R Z6408 u94 94),Z1943,Z1943⟩,⟨(R u49 Z2930 49),(R (R Z7177 u82 82) u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3742⟩,⟨⟨Z984,(R (R (R Z5384 u22 22) u86 86) u102 102),Z984,Z984⟩,⟨Z2295,Z6587,Z2295,Z2295⟩,⟨(R Z3123 u108 108),Z7297,(R Z3123 u108 108),(R Z3123 u108 108)⟩,Z4044⟩⟩,⟨⟨⟨Z88,Z4684,Z88,Z88⟩,⟨Z1403,Z5861,Z1403,Z1403⟩,⟨(R u49 Z2545 49),(R Z6782 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3297 127),(R (R Z7638 u94 94) u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5106 u78 78) u90 90) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z6192 u82 82) u94 94),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2776 u22 22),(R Z6977 u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3589,(R Z7743 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5281 u84 84) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6460,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R Z2989 u42 42),(R Z7224 u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3793⟩,⟨⟨Z1075,(R (R Z5411 u22 22) u86 86),Z1075,Z1075⟩,⟨Z2347,Z6623,Z2347,Z2347⟩,⟨Z3177,(R Z7343 u94 94),Z3177,Z3177⟩,(R Z4238 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4764 u78 78),Z141,Z141⟩,⟨Z1491,Z5984,Z1491,Z1491⟩,⟨(R u49 Z2598 49),(R Z6830 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3357,Z7664,Z3357,Z3357⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z5166 u78 78),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z6231 u82 82),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u63 Z2815 63),(R Z6996 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3637,Z7775,Z3637,Z3637⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5323 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u106 Z2112 106),(R Z6512 u94 94),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3049 127),(R (R Z7244 u82 82) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3831⟩,⟨⟨(R u88 Z1228 88),(R Z5560 u90 90),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2380 106),(R Z6683 u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3211,Z7411,Z3211,Z3211⟩,(R (R Z4292 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4855,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1516,Z6024,Z1516,Z1516⟩,⟨(R Z2670 u36 36),(R Z6874 u108 108),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3458,(R Z7691 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R (R (R (R Z5194 u22 22) u84 84) u86 86) u90 90),(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1911,Z6292,Z1911,Z1911⟩,⟨(R (R Z2884 u24 24) u40 40),Z7015,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3684,(R Z7845 u108 108),Z3684,Z3684⟩⟩,⟨⟨Z917,(R (R Z5350 u22 22) u86 86),Z917,Z917⟩,⟨Z2197,(R Z6551 u108 108),Z2197,Z2197⟩,⟨Z3092,(R Z7268 u82 82),Z3092,Z3092⟩,Z3873⟩,⟨⟨(R (R Z1286 u73 73) u90 90),Z5751,(R (R Z1286 u73 73) u90 90),(R (R Z1286 u73 73) u90 90)⟩,⟨(R Z2478 u40 40),Z6718,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3247 63),(R Z7567 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4368⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4600 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1376,Z5826,Z1376,Z1376⟩,⟨(R u113 Z2532 113),(R Z6762 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3269 63),Z7604,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z300,(R (R (R (R Z5074 u22 22) u78 78) u86 86) u90 90),Z300,Z300⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6084 u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2732 113),Z6919,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3536,(R (R Z7725 u94 94) u108 108),Z3536,Z3536⟩⟩,⟨⟨(R Z694 u10 10),(R Z5247 u84 84),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1990,Z6416,Z1990,Z1990⟩,⟨(R u113 Z2946 113),(R Z7184 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3758⟩,⟨⟨(R Z992 u24 24),(R (R (R Z5388 u22 22) u86 86) u102 102),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2318,Z6595,Z2318,Z2318⟩,⟨(R u63 Z3136 63),Z7322,(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R (R (R Z4126 u22 22) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4704,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1412,Z5871,Z1412,Z1412⟩,⟨(R u49 Z2549 49),(R Z6807 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3317,Z7643,Z3317,Z3317⟩⟩,⟨⟨Z354,(R Z5124 u78 78),Z354,Z354⟩,⟨Z1783,(R Z6203 u82 82),Z1783,Z1783⟩,⟨Z2781,(R Z6982 u94 94),Z2781,Z2781⟩,⟨Z3596,Z7747,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z750 79),(R Z5291 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6480,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u106 Z2994 106),(R Z7230 u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3800⟩,⟨⟨(R Z1153 u24 24),(R (R Z5415 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2352,(R Z6655 u108 108),Z2352,Z2352⟩,⟨Z3194,(R Z7350 u94 94),Z3194,Z3194⟩,(R (R Z4256 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4775 u84 84) u102 102),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1495 u94 94),Z5992,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2623 113),(R Z6835 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3380,(R Z7678 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z424 1),(R Z5179 u78 78),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6248,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u127 Z2840 127),Z7000,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3644,Z7806,Z3644,Z3644⟩⟩,⟨⟨(R u79 Z794 79),(R (R (R (R Z5331 u22 22) u86 86) u90 90) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z6524 u94 94),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u127 Z3057 127),(R Z7248 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3845⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R Z5575 u90 90),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6692,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3220,Z7422,Z3220,Z3220⟩,(R (R Z4300 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4877,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6036 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2678,Z6881,Z2678,Z2678⟩,⟨Z3467,(R Z7695 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R (R (R (R Z5199 u22 22) u84 84) u86 86) u102 102),(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨(R Z1919 u102 102),Z6315,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u104 Z2897 104),Z7026,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3699,Z7850,Z3699,Z3699⟩⟩,⟨⟨Z960,(R (R Z5360 u22 22) u86 86),Z960,Z960⟩,⟨Z2209,Z6559,Z2209,Z2209⟩,⟨Z3099,(R Z7282 u82 82),Z3099,Z3099⟩,Z3879⟩,⟨⟨Z1293,(R Z5802 u102 102),Z1293,Z1293⟩,⟨(R u49 Z2509 49),Z6723,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3251 127),Z7577,(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R Z4404 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4616 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1392,Z5835,Z1392,Z1392⟩,⟨(R u113 Z2536 113),(R Z6768 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3273 63),(R Z7623 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R (R Z5079 u22 22) u78 78) u86 86) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6095,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2743 113),Z6924,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3557,(R Z7729 u94 94),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z731 15),(R Z5262 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2002 u40 40),Z6440,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2955 113),(R Z7190 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3762⟩,⟨⟨(R Z1048 u22 22),(R (R Z5393 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2330,Z6607,Z2330,Z2330⟩,⟨(R u127 Z3153 127),(R Z7332 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4136 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4720,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u76 Z1439 76),Z5942,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2569 113),(R Z6818 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3324,Z7648,Z3324,Z3324⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5139 u78 78) u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1789 u36 36),(R (R Z6215 u82 82) u108 108),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z6987 u94 94) u108 108),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3616,(R Z7761 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z755 79),(R Z5303 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6492,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u106 Z3005 106),(R Z7235 u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3816⟩,⟨⟨(R u88 Z1159 88),(R Z5515 u90 90),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2362,Z6664,Z2362,Z2362⟩,⟨Z3198,Z7359,Z3198,Z3198⟩,(R (R Z4266 u22 22) u86 86)⟩⟩,⟨⟨⟨Z194,(R (R Z4788 u22 22) u86 86),Z194,Z194⟩,⟨Z1501,Z6007,Z1501,Z1501⟩,⟨(R u113 Z2634 113),Z6840,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3397,Z7682,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z530 15),(R Z5183 u78 78),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1873,Z6260,Z1873,Z1873⟩,⟨(R u127 Z2852 127),Z7006,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3651,Z7813,Z3651,Z3651⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5336 u22 22) u86 86) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z6532 u94 94),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨Z3068,(R Z7254 u82 82),Z3068,Z3068⟩,Z3854⟩,⟨⟨Z1238,Z5645,Z1238,Z1238⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6703,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3227 u94 94),Z7428,(R Z3227 u94 94),(R Z3227 u94 94)⟩,(R (R Z4308 u22 22) u86 86)⟩⟩,⟨⟨⟨Z249,(R (R (R (R Z5057 u22 22) u78 78) u84 84) u86 86),Z249,Z249⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6055,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u100 Z2685 100),(R Z6904 u82 82),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3493,(R Z7702 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5204 u22 22) u84 84) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1929,(R Z6332 u108 108),Z1929,Z1929⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7031,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3725⟩,⟨⟨(R Z966 u84 84),(R (R Z5365 u22 22) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2237 u108 108),Z6567,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3110,(R (R Z7286 u82 82) u108 108),Z3110,Z3110⟩,Z3885⟩,⟨⟨Z1301,(R Z5806 u102 102),Z1301,Z1301⟩,⟨(R u49 Z2516 49),Z6729,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3255 127),(R Z7584 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4436 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4480 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1343,(R Z5812 u102 102),Z1343,Z1343⟩,⟨(R u113 Z2525 113),(R Z6752 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3262 127),Z7589,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z5067 u78 78) u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1629,Z6067,Z1629,Z1629⟩,⟨(R u49 Z2706 49),(R Z6909 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3506,(R Z7709 u94 94),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5223 u84 84) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1934,Z6348,Z1934,Z1934⟩,⟨(R u49 Z2921 49),(R Z7173 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3735⟩,⟨⟨Z978,(R (R Z5371 u22 22) u86 86),Z978,Z978⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),Z6580,(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨(R Z3120 u108 108),(R Z7292 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R Z4016 u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4648,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1398,Z5856,Z1398,Z1398⟩,⟨(R u49 Z2542 49),Z6777,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3294 127),Z7631,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5085 u22 22) u78 78) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z6176 u82 82),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨Z2755,Z6970,Z2755,Z2755⟩,⟨Z3572,Z7739,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5277 u84 84) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2029,Z6453,Z2029,Z2029⟩,⟨Z2972,(R Z7217 u82 82),Z2972,Z2972⟩,Z3771⟩,⟨⟨(R Z1071 u86 86),(R (R Z5407 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2343,Z6616,Z2343,Z2343⟩,⟨(R u127 Z3165 127),Z7339,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4176 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4752 u22 22) u78 78) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1470,(R Z5964 u82 82),Z1470,Z1470⟩,⟨(R Z2593 u82 82),Z6827,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3351,Z7659,Z3351,Z3351⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z5161 u78 78) u102 102),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1817,(R Z6224 u82 82),Z1817,Z1817⟩,⟨(R u63 Z2808 63),Z6992,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3632,Z7768,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5313 u22 22) u86 86) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2107 u42 42),(R Z6503 u94 94),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3025 63),(R (R Z7240 u82 82) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3828⟩,⟨⟨(R u88 Z1216 88),(R (R Z5554 u90 90) u102 102),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2371 u42 42),(R Z6675 u108 108),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3203,Z7392,Z3203,Z3203⟩,(R (R Z4282 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4797 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1510,Z6019,Z1510,Z1510⟩,⟨Z2654,Z6860,Z2654,Z2654⟩,⟨Z3452,Z7687,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z555 79),(R Z5191 u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1894,Z6284,Z1894,Z1894⟩,⟨(R Z2880 u40 40),Z7012,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3680,Z7837,Z3680,Z3680⟩⟩,⟨⟨(R Z887 u22 22),(R (R (R Z5343 u22 22) u86 86) u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2191,Z6545,Z2191,Z2191⟩,⟨Z3087,(R Z7264 u82 82),Z3087,Z3087⟩,Z3864⟩,⟨⟨(R (R Z1282 u73 73) u90 90),(R Z5721 u102 102),(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨(R Z2475 u40 40),Z6712,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3237 63),(R Z7440 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4592 u102 102),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1370,Z5823,Z1370,Z1370⟩,⟨(R u113 Z2529 113),(R (R Z6759 u82 82) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3266 63),Z7594,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u86 86) u102 102),(R (R Z5071 u78 78) u84 84),(R (R (R Z296 u66 66) u86 86) u102 102),(R (R (R Z296 u66 66) u86 86) u102 102)⟩,⟨(R u88 Z1650 88),Z6079,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2719 49),(R Z6914 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3521,(R Z7722 u94 94),Z3521,Z3521⟩⟩,⟨⟨Z679,(R (R Z5229 u84 84) u90 90),Z679,Z679⟩,⟨Z1944,Z6409,Z1944,Z1944⟩,⟨(R u49 Z2932 49),(R Z7178 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3745⟩,⟨⟨Z985,(R (R (R Z5385 u22 22) u86 86) u102 102),Z985,Z985⟩,⟨Z2300,Z6588,Z2300,Z2300⟩,⟨Z3124,Z7304,Z3124,Z3124⟩,Z4048⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4688,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1405,Z5865,Z1405,Z1405⟩,⟨(R u49 Z2546 49),Z6783,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3298 127),(R Z7639 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5109 u78 78) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1737 u42 42),(R Z6195 u82 82),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2777 u22 22),Z6978,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3591,Z7744,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5283 u84 84) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2064 104),Z6464,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2990 u42 42),(R Z7226 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3794⟩,⟨⟨Z1129,(R (R Z5412 u22 22) u86 86),Z1129,Z1129⟩,⟨Z2348,Z6624,Z2348,Z2348⟩,⟨Z3182,(R Z7345 u94 94),Z3182,Z3182⟩,(R Z4240 u84 84)⟩⟩,⟨⟨⟨Z147,(R Z4767 u78 78),Z147,Z147⟩,⟨Z1492,(R Z5985 u94 94),Z1492,Z1492⟩,⟨(R u49 Z2610 49),(R Z6831 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3359,Z7665,Z3359,Z3359⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z5169 u78 78),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z6232 u82 82),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u63 Z2826 63),Z6997,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3639,Z7786,Z3639,Z3639⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R (R Z5327 u22 22) u86 86) u90 90),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z2135 u73 73),(R (R Z6516 u94 94) u108 108),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u127 Z3050 127),(R (R Z7245 u82 82) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3832⟩,⟨⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5572 u90 90),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u106 Z2386 106),(R Z6684 u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3214,(R Z7412 u94 94),Z3214,Z3214⟩,(R (R Z4294 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4870 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1519,Z6027,Z1519,Z1519⟩,⟨(R Z2671 u36 36),(R Z6875 u108 108),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3460,(R (R Z7692 u94 94) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u76 Z599 76),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1912,Z6304,Z1912,Z1912⟩,⟨(R (R Z2885 u24 24) u40 40),Z7023,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3686,(R Z7846 u108 108),Z3686,Z3686⟩⟩,⟨⟨Z922,(R (R Z5352 u22 22) u86 86),Z922,Z922⟩,⟨Z2198,(R Z6552 u108 108),Z2198,Z2198⟩,⟨Z3093,(R Z7269 u82 82),Z3093,Z3093⟩,Z3874⟩,⟨⟨Z1289,(R Z5790 u102 102),Z1289,Z1289⟩,⟨(R Z2479 u40 40),Z6719,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3248 127),Z7568,(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R Z4388 u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4604 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1388,Z5828,Z1388,Z1388⟩,⟨(R u113 Z2533 113),(R Z6763 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3270 63),Z7611,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z5075 u22 22) u78 78) u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6087,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2733 113),Z6920,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3542,(R (R Z7726 u94 94) u108 108),Z3542,Z3542⟩⟩,⟨⟨Z695,(R (R Z5249 u84 84) u102 102),Z695,Z695⟩,⟨(R Z1998 u40 40),Z6420,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2947 113),(R Z7185 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3759⟩,⟨⟨Z1023,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1023,Z1023⟩,⟨Z2319,Z6596,Z2319,Z2319⟩,⟨(R u63 Z3140 63),Z7329,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R (R Z4127 u22 22) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4708,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u76 Z1426 76),(R Z5886 u82 82),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2550 49),Z6808,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3318,Z7644,Z3318,Z3318⟩⟩,⟨⟨Z364,(R Z5134 u78 78),Z364,Z364⟩,⟨(R Z1786 u36 36),(R Z6204 u82 82),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2790,(R Z6983 u94 94),Z2790,Z2790⟩,⟨Z3613,Z7756,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z751 79),(R Z5298 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6484,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u106 Z2997 106),(R Z7232 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3810⟩,⟨⟨(R Z1154 u24 24),(R (R Z5416 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2356,(R Z6656 u108 108),Z2356,Z2356⟩,⟨Z3195,(R Z7351 u94 94),Z3195,Z3195⟩,(R (R (R Z4258 u22 22) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4780 u84 84),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1496 u94 94),Z5996,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2624 113),(R Z6836 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3392,(R Z7679 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u1 Z426 1),(R Z5180 u78 78),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u100 Z1860 100),(R Z6252 u94 94),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u127 Z2841 127),Z7001,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3645,Z7807,Z3645,Z3645⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5332 u22 22) u86 86) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u106 Z2170 106),(R Z6527 u94 94),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3061 127),(R Z7249 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3847⟩,⟨⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5581 u90 90),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6695,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3224,(R Z7423 u94 94),Z3224,Z3224⟩,(R (R Z4302 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4889,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6040,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u100 Z2679 100),Z6882,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3488,(R Z7696 u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u76 Z608 76),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1920 u102 102),Z6316,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u88 Z2898 88),(R Z7027 u108 108),(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3703,Z7852,Z3703,Z3703⟩⟩,⟨⟨Z961,(R (R Z5361 u22 22) u86 86),Z961,Z961⟩,⟨Z2229,Z6560,Z2229,Z2229⟩,⟨Z3101,(R (R Z7283 u82 82) u108 108),Z3101,Z3101⟩,Z3880⟩,⟨⟨Z1295,(R Z5803 u102 102),Z1295,Z1295⟩,⟨(R u49 Z2510 49),(R Z6726 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3252 127),(R Z7578 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4408 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z4620 u102 102),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1393,Z5837,Z1393,Z1393⟩,⟨(R u113 Z2537 113),Z6769,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3274 63),(R Z7626 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5080 u22 22) u78 78) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6096,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2744 113),Z6929,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3561,(R Z7730 u94 94),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z732 15),(R Z5264 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z2004 104),Z6444,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2956 113),(R (R Z7191 u82 82) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3763⟩,⟨⟨Z1063,(R (R Z5394 u22 22) u86 86),Z1063,Z1063⟩,⟨Z2339,Z6608,Z2339,Z2339⟩,⟨(R u127 Z3154 127),Z7333,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4724,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5950,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2570 113),Z6819,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3325,Z7649,Z3325,Z3325⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5144 u78 78),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u100 Z1796 100),(R (R Z6216 u82 82) u108 108),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6988 u94 94),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3617,Z7763,Z3617,Z3617⟩⟩,⟨⟨(R u79 Z757 79),(R Z5307 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2083,(R Z6495 u94 94),Z2083,Z2083⟩,⟨(R u106 Z3008 106),(R Z7236 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3817⟩,⟨⟨(R u88 Z1161 88),(R (R Z5533 u90 90) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2363,Z6667,Z2363,Z2363⟩,⟨Z3199,Z7360,Z3199,Z3199⟩,(R (R Z4270 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1503,(R Z6011 u108 108),Z1503,Z1503⟩,⟨(R u113 Z2635 113),Z6845,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3399,Z7683,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z531 15),(R Z5185 u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1874,Z6264,Z1874,Z1874⟩,⟨Z2855,Z7007,Z2855,Z2855⟩,⟨Z3661,Z7815,Z3661,Z3661⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5337 u22 22) u86 86) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 (R u74 Z2181 74) 106),Z6535,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨Z3071,(R Z7255 u82 82),Z3071,Z3071⟩,Z3859⟩,⟨⟨Z1241,(R Z5678 u102 102),Z1241,Z1241⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6704,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3228 u94 94),(R Z7429 u108 108),(R Z3228 u94 94),(R Z3228 u94 94)⟩,(R (R Z4310 u22 22) u86 86)⟩⟩,⟨⟨⟨Z258,(R (R (R Z5059 u78 78) u84 84) u90 90),Z258,Z258⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6056,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u100 Z2687 100),(R Z6905 u82 82),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3495,(R Z7703 u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1930,Z6336,Z1930,Z1930⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7032,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3726⟩,⟨⟨(R Z967 u84 84),(R (R Z5367 u22 22) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2238 u108 108),Z6568,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3112,(R Z7287 u82 82),Z3112,Z3112⟩,Z3886⟩,⟨⟨Z1303,(R Z5807 u102 102),Z1303,Z1303⟩,⟨(R u49 Z2517 49),Z6730,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3257 127),(R Z7585 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4492,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1364,(R Z5813 u102 102),Z1364,Z1364⟩,⟨(R u113 Z2526 113),(R (R Z6753 u82 82) u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3263 127),Z7591,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z5068 u78 78) u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1630 u24 24),Z6068,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2707 49),(R Z6911 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3510,(R Z7710 u94 94),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5224 u84 84) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1941,Z6404,Z1941,Z1941⟩,⟨(R u49 Z2926 49),(R Z7175 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3738⟩,⟨⟨Z979,(R (R Z5372 u22 22) u86 86),Z979,Z979⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),(R Z6583 u108 108),(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨(R Z3121 u108 108),Z7295,(R Z3121 u108 108),(R Z3121 u108 108)⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4676,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1399,Z5857,Z1399,Z1399⟩,⟨(R u49 Z2543 49),Z6778,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3295 127),Z7632,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5086 u22 22) u78 78) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z6184 u82 82),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨Z2767,Z6972,Z2767,Z2767⟩,⟨Z3575,Z7740,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5279 u84 84) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6455,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2978,(R (R Z7222 u82 82) u108 108),Z2978,Z2978⟩,Z3773⟩,⟨⟨(R Z1072 u86 86),(R (R Z5408 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2344,Z6619,Z2344,Z2344⟩,⟨(R u127 Z3166 127),Z7340,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4757 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1471,Z5968,Z1471,Z1471⟩,⟨Z2594,Z6828,Z2594,Z2594⟩,⟨Z3352,(R Z7662 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z5163 u78 78) u102 102),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z6227 u82 82),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u63 Z2811 63),Z6993,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3633,(R Z7771 u108 108),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5318 u22 22) u86 86) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2108 u42 42),(R Z6504 u94 94),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3037 63),(R (R Z7242 u82 82) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3829⟩,⟨⟨(R u88 Z1217 88),(R (R Z5555 u90 90) u102 102),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u106 Z2375 106),(R Z6676 u108 108),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3208,Z7395,Z3208,Z3208⟩,(R (R Z4284 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4798 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1512,Z6020,Z1512,Z1512⟩,⟨Z2665,Z6861,Z2665,Z2665⟩,⟨Z3455,(R Z7688 u94 94),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z557 79),(R Z5192 u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1896,Z6288,Z1896,Z1896⟩,⟨(R (R Z2882 u24 24) u40 40),Z7013,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3682,(R Z7843 u108 108),Z3682,Z3682⟩⟩,⟨⟨Z888,(R (R Z5348 u22 22) u86 86),Z888,Z888⟩,⟨Z2192,Z6547,Z2192,Z2192⟩,⟨Z3088,(R Z7266 u82 82),Z3088,Z3088⟩,Z3866⟩,⟨⟨(R Z1283 u90 90),(R Z5723 u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2476 u40 40),(R Z6714 u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3238 63),(R Z7441 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4597 u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1371,Z5824,Z1371,Z1371⟩,⟨(R u113 Z2530 113),(R Z6760 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3267 63),Z7596,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R (R (R Z298 u66 66) u78 78) u86 86) u102 102),(R (R Z5072 u78 78) u84 84),(R (R (R (R Z298 u66 66) u78 78) u86 86) u102 102),(R (R (R (R Z298 u66 66) u78 78) u86 86) u102 102)⟩,⟨(R Z1655 u94 94),Z6080,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2727 113),(R Z6915 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3524,(R (R Z7723 u94 94) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z691,(R (R Z5230 u84 84) u90 90),Z691,Z691⟩,⟨Z1977,Z6411,Z1977,Z1977⟩,⟨(R u113 Z2940 113),(R Z7180 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3746⟩,⟨⟨Z986,(R (R (R Z5386 u22 22) u86 86) u102 102),Z986,Z986⟩,⟨Z2313,Z6591,Z2313,Z2313⟩,⟨(R u63 Z3127 63),Z7320,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4124 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4692,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1407,Z5866,Z1407,Z1407⟩,⟨(R u49 Z2547 49),Z6790,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3299 127),(R Z7640 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z349,(R (R Z5110 u78 78) u90 90),Z349,Z349⟩,⟨(R u106 (R u100 Z1752 100) 106),(R Z6196 u82 82),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R Z2778 u22 22),Z6979,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3593,Z7745,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5284 u84 84) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2065 104),Z6472,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2991 u42 42),(R (R Z7227 u82 82) u94 94),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3797⟩,⟨⟨Z1141,(R (R Z5413 u22 22) u86 86),Z1141,Z1141⟩,⟨Z2350,Z6627,Z2350,Z2350⟩,⟨Z3184,(R (R Z7348 u94 94) u108 108),Z3184,Z3184⟩,(R Z4252 u84 84)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R (R Z4768 u22 22) u84 84) u86 86),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1493,(R Z5988 u94 94),Z1493,Z1493⟩,⟨(R u113 Z2621 113),(R Z6833 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3375,(R Z7673 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z5170 u78 78),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u100 Z1854 100),Z6236,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2834 127),Z6998,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3641,(R Z7787 u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R (R Z5328 u22 22) u86 86) u90 90),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u106 Z2167 106),(R Z6520 u94 94),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3051 127),(R (R Z7246 u82 82) u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3842⟩,⟨⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5573 u90 90),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z6688 u108 108),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3215,Z7413,Z3215,Z3215⟩,(R (R Z4296 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4872 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6028,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2672 u36 36),(R Z6876 u108 108),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3462,(R Z7693 u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨Z1917,Z6311,Z1917,Z1917⟩,⟨(R u88 Z2892 88),Z7024,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3688,(R Z7848 u108 108),Z3688,Z3688⟩⟩,⟨⟨Z940,(R (R (R Z5354 u22 22) u86 86) u102 102),Z940,Z940⟩,⟨Z2199,Z6555,Z2199,Z2199⟩,⟨Z3094,(R Z7270 u82 82),Z3094,Z3094⟩,Z3875⟩,⟨⟨Z1290,(R Z5791 u102 102),Z1290,Z1290⟩,⟨(R u104 Z2495 104),(R Z6720 u94 94),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3249 127),Z7574,(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4392 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4608 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1389,Z5830,Z1389,Z1389⟩,⟨(R u113 Z2534 113),Z6764,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3271 63),Z7619,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5076 u22 22) u78 78) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6088,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6921 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3543,(R Z7727 u94 94),Z3543,Z3543⟩⟩,⟨⟨(R Z697 u10 10),(R Z5257 u84 84),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1999 u40 40),(R Z6432 u108 108),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2952 113),(R Z7186 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3760⟩,⟨⟨(R Z1045 u22 22),(R (R Z5391 u22 22) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2326,Z6599,Z2326,Z2326⟩,⟨(R u127 Z3151 127),Z7330,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R (R Z4128 u22 22) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4712,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1427,Z5890,Z1427,Z1427⟩,⟨(R u49 Z2551 49),Z6815,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3320,Z7646,Z3320,Z3320⟩⟩,⟨⟨(R Z375 u40 40),(R Z5135 u78 78),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1787 u36 36),(R Z6211 u82 82),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2800 u102 102),(R Z6984 u94 94),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3614,Z7757,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z752 79),(R Z5299 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6488,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z3002,(R (R Z7233 u82 82) u108 108),Z3002,Z3002⟩,Z3813⟩,⟨⟨(R u88 Z1156 88),(R (R Z5417 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2357,Z6660,Z2357,Z2357⟩,⟨Z3196,(R Z7352 u94 94),Z3196,Z3196⟩,(R (R (R Z4260 u22 22) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R Z4783 u84 84),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R Z1497 u94 94),Z5999,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2632 113),(R Z6837 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3393,(R Z7680 u108 108),Z3393,Z3393⟩⟩,⟨⟨(R Z429 u10 10),(R Z5181 u78 78),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6255,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u127 Z2847 127),(R Z7004 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3647,(R Z7810 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5334 u22 22) u86 86) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z6528 u94 94),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u127 Z3062 127),(R Z7251 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3848⟩,⟨⟨Z1235,Z5595,Z1235,Z1235⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6696,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3225 u94 94),Z7424,(R Z3225 u94 94),(R Z3225 u94 94)⟩,(R (R Z4304 u22 22) u86 86)⟩⟩,⟨⟨⟨Z244,Z4890,Z244,Z244⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6043,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u100 Z2681 100),Z6883,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3489,(R Z7697 u94 94),Z3489,Z3489⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R (R Z5202 u22 22) u84 84) u86 86),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R Z1922 u102 102),Z6328,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7028 u108 108),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3704⟩,⟨⟨(R Z964 u84 84),(R (R Z5362 u22 22) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2230,Z6563,Z2230,Z2230⟩,⟨Z3106,(R (R Z7284 u82 82) u108 108),Z3106,Z3106⟩,Z3881⟩,⟨⟨Z1297,(R Z5804 u102 102),Z1297,Z1297⟩,⟨(R u49 Z2514 49),Z6727,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3253 127),(R Z7580 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4419 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4628,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1394,Z5853,Z1394,Z1394⟩,⟨(R u113 Z2538 113),(R Z6774 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3291 127),Z7627,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5082 u22 22) u78 78) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6099,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2745 113),Z6930,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3563,(R Z7731 u94 94),Z3563,Z3563⟩⟩,⟨⟨(R u15 Z735 15),(R Z5265 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z2006 104),Z6446,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2958 113),(R Z7199 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3764⟩,⟨⟨Z1064,(R (R Z5395 u22 22) u86 86),Z1064,Z1064⟩,⟨Z2340,(R Z6611 u108 108),Z2340,Z2340⟩,⟨(R u127 Z3162 127),Z7335,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4144 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4728,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1447,Z5955,Z1447,Z1447⟩,⟨(R u113 Z2572 113),(R Z6824 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3326,Z7650,Z3326,Z3326⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5147 u78 78),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u100 Z1799 100),(R Z6219 u82 82),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6989 u94 94),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3618,Z7764,Z3618,Z3618⟩⟩,⟨⟨Z758,(R Z5308 u84 84),Z758,Z758⟩,⟨Z2096,(R Z6496 u94 94),Z2096,Z2096⟩,⟨(R Z3013 u90 90),(R Z7237 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3823⟩,⟨⟨(R u88 Z1162 88),(R Z5536 u90 90),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2364,Z6668,Z2364,Z2364⟩,⟨Z3200,Z7361,Z3200,Z3200⟩,(R (R Z4272 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4793 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1504,(R Z6012 u108 108),Z1504,Z1504⟩,⟨(R u113 Z2636 113),Z6846,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3403,Z7684,Z3403,Z3403⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5188 u78 78),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1885,Z6272,Z1885,Z1885⟩,⟨Z2859,Z7008,Z2859,Z2859⟩,⟨Z3663,Z7816,Z3663,Z3663⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5338 u22 22) u86 86) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6536,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨Z3079,(R Z7256 u82 82),Z3079,Z3079⟩,Z3860⟩,⟨⟨Z1242,Z5695,Z1242,Z1242⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6707,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3229 u94 94),Z7430,(R Z3229 u94 94),(R Z3229 u94 94)⟩,(R (R Z4312 u22 22) u86 86)⟩⟩,⟨⟨⟨Z262,(R (R Z5061 u78 78) u84 84),Z262,Z262⟩,⟨Z1606,(R Z6060 u94 94),Z1606,Z1606⟩,⟨(R u100 Z2690 100),(R (R Z6906 u82 82) u94 94),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3496,(R Z7704 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5206 u22 22) u84 84) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1931,Z6339,Z1931,Z1931⟩,⟨Z2912,Z7034,Z2912,Z2912⟩,Z3729⟩,⟨⟨Z972,(R (R Z5368 u22 22) u86 86),Z972,Z972⟩,⟨(R Z2240 u108 108),Z6571,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3115,(R Z7289 u82 82),Z3115,Z3115⟩,(R (R Z3986 u22 22) u86 86)⟩,⟨⟨Z1306,(R Z5809 u102 102),Z1306,Z1306⟩,⟨(R u49 Z2518 49),(R Z6748 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3258 127),(R Z7586 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩,Z4456⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25130 ok25130)
