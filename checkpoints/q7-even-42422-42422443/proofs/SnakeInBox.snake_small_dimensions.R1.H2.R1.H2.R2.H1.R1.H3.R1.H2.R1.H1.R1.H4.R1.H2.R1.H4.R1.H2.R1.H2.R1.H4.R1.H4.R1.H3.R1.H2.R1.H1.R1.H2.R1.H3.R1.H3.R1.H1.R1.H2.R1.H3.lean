import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s18385 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855401031261475225664) (lf 57349) (lf 57349)) (node (lf 614467) (lf 127550328635412) (lf 614467) (lf 614467)) (lf 2056427) (lf 3539325)) (node (node (lf 82209907429036952849072136) (lf 9150566958536455831630) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 53331750412365) (lf 891820483057057840) (lf 53331750412365) (lf 53331750412365)) (lf 16712130803) (lf 117657408552976)) (node (node (lf 1826971) (lf 108858027065380) (lf 1826971) (lf 1826971)) (lf 8120967253) (lf 8658034801) (lf 8855401011470265925660)) (node (node (lf 1433647) (lf 909801896485748744) (lf 1433647) (lf 1433647)) (lf 1153045214564941984) (lf 3522881) (lf 837769591349788726))) (node (node (node (lf 4630683653) (lf 117661569302606) (lf 4630683653) (lf 4630683653)) (node (lf 1630279) (lf 115455969345556) (lf 1630279) (lf 1630279)) (lf 16040911055) (lf 954868679756505152)) (node (node (lf 10182981046450943836164) (lf 9150666047623862812768) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 123159329751184) (lf 1044956066809086000) (lf 123159329751184) (lf 123159329751184)) (lf 8389615675) (lf 9298122862643030704144)) (node (node (lf 12953329821) (lf 990896932522786854) (lf 12953329821) (lf 12953329821)) (lf 9224371956933029609626) (lf 9482761497348356702400) (lf 8264979106917989695528)) (node (node (lf 62125695639569) (lf 882780298319101960) (lf 62125695639569) (lf 62125695639569)) (lf 1925315) (lf 3244363) (lf 1135007169977614390))) (node (node (node (lf 7305658333200028598407) (lf 138552827412566) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99739700883462732043010058) (lf 114354578489380) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 141303419314385) (lf 1117015865977405536)) (node (node (lf 10537361555) (lf 936823495659749384) (lf 10537361555) (lf 10537361555)) (node (lf 8929188018558074372242) (lf 120953527566396) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 14020088513050138345532) (lf 8855274910680699322396)) (node (node (lf 100617059377319) (lf 107764957872178) (lf 100617059377319) (lf 100617059377319)) (lf 51132995575837) (lf 3391773) (lf 1080956277062467624)) (node (node (lf 1581225) (lf 882780301003620360) (lf 1581225) (lf 1581225)) (lf 7047274535) (lf 3391835) (lf 963872580610654266))) (node (node (node (lf 3154255887) (lf 1135023662652096588) (lf 3154255887) (lf 3154255887)) (node (lf 44535523139655) (lf 120953527566372) (lf 44535523139655) (lf 44535523139655)) (lf 2040051) (lf 8855220860888101011472)) (node (node (lf 120957017759898) (lf 111063492804628) (lf 120957017759898) (lf 120957017759898)) (node (lf 120960574963908) (lf 7674755370644922777670) (lf 120960574963908) (lf 120960574963908)) (lf 2105591) (lf 136349911810076)) (node (node (lf 57727112241161) (lf 108864469827654) (lf 57727112241161) (lf 57727112241161)) (lf 1826911) (lf 3162419) (lf 116559910174766)) (node (node (lf 516151) (lf 91262686642196) (lf 516151) (lf 516151)) (lf 13282196222757368004648) (lf 3285391) (lf 119859653066816)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150666030031676768320) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1663171) (lf 936856480001851412) (lf 1663171) (lf 1663171)) (lf 13429734148749317144652) (lf 3441023)) (node (node (lf 10805715081) (lf 9298122900026426048596) (lf 10805715081) (lf 10805715081)) (node (lf 53331750412305) (lf 1044942872669356080) (lf 53331750412305) (lf 53331750412305)) (lf 16577781975) (lf 136349106503696)) (node (node (lf 8191210140627507527822) (lf 115455096930340) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 1549304248956272724) (lf 8657969217) (lf 8855446047466539712540)) (node (node (lf 91277957943850287122137102) (lf 1044909887320129544) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 942181) (lf 3227973) (lf 864791189114060854))) (node (node (node (lf 1613957) (lf 136353267253326) (lf 1613957) (lf 1613957)) (node (lf 12027736550504384708614) (lf 936839987327189028) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1974385) (lf 14228676692)) (node (node (lf 12282159251) (lf 74773166194696) (lf 12282159251) (lf 12282159251)) (node (lf 1728595) (lf 909834881834975292) (lf 1728595) (lf 1728595)) (lf 16980599003) (lf 9150666003643397701648)) (node (node (lf 15101075617) (lf 91266713640998) (lf 15101075617) (lf 15101075617)) (lf 68725987057755) (lf 3293443) (lf 8265006128515753967656)) (node (node (lf 11216124835161333628944) (lf 1044909887320358920) (lf 11216124835161333628944) (lf 11216124835161333628944)) (lf 7047258181) (lf 3457359) (lf 105565599039546))) (node (node (node (lf 92918464454791) (lf 138553095848026) (lf 92918464454791) (lf 92918464454791)) (node (lf 128657491845314) (lf 945863679390810148) (lf 128657491845314) (lf 128657491845314)) (lf 140753663541456) (lf 9150287701274697891856)) (node (node (lf 14698111123) (lf 1044909887320743944) (lf 14698111123) (lf 14698111123)) (node (lf 6241820755) (lf 7674755369545411149892) (lf 6241820755) (lf 6241820755)) (lf 140754468946140) (lf 7822284264148849655836)) (node (node (lf 127005875364007) (lf 909834883244310596) (lf 127005875364007) (lf 127005875364007)) (lf 139103322218715) (lf 3178789) (lf 9298167911833444024360)) (node (node (lf 136352328237224) (lf 8117504215927661133832) (lf 136352328237224) (lf 136352328237224)) (lf 15638257863) (lf 3440993) (lf 8265105217603160948794))) (node (node (node (lf 5301985295) (lf 1135026961187029068) (lf 5301985295) (lf 5301985295)) (node (lf 131405666967755) (lf 1044926379994775590) (lf 131405666967755) (lf 131405666967755)) (lf 16980582613) (lf 102264245534736)) (node (node (lf 221199) (lf 120952655151124) (lf 221199) (lf 221199)) (node (lf 135804116164807) (lf 945866979670638666) (lf 135804116164807) (lf 135804116164807)) (lf 2056439) (lf 963856087936237596)) (node (node (lf 57727649128457) (lf 1044949469739343952) (lf 57727649128457) (lf 57727649128457)) (lf 778319) (lf 3522871) (lf 131953073193006)) (node (node (lf 1564855) (lf 108856349163540) (lf 1564855) (lf 1564855)) (lf 136905372803301) (lf 3506545) (lf 138551351017536)))) (node (node (node (node (lf 1204359) (lf 14227767372) (lf 1204359) (lf 1204359)) (node (lf 11953940561512599404548) (lf 107759387836436) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 7584210991) (lf 13087408144)) (node (node (lf 1204243) (lf 8265123247394833252438) (lf 1204243) (lf 1204243)) (node (lf 62127843418129) (lf 936859778536783920) (lf 62127843418129) (lf 62127843418129)) (lf 2039929) (lf 1116971880478769168)) (node (node (lf 4362346525) (lf 7248535588) (lf 4362346525) (lf 4362346525)) (lf 121510733439179) (lf 17249050849) (lf 9298239962830412316700)) (node (node (lf 35737416622121) (lf 936823494652755976) (lf 35737416622121) (lf 35737416622121)) (lf 1892581) (lf 3162439) (lf 123157516910646))) (node (node (node (lf 10134560903) (lf 123159530176596) (lf 10134560903) (lf 10134560903)) (node (lf 127008023044231) (lf 107756703318052) (lf 127008023044231) (lf 127008023044231)) (lf 62129722499121) (lf 16107724912)) (node (node (lf 14429905047) (lf 105012487651336) (lf 14429905047) (lf 14429905047)) (node (lf 102158438002440724053245970) (lf 107759387836476) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16846250203) (lf 95667980976156)) (node (node (lf 1315073083908046852) (lf 108864469516336) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 51133398229021) (lf 3457297) (lf 116559507521576)) (node (node (lf 11437512784544503480342) (lf 74774038855688) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 6778560549) (lf 3244369) (lf 9150449853951027707962))) (node (node (node (lf 92368641532038) (lf 136355548954736) (lf 92368641532038) (lf 92368641532038)) (node (lf 59928551710789) (lf 936859778536783908) (lf 59928551710789) (lf 59928551710789)) (lf 8255332403) (lf 756683907336044560)) (node (node (lf 10478020867438799962132) (lf 6375637012) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 6241820741) (lf 7748569367438147846212) (lf 6241820741) (lf 6241820741)) (lf 1007735) (lf 9298023790048298139676)) (node (node (lf 1035927981128999046) (lf 945863680263340100) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 139103322218709) (lf 3309861) (lf 7822284274044454305838)) (node (node (lf 137451705688218) (lf 1044909887589253128) (lf 137451705688218) (lf 137451705688218)) (lf 16577781959) (lf 3539297) (lf 9298167921729048674362))) (node (node (node (lf 11745222791) (lf 1135039055815114828) (lf 11745222791) (lf 11745222791)) (node (lf 113813078204559) (lf 909818391442309158) (lf 113813078204559) (lf 113813078204559)) (lf 2072805) (lf 7822284257551779889168)) (node (node (lf 86441664369572614215221262) (lf 7248535572) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 999917328870719638) (lf 1044950569519480914) (lf 999917328870719638) (lf 999917328870719638)) (lf 1958111) (lf 1116978477548535836)) (node (node (lf 15637749927) (lf 1044956072647655516) (lf 15637749927) (lf 15637749927)) (lf 1827023) (lf 3506491) (lf 1116988373153185838)) (node (node (lf 11806208975238779502624) (lf 7248150548) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 1117020816129425576) (lf 3449251) (lf 1116998268757835840)))) (node (node (node (node (lf 1409359877) (lf 16107044940) (lf 1409359877) (lf 1409359877)) (node (lf 116561454579844) (lf 111057922768916) (lf 116561454579844) (lf 116561454579844)) (lf 16175194319) (lf 13087653934)) (node (node (lf 14161207443) (lf 9150666042126304673878) (lf 14161207443) (lf 14161207443)) (node (lf 123709085573265) (lf 990906273405468720) (lf 123709085573265) (lf 123709085573265)) (lf 17249018089) (lf 8855391997673941401616)) (node (node (lf 794657) (lf 882810541465698342) (lf 794657) (lf 794657)) (lf 121510733373595) (lf 17249018049) (lf 7822203205952626606120)) (node (node (lf 62126769446959) (lf 747672308155727880) (lf 62126769446959) (lf 62126769446959)) (lf 1925351) (lf 3293511) (lf 963870381587398710))) (node (node (node (lf 13355835527) (lf 119861129461846) (lf 13355835527) (lf 13355835527)) (node (lf 1035945575395639430) (lf 120952453464100) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 111225898279995991998988336) (lf 1008922877850550356)) (node (node (lf 1269787) (lf 891817738707189768) (lf 1269787) (lf 1269787)) (node (lf 118211795902611) (lf 111057922768956) (lf 118211795902611) (lf 118211795902611)) (lf 14020102025499227553884) (lf 102265050841116)) (node (node (lf 1315106069256880132) (lf 114355585286192) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 68725987057741) (lf 3293461) (lf 131952670539816)) (node (node (lf 1581239) (lf 7674728314962298044424) (lf 1581239) (lf 1581239)) (lf 1892455) (lf 3277139) (lf 123157785346106))) (node (node (node (lf 1286289) (lf 963883575726948428) (lf 1286289) (lf 1286289)) (node (lf 59929625501773) (lf 990906273405468708) (lf 59929625501773) (lf 59929625501773)) (lf 1990867) (lf 95667175669776)) (node (node (lf 10478164998020038606868) (lf 6375751700) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 121510330785989) (lf 945863681135755332) (lf 121510330785989) (lf 121510330785989)) (lf 974943) (lf 117658213859356)) (node (node (lf 22542605918217) (lf 1044942872669577284) (lf 22542605918217) (lf 22542605918217)) (lf 1008927827197329564) (lf 3424553) (lf 9150449847353957941294)) (node (node (lf 68723839311901) (lf 107756703219732) (lf 68723839311901) (lf 68723839311901)) (lf 1908841) (lf 3228009) (lf 12885524544))) (node (node (node (lf 1187857) (lf 8855401038958056620110) (lf 1187857) (lf 1187857)) (node (lf 8781650092566125297806) (lf 114354578489392) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2023543) (lf 9150449830861283524624)) (node (node (lf 1564833) (lf 12818284580) (lf 1564833) (lf 1564833)) (lf 712789) (lf 8658067577) (lf 8855364982673246896156)) (node (node (lf 1532079) (lf 74769206771720) (lf 1532079) (lf 1532079)) (lf 123709890896033) (lf 3408193) (lf 9150548926545760272430)) (node (node (lf 11806492703664705503264) (lf 111055640952852) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 7315742795) (lf 3375485) (lf 8855392024062220468288))))) (node (node (node (node (node (lf 90117) (lf 8855446067257749012544) (lf 90117) (lf 90117)) (node (lf 680003) (lf 7248248852) (lf 680003) (lf 680003)) (lf 1925323) (lf 3359103)) (node (node (lf 10035389090458612408328) (lf 9298140911126400680014) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 62127843434573) (lf 909834881834975280) (lf 62127843434573) (lf 62127843434573)) (lf 16712130791) (lf 119856431841296)) (node (node (lf 1237135) (lf 111063492804644) (lf 1237135) (lf 1237135)) (lf 794709) (lf 8658034785) (lf 9150548916650155622428)) (node (node (lf 26941189316623) (lf 936823494652624904) (lf 26941189316623) (lf 26941189316623)) (lf 9445746397716005126304) (lf 3547567) (lf 8855274924974350483510))) (node (node (node (lf 4630814725) (lf 119860592590926) (lf 4630814725) (lf 4630814725)) (node (lf 12027736550504854511682) (lf 120953527566356) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16040911023) (lf 1135012667535679552)) (node (node (lf 1237015) (lf 9298240000213807661152) (lf 1237015) (lf 1237015)) (node (lf 131955422773392) (lf 120953527566384) (lf 131955422773392) (lf 131955422773392)) (lf 8255135803) (lf 9150566924451595370512)) (node (node (lf 15100813469) (lf 1044940128051331110) (lf 15100813469) (lf 15100813469)) (lf 9224371956382669815962) (lf 3187075) (lf 105564391079976)) (node (node (lf 62126769446929) (lf 909801896485978120) (lf 62126769446929) (lf 62126769446929)) (lf 1089999768121016514) (lf 3391821) (lf 8265096208204882935862))) (node (node (node (lf 1122313) (lf 123159932829786) (lf 1122313) (lf 1122313)) (node (lf 129207314800843) (lf 7248248868) (lf 129207314800843) (lf 129207314800843)) (lf 1153054011731804368) (lf 7084252365015470014480)) (node (node (lf 12550643867) (lf 945830694914506760) (lf 12550643867) (lf 12550643867)) (node (lf 8929206032956583854226) (lf 127550597431356) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 14020102025498287898684) (lf 9150422815860589019164)) (node (node (lf 96218610196615) (lf 107764957872188) (lf 96218610196615) (lf 96218610196615)) (lf 68725718556701) (lf 3490077) (lf 1116985074618302504)) (node (node (lf 2040001) (lf 7674755336560062316552) (lf 2040001) (lf 2040001)) (lf 6912794663) (lf 3490139) (lf 1008908577555447866))) (node (node (node (lf 5301739535) (lf 1008923970718318668) (lf 5301739535) (lf 5301739535)) (node (lf 100949364644900102929465358) (lf 127550597431332) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2072819) (lf 9150368766067990708240)) (node (node (lf 270363) (lf 111057050353684) (lf 270363) (lf 270363)) (node (lf 1761367) (lf 909835983628353606) (lf 1761367) (lf 1761367)) (lf 2105583) (lf 138548935098396)) (node (node (lf 26940786647049) (lf 1044946177043005514) (lf 26940786647049) (lf 26940786647049)) (lf 794719) (lf 3359031) (lf 117659421818926)) (node (node (lf 516143) (lf 91263491948564) (lf 516143) (lf 516143)) (lf 13282196226605860028456) (lf 3375473) (lf 123158187999296)))) (node (node (node (node (lf 1106053) (lf 9298239982621621616704) (lf 1106053) (lf 1106053)) (node (lf 1728707) (lf 945863679390810132) (lf 1728707) (lf 1728707)) (lf 13429788191944845590604) (lf 3473791)) (node (node (lf 14026940553) (lf 8855446078252865290324) (lf 14026940553) (lf 14026940553)) (node (lf 62127843434513) (lf 107759387836464) (lf 62127843434513) (lf 62127843434513)) (lf 16577781943) (lf 138548129792016)) (node (node (lf 1318945) (lf 127556167467044) (lf 1318945) (lf 1318945)) (lf 51133398278219) (lf 8657838145) (lf 9150593952646429409308)) (node (node (lf 11745419407) (lf 747672307484622856) (lf 11745419407) (lf 11745419407)) (lf 876647) (lf 3260741) (lf 7822284278442500816950))) (node (node (node (lf 4764803079) (lf 138552290541646) (lf 4764803079) (lf 4764803079)) (node (lf 98531217821735768159698950) (lf 1044926379994693668) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129856946281) (lf 14362894422)) (node (node (lf 14429642899) (lf 105012487553032) (lf 14429642899) (lf 14429642899)) (node (lf 50033618231379) (lf 936856480001851452) (lf 50033618231379) (lf 50033618231379)) (lf 16980598971) (lf 9298275985030361579536)) (node (node (lf 303139) (lf 12818202672) (lf 303139) (lf 303139)) (lf 53332555816989) (lf 3211529) (lf 8855301938875533361192)) (node (node (lf 11289668611578869858322) (lf 74774038839304) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 7047258149) (lf 3490127) (lf 7822284280641524072506))) (node (node (node (lf 92918464454789) (lf 131956428636256) (lf 92918464454789) (lf 92918464454789)) (node (lf 44535388921925) (lf 990899676335603748) (lf 44535388921925) (lf 44535388921925)) (lf 1153054011731804368) (lf 6420223621556246741008)) (node (node (lf 14698373275) (lf 105012488142856) (lf 14698373275) (lf 14698373275)) (node (lf 5704933445) (lf 7748542345840383574084) (lf 5704933445) (lf 5704933445)) (lf 1056891) (lf 8265006121918684200988)) (node (node (lf 819750800968704134) (lf 936856480001851455) (lf 819750800968704134) (lf 819750800968704134)) (lf 123709890977949) (lf 3195173) (lf 102266258800686)) (node (node (lf 1531963) (lf 8560226073697495678984) (lf 1531963) (lf 1531963)) (lf 15638257831) (lf 3473761) (lf 9150548933142830039098))) (node (node (node (lf 9731956871) (lf 1080987063388209228) (lf 9731956871) (lf 9731956871)) (node (lf 114912858300559) (lf 91266713255974) (lf 114912858300559) (lf 114912858300559)) (lf 2072825) (lf 9150422809263519252496)) (node (node (lf 778267) (lf 127556167467028) (lf 778267) (lf 778267)) (node (lf 118211661586583) (lf 1044946171472969802) (lf 118211661586583) (lf 118211661586583)) (lf 2056431) (lf 981870486714155036)) (node (node (lf 10920688686960707141640) (lf 990907373118521426) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1843423) (lf 3359035) (lf 136351119769646)) (node (node (lf 1564847) (lf 114354578391060) (lf 1564847) (lf 1564847)) (lf 132506789388457) (lf 3539313) (lf 927847081589702720)))) (node (node (node (node (lf 1597575) (lf 14362001484) (lf 1597575) (lf 1597575)) (node (lf 11953940565910645915652) (lf 945866977925742612) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7449731119) (lf 1116999919636250640)) (node (node (lf 3422724115) (lf 8855446079352376918102) (lf 3422724115) (lf 3422724115)) (node (lf 62128917192721) (lf 990902974870536240) (lf 62128917192721) (lf 62128917192721)) (lf 1693423836756623464) (lf 8043708236831480463376)) (node (node (lf 6509830173) (lf 105014500917286) (lf 6509830173) (lf 6509830173)) (lf 138003542139091) (lf 17249050817) (lf 9298275991627431346204)) (node (node (lf 26941189333009) (lf 990866690986508296) (lf 26941189333009) (lf 26941189333009)) (lf 1925349) (lf 3211591) (lf 131953610063926))) (node (node (node (lf 11208302727) (lf 131955623329876) (lf 11208302727) (lf 11208302727)) (node (lf 1035945575865442498) (lf 108856349163556) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 62129454063665) (lf 16644595832)) (node (node (lf 188425) (lf 74773166424072) (lf 188425) (lf 188425)) (node (lf 102158438020456222074355730) (lf 936857579513495612) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16846119099) (lf 8264925057125391384604)) (node (node (lf 1315106069458231330) (lf 108858027065392) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 68725718605853) (lf 3490065) (lf 117659019165736)) (node (node (lf 12282290327) (lf 74774038937608) (lf 12282290327) (lf 12282290327)) (lf 1908965) (lf 3293521) (lf 9298023806540972556346))) (node (node (node (lf 92368641532036) (lf 138554572243056) (lf 92368641532036) (lf 92368641532036)) (node (lf 59929625469003) (lf 990902974870536228) (lf 59929625469003) (lf 59929625469003)) (lf 7718199347) (lf 7822176171160722800656)) (node (node (lf 10478164982626875818004) (lf 105014500835348) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 6241820693) (lf 8117504248913009967172) (lf 6241820693) (lf 6241820693)) (lf 1007727) (lf 10469605404)) (node (node (lf 1035927981531652230) (lf 990899682979577924) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 123709890928797) (lf 3326245) (lf 7896071250339426730030)) (node (node (lf 35738222026781) (lf 91262015537172) (lf 35738222026781) (lf 35738222026781)) (lf 16577781927) (lf 3342691) (lf 9150666026733141884986))) (node (node (node (lf 13892706439) (lf 1135043453861691468) (lf 13892706439) (lf 13892706439)) (node (lf 131405532684431) (lf 8560226090190170095654) (lf 131405532684431) (lf 131405532684431)) (lf 2072789) (lf 7896071233846752313360)) (node (node (lf 1319067) (lf 105014500835364) (lf 1319067) (lf 1319067)) (node (lf 1108007568553951382) (lf 1044956067077619804) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1958079) (lf 1134992876326453276)) (node (node (lf 128104447402121) (lf 120953527591004) (lf 128104447402121) (lf 128104447402121)) (lf 1843297) (lf 3522875) (lf 8855392014166615818286)) (node (node (lf 11806492703664705601584) (lf 107756703334420) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 1117024664621465768) (lf 3539321) (lf 1135012667535753280)))) (node (node (node (node (lf 2483101701) (lf 16643981388) (lf 2483101701) (lf 2483101701)) (node (lf 125357547602052) (lf 1044949469739221012) (lf 125357547602052) (lf 125357547602052)) (lf 16175194287) (lf 13087719478)) (node (node (lf 14161240211) (lf 9298239994716249522262) (lf 14161240211) (lf 14161240211)) (node (lf 132505178595473) (lf 1044949469739221040) (lf 132505178595473) (lf 132505178595473)) (lf 2105593) (lf 8265105194513416765456)) (node (node (lf 4362346513) (lf 882796792805621798) (lf 4362346513) (lf 4362346513)) (lf 138003407855819) (lf 17248952545) (lf 8264925063722461151272)) (node (node (lf 62125695688721) (lf 8560036922513145774088) (lf 62125695688721) (lf 62125695688721)) (lf 1990887) (lf 3342663) (lf 1008906378532192310))) (node (node (node (lf 11208417415) (lf 123159664394326) (lf 11208417415) (lf 11208417415)) (node (lf 1663051) (lf 127550328537124) (lf 1663051) (lf 1663051)) (lf 111225898279995991730552880) (lf 1117009268907638868)) (node (node (lf 3959660571) (lf 891787499385962504) (lf 3959660571) (lf 3959660571)) (node (lf 133605361377491) (lf 1044949469739221052) (lf 133605361377491) (lf 133605361377491)) (lf 14020102025499227553852) (lf 837755297698627612)) (node (node (lf 1368103) (lf 120959097602096) (lf 1368103) (lf 1368103)) (lf 53332555702301) (lf 3326229) (lf 136350717116456)) (node (node (lf 1499305) (lf 7748515291257270468616) (lf 1499305) (lf 1499305)) (lf 7449944167) (lf 3178841) (lf 131953878499386))) (node (node (node (lf 1286277) (lf 1135020364117164108) (lf 1286277) (lf 1286277)) (node (lf 59929625468997) (lf 1044949469739221028) (lf 59929625468997) (lf 59929625468997)) (lf 16577880275) (lf 7822203192758487072784)) (node (node (lf 10478164998020239958036) (lf 107764957872148) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 14832804051) (lf 8560280149878373056580) (lf 14832804051) (lf 14832804051)) (lf 909407) (lf 119857237147676)) (node (node (lf 57727112241189) (lf 107764958199876) (lf 57727112241189) (lf 57727112241189)) (lf 1135030266232520860) (lf 3359023) (lf 9298023799943902789678)) (node (node (lf 1564735) (lf 115454224138260) (lf 1564735) (lf 1564735)) (lf 66528037642281) (lf 3309929) (lf 113262583201856))) (node (node (node (lf 10035244966473436872712) (lf 9150548944137946316878) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 8781650092566125265038) (lf 120952453562416) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8121147479) (lf 9664299024)) (node (node (lf 1269911) (lf 107764957872164) (lf 1269911) (lf 1269911)) (lf 8120967255) (lf 8658067569) (lf 9150539909450900865052)) (node (node (lf 1925295) (lf 74770012078088) (lf 1925295) (lf 1925295)) (lf 141302345474209) (lf 3440961) (lf 8855446057362144362542)) (node (node (lf 140750441922720) (lf 114354578489364) (lf 140750441922720) (lf 140750441922720)) (lf 16040943819) (lf 3391869) (lf 9150539929242110165056))))) (node (node (node (node (node (lf 155653) (lf 9150593972437638709312) (lf 155653) (lf 155653)) (node (lf 1614019) (lf 891820483057057812) (lf 1614019) (lf 1614019)) (lf 68727060930637) (lf 3383707)) (node (node (lf 9731956873) (lf 9150593980134220103758) (lf 9731956873) (lf 9731956873)) (node (lf 44535523155985) (lf 936856480001851440) (lf 44535523155985) (lf 44535523155985)) (lf 16712130775) (lf 123154966773776)) (node (node (lf 1564823) (lf 111057050353700) (lf 1564823) (lf 1564823)) (lf 991317) (lf 8658034753) (lf 8265123215508996046876)) (node (node (lf 11142328850567662002214) (lf 945830694041583624) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 1153045214564843680) (lf 3178821) (lf 9150422830154240180278))) (node (node (node (lf 1122437) (lf 123159127523406) (lf 1122437) (lf 1122437)) (node (lf 12027664488512300269574) (lf 127550597431316) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16040714415) (lf 1597516)) (node (node (lf 450583) (lf 9298276029010826690656) (lf 450583) (lf 450583)) (node (lf 1080987069898670224) (lf 127550597431344) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16980599027) (lf 8855446040869469945872)) (node (node (lf 12953329809) (lf 1044926379995160614) (lf 12953329809) (lf 12953329809)) (lf 1810525) (lf 3219847) (lf 864783492532666408)) (node (node (lf 11216124835161333678120) (lf 936823494652854280) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 1876069) (lf 3359055) (lf 8855446061760190873654))) (node (node (node (lf 2751602697) (lf 131956025983066) (lf 2751602697) (lf 2751602697)) (node (lf 119860593516738) (lf 909834881834975268) (lf 119860593516738) (lf 119860593516738)) (lf 140753663541480) (lf 85771570872336)) (node (node (lf 14698127515) (lf 990866691188293640) (lf 14698127515) (lf 14698127515)) (node (lf 8929206034056095482002) (lf 7453376426261984362564) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16980599005) (lf 105563585773596)) (node (node (lf 127005338443943) (lf 891820491177246788) (lf 127005338443943) (lf 127005338443943)) (lf 68725718491165) (lf 3522845) (lf 8855392010868080934952)) (node (node (lf 2039977) (lf 909801898767892488) (lf 2039977) (lf 2039977)) (lf 16040927463) (lf 3318163) (lf 1116994970222952506))) (node (node (node (lf 3154239499) (lf 1135024762163740748) (lf 3154239499) (lf 3154239499)) (node (lf 100949364644900102929432590) (lf 882796790993518630) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1990869) (lf 100065222246416)) (node (node (lf 270351) (lf 114355585286164) (lf 270351) (lf 270351)) (node (lf 5839151175) (lf 8117504252211544850506) (lf 5839151175) (lf 5839151175)) (lf 2105567) (lf 927827290380402716)) (node (node (lf 57727649128485) (lf 1044946171204460618) (lf 57727649128485) (lf 57727649128485)) (lf 778331) (lf 3424567) (lf 119858445107246)) (node (node (lf 1581247) (lf 4026925076) (lf 1581247) (lf 1581247)) (lf 136905372803303) (lf 3457393) (lf 131954281152576)))) (node (node (node (node (lf 1204357) (lf 9298276011418640646208) (lf 1204357) (lf 1204357)) (node (lf 1613893) (lf 990899676335603732) (lf 1613893) (lf 1613893)) (lf 1957999) (lf 3506559)) (node (node (lf 14027071633) (lf 9150593983432754987092) (lf 14027071633) (lf 14027071633)) (node (lf 62128917192781) (lf 1044943972181000240) (lf 62128917192781) (lf 62128917192781)) (lf 16577650871) (lf 1008885487811264528)) (node (node (lf 270365) (lf 127550328922148) (lf 270365) (lf 270365)) (lf 104576584825608357357961242) (lf 17249050873) (lf 9298167905236374257692)) (node (node (lf 16040452263) (lf 74770012209160) (lf 16040452263) (lf 16040452263)) (lf 942183) (lf 3293509) (lf 9298023804341949300790))) (node (node (node (lf 4765048839) (lf 117661971955796) (lf 4765048839) (lf 4765048839)) (node (lf 127008023109831) (lf 3355836452) (lf 127008023109831) (lf 127008023109831)) (lf 62129722695761) (lf 14631329882)) (node (node (lf 12282159239) (lf 74773166325768) (lf 12282159239) (lf 12282159239)) (node (lf 102158438020456222141603906) (lf 945863679390810172) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16846315739) (lf 92369446043676)) (node (node (lf 319523) (lf 12818284592) (lf 319523) (lf 319523)) (lf 51133398294557) (lf 3375377) (lf 11274911784)) (node (node (lf 11289920815357025861650) (lf 882780298319118344) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 7315693637) (lf 3178833) (lf 8265006138411358617658))) (node (node (node (lf 79174032212100) (lf 136354475212896) (lf 79174032212100) (lf 79174032212100)) (node (lf 59928820162635) (lf 1044942872669356068) (lf 59928820162635) (lf 59928820162635)) (lf 140753663492304) (lf 7084306408210998558736)) (node (node (lf 1286173) (lf 74774039224328) (lf 1286173) (lf 1286173)) (node (lf 5704933397) (lf 8560199085085080240196) (lf 5704933397) (lf 5704933397)) (lf 1056879) (lf 8855301932278463594524)) (node (node (lf 1035927981531660455) (lf 936856481008582724) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 139103053766869) (lf 3227941) (lf 7822257252446690033710)) (node (node (lf 11585104751533025091610) (lf 936823496532164616) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 16040911047) (lf 3490145) (lf 8855446063959214129210))) (node (node (node (lf 11745239183) (lf 1117015860944044108) (lf 11745239183) (lf 11745239183)) (node (lf 131405666967751) (lf 7674728331454972461094) (lf 131405666967751) (lf 131405666967751)) (lf 2040037) (lf 105562780467216)) (node (node (lf 188431) (lf 127550328922132) (lf 188431) (lf 188431)) (node (lf 135804116164759) (lf 990906274479308880) (lf 135804116164759) (lf 135804116164759)) (lf 2023663) (lf 1008892084881031196)) (node (node (lf 10920940892388331929608) (lf 1044950569250971730) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 1827035) (lf 3391803) (lf 138550143057966)) (node (node (lf 1581121) (lf 120952453464084) (lf 1581121) (lf 1581121)) (lf 136905372803241) (lf 3252619) (lf 963875879145537600)))) (node (node (node (node (lf 106662426886276) (lf 14630469708) (lf 106662426886276) (lf 106662426886276)) (node (lf 97926681115943859833552900) (lf 990902974870536212) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16175194347) (lf 13087506460)) (node (node (lf 5570207763) (lf 9150593984532266614870) (lf 5570207763) (lf 5570207763)) (node (lf 12396716473473078771788) (lf 1044946171204288560) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 16712130793) (lf 9150512881256066826256)) (node (node (lf 270353) (lf 105014500933670) (lf 270353) (lf 270353)) (lf 121510733439131) (lf 17249018097) (lf 7084333443002902364200)) (node (node (lf 62125695688745) (lf 1044909887320260616) (lf 62125695688745) (lf 62125695688745)) (lf 1990885) (lf 3227975) (lf 138550679928886))) (node (node (node (lf 13355786375) (lf 136353669906516) (lf 13355786375) (lf 13355786375)) (node (lf 963883583311200390) (lf 114354578391076) (lf 963883583311200390) (lf 963883583311200390)) (lf 111225898279995991999184976) (lf 16913031292)) (node (node (lf 172041) (lf 882810539452432392) (lf 172041) (lf 172041)) (node (lf 120410953392339) (lf 936859778536783932) (lf 120410953392339) (lf 120410953392339)) (lf 2072701) (lf 819740899189112860)) (node (node (lf 10773348921001831055364) (lf 111063492804656) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 53332555767885) (lf 3522833) (lf 119858042454056)) (node (node (lf 16577388711) (lf 7305793433487435923464) (lf 16577388711) (lf 16577388711)) (lf 15638241477) (lf 3162451) (lf 12482871354))) (node (node (node (lf 10537279621) (lf 138555109113976) (lf 10537279621) (lf 10537279621)) (node (lf 51132727140421) (lf 1044946171204288548) (lf 51132727140421) (lf 51132727140421)) (lf 2023667) (lf 8855193839290336739344)) (node (node (lf 85837127663781805736280084) (lf 12818186260) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5704818709) (lf 8560226106682844512324) (lf 5704818709) (lf 5704818709)) (lf 1007711) (lf 113260167282716)) (node (node (lf 1384489) (lf 990899676537126980) (lf 1384489) (lf 1384489)) (lf 139103322218653) (lf 3162407) (lf 8265006131814288850990)) (node (node (lf 68723839311931) (lf 3221520404) (lf 68723839311931) (lf 68723839311931)) (lf 15503777959) (lf 3178857) (lf 9298239979323086733370))) (node (node (node (lf 13892968591) (lf 7896161339924160348238) (lf 13892968591) (lf 13892968591)) (node (lf 8781650092566125297862) (lf 127550328553520) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1876181) (lf 8265006115321614434320)) (node (node (lf 1319063) (lf 12818186276) (lf 1319063) (lf 1319063)) (lf 1108007568553853078) (lf 9445859000902036996286) (lf 7896134290838605381660)) (node (node (lf 15637749897) (lf 127556167499880) (lf 15637749897) (lf 15637749897)) (lf 106390194929471084095471648) (lf 3350935) (lf 8265105211006091182126)) (node (node (lf 11806492703664705601568) (lf 107756703416340) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 1117024664621449384) (lf 3187075) (lf 7896134310629814681664)))) (node (node (node (node (lf 4630585349) (lf 16912449612) (lf 4630585349) (lf 4630585349)) (node (lf 1026937276495052932) (lf 114356457701396) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16040943823) (lf 13087752250)) (node (node (lf 115459056910483) (lf 9298276023513268551766) (lf 115459056910483) (lf 115459056910483)) (node (lf 132506252353681) (lf 114356457701424) (lf 132506252353681) (lf 132506252353681)) (lf 2040041) (lf 8855401004873196158992)) (node (node (lf 6510092321) (lf 909832139229970470) (lf 6510092321) (lf 6510092321)) (lf 8191345281055680184474) (lf 17248952513) (lf 8855220874082240544808)) (node (node (lf 35737416572945) (lf 74770146525192) (lf 35737416572945) (lf 35737416572945)) (lf 1892547) (lf 3162443) (lf 1080963973643862070))) (node (node (node (lf 13355901063) (lf 131955757547606) (lf 13355901063) (lf 13355901063)) (node (lf 50033081294923) (lf 7248150564) (lf 50033081294923) (lf 50033081294923)) (lf 111225898279994892218925104) (lf 1008923977362178134)) (node (node (lf 6107144219) (lf 909832137216704520) (lf 6107144219) (lf 6107144219)) (node (lf 120410953375891) (lf 114356457701436) (lf 120410953375891) (lf 120410953375891)) (lf 14020102025499227422780) (lf 7822257242551085383708)) (node (node (lf 30239724216359) (lf 127556167467056) (lf 30239724216359) (lf 30239724216359)) (lf 68725987057693) (lf 3424537) (lf 138549740404776)) (node (node (lf 2039991) (lf 8117450172732132589576) (lf 2039991) (lf 2039991)) (lf 7986815079) (lf 3277145) (lf 136351925076026))) (node (node (node (lf 10470162564) (lf 1008922871206674508) (lf 10470162564) (lf 10470162564)) (node (lf 12249124504285802504266) (lf 114356457701412) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 16846315731) (lf 7895990169053459496976)) (node (node (lf 14832345243) (lf 107758515421204) (lf 14832345243) (lf 14832345243)) (node (lf 14295916741) (lf 990899677409542212) (lf 14295916741) (lf 14295916741)) (lf 115457138689183988937637950) (lf 123155772080156)) (node (node (lf 26940786663433) (lf 107759388057668) (lf 26940786663433) (lf 26940786663433)) (lf 1135028616763703452) (lf 3211569) (lf 11677564974)) (node (node (lf 532543) (lf 127550328438804) (lf 532543) (lf 532543)) (lf 108807751488355205487820840) (lf 3342697) (lf 116561118134336))) (node (node (node (lf 10035389090457605750792) (lf 9298122896727891165262) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8781650092016033906830) (lf 127550328635440) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8121147447) (lf 113259361976336)) (node (node (lf 1269903) (lf 107758515421220) (lf 1269903) (lf 1269903)) (lf 794711) (lf 8658067553) (lf 9298113862040845713436)) (node (node (lf 1925307) (lf 74770817384456) (lf 1925307) (lf 1925307)) (lf 1153045214564942032) (lf 3473729) (lf 9150593962542034059310)) (node (node (lf 565315) (lf 115454224334868) (lf 565315) (lf 565315)) (lf 1958123) (lf 3416479) (lf 9298113881832055013440))))) (node (node (node (node (node (lf 155655) (lf 9298167925027583557696) (lf 155655) (lf 155655)) (node (lf 1630403) (lf 909834881834975252) (lf 1630403) (lf 1630403)) (lf 13429788193594314408036) (lf 3408255)) (node (node (lf 14026940559) (lf 8265105231896812109908) (lf 14026940559) (lf 14026940559)) (node (lf 62128917192783) (lf 990899676335603760) (lf 62128917192783) (lf 62128917192783)) (lf 16577880279) (lf 131951059927056)) (node (node (lf 1564815) (lf 114355585286180) (lf 1564815) (lf 1564815)) (lf 991329) (lf 8657969249) (lf 9298140883638609985564)) (node (node (lf 11142328850567662002190) (lf 990866690986377224) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 843877) (lf 3195205) (lf 105565330604086))) (node (node (node (lf 13221568645) (lf 131955220676686) (lf 13221568645) (lf 13221568645)) (node (lf 12027736546106338197510) (lf 91262686642212) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8855513644349823500462) (lf 13826023502)) (node (node (lf 712727) (lf 105014501302310) (lf 712727) (lf 712727)) (node (lf 131956429430928) (lf 936856480001851442) (lf 131956429430928) (lf 131956429430928)) (lf 16980599019) (lf 9150593946049359642640)) (node (node (lf 15100813457) (lf 105014501408806) (lf 15100813457) (lf 15100813457)) (lf 53332555817037) (lf 3285391) (lf 7822284270745919422504)) (node (node (lf 11216124826914795094032) (lf 990866690986606600) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 7315726437) (lf 3408207) (lf 9298276005921082507318))) (node (node (node (lf 9740061023700435124228) (lf 136354072559706) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128656686538946) (lf 936856480001851428) (lf 128656686538946) (lf 128656686538946)) (lf 132507124957392) (lf 7600761199080276983824)) (node (node (lf 12550627475) (lf 1044940126038065160) (lf 12550627475) (lf 12550627475)) (node (lf 1744981) (lf 7674737355146901635140) (lf 1744981) (lf 1744981)) (lf 17249050845) (lf 864776895462899740)) (node (node (lf 100617059360903) (lf 891820484734795844) (lf 100617059360903) (lf 100617059360903)) (lf 123709890978005) (lf 3490079) (lf 8855446054063609479208)) (node (node (lf 16711688361) (lf 7748569334452799012872) (lf 16711688361) (lf 16711688361)) (lf 16577798375) (lf 3408225) (lf 9298113878533520130106))) (node (node (node (lf 3154239495) (lf 1008926169741606988) (lf 3154239495) (lf 3154239495)) (node (lf 114912858300615) (lf 936839987327270950) (lf 114912858300615) (lf 114912858300615)) (lf 16980582629) (lf 9150404794865009737744)) (node (node (lf 778273) (lf 115455096930324) (lf 778273) (lf 778273)) (node (lf 5839151127) (lf 936859780415881290) (lf 5839151127) (lf 5839151127)) (lf 2105535) (lf 954848888547278876)) (node (node (lf 57727112224777) (lf 111057922941002) (lf 57727112224777) (lf 57727112224777)) (lf 778327) (lf 3506487) (lf 123156980039726)) (node (node (lf 1564859) (lf 107756703318036) (lf 1564859) (lf 1564859)) (lf 132506789404841) (lf 3482023) (lf 136352327729216)))) (node (node (node (node (lf 1597573) (lf 13825065036) (lf 1597573) (lf 1597573)) (node (lf 11953940565911115702338) (lf 1044942872669356052) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 7584211023) (lf 3539327)) (node (node (lf 936836693155233928) (lf 9150666041026793046100) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 53331750395921) (lf 108858899480624) (lf 53331750395921) (lf 53331750395921)) (lf 9150697582724241866934) (lf 1080943082922934288)) (node (node (lf 2214830097) (lf 12818677796) (lf 2214830097) (lf 2214830097)) (lf 104576584825608357357895706) (lf 17249050865) (lf 9150666010240467468316)) (node (node (lf 1071961176664227982) (lf 882780298319003656) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 106994141370981130044981282) (lf 3342661) (lf 12214435894))) (node (node (node (lf 9597689991) (lf 119860995244116) (lf 9597689991) (lf 9597689991)) (node (lf 118211393151111) (lf 4026925092) (lf 118211393151111) (lf 118211393151111)) (lf 62129722695729) (lf 15033983072)) (node (node (lf 14429642887) (lf 860278797419986952) (lf 14429642887) (lf 14429642887)) (node (lf 102157552558725185994768402) (lf 990899676335603772) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16846315707) (lf 8264898035527627112476)) (node (node (lf 417827) (lf 107764957872176) (lf 417827) (lf 417827)) (lf 68725718605901) (lf 3440913) (lf 113260972589096)) (node (node (lf 1499191) (lf 990866690986622984) (lf 1499191) (lf 1499191)) (lf 7315693605) (lf 3211601) (lf 8855301948771138011194))) (node (node (node (lf 92368171745412) (lf 138553498501216) (lf 92368171745412) (lf 92368171745412)) (node (lf 51132458688581) (lf 107759387836452) (lf 51132458688581) (lf 51132458688581)) (lf 7986896947) (lf 92368640737296)) (node (node (lf 51131384569877) (lf 12818087956) (lf 51131384569877) (lf 51131384569877)) (node (lf 46734814781461) (lf 909834884116725828) (lf 46734814781461) (lf 46734814781461)) (lf 1056863) (lf 9150449837458353291292)) (node (node (lf 1035923583082487942) (lf 945863686705791044) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 139103053766813) (lf 3260709) (lf 105564793733166)) (node (node (lf 16845856923) (lf 8560280116893024223240) (lf 16845856923) (lf 16845856923)) (lf 16040911015) (lf 3514795) (lf 9150593969139103825978))) (node (node (node (lf 13892722831) (lf 1117024657037197388) (lf 13892722831) (lf 13892722831)) (node (lf 131405532717255) (lf 882796793678037030) (lf 131405532717255) (lf 131405532717255)) (lf 2040021) (lf 864770298393133072)) (node (node (lf 778255) (lf 12818677780) (lf 778255) (lf 778255)) (node (lf 1108007568553951430) (lf 1044949470007853136) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2023615) (lf 1080949679992700956)) (node (node (lf 11342766217) (lf 115455969452114) (lf 11342766217) (lf 11342766217)) (lf 1827031) (lf 3440955) (lf 1008901980485681198)) (node (node (lf 70922862567473) (lf 127550328537108) (lf 70922862567473) (lf 70922862567473)) (lf 1117024664621465828) (lf 3424633) (lf 1080969471202000960)))) (node (node (node (node (lf 1089541) (lf 15033172044) (lf 1089541) (lf 1089541)) (node (lf 125358554259650) (lf 1044946171204288532) (lf 125358554259650) (lf 125358554259650)) (lf 16175194343) (lf 963877533110681628)) (node (node (lf 5570453523) (lf 9298167937122211463254) (lf 5570453523) (lf 5570453523)) (node (lf 132506252353743) (lf 111057922768944) (lf 132506252353743) (lf 132506252353743)) (lf 2040055) (lf 7896161305839299887120)) (node (node (lf 532513) (lf 105014501015590) (lf 532513) (lf 532513)) (lf 138003542139083) (lf 17249018081) (lf 95668786282536)) (node (node (lf 35737416622097) (lf 74774038741000) (lf 35737416622097) (lf 35737416622097)) (lf 1876163) (lf 3260743) (lf 954863182198439990))) (node (node (node (lf 11208351879) (lf 138552693194836) (lf 11208351879) (lf 11208351879)) (node (lf 1035941177349128326) (lf 115454224236580) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 111225344864161882050265136) (lf 963886881576763476)) (node (node (lf 1261025489326342152) (lf 882780300131205128) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 133605092925651) (lf 990902974870536252) (lf 133605092925651) (lf 133605092925651)) (lf 68727732019261) (lf 9150404801462079504412)) (node (node (lf 10773348921001831055364) (lf 114362027737136) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 68725987057749) (lf 3277077) (lf 123156577386536)) (node (node (lf 1107989974220062870) (lf 7453367386077380771848) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1876165) (lf 3195219) (lf 116560715481146))) (node (node (node (lf 1187973) (lf 954876376337989708) (lf 1187973) (lf 1187973)) (node (lf 59928820162629) (lf 111057922768932) (lf 59928820162629) (lf 59928820162629)) (lf 2056435) (lf 7084333429808762830864)) (node (node (lf 10478164998020239958042) (lf 6375735316) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 51132995510293) (lf 936856481880997956) (lf 51132995510293) (lf 51132995510293)) (lf 974959) (lf 116558702215196)) (node (node (lf 26940786663461) (lf 1044942878508122180) (lf 26940786663461) (lf 26940786663461)) (lf 139103053717661) (lf 3309863) (lf 8855301942174068244526)) (node (node (lf 68723570860061) (lf 4026826772) (lf 68723570860061) (lf 68723570860061)) (lf 9076870068535266164902) (lf 3211625) (lf 9298276008120105762874))) (node (node (node (lf 927837190414786694) (lf 8265105228598277226574) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8191291231262545068174) (lf 107756703416368) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1135043461781422292) (lf 8855301925681393827856)) (node (node (lf 1319055) (lf 12818202660) (lf 1319055) (lf 1319055)) (lf 9076798001593970114710) (lf 2105473) (lf 8043708243428550230044)) (node (node (lf 127554691580040) (lf 127550597431391) (lf 127554691580040) (lf 127554691580040)) (lf 141302345474257) (lf 3375425) (lf 8855401021365870575662)) (node (node (lf 96718788228421268288176160) (lf 108856349261844) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 1925227) (lf 3219847) (lf 8043708263219759530048)))) (node (node (node (node (lf 2483200005) (lf 116562057658446) (lf 2483200005) (lf 2483200005)) (node (lf 1026937276495052932) (lf 990907372917112852) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16040943791) (lf 13087801408)) (node (node (lf 5704491029) (lf 9150593986731289870426) (lf 5704491029) (lf 5704491029)) (node (lf 131956429430990) (lf 1044950569250865200) (lf 131956429430990) (lf 131956429430990)) (lf 8389615707) (lf 9150548910053085855760)) (node (node (lf 10805813393) (lf 945860936248999974) (lf 10805813393) (lf 10805813393)) (lf 9224371956933029675162) (lf 17248821441) (lf 102265856147496)) (node (node (lf 62126769446953) (lf 74770817613832) (lf 62126769446953) (lf 62126769446953)) (lf 1990891) (lf 3195211) (lf 1116992771199696950))) (node (node (node (lf 13356032135) (lf 136353804124246) (lf 13356032135) (lf 13356032135)) (node (lf 99740291233317385855918146) (lf 111055640952868) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 132507192074449) (lf 1117010368419266646)) (node (node (lf 6107389979) (lf 909801897895477256) (lf 6107389979) (lf 6107389979)) (node (lf 8929206034056162730178) (lf 990907372917112892) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 114852675792889672121417788) (lf 8264979100320919928860)) (node (node (lf 88859811084653856798556166) (lf 7248535600) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 68725718556749) (lf 3375389) (lf 1008898681950797864)) (node (node (lf 16711606441) (lf 8560172030501967134728) (lf 16711606441) (lf 16711606441)) (lf 7047274567) (lf 3359067) (lf 138550948364346))) (node (node (node (lf 1171471) (lf 1117009263874179148) (lf 1171471) (lf 1171471)) (node (lf 1695823) (lf 1044956066809085988) (lf 1695823) (lf 1695823)) (lf 16980582643) (lf 8264925050528321617936)) (node (node (lf 14832378013) (lf 108858027065364) (lf 14832378013) (lf 14832378013)) (node (lf 14832804037) (lf 1044942872938086468) (lf 14832804037) (lf 14832804037)) (lf 2105595) (lf 131951865233436)) (node (node (lf 57727649128487) (lf 1044943972181205062) (lf 57727649128487) (lf 57727649128487)) (lf 1135030266232471708) (lf 3244337) (lf 113261375242286)) (node (node (lf 516155) (lf 7248052244) (lf 516155) (lf 516155)) (lf 13282160193960349040680) (lf 3244397) (lf 117660629778496))) (node (node (node (lf 10035389090458612408334) (lf 8855419053356566134862) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1712209) (lf 7248248880) (lf 1712209) (lf 1712209)) (lf 7986667575) (lf 116557896908816)) (node (node (lf 1564827) (lf 108864469516324) (lf 1564827) (lf 1564827)) (lf 991319) (lf 8658067521) (lf 8265105201110486532124)) (node (node (lf 15704998062) (lf 882780298318872584) (lf 15704998062) (lf 15704998062)) (lf 1013431976714698912) (lf 3506497) (lf 9150666020136072118318)) (node (node (lf 581699) (lf 120952453562388) (lf 581699) (lf 581699)) (lf 16846250187) (lf 3506557) (lf 8265105220901695832128))))))
set_option maxRecDepth 524288 in
private def p18385 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x101427d8345017a127c11e84bf0bfe0c3a29fc5bf0a7d2e7e25f85458a8a18025cec0bf094607325cdc0bf061d2e66019814e8c17182c1144b4b9696035a5c8c12316452dee062832096eb0f5411c45ff8aea17fa266c0cb09660c8221ec09f01a910de21e84cd086d2d9e0888b5f8a1207da5adc5330afd0d561aa8a1e968f142c0fb8b43968608a25a0c5e5087517ae2c085ea965b049c1c04af5824e2c8a50fc123070117a611485cd0bd116962d2852c8caf104c0c4460f876a085a306c49f0619182e25f86098bc2171a0b0c1611475181601780310211174e07885d28bfb01fc21c85358a6a17aa2fdc49f03fd174603180808ae715cc2e845f783fa2cb2076c19501d917d60ee8b408bdb0dac5c845e7803a2dd22ebc1e316f5173e0d086568b8b07745b345c383fa2d6a2c1c51d08910dd61048b5e83ff0d945a341ab83fe175a09bc12b026d04be09781aa826304ac09841f983ba07e20c3c1e3030d08a61b18374844707fc11141b183fe08a209fc1e1036104b6096813e8313078c0c4418583c60612099c12b026506b609781ac8563077457a41f583ba07d20f9c1dd03e507c60ee81f0842307f4108420f83fa083a10ac1fd0429080e10182b0844b07fc112422783fe089a115c1ff04550ab610182ac8567080c15942af84060aba187c365061d098e1b482628b03160c2c045738b0615ca2b4c5830ad114d62c1853481e3173c07845438b9e150a2d5c5cf0b5515d62e785c28a67173c29945538aea154a004c5c5001116ce2e285b28bcb179c2f245a98bce16a22f0c5fd0bf517062fe85c08b4717f42d1456d8bfa15b2294c6050a5116fe30285be8b4b18142d2456b8c0a15aa2b1c6050ac516f62f085bc8b6317b42d845a18bda16822afc5ed0abd16be2fb85ae8abb17dc2ae45b58bea16d226ec60b09b9181e30784dc8c07181c26e45d38c1a13722a3c60909b914a630184dc871f174c1c740f18a8e03c2004c529001107360ef81cc861b0d94186426586d20992120c201048108fe100823e86db0b5450f421d840a0872029c36d00a52dfe0f38b7e96b308245ac4b3f82462cfa59dc1ff1675086e102821a964b07ac592427d86e209f210cc2050431087e102821e842f081410b42458412091213bc37104ed09d61b8827484f70dc413d41b783d206da15fc20b057d0b1610582c48473081c11c42f786de0bda17ac36f05e90bce1b782f2846f081c11b4233840e08ca11ac2070469091e10482468493082412442c384160b0a177c36f05dd0bc61b782f087030dac1c0432386da0c8a18fc36d063d0c761b6831c86430db41904b0784122c1a1bfc36b06fd0df61b5837c87070dac1c14b1382422da22a7c36f0a9d17c60148b128a7b17c429e4b978042084a2acc5f10ab115962f88564972b106c2224b9380e20052109c1fd04252e461a883808a8b160c2a2421d804e08725c7c3cb07e12e3620b8415074517be2f885ee971701143444b898412100c1d14b87873a004c0a841d183ce07425c2c03302a12e0e1e983cf09e92e060cd8758957f0b3c55f4b7f89560742160c20b05812df61e5814c96f701840c4418f83d6063a5bcc3a907c1107e211841f07452dde17f82fd10992dd61d4821296e71dac3f381970d112dc627d84bc8b1b17142c645398b8a14e229dc5750a752c261ea8b0884f30dac14c806f04f12dbe28984c896db147c09481fa96d710440f1819b00c2061a5b4c51303f52d9e27f81f496cb04940fd4b6383fa095c1d6821096c3049c5a843858a3e0e125afc17b049115862fa856096bb02d44f34657832a067c32b438586d604a41c2452b8a56161a5adc01d04212d66062824496af0dbc5868015018204225aac5770ab718142ad49e193aa05644f045418bfa1502252c4a7094a0e8a5a9c12516a301b40474b4f87f6109a5a6ca9d04a22a424e1c9b9139a09444e14b4b81d201fa5a4c4a9069e13225a3c0bd061d2d16208819508752c6e1b8807516352d061b1811d16820dd45a1c57f0b9b173c2e64b41823a07e2076c1e1027a10440c480ed03612cfe1b5835307012cf61b681e7096613d209bc3ab026d2cee1e1802d04512ce609a8b37808e152c295c5f70a552cd620d84489667177c2a64b318a461612597c3f9081104e60958138965b08442058b2b8b12177e2f685de8b3b16742fa85849653022c026454f891a02c417945378142153c2f08536892b125424c84f4843700a410d4b2788321122592c41b031d014e254831e80a3014c005805096470dac1c24b2184122c820d9c3cb02e206cc226c03b02a1111e22384e308992c862018246963f0e8c213845709e92c761c583de9637109413c4b1986e2109413e4b17807a005258ac37104f116662e285988b2317d42ce45238a4616422dcc253150d149e29385b88baf0efc11345258a4a175a2c9c5250b252c4e10283b504352c46102821a8aab17d42aa4b0f87820f82298c5e70a612c3605580af00292c2e05680a9002907ee0f281fa961300fc0a845f98ad618142fc41f783ba07da025c04900960052583c0c504912c16009839d02a504d6095813496072c0c218842d14f92c0e53f843315852bfe57f8afb1603205c149867a95ff206457ec84b051e1a1a57dc28d0506209257cc0370076042257bc1990346198a50fc2cb05a2287a57ac11d03e9) (ReplayFast.packedGroup 6 0x2bc4479801f0c42188c2a885390142033c48b4623915e23cc3cd87028c4323cc00f821712320ec431085510271188647983b1003e163410a825b124d085e1db87a480cf00d4594400991e6002449183ab11a6007c09c854d0bbe079c0f5817f124e244c1fb8403085e2474204825304a224644908065876e085a004c8f300120ebc493400991e6234c00f81390aa226cc579853915e223cc00f812b114e079c0ed81e903d60794050810d00ca1ff43d587510f16188423580bb014a1fec00487ce80cb14e4479801f15e20284086812b114e079c0ed81e903d607942378473101a188c3d9878d0eb61f3c05d80a50013159c078806700ca00224d9c9b315e72bcc4694b1188b211da579c2c7016a0b54457821d123126ce1d988f311a6007c09c85510b1a14e457880a1136623cc09c85510b1a085c1098918842f0b7c10b49b391a623cc00f8921068a08544d94af181262452561c0b5115d0ed61da87a494c7177c20349b38be22462451c42f081122760f381eb07ee05fa3e9c3bf005606c23e6c3bf16f11f0e1e482388f4f114c04b82028f4b009c588479b82c6244a10ec3b504391e160f481eb0066052a294c1df094214a2385c5630aed1c162c08606841f008c1078bad026912fe25084be8e07007c09846ed821e035a35bc3b7043505160c7817b028a0e8a2fcc4e105e916fe093829d17cd098e03482628adf1384276844489ef042404c8b1689cb0d4c245c517143d11fe5ad81f886eb122c0db430b867a035a064c12503862da403681c10f4e04ec5f2847f0192016402b817916da07ec27081b9170e2c241ba88a111461c243e6830b0f490dd61ba88a5080a21b21bac3750fa62c346134375880a1bb43e1879b0617075c5dd87cf0aca15ba064c0c908fe2f945b4812500b205e45b681fb0e12228c3e6886b09ee1e12064c47f024a070c5f2806d0f4e07045b481e500b205e45b681fb09ee137c27281b9170e2c2438185f9011600cc5c280c9182e2e941e583750b7e02641ed8af115861adc5128aeb0616033c38245f996d2070423f805902f22db409281fb09ee1c0c03687a703722c2427081c30f961ee438581b30c120f6c2fc470b8e16075c45287d385ea309a385c70b05fe0bd437f47cb948626cc0b18a7e8e071c0c3a44785821a1c3e1a2889c8e071abc390810d113a0d1439f447f838611fa1c7c553071d1ade579835b0c120326036808b0066305c5d28b21013203241914609954a27440b18a628b930ec410945198c12130a23fc3070a3213f408c812500da1e9c09d81c117ca016402b8179181207ec27081b9170e2c243c2870f0de21adc14680a5045217242b2813f08fe30a43814785981204643e98785080a1f142fec0bb03ae17f23c2c4fd023222743e28785181a02942e48565027e11fc61487ca913b075c5cf47d38fa6075c44e45fd8bfa2eea44ec70f0fa60cf45dd80bb0bf9146644e80590a31227609284f703f51466092806d0f4e04ec0dc85188f4f063c27181fa8a330704036812503f6138c0c787a716a607942728025170e00cc00a8099161214642708b69060e0bf4177889c8f4f0704036812503f6138c0c78b09170e1464270811916d209fc02b83070e261e9c43980a5067608a42e48565027e11fc44e8c29961a0bd2613c2ff112d1f3e052847d027d16fe3e788a50e16075c2df45f98f9e229438584a103ae02ec0e685f909752dde5bb883a984b077c250840f0a51308e05882f698430bf4183883e8133026c04c81088e0f0ce419d83270e0d307e13e829e913f0c0c41a488586720cec19a86fc814f029405387988b7f221445088a5113e1c2c2df886c983b048c1a9837e98370d2c1c14c1989be112260bc42500ea09ea60ac1cd0adb15b42bc4b9b89462e6a5fec281051e19f25b5c11b16d614242ad857703f117f65fe80d687eb043c27d85fc87e70fcc1c883f49697043c29985431695304e2128075031e0dd40a18145047209f20a3c071028e063a608c2b505e530062128c00981f147c1c04c0d82260a345de4c0b98121c2c1a2886c98130cf419c86f0980f02c417a460b89fa182a602cb93031d300e10582090639300603a818e97ff030c0704bfd8a8615c25cfc0bb09422e7c06b4bfb8a8a12f25fcc2b50a9d2fde292858697eb048c5db430d81fa023a173c575017a127c07882e706192d1e08e8b4697e7032c0e84b4d969a2a125f8c1270a222c8a069c09f01a52fbe0fb8bed81ae150c2bf4beb80c601fa5f4cbad042517f620285fc97cf146c5914be58a3a2d921aac51106a92ee605d8bb88183030400a4bb983ae2ee25b4c12516d12f8e2e085a697c303040704bdf89c213a42644bdd8a2212ac2644bdb890e13d25ecc23d04c7104c1314bd7895e07425eac12117a714740fd4bd187c22f3e292854a979b029409f4bcb89c6063a5e4c03500992f1e200817e978b12a41a484c88bfb018420885fc978702ec0e980d69783076427f81f69747043c5de81d717452efe030819700fd2ef619e84fd04512eee05d8bb9894207325dbc51b07052ed627f81f7097e2ece2f08578976303a40e64baf805208625d6c5530b1d0c3e251823d061d2eae0348264975309fc1be45358a6a01fa5d3c4b306452e9602b80149747128419e84fd0b8e178425e4ba1832e01840fb8b5b00fd17fe2f584388b7f)) (q (ReplayFast.packedGroup 6 0x6c2531ca630a9904b61e1812c972f03d4591455d8aba152c09a40e3822207642e240db81320b0a06cc0d901c6036a5c3c27f1645298645082fd1131295e1a38128911f20f417e884a9117222c44783031141293e17e883c9497292c52b8a4f049e29824cac03f029d262e4c5815f132928964288a1d860e212a385c505022e1c2a445c307060a222a50dc42f15ad174e2e98433086228922e9ca1d085e286a2e1c47d014a174a2ccc2510b85155e2ab859916752e16136803f046d011e015804696fb0bfc59d470b8f9e1c2c0fa4a538032263a525ca531496094c5224a5384a2096c5294b7981960c8a5bac0c303a110d62e585e508692dae0c6842696a709a41234b41806a08da3fdc7fb042117de1fc85f688130ebc2044145883e0512594c4eb183117de1d685f6917b0ea445e469f874e1a7a185c11306150fd614883f4962f046c5d04b0f87522e5a3cdc1e30f35227e183889e960b068c5b54af380d22f62187c0bf061d2bc608d8bbe955f0ec45574ac38246306a55bc111178117b60898bbc8bcf14442f641fd83fa179a076c47d01d90ac628582b0955f008c10849b3891a301a4bac3c5078e13d2090c12103f525c61a58bf48a33141c20285191819258e006808d01be01724b0c0c5063d256e091837e872f0e741cb83ee92af00f411a4953879a08da4a7c4f309da0dbc05782f5007300e40844293851e0a4c40c4945812614da4a1c00902b2055c458494186e201bc084493589222dda498c93104b6094455b4931955e094c554492f86c60d9c44a492786060be444a492388060d3c1244921883a0e8a48fc4eb162917d628585f484cb018c145840f04c904a60948c0e923b0c64124491982222f0a48bc30305f220ea48ac4590589244e019804c8a6f007c29b813480030004109490f8b321542485c2c7175d22f601188bc920705bc5c2489d8756059444e48ff8066013a113c02d0786089a47dc36b06de23de41682fd106112ee5d984ba91df07e45a0857c91d72ecc25e48e1806a08d2228c451094206b246dc03f16e91fee5fb83de8d3f05a43fd469b8d361a7a096c02d0259233e1e48236918f100c12448b5979e04d2353c1670d4d1e3620288328f0b123461145c982ae04d21eec0230b91085628582288407085410183dd058e113a101c3dd042a236c00f820302720ebc4ad42039286250446d8093003e0b1c2a485510a9616d429c85250142033c4a9878d02aa024c163800905b6253c2298203016a0bfc45a81750f0a2c3c4ab48af82222fba451c3b10817008c09c43dd842a102c46d801f0012228c4ad83af0272152c29288c707260e7c497847702ae124424e895707820f72451c8db096a11c4235895b003e0ebc09c854d0bbe231c1fb8399125e101c217842907de255a205c023076204e42a685df089e0b5445788c711c223bc1fb8393073e2354128840b114612d4475849d08ed113e1d8844e8be716042f9421591f6233c10a88f691f30e241094067804a019a10ac2d50429163e28281f8842b024c47c88af118e240c48783f704a20eb410a453b87260e7c23b42158042079c0f282150b1e162429d85df0142102c0ec81d70f5123ce012805c9197003402e48c783ce07ac0bf48bd97d204da45cc2d5042510260998b330811227621983de87bb10bc1ee47b3877e0f7a295c459058106c64798134801300243d981b0808f0074109852b008d161e01185868f6707a40f5817116f906c635b81b10f0b1e141d583a911f51e164ab83b1121506c635b81b10011113e011844e8bbb17742a981328e9b068c0cd87508b0f2fa409a41b18362255c4858587118e242c0118975127a058c09a85510b1a170c12888af12c5161e011897503d207ac582810501fe1e14019815502a60e6409a85510b1a084412d825112e2258c0128249002a0c4404e41b18362161c3a6889d116a256c3c28155125e10bc3d98132913b2274465816f0f09227647f88af00461d3445e878502aa22723a6c74d03d207ac1dc83bf02a600cc45c48ff84a2008c09c88f38aa21634108458783621d3447d88ab11fe243c3c283bf02aa23d421783df0bb2177c457890307c7094459741b183ce07a40f581b102aa05341cc817e83631d340d8894511fe2584011874d026a15442a5858d0a4a084c1f1842f12610f8e18283e283630f8447d890f036222bc48141b1803a0efc0158251042216140d8858691a70e640a943e1877e00ac00d83e0915f079c0f588a7880605fa44ec1350a9624d429287fb885e0f7a1f0c1350a92152c0d8c5230a4a06c417f83e08f672f3c1ef45978a4e165a3d2c3ab17a204da353c01b026d0c9e28583270be91a6e17f83070d351a7e34f82fd0d4d1e360f481e50f191e6e1b4806901e11e3623781c88f172ff441282850d091d360f481eb0c470f5401f815280130024469462184ce2c82227cbe902710e961df822283b70c44124412f806a08e2004c009058e0b545d789188013245c3c58af10c42248431185490ac223cc00f85510a7202841d28927113a15342ef8009114e079c0ed81eb03a607642038509122a04bc2298451089e029448f813f05b615943a684110a8d1e2e57886230a921584479801f0aa214e40508009122e074c0d68914874b23cc1d283b112321e94561462391e6007c09c83a5076224643d286228c43) (ReplayFast.packedGroup 6 0x1cda402c351070508ce1198953100a315c18a894e969f09bc5a74c5792a6201400882c29893007c4bf4b79875e04d2025c4eb09c6012c20a8419083616fc02c84c9048e05fc239866306b21d4e1058b78809711ac239804b0ea617b2623c811188b0c1440d4c43885a206261dc24d04ae2a0a025c04b08d63192450c11711412e062388b8089e311c42784b8188c624825bdc7e50fb22c7e14687e295ef02ec45748a18232315a41fcc69106a0be441f480589da0f346178c608faf11cc62547d195f6212a3cdc6dd12321ee23bfc50903f106c61d881b08eef0a1c407475389da18cc6168c688e9b142421c46c38c660c1c31746bf913e205a069c10d01a51aae26881cc8d4b1a940ea81d90d7d1a963e881d30e19199e27584e3099217b4239820b0ccd17b62388463083d15ce2f6857317711a8e608835a8d3b1a740ea81d90d851a7638981d30fad1a561a58a1e887b0d0c21e466b8ad62ee2063c66b018d19e61a58b7a8ceb0044026466b98ce030c0e846438e9a19d43fc4613822e043432140c7818e184c3354675832e1dca335c00b11e6228232dc6710d32066432d44b98bc212e2333c32306b1198e2318471171919263c5867a878700b41e1404d804a0132278c4f309e2138c276846312420ff458f422f845e0102309c6130cc6105427586488cc7138c3098121056e138c30981210d3919265ba817e8c27184c33a86a5087e0e1420c83eb078a13b4324830505fe198c0cb861f0fba30ec3ef4663883213b430c8c470ec119261c2876b032e1f9a309c6a507d6031c62484e30cea1a9421f837d064a2c8c085838508320fac06384eb0cf2192433186130d2a2e340dd84630cce1aac05281d90b8a15fc2a1879b123202f43358bf30d451a960e082b70d3b031c339c66d0efe1a1a32ec69d0ce6197232fc6a50cbd1a7634e819b032e2002352caf70346201234ec75303461dda32fc65f0d4919ce33981990d3920263548809056f311415b4af79006065c3bd480990120c1c35248098cda1dfe0cc86588d531aa457b8809032e1dfa57bcaf717011aa663686a8900b066c3aa4675878a13b45bb8c2d100a0fac20c8c2f1886312a32fc65f033219d2636caf70cf120160e088049897227c6258305106131660fd80f303a131160d1819b0e9d1de617e87788eeb0c1c3ba4c278ece065c342400b8016017215bc769032e1f92063c0c70b7e0ada2a2c4eb09da151220bc3eb088d0ade15b80c7082e022c22383eb1889105e15b80c70832105c276808b088e0fac319884d184e2e32627c50903e920164028bbd860e3142402ca25100a313c5de40c7856e012e04583a1018e012a403c50503e90e8610383a0818f13ac0638c668f5b1b2c3d681d7100d2aee0ea86b894c331643ec49d194c20c1c17f8892939b2af42178aba9397272c219842f1399272e4e5843113a10e8610483a118a701bc13b406b80d6010259cc3bf0d3d109e015801b16710ade271842715ea30dc15b84ed03822ddc61682f505e6314444f82b918da314c1178ba498db228401f817683a313ac0e88c66884f0adc6368299084d31b602b82b7053e09b45bb84ed185131ae17a8b7698d30c1417f882c98cf0ff40bf47098e121b2a632c42708e230cc23188a100262482631c9b316ed31861e68232914305dc0dd88a0884f0ff42134a7390161b340eb87ae856f16fc5398b77088e0fac20c8415082e13b46168c2f07460adc44f8c45109929ce20c85bf087e105c53984ed00ae30866148b7798422dda614cc2d185130de07a8c3698af04343654427884e314c62b4c518fc631444254c5f8dbe31760cc86b098b720cc0cc876098b320640cc875c8ec720f40cc876298af0f3c0bb4c558ed606644284c4f83321daa384cc4f0e11314e27984eb09e2138c4ba8c330726109a627c1990d65219e1a2833310cd0e861ce83a0914313cc27584f109c6313a402c8a1100a06643be4c5183321d9a03bc00b00ed313e5c18152861b03cc1864c4d87f6091a625c89f109930663f18c190fb131161838c449893105c20c84ed060a0bfc308867f18761a02623cc3b0ec5311620b841909da0c1449a8c2f0c5e20c4621c2b717191dd617f877498830da42944c279682227c17e8c27107d30fe2d5857e987b0e6c1cf84268b830da418784a30b8130ee6188b8c987303d41794c378206023a61ac2b705e503561a180d48c0703ec02943a18742109a2e0c5c10c0530ce1e283ee924310844904a2194420b2c5084c31856e30be17982ef015e08da616c20b040e0bba615c025009d309e15b82ee984701dc0844be785ea2f9c1774c1b861e2f8e5f18af28a8b0c8c07d82f681ab12f42a280d498330a043ed4b85860e1d0a4cdc16502ae266a539cb85168205da514ca2914b6055c5394a2982ca057c5144a2b82d205740b18a2a981f0c1c3ac4c0d813e0362604c3070d19301e008807697fb02c40db4bf782c627722abc55702592fbe079831e97d321441828832818f031c0e84941823e25025f3c0ab058529365268163137d2f665ec816902ca26425ecca5b02c6272a5a1c50b16860ac25e8c7e7060e1f8a5e1c0af02a52f061df87a4977f2e843d94bbd860e1f9a5ddc29915e90f0e1e1822a975b032c06382c2966f006c353802b166d22d645a87b2974317542aa812c973f008c09a41b18046))) (q (q (ReplayFast.packedGroup 6 0x110c2414891897a0cfc431448390c60cfc47581f488870d9c1b1863d06ca22443e4817d09062cf2139c23f04e609fc56184d501d6039c2678367070a0df41a487df0db2210418dc1d9120909ce638823f84e60d941b18843047e03dc5c34273847e03dc13f8b23047e041c1b0827317ce09fc18d894904ea08242218c7892cb07e42f9c5f30925255640b86850522212a4a4c4e905d231d218dc10702060d8413f84f50636081c116827106c612b449fcc85102d0c6e17b831b04e909ce11f810309da09cc17a45af8b5e255412b8972920b0d0c5fd843c8b5f095412c895c8b3f0ecc23b4595884208b413d423f847e16461b2827f174e2bd45938c688abb257416a88f088972f9c22c855c847f08fc13f8b15088609fc13d822d162a090c104836108960e8c640855d88aa0414179444b841211641d14443858e0d8c13f83b70766110c120844b12b210b4425837d062230e45f4444b876e09041d9836304fe095c2258817085a0df418882cb12d909064ae82cb05a225bc1888972847f0d8c13f8419190609041db83b3047e0c441be884b102e0a542ca895c852b095c2168958848309fc641845909da30b4490423f876e0ecc642823f048225244ac842d052909061208b4312ca2414216855c848316442c2859f0b5e0904557890c847f32141d9896712ee244411f893e990b0edc63ecc7d12ce092c4ae4c8389da31cc179826f123d320625684f5162a121c63b4c7f85222c9c4194c7d849a095c4a44c7b868e304407a837e985f0e6c1168c788f1b20dc3c68810905b0d9c41642bb8576121c6174c79924209d413d8243020630d41d1491f81f6040c48f832298ef090c1d14c7581fa09c41914c7385e20bbc08184ed04f530e65148485187131c61b2836710712e062888b8098df31a41b48365104610644638b14905f0d944178305108d31a64228c69102931861b4836518c2208c40a806f18d30a443414c6186ca21125d3c36506c6210a2a2c10305ed032e0658ba68963151413a44ad895a12c41d1487b80de09ea43bc36706c620ea2edc3c7090e0e8a001c36906ca000a2d9c36906ce0d8c43d88770b5b145c1be429586d20d8c1268b43052a16bc2cf444b86d20d8c22545a18696256a11fc36906ca0d8c21982950b5a16cc2c885db047e0e2c44e459584aa25ca120c36906c6095c21682948007165429185a10b0a0904001821096870da41b283f9047d0e961b48367074902561b28367012a0aba225c819101e112c40b402b805608922aec36906c615722e4c3b10b911e2e28382288c9304745a142898c921e2c40b8289101d11e623c84ed027e04ec0c74c3d807e30f21f4c3e907ca0e8a1c1c51b08320e0c07b827a95f32be40a94c3d87aa08da61ac48905e9288e1cc839307e107fe24f823d017a07fc29f86ec943301143564589944628441278a1888b7117422d84f48abb2abc2c48294834b15740d24bf3879605422d8c67b008a1cb22c4c5b10b112f9e22b845509e92eae0b88b8e8f93225c0ea87c88caf01a432b4483890612041d1472b82361caa5c0c35106f92dae08d8045033a1cae23f80808e3b068c3bf4715852e112e20c851b0895196e01e82388cab121417a464b8c961c7432a81970e55190e321865a8ce70f4427a464d92ea0fba15bc2b70ce5192e32681a30332192a326c7150336193246dc8db031e10946304033802a2e4c019818e922b2454170407f88fe01fa15fc459057d2d7e1cd83ee96a713ac26f844494f32c0c53c4a6987d20f942524a6787ce0fac2524a298a2e2c8a2ffc5090bfe07ca45cc20714511eb638f86ad03a61c8a388c1d50e211a9635287ac8eef141c27e880a89e313c43bb4019803222e21fac19b07e91d4e1fe8752900b14444024613822a184a528c487186912ce2598bf29333104c5d544af895e2dd24cac3d51329249e1fd8b5289ef081c27b42e786ca0b9a025c04b0116138c57a8c6e85f70bec4cc8926945709b44a94a29879a0e8a4e2c86b10dd270e093838290d70c1c435499b8116111a4ccc30505f720c441a82fb1059262e39c8737051a1cb22f4ca290bd11e9663181c88ef731a43bd876903221f923bdc195033e1d3a3b9c0fb063d1d560c8819f0ee517a651a8a9b02b6299a1e7c6d50dbe0a0c369414d879e0532278c7550322067c3bd44398a0e17a421c415989e205623bbcc710e5117b62f6877e886b141c21a82288ea70f3c5b546098c121d364d5816714791c662f68b5e8ccf1ddc40c45ed8bd61d32278ca2b1336262a1acc7190e4e06643a2429d85fa21e2134c9c30496095c4e241d194ba094452841618782056c3d2415982b226a40e8898c82b305640b08a2682b3059c0ac8a68808f28cc0238a3083a3059c0ad89988097012c0e88233878a11c423583f083a30744223829d18dd07460e884eb09c60164264847304660a7c1ac8425083a09a40bf8753170108ce27681d1011a08cc27584e308e613241a4846317ce0e86235883e83a30c341d08059189a07445b0866683a30c340e843a1884a10841d084f0846713ac2718207079a09b423985ed099230f41194803951a098454a4755900606543aa4c718e8e066438d4c6f88e631b62358c4a98d31c5c39181990e713196396873905061cba62bc3030fb92bde0e98af68fa31f4440b48278502209a4a7c73b060e) (ReplayFast.packedGroup 6 0x2c8232dc19d0ff1191e0d081a30e4d173e58189cc847f00d4103823e8b731d543a881950ff116ce2e785b90b6518060d087ee8bfb03dc0c745b98326064433b45b38cc206743ab4211804208422d7c165117916461d483c10ff5161e20d80c68b030ec42c3455d80da063a2a2c06f08320a6c58a451f890a0bca273c297164d136628b8bba89ab143c5ca44b1891a2ff218bc3ff062e0922135c26b048912be0a0818e88af2d6c03e4455868a17f2221c0bb03ae035a1cac167166d0dee03280e081cb0dbc5ed408387360e541f8407d80fa03940414361801222ac0ae88f4863f13fc05e8333115d0c6e12885b885bf074c5b380bb1829036e03a845b01b50b761d58132844f243c11342bb83d6146c20d84f4852b2e342224273852e2fd2137ca2105aa0b3456c42618dce218419e885c84870984172882084830a343c541078a3a1112075c0c502460d2c07040d583d6108c27a4053820e09fc02980d501d609cc1db837f06fa03cc28b824308b20b7423b40eb80a6041c06a8347175d0356029806501d5014e06a836906ca014c41140eb86d203541b2827f020e0e143fb84d501ce133c1bf895b06fa049c37b85170a361444349888110fe220c0d181d904de07e2029c05301aa0da4407839301aa091c642405384fe041c2d080d509aa0da407580e7099e0d9c120839b00a61b5413f810704e60e1406a84d506d203ac07384cf052a0ad440f882b06361f6a14ac27f020e09cc1c280d509aa0da407580e7099e0d9c3fa887d03b20c6c43a834706fa16cc28d844310f109be25784ba848309fc08385a104e60e1406a84d506d203ac07384cf06ce090422b8459052a1fd437a82bb068e09ba15dc87d063621d214ac0d50575090613f8367099e039c075836909aa03540838053041609cc25683a304820d1c15a85af10b109ce288834906f9090613f8367099e039c075836909aa0354083805304820e1423b851706fa0c441398c7d0fd6216c18d885684e7041c28b8123024e03e406a836906c20d9c37a86470dca121414884f5082a1be2029c241024603cc1c2805304860d1c23b8c3910ea1fd443e831b0de9090e18f84df06f9014e1a4805284832c8c1bf8a29098e0d1c23b423f804a0052083c36306d2209406ac27f020e0ecc223810707660edc06a82df06c6212c11f8817052a0904258423f820e03541b1893e820f041c2708273185a09fc06a82df047e138c1b18c2f06f60e8c1218b1500de25521bdc27f020e13841398c2d05be30bc11f84e309be115415a8c7706f5115628a850f08ed09ce43b80d586ce09cc06a8812888712bc25d880681ab0b7c08384df04fe03541a3837f01e60c7c16e85ae81ab09cc16f81070a3e144428d8517047e0d9c23b83b7076632142d7834b01aa2224475889a81ab16bc18884d501d6039c2678367105a090420282570e0220044a881d9059a0352139c2df020e144428d8517047e138413f8c7b08ee2ebc139883510a2206c221885484e708fc08385110a2e09fc16f84e118f611dc28d8baf0a3e135407580e7099e09cc4ad85af09b109ce1d984d501d6039c2678325069613646428273106e1f7422a86d689b31b4c3ec881d0636204222ac1d906310b7e1b28363108631c4083851b06ca2114083851f08aa0d943f082df076e0ecc257895d122215744bb83db117912be26c80e7099e10b4218896485bf08fc083851108aa124423b82c706ca09fc424851b102a318463484050b2a049c1f7837f12ee0b7c1ed895d117a244222acba7020e0d9428b88468897049c1bf4319889612f211fc1070632145c11f8465105d0c661b18973047f116408384df09c20d9c1b1823f063e258407d84650632115417988870dfe0d044b582cd11d1115618c810709be116411f831f01f613841b3836305e6218a18cc10704fe137c22c823f04df0c7c079837e847f119408384c709aa039c267836706c608fc18c835f04de225c44385150a3a22543ff84af0f922244225c6010b02201a1bdc27518ea2c52137c36706c6224c44b888708b2218c202826e863308fc08384c7064a116427180eb099e0d9c13f851b0a3e0d2c18c8c1704f601bc32e837b0896200438081d9115d112e26a80e7099e0d9c22586e90fda07640fb8bb316e1112e1b38291080a09bc34b437b8d42226c14888648633041c1bd823f08b20e6c27384e309be0d8413f8c75162a0c6432d810884df25bc16688f0847f041c263832508b20e541cd84e309be138426a80e704fe08fc63a8b15175e09bc28b851b0a3e0d2c1f78273102220cc36b88370fba0a540ec897708662ed2139cbaf0482311414a8be884df2ebc263836318961454418884b109e09cc40b423f8a8a09ea083c27f120a24bc083845908aa08fc5d3891f05e508fe0838459125e0d8413f844b04de31ca083c107120a08fc1b184b188ea20c2083c27f125e16442588361020d12c61058209040e12c2083c921185e31e425683a304862c54083894909e925ce1b2884292cf0ad4418492f90ee2416482807917520d9413f8b2301ee24bc1a38c6e925f09fc482823f18fe2042482cba906ca09fc482834715ea1a0a482c23f04fe2bd433f48eb852a0902241c45708b22582221cc8504e71014120423f860a08fc139892f06ce0d8c31e84d501ce133c236846b08c2070c44b89210ffe)) (q (ReplayFast.packedGroup 6 0x111243bc13b0012042431987d282a305440608633021121d607e80e181ee0382434c0df01ba0422289c51303f5219e01183b102ca22d2432c16f1731188e0dd862290c7092c0d848618f4e054a42ec4e109da112242dc49d07e207241e381b690b318c417841918cb219b40c8864e839f073c0bf485783ca14743e6484182c6194a2fcc37f06fa03d42fc48358be2111a417cb4d18762a5c1258a8a905b02a404e480187d60e8a3ffc51507da2e52143c7390c9e1cdc43d82868ff7176c61447f9868e304427083808fef0ba4189831509ea00e451547ed81fa2d64583841d04f51fae27683d10c2a08da1b5cb5f08ed04ce1d7813280730dac01c47df86d6308a37cc36b0df103561b580d48c9b0dac326445b86d6116a3eac36b17cd1f4e1b58af88f9b0dac4ba44f786d613da04cc36b013118161b586048f4f0dac5c1449586d6125227ac36b09e904261b58108897b13e425e470786d600e411b46eb8e0e1baa3c5cb7f08ed1dde0ec864886df2ccc597436b86d623ec237877686d70dac1b789168f0b0bf43ef477786d60dbc5bb459785961602172c2e50eee165c3d347578eae213a3bbc2e516751c9e39386e28eaf0bf442046eb8eae1bcc19486ea8eaf0cac19e886888bf079c1b585110956117a1b8c3390be9036e212837103d6036a3a8c4170c6e11223a0c34913851c9e55d86c48e3b107c32046c386721922339c46d08c20e8a2fdc50f0c761122221c9951365043e0878345088500f65f185fa807300f401c467184920ffc264466f80e60052331c4710745196e02d86308c072eb45bf434d856a30441a686028ca7095c0d8465184a206c2325c347070203d46084439867210e2323c7d30a46175418287cc88bf0f34339400f801e117a1f2c00f07c919060078c04895b003c25645db801e176a14ac00f052900ce00780328183003c060463f801e299a31ec00f14d10fa600783e88c77003c3314145801e051220fc00f083d18e60078ba48c6f003c5c64635801e2d5a252c00f094918ce0078b0a8c63003c5864015801e00521d1c00f0745185e25881c8820303fc08045fb865e17ea25fc4ff097d0c7e0ec831e8b93008c2e444818902185a243c4870c2d0d864a183608c5f046c38e42bb86d60aea1c1c297070518b628587768c57014c472462980a624e2313c0531299189602988c08c3f014c4b4461d80a6241a30dc00f1725170e0f085c284d30834134443d821a10f230bc39b1861146619c85188c2b01bc58a4611808a01ea300c3311835179e2888bc483e315fc0f845c18a362cfa2d9c0630e55103e20785ec8987018c261439d87b60e7205bc115008a02da265c1270bcd130e282872a8983130c26584c08acf109462644b9909e219c36e44af87620ea451d448b8b66192a23cc65b0c8e19c432943f58c0219bc328439d8a1223ba1cbc51517290db6551831b15250b260ef850105910be64988ab91562093c56042c9881e1702155c04b0ab9082e20c84448413161c222420780da12ba102c13b0cad004e25c85c6801f0814105800f0026081c170863a840f0c0c009c00f04160814009820705e203d461684e107021d04320830505c218e2051c19f0be9004e00787eb002618f4051848b0eae18fc18286368147003c102820b05c2004c30b800f040a082c31b809f06da28341648a0a8027004c23782f880270bfc319400f802618ac17e862f041216fc3c580130c56003c02e80cd0e4e18b431286150146189a104c01307ea18aa051c20904160aac11e861105aa284a009c013019a18a431840138c6230b4270800f00ba2d9430f820704160bc407a81030146186c59185bf01161f54009817908f2159c2a183250c2a246430e40138e820e5c103820b0f0a004c1ce815302ee081c10587850e820722318c7410d85186614f82a700de09f2308c205040e082410587ec87eb0bfc319851705f20b1c1a883470c4a18b431a86310c2a10143fb823d0c4e1d445dd861907ea184231cc63b0c7118a63ea86158c2a18a23fbc2070412082c3fb42f985f218a23fbcae905ca2b8a3fac2cd05aa2ab23f6cacb05ca2b12173c1dd05ce15fc55b47eb85fa18aa30ac3530c2917ee11e85fa8c37081c10587850c351f563a083050c65040608084f4871f0ec45cf42b386ce0d94159412b82560ebc1fc838f0271083e1d8820e8b330eb42cc47c99662084a3c5c2070412106414b82748eaf081410582e08eab0944572472786961c9a3a8c425040e082403a827c8e8b03ec07a80e08e8312146164727818a300a31dc30705fa1c9c31d84850c6d1c9e17e8c2d0c6d1c9603a8b1887cb0e441cd83e5052910e6146840508711c5e5848c008e230ad4625456d8ada038a328c6510e811c066008953031d1a8e351835e8dff065432c46f988b60b0a37bc723032e1c5a37ac73903361c5a373c373129d1b0614d8446850f0a1c39744bf83aa12fa350c0351855044e19e81130c1517f60938a2883f717f40fd4651885218040d186508ce3067c33845d385aa174a34cca730d321b040ec87d48d33074c388468f84ae0934522466f833e067434746018cde1804392465d8cba0bfc354469785f22262349c517172119de16a85808a3f0ae4055851e88cf1164161445f88be119c1d14431886210cc50d443195aa10c456f465b8d32196c3a246619802) (ReplayFast.packedGroup 6 0x13211ac62302ed01c646d807100ea08d248ec2db16211df65ae89a08ef31b1419887e08d2f0c1434b47758efa1dd43bc47ed836631aa354c087183d038613d87ed01c1197e33088a68c87197c35483010c8522d60b4816513250a4645a8afd05220a3434249178fd2214c0cc876c91ff05a40b2898e91d730042ae82a289fb13f44758687033e19b247dc7dd1066068c33f4827803a00844bc47d194622a240b389a08ccf1f44333828d104d23de02d80148c47188c4ca44fd8c9e1c8c0d1873888b713f422d48eb834206743f247d3828205da393c177037e1f4a319cbd9146a2a6c0b389a4839728e45508167134d026e393809b0c66072c0eb872691c31f9442981d90dbd22f64ca814b029a00dc13e488f8fb2223c36948b59602206244dc22d11f517fe20885fe911f074c3da409b81361fa22f5c5eb0efd22161ed8b448bd717ac21b44ef89d213b427780e4906b0a1c45a482d809e082e1058446864712b419147fd84ae0934554420b84160a823d5cbd70f551f0e00587c28f8f143c31f47b18cf61f640cb875c80e702bc039422f95562ad41288abc80e701cc11740138672004a37bc6dd060e1b822edc307109d051e0a386f68537225c1d185db05351eae0be83a28def1bdc32742e9875a0ba410947a5922e23da34eca63026907a634e81e88e3f093c54b42ed860a1cea160c2ed05811bf61e4827c8513013c14446cf809e0a8201cc3c9007119564c6844f134117a63e683a28b7f1cb4327828f0e6d13ce2c0898c88b3045c3bf444d9612113432a43d38a9e2c2417782f107a611320f4c1e90f62075c406412b88a604aa20ec2ff10250a1e40e87d903b21b4a13bc2770b7e1ff40eb87aa8503075438f42778b7e07640e987c683d31a7436741b780a206dc0f581e5009e1dec0db88f5185600d4028808b126e002427981e903ca013c03c81c904060ed42fe893d02b60a1a0dbc6b7036e014404585fd036e09dc6158035006219540e18051009e20b213bc1b700a202246158605185600d4018865500a2022c042802511fe127402788e507fa11642f4825704aa0a0413b887b083a2474551428195f60a043e841b7836e0144045838500a230ac01a803118c631ac27086fc836f30ac01a802500a2022c04488ff00621e9459184e1036e072230ac35b12290fee1fd824887ff28bc2c08a7687f70fec1ff412f91c204bc2108614905b23943c2819f111d0ff64758816853b10041fe888285030a0414e47d786761b8a3a0c73305fe1cea38bc4d317691bf65b281c8820b041407246c98cc21b022dcc717182d05260bd814886b316e41ac46c1918e12cc45346bd8ee20c1c3b746678cce205a351c72d0fb2067c40c463383b21ea22dfc6bd0dfa0754364445988b22a222b6c41f031d151651781b114ed139e396881b07b6206222cca6502b628c20a4c1490745105e27f85b287972b342278a54861b14443a0420182760802173c33305cd064628d84e6828f06440c9819d0e9d01ae0ce87d8809f16fc02781bd00d5013e03588bd009e0c340358417088e217422c806b00ae18cc0db83cb0766051a22cc44316ed051e035805702f6106c0a3801508b20e8a25dc25b1531116e3f9833d0d8d013e02b808b082e2174027445988b220b21bac37507e1105e0dd806a863313e418c42e99656101a14dc45b05e5013e0278035184101ae49f806b053616fc3eb406b80d616fc49f841707da0f9c1f5805900ae070442682e9126a312c0be863114a20e8a174c84f0dba1f8c2b682e8882f16fc02b893f038a105c3608544882f250c49f431d89fe12ec2e242e98dba2ee43dc406b927e01ac14d83730fad0a6e1f683e480d724fc442894300ae01645f2837316ee312c3188a51082e09fc14d8b210a8a0f9c1f581710be2110421f83a3080205f418e894d01fe040419282e900d515162b7894902ed105e1b98c4b16ee29445f28447061a217420b883507ce1a8c5c483a30a8a05f418e8c19060e226c34e82f88dd718c4179431d86e62ddc625894d064a1bac15a831c929b0dcc5e886490e4e076404dc1d30f7d01ae02b8631112201ac178809b0c71252661e8c20928705d44cd4885838a24fa1f2c50f07ca111420a800e84c30dcc442826085c30b8404c8914927f24e45f281c892731274339493181321be2497c16314bd1b4619c833d0da513f619c833b0da1004e27e801304510986181826081cb039427a463d8c7a1252490c45901390dbe128836e923f015400a4907822207e23d3c4eb0991080600487a6825708040954443888612c2482c565179922f614d88bc91f712241eb48ef8c66072223bc391073611da475c2fd102519ce28a83e5088a105433948e58e6e0bf439948c1896230f44d948bd96ee318c61e84b0916b205c40e86d3067a205c5a387d889731bac25c48af80422752455c81711370c1c40d42e985d20b820d9c1030366063a3bec7750ef90dd65c7837491331c842508748912f0f2461a410589de041417a489585e2123a449c73706061cc211cc50f088900e601c82389123023404381089113027400a40e581ca12241d148878f0e1f3c3f34335866a1922286c45b0583026416044978a1a125c06a800e87ff0ffc27a4883892e126c27a47858f0a1f8a31fc63f09912206318895690ff0ae404e487d81ee2f2a43cc50f0c76)))) (q (q (q (ReplayFast.packedGroup 6 0x315401d8917032e01640a38c5f0b8a0c1417f857f18b61d8c2a18a61068a049c027811700ae035c31880bd0ff21d940cc8844832f030c027810f177a315201dc4730186013c02c8c5f18b6027c01d8a61175e1b042c4403b8186013c3bd810f032e2ebc063820308e2131402784c70c9a13d42318349024e2fc4045808702ee24c40dd8235036a080401d8894832f043c62541478186013c34d8916821f030c02781c50ef5030e0a381c50602030c2688c2681872dcc15b81470b0e146c3d8844904fe0a5c0ff80c30cb219f4322836908260d5434582730d062bcc24f85a903c206ec33240c383fe0adc0a38301032e1ac41aa876d021e1d2c061820907d60f9c3d541ff856e051c2c3851b08920a5c13f87b1060207fc27c819709261d7c3b2876d066208f410483190e96246429f8b9a89f30adc0a385870a36112413f829703fe1ec432c868b0cfa082418c866909f2180434144f9856e051c2c3851b089209fc14b81ff0bce1a2a18cc3eb03ce18fc0be821e83ff1ec4180827303fe196433e803d0d0507fe1a281d9032e1d7c0ff876486030adc0a383190b0e0c04224851b0fc613461838b728603051c18c8b73056e161c3a7827f09a21fa42878463088a18fc1f583e7064a0e8c3d8847302fa1f743d483010fc60a5c2f387db18361f82268c27f06322dcc3a78147056e13443f18273052e1ec43f087db06ca127c2098af30b5207840dd878689a30dcc18c8bd084e7051c0e282730cda1ec408a80eb0d8a12f622a84b30f5109ce2498147056e1ec428d8b73022e1a54322834504e5124e15b851b032e0c642f384f90ed90c660e2814684e7076428280e3063215ec26885ef04120f64249410f856e1ec40ea84a116e6046c0cb88070afe15e42a185e1021e1ac409184bd064a0cfc5db82730b821d8227cc147056e1ec45b981970ea213e43a54751832e1d4435880e303b20d142bf85430dda02f425987648ea3065c0618bd70ea20a5c2e083050ec113e63d8811b032e0754403857f060a150c3b0810f167e1ac226ec0390a1e20b2186c419053d07860f084f908fa137213cc27905320c3446343d180da051211bc2f305e20f4411b42b1989e0ac442545038fe6140c28287e28fe7213428587e68fdf1fbc52d83a9148d1fbe1d583b115a90c46188850909fe21c2188c7ef09f61fca161c6870ed2064c39c426b83b60c441cf826b0586258c04c49b184ce2d02013c027179126be3188a4e92a305540db43e182ce0f82113c2270b91082628d82088faf1f5c1a283390db91f5e3eb884e80630134479802f006221a2481c13b0012002c01b803b10d1234e61986fd07dd1c7e12d871e917b234c0bf45dd8756177444e470585aa0b444f6407180e2305a375c50903ba11f4382862e8d3b118c338c47102890b965198a27146e0b94516460f82de06da2fbc49d07e517a645e890286df0ebc1b785c883af0604311417382e606da089c4a103ae044a253c1a308ae18ba1dbc059052104261db84730211125620f8c66862f045c0fc403988d600e41d983ef078e016c1e4835518410386070824685432a144178a9d13d62a4401085f6843f131c26287d50bd1042602d821e8073013c1aa8039054217ea01cc67106ae183c20c8355040600e424a8c4a807319c41ab860f0406037c06e84190956129c18b869d021209f432d80388d3b01d40bf46718832143c5a484c90766129433883c910ea09f22d9c3af0d3916262c486eb141a094c50344e98a3a2e52190c5050b650bd617a82f109c213a419086f885830b0408446cf8d9e0b544a846cf94920b344ec45c1853e1704151429f8d9e0a7a4d3c19f03f126760db808e93372b5c564825315a51d5612d875486d70ecc1b547a784ae094457042d789c61e9a107c2d7041d192e1a382b50c960e042748bee93270fb441f498f903219ec145880e92f3070402842ef85de2dda4bbc6e312e61b4a4baca75133a059c516486193de059c4bd4805824e20120dac4f5036a21824b9c345065e1b6a4b7c2bd06b91dd6093806f0532023a1e6c3cd169d13ce3f286df108a0c7c42940478eea13cc0238581072a2a024b5c42f034d1f4651f824d1485173e2e78a7883a30744523409d857e0272392c8ff0fa110065438adb085e2b720e7c8c70e4904060808401039d25a601f801485ef13bc17b492f8dbe1b7414686d2841f096c10748b5916a24ba4b2c6df068a214a4b0c739080a1cf2121ca9f151a090c54a47499516160451e47478e8e1cfc202874884ab095454548ff91fe29324adc9b104b626ba375c25b04a2285222ec45d150912be2578a3107562a2215cc2b90dd5255e0a08c0089e713cc4d0445d85aa27aa082c4ef08ba0412389cc0b0e2621ca497c92f139d2556100815292a70b442c049518596276a444c0c11111253648e809c929302d44cf447f88ee2c44191407b823611fc03d48a583aa1c2a389cc0b0e260cec452489b82ca05a44bc44218842226a45ec1bb036d216e1d9885a85cf044417344ef89c213ba36cc6dd05fa1b62392cb090e4a22f22fcc94905b217e24a4c2ef05e213845cb487d828600521bfc37d10fa0dfa4a1c175036d24fe633827c926f19ec3ec81a31031117622e82ee8eeb2a242c08a3a8d37076462e88e083371dd434d819b13a116ce2d986d4926b07140db48db806a) (ReplayFast.packedGroup 6 0x220a144c0090fed0546004815084f30024383427380121f7a12fc0090df1083e00487d4840700243e641fb801213da04cc0090131077e0048604837f002431a41af801213d20b0c0090a19056660882b50ee50506041859e821b032c53d8a77145e083c53f40d193aa27a44f7897b02c20f82053c2890ccd01ae0048203014e106c035817b01a211143ea83e71001034615c80a784be029c02c8936814f056405381bf0f1d029e0ac81af04e6013c12f80d1028207ec0ef82c3021a02ec13c87890f42029c3cc84a101c60d9c2bf857701e215ac5d842c3862201ac10186ef0d8e1bcc35a86f10dd2045c4ab880706ce11ec3728c250aed07ee0a0820302f21f1417f87c082830564101814102f201ac0dd878082830564035820303f61ad40a084b083f70c040fd82c286030564068806b03761e82161c15904be01ac0dd878883f7038c335857682b3097c3ec806b035e07140ac41af84be080c0bc888e82b3045c139804f04be0344188820303ea15dc2b58159180215740bc840d035e11f440e81fb0d76310437241fb97721ed20d7c6f110e62ee43e2415984e6013c12f80d10622045c0fa857f0a8604ec38586f110e6080c03581790f8a02ec21e815910bd0346139825f040605e444780d1055604ec23581af0d8e1c2c37841af835e013c08680a50fb21c2c0fd87c5056f02ec15b41fb989e07ea15bc57b0aee15942b586ab027d034612f820300d609cc0bc888f0556050423587810d6a1e243cf80bb0222201c2bf854301a2027c239879684e7097c49b827304f306ec035427384be1f6412f827305860adc14b8279111e184c0ee88070afe19ec3c787b50da6203c05280bb06d2018c078427384e6206a161c2030836112415cc51b056f09cc455427982f2080a139c06b0ffe080a0dfc1bf00d5097e0e0806a843b118c33141fb8f3a1c2c437415988ca11d41e8412190fa1902035c1210d46056410180c916da0484035886b034230220acc1210d4601ac5b6825e8243056428e8203083611140ac851d0406106c0fd81590a3a013c090827282b3013c0ac821d00d6097e183873e84bb0cf43bb421d809e2db40ac872c80d71cb412e867b00d6070c10e4227890a304210ec22704061d0c12f8039043a013c20d8691033a1fc428982738372002c5f9425f8e86080c12f82030d2206840ce886f0fe22db428e817917aa21b4139827f166909ce37887c5174621ca113c203044e1d0c13986910342067443784e90fe109ce11387430406097e027886f033e03243f84227844e0976396804f040620640cf80c90fb1089e11383970405089e0e183f4843b21bc3a1819f03421fc45b486908407004c10181c1043a013c0098b6d0d1a1cfc0c9876e8407004c10181c3060e087402786910e86064c3b8421d843a004c11381c3138a065435e4227843a004c101873f03862e1210ecb6d0025080e0e08012801b00344b782f283d705f40d5c4650745065e5fb898882bf229c49f415782aa055a0acc06b0cf5055e16181a10dfd035e0aa81b702b100f601e8ae7049e2bb2065c0cb0d6e27d2065c1571402280c06589fb13ae27940b286528197275c4f281571402032c0f5897d140610bc0b28867071e27dc2a683d51362177c06b89f882af032c0f5817312f9032e4f18a0313ca055c500842f0782032c4fb89d70b920dbc2a589f90a4a227431089fa8197280c217815f005a032c2ea85d90a46177c0d580d704be065a0abc9e513c607ac4be81750d4227dc4eb8a0302ae089c0d8825f04a2065a0f5c9d713ca058c0048a030362165c2c0825b04a2095c4fe82c713fe27e413589fa83d327944eb86b713ea280c0f4897d011606dc4fd81550ca507a635b89f513ae280c1d680791082058c4fd842713ee188432889f883cf2e8406541e593be275421789dc82c30ebc1d58aa481ff0c3415340f9801a18e2004c1eb03ca004c00488f501f2056c12e893c81f3080c47a80f901fe24f41d588d51256024c49683050a6e033c032893a81ff235410183b504e503e646a820303ce03e407f81e502c21274496837b03d211cc10e8273816a22c20b0c8d511ea007c00481611279097610183b506c1080626284c70401094e2848906847b205c18188108477256c4d641ff81062e3c1ba8013020615b20f1c1110b1d078650c8644832f2c844fc418986761bea076c5e30ab6158c0764183882206220a3c4a50991043e08782510306093456a8147032e022c1018030832f043c1288183141e02d44df418380ca051e087825304a21adc56d410f8d6e2b3450b82d50795035e1d683e281970ea43d940c3822e269a01ec2570ea9003600682b8807707b401d40138076032c00980c3009e1d3c3bd8a6100b21de43f086c5017a013c3f2803d009609e43ed828315e6169c2a0847301a61f7201ec7e100b21b1405e810d06ca013c3f284110fd213ec24f803d0fb613640dd80d6807b0a0c01e40d78f0e078c3f3847d0b86181c0c18569110d032e06180130076013c02c86c514c204342f384bd0fd1004e01d80c3009e314462b803b002611cc3f440138076035c3d484b50186013c62881190fca141c02c86c5067a29845bd8229080a171c2d1825d0476032c3f0849f0025032e26680cb05b60d7a06bc0c30076013c628811900b21b1422a8a608077030c0278117021e)) (q (ReplayFast.packedGroup 6 0x25402980dd00b62c4c00788ef0632037c0bd80970c35037e589809500b200b401c88790915003e14e800e812b00e4015817700a6016402d80dd01be025204bc9210cc502560ef8675002900ae02980df01ba016c26284c7005a00e402c8201120602540c5869d005502560a78865036a0d24063405380720b5c11c802d00b22c4c1aa846308d611c4239887500a615b4321405390ea00e416b8239005a0164589835508d62024238846b08c6014a016cb13005a248c46382d70952120c15c847110ea1b0436480538d3a09da023c047153a09545514047808e2a1412c8a86808f095c25d402d807221e402c8355054e12d41aa8109076e0a82015c18b02a100762578046800f098442786dd068620c2002c3b30007083c1d140018002000c00380b51159000600080050006007446483c90766001c01582d5093a0fc40aa8580800b000c003802b05aa02d445685af1165000e00280030c3900164a1800700560b5400180050c3d000e03380018002007445d800700560b5448089430006257a015c00100561adc4a3402b8d6e007445b80670c4d007605a8007800e1adc46e4007800e000431588df003a02340438099005600b416382d10a56119c18a82eb058500b61b2836706c620ec4b388428057021c046808b06d20d941b387751042208c02b82b503f6207c18a82d0803b001c1b28363005600b400e87111085007600e88a9005a000446f862b000e0da41b2805310460ad440f82d106f20ddc14440538002237c315826711c623c42cc859d02b500b600088df0c560da41b3882104ce238c409825111e100ae016800111be18ac1b4836506ce0d8c41d88251086099c13688e300560ae2016c49b0002237c315800705520da41b28367005a20e4410869504ce232c47188130a56093c077402d8936000446f862b000e0da41b2802d10460ad440f82d106f20a22016c01d1152000446f862b06ca099c13688e3057200ac3418045038a1cd2015c007056a0c4c16888e9049e204200ec00111b6237a003c00111be00b446d88e70596000446f836706c6007400388ed00560ecc1e4830909220fc446881550b2d001e45488e7059607f42c285b5000d00b647382cb0002237c315836706c6013c045801d11ae00ac1848491005a23b42d788d0805b0ecc1e483ee80570d941b385bb0b7a16d42c588f9055900162d78628800716bc499400186ce0004002802b005a0acc29185850006230c4b681fd0c8e059c4844003800618ac016802b000a0b5405a822b1191000e016802b000a02540298097005a00ac00e80050566148c2c2821305aa000a029c02d0056007400282b30a46161402983a905a2084a029c02d000a014a04bc02d0056007400282b30a4616141638213012b0ea4029c8ed016a2322016c005005a23b401688d100560e942cd85530752102a016c02b000a0b54115890d00560b54115800507ba1614291834b0c1e2492015c6b700a61adc46e86b7000a2564015891b11fa0eac00f802c8057025c3134005800a1adc4ae802b119a05cc4948095069500ae35b800512ba00ac04ac59b0aa6228c488400592860f6435b80e7012a014c07383ad0446096c0024223858e000400e82130b0a148c01588c305b62312077c8e705b623a2073c6b70c4e18941d6802b0a46161400c862a812b0f640008005012a094412d83ad01ce00ac291858501de006447340ef8002039c01585230b0a006400188e881cf230c4628009117d000e0048002812b1adc029c8b7016a2372002c05309b60da407380ef099e0d8c40b880f00d60a5c14c88190cf614d421d40018002025416382cd0009025600080950b6e164c1a586b70c4e237448d80b5116e025e012808b1225025604a8007812e2362002cbaf11b900061b4836506ce0b2c00082af055a0014003400186d20d9c2db85270b26162c1118225070e0002003c00707121f2411242d185aa0b4447441598c96138426f815885670e9401588c8812f114c04b82b2845708ac5874003915223c4471802b04a2000a00ec01d004222a21a5c36906ce0f0a115cb31074900ae1b483670055056e1288b42826b058c09a402d877e0da41b3815b005a04d4487822a846710bc43340839446020c2cf83b30466087a137c26f0b661b3a139c27304be301c186427386960c54005827286b3043c57742ab89d6249c33c42658c5e30fc132407f823601fa129c51b088905064c9849d0281012e1ac84790302012a120c587089106263b0804b8312094c0f6824118da0aac0258511041e0dee238846b04ef05240e442418312090412981ed06f601640bc827686f706dc027878d0f95090639881898ec2094c0f6818902f201b402c869d04ed06263b0806d04a6013c0dd805906f60aac025813b08d60624288820f0ce106260f688a111161afc627857f0b9a06243d1870b11190626183818904810dee129876100b205e402781c510222fa408b8c4f0af2178436b878d0f6e20dc1a284be86df13ec38742538fba03243b041838332060c5aa825284d72f7c1eb814680130024135436180122502018c00900610b0600482c0843f002410f42f580120bd20dac00903690d2600487268537002414d4319801221a2188c00907f50a76004829c861b00244984301801218f2170c00905c1039600480e48587002444842b98012) (ReplayFast.packedGroup 6 0x79e1d9821e833306642ff4097812e27820e7c1cf180106d638b87188353054439a41a788c211b40a2413d890a0d32097c2a7035d04ae02284c2821f09fc053887b052103e6202836e809301240db816f0d9102160d481a7030200ea024c8f3036e0094024808b025604bc3f5808501f20862042c08b036e250c0428155021e2a2454d88631529043e045894300d6043c09e412b8116250c04281b718a604ac09e810f00d6200c407410f821e2bac1258ade8257022c6298943009e009410c813d0cce112c57a83850bf20b642718243002605bc2ae408591e61adc0db812b010a06d40f381b702aa218c54541e7836e1adc0958085036a0554035824b02de29bc1e085dc836b022c0da808b01da004c0fe8abc810b04ac0458ae7025606dc35b816f036e0124042815501da2a5c219801303021c045678a7103ce2b8a095c08b010a013c35b81b70256080c216881904ae30ec076801303fa2aa2101c049159206d40b780ed046601ac00987010f4d04ae044808b036e0124042804f0d6e080c0da806b04a218e40b7809914da2b445048aa70782007c0954203849a310a100c179002507a607681e903fa08020f4c04f0d5a17dc06b80ed0d8a013c36f86ad033e03b40f481790136118c1bd41e9836e25240f442018d8a05e435c804f0dbe045c62785770ad61b4c5ce86db04021b8c20284a10639080636985e70dba24bc19a86f708d21b5a0fec06d02f21a7404d41fb80060822092c4e318b103fe07682a701fe0a7c28e8bd317aa03dc00581c1037211140ef8bf30d921bf208cc9610e5903b609280ed0232070413f804f133a01bc632411981da09fc0928155133a01bc1c280a681db07ec0fe84fb0232070c5b6884d038206e406487370f221d9c076888483fb04645b48b6d109d07ee08c804f16da212a08ccb69009e070c08c81c101920c1c42a885110361cec3b58411032a10e20a6c995029a09ea0f5c06b035d077e1d9805c835f06bc10b81b5835e11745428a3512a216020d7c9eb016a26920d5c20108ed065e344885103461f9a0b9c78f0f260a343c8415b8046209a010c021003e294a0acc06b0a8905461a38158829f0e641c9805c8283080c02e413f8fb60a14336413d95360d640354131826225dc1998331103904c640a8973109101761f8800307dd00a6014805c824312741cb40db9366153c144844301b6230208fc06101021694131410983aa1b0a082c13d0bae135c09f40f39136065a06fc4c5098e06ba06ec11f17c2247a06ac003088d0036006863881831dd41e740b395160c6c541409d813a0b3416a89ba813b25fc165898480ef0f6c0db89a8808f1c1416989e6805f12041f4401796ee318c5e18c6a802b1d9c04a86848007000c035800307da311c00183ed1156005c1c28014802f0fb400188ab0a362cfc13f81c11156064428d804f0c2619ec40d880f0da61f6417f850503c6018c0ee88130e5615fc32580b3102a02f4016401587da000c45581910a362cfc1f5804f17020df422483470c6e121c03587d9103a19ec40986d3102a203c03182e68007000c1f68c4b07d6086c06a8003002e0f9c027801500620134023802f006a110414f820f171209f200ac3eb043601dc00783ed00062ddc06a805b0cb60274224829f02e201cc060887f002902761f6800316ee0fac10d801709c211046108c11008e037c417407783820fb40018bd107ce0fac10d804f03d60b1c00b81550a061d2418b857f00ee05ec0d540778dee150c299809d15ee01dc3de409d867609643428af10ecd01de183879a80070fac10d851b00ee2cfc04e8351058e035400b83e702aa000c0be8b6d01360ffa03bc04f0a360fac10d80d50892064404e8379002e0f9c0aa899301ba002c4678105074601dc11b80fb07ee086c027802b001601342148b2106460d7425a826f00561d24174877c80ef013c1d188cb04be12b418a81af00ba0b040bd807681bb037432d805b04f20a6c42c817b04e5027628d801707d605540278a1f013903be4d580b513e1027610d88f3013a2a2c51e8953154502763be825b14721c142c04017813a005c5ea805b07da161c07780110242004a077c05b002a2f5406e800f07d60fb44a683ed0b0e06cc009401787d6086c0b8809d07da161c1f38155009e002c02e8017038203cc098854d0bbe04241d780ef123a004c0d9817b180208dc1d18465028104260b886c9038205d408489c1016a2842084c171013a0fb42c383eb02aa004c2c0817b164a0b1c10f80fd08fe0d72079c17501e6277c05a899681e707040b883ed0b0e0f9c364868f03a21104002817b002502762f883eb07ce05540ba817103821f1c3648589149603cc17c801f0e060b1c2a88539013a03340f5809a813b028405a809c81e70fb42c3804f1326312c28d8191143e0e0400588cb01e603d446782f4820b0e7c08240d587da138c21f841901a903c612d825714b103be21484b50a1e00141fb840681cf006c62440df86b60914138831881ab09042248c4d105d00f601e899a813b024c11d409782c605744e9409580c201fa000c0010dd5014e0008528807300042a3402d800203c2015c02b115e28c2015c023003e279a007c053098a131c1ab834f005a00e402c8b1300b603740158095001e0e441cc839b052a122c24b80d50e3a23bc244809c801f))) (q (q (ReplayFast.packedGroup 6 0x35c09d808b0efa113c0b580b503c901a602680d70276022c04480ed0532027c0c4881f0fba01a40c1404d8116022402380ed053209fc0278739009a046400784cb0d5a1cc404fc09f01a1022613f829901da011c1108c3d01ae016402b8881058602e40278739009a013c39c87230d5a1cbc396811908b208cc2bf85430b5611cc069899903110136391872f022e103a023c08b008205dc04586b70082015c0aa8087024e03b414c804f00f230f40e281bb0ea60134009801d058e011c0d5837710ee083c07d8101091e0bc418a830c809b07140a1804d107e119423a814480730e9c58e85b2806b148c5be402f82c606ba00dc0410c65005e0208447002e00d446d8aab148e00bc0bc8ad5035e10c4044815515ae0e9c0c0894b137205dc3e9801b01ce04ec0d2854b03de14941ef815507160ef41dd85b3096e075401c89050f05022600b81af0d421ce40b489b8805f00bc00b803511b608d2017c017035e265406b84310e71005e0d78089002e2b5422384310e7205945234017811202ac01a81af002e055c0564017815606bc009885d1652022405581af0b06215c1c28415083206dc4dc802f02ba070c00b8a6c805f23944a7802f112502b637a864e8113035405581af002602240aa80ab158e00d40d7817502de071c2188ad50fde29b43d985d50a460e1459d82e3033502ae0558a470302055456381af15ae0ebc05689b901ce15242a585550a4a04b459c8a6d02e22b52056cac7035e250c3078ad508622efc53640ab836e02264dc8ad7158e06bc52383af01ce152c2928b3900822b5201ac0ab011200d40aa8a4700f206bc4dc8ad700820ebc56a817701ce0e542a68ac70abe075c4b540ab815606cc52340ab835e2d4402ec0ed002500d602781af148e06dc4dc81630e7201042184011850a2faa006c041002200d400681c1038a05dc009814303160b1c62581fb009a0c140cb404d80ae1dd409386390c62026411b400d806a0104008804d05da126c235848508da118433981c3053a0e8c39c80ad09fa015c02c8631185208c4116829f001a2cb2026c8ff05aa03ca01ac01100820b1c41f87a5093611ac0e2846d08c219cc0e1829d0746004c10084fd084601645b08087024e058404d805c8067106c1294011858e009400886cf016218c442c803511120122008c025058e0044055804d01620af461484ed006502c649a883e815700441638935008208fc35082bd05f6019c0fd80ad04c50046008804d8426004a008c2c7057e119c0558011004a02c46148c3509da17a42ae804c81630b1c2338011126a0104350816f00ce111c056888b06fe013402c8bf106b902b62e9843081531b7c32281a30d89025e2b383cc80cb2d2c0f8405d8fea032a020c49d076601741e283c912862eac0a780b101ba0104001851b10b6072407a838103ce24740418065058e07fc05680970ca901062fb8155093a037405880a9076601741e283c912862eac0a780410be2038415188eb010e015c046817f0ff612cc0818477058e0b8448e80ff00d602b207fc49d029e0ecc02e83c501ba2eac02080a9016217dc07088eb02fe12cc2f8801301fd040e0f38bdc81ff17dc0aa849d01520ecc02e83c50792250c5d5814f008205340f3891d06ba0b1c05640e18be2091c0aa80e100d6004c117817906fe03f60f3809a81c309344178bf1050e056206ec0b1015212741d9805d078a0f241e3829f014e06bc3f68012816312741d9805d078a07041f9858316da03fa054c49d07662eac06e8c01032202a407f8124815312741d98bab1802053c06e817f096601740c8814108ee000c2f8804110b6072405480b10c29037606e849d07662eac02e83c507921b2430c827481bb17dc0e08155093a0ecc5d58c0100ba0f241cd8943029e01043ba817f096617c446586c911a603f4081878b112e0b1c162865d015b0b942c0877c808312741d98bab0082000c5ea81c910b602b405488f680831274007836b076601741e283c9078e250c5d5814f0be2010409180eb06a62f843a2889712290106007810f04ce1d1443a80e1008203741534267923a0bba131c6971065008601089d880c30454030400985b60022130cb21049f0a94127425f887e0c02030c0610c21072e45a81ca83331ca40cc871a84ab16fc027898a83bf0a2c2e8414d848e02ca002c0050932077a0a5c0130e7a1c8c39b817905021b0a01bc5b9029600dc0a640478e0a011c543424f95fe00f2059c0b306d909361518247035e20bc4c740e181c200f2059c71f01650856088832b0429092e182851b167e20da122c2dd11461c0c50741b380b2012201ec1af007a01aa092c1250b0503de1d9841b036604840018bab06ea2c9407b8bd3039105062fd829f093a143c1d9814f02822eac2558c0102fd090e0278a2484830d145a5422f845e1ff455c824b156108ee1ed839d03f2135c2f942338466003c11d833f0e7908ee398846f129e1cf4119832f0e6a139439d815105fe1cca119c6ad03520d1439e41a98d5a0d0439886ad066208cc23481a884670cec35641a98e6e06a43a0422b868a038c0ec8bec844b1d340b48165132d088e14881ae843f095c2c8421b8a02221210cc35509b904d6001887881cf006c09a40238046039a061c5090185084e0768978812f02d404b4209809e1aa2101c06b1069) (ReplayFast.packedGroup 6 0xb4003800d02aa06dc61b8057000a2d840538c011636305c03885b902f609244b4848d057a0bca006c02d01da004c0bc800500da001c02c804f00d607a4021813b0c1e023c5b0810b005e2dec12a800d02e207f40b9801d0562029415b87ba80870014003805901da013c6008661005e31945b081fd00921f42017c0a7000900b60168041005e14745b6820a805f0104017805b00be00b40098121083608e4223804304fe2f4412e86f6805f016c0168219005d016e016801308360104129402f805a00bc035805b008601cc009805f01ee0ce4223839704fe0a7c477807502960c640e54073805a00bc0db405f805a00bc3428737033a1f8a021c02d005e1cf43f4819d0d1500ee0c5869c805b00b4021805f0f0e01cc0cb847d09fa004c01d81790f520214362800f0fd201ac02d8bd1024603ac3f0832f05921f6c03a8c011826050c0df4085805a010c00981790f5201cc0cb866d007602243f484730109022608a808c80e7010c0e284fc80bf010c0dd84fc8087070c0e0804316da253a021c03b03860684344830716da1a1201dc02d0fca070c4288b6d143900b60f6803b00e6010c0d1808910a6128427f805f023613f40ee81bb038a07d43c981970afe15dc052856b17d2289417f883d1762054401680bf1089022601d81a30112211423585e7144902260f6803b00e6010c251800f015202ec0d1805f039a15c42a1847312320cb447d405f83aa074c429800f0dbd00ee01d805f010f05e4334405f83da021c05481170d0e017c046868a80bf07b404380a90176074c08b868709fa00ec0ee81bb189e19942bf80a5005a017c34e4087807605e4334806b0d0e003c3458405022e12840ea831c810b0c1447d407382f200ea021c7a903461eea017c1c10026000c0dd81c5088e07ec26a817904fe004c035829f180204ec5e8802f109a1e4442788a50f7100be18387bd0212215200dc5db10a9001600381af00d6001402c8a4101da006c2f88017002629740e8817902f603c42b380fc803703b40038005148206bc02c801b008618cc00981fd00e5001600d8007005e0012034c04102ed007600385ce800b0074034801b000e013c03c86b7035e005c1d8838f084e1534559855f010a0f241178403012e0012042c5cf0109007600e808701da01640fe8012810f016400e80ed00e7004c0bc87ac8037001c00d86b7002d006e00d8069036e05bc10686c900b2001c02481d080d3001c0f5401b800e006c00381af13220e3c2a6855f00f201044e580848097001c2fe401d800e06ba006c425040d001e003846b08e600346254007800e013c006829f0096021c0e08073038a148400e8425041e051423a889e8097001c02c800d038a1bda003c059000e1ab4003873d00e609fc19e804b03b22d1c03580730096076428c80688097001c02581c30e45012e00386e700e5001e039805904fe013c04480c9000e012c40586cd0ae605e43d7404b811601cc13f804b0c91022e00380890192016402781790d31012e003804f00b201cc1838303015611bc4194007813e0164006808901922284039808b04fe05e400383d90c12080c04d842b0fae10e45a387e8800f0224006829f1802027c064815500e6016413f80990146012c25c8007056a0f4a04cc089001a027c039804f019218b402c88a104fe116c11485cb0bca10dc04c80ac813f0224064807300b2067c04f842f04fe1fa4362811302f21ea204fc19f013e02b604480c90fd1027e0cf8059001a022406488a100e609fc035845b080a10d4269860b02f2026a044c07300b2003413f80690a0e022407688a1013e067c051823b01570034389409f8a0e003413f88a108b608a42e585e5013e0654607409f84fe027c1838759082210e43f8409f901a086c3ad408980b2070c039806904fe027c00985f50fd209fc00688a10bea02243a7409f8da21b8c19d881c8113104421c820280d309fc02c807300d2070c02788530dbe09743f2407381da00343f1800d109e02240398059001a09fc027809f0d5e07640558747033102ae0bc80ab001a022404f80590d5e01cc44c82df0e4102ae0448059001a027c35780e30aee15ac02784f102f22ee4390409f80e6016400688a1013e067c045827f044a17aa04fc073001a101440b4099880a080a044c059001a022404c870c811301cc04c809f00da069c044409f80b2003436588a1009e1acc384841104fe17b420286d281330714044801c811b03e4035401d82aa1adc0458079008208d4360808d018e027c00e408d801a0822044c00d009e148403980590d6e022c0c0806d02f21a940208177019602340c681430c720264107814508ea0d7c0038189157e1002039c04f001a212a034c00d04850136181884a809700341fe8757001a1e1413f8371009e228436c804b068a07640da884a8097003413f804f080a09744254047889a01cc31c400d8d6e00340258047009a03b423781c908ca11d400981490ab9012e02680ed0026119423a841e801b013c02680ed008e0034025404d8082013c04580691032013402c80ed0112132c2798965068e072a044c04f0116022403480590dbe027c419406980b2013406b813b01da0a6403486d50d8a030c2bb855b0cae07a435840698d6e01a4265808b01da02ac3ec87e9080a03ba055c04d018615ec2ac8069058e)) (q (ReplayFast.packedGroup 6 0x3422c85770ab615fc2a1828d00661d9c20880308067013c0028059125e00340bc87b90f36074c12c8a7e8063016c002800d009e061409d80691316010406b402d80b61dd200ec05b0061006e02d88f2802b00344cf4013808221e2008c1b9000600140098011002a014414b800d0e4619b43ec87db022a011403180810a5e14b42ac855b003600742f889ab1342094408f89a30cc21d3a00ec005002200540098003052e1f6c391866d008a018c0068115010214bc2ac852d0ab6035c00dc0030e46003409d865702da1d3c1ec8032802b06e400887e3060e06f43f340118006003400281ed002a006c30980110e6e1a14022802d0a6215f40fc81bd0a0500460f680050036184c001800d00260a5c00e804300ae0044298857d0b1e014a008c00d002201f2021c1bd003a004c14b801b0006003400280430dc2078419040438006004c14b801d0086179c00d800d009a0cc40d488230256211a021c00d000a16c4021880e809b07b4001801d000a006c309800d009a01940e984730f7a0c143db404d8a3618ec2398bdd0106111200ec013052e07b4002801b0c260034322867b0cfa00740de86890b1e15fc2ba85ab009a179c3418af3061e021c32c404d868211cc33f401d8c8a146c006868b063e06f43418689060a19fc325801c8037000c00a801b0e6e00143428045022e00340de884d08ae163a00dc00d00260a5c1aa804d037a006c282807f009a046c0068013052e0d540de801b0b1e15fc299800300c61cbc022807c80af003400285b1101e105c40e404d86aa004c14b804d00a706f400d404d800a0d5434584ff001a045c0fc85770ab6004c14b867d0cf6048c28d8003092201340a785f105fe0534340835301b50136001864f001a2e5406b82050cb100b6006807c8023003400880450e5d006e001801a803b0bfc340401b801a001439d868910aa2e2c20b8828802b0054009801b002a0074007811d0a1600340fc857f0b9a17d400a837316ee312c37b834d042a0cec40a401d801a17d41928bdf002b00142858015001a17d41b88329102a0034002850b002a17d419b837106e620445fc83fc802b0054345401b84be0f9200ac11b001a000c39e81f90afe14cc00d80150a2a018459a876c8037000c39e811b001a09fc022845703f1005642a804f003a006c424824b103a00344278015064d006e00e801b00061cf44b8827f052e2dac031882a803b207408d800d03f215fc299804f0dc60044415801d005a0c943eb834107061c5441b81510f8500b600686e315ee1efc259801d801a046c0fc857f0a661b8c0988af70f7e00740bc876c803b000c39e800d00c10056345881d051e213a001c015026a071442a801d001a013c345811b0b1e15fc29980d504fe000c2b78b5315e21db415d85da802b000c2b78b53003a13fc016801504a60aec6338b7501aa09fc00e804f001a191404a86b0802b007427f80d504fe0714027800d009a05e400a8371115500560068014809b007406a827f001a014c0ea804d0f69014e00e84ff01aa09fc0018155085200340f98a7f00ae28bc2bb83a70266152c29283df07160ef41dd840900a601361b887b8805b007406a827f009e00340ec8ab704ba15fc01686850482205a016c01d01aa09fc001856f16a6013c12982bb081a076427f802d0cf62c5c3ae402d801a2adc2bb855b0afe04440ec822b048203a40c38658803b000c5a9813503820074362804f0cda1f6408a81c50fd223cc22a817700161ea40dd817912aa146c5e8401d803a07040e28bd0803b000c38a804f03821f6409f80130a3600b43a7866d022a094c155801d0fc100be0178be9009a11ac429404d805e20cc026802f00ba1f940e18be880bb00bc5f4881900d600bc419833f038a06f439c8793014a145c08b800d09fe07e42bf85750af614f401788330d261a5413f8007108a1a1c05b8b6b059a03a4306402f80ba0034017805f00db0a44097405f8fca0164035847310a50176076802f001a088c01782a680ab001c153402f80be214c1a8805f10a6144440c837d00aa2db43f2802f108a017436f833110a200340f1857f0a66150c05e827f000e1a1c37681d315e21eec0bc876880bf2db43f2805d0dbe00bc422800d063d017602e80590d0d017602a885116da1f9408b800d0b1e15fc2998c1d04fe01f405a8b6d0fca0d54429835302462ffc3dd81d5019501560178845001a139436f805506a2214c18f8b6d0fc9015627281290fca11a40358852805f01544298469005e054402e883c80ab00bc0a8883d00aa139402e405580aa01ac3f2405594ae00be02a884b052601e401740558d0e001c07687e500aa214c402806c80ab1a1c002800700be03142d080051096029c1b08055135d01b6425824305fa04f441e406b801a1b7c02f811709fe12d40f688e103ee15fc00286870482206202fc11709fe003425a81ed11c207dc2bf85430dbe13cc035883300be212c183833d0616214417e80d901d220f405a851f044e01ec05786390d0d01ae1a18c0c80bf00340f684b509e609fc0a88347107a16b402ec2ff10a1016e002800d128606dc35b815502de06cc0158a3b144e28f4518842d043d015e0068a7c8093029c14f80128087130c40d402f801a04ba016c003172900763ed800d027e2bcc2d28010802706bc006c02d00ba) (q (ReplayFast.packedGroup 5 0x10bc34f818100760084007838d034a23dc0ea80910359005e06782d31289004e0068003002200140094007842e25440168943048a15442c6816f0096001c01c80311802019c012801d003619bc011815e800f00340d7800700562d8c00b8002805b003400280470021004e2028012804305e401e4017802e10c454484330059004e00981c5002605540218003009e1fa4317857b0aca215417f80210f2a1f3c09d80370eda155c6008265105500de0218b05000500860dd80138006003439e8013009206f400680430006013c3f4862f0afe14cc08a801303be20ac39e85770ab615ec2b28795014a00843b6842500ea014401b818e80a3010c001827f094d013e0e181c100261cf4001800d009321540138076805f00340084003800600ba023c0030231011600184e6807b000c34c4031800600c201cc00300a900d60d78003085a00ba016c42d0021009e00183f28047048c5ff401181de001e4f88a3d003e183c53581b702ea2a940038027151e055409b8bc1006a1522003ca8b13e206dc0aa86771479000e02084470006001c0084003927209fc0014011927209fc0248b6d0007000c00881c88043064c08240138e7a0114021400f82ce1a9c5e78038800b11cc1d0800f0009002e0ad802300410016016800b08d6118c23880410026125401e84c5098e037c072848d02f601440028b6d039100f600d802d08e62ebc235846308e20104009803d09be2f1c254804f16da011c0bb8616809f2f7c188847108c612542398baf0026014c02781490076073a01ec46b08c611c40208b6f099214440278057007a1b04023c1490076072201ec04700aa00f202bc0d702ee197c600877b0166223c086402d88e62ebc23184710082004c5bf8603096605e40be80fb05ee231c10e84ef0c4622e4210845f01be00b2029c01301be09ac0a3822d0d6e00b2028c01b117a05da002c00d000a01b2027c00504c100a60028028809b00144814027800a009a025c0050ce9011e0028290801700140054043800a1a2a019c0050cf500c600282a2805b001412740078832041a002c005009e00ba002c031005a001400384050096206c182881102a21072002c0330062001402d87750099001e0218007006200b42d0811708960c94002805b009e011c0ec80c0808f00343bf85790bc21302016c04300660014016804d008e0014019802d009a010c006804f0506208c18f8059079d013641582831039011e02c8815001a0c7c369402d805a00c2021c03101da001402d87d905061dd43ed4033800e2fc4018c005014e00c4037805b000e08f445583fd0a3e16540de81c5008d00c60768005163e) (ReplayFast.packedGroup 4 0x340048001004e001c000800900260112000c041001a001c00780090376070400883a70006004c215800b0d6e024c00a82110b0a1584002881b00661e3c40e87d908a20002004c1c5001a003c0db80b50011001e0038a3a802b001c518400f800e2752005c007145900264c68007801a00441d78009000e01044ba800b003e024c09c85510a721634007872505aa006432a400f8052033448580a08017001c4304009805a00bc35b8155000e002c5bc85510b1a003c00a801d002e2abc12886770d6e055400389871302002404e8580802f055400386b700162de400a800f0aa2163400e8017003609a412b8005038a055400389c90b020b1c167853b03b6271a00dc155000e1adc0058b790aa216345578014802f2d8c4c14015801e055400386b700162de42a585250a9215841d781bb12fe26b4049801b008226fc00a8017137a26840bb842f009a00844db83f90b660f7c1dc838d02a606b40c081d5034900864df86210f6626d200bc6b702aa001c007897f002a26b41d780168037003c00386b70082006c4df400f82aa003c00981b0803b15442c6825b155d003e05a800e8037003401a400f82aa001c35b800b16f2152c29285490ac20ebc0e089f30196010450783e1140a05dc4f38235007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18385 : (runProg 6 (evenMask 217) (s18385,get4 s18385 0) p18385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h12 h36 h44 h76 h82 h86 h88 h90 h92 h100 h102 h108 h118 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u122 (R u92 (R u90 Z1318 90) 92) 122)
  have u94 := (R u122 (R u92 (R u90 Z1327 90) 92) 122)
  have u74 := (R u122 (R u92 (R u90 Z1330 90) 92) 122)
  have u28 := (R u92 Z1394 92)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u85 := (R (R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94) u118 118)
  have u70 := (R (R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94) u118 118)
  have u69 := (R u85 (R u70 (R u65 Z226 65) 70) 85)
  have u6 := (R u70 Z247 70)
  have u81 := (R u113 (R u85 (R u65 Z856 65) 85) 113)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s18385 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5740,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7125 u74 74) u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 (R u85 Z2744 85) 113),Z3879⟩,⟨⟨Z378,Z5830,Z378,Z378⟩,⟨Z2032,(R Z7522 u88 88),Z2032,Z2032⟩,(R u127 Z3045 127),(R (R Z4862 u36 36) u100 100)⟩,⟨⟨(R u79 Z750 79),(R Z6199 u82 82),(R u79 Z750 79),(R u79 Z750 79)⟩,(R u44 Z2254 44),(R u63 Z3269 63),Z5180⟩,⟨⟨Z1129,(R Z6740 u74 74),Z1129,Z1129⟩,(R Z2503 u108 108),Z3619,(R Z5589 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5762 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1765,(R (R Z7161 u74 74) u118 118),Z1765,Z1765⟩,(R u127 Z2849 127),Z4527⟩,⟨⟨(R Z484 u26 26),Z5869,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z7561 u88 88),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u63 Z3128 63),Z4893⟩,⟨⟨(R u79 Z787 79),Z6278,(R u79 Z787 79),(R u79 Z787 79)⟩,Z2345,Z3316,Z5254⟩,⟨⟨Z1201,(R Z6796 u88 88),Z1201,Z1201⟩,(R u113 Z2535 113),Z3665,(R Z5624 u102 102)⟩⟩,⟨⟨⟨Z139,(R (R Z5778 u36 36) u100 100),Z139,Z139⟩,⟨Z1893,(R (R Z7241 u82 82) u94 94),Z1893,Z1893⟩,Z2902,Z4716⟩,⟨⟨(R u79 Z645 79),Z6003,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2133,(R (R Z7728 u94 94) u118 118),Z2133,Z2133⟩,(R Z3202 u58 58),Z5135⟩,⟨⟨Z948,(R Z6410 u89 89),Z948,Z948⟩,Z2366,Z3452,(R Z5282 u102 102)⟩,⟨⟨(R u92 (R u90 Z1431 90) 92),(R Z6846 u118 118),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,(R u49 Z2598 49),Z3735,(R Z5674 u102 102)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z5801 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1978,(R (R Z7288 u82 82) u118 118),Z1978,Z1978⟩,(R u122 (R u90 Z2995 90) 122),Z4810⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R Z6138 u74 74),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R (R Z2184 u74 74) u108 108),Z7769,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,(R u127 Z3249 127),(R (R Z5155 u36 36) u100 100)⟩,⟨⟨Z980,(R Z6594 u118 118),Z980,Z980⟩,Z2401,Z3553,(R (R Z5466 u36 36) u100 100)⟩,⟨⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7054 u74 74) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z2671 u36 36),Z3823,(R (R Z5712 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5750,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7130 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2776 u22 22),Z3883⟩,⟨⟨(R u70 Z390 70),Z5842,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z2039,(R Z7528 u88 88),Z2039,Z2039⟩,(R u127 Z3061 127),(R (R Z4866 u36 36) u100 100)⟩,⟨⟨(R u79 Z757 79),(R Z6211 u82 82),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u44 (R Z2263 u36 36) 44),(R u63 Z3273 63),Z5187⟩,⟨⟨Z1154,(R Z6745 u74 74),Z1154,Z1154⟩,(R u49 Z2511 49),Z3635,(R Z5599 u102 102)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z5766 u36 36) u100 100),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1789 u36 36),(R Z7181 u82 82),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2859,(R (R Z4564 u36 36) u100 100)⟩,⟨⟨(R u79 Z550 79),(R Z5959 u74 74),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z2083,(R Z7689 u94 94),Z2083,Z2083⟩,(R u127 Z3153 127),Z4901⟩,⟨⟨(R u79 Z794 79),(R Z6287 u118 118),(R u79 Z794 79),(R u79 Z794 79)⟩,Z2351,Z3325,Z5264⟩,⟨⟨(R Z1208 u22 22),(R Z6803 u88 88),(R Z1208 u22 22),(R Z1208 u22 22)⟩,(R u49 Z2544 49),Z3684,(R (R Z5653 u36 36) u100 100)⟩⟩,⟨⟨⟨Z173,(R (R Z5782 u36 36) u100 100),Z173,Z173⟩,⟨(R (R Z1922 u69 69) u102 102),(R Z7251 u82 82),(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,(R (R Z2909 u88 88) u118 118),Z4766⟩,⟨⟨(R u79 Z657 79),Z6019,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u44 Z2137 44),Z7741,(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R (R Z3227 u94 94) u118 118),Z5141⟩,⟨⟨Z961,Z6539,Z961,Z961⟩,Z2377,Z3488,Z5309⟩,⟨⟨(R u92 (R Z1445 u76 76) 92),Z6865,(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,(R u113 Z2623 113),Z3760,Z5694⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z5810 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z2006,(R Z7317 u88 88),Z2006,Z2006⟩,(R u122 Z3003 122),(R (R Z4839 u36 36) u100 100)⟩,⟨⟨(R u15 Z732 15),(R Z6155 u74 74),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2229,(R Z7806 u118 118),Z2229,Z2229⟩,(R u127 Z3253 127),(R Z5159 u102 102)⟩,⟨⟨Z989,Z6643,Z989,Z989⟩,(R u63 (R u15 Z2421 15) 63),Z3579,(R (R Z5470 u36 36) u100 100)⟩,⟨⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7086 u74 74) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2684,Z3831,(R (R Z5716 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5754 u36 36) u100 100) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1735 u36 36),(R (R Z7135 u74 74) u118 118),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u63 Z2815 63),(R (R Z4012 u36 36) u100 100)⟩,⟨⟨Z406,Z5853,Z406,Z406⟩,⟨Z2046,(R Z7539 u88 88),Z2046,Z2046⟩,Z3071,(R Z4874 u102 102)⟩,⟨⟨(R u15 Z761 15),(R (R Z6227 u82 82) u118 118),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2326,(R u127 Z3293 127),Z5191⟩,⟨⟨Z1187,(R Z6757 u82 82),Z1187,Z1187⟩,(R u113 Z2525 113),Z3642,(R (R Z5613 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5770 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1811,(R (R Z7205 u82 82) u88 88),Z1811,Z1811⟩,Z2875,(R (R Z4580 u36 36) u100 100)⟩,⟨⟨(R u79 Z557 79),(R Z5974 u88 88),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z2107,(R (R Z7695 u94 94) u118 118),Z2107,Z2107⟩,(R u127 Z3164 127),(R (R Z5092 u36 36) u100 100)⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z6366 u88 88),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,Z2357,Z3395,(R (R Z5270 u36 36) u100 100)⟩,⟨⟨(R Z1366 u28 28),(R (R Z6816 u89 89) u118 118),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u49 Z2551 49),Z3691,Z5661⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z5786 u36 36) u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1930,(R Z7265 u82 82),Z1930,Z1930⟩,(R u49 Z2930 49),(R Z4775 u102 102)⟩,⟨⟨(R Z692 u6 6),(R (R Z6103 u74 74) u82 82),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u44 Z2147 44),Z7748,(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u63 Z3237 63),Z5147⟩,⟨⟨(R Z967 u81 81),Z6547,(R Z967 u81 81),(R Z967 u81 81)⟩,Z2386,Z3495,Z5457⟩,⟨⟨(R (R Z1496 u89 89) u94 94),(R Z6881 u118 118),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,(R u113 Z2634 113),Z3764,Z5704⟩⟩,⟨⟨⟨(R u79 Z343 79),(R Z5815 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z2016,(R Z7375 u118 118),Z2016,Z2016⟩,(R u122 (R u90 Z3009 90) 122),Z4852⟩,⟨⟨(R u15 Z741 15),(R (R Z6163 u74 74) u118 118),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2237 u108 108),(R Z7840 u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3260 127),(R Z5163 u102 102)⟩,⟨⟨(R u92 Z1005 92),Z6690,(R u92 Z1005 92),(R u92 Z1005 92)⟩,(R u127 (R u79 Z2447 79) 127),Z3595,(R Z5479 u102 102)⟩,⟨⟨(R Z1627 u28 28),(R (R (R Z7093 u74 74) u88 88) u118 118),(R Z1627 u28 28),(R Z1627 u28 28)⟩,(R Z2697 u100 100),Z3861,(R Z5723 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z5758 u36 36) u100 100) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z7150 u74 74) u118 118),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u127 Z2840 127),(R (R Z4332 u36 36) u100 100)⟩,⟨⟨(R u65 Z447 65),Z5860,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z2065,(R Z7548 u88 88),Z2065,Z2065⟩,(R u122 Z3108 122),Z4886⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z6254,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,Z2330,(R u127 Z3297 127),Z5215⟩,⟨⟨Z1191,(R Z6765 u88 88),Z1191,Z1191⟩,(R u113 Z2530 113),Z3649,(R Z5619 u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5774 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1815 u100 100),(R (R Z7211 u82 82) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2883,Z4660⟩,⟨⟨Z618,Z5994,Z618,Z618⟩,⟨Z2113,(R (R Z7710 u94 94) u118 118),Z2113,Z2113⟩,(R Z3198 u58 58),(R (R Z5128 u36 36) u100 100)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z6375 u88 88),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,Z2362,Z3418,(R (R Z5274 u36 36) u100 100)⟩,⟨⟨(R u92 (R u90 Z1421 90) 92),Z6841,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,Z2594,Z3703,(R (R Z5668 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u86 (R u70 Z287 70) 86),(R Z5790 u102 102),(R u86 (R u70 Z287 70) 86),(R u86 (R u70 Z287 70) 86)⟩,⟨Z1938,(R Z7274 u82 82),Z1938,Z1938⟩,(R u122 (R u113 Z2946 113) 122),(R (R Z4803 u36 36) u100 100)⟩,⟨⟨(R Z696 u6 6),(R (R Z6119 u74 74) u89 89),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z2167,(R Z7757 u118 118),Z2167,Z2167⟩,(R u63 Z3242 63),(R (R Z5151 u36 36) u100 100)⟩,⟨⟨Z973,Z6559,Z973,Z973⟩,(R Z2396 u102 102),Z3510,Z5462⟩,⟨⟨Z1516,(R (R Z7043 u74 74) u82 82),Z1516,Z1516⟩,Z2647,Z3795,(R (R (R Z5708 u36 36) u100 100) u102 102)⟩⟩,⟨⟨⟨Z353,Z5825,Z353,Z353⟩,⟨Z2027,(R (R Z7515 u88 88) u94 94),Z2027,Z2027⟩,Z3018,Z4857⟩,⟨⟨(R u79 Z745 79),(R (R Z6190 u82 82) u94 94),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u44 (R u12 Z2246 12) 44),(R u63 Z3265 63),Z5169⟩,⟨⟨(R u86 (R u85 Z1051 85) 86),(R (R Z6731 u74 74) u82 82),(R u86 (R u85 Z1051 85) 86),(R u86 (R u85 Z1051 85) 86)⟩,Z2495,Z3615,Z5497⟩,⟨⟨(R Z1631 u28 28),(R (R Z7120 u74 74) u94 94),(R Z1631 u28 28),(R Z1631 u28 28)⟩,(R u49 Z2706 49),Z3873,Z5735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5747,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7126 u74 74) u94 94) u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 (R u85 Z2745 85) 113),Z3880⟩,⟨⟨(R Z379 u6 6),Z5831,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨Z2033,(R Z7523 u88 88),Z2033,Z2033⟩,(R u127 Z3049 127),(R (R Z4863 u36 36) u100 100)⟩,⟨⟨(R u79 Z751 79),(R Z6202 u82 82),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u44 (R u12 Z2255 12) 44),(R u63 Z3270 63),Z5181⟩,⟨⟨Z1135,(R Z6741 u74 74),Z1135,Z1135⟩,Z2504,Z3620,Z5595⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5763 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1786 u36 36),(R (R Z7168 u74 74) u118 118),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u127 Z2850 127),Z4551⟩,⟨⟨Z512,Z5870,Z512,Z512⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z7562 u88 88) u118 118),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u63 Z3140 63),Z4896⟩,⟨⟨(R u79 Z788 79),Z6282,(R u79 Z788 79),(R u79 Z788 79)⟩,Z2347,Z3318,(R (R Z5258 u36 36) u100 100)⟩,⟨⟨Z1202,(R Z6798 u88 88),Z1202,Z1202⟩,(R u113 (R Z2540 u81 81) 113),Z3672,Z5634⟩⟩,⟨⟨⟨Z141,(R (R Z5779 u36 36) u100 100),Z141,Z141⟩,⟨Z1911,(R (R (R Z7246 u82 82) u94 94) u118 118),Z1911,Z1911⟩,(R Z2906 u118 118),Z4757⟩,⟨⟨(R u79 Z647 79),Z6007,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2134,(R (R Z7730 u94 94) u118 118),Z2134,Z2134⟩,(R Z3203 u58 58),Z5136⟩,⟨⟨Z949,(R Z6494 u94 94),Z949,Z949⟩,Z2367,Z3456,(R Z5283 u102 102)⟩,⟨⟨(R u92 (R u90 Z1433 90) 92),Z6856,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,(R u49 Z2610 49),Z3739,(R Z5676 u102 102)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z5803 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z2001,(R (R Z7290 u82 82) u118 118),Z2001,Z2001⟩,(R u122 (R u90 Z2998 90) 122),Z4811⟩,⟨⟨(R u15 Z726 15),(R Z6139 u74 74),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2189,(R Z7774 u118 118),Z2189,Z2189⟩,(R u127 Z3250 127),(R (R Z5156 u36 36) u100 100)⟩,⟨⟨Z982,Z6618,Z982,Z982⟩,(R u63 (R u15 Z2411 15) 63),Z3572,(R (R Z5467 u36 36) u100 100)⟩,⟨⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7057 u74 74) u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2673 u36 36),Z3826,(R (R Z5713 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5751,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7131 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2778 u22 22),Z3884⟩,⟨⟨(R u70 Z392 70),Z5847,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z2040,(R (R Z7529 u88 88) u118 118),Z2040,Z2040⟩,(R u127 Z3062 127),(R (R Z4867 u36 36) u100 100)⟩,⟨⟨Z758,(R Z6222 u82 82),Z758,Z758⟩,Z2300,(R u63 Z3274 63),Z5188⟩,⟨⟨(R u85 Z1167 85),(R Z6748 u82 82),(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R u49 Z2514 49),Z3637,Z5601⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5767 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1791,(R Z7185 u82 82),Z1791,Z1791⟩,Z2860,(R (R Z4568 u36 36) u100 100)⟩,⟨⟨(R u79 Z551 79),(R Z5962 u82 82),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2084,(R Z7690 u94 94),Z2084,Z2084⟩,(R u127 Z3154 127),Z4903⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z6350 u88 88) u89 89),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2352,Z3352,Z5265⟩,⟨⟨(R Z1256 u26 26),(R (R Z6804 u88 88) u118 118),(R Z1256 u26 26),(R Z1256 u26 26)⟩,(R u49 Z2545 49),Z3686,Z5656⟩⟩,⟨⟨⟨Z179,(R (R Z5783 u36 36) u100 100),Z179,Z179⟩,⟨Z1925,(R Z7253 u82 82),Z1925,Z1925⟩,(R Z2910 u88 88),Z4769⟩,⟨⟨(R u79 Z660 79),(R Z6022 u118 118),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u44 Z2138 44),Z7742,(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u63 Z3232 63),Z5144⟩,⟨⟨(R Z964 u81 81),Z6541,(R Z964 u81 81),(R Z964 u81 81)⟩,Z2378,Z3489,(R (R Z5444 u36 36) u100 100)⟩,⟨⟨Z1447,Z6866,Z1447,Z1447⟩,(R u113 Z2624 113),Z3761,Z5696⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z5811 u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z2007,(R (R Z7318 u88 88) u118 118),Z2007,Z2007⟩,(R u122 (R u90 Z3004 90) 122),Z4847⟩,⟨⟨(R u15 Z734 15),(R Z6158 u74 74),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2230,(R Z7815 u118 118),Z2230,Z2230⟩,(R u127 Z3254 127),(R Z5160 u102 102)⟩,⟨⟨(R Z991 u28 28),Z6659,(R Z991 u28 28),(R Z991 u28 28)⟩,(R u127 (R u79 Z2437 79) 127),Z3589,(R (R Z5471 u36 36) u100 100)⟩,⟨⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7088 u74 74) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2686,Z3832,(R Z5717 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5755 u36 36) u100 100) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1736 u36 36),(R Z7146 u74 74),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u63 Z2826 63),Z4044⟩,⟨⟨(R u1 Z414 1),Z5857,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z2050,(R Z7542 u88 88),Z2050,Z2050⟩,(R (R Z3093 u28 28) u58 58),Z4878⟩,⟨⟨(R u15 Z762 15),(R Z6238 u88 88),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2327,(R u127 Z3294 127),Z5192⟩,⟨⟨Z1188,(R Z6760 u82 82),Z1188,Z1188⟩,(R u113 Z2526 113),Z3644,(R (R Z5614 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5771 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1812 u100 100),(R (R Z7206 u82 82) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2878,(R (R Z4584 u36 36) u100 100)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z5975 u88 88),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z2109,(R Z7698 u94 94),Z2109,Z2109⟩,(R u127 Z3166 127),Z5098⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z6367 u88 88),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,Z2358,Z3397,(R (R Z5271 u36 36) u100 100)⟩,⟨⟨(R u92 Z1375 92),(R (R Z6837 u94 94) u118 118),(R u92 Z1375 92),(R u92 Z1375 92)⟩,(R u122 (R u113 Z2569 113) 122),Z3694,Z5662⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z5787 u36 36) u100 100),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1932,(R Z7268 u82 82),Z1932,Z1932⟩,(R u49 Z2932 49),Z4777⟩,⟨⟨(R Z693 u6 6),(R Z6106 u74 74),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u44 Z2149 44),Z7750,(R u44 Z2149 44),(R u44 Z2149 44)⟩,(R u63 Z3238 63),(R (R (R Z5148 u36 36) u100 100) u102 102)⟩,⟨⟨(R Z969 u81 81),Z6554,(R Z969 u81 81),(R Z969 u81 81)⟩,Z2387,Z3496,Z5458⟩,⟨⟨Z1503,(R (R Z7037 u74 74) u82 82),Z1503,Z1503⟩,(R u113 Z2635 113),Z3774,Z5705⟩⟩,⟨⟨⟨(R u79 Z344 79),(R Z5816 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z2022,Z7380,Z2022,Z2022⟩,(R u122 (R u90 Z3010 90) 122),Z4853⟩,⟨⟨(R u79 Z742 79),(R Z6170 u82 82),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2238 u108 108),(R Z7849 u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3261 127),(R Z5164 u102 102)⟩,⟨⟨Z1006,(R Z6695 u118 118),Z1006,Z1006⟩,Z2454,Z3596,Z5491⟩,⟨⟨(R Z1628 u28 28),(R (R Z7097 u74 74) u89 89),(R Z1628 u28 28),(R Z1628 u28 28)⟩,(R Z2698 u100 100),Z3864,(R Z5724 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z5759 u36 36) u100 100) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z7155 u74 74),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u127 Z2841 127),(R (R Z4432 u36 36) u100 100)⟩,⟨⟨(R u65 Z450 65),Z5861,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z2066,(R Z7549 u88 88),Z2066,Z2066⟩,(R u122 (R u92 Z3110 92) 122),Z4890⟩,⟨⟨(R u15 Z766 15),Z6255,(R u15 Z766 15),(R u15 Z766 15)⟩,Z2338,(R u127 Z3298 127),Z5218⟩,⟨⟨Z1192,Z6776,Z1192,Z1192⟩,(R u113 Z2531 113),Z3651,(R Z5621 u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5775 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1871,(R (R Z7212 u82 82) u88 88),Z1871,Z1871⟩,Z2884,Z4668⟩,⟨⟨(R u15 Z621 15),Z5995,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2121,(R Z7715 u94 94),Z2121,Z2121⟩,(R Z3199 u58 58),(R Z5129 u102 102)⟩,⟨⟨Z917,(R Z6386 u88 88),Z917,Z917⟩,Z2363,Z3420,(R (R Z5275 u36 36) u100 100)⟩,⟨⟨(R u92 (R u90 Z1422 90) 92),Z6842,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,(R u49 Z2595 49),Z3725,(R (R Z5669 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u86 (R u70 Z290 70) 86),(R Z5795 u102 102),(R u86 (R u70 Z290 70) 86),(R u86 (R u70 Z290 70) 86)⟩,⟨Z1941,(R Z7275 u82 82),Z1941,Z1941⟩,(R u113 Z2952 113),Z4806⟩,⟨⟨(R Z697 u6 6),(R Z6130 u74 74),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u122 Z2168 122),Z7763,(R u122 Z2168 122),(R u122 Z2168 122)⟩,(R u63 Z3244 63),(R (R Z5152 u36 36) u100 100)⟩,⟨⟨Z974,(R Z6562 u118 118),Z974,Z974⟩,(R Z2398 u102 102),Z3536,Z5463⟩,⟨⟨Z1553,(R (R Z7047 u74 74) u82 82),Z1553,Z1553⟩,Z2665,Z3799,(R (R Z5709 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z374 u6 6),Z5826,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨Z2028,(R (R Z7518 u88 88) u94 94),Z2028,Z2028⟩,(R u63 Z3024 63),(R (R (R Z4859 u36 36) u100 100) u102 102)⟩,⟨⟨(R u79 Z747 79),(R Z6194 u82 82),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u44 Z2248 44),(R u63 Z3266 63),Z5176⟩,⟨⟨(R u86 (R u85 Z1053 85) 86),(R (R Z6734 u74 74) u88 88),(R u86 (R u85 Z1053 85) 86),(R u86 (R u85 Z1053 85) 86)⟩,Z2496,Z3616,Z5503⟩,⟨⟨(R (R Z1656 u88 88) u94 94),(R (R Z7121 u74 74) u94 94),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,(R u113 Z2738 113),Z3874,Z5736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5748,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7128 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2767,Z3881⟩,⟨⟨(R u70 Z380 70),Z5833,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z2034,(R Z7524 u88 88),Z2034,Z2034⟩,(R u127 Z3050 127),(R (R Z4864 u36 36) u100 100)⟩,⟨⟨(R u79 Z752 79),(R Z6203 u82 82),(R u79 Z752 79),(R u79 Z752 79)⟩,(R u44 (R u12 Z2258 12) 44),(R u63 Z3271 63),Z5183⟩,⟨⟨(R Z1151 u21 21),(R Z6742 u74 74),(R Z1151 u21 21),(R Z1151 u21 21)⟩,(R Z2505 u108 108),Z3632,Z5596⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z5764 u36 36) u100 100),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1787 u36 36),(R (R Z7170 u74 74) u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u127 Z2852 127),(R (R (R Z4556 u36 36) u100 100) u102 102)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z5871,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R Z2080 u102 102),(R (R Z7564 u88 88) u118 118),(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u127 Z3151 127),Z4898⟩,⟨⟨(R u79 Z792 79),Z6283,(R u79 Z792 79),(R u79 Z792 79)⟩,Z2348,Z3320,(R Z5259 u102 102)⟩,⟨⟨(R Z1204 u22 22),(R Z6799 u88 88),(R Z1204 u22 22),(R Z1204 u22 22)⟩,Z2541,Z3680,Z5647⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z5780 u36 36) u100 100),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z1919 u69 69) u102 102),(R Z7249 u82 82),(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,(R (R Z2907 u88 88) u118 118),(R (R Z4758 u36 36) u100 100)⟩,⟨⟨(R u79 Z648 79),Z6015,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2135,Z7733,Z2135,Z2135⟩,(R u122 Z3209 122),(R (R Z5138 u36 36) u100 100)⟩,⟨⟨Z950,Z6534,Z950,Z950⟩,Z2368,Z3458,Z5295⟩,⟨⟨(R u92 (R u90 Z1435 90) 92),(R Z6861 u118 118),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,(R u113 Z2621 113),Z3756,(R Z5678 u102 102)⟩⟩,⟨⟨⟨(R u15 Z314 15),(R Z5806 u102 102),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z2002,(R Z7310 u88 88),Z2002,Z2002⟩,(R u122 (R u90 Z3001 90) 122),(R (R Z4828 u36 36) u100 100)⟩,⟨⟨(R u15 Z728 15),(R Z6143 u74 74),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u44 Z2191 44),Z7799,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u127 Z3251 127),(R Z5157 u102 102)⟩,⟨⟨Z983,Z6619,Z983,Z983⟩,(R u63 (R u15 Z2417 15) 63),Z3575,(R (R Z5468 u36 36) u100 100)⟩,⟨⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z7084 u74 74) u88 88) u94 94),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2678,Z3829,(R (R Z5714 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5752,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1712,(R Z7133 u74 74),Z1712,Z1712⟩,Z2806,Z3885⟩,⟨⟨(R u70 Z394 70),Z5848,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z2044,(R Z7536 u88 88),Z2044,Z2044⟩,(R u127 Z3063 127),(R Z4872 u102 102)⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z6223 u82 82),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,Z2318,(R u127 Z3291 127),Z5189⟩,⟨⟨(R u85 Z1168 85),(R (R Z6750 u82 82) u88 88),(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u49 Z2515 49),Z3639,Z5607⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5768 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1808,(R (R (R Z7202 u82 82) u88 88) u89 89),Z1808,Z1808⟩,Z2871,(R (R Z4572 u36 36) u100 100)⟩,⟨⟨(R u79 Z555 79),(R Z5963 u82 82),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z2104,(R Z7691 u94 94),Z2104,Z2104⟩,(R u127 Z3162 127),(R (R Z5063 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6358 u88 88) u94 94),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2355,Z3392,(R (R (R Z5268 u36 36) u100 100) u102 102)⟩,⟨⟨(R Z1260 u26 26),(R Z6808 u89 89),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u49 Z2547 49),Z3689,Z5659⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5784 u36 36) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1927,(R Z7254 u82 82),Z1927,Z1927⟩,(R (R Z2911 u88 88) u118 118),Z4773⟩,⟨⟨Z671,(R Z6023 u118 118),Z671,Z671⟩,⟨(R u44 Z2140 44),Z7745,(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u63 Z3234 63),Z5145⟩,⟨⟨(R Z965 u81 81),Z6543,(R Z965 u81 81),(R Z965 u81 81)⟩,Z2380,Z3491,Z5447⟩,⟨⟨(R Z1471 u21 21),(R Z6867 u118 118),(R Z1471 u21 21),(R Z1471 u21 21)⟩,(R u113 Z2632 113),Z3762,Z5702⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z5812 u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z2009,Z7355,Z2009,Z2009⟩,(R u122 (R u90 Z3006 90) 122),(R (R Z4849 u36 36) u100 100)⟩,⟨⟨(R u15 Z735 15),(R Z6159 u74 74),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2231,(R Z7828 u118 118),Z2231,Z2231⟩,(R u127 Z3257 127),(R Z5161 u102 102)⟩,⟨⟨(R Z995 u28 28),Z6663,(R Z995 u28 28),(R Z995 u28 28)⟩,(R u127 (R u79 Z2443 79) 127),Z3591,(R (R Z5472 u36 36) u100 100)⟩,⟨⟨Z1606,(R (R Z7091 u74 74) u88 88),Z1606,Z1606⟩,Z2691,Z3854,(R Z5719 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R Z5756 u36 36) u100 100) u102 102),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1737,(R Z7148 u74 74),Z1737,Z1737⟩,(R u127 Z2834 127),(R (R Z4152 u36 36) u100 100)⟩,⟨⟨(R u1 Z415 1),Z5858,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z2051 u36 36),(R Z7543 u88 88),(R Z2051 u36 36),(R Z2051 u36 36)⟩,(R u122 Z3099 122),Z4881⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z6242 u89 89),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,Z2328,(R u127 Z3295 127),Z5211⟩,⟨⟨Z1189,(R Z6761 u82 82),Z1189,Z1189⟩,(R u113 Z2527 113),Z3645,(R (R Z5616 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5772 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1813 u100 100),(R (R Z7208 u82 82) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2880,(R (R Z4588 u36 36) u100 100)⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z5990,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z2110,(R Z7705 u94 94),Z2110,Z2110⟩,Z3177,(R Z5118 u102 102)⟩,⟨⟨(R Z887 u22 22),(R Z6370 u88 88),(R Z887 u22 22),(R Z887 u22 22)⟩,Z2359,Z3399,(R (R Z5272 u36 36) u100 100)⟩,⟨⟨(R u92 Z1376 92),Z6839,(R u92 Z1376 92),(R u92 Z1376 92)⟩,(R u113 Z2570 113),Z3697,(R (R (R Z5663 u36 36) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u70 Z284 70),(R (R Z5788 u36 36) u100 100),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1935,(R Z7269 u82 82),Z1935,Z1935⟩,(R u122 (R u113 Z2940 113) 122),Z4781⟩,⟨⟨Z694,(R (R Z6114 u74 74) u88 88),Z694,Z694⟩,⟨(R u44 Z2151 44),Z7751,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u63 Z3239 63),(R (R Z5149 u36 36) u100 100)⟩,⟨⟨Z970,Z6555,Z970,Z970⟩,Z2390,Z3498,Z5460⟩,⟨⟨Z1504,(R (R (R Z7039 u74 74) u82 82) u88 88),Z1504,Z1504⟩,(R u113 Z2636 113),Z3793,Z5706⟩⟩,⟨⟨⟨(R u79 Z346 79),Z5817,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z2024,(R (R Z7498 u88 88) u89 89),Z2024,Z2024⟩,(R u122 (R u90 Z3011 90) 122),Z4855⟩,⟨⟨(R u79 Z743 79),(R (R Z6178 u82 82) u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,(R Z2240 u108 108),(R u127 Z3263 127),Z5166⟩,⟨⟨(R u92 Z1016 92),(R Z6702 u118 118),(R u92 Z1016 92),(R u92 Z1016 92)⟩,Z2478,Z3613,Z5495⟩,⟨⟨(R Z1629 u28 28),(R (R Z7118 u74 74) u94 94),(R Z1629 u28 28),(R Z1629 u28 28)⟩,(R Z2699 u100 100),Z3866,Z5726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z5760 u36 36) u100 100) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1762 u100 100),(R (R Z7156 u74 74) u118 118),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u127 Z2846 127),(R (R Z4476 u36 36) u100 100)⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5862,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z2076,(R (R Z7550 u88 88) u118 118),Z2076,Z2076⟩,(R u122 (R u92 Z3112 92) 122),Z4891⟩,⟨⟨(R u15 Z768 15),Z6262,(R u15 Z768 15),(R u15 Z768 15)⟩,Z2343,(R u127 Z3299 127),Z5219⟩,⟨⟨Z1199,(R (R Z6793 u88 88) u89 89),Z1199,Z1199⟩,(R u113 Z2532 113),Z3661,(R Z5622 u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5776 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1873,(R (R (R Z7213 u82 82) u88 88) u118 118),Z1873,Z1873⟩,Z2885,Z4680⟩,⟨⟨(R u15 Z622 15),Z5998,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2122,(R (R Z7716 u94 94) u118 118),Z2122,Z2122⟩,(R Z3200 u58 58),Z5131⟩,⟨⟨Z922,(R Z6390 u88 88),Z922,Z922⟩,Z2364,Z3434,(R (R Z5276 u36 36) u100 100)⟩,⟨⟨(R u92 (R u90 Z1424 90) 92),Z6844,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,(R u49 Z2596 49),Z3729,(R (R Z5670 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R u70 (R Z295 u69 69) 70) u102 102),(R Z5798 u102 102),(R (R u70 (R Z295 u69 69) 70) u102 102),(R (R u70 (R Z295 u69 69) 70) u102 102)⟩,⟨(R Z1948 u6 6),(R (R Z7276 u82 82) u118 118),(R Z1948 u6 6),(R Z1948 u6 6)⟩,(R u113 Z2955 113),Z4807⟩,⟨⟨(R u70 Z706 70),(R Z6131 u74 74),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u122 Z2170 122),(R Z7764 u118 118),(R u122 Z2170 122),(R u122 Z2170 122)⟩,(R u63 Z3247 63),(R (R Z5153 u36 36) u100 100)⟩,⟨⟨Z976,(R Z6563 u118 118),Z976,Z976⟩,(R Z2399 u102 102),Z3546,(R (R (R Z5464 u36 36) u100 100) u102 102)⟩,⟨⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7050 u74 74) u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2669,Z3800,(R (R Z5710 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z376 u6 6),Z5827,(R Z376 u6 6),(R Z376 u6 6)⟩,⟨Z2029,(R (R Z7519 u88 88) u94 94),Z2029,Z2029⟩,(R u63 Z3025 63),(R (R Z4860 u36 36) u100 100)⟩,⟨⟨(R u79 Z748 79),(R Z6195 u82 82),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u44 (R u12 Z2249 12) 44),(R u63 Z3267 63),Z5177⟩,⟨⟨(R u86 (R u85 Z1058 85) 86),(R (R Z6737 u74 74) u94 94),(R u86 (R u85 Z1058 85) 86),(R u86 (R u85 Z1058 85) 86)⟩,(R Z2501 u108 108),Z3617,Z5504⟩,⟨⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7122 u74 74) u94 94),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 (R u85 Z2739 85) 113),Z3875,Z5737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5749,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7129 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2775 u22 22),Z3882⟩,⟨⟨(R u70 Z383 70),Z5839,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z2038,(R Z7527 u88 88),Z2038,Z2038⟩,(R u127 Z3056 127),(R (R Z4865 u36 36) u100 100)⟩,⟨⟨(R u79 Z754 79),(R Z6207 u82 82),(R u79 Z754 79),(R u79 Z754 79)⟩,(R u44 (R u12 Z2261 12) 44),(R u63 Z3272 63),Z5186⟩,⟨⟨(R Z1153 u21 21),(R Z6744 u74 74),(R Z1153 u21 21),(R Z1153 u21 21)⟩,(R u49 Z2509 49),Z3633,(R (R Z5598 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5765 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1788 u36 36),(R (R Z7174 u82 82) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2855,(R (R Z4560 u36 36) u100 100)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z5891,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z7590 u89 89),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R u127 Z3152 127),Z4899⟩,⟨⟨(R u79 Z793 79),(R Z6286 u118 118),(R u79 Z793 79),(R u79 Z793 79)⟩,Z2350,Z3324,Z5261⟩,⟨⟨(R Z1205 u22 22),(R Z6802 u88 88),(R Z1205 u22 22),(R Z1205 u22 22)⟩,(R u49 Z2542 49),Z3682,Z5652⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5781 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1920 u69 69) u102 102),(R Z7250 u82 82),(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,(R (R Z2908 u88 88) u118 118),Z4760⟩,⟨⟨(R u79 Z656 79),Z6018,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2136,Z7734,Z2136,Z2136⟩,(R u122 Z3215 122),(R Z5139 u102 102)⟩,⟨⟨Z960,Z6535,Z960,Z960⟩,Z2375,Z3465,Z5307⟩,⟨⟨(R u92 Z1438 92),Z6863,(R u92 Z1438 92),(R u92 Z1438 92)⟩,(R u113 Z2622 113),Z3759,Z5692⟩⟩,⟨⟨⟨(R u15 Z317 15),(R Z5807 u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z2004,(R Z7313 u88 88),Z2004,Z2004⟩,(R u122 Z3002 122),Z4836⟩,⟨⟨(R u15 Z730 15),(R Z6147 u74 74),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u44 Z2193 44),(R Z7801 u118 118),(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R u127 Z3252 127),(R Z5158 u102 102)⟩,⟨⟨Z986,(R Z6623 u118 118),Z986,Z986⟩,(R u63 (R u15 Z2420 15) 63),Z3578,(R (R Z5469 u36 36) u100 100)⟩,⟨⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7085 u74 74) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2680,Z3830,(R (R Z5715 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5753 u36 36) u100 100) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1733 u36 36),(R Z7134 u74 74),(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R u63 Z2814 63),Z3886⟩,⟨⟨(R Z404 u88 88),Z5850,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z2045,(R (R Z7537 u88 88) u118 118),Z2045,Z2045⟩,Z3068,(R Z4873 u102 102)⟩,⟨⟨(R u15 Z760 15),(R (R Z6226 u82 82) u118 118),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2319,(R u127 Z3292 127),Z5190⟩,⟨⟨(R Z1180 u88 88),(R Z6754 u82 82),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u49 Z2524 49),Z3641,(R (R (R Z5608 u36 36) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5769 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1809,(R (R (R Z7204 u82 82) u88 88) u94 94),Z1809,Z1809⟩,Z2872,(R (R Z4576 u36 36) u100 100)⟩,⟨⟨(R u79 Z556 79),Z5966,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2105,(R Z7693 u94 94),Z2105,Z2105⟩,(R u127 Z3163 127),Z5069⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6362 u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2356,Z3394,(R (R Z5269 u36 36) u100 100)⟩,⟨⟨Z1341,(R Z6814 u89 89),Z1341,Z1341⟩,(R u49 Z2548 49),Z3690,Z5660⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z5785 u36 36) u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1929,(R (R Z7255 u82 82) u118 118),Z1929,Z1929⟩,(R u49 Z2927 49),(R (R Z4774 u36 36) u100 100)⟩,⟨⟨Z690,(R (R Z6102 u74 74) u82 82),Z690,Z690⟩,⟨Z2145,(R Z7746 u118 118),Z2145,Z2145⟩,(R u63 Z3235 63),Z5146⟩,⟨⟨(R Z966 u81 81),Z6546,(R Z966 u81 81),(R Z966 u81 81)⟩,Z2384,Z3493,(R (R Z5454 u36 36) u100 100)⟩,⟨⟨(R u85 Z1493 85),Z6878,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u113 Z2633 113),Z3763,Z5703⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z5814 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z2015,(R Z7360 u118 118),Z2015,Z2015⟩,(R u122 (R u90 Z3007 90) 122),(R Z4850 u102 102)⟩,⟨⟨(R u15 Z739 15),(R (R Z6162 u74 74) u118 118),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z2236 u108 108),(R Z7830 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3259 127),(R Z5162 u102 102)⟩,⟨⟨(R u92 Z1004 92),(R Z6667 u118 118),(R u92 Z1004 92),(R u92 Z1004 92)⟩,(R u127 (R u79 Z2446 79) 127),Z3593,(R Z5477 u102 102)⟩,⟨⟨Z1621,(R (R Z7092 u74 74) u88 88),Z1621,Z1621⟩,(R Z2694 u100 100),Z3860,(R Z5722 u102 102)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z5757 u36 36) u100 100) u102 102),Z35,Z35⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z7149 u74 74),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u127 Z2837 127),Z4168⟩,⟨⟨(R u1 Z426 1),Z5859,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z2064,(R (R Z7544 u88 88) u118 118),Z2064,Z2064⟩,(R u122 (R u92 Z3101 92) 122),Z4883⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z6250 u94 94),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,Z2329,(R u127 Z3296 127),(R (R Z5212 u36 36) u100 100)⟩,⟨⟨Z1190,(R (R Z6762 u82 82) u118 118),Z1190,Z1190⟩,(R u113 Z2528 113),Z3647,(R Z5618 u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5773 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1814 u100 100),(R (R Z7209 u82 82) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2882,Z4652⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z5991,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,⟨Z2112,(R Z7708 u94 94),Z2112,Z2112⟩,Z3186,Z5125⟩,⟨⟨(R Z888 u26 26),(R Z6374 u88 88),(R Z888 u26 26),(R Z888 u26 26)⟩,Z2360,Z3417,(R (R Z5273 u36 36) u100 100)⟩,⟨⟨(R Z1393 u89 89),Z6840,(R Z1393 u89 89),(R Z1393 u89 89)⟩,(R u122 (R u113 Z2575 113) 122),Z3699,(R (R Z5665 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u86 (R u70 Z285 70) 86),(R Z5789 u102 102),(R u86 (R u70 Z285 70) 86),(R u86 (R u70 Z285 70) 86)⟩,⟨Z1936,(R (R Z7270 u82 82) u118 118),Z1936,Z1936⟩,(R u122 (R u113 Z2943 113) 122),Z4802⟩,⟨⟨(R Z695 u6 6),(R (R Z6115 u74 74) u88 88),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z2154,(R Z7752 u118 118),Z2154,Z2154⟩,(R u63 Z3241 63),(R (R Z5150 u36 36) u100 100)⟩,⟨⟨Z971,Z6558,Z971,Z971⟩,Z2393,Z3505,Z5461⟩,⟨⟨Z1510,(R (R (R Z7042 u74 74) u82 82) u94 94),Z1510,Z1510⟩,Z2645,Z3794,Z5707⟩⟩,⟨⟨⟨(R Z349 u69 69),Z5824,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z2025,(R (R Z7512 u88 88) u94 94),Z2025,Z2025⟩,(R u122 Z3012 122),Z4856⟩,⟨⟨(R u79 Z744 79),(R (R Z6182 u82 82) u89 89),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2241,Z3264,Z5167⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R Z6703 u118 118),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,Z2494,Z3614,Z5496⟩,⟨⟨Z1630,(R (R Z7119 u74 74) u94 94),Z1630,Z1630⟩,Z2700,Z3868,Z5727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5761 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1763 u102 102),(R Z7159 u74 74),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u127 Z2847 127),(R (R Z4516 u36 36) u100 100)⟩,⟨⟨(R u12 Z472 12),Z5864,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z7554 u88 88),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R u63 Z3127 63),Z4892⟩,⟨⟨(R u79 Z786 79),Z6270,(R u79 Z786 79),(R u79 Z786 79)⟩,Z2344,(R u127 Z3300 127),(R (R Z5248 u36 36) u100 100)⟩,⟨⟨Z1200,(R (R Z6795 u88 88) u94 94),Z1200,Z1200⟩,(R u113 Z2534 113),Z3663,(R Z5623 u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5777 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1892,(R (R Z7240 u82 82) u94 94),Z1892,Z1892⟩,Z2891,Z4688⟩,⟨⟨(R u15 Z634 15),Z5999,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2130,(R Z7719 u94 94),Z2130,Z2130⟩,Z3201,Z5134⟩,⟨⟨Z940,(R (R Z6395 u88 88) u118 118),Z940,Z940⟩,Z2365,Z3451,(R Z5281 u102 102)⟩,⟨⟨(R u92 Z1429 92),Z6845,(R u92 Z1429 92),(R u92 Z1429 92)⟩,(R u49 Z2597 49),Z3733,(R (R Z5671 u36 36) u100 100)⟩⟩,⟨⟨⟨Z300,(R Z5800 u102 102),Z300,Z300⟩,⟨Z1977,(R Z7287 u82 82),Z1977,Z1977⟩,(R u122 Z2992 122),Z4809⟩,⟨⟨(R u70 Z712 70),(R Z6135 u74 74),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u122 Z2179 122),(R Z7766 u118 118),(R u122 Z2179 122),(R u122 Z2179 122)⟩,(R u127 Z3248 127),(R (R Z5154 u36 36) u100 100)⟩,⟨⟨Z977,Z6591,Z977,Z977⟩,(R Z2400 u102 102),Z3547,(R (R Z5465 u36 36) u100 100)⟩,⟨⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z7051 u74 74) u82 82) u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2670 u36 36),Z3813,(R (R Z5711 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z377 u6 6),Z5829,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z2030,(R (R (R Z7520 u88 88) u94 94) u118 118),Z2030,Z2030⟩,(R u63 Z3037 63),(R (R Z4861 u36 36) u100 100)⟩,⟨⟨(R u79 Z749 79),(R Z6198 u82 82),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u44 (R u12 Z2252 12) 44),(R u63 Z3268 63),Z5179⟩,⟨⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z6738 u74 74),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,(R Z2502 u108 108),Z3618,Z5506⟩,⟨⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7124 u74 74) u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2743 113),Z3878,Z5739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18385 ok18385)
