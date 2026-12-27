import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s30497 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 7231952429390097743908) (lf 57349)) (node (lf 29140078370853) (lf 4295327768) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821735768226848834) (lf 1835072) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15772246187) (lf 1062954528037240892) (lf 15772246187) (lf 15772246187))) (node (node (lf 79174032212100) (lf 3539313) (lf 7231970444888118886438) (lf 79174032212100)) (node (lf 11745419407) (lf 102265050841116) (lf 11745419407) (lf 11745419407)) (node (lf 59929625468997) (lf 118760074371160) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846315731) (lf 1004423677276291154) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422773267) (lf 1597480) (lf 9003001997752602951730) (lf 3422773267)) (node (lf 134702859460773) (lf 1135019264605519912) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804250415315) (lf 1062930883168428052) (lf 135804250415315) (lf 135804250415315)) (node (lf 114852675792889672658419772) (lf 801715505831755784) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1286173) (lf 1135039058432458864) (lf 9003074065242245660740) (lf 1286173)) (node (lf 35738222026781) (lf 100067235512366) (lf 35738222026781) (lf 35738222026781)) (node (lf 778319) (lf 891817740988891178) (lf 778319) (lf 778319)) (node (lf 3260681) (lf 6936741465019331723284) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3293511) (lf 7305793448880598712356) (lf 1597575)) (node (lf 30239724199943) (lf 12214255640) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535120453701) (lf 1008923977697640520) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127639757) (lf 1004421477313478724) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11476787339) (lf 3441023) (lf 1098969576328790054) (lf 11476787339)) (node (lf 92487031319406406334308386) (lf 131951865233436) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 44535523139599) (lf 846751500964691976) (lf 44535523139599) (lf 44535523139599)) (node (lf 7986667575) (lf 1099000919389798492) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836929063844724740) (lf 138549404860460) (lf 891813886658396216) (lf 10182836929063844724740)) (node (lf 135802102669491) (lf 123156979630124) (lf 135802102669491) (lf 135802102669491)) (node (lf 1549287205854838808) (lf 1004410480049553444) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 9445872513900345131228) (lf 7453331357280361742344) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14832345237) (lf 837748699420786704) (lf 14832345237) (lf 14832345237)) (node (lf 68723570745373) (lf 963869282075672628) (lf 68723570745373) (lf 68723570745373)) (node (lf 876647) (lf 1004406082942500914) (lf 876647) (lf 876647)) (node (lf 3473689) (lf 8707691946493453205524) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11074084997) (lf 3293521) (lf 8117477209723059650596) (lf 11074084997)) (node (lf 1333096278779019272) (lf 123158993141784) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 13490512009) (lf 119860592590926) (lf 13490512009) (lf 13490512009)) (node (lf 16040943791) (lf 1004423676470984774) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301739535) (lf 13086588952) (lf 7969840210036866383914) (lf 5301739535)) (node (lf 31339638579221) (lf 900815587817930792) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523155985) (lf 1004423672310235144) (lf 44535523155985) (lf 44535523155985)) (node (lf 2105589) (lf 7231862342004387381256) (lf 2105589) (lf 2105589))) (node (node (lf 14429642899) (lf 1080966176089964602) (lf 882808886426894396) (lf 14429642899)) (node (lf 35737953558569) (lf 1135007169977434156) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675210) (lf 1098983323445657636) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105567) (lf 9002902895471056437256) (lf 2105567) (lf 2105567))) (node (node (lf 1564833) (lf 109960827043856) (lf 1564833) (lf 1564833)) (node (lf 516151) (lf 102266795671606) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 1098983324385181746) (lf 7315693605) (lf 7315693605)) (node (lf 3375401) (lf 9002920916466635718676) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13355786375) (lf 3277149) (lf 765703201487142950) (lf 13355786375)) (node (lf 1053944578863022218) (lf 810733698323677212) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 129207314800843) (lf 16913268860) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974509) (lf 1099000918181838922) (lf 1974509) (lf 1974509))) (node (node (lf 1225023080250851336) (lf 837759151358033948) (lf 6936804531906789441586) (lf 1225023080250851336)) (node (lf 64325524299797) (lf 1135007169977434152) (lf 64325524299797) (lf 64325524299797)) (node (lf 12470404365078690807826) (lf 1004406080929234964) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980599027) (lf 8707610875103090622472) (lf 16980599027) (lf 16980599027))) (node (node (lf 48932092846089) (lf 13825761358) (lf 9002983988851651575868) (lf 48932092846089)) (node (lf 103916399648923) (lf 13690830892) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766861) (lf 945860936248999974) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105597) (lf 6125057704176870785044) (lf 2105597) (lf 2105597))) (node (node (lf 4362346521) (lf 10469212184) (lf 4362346521) (lf 4362346521)) (node (lf 1630403) (lf 9298059835337991585850) (lf 1630403) (lf 1630403)) (node (lf 16175128777) (lf 1062954527768805432) (lf 16175128777) (lf 16175128777)) (node (lf 3162419) (lf 7969741127546529169444) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 90119) (lf 3522881) (lf 7748461263454904713252) (lf 90119)) (node (lf 88255274378863047984037892) (lf 138546786959384) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118211393167559) (lf 131956428636224) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930637) (lf 891820484734795844) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 109960827576454) (lf 3309941) (lf 7305793449980110340134) (lf 109960827576454)) (node (lf 16174669969) (lf 918820090991345692) (lf 16174669969) (lf 16174669969)) (node (lf 130305886871749) (lf 134153237332063) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007157) (lf 1098993765584724050) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 131952334995496) (lf 7453331383668640809016) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 14630469672) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 1099000914557960212) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245805) (lf 6936804508817045258248) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10478164998020239958042) (lf 9663873040) (lf 8707854103567829532742) (lf 10478164998020239958042)) (node (lf 33539064438813) (lf 7527172397661583638574) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827023) (lf 93464864358442) (lf 1827023) (lf 1827023)) (node (lf 3375377) (lf 6789203541226405904404) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1335443) (lf 3195211) (lf 7969876235535350530084) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 524312) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453641) (lf 113263388508236) (lf 44535120453641) (lf 44535120453641)) (node (lf 131957302051020) (lf 1062957271447494724) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 13758505099) (lf 15033720899) (lf 801734197529428010) (lf 13758505099)) (node (lf 100617462112403) (lf 98959536521256) (lf 100617462112403) (lf 100617462112403)) (node (lf 100949364644900102929465358) (lf 882780300131205128) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023607) (lf 6051198663690790535176) (lf 2023607) (lf 2023607))) (node (node (lf 99516339626117) (lf 123157383241780) (lf 8707773031077955321912) (lf 99516339626117)) (node (lf 135801968418983) (lf 900818886352863276) (lf 135801968418983) (lf 135801968418983)) (node (lf 123159866687688) (lf 1004413778584485924) (lf 123159866687688) (lf 123159866687688)) (node (lf 9335178535360133824700) (lf 8117414143935113560072) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 270363) (lf 123154966347792) (lf 270363) (lf 270363)) (node (lf 139100906021045) (lf 109963242962996) (lf 139100906021045) (lf 139100906021045)) (node (lf 1925351) (lf 909832140035276850) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 7453331363877431509012) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1613957) (lf 3227987) (lf 972867685371740196) (lf 1613957)) (node (lf 58827026571307) (lf 963883575726948376) (lf 58827026571307) (lf 58827026571307)) (node (lf 14564270217) (lf 1008923978100293710) (lf 14564270217) (lf 14564270217)) (node (lf 8855513644349823500462) (lf 111063492853834) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745239183) (lf 109964249595928) (lf 882798990822244394) (lf 11745239183)) (node (lf 64325524299827) (lf 98960341893160) (lf 64325524299827) (lf 64325524299827)) (node (lf 62127843418185) (lf 1099000913752653832) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007225) (lf 7748371176069194350600) (lf 2007225) (lf 2007225))) (node (node (lf 963870385950048390) (lf 15033720896) (lf 7453376421863937851452) (lf 963870385950048390)) (node (lf 35737953542169) (lf 123157785034796) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956382669815962) (lf 860285396503117862) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056415) (lf 945830694042075144) (lf 2056415) (lf 2056415))) (node (node (lf 1564827) (lf 112159850332176) (lf 1564827) (lf 1564827)) (node (lf 1564847) (lf 1135007169977516086) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 1004410481391730744) (lf 1892455) (lf 1892455)) (node (lf 3244331) (lf 9002956945263654748180) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 7231925408891845099558) (lf 13355901063)) (node (lf 59927477723179) (lf 918820090991181852) (lf 59927477723179) (lf 59927477723179)) (node (lf 8634058123378647646346) (lf 1135039062526099568) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8255348851) (lf 118760074313808) (lf 8255348851) (lf 8255348851))) (node (node (lf 1187983) (lf 1080953531236483100) (lf 9002839868166017318962) (lf 1187983)) (node (lf 134702591025331) (lf 524328) (lf 134702591025331) (lf 134702591025331)) (node (lf 133605361377491) (lf 909832138022010900) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315739) (lf 6936741458422261956616) (lf 16846315739) (lf 16846315739))) (node (node (lf 1946378251) (lf 14631067738) (lf 8707755023276515573828) (lf 1946378251)) (node (lf 102816351084699) (lf 123159127375916) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890863261) (lf 990896932522786854) (lf 123709890863261) (lf 123709890863261)) (node (lf 2105569) (lf 7231862348601457147924) (lf 2105569) (lf 2105569))) (node (node (lf 15100813457) (lf 100059182333976) (lf 15100813457) (lf 15100813457)) (node (lf 11953940561512800755778) (lf 138550948364346) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1925227) (lf 1099000916973879352) (lf 1925227) (lf 1925227)) (node (lf 3326259) (lf 6936741473815424745508) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 9002839860469435924516) (lf 1106053)) (node (lf 11074289796) (lf 12080021528) (lf 11074289796) (lf 11074289796)) (node (lf 127008023109831) (lf 1008918480139419720) (lf 127008023109831) (lf 127008023109831)) (node (lf 110016824881924623630630988) (lf 107757508788287) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5033287691) (lf 3187075) (lf 8707745999584586399782) (lf 5033287691)) (node (lf 16107552912) (lf 109961632350236) (lf 16107552912) (lf 16107552912)) (node (lf 15906480331) (lf 1004392885984198664) (lf 15906480331) (lf 15906480331)) (node (lf 1675403390463279156) (lf 1062968272133914712) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 12013756563) (lf 109962102112300) (lf 8707709980683172020280) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 123159664312360) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 1004396186398179364) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224719085) (lf 828737103596027912) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506572230805) (lf 85771570872336) (lf 8707836091368343273546) (lf 121506572230805)) (node (lf 35738221977629) (lf 819754092523339828) (lf 35738221977629) (lf 35738221977629)) (node (lf 1013431976714764448) (lf 1004423674591936554) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522833) (lf 6936804515414115024916) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 891802891542118436) (lf 1409359877)) (node (lf 1035923583015338118) (lf 918844280247222296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166948361) (lf 15034056780) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584211023) (lf 1099000917779185732) (lf 7584211023) (lf 7584211023))) (node (node (lf 13758603409) (lf 900827137522073616) (lf 7305739408983605051434) (lf 13758603409)) (node (lf 6863008549520194945170) (lf 109955994976296) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 113813078204559) (lf 74773166686216) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577781943) (lf 7231790284410349322248) (lf 16577781943) (lf 16577781943))) (node (node (lf 98966046916740) (lf 981884785264377910) (lf 1098979471933440056) (lf 98966046916740)) (node (lf 9076653869361651925158) (lf 963869282075574316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961242) (lf 945860936114782244) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056879) (lf 7453367386077380771848) (lf 1056879) (lf 1056879))) (node (node (lf 221199) (lf 7379508356586416799760) (lf 221199) (lf 221199)) (node (lf 138551150198964) (lf 1008918478797242420) (lf 138551150198964) (lf 138551150198964)) (node (lf 1990891) (lf 122607492530226) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 8117414150532183326740) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3359063) (lf 9002983975657512042532) (lf 1105927)) (node (lf 58827831894059) (lf 1835032) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233317385855918146) (lf 1135030265225117774) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1657395039200723052) (lf 972888583004946506) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11745222791) (lf 117658683621400) (lf 891806190077001770) (lf 11745222791)) (node (lf 33538930286629) (lf 963869282075574312) (lf 33538930286629) (lf 33538930286629)) (node (lf 12396716465226540220488) (lf 1004393986301149204) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 17248755897) (lf 9002749773083725561864) (lf 17248755897) (lf 17248755897))) (node (node (lf 31337759301641) (lf 927851487487967304) (lf 909830484191166524) (lf 31337759301641)) (node (lf 12416639157) (lf 524332) (lf 12416639157) (lf 12416639157)) (node (lf 68725718605853) (lf 860290894061338662) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023615) (lf 1098953083654373384) (lf 2023615) (lf 2023615))) (node (node (lf 1826967) (lf 117657408552976) (lf 1826967) (lf 1826967)) (node (lf 96718788228421268288241696) (lf 138550679928886) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892551) (lf 105015709139000) (lf 1892551) (lf 1892551)) (node (lf 3391789) (lf 9003074038853966594068) (lf 3391789) (lf 3391789)))) (node (node (node (lf 22541666230281) (lf 3260781) (lf 7231952430489609371686) (lf 22541666230281)) (node (lf 1351139265865949220) (lf 1134992876326191132) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 51132727140427) (lf 105014501302310) (lf 51132727140427) (lf 51132727140427)) (node (lf 8255332403) (lf 122610311200848) (lf 8255332403) (lf 8255332403))) (node (node (lf 1319057) (lf 102265520603176) (lf 7969876243231931924530) (lf 1319057)) (node (lf 134702322573461) (lf 918844280247222312) (lf 134702322573461) (lf 134702322573461)) (node (lf 1089990970752647314) (lf 122605479264276) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846119099) (lf 765686708812726280) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 123159664943190) (lf 945863679390908484) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 16107044908) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1008927827197264028) (lf 1098969576328912934) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3219847) (lf 6272640663966070390804) (lf 3219847) (lf 3219847))) (node (node (lf 319523) (lf 327704) (lf 319523) (lf 319523)) (node (lf 11953940561512599404548) (lf 123158724673600) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040960235) (lf 1004413780195098684) (lf 16040960235) (lf 16040960235)) (node (lf 3359035) (lf 8117333094534983532580) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 846766895268331556) (lf 1597573)) (node (lf 30239724216359) (lf 1135006070465789976) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486430125394151096454) (lf 119860189937736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110016824868412175078228012) (lf 945863680263340100) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1171595) (lf 3416479) (lf 909818389563260966) (lf 1171595)) (node (lf 32439284441139) (lf 113260167282716) (lf 32439284441139) (lf 32439284441139)) (node (lf 15906611405) (lf 860285394489851912) (lf 15906611405) (lf 15906611405)) (node (lf 16443662517) (lf 1062970465587028060) (lf 16443662517) (lf 16443662517))) (node (node (lf 29138736029715) (lf 117660831105068) (lf 882806687403638840) (lf 29138736029715)) (node (lf 93696104730989123407855638) (lf 819750793317302316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106505241) (lf 1004403882979688484) (lf 48934106505241) (lf 48934106505241)) (node (lf 139104664527069) (lf 8707691939896383438856) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506840682645) (lf 918813493921382416) (lf 1062970465587003472) (lf 121506840682645)) (node (lf 68723839311901) (lf 102266661453876) (lf 68723839311901) (lf 68723839311901)) (node (lf 843877) (lf 1099000916034355242) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 828743700665794580) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630683653) (lf 3178833) (lf 9002902910864219226148) (lf 4630683653)) (node (lf 22542605918217) (lf 123158724673560) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512069) (lf 1008923977966075980) (lf 13490512069) (lf 13490512069)) (node (lf 16175194343) (lf 945864779774967878) (lf 16175194343) (lf 16175194343))) (node (node (lf 112159850840196) (lf 1080971122617221136) (lf 7231970447087142141994) (lf 112159850840196)) (node (lf 8929061901273685835922) (lf 15032746024) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1071978770998018190) (lf 1004418174752014344) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577896633) (lf 6125057697579801018376) (lf 16577896633) (lf 16577896633))) (node (node (lf 3691192343) (lf 918836589504331834) (lf 8707854095871248138296) (lf 3691192343)) (node (lf 1515577) (lf 837769590141796396) (lf 1515577) (lf 1515577)) (node (lf 138003542139083) (lf 990896932388569124) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138689183988937637950) (lf 9002893888271801679880) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86441664369572614215221262) (lf 9297996761853464100880) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 138551150149788) (lf 15033860148) (lf 138551150149788) (lf 138551150149788)) (node (lf 1990819) (lf 990896933328093234) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 7969876226739257507860) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3277145) (lf 6936741474914936373286) (lf 4765048839)) (node (lf 129205167055019) (lf 131956428636184) (lf 129205167055019) (lf 129205167055019)) (node (lf 99740291233317385788735498) (lf 138552827412566) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200706640) (lf 1062960569982378058) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 44531361898505) (lf 138549404860440) (lf 1062942977796210730) (lf 44531361898505)) (node (lf 64325255864357) (lf 900819985864507432) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396716465226405969936) (lf 1004400583371014164) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8389615731) (lf 7305658325498614562824) (lf 8389615731) (lf 8389615731))) (node (node (lf 48929945329673) (lf 123158725681224) (lf 990895278289190972) (lf 48929945329673)) (node (lf 32439015923739) (lf 13422362668) (lf 32439015923739) (lf 32439015923739)) (node (lf 1567320846287601692) (lf 891817740720455718) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 9445859000902036996286) (lf 9002983960264349253640) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 2214830105) (lf 1008926172962832400) (lf 2214830105) (lf 2214830105)) (node (lf 581699) (lf 123157785083962) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 972882535221231672) (lf 16577781959) (lf 16577781959)) (node (lf 3440943) (lf 6936723459416915230756) (lf 3440943) (lf 3440943)))) (node (node (node (lf 79790579942186610048679940) (lf 3441009) (lf 7969822193439333613606) (lf 79790579942186610048679940)) (node (lf 11142328850567594819598) (lf 9297969746852769595420) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59929625469003) (lf 105015977697340) (lf 59929625469003) (lf 59929625469003)) (node (lf 16443662547) (lf 134148203995216) (lf 16443662547) (lf 16443662547))) (node (node (lf 1812111379) (lf 112161125400616) (lf 1062947375842721842) (lf 1812111379)) (node (lf 101716973625493) (lf 927853678659469352) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254343) (lf 1004421474092253204) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329366109) (lf 9002776794681489833992) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698127515) (lf 1135026963804553306) (lf 1098986069003206724) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 138553498501164) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232406172) (lf 860288695306485802) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3326211) (lf 747678907372978196) (lf 3326211) (lf 3326211))) (node (node (lf 1368227) (lf 138546786926616) (lf 1368227) (lf 1368227)) (node (lf 109964384813188) (lf 13825065024) (lf 109964384813188) (lf 109964384813188)) (node (lf 16040943819) (lf 1004418178241675324) (lf 16040943819) (lf 16040943819)) (node (lf 3178813) (lf 801730898994544676) (lf 3178813) (lf 3178813)))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 7305739405685070168100) (lf 90117)) (node (lf 55528357437477) (lf 109955994976280) (lf 55528357437477) (lf 55528357437477)) (node (lf 98530627489893313900199942) (lf 16107044928) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023324234301610) (lf 1062952873400983612) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 900799099506311300) (lf 3178869) (lf 846767994779959334) (lf 900799099506311300)) (node (lf 16040452263) (lf 1008908581581832220) (lf 16040452263) (lf 16040452263)) (node (lf 12249124504285802504266) (lf 122610311200831) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16846315699) (lf 1062964968028889170) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570453523) (lf 117660831105064) (lf 9003074055346641010738) (lf 5570453523)) (node (lf 134702859460757) (lf 13825065000) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804250415303) (lf 1062972117538930708) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792889672658288700) (lf 8117369107938839773192) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569877) (lf 79167790186512) (lf 972886377069412422) (lf 51131384569877)) (node (lf 68723839311931) (lf 1008906383766503470) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843423) (lf 909832139498405930) (lf 1843423) (lf 1843423)) (node (lf 3293449) (lf 765693305882492948) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3342663) (lf 7453367401470543560740) (lf 1204363)) (node (lf 56628540203047) (lf 12482723864) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964805) (lf 1008926176720928840) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104396091597) (lf 990899676537126980) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11476885643) (lf 3539327) (lf 8707836071577133973542) (lf 11476885643)) (node (lf 92487031301390908245950482) (lf 138548935098396) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 61028331806791) (lf 860290892048072712) (lf 61028331806791) (lf 61028331806791)) (node (lf 2023667) (lf 1099008064269221996) (lf 2023667) (lf 2023667))) (node (node (lf 10182836931262867980292) (lf 900827139535339566) (lf 7969885253729721565240) (lf 10182836931262867980292)) (node (lf 101717107859607) (lf 819754091852234796) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272279) (lf 891817740586237988) (lf 15101272279) (lf 15101272279)) (node (lf 9445872513900345131196) (lf 846751502105542664) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121508719730837) (lf 79169132527632) (lf 121508719730837) (lf 121508719730837)) (node (lf 95509714830349899919687724) (lf 123157382430772) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 942183) (lf 882810542271004722) (lf 942183) (lf 942183)) (node (lf 3490073) (lf 9002839851673342902292) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221568645) (lf 3342673) (lf 8707773020082839044132) (lf 13221568645)) (node (lf 1333096278779002888) (lf 1080976068271767576) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 14564270277) (lf 15034073166) (lf 14564270277) (lf 14564270277)) (node (lf 16040911055) (lf 1062972120894373958) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301985295) (lf 100066497314840) (lf 8117414162626811232298) (lf 5301985295)) (node (lf 64325255864371) (lf 11677319208) (lf 64325255864371) (lf 64325255864371)) (node (lf 62127843434569) (lf 1062954524547579912) (lf 62127843434569) (lf 62127843434569)) (node (lf 17248985305) (lf 7305649318299359805448) (lf 17248985305) (lf 17248985305))) (node (node (lf 12282159239) (lf 1135009371618508858) (lf 7969876248729490063420) (lf 12282159239)) (node (lf 35737953558553) (lf 102258876825644) (lf 35737953558553) (lf 35737953558553)) (node (lf 8191345281055680184474) (lf 1098968476817285156) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105535) (lf 909801896888844296) (lf 2105535) (lf 2105535))) (node (node (lf 1826977) (lf 1008916277358034960) (lf 1826977) (lf 1826977)) (node (lf 516143) (lf 900819985864589366) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 1099000916571226162) (lf 7852564549) (lf 7852564549)) (node (lf 3424553) (lf 972858889278717972) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 7969759143044550311974) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 819740897712635932) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058124478226456770) (lf 138554572243056) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2105585) (lf 115461539381328) (lf 2105585) (lf 2105585))) (node (node (lf 1225023081257508878) (lf 89620667170844) (lf 828760193340211250) (lf 1225023081257508878)) (node (lf 64324987297813) (lf 900822184887795752) (lf 64324987297813) (lf 64324987297813)) (node (lf 12470512451469747699730) (lf 882810540257738772) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980599019) (lf 9002758780282980319240) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054252200188107210772) (lf 123159128072270) (lf 8707854098070271393852) (lf 84628054252200188107210772)) (node (lf 138001394393267) (lf 123158993141804) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733389981) (lf 1004418176765280294) (lf 121510733389981) (lf 121510733389981)) (node (lf 17249050865) (lf 6567779561946705330196) (lf 17249050865) (lf 17249050865))) (node (node (lf 4362346513) (lf 123155771523096) (lf 4362346513) (lf 4362346513)) (node (lf 1663171) (lf 9298077849736501100602) (lf 1663171) (lf 1663171)) (node (lf 1892553) (lf 1062972119954849848) (lf 1892553) (lf 1892553)) (node (lf 3227955) (lf 8707610890496253411364) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 155655) (lf 3547567) (lf 7969822192339821985828) (lf 155655)) (node (lf 88255274414891845003001860) (lf 819754091852234776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127007486189767) (lf 138553498501184) (lf 127007486189767) (lf 127007486189767)) (node (lf 68727060930605) (lf 1004411581708681284) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 109960827576452) (lf 3342709) (lf 7453367402570055188518) (lf 109960827576452)) (node (lf 1425552) (lf 10469507100) (lf 1425552) (lf 1425552)) (node (lf 13758980293) (lf 860268901815189512) (lf 13758980293) (lf 13758980293)) (node (lf 1675407238955417700) (lf 1099000918718709842) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 14161191059) (lf 138549404860456) (lf 846777890384609336) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 1835048) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 860278799299035172) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067245757) (lf 7231952413996934955016) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10478164998020038606868) (lf 123154966183952) (lf 972888576092667978) (lf 10478164998020038606868)) (node (lf 68723570860077) (lf 119858445107246) (lf 68723570860077) (lf 68723570860077)) (node (lf 141302345474265) (lf 1004418177033715754) (lf 141302345474265) (lf 141302345474265)) (node (lf 3408145) (lf 6936777493816350752788) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1597587) (lf 3244363) (lf 8117450188125295378468) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 117653516058648) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 1008919579919499340) (lf 48933166964745) (lf 48933166964745)) (node (lf 138554371817676) (lf 1062972120760156228) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 13758603403) (lf 107212047581200) (lf 9002812842170206535722) (lf 13758603403)) (node (lf 133602945179827) (lf 100059182366760) (lf 133602945179827) (lf 133602945179827)) (node (lf 100949364644900102929432590) (lf 1004410478170505224) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880279) (lf 6272559592575707807752) (lf 16577880279) (lf 16577880279))) (node (node (lf 810733704834072708) (lf 837769597188259894) (lf 972878680488017976) (lf 810733704834072708)) (node (lf 135801968418967) (lf 918833285130780716) (lf 135801968418967) (lf 135801968418967)) (node (lf 1794139) (lf 105014366961700) (lf 1794139) (lf 1794139)) (node (lf 9445872510601273245884) (lf 8707709954294892953608) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 270351) (lf 1134986279256424464) (lf 270351) (lf 270351)) (node (lf 139100906021021) (lf 1008916279773954100) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990887) (lf 1004413779524010034) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 846758099175309332) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074183301) (lf 3277139) (lf 1062939679261327396) (lf 11074183301)) (node (lf 32438613270539) (lf 123159127375896) (lf 32438613270539) (lf 32438613270539)) (node (lf 972888033719779464) (lf 1008926177123582030) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1974385) (lf 111057050402890) (lf 1974385) (lf 1974385))) (node (node (lf 13892722831) (lf 113262784528408) (lf 7969876238833885413418) (lf 13892722831)) (node (lf 29140480991253) (lf 900818886352863272) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535388905489) (lf 860277698713649172) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443449529) (lf 7969732104954111623176) (lf 16443449529) (lf 16443449529))) (node (node (lf 13745439023113) (lf 15033983040) (lf 891816085681651772) (lf 13745439023113)) (node (lf 31339638497305) (lf 1135009369000722476) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810525) (lf 1004400584578973734) (lf 1810525) (lf 1810525)) (node (lf 2056383) (lf 972852292208951304) (lf 2056383) (lf 2056383))) (node (node (lf 1826971) (lf 1008918476381323280) (lf 1826971) (lf 1826971)) (node (lf 35738222010401) (lf 109963377180726) (lf 35738222010401) (lf 35738222010401)) (node (lf 6912794663) (lf 1004411580903374904) (lf 6912794663) (lf 6912794663)) (node (lf 3260715) (lf 8707836061681529323540) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 801731998506172454) (lf 13356032135)) (node (lf 59927477723173) (lf 10469343260) (lf 59927477723173) (lf 59927477723173)) (node (lf 8634058124478159274122) (lf 105012488036360) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 118753631862864) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956873) (lf 1134996726765027356) (lf 8707709977384637136946) (lf 9731956873)) (node (lf 103915996995733) (lf 15032909864) (lf 103915996995733) (lf 103915996995733)) (node (lf 1089990970954113218) (lf 1004413777510744084) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315707) (lf 7231889363602151653384) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959660571) (lf 1835171) (lf 9002902928456405270596) (lf 3959660571)) (node (lf 138001260109995) (lf 14362001452) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218653) (lf 1004423674323501094) (lf 139103322218653) (lf 139103322218653)) (node (lf 17248952545) (lf 738671708118220820) (lf 17248952545) (lf 17248952545))) (node (node (lf 123156108116112) (lf 4295295000) (lf 123156108116112) (lf 123156108116112)) (node (lf 11953832472922519257092) (lf 1080987068354396218) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315742795) (lf 882810542942093372) (lf 7315742795) (lf 7315742795)) (node (lf 3408183) (lf 7231889378995314442276) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 7231970443788607258660) (lf 1138821)) (node (lf 98967120789636) (lf 963869282075574296) (lf 98967120789636) (lf 98967120789636)) (node (lf 118211393151111) (lf 113263120072776) (lf 118211393151111) (lf 118211393151111)) (node (lf 110016824881924623630630956) (lf 107758515519556) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 2885902347) (lf 3219847) (lf 9002893904764476096550) (lf 2885902347)) (node (lf 16107552912) (lf 9298059818845317169180) (lf 16107552912) (lf 16107552912)) (node (lf 130306960629957) (lf 860278797419986952) (lf 130306960629957) (lf 130306960629957)) (node (lf 13724936101522781798452) (lf 1098997069152944216) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14161240211) (lf 109964249595948) (lf 9002857885863061717048) (lf 14161240211)) (node (lf 1499191) (lf 131956428636200) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 860285396368900132) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224653533) (lf 7748461248061741924360) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12684861595) (lf 9297861653864642740240) (lf 972892974139195472) (lf 12684861595)) (node (lf 68723839311925) (lf 100067638165556) (lf 68723839311925) (lf 68723839311925)) (node (lf 9445746397716005191840) (lf 1062954526829281322) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178773) (lf 7231952420594004721684) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 7748524313849688014884) (lf 2483101701)) (node (lf 1035927981061849222) (lf 13422362648) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852041) (lf 131955086458956) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584210991) (lf 1004413780866187334) (lf 7584210991) (lf 7584210991))) (node (node (lf 13758603397) (lf 10939924496) (lf 828755795293700138) (lf 13758603397)) (node (lf 8929061901273753084066) (lf 113254932512808) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1071978770998051014) (lf 122604673957896) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577650871) (lf 666607517010395144) (lf 16577650871) (lf 16577650871))) (node (node (lf 810733704834072708) (lf 123157517459510) (lf 8117540271112959230008) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 123157382332460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357895706) (lf 1004418176631062564) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056863) (lf 882780299124572168) (lf 1056863) (lf 1056863))) (node (node (lf 778267) (lf 1008905282241593360) (lf 778267) (lf 778267)) (node (lf 1135011022429913244) (lf 1008919578308886580) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1925315) (lf 1004418177570586674) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 8707709960891962720276) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 8707854084876131860516) (lf 2617319431)) (node (lf 90068884532267570048622626) (lf 16107044888) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 99739700883462732043010058) (lf 119861129461846) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657386792662171728) (lf 1004421477716131914) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 13892706439) (lf 117660831105048) (lf 8707755008982864412714) (lf 13892706439)) (node (lf 33538930286613) (lf 123157382332456) (lf 33538930286613) (lf 33538930286613)) (node (lf 12396576851988690042896) (lf 860280997248581652) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1777849) (lf 6272640657369000624136) (lf 1777849) (lf 1777849))) (node (node (lf 18143619751945) (lf 13423370312) (lf 8117477222917199183932) (lf 18143619751945)) (node (lf 12416630964) (lf 15032909868) (lf 12416630964) (lf 12416630964)) (node (lf 68725718491165) (lf 1004406082137194534) (lf 68725718491165) (lf 68725718491165)) (node (lf 1958111) (lf 8117513223126915891208) (lf 1958111) (lf 1958111))) (node (node (lf 1564815) (lf 119856431841296) (lf 1564815) (lf 1564815)) (node (lf 11806492703664705601568) (lf 900822184887844922) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892519) (lf 122607895183416) (lf 1892519) (lf 1892519)) (node (lf 3457325) (lf 6272640672762163413028) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40133852274697) (lf 3309933) (lf 7453313359374526644262) (lf 40133852274697)) (node (lf 1433647) (lf 1008901984511967260) (lf 1433647) (lf 1433647)) (node (lf 59928820162635) (lf 105014769737770) (lf 59928820162635) (lf 59928820162635)) (node (lf 7718199347) (lf 129755190755408) (lf 7718199347) (lf 7718199347))) (node (node (lf 10805715081) (lf 10939269160) (lf 9002893911361545863218) (lf 10805715081)) (node (lf 103916265447589) (lf 927851479636181032) (lf 103916265447589) (lf 103916265447589)) (node (lf 8929206034056095482002) (lf 945860935041040404) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298289549712696230074) (lf 7969759126551875895304) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361555) (lf 123159665205334) (lf 972885277557784644) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 123159664312364) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135030266232520860) (lf 1099000915765919782) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3285391) (lf 6789149498030877360148) (lf 3285391) (lf 3285391))) (node (node (lf 352291) (lf 117653515862040) (lf 352291) (lf 352291)) (node (lf 112163609419970) (lf 1135017065582231616) (lf 112163609419970) (lf 112163609419970)) (node (lf 16846266603) (lf 105015977574460) (lf 16846266603) (lf 16846266603)) (node (lf 3391803) (lf 8707628904894762926116) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 7969840206738331500580) (lf 1138823)) (node (lf 56628003282983) (lf 100059853537304) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486466154191170060422) (lf 15034024008) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 110016824881924623227781164) (lf 1004418178778546244) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1269899) (lf 3359103) (lf 8707773021182350671910) (lf 1269899)) (node (lf 32439284424723) (lf 1008919576698273820) (lf 32439284424723) (lf 32439284424723)) (node (lf 1062970472097464516) (lf 1004400582565707784) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16980549813) (lf 1062972122370768988) (lf 16980549813) (lf 16980549813))) (node (node (lf 29139004497941) (lf 119857706909740) (lf 7969876246530466807864) (lf 29139004497941)) (node (lf 93696104730989123407757334) (lf 837765192095219756) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 189121973370952) (lf 860290893927120932) (lf 189121973370952) (lf 189121973370952)) (node (lf 139104664527037) (lf 9002839845076273135624) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12684894365) (lf 9664004112) (lf 1098999263142838352) (lf 12684894365)) (node (lf 33538661785629) (lf 9297996781644673400884) (lf 33538661785629) (lf 33538661785629)) (node (lf 876645) (lf 860288695843356722) (lf 876645) (lf 876645)) (node (lf 3326229) (lf 7748461254658811691028) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630814725) (lf 3211601) (lf 909817290051633188) (lf 4630814725)) (node (lf 31338833174537) (lf 1135017065582231576) (lf 31338833174537) (lf 31338833174537)) (node (lf 110514274869385) (lf 1080987069562355788) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194319) (lf 1004418178912763974) (lf 16175194319) (lf 16175194319))) (node (node (lf 112160656195722) (lf 1134996725959720976) (lf 7305757423382114566186) (lf 112160656195722)) (node (lf 1482805) (lf 131948911886376) (lf 1482805) (lf 1482805)) (node (lf 8781650092016033906830) (lf 972882532000006152) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023641) (lf 6272631650169745866760) (lf 2023641) (lf 2023641))) (node (node (lf 5838675991) (lf 927843788759089210) (lf 9003074058645175894072) (lf 5838675991)) (node (lf 35737953558581) (lf 100059853537324) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510733373595) (lf 1004423674189283364) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105595) (lf 891787498379329544) (lf 2105595) (lf 2105595))) (node (node (lf 1319067) (lf 123154966511632) (lf 1319067) (lf 1319067)) (node (lf 1564735) (lf 1008926175378751540) (lf 1564735) (lf 1564735)) (node (lf 1089999768120737954) (lf 1004423675128807474) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3326245) (lf 9002893894868871446548) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 7231889380094826070054) (lf 9597689991)) (node (lf 837765199679471754) (lf 138553498501144) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120410416455883) (lf 15034171482) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194349) (lf 1062972121162809418) (lf 16175194349) (lf 16175194349))) (node (node (lf 44532435656713) (lf 89620666974236) (lf 1098971775352045610) (lf 44532435656713)) (node (lf 64325255864341) (lf 918834384642424872) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728595) (lf 860288693830090772) (lf 1728595) (lf 1728595)) (node (lf 8389615707) (lf 7453232278088559411208) (lf 8389615707) (lf 8389615707))) (node (node (lf 48932092846101) (lf 13691543628) (lf 1062952873400860732) (lf 48932092846101)) (node (lf 94905178124558541550665754) (lf 981894675969933356) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977997) (lf 909832139229970470) (lf 123709890977997) (lf 123709890977997)) (node (lf 8658067569) (lf 8707854069482969071624) (lf 8658067569) (lf 8658067569))) (node (node (lf 2214830097) (lf 1080987065535823888) (lf 2214830097) (lf 2214830097)) (node (lf 614467) (lf 1135009369000771642) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 1004421476508172344) (lf 16577781927) (lf 16577781927)) (node (lf 3457327) (lf 7231871364596804927524) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79791760533807327459983364) (lf 3457393) (lf 8117396146029278461990) (lf 79791760533807327459983364)) (node (lf 11745452199) (lf 837755296893321244) (lf 11745452199) (lf 11745452199)) (node (lf 51132727140421) (lf 122608700391487) (lf 51132727140421) (lf 51132727140421)) (node (lf 16443662515) (lf 134155384815696) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422724115) (lf 113260637044776) (lf 1098976173398556722) (lf 3422724115)) (node (lf 134702591025317) (lf 13690830888) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 990896931314827284) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329366077) (lf 6789203534629336137736) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111115) (lf 131956429054064) (lf 8117540277710028996676) (lf 14698111115)) (node (lf 1548349) (lf 6715425586424339398702) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 860290894329774122) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 8707610881700160389140) (lf 3350935) (lf 3350935))) (node (node (lf 1400995) (lf 98959536521240) (lf 1400995) (lf 1400995)) (node (lf 112163408068740) (lf 123159127375936) (lf 112163408068740) (lf 112163408068740)) (node (lf 16040943787) (lf 972882535489667132) (lf 16040943787) (lf 16040943787)) (node (lf 3277117) (lf 7969795170742057713700) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 155653) (lf 3473729) (lf 7453313358275015016484) (lf 155653)) (node (lf 88253503491431971867082756) (lf 360472) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 16912449600) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 1098981670956818492) (lf 1941613) (lf 1941613))) (node (node (lf 900799099506311300) (lf 3228021) (lf 7969840207837843128358) (lf 900799099506311300)) (node (lf 131403384971407) (lf 9297996768450533867548) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124504285601153092) (lf 120959097626716) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16309182643) (lf 1062972121699680338) (lf 16309182643) (lf 16309182643))) (node (node (lf 10134659219) (lf 119857706909736) (lf 7231970454783723536440) (lf 10134659219)) (node (lf 134702322458773) (lf 123159127375912) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 1098983322371915796) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792889672121417788) (lf 8707664918298619166728) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10478020867438799962132) (lf 810727101253746704) (lf 1062958370958999622) (lf 10478020867438799962132)) (node (lf 33539064504365) (lf 102266258800686) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827035) (lf 1004413778987139114) (lf 1827035) (lf 1827035)) (node (lf 3326217) (lf 7969759133148945661972) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3424585) (lf 882795692287361060) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 109955995140120) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 40136939708425) (lf 1080987069293920328) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135039063399416012) (lf 1004423676336767044) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 13624500363) (lf 100066497421366) (lf 9002983976757023670310) (lf 13624500363)) (node (lf 92487031319405306755432466) (lf 1080987066341130268) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535523106831) (lf 1004406080123928584) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023655) (lf 1099008059235991647) (lf 2023655) (lf 2023655))) (node (node (lf 10182836931263069331460) (lf 11678277678) (lf 8707755016679445807160) (lf 10182836931263069331460)) (node (lf 135802102669479) (lf 837768490630152236) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384969) (lf 1004411579561197604) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345000124) (lf 7748479262460251439112) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14832607389) (lf 900799095143497744) (lf 14832607389) (lf 14832607389)) (node (lf 95509714816837451367415836) (lf 1135006070465888308) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 942187) (lf 1004410480989077554) (lf 942187) (lf 942187)) (node (lf 3375389) (lf 7231970434992514236436) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1220741) (lf 3162451) (lf 9002920925262728740900) (lf 1220741)) (node (lf 1400875) (lf 1135019264605519896) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 138552290541646) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911023) (lf 1098987168514957382) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 102265520603160) (lf 8707709972986590625834) (lf 9731956875)) (node (lf 33538661834789) (lf 819754091852234792) (lf 33538661834789) (lf 33538661834789)) (node (lf 44535523123217) (lf 1098983321566609416) (lf 44535523123217) (lf 44535523123217)) (node (lf 17248985273) (lf 7453223270889304653832) (lf 17248985273) (lf 17248985273))) (node (node (lf 14429642887) (lf 113260637044800) (lf 8117450201319434911804) (lf 14429642887)) (node (lf 31339772715033) (lf 918836583665713196) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956933029675162) (lf 1099000915631702052) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056439) (lf 8707773004689676255240) (lf 2056439) (lf 2056439))) (node (node (lf 1269911) (lf 9298059812248247402512) (lf 1269911) (lf 1269911)) (node (lf 1564859) (lf 918834384642506806) (lf 1564859) (lf 1564859)) (node (lf 7852564517) (lf 1004406083345154104) (lf 7852564517) (lf 7852564517)) (node (lf 3506473) (lf 1062930883168305172) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 8707628905994274553894) (lf 13355835527)) (node (lf 33538124898341) (lf 85766202294300) (lf 33538124898341) (lf 33538124898341)) (node (lf 8043708269824413548682) (lf 1008926177660452950) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1990771) (lf 115455096930384) (lf 1990771) (lf 1990771))) (node (node (lf 10035389081661512728584) (lf 927831143905607708) (lf 7969822200036403380274) (lf 10035389081661512728584)) (node (lf 103916265447603) (lf 109955995140136) (lf 103916265447603) (lf 103916265447603)) (node (lf 12470512453668770955282) (lf 1004410478975811604) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980599003) (lf 6567806576947399835656) (lf 16980599003) (lf 16980599003))) (node (node (lf 84628054252200188107210760) (lf 14362632278) (lf 891820483728162884) (lf 84628054252200188107210760)) (node (lf 138001394393259) (lf 1135019264605519916) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766813) (lf 972882534013272102) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050849) (lf 6789140490831622602772) (lf 17249050849) (lf 17249050849))) (node (node (lf 10805813393) (lf 2953117720) (lf 10805813393) (lf 10805813393)) (node (lf 1728707) (lf 119859250413626) (lf 1728707) (lf 1728707)) (node (lf 1974473) (lf 1098983324787834936) (lf 1974473) (lf 1974473)) (node (lf 3277107) (lf 9002758795676143108132) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 155659) (lf 3178821) (lf 8117396144929766834212) (lf 155659)) (node (lf 88255274414894044026257412) (lf 98960341893144) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 113812943986823) (lf 7600977402648716738632) (lf 113812943986823) (lf 113812943986823)) (node (lf 62129722466349) (lf 909834883244310596) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1138699) (lf 3252619) (lf 882796791798988838) (lf 1138699)) (node (lf 1966254) (lf 123155771818012) (lf 1966254) (lf 1966254)) (node (lf 130306960629963) (lf 1004384089891045384) (lf 130306960629963) (lf 130306960629963)) (node (lf 13724936101522781798452) (lf 990910678095855704) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12013723795) (lf 102265520603180) (lf 7969840217733447778360) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 16107044904) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 1004393987374891044) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067180221) (lf 7305739390291907379208) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10478164998020239958036) (lf 6862891436130552741904) (lf 990902974870585418) (lf 10478164998020239958036)) (node (lf 68723570860061) (lf 15033810990) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890961569) (lf 972882534281707562) (lf 123709890961569) (lf 123709890961569)) (node (lf 3457297) (lf 801722102901522452) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3260747) (lf 8707745998485074772004) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 15032909848) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852101) (lf 117661435084876) (lf 48933703852101) (lf 48933703852101)) (node (lf 138554573168844) (lf 1098986074036666436) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 10537279621) (lf 107212047712272) (lf 6936804527508742930474) (lf 10537279621)) (node (lf 102816619585683) (lf 102258474057768) (lf 102816619585683) (lf 102816619585683)) (node (lf 100949364644899552838074382) (lf 891787499385962504) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880247) (lf 6789068426640514777096) (lf 16577880247) (lf 16577880247))) (node (node (lf 85771907383428) (lf 100066497396790) (lf 990893079265935416) (lf 85771907383428)) (node (lf 135801968320663) (lf 927840484519739436) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398278219) (lf 90166329475108) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056891) (lf 9002857859474782650376) (lf 1056891) (lf 1056891))) (node (node (lf 778273) (lf 6715425569931664982032) (lf 778273) (lf 778273)) (node (lf 139100905971869) (lf 9298059832039456702516) (lf 139100905971869) (lf 139100905971869)) (node (lf 1892547) (lf 105015306485810) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 7748479269057321205780) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221666949) (lf 3293523) (lf 1098968476817162276) (lf 13221666949)) (node (lf 58827831877675) (lf 14362001432) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 8855419053356566134862) (lf 1663051) (lf 1663051)) (node (lf 62129856946257) (lf 122609103142986) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11745222795) (lf 1335320) (lf 8707746001783609655338) (lf 11745222795)) (node (lf 64324987412517) (lf 927840484519739432) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843418129) (lf 1004392886789505044) (lf 62127843418129) (lf 62127843418129)) (node (lf 2105561) (lf 8117306057544056471560) (lf 2105561) (lf 2105561))) (node (node (lf 31337759301653) (lf 131952334995520) (lf 7969885255928744820796) (lf 31337759301653)) (node (lf 35737953443865) (lf 109955995140140) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718605901) (lf 860288695038050342) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023663) (lf 990866690986868744) (lf 2023663) (lf 2023663))) (node (node (lf 1237135) (lf 8043708236831480463376) (lf 1237135) (lf 1237135)) (node (lf 11806208975238779568160) (lf 117659958689846) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1958119) (lf 909832140437930040) (lf 1958119) (lf 1958119)) (node (lf 3309867) (lf 9002983966861419020308) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3178861) (lf 9002812839971183280166) (lf 1122313)) (node (lf 11068532865973856059428) (lf 963856087935975452) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1679437) (lf 122605479125012) (lf 1679437) (lf 1679437)) (node (lf 7852679219) (lf 122610042732624) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805715081) (lf 10939105320) (lf 9002857882564526833714) (lf 10805715081)) (node (lf 134702859460787) (lf 131948912050216) (lf 134702859460787) (lf 134702859460787)) (node (lf 981902380672499858) (lf 105013293219860) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846250203) (lf 7305676339897124077576) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107144219) (lf 1835203) (lf 909834882237677636) (lf 6107144219)) (node (lf 138001260109979) (lf 14630469676) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103053652125) (lf 1062954526560845862) (lf 139103053652125) (lf 139103053652125)) (node (lf 3162371) (lf 7969732111551181389844) (lf 3162371) (lf 3162371))) (node (node (lf 1335331) (lf 109955994943512) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 1135030263882940474) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742763) (lf 1004410481660166204) (lf 7315742763) (lf 7315742763)) (node (lf 3424567) (lf 765702101975515172) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 7305757420083579682852) (lf 1204357)) (node (lf 98967120789636) (lf 123157382332440) (lf 98967120789636) (lf 98967120789636)) (node (lf 8486466157489772093634) (lf 1008919579651063880) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 110016382146554406048989228) (lf 122608700489796) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5033517067) (lf 3375485) (lf 891803991053746214) (lf 5033517067)) (node (lf 1966224) (lf 112160655638556) (lf 1966224) (lf 1966224)) (node (lf 14832738501) (lf 1004393985495842824) (lf 14832738501) (lf 14832738501)) (node (lf 1675407238955302964) (lf 1098997064119607384) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 14161436819) (lf 113262784528428) (lf 7305793459875714990136) (lf 14161436819)) (node (lf 31339772796967) (lf 138553498501160) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 1004400584444756004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224653501) (lf 7969822176946659196936) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14832345243) (lf 79167790317584) (lf 990910671452045392) (lf 14832345243)) (node (lf 35738221912093) (lf 7896026217641687826484) (lf 35738221912093) (lf 35738221912093)) (node (lf 1153045214564941984) (lf 1098983323848310826) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195157) (lf 7305739396888977145876) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 7969885242734605287460) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 963880277192015896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101460473106039095304) (lf 138552156323916) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7449731119) (lf 108858027147334) (lf 7449731119) (lf 7449731119))) (node (node (lf 85771571773572) (lf 13087408144) (lf 7969822195638356869162) (lf 85771571773572)) (node (lf 8929043885775664726162) (lf 360488) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 999912930287337614) (lf 945860934235734024) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2023669) (lf 8707529810309797806088) (lf 2023669) (lf 2023669))) (node (node (lf 98966516703364) (lf 1135007172595253302) (lf 8707836081472738623544) (lf 98966516703364)) (node (lf 9076653869361651826838) (lf 1080962874132037676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439179) (lf 972882533879054372) (lf 121510733439179) (lf 121510733439179)) (node (lf 974959) (lf 7969876220142187741192) (lf 974959) (lf 974959))) (node (node (lf 188431) (lf 100065222246416) (lf 188431) (lf 188431)) (node (lf 138551150198940) (lf 117659824472116) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925283) (lf 972882534818578482) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 9002857866071852417044) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3178841) (lf 9003074047650059616292) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 16912449560) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 15034138710) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13577380161132323242064) (lf 1004423676739420234) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13892968591) (lf 119857706909720) (lf 8707773023381373927466) (lf 13892968591)) (node (lf 64325524332597) (lf 837769590141796392) (lf 64325524332597) (lf 64325524332597)) (node (lf 101553901283135817486237712) (lf 1004396185324437524) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1153056760913395896) (lf 6936723444023752441864) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 31338296188949) (lf 963880284506996808) (lf 8707773033276978577468) (lf 31338296188949)) (node (lf 1531963) (lf 131948912050220) (lf 1531963) (lf 1531963)) (node (lf 1567320846287716428) (lf 882810541465698342) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 1958079) (lf 8707809033486695284744) (lf 1958079) (lf 1958079))) (node (node (lf 1826959) (lf 15033565200) (lf 1826959) (lf 1826959)) (node (lf 11806492703664705568800) (lf 918836583665762362) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911047) (lf 945860937456959544) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 6567788577942053109796) (lf 3359023) (lf 3359023)))) (node (node (node (lf 40134926016521) (lf 3285391) (lf 828753596270444582) (lf 40134926016521)) (node (lf 25841409253391) (lf 810733699129049116) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132458688581) (lf 105015306608690) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577896691) (lf 129749620613200) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 109962102112296) (lf 9002902918560800620594) (lf 1204243)) (node (lf 103916265447573) (lf 13422362664) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 1004418175557320724) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 8117333079141820743688) (lf 2072701) (lf 2072701))) (node (node (lf 10537361547) (lf 123159933378650) (lf 990899676335702084) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 1135024762163740716) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298167940976811278492) (lf 860285396771553322) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3293443) (lf 6936723450620822208532) (lf 3293443) (lf 3293443))) (node (node (lf 417827) (lf 15032713240) (lf 417827) (lf 417827)) (node (lf 918844288368394372) (lf 13690830912) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906726091) (lf 103360469008444) (lf 15906726091) (lf 15906726091)) (node (lf 3473723) (lf 6789203550022498926628) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 8707709969688055742500) (lf 1204359)) (node (lf 30239321546759) (lf 900819985864507416) (lf 30239321546759) (lf 30239321546759)) (node (lf 8486466157489704943750) (lf 131954818023496) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091627) (lf 972885284470063172) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1400971) (lf 3383707) (lf 972868784883367974) (lf 1400971)) (node (lf 63225878470707) (lf 117658213859356) (lf 63225878470707) (lf 63225878470707)) (node (lf 1695823) (lf 860288693024784392) (lf 1695823) (lf 1695823)) (node (lf 138554908754100) (lf 1098999268176199772) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 83417800140907063963435012) (lf 15033720876) (lf 8117450199120411656248) (lf 83417800140907063963435012)) (node (lf 101717107957927) (lf 900815587817930796) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549287205854838808) (lf 1004406082002976804) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 139104664395965) (lf 7231970428395444469768) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14832378013) (lf 123154966315024) (lf 1099008059235991632) (lf 14832378013)) (node (lf 68723570810925) (lf 900818886352961588) (lf 68723570810925) (lf 68723570810925)) (node (lf 942181) (lf 1004403883919212594) (lf 942181) (lf 942181)) (node (lf 3375385) (lf 7969822183543728963604) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1122437) (lf 3244369) (lf 7748542328248197529636) (lf 1122437)) (node (lf 31338833158153) (lf 927853678659469336) (lf 31338833158153) (lf 31338833158153)) (node (lf 14564270279) (lf 1135030265090900044) (lf 14564270279) (lf 14564270279)) (node (lf 16175194287) (lf 972886377539240006) (lf 16175194287) (lf 16175194287))) (node (node (lf 112160656146564) (lf 89620666875928) (lf 7453331375972059414570) (lf 112160656146564)) (node (lf 33538930286643) (lf 138546786959400) (lf 33538930286643) (lf 33538930286643)) (node (lf 44535523156041) (lf 972852292678778888) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023609) (lf 6789140484234552836104) (lf 2023609) (lf 2023609))) (node (node (lf 5838921751) (lf 12483584058) (lf 7305793462074738245692) (lf 5838921751)) (node (lf 31339772813353) (lf 12214255660) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003407855819) (lf 1062954526426628132) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105591) (lf 7969885227341442498568) (lf 2105591) (lf 2105591))) (node (node (lf 1319063) (lf 1134986279256588304) (lf 1319063) (lf 1319063)) (node (lf 532543) (lf 1080987067951743028) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 1062954527366152242) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 891794095449096212) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3490139) (lf 7305676356389798494246) (lf 10134560903)) (node (lf 1053944579064422562) (lf 1135039055815114776) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 129206509478091) (lf 131956025983066) (lf 129206509478091) (lf 129206509478091)) (node (lf 1974511) (lf 1098989372571549770) (lf 1974511) (lf 1974511))) (node (node (lf 1224996691971784712) (lf 89620667007004) (lf 8707836073776157229098) (lf 1224996691971784712)) (node (lf 33538661720085) (lf 12214255656) (lf 33538661720085) (lf 33538661720085)) (node (lf 63228026183699) (lf 1004403881905946644) (lf 63228026183699) (lf 63228026183699)) (node (lf 8389615675) (lf 747672310303211528) (lf 8389615675) (lf 8389615675))) (node (node (lf 31338296188937) (lf 13691805772) (lf 1098981670956695612) (lf 31338296188937)) (node (lf 94905178124558541550600218) (lf 123158724673580) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218715) (lf 1004413778718703654) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067521) (lf 9003001974662858768392) (lf 8658067521) (lf 8658067521))) (node (node (lf 4362346525) (lf 1135030261064368144) (lf 4362346525) (lf 4362346525)) (node (lf 680003) (lf 7527172404258653405242) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 990896933730746424) (lf 15503777959) (lf 15503777959)) (node (lf 3506479) (lf 7305658340891777351716) (lf 3506479) (lf 3506479)))) (node (node (node (lf 79791760605864921497911300) (lf 3482023) (lf 8707691956389057855526) (lf 79791760605864921497911300)) (node (lf 11745452175) (lf 7379535384781250838556) (lf 11745452175) (lf 11745452175)) (node (lf 59928820162629) (lf 107764958093380) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577880275) (lf 972892981051457618) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570207763) (lf 113262784528424) (lf 9002956961756329164850) (lf 5570207763)) (node (lf 134702591025301) (lf 123158993141800) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215052822) (lf 1004423673115541524) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329235005) (lf 6936777487219280986120) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698373275) (lf 131956429316208) (lf 8707836088069808390212) (lf 14698373275)) (node (lf 35738222026805) (lf 6862999539014284247086) (lf 35738222026805) (lf 35738222026805)) (node (lf 778331) (lf 882810541734133802) (lf 778331) (lf 778331)) (node (lf 3178761) (lf 9002758786880050085908) (lf 3178761) (lf 3178761))) (node (node (lf 1466531) (lf 100059182366744) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 14362001472) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 1004421476776607804) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 9002812838871671652388) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3506497) (lf 828752496758816804) (lf 286725)) (node (lf 88255274414894044227608610) (lf 15032746008) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 98531217821732469624815622) (lf 123159932780608) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68726792478765) (lf 1099000917242314812) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 109960357789828) (lf 3277173) (lf 8707709970787567370278) (lf 109960357789828)) (node (lf 8781505959233624260750) (lf 900805692213428252) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793849541) (lf 129755190755423) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224480056519836713138) (lf 1098993770618060882) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403094675) (lf 15033720872) (lf 7305757431078695960632) (lf 10403094675)) (node (lf 6936804533563976614036) (lf 14362001448) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164807) (lf 1098959680724262932) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792886373586534460) (lf 9002812823478508863496) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663781805736280084) (lf 918813493921251344) (lf 8707836089169320017990) (lf 85837127663781805736280084)) (node (lf 68723570860085) (lf 11677466670) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827031) (lf 105014769614890) (lf 1827031) (lf 1827031)) (node (lf 3457291) (lf 9002776801278559600660) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1597579) (lf 3162443) (lf 7748515306650433257508) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 112155286831128) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852103) (lf 1135030264822464584) (lf 48933703852103) (lf 48933703852103)) (node (lf 138554573168874) (lf 1062957277017636932) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 10537279627) (lf 102265520676922) (lf 6936777505910978658346) (lf 10537279627)) (node (lf 102816619602099) (lf 1135030261869674524) (lf 102816619602099) (lf 102816619602099)) (node (lf 100949364644900102929465414) (lf 882810539452432392) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023639) (lf 1099008066416705644) (lf 2023639) (lf 2023639))) (node (node (lf 99516339626131) (lf 11677491246) (lf 909828285167910968) (lf 99516339626131)) (node (lf 100617327796375) (lf 98960341893164) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272265) (lf 909832139095752740) (lf 15101272265) (lf 15101272265)) (node (lf 9445872513899808129212) (lf 7969840191345168711688) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8117414157133615939732) (lf 9664036880) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399665309) (lf 7527172400960118521908) (lf 103916399665309) (lf 103916399665309)) (node (lf 106994141370981130044981282) (lf 1004411580500721714) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 7305757411287486660628) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1351813) (lf 3195219) (lf 945846087204864036) (lf 1351813)) (node (lf 32438747504683) (lf 13825064984) (lf 32438747504683) (lf 32438747504683)) (node (lf 13490495625) (lf 8043744299713359953998) (lf 13490495625) (lf 13490495625)) (node (lf 16040714415) (lf 1099000917913403462) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956871) (lf 10939269144) (lf 7305793452179133595690) (lf 9731956871)) (node (lf 33538661834773) (lf 837768490630152232) (lf 33538661834773) (lf 33538661834773)) (node (lf 62127843434513) (lf 1098953083654496264) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007257) (lf 738665111048454152) (lf 2007257) (lf 2007257))) (node (node (lf 14429905047) (lf 1597504) (lf 8707746011679214305340) (lf 14429905047)) (node (lf 35737953542185) (lf 12482723884) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956933029609626) (lf 860280998456541222) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056431) (lf 9002920909869565952008) (lf 2056431) (lf 2056431))) (node (node (lf 1269903) (lf 7600977371862391160848) (lf 1269903) (lf 1269903)) (node (lf 1564855) (lf 12214337590) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 882810542673657912) (lf 6778560549) (lf 6778560549)) (node (lf 3162411) (lf 1098959680724140052) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 6789203551122010554406) (lf 11208417415)) (node (lf 59926403964965) (lf 900805692213264412) (lf 59926403964965) (lf 59926403964965)) (node (lf 8634004080183119200394) (lf 1080987070233444438) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986913395) (lf 122609640030288) (lf 7986913395) (lf 7986913395))) (node (node (lf 1225023081257508872) (lf 123156242333724) (lf 8707691962986127622194) (lf 1225023081257508872)) (node (lf 101716973740181) (lf 112155286831144) (lf 101716973740181) (lf 101716973740181)) (node (lf 102158438020456222074355730) (lf 1004411578487455764) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980598971) (lf 6789167505832317108232) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269787) (lf 14362894422) (lf 7969885260326791331908) (lf 1269787)) (node (lf 138001394393243) (lf 13825065004) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218701) (lf 1004421475300212774) (lf 139103322218701) (lf 139103322218701)) (node (lf 2105585) (lf 6936714443421567451156) (lf 2105585) (lf 2105585))) (node (node (lf 15100813469) (lf 98959536488472) (lf 15100813469) (lf 15100813469)) (node (lf 1613893) (lf 15033909306) (lf 1613893) (lf 1613893)) (node (lf 16108011720) (lf 1098979471933562936) (lf 16108011720) (lf 16108011720)) (node (lf 3309875) (lf 6789167521225479897124) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 8707691955289546227748) (lf 77978150488493595035746308)) (node (lf 98967120789636) (lf 900818886352863256) (lf 98967120789636) (lf 98967120789636)) (node (lf 127008023060679) (lf 112163608428616) (lf 127008023060679) (lf 127008023060679)) (node (lf 68726792233005) (lf 1004413780731969604) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2885804043) (lf 3449251) (lf 7969876236634862157862) (lf 2885804043)) (node (lf 16107552912) (lf 1134992876326354972) (lf 16107552912) (lf 16107552912)) (node (lf 14832738507) (lf 860277697908342792) (lf 14832738507) (lf 14832738507)) (node (lf 1675407238955417652) (lf 1004423677678944344) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 14161207443) (lf 10939269164) (lf 8117414170323392626744) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 16912449576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 860280998322323492) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067049149) (lf 7453313342881852227592) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10537361557) (lf 702640711002193936) (lf 1062960569982255178) (lf 10537361557)) (node (lf 35738221977645) (lf 6863008549512073887796) (lf 35738221977645) (lf 35738221977645)) (node (lf 1153045214564942040) (lf 1004421475568648234) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490065) (lf 9002812830075578630164) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1089541) (lf 3293515) (lf 9002893903664964468772) (lf 1089541)) (node (lf 1035927981531652258) (lf 138546787123224) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120437257) (lf 119860458373196) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 1098986069003329604) (lf 1957999) (lf 1957999))) (node (node (lf 13758505093) (lf 89619861864464) (lf 7231952432688632627242) (lf 13758505093)) (node (lf 133603213631667) (lf 4295327784) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405532717255) (lf 1004411577682149384) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577781975) (lf 6936642379230459625480) (lf 16577781975) (lf 16577781975))) (node (node (lf 98966516703378) (lf 900827140072210486) (lf 1062950674377605176) (lf 98966516703378)) (node (lf 7010591510958326464662) (lf 12080021548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961290) (lf 122606553006116) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056887) (lf 7305793433487435923464) (lf 1056887) (lf 1056887))) (node (node (lf 221207) (lf 810727102059282448) (lf 221207) (lf 221207)) (node (lf 103916332548252) (lf 7600977391653600460852) (lf 103916332548252) (lf 103916332548252)) (node (lf 1892515) (lf 97862910869554) (lf 1892515) (lf 1892515)) (node (lf 3473695) (lf 7969840197942238478356) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221798021) (lf 3342675) (lf 8707836070477622345764) (lf 13221798021)) (node (lf 32438747488267) (lf 14630469656) (lf 32438747488267) (lf 32438747488267)) (node (lf 50033081294923) (lf 1080987069696573518) (lf 50033081294923) (lf 50033081294923)) (node (lf 70926084186193) (lf 1004418179181199434) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 13892706443) (lf 1597464) (lf 9002893906963499352106) (lf 13892706443)) (node (lf 64324987412501) (lf 12080021544) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843385361) (lf 860278798225293332) (lf 62127843385361) (lf 62127843385361)) (node (lf 2105529) (lf 8707601867903835865096) (lf 2105529) (lf 2105529))) (node (node (lf 48929945346069) (lf 138549404860480) (lf 8707755018878469062716) (lf 48929945346069)) (node (lf 11511025036863824265240) (lf 112155286831148) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 51133398229021) (lf 1004403883113906214) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023647) (lf 1062924286098538504) (lf 2023647) (lf 2023647))) (node (node (lf 1564823) (lf 1008919575892967440) (lf 1564823) (lf 1564823)) (node (lf 11806492703664705601592) (lf 15033876534) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 2023655) (lf 1004413779926663224) (lf 2023655) (lf 2023655)) (node (lf 3375405) (lf 9003001981259928535060) (lf 3375405) (lf 3375405)))) (node (node (node (lf 22541666164741) (lf 3244397) (lf 6936804525309719674918) (lf 22541666164741)) (node (lf 1351139265865949226) (lf 123155771654172) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 44535388921925) (lf 105014367084580) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986896947) (lf 120952655151184) (lf 7986896947) (lf 7986896947))) (node (node (lf 1187977) (lf 13086588968) (lf 882803388868755506) (lf 1187977)) (node (lf 134702322573477) (lf 138546787123240) (lf 134702322573477) (lf 134702322573477)) (node (lf 1089988771729391762) (lf 81370236452884) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846250171) (lf 7453250292487068925960) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959644171) (lf 16107724912) (lf 8707773037675025088580) (lf 3959644171)) (node (lf 138001260044443) (lf 1835052) (lf 138001260044443) (lf 138001260044443)) (node (lf 1135030266232520908) (lf 1098983323579875366) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3187075) (lf 9002749779680795328532) (lf 3187075) (lf 3187075))) (node (node (lf 303139) (lf 112155286634520) (lf 303139) (lf 303139)) (node (lf 11953940559313576148996) (lf 13422362688) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7181262891) (lf 1004411581171810364) (lf 7181262891) (lf 7181262891)) (node (lf 3277113) (lf 7969759141945038684196) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 7453331372673524531236) (lf 1335429)) (node (lf 1368103) (lf 1080962874132037656) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 117661166649416) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 110016824881924623630434348) (lf 945863686705791044) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 9814001136677396004875) (lf 3391869) (lf 8707755006783841157158) (lf 9814001136677396004875)) (node (lf 1466419) (lf 1008918477186629660) (lf 1466419) (lf 1466419)) (node (lf 15906480325) (lf 860280996443275272) (lf 15906480325) (lf 15906480325)) (node (lf 16980549875) (lf 1099000919121363032) (lf 16980549875) (lf 16980549875))) (node (node (lf 1220629) (lf 1335340) (lf 7453367412465659838520) (lf 1220629)) (node (lf 65424767508531) (lf 1135039055815114792) (lf 65424767508531) (lf 65424767508531)) (node (lf 1777753) (lf 860288694903832612) (lf 1777753) (lf 1777753)) (node (lf 141304224522429) (lf 8117396129536604045320) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10805813397) (lf 810727101253877776) (lf 1062968266563715152) (lf 10805813397)) (node (lf 68723839311917) (lf 837768491032854580) (lf 68723839311917) (lf 68723839311917)) (node (lf 1153045214564909216) (lf 1098971775352168490) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3277077) (lf 7453313349478921994260) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3490127) (lf 8707755005684329529380) (lf 2483200005)) (node (lf 31338833174565) (lf 981894675969933336) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502125765) (lf 8043744298613848326220) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194347) (lf 122608834707526) (lf 16175194347) (lf 16175194347))) (node (node (lf 918820095555354756) (lf 123156242235408) (lf 8707691958588081111082) (lf 918820095555354756)) (node (lf 8929061900174174208146) (lf 117653515894824) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1071978770998050958) (lf 945830694914506760) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577896665) (lf 9002677715489687502856) (lf 16577896665) (lf 16577896665))) (node (node (lf 1237015) (lf 102265520652346) (lf 9002983986652628320312) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1135006070465789996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139091) (lf 1004421475165995044) (lf 138003542139091) (lf 138003542139091)) (node (lf 909407) (lf 8707745983091911983112) (lf 909407) (lf 909407))) (node (node (lf 778255) (lf 837748699823554576) (lf 778255) (lf 778255)) (node (lf 1135011022429913244) (lf 119858847760436) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1990851) (lf 1004421476105519154) (lf 1990851) (lf 1990851)) (node (lf 3260709) (lf 882786896194338836) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617368583) (lf 3211609) (lf 6789167522324991524902) (lf 2617368583)) (node (lf 90068884532266470469812234) (lf 123159932780568) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99740291233316286277107722) (lf 131955757547606) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657395039200723024) (lf 1062960575552520266) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 1187857) (lf 15033720856) (lf 972870983906623530) (lf 1187857)) (node (lf 31339638464533) (lf 100059853537320) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716465226540220432) (lf 860285395295158292) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2056315) (lf 7231871349203642138632) (lf 2056315) (lf 2056315))) (node (node (lf 31337759285257) (lf 123158725419080) (lf 972880879511273532) (lf 31337759285257)) (node (lf 33539064487979) (lf 138546787123244) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839492372788972978204) (lf 1004410480183771174) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1827007) (lf 8707836055084459556872) (lf 1827007) (lf 1827007))) (node (node (lf 8191210140627507527822) (lf 1008923973939544080) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 565315) (lf 12482773050) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 1004418177973239864) (lf 16040911015) (lf 16040911015)) (node (lf 3408175) (lf 6789149506826970382372) (lf 3408175) (lf 3408175)))) (node (node (node (lf 40134926082057) (lf 3408241) (lf 7748461264554416341030) (lf 40134926082057)) (node (lf 11142328850567594852366) (lf 1008905283046899740) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551710789) (lf 105015709261880) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846332147) (lf 129757338239056) (lf 16846332147) (lf 16846332147))) (node (node (lf 1543675923) (lf 109964249595944) (lf 9002920932959310135346) (lf 1543675923)) (node (lf 134702859493557) (lf 123158724673576) (lf 134702859493557) (lf 134702859493557)) (node (lf 48934106587207) (lf 972882532805312532) (lf 48934106587207) (lf 48934106587207)) (node (lf 70926889492573) (lf 8707628889501600137224) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12550643867) (lf 1080983768276009050) (lf 1062957271447371844) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 131956428636204) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135028616763637916) (lf 1004400584847409194) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3318163) (lf 7231871355800711905300) (lf 3318163) (lf 3318163))) (node (node (lf 1351843) (lf 131948911853592) (lf 1351843) (lf 1351843)) (node (lf 918844288368394372) (lf 123158993141824) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906726059) (lf 122608163618876) (lf 15906726059) (lf 15906726059)) (node (lf 3506491) (lf 6936777502612443775012) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 9002857874867945439268) (lf 1335431)) (node (lf 56628540153895) (lf 918834384642424856) (lf 56628540153895) (lf 56628540153895)) (node (lf 1646665) (lf 138551887888456) (lf 1646665) (lf 1646665)) (node (lf 132507057873101) (lf 972885278027612228) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1663115) (lf 3408255) (lf 1062940778772955174) (lf 1663115)) (node (lf 92484965266054652776169490) (lf 15033663516) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 44535523139655) (lf 1004403881100640264) (lf 44535523139655) (lf 44535523139655)) (node (lf 2023543) (lf 1098999263142862940) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931263069331474) (lf 131952334995500) (lf 8707746009480191049784) (lf 10182836931263069331474)) (node (lf 101717107957911) (lf 11677319212) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549287205854838808) (lf 882810541331480612) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 139104127525053) (lf 7305757404690416893960) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12684861589) (lf 810727101253910544) (lf 12684861589) (lf 12684861589)) (node (lf 68723570810909) (lf 12080119860) (lf 68723570810909) (lf 68723570810909)) (node (lf 827459) (lf 860290894866645042) (lf 827459) (lf 827459)) (node (lf 3424537) (lf 8117396136133673811988) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3260753) (lf 7969903257133114802212) (lf 10000343173)) (node (lf 1333096278779019300) (lf 13690830872) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 119310502125705) (lf 117661569302606) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943823) (lf 1004421477447696454) (lf 16040943823) (lf 16040943823))) (node (node (lf 112160656195716) (lf 13086556184) (lf 846770193803214890) (lf 112160656195716)) (node (lf 31339638579237) (lf 95661806960680) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843434573) (lf 1004421473286946824) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577667257) (lf 6936714436824497684488) (lf 16577667257) (lf 16577667257))) (node (node (lf 12282159251) (lf 123157785894970) (lf 7453367414664683094076) (lf 12282159251)) (node (lf 31339772813337) (lf 123157516566572) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003407790235) (lf 1062972118612672548) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105583) (lf 8707754990291166740488) (lf 2105583) (lf 2105583))) (node (node (lf 1319055) (lf 7527172381168909221904) (lf 1319055) (lf 1319055)) (node (lf 516155) (lf 1135030263480287284) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 1062972119552196658) (lf 7315693637) (lf 7315693637)) (node (lf 3326247) (lf 9002902902068126203924) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208302727) (lf 3178845) (lf 7453250308979743342630) (lf 11208302727)) (node (lf 1053937981793255562) (lf 10469310492) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 129207314784459) (lf 16107962480) (lf 129207314784459) (lf 129207314784459)) (node (lf 17248952557) (lf 1098989367538212938) (lf 17248952557) (lf 17248952557))) (node (node (lf 10035389081661512728584) (lf 819744752848519196) (lf 8707854088174666743850) (lf 10035389081661512728584)) (node (lf 64325524299813) (lf 1080963973643681832) (lf 64325524299813) (lf 64325524299813)) (node (lf 12470512453668972421186) (lf 860290892853379092) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8255135803) (lf 7969741112153366380552) (lf 8255135803) (lf 8255135803))) (node (node (lf 48930482233353) (lf 123158993854540) (lf 8707836083671761879100) (lf 48930482233353)) (node (lf 103916399648939) (lf 1135017065582231596) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890977949) (lf 105014501179430) (lf 123709890977949) (lf 123709890977949)) (node (lf 8657969217) (lf 9003074032256896827400) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214797329) (lf 900805692213133336) (lf 2214797329) (lf 2214797329)) (node (lf 1614019) (lf 109963645616186) (lf 1614019) (lf 1614019)) (node (lf 1974503) (lf 1004423675531460664) (lf 1974503) (lf 1974503)) (node (lf 3522863) (lf 747687703466000420) (lf 3522863) (lf 3522863)))) (node (node (node (lf 79791760605869319544422404) (lf 3506545) (lf 9002839861568947552294) (lf 79791760605869319544422404)) (node (lf 16040452267) (lf 7527109337371195686940) (lf 16040452267) (lf 16040452267)) (node (lf 59929625501773) (lf 115461539487826) (lf 59929625501773) (lf 59929625501773)) (node (lf 16577880243) (lf 1004421478253002834) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422740499) (lf 1335336) (lf 9002983983354093436978) (lf 3422740499)) (node (lf 103915996881045) (lf 1080976068271767592) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748167) (lf 1062954525352886292) (lf 119311441748167) (lf 119311441748167)) (node (lf 68726792364093) (lf 7231925392399170682888) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8043618171440365453450) (lf 138553498820732) (lf 9002983993249698086980) (lf 8043618171440365453450)) (node (lf 35738222026797) (lf 98967723868206) (lf 35738222026797) (lf 35738222026797)) (node (lf 778327) (lf 1004410480452206634) (lf 778327) (lf 778327)) (node (lf 3211529) (lf 6789167512429386874900) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 102258474057752) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 14630469696) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846250155) (lf 1004423675799896124) (lf 16846250155) (lf 16846250155)) (node (lf 3375425) (lf 6936804524210208047140) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p30497 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcd61e38334866f0f1c19b44eb87ca13aa1bcc3c506f10dce1e2837286e30f141b8423383f208ca117c1f9045d08d60fc823484c307ec13042b183fa0ac215ac1fd056913ce1f284f289db0f94276441b87c2106a28ac5870a29144e2c385128a23161c288432f878e0cba199c3c706650ae60fe82b8856707f415942b783fa0ada131c1fb04c510761f0841c88330f8420c441587c2105220bc3e1082d119e1f1846688d30f8c23444f187ca13c2286c5870a19143e2c3850e8b27160c2c951b38c7646ca2a4c5850a9115162c285448a8716142a145478b0a151a8d5c3e3235516462c185908b1f160c2c745958b061652068c3e101a149d61f29274a4cb07ec93251e58b0e479290fc1fd243d47be1e391ee8c3707e430d52a9809a471a929c2a324a6048a953c1a3025d1e7e447879ea54b174c11942318bba08c2951c60b1e311eb63d681b8a54300e41f7529fa4c20fba3e1c88f0f851fb644787eca53b1a4494dc3ef25332054444529781f64a1294ac27d0142097a949c7991111034603585dd0839033606880cd00590fbe1eb83eea52300641084bc38b5a008491d4a1d978628744f6834315b128761a68a1c978728945e1834515c913be1f284eea51f07dc2e98211002208ca31cc6e706e50fe602183f88c6f18e431b85baa51b00fc040528b84f60972944c2830cba0a32943c73d0e8a1c82942c3d70072048493083ee89df1a14277440f8b0e1abc207851289df045427752838ec6488c93985baa5030f8c30085baa4ff011404543fb80920fea1bac3c506e949f608584f0a4f700640108080a4f30074040527780be08ca93ac5850b0e13aa939c5db0bae1d62151c1f5054549c61f2810b09dd49be3738374a4471d8c911526d87ca13ba50eca1d068228923c1c8630f0549ae01f8086a4d307e42e9822e86ef0f141bb5267878a1b9c1bb52658c02029413046458c8a19042dd451f89ee147a2cbc76b0b2d498e0f9809504ad011e0fb804687e316fc1f8481590c620523ccc8630f310856331865d0eb1011e0238214a4c3205c3cdc7fd0f35013e0278210a36b17748da525f8ba602fa25bc583019612da92ec75b0db618242a687050caa225c44c8876a4b71d741e8421383ee0c14109525987ae11f42df83eca4af16f437d8618a4ab1f1c3d852538fc21e4a928c0bf0ec21d62927c6bd0d9e1d62926c1590241460604a82548fc322443f04c3da302182c3068c3ca3032d8c3048b788427012c1094fdba30208f411d8fdaa30341c411c9000a05f40bc2e285c1230140be81685bd205d492e92591770b864672925c5bd0b7e45e2924c11509e50c661e08318a48f00d41f6807b248b1dfc4075243806a0fb2118c1f900d60a0c1185241863a46d291fc09f08c948f62c391bb005a05cc0eb47d58ffe1e9e44e87d48dc322643d340bf8dc61b842dd40bb8176004c05f523b83f208c291cc09f08cd46d60fc91b4a46f08e482552359e663d3c23b8f42a46706c4071523182da14ca7f8c58901aa3fc2917c09f08d148b62fa8628a457011c1085229808a474401652278dbe05c41ad5225878a1bbc911c6370eb148862c283c50de21d621fbc04d07ed487e3428115056948162d392050c31487616780fb02452f161a683451789486e2e58059080d4866104921780fa48563d9877f91261dfa909c0ef0101484616f826b0419483e0848045033e04aa906c6e70eb1482e3b18720a41321bc3da52078ede2032902c86d1122219a901c6f90d25480601e80ef017147fe0f782df04ca08328fec3d707e147ee05a818f032e075a8fcc3ed0c3247de408886f911a21ba8fac19b01da02d28f9c2df23e31bec34947738ee6221c34951ef8d66051c1994827904e224440651ed8036004c04251eb834204b232fc5c300720fc21fdc49507f5196e32f865b0eb147a607e8122a3cf1714171820ca3cb1acc0a38510a3c71edc3cbc8750f2d478635a86c10eb104d62248088825f04d400a812e8117027405a40898116004404451df8b06165a8eec6bb0d9a1d628ebc3e323ad186e2e9832300ce08ca30bc61b0b36185a8edd1d1025547662f584790c31475e30080a508cd47361ef844307f1001e00380052399475604e827b04bd474e095802323a203c405a51d1820e04140eb4ff18c8e12da395c2691fe10fd61ef83f48e531ca439d872aa39f01a401651ad83fa0bc48d651cd8cda0a8a3dfc589096d1dee3bd87be9043218c41051cb84f60a3a8e4c64b0bcd206644888268edf1dbc40c51c787be0fea3e3c8910f8d4716011813290970be4414481b8ee6212a3f2c49307f51dc63b987e485f31dc440d420f83ee0be410751c39056223442451c187be0fe2417c10902651dde3bb882e8f7b22443de421183ee08428dfc7e30f9322343e451bd83ee08523c6c87d0f1946ee0a08145005946e60a1813f005946de37281790a8946d60358232a367161422d84b687a70ef41e951b185ce042415a51af89023d328d6c1090cf60ad28d5c17502f211a2104c1ef041143868d590e1235a407c15f90eca35746ac16a82bd05a23ff28d6c2c305b23fda870d0e1235746ac16482df1fe946ae80882c521d143867ff90e1059a444a8d4c4c31855469e26584bd139d469626484bf1829468e031806703ad467e024919ea343011409943eb87ae0faa8cfc48b07f5) (ReplayFast.packedGroup 6 0x309460a84c713854d4e96f82088cff1a0c33f47058dba1c129a8cf9922620b8c803534f806e08129a6c76b25554d2e0f48596a69307142a444a9818612a2969c46125a54d1e03f92150415473e0eb810f239d4d160be86f10a894d0e06280c700594d063b48592a67f4acc1e1459383ce164a99ec1e923bd1a86350813d06354bc61d0824725e14cee2e383eea63705ac1c6931b25e10aa68dc802d05520cca914c09d03f648a2634cf1902b23e8261ecc69187a2dda99cc55118c131a661e8c690c1e30ea383c60b0e0d044e0a38514821f044c08781d694bb183452e5337878a05dc0eb533582ee0dda22fc17908be151a985c25f0c7e4c2a999c64701aa12e296ac37f048e4b52998c04d02614cbe3f98800a65b02742fb825ea4cf0eac93345338dbe14ca937c17724dd4c6e98d8188a467076c3c787a924654cae01e80b4a65301cc0b253278bfe0982992c6db0e094c8e01f8082a6430424158531f828e144a2a1c3e507c6150a98ec45b0e761cfc2a381c70f7d4c6e3d487f6a633011405a531783ce4bb298ac06124d54c4e31d840909714c468e88130a61f00fc986d24301014c2e30087bea613176420d53078dc20622982c03f02614c0e13390bea603198431652ff8c16194a97ec1e70ad24bb297dc3d303121ea440352efa5be0fba958c76525610ab611682ad005948f6056923c82eb05ac977417382e605d401652ef871a4bba97cc67924e14bde0eb8327050d499e0bb9266a5eb1cf43a28726895318d4254467f8cfe1d6213bc63504ed4bce0b5838103114b261cc92c8a5e305ac977c6dd06b94bb63b58594a5d717dc12e52e98eba4b9e1e9870525cb21d440040e383c6038a971c24706b94b5e3af92d6a5c31d942b392aaa5bf1eec40b52dda3720cd296dc6a1027a13f296cc045016d038e1e992b301c54b5e95c92ad0ca94b560b886df06b914ce0b88532a5a7102c2dd52d180be48ea919d23303114b3e0d4835ca59b174c91d52cba5660f4a964c75d07a54b1e0bc8546a58b177420d52c382da154436d8532a583482430c52bf88b63fc295ec3fd08954aee0f385690b291cc60be86f10a8d196620484b90e9a144a329c6590e62194a95cc1dd256f1d7c1e952b58abe1652959c78f100d4ac62b592a4a367032c8d952af813e02f2956c80911014aae0f48594a54b079c2ca47a38f46201a94ec1a50b294a2e9218084a50718d413c52778ba649da92fc81b1025496e0f391dea49b012c8de524780e2039a921c05b00ba075a3bac7750f0d1e4607186550f222202918c63b0971488e01e80b5243b006c04052038b864a728ffc4090a2547ee06080e4a3f301048de51f58fe20d6a8f9c1150d0a0ada8f3c011003a04ca8eac1f92505474e02291d2a30301148fd48a387ae47e2450c1f92549227e1eb9246913b00c4926489b8b7a480a44cc5c523e5225e3719222912707e4945489183f2497a447c3bd24b50fc61eb83f0911b0f5c92148878bde460243ec57d2461219601b91e690c717148ff485d807a47d222cc03924390f560fd91d4853f07d414f420583de08121e1c3bd07a909de1e1827684a707cc129425783e6095a12ac1f304a9101e1ed845888030f6420043c187b2101a18dc3c1063508a60f88228844f07c4113422583e20892115c1f1045509e61e1827888ab0f6c22a420b83de082a103c1ef040d08360f7820c854b07d415242a183ea0a821e8c3bd07a10f3e1de83ce879b0ef41e643ed87ae0fb2405c03907d50fa61eb83e889c70f74271440387b2100a202c3d90809137e1ee84de89cf0f7427344e187ba1382299c57d0a6512a62c084a88a5f15f42974809901620223efc80b0fbd1e4640587908f5321943d4483390ca20ca41bc865106d1ff6432885c8f1f21943c747a390ca1e8a007c7fd001d1eee3fe87ba8f0b1ff43c247e98ffa1fa23bac8630ee921064318840909b218c426409790fa025a43dc87d10f51f6e43e87da8fa721f43e94853911e214a412c88f104921d644c889690b7226442d47f391321fca3e8c8990fa11ebe44e87ae8ef322743bc4851913a214241ac89d10691fc644e87f090d721d4443486190ea218242cc87510b11fee43a87fa8fdf21d43f7483d911a20f2415c88d1055215e44988569077224c41d45a79122169a3b6c8910ed9211644888448e73228c39c4869913e1ce2433c8a10e711ebe44d87388b4f219c2d347ab90d6169a3c3c8690b4d06e63d781b88ef31eac0dc40978f0e025a007c779001d1dd63ba800e8edb1db4007521183de16f4908435b877e0d6a1aec3bf06b914c62be853089fb15fc27e44ad8b0212b2253c581094d12ae2c084aaa35313248d4445387b6114a22bc3db08ad11461ed845089cb0f74272529583f64a523f2c3df0fc918e61e2863887f30f7c1fc45978b06165a93bc1f924ed0fee1ef83faa50307ec940526f878a49ba93ec3e524f949062ee9240a4c717bc931523f87c648fa924c685249148be1f1922e8cbf0f5c32f5227877e489a91cc3e32471486e1ec921a87ef0f7c1fb51b78aca46da107c04b041d0a1e1e482868977162425d425b83f6096a12fc1fb04bd09760fd825ca33f0f8c8cf45418b0a15021f9c3df07e511ae1f1846a88cb0f8c232446387c6118a8d8c1fd236112d62c484b48967162425944b98b1212e2198c3c70661)) (q (ReplayFast.packedGroup 6 0xf1499082e705760f2401d8e5d11161eec105937d27594e8e2d8862a9d3b0f141e4825c9cbb4e3c1e391ad021200ec1e2932105764de42d8866500861d2c0e493a3046e082c3dc881523fa1a4423691eb0a8a3a7491784751cb947ae02291eaa7470f1c1e2932105ce0aec9bc8665052e1a449d153ad808608dc11c8c9c87f312441fc5209a41218529d5c055093e1dbc20253a982b604829d3c84b08a94e9600891c0a7470f1c6f291ad1b354e8610592df07d94e5e0cf80bc9d0f03f41e283c7271e0ae433d8e86a72703ec07e8d13271e34c29c8c03507de491403e4b7b878a0f1c1e4825d16f6096a9c2c5a90c494de61e283c726e3042415c536f8dfa1a4a98ac5f5247148564358690959314d42754ac595922b128ecc05500fd35be01b8157047a4d1a6b6c011003a04c26b4d2ef0415359602a815700fd357e40a83ee9ab70f141e38e2d26e2368a649c3c50792180405282628087324c0214d598f32048a6aac5ef08a935363b687b10415352640d881e9a8f1714166820a9a1748541044ccfa34e305426089c299270f1c1e4926896f716a400d823487f317d491740438086333c6a68d55255235346aa922b1a1611b424b8d6d0b824dbc6b283f9103221b46a3861887f335346aa922b1a162dec24b8d6d26de122c6ad80331926000c2368d5f08aa127c6ac843b07f12dee6a68d5516f6125c6b64b7b9a9a35546a48d692456342c5bd82bb0916356c6b28d6f1a8f4dec1338d469adf1704106920923b135966a48d690086333c5bd86f90dfe35926b0c01b016d35461e4828a9a9b35246b48d4d08f6357a6a6d22b1a1600ec2e38043199e2dec15d91fd102e204c3dd886b041a4de46a88303270a35ba6a4c043199e48ac6858b7b05764e846af8d611aaa171c01d820d0f7220546a68d489acb35441818d6e9a9b35846aa8d4d1abe010c667846f1ab601140d092ae9ac3353402192a9199d35366a684951aa935362368d5f2742010c667922b1a162dec15d85c7007608343dc88151a930fb420f8421085e356498a8c9298e3058403f48678a6a48ba337c06108350c6e04a85ef08ad010e6b0922b1a1600dc5bd82bb272635a49d187b90f6e1e64435812100864e9c6b7831b1aa20bdc6a6815b0d8e359218dd3911ac24e4c6b493a30f621f843db886b16f60aec9158d0b006e1ee43cc81230242010c9d38d6f274a35b49b787b510de4e849cb8c71078a0eec1e483810732184c3af93a91a9a0ba46a4829f0ce219bc09c831b0fda2e143198866a75335849c98d6927462dec15d922b1a1600dc3dc879902424e5c1e283c706862f029c8cd61272635a49d187b10fc21edc4358b7b057648ac68580370f721e64091812100864e9c6b793a51ada4dbc3da886f27424e5c9d48d51073218641fd93911aa94ea69cb8b7b05760bdc1768d4d1a920d0c15153a796f60aec9c2d3850d214e969158d0b006e35845bd82bb272635a49d187b90f3204840919397078a1c643638d6502b6353417b8d5109270e041cc8be8808748ac68580371ac22dec15d93931ad24e8c3dc87990242171c2e08d551ada124c02183f31926110c0ac8d64a7474e849158d0b006e07bc5bd82bb041a21942e385c11ade35546b693a30926010a9d0d22b1a160f149bc937b1aa2351c1338d6d273b1c7c9cac1a507694e4e9158d0b03de0f249c98d6f273a4e54432539da72635bc9c2922b1a1617146b0803716f60aec3dc87b70f3221ac9ce53939ac248ac685803716f60aec9cf8c93272635549d187b90f32048c090818302ae4e829d1cc932456342c01b8b7b05764e8c9d2934f047a1b246a653a5a456342c2e08d6d26f2354438d849726014e8e9158d0b16f60aec9d15393a73e324c9158d0b006e2dec15d85c727261ee49d1c20d04164de411e93a19aa20bdc6a6539f87924df29c9d22b1a16171c6b0803716f60aec3cc8815024647f40c184811aa235b438d9392a73b048c34986f527254e2e0c0938aa7371dcc3db5399892e471a9cbd22b1a160f245a89395a6f6351c13393831ad94e4e0c083c503060ed46a8539188fa357a9c2c66d270a35226b0c0fd01f635846a4938f878a0f1c9c6c1150d0a0ae2021c44700860fd29c5c6f507694e2622183f2a70f01248e35385878a0f1c332866b057204546b053838cc20a328e6c04d23994dbe2f6936f1a8d4e064378612a6ff125c1fa51bf8006001412b91bf05494de69158d0b04d609949bc537d81de0a2a9bdc3c507924d92025c04b04214de66b68d4725d70f141e492eaa6eb19b407d937505464dde3f088830d214dd61a2812125261a429b9c19f075d4dc633d82b2a6df0f141e485e90bd6098c0528d5aa6db06848d0536ba3c6082a9b4c5d108354d66339810309c54d5e0858130888b11141fc4b7ba6b235249ab8b7aa6cf08349adc69110d61eda9acc0471a160f1c9ac8b7b878e0f249ad8b7b078a2e3c59182471a8e4d9604e825aa6c7111c1fc535b878e0d4c9ad53618cda1a429add35b159235329afc67924f92b265648341068a2832564c9e706862b229aec3c706a54d6e9ab8d49078e4d6c6859359857e4d629add3571a920f1c9ad8d6f05864d629add3571a920f1c1098ccf05824d661a98d4ca6af0f141e382b305624c8433d8015199e46f46b782e31a151ebe1df86dd0f5d038e3af80e2a6ab) (ReplayFast.packedGroup 6 0x45c1878263030200e407d86cb1a6a048c3c987970fc2204c9bd8d0f06ae0a942ce83ef085a34aa3f4c48f10cd1eae15287e90f55129658d82191559098e68d83c526f6343c1ab826315020e545eb42e9878a0ba4542839714f50ba61e2839507422f6a131c3c5168d094629a8abf09e1015e0c18d1f0106345c689935d078a0aec17a82f71996350407d80390cda094444487990246060402b83b484a3170c01c83c50d261bd41da8181034a048c69c8797102609448fe40579a8219b42e1803901f60aec1bd83d718de010c1dd86f50d264dec44188891116343c3f08799102a0a8c1528123024247f409c835903b2015c3bc87a50312094623d8d2a80af07c40478057001d06e618183b2829b011404bc10b0259020e6898043062a020c2ce85bf0b8634f46a080970299055629684e4812f0b0404b8cca829b4bac68783c5029a0d5c68d871b07620ed41818181199603ec01c9252829b0f141e38bc08107344c0218315078a0f1c0418ccb012e2e4c5e38bc1029a0c0c34d8d1b07062f420a6cd13012e0f1c02183151726011419c8d41061219b4348819f110604b43f080f50545025e1e282bb057a4dcc68d40839a26010c18a80fb00720b04128808302424a143cb881323fa34ac1e384cb1369020e160803901f6010c18a8c6f02aa056c0a681571a6a323c01e81b9010634ac21f8d2300b2025a0dccc6f00a201846918d2b012f010c2e583d703e20eec21083ef101a1dbc3de87e10eda1014115829f02de127c252824f012e06e2128cbe51a55060e1e283c704a20ba49158d1f03060aec1318d4105e219ec8f882ed19960ae468b8cc5002a008c5c58d2b016a2f9602180d701de323c217805304764e425c5cb8b199600e40e081c90302069c091871909321e5c40991fd0c5634ac2fa846f1a4d2e2e6658d1b26f6343c69e85ed04d233b45c5408382ae020c6474b8b80720f148fe881710221e6c43781230c320e645b6c38d17ad22169bd8d0e90e7205432f426384a24e3c91582e903060aec68f826326f2332c1e283c70572005407a80231a6219ac348803911121e6440a81230cbe06043abc46d0179098e9c78d310cd616c474e8d0f04c634f43ab861308da12642488d391a4e02542f7852d09ca470c22b475784c634f49c78d310cd60aec002939319960bac68d8757102621ac34986f50dfa34e424c93a28eaf16c48fe846d0c27198431442638b623a7468785ed04c600149c98ccb05d6346c37d826910e6205467691fc84c716c474e8d0f0bda4e3c698866b0576098c66582eb1a361bec134869310e62214426886f09ca495c295846d0c25098e2d8938f1a6219ac15d875711121a4c37a82628eaf19ac65d4263878a1bec37c8d1b272a34e20c1d38f078a0f1c1e482b126420acc00a80f5004616c433d82631a1e060c1d88d310e960f143ab874307920ebc0d291b71a721c841fc8d270a5a2f945c5824716d932ee40a8cbb08da197a439c8730c3233b623e8d2a9977213440a84e50cbe14ac309c477245e349a0c1cd411a62347c66580390cca07040e48d1b05c232ec3098d3d2746126469c81a70dfa060c53c4cbb8e961d0c37a87230e4a1a4c24c8889017a1e640c091e88c2700e41e282e10df6184c5cd8ba511120e046ac459f8f7a089a177c6912526048a174c25105d2170c9158d1e85d309449c783c5078e0ba465d867b05720acc17782f101ea34c42cf8cca997748ac6a0459f807216fc2ce859f008607c41e283c70cf647c415c82b3003a0aec1778d3d1a2e4bac6878cbb0f26211427184e509ea14ac1fc8d27012a1db40298059191e348c2e88441083532ee090815b0d8e34d2174c2971a3e356c1778e2c84a30a5c02182510b8e17142e08d5b1c5a389c15d82e905da0bc49758dc71bd6338c6be8237006e3314132934f0f721e64090815b0d8e3872128c2511aa132d600a80230171322e2f68614957f005401180b684a32afc128804319da08dc645804319da08dc06b8abf00760b5c10587b90f6e1e0c4358e5d196a3314021803b01ae08dc16b820b0f721e0c72e879919760482662c0f51d0d32ee077815b198a1b1c65d4cb5a71e03bc65a8dd58cd61a42676cabf04a2385c645803b271e0f141e393ad1baa37446768de50cf60acc15d820b0f7220541f7842d0d8e37629d6c74303821b4c8ef8b0a99db0b8c9be820a9917035c02180ef191633b4029842f2721385e02182391c2e03bc64551f1878a0f1c9d64e17808608e48f882e31c2d47c607791f0a75b19ec17482b2a3e332743648cc49c2f010c11c803b271e329c10680ef26fa32d2653d37b008608e41e480ef051a325c330826719852afe128938f052e010c70b8ce3006e2afc6a891f126fa082c11c8ca6a6fb19ac9ad51f181ae0a5c55f80370086356c71682e91b8e08dc10587b90f063974653c0ef194d3976029815700f12afe15d82e31ab5184e33591f084a34e3c02183c5078e46b49bc93210cca16c415d82e705d6397470b8e2d1b8e37ac74e83dd046e35f413282070f621ee43db87b50f0621ac437939f194e00cc1288deb04ca38b41e482910c9619843098e2684a3010c02987bd078a0f1c06b8079157e09441a18b3907061a32128c04303e20f141e38b3b1686088e11182510b4d2afe02183c9044a0d0c55f46138df617b43094e5d878e))) (q (q (ReplayFast.packedGroup 6 0x169a6e6c5830b0e14a2679c5870b1233ca6dccd5701a2382a6d6c5870b12359c0688e3e9b531c6c6ff4d9f8bee189a439c5c710e52d1e33d8b46998b123466245758b06161424c87190ae92b76574834315b9366e247923e9b2b01642e584049af719ac67d91e89af301249cc4d75834a1c8a6afc5eb08f214b42284d598b0e16246ac47738ee6204a6adc5830b0a1c6424c856e9ab3018421d84169aa309cc06b828a9a9b47f496f88729a83160c6304d398b0a1624698c0a50c0211aa695c71d0ae5349e00d80b48e034b943804d238b062942689c5870b0a336a687c03b26a647f267fc109026133ee949869284ef030c13b4cf3887e32ea42bc51d10ae203a676c75f079d1c0e972870299d30c741a94cdf8b0e161466f4ce38cf249d266fc10b09d9336e1f2924899af1c7c0d1857299a701041084ccb85c6082a17fc2ff249933162c2858908c717d42314cbb80c2105a653c6f102fa0dda003c5c3110622243f08815000e0fba64cc75d0db64b9a637c06b25892fa63b1920c97cb1da49554bd786aa09825e8c059044d2f062e989269733174420c484d909a1f9a5c9c52d185d2e3e2fb862897171abc2dd4b858bea119a5c0c60108d12dfe13d923a96fb1d9c3ac4b4786be0ada58dc3ab056d26d61668f8c924f0c7411941138d66044a439c03b0419093608182c5054a0934106429d90e6167410387b10f8e1f8414e4873854246fc3b887b7040904ce02281330f93008c05e47758cf20ece29a927c853b0a8414f85a5001a095a125c5c700761f8a110c3c52739020e04182210496338a126c7e10f61092e02b81831b4603ec1658043078a1dd418a8dc704961f24336829d1c5a0bdc5cc424b8306368c0218775062a371c9bd8d7d01f60b2c1e283c916fe2e1417b829d1c5a17141e48927078a2e1401b8043163e0ecc126824b04391f263ba937b1afa010c1e28219076638b417b89b517310ece01b85c50766082a3bad37b163635f2110c08300ae060c110421d83e2087410f877485371de43ff422383ba4bea110d37b0442334c9bd8d7501f60b2c2e3803b008607c41118d790d92365433683b3053621921d9c3c50f721edc3cc886b02464e2c349429ba6f6171c01d83c91b0e0a341458661194e364c105847d10e61ee2111c043078e0c5411b8adc8443171c01d80430446088466b8dc105c64e7c64c823904161ee46af939f193210bc6d6422184460a6c1d987c904460ecc11083c904ce4e0c75147c981f6171c01d83d7008607c41e283c90cda1f24432820b1636087410f8219170a092c12687748f9319b49ad429b876634143368b1b0f9233a4110826719fe093e24886612459088658d8043078a0f245a38b1f0536093c11047c98b8e00ec02183c50bde1f248fe847708ea33fc9ce8cfa8f93171c01d83d703e2203440b85a70f76087c10543b3859a0b2c68242238b8e00ec1e282230f92335c5be82bb076633ec23a91fd102e1eec5c5826707621c6c67f4b7d80860f141e48b1b062a336c17b8b9916fe26d61238b2e8f9302542e3803b00860f141e487c9136a0b2c07d8b1b062a08845bf82f71bc21c6c1da8181034a048c6ee879708ea204c8fe42218b8e00ec1eb81f1043208846a64b1b878a0f1c1e48bc11702091c59e49b58b8e00ec02183c51b7a1c6c1d883b505760bdc0d28d9b1b7208dc23a82e904151f262e3803b04ce11dc8fe88170f76083415d82cb07662df2111c2230b8e00ec6d48ce9059603ec3e48e5704ce08343dc881523fa11f472447c98b8e00ec02183c50e360ec41da82f703022e3c6e64223813e26d458d8cff1b7a171c01d83c905962e4c3e480fb07ae1ec43dc82230f32205417b83ad024247f46f0815708da330c01e80bc972703ec16585c70076010c1e283b1076a0bdc0c08de1171f048c11b936a96371c6c43349b58b8e00ec1338b1b19ae2e2c3d887b9108a20548fe846d090233ec0d2871d0aee14ac29a8cf3020626d25c5c5c70076083415f86c919b52c6e13385c700760f5c58d83b316fa0b2c10682230f612df62e3803b1b7212048fe88170f76083416b86c91b350ece1e281a50e3a0eca58dc2670b8e00ec15d82f7041a1ec43dc8845102a47f4236847d09022c6c02183c71b72377418a8b3c9637069438e85770a5614d473180fd1b5a26d633984e48107015c0c180831b3e37ac66f803b0b8e0b2c3f187b9102a26d470083f108fa37ca4dac03b0b8e367c66f82cb0fc61ec41eb92eb1af626d4111c04303e20f141e383c917262e645bf829d0445020e02b818301052b1e9bd8d7c955b056403f4083810626d618386c9061d221600682a490cf12442fa862a8fc70f243e4c20b041a329c14542e98f7220548fe4083878a0ba466b82c517320d5c04142e9878a0b745cc8b9f06fe2cba131c383164d020e9bd8cd280af060c02b8d1b1a260f1c041826305320df45e342639a360f145eb838f168d020e1e280571a36060c6898d1f0106098c9bd8d0f06ae0f1c5c7804307922df410c8ac684c7344c1318ccb110a345c17e8d410b86011415d8d1b0e960f143a1835705d203d43e4812d03421c945f447c9878a1bf469c81a115020e645eb42e986ae19b415287e70fc61f8442687c911061a4c37a86fb0dfa34f469c81a105d2498c69383f90a5614d42728d3084c70aec68d8d171a26) (ReplayFast.packedGroup 6 0x528604d809903ad527e0328418a93b17ec12f549b8146075aa4cc011003602f2a4bc14728e60cdaa4ac045017a008c096456b8ad64d32a49c01b0831113e25f844f231d52463a3873f0e461264392548f8b9a179a1e8c01f0831058e08d839103b20f4440188070f3e1ea40b15487837a144248cc3e507c2044c48c51d58eaa1d1c3a9874d0c6e47540fd81fd290d52361998331028648eaa45c7470e9a0abca43d487066d470e0fa91c2a913149c99e5487838a0de2a42c5f10c4d061e0fc81fd0661058e0c38162a9071d1c39f83ad0e4521a642d8868a90317c4314531d8c864c72a3fc019004e02f25a0c343168151f62b492aaa8f71d543a98a65a3a204b21cfc39f14c951e6022812ca8ef14442868145083151d61f283e10a1951ce0fe83e50d0a16eaa38c19501790aae1558332a8df0b84828546d80d20cda8ddd1bb0a2551ae2748570a8d30eac39154578a26515c28654678142097aa32c549038a1452a31c7f30f5951865ae8b69097a2d8aa2fc565258d51761af825ca8b70a9c8f74a9b828e0cda4dac9b5209a3dac1678ff894e729cc3238a9aa8b306ec2a25457828213c2a2ac1c5066d514e08d818aa8a300ec8fe5443a8863d3aa27c11103ad5026a0487b0a89b1ef45e8544b828e0cd2a24c03b0415511e1d58726835f00ec0d75445806600ec7755381a7021ed2a21d177084a46125e8c5cb17a1510688c8f11084a4482a12d0c921a210947785353822250920d7d35327f906361af830c8317062c0d4818c830f06bc0c3543f85c63532a1ec0fb113950ee00083eca8730d7c1da4aed834a0ee256fc067046527de4fb8aed06862b7aa1bc4950179506e04d941aa86b069424d5433893602e2a18d1f3066d50b6a16942fa85e10cc2168ec0a85f40942188ec6a85b3b2c824842f205150ae767842f209541068209043205a11d4829542980d648ea580c60b0c1a2c02a13c05316852ade7638ab7204914160348505083550961b082b6a847004c00d80869a4f00446935421a09a0b0c7fc541f86922abaa0ec35f27b1506e0c980b4a83311dc446412b808a04aaa0bd1f707e1504ea0994171d82108c7615417885610c481054158136064c05e54139d9640a42129034956f10948184ab395662ac41ff8ab6a8230ffc27e540f834a02ea095c19f0256503601180b4a817043c2795041a08240ac23c9022a08311dc2409040969729c41c08b4aa81303f43b64b43806a2d0aa03c44100c22e625a1c07d248a22321c3c48f24710df61c3839306fa2d2a1c3cb43070e2d5a9cac09d01712c5e0d0813295ff4e5403e4abb95762bfc3078b16a80b19b490154038bd6228aa00c0fb279d342e0198d0aa3870f748e1424d8ce609329bac2db26e90ab60fe82aca48f076c92348a38b7e228a751c5bd1d45397611d8e5c9adf0b5c6b747078eb61c1a94ec1e725394fae2e693eaa7ff03bc99553bb806e4eea5f4c3c517d14d7617e935ca7fb171c9fe52b5872a4ae22b1c1e72569117e2b1845ea5930774964488783e6221a432c1ef10c948c60659230a36f16148db53fd80760fb29fdc1fd03f64fe61d883b902ee0de29fbc04909164aba6a6c5c71a994fd62e193f388620fba9f8c53508d149ae030843f24d54c7e359931ea7db17342e7875896ff174c5bf4c4b8abe4c5a611cc4b18454d569f69354a7df05e42a24c4b93b21314625516780d2105a79ecf3d085e10a48b34f3d9e7a108479a53eda7da13142678c4ea7db273c26189daa7d717c42dd53e98ac613c29f3c06503ad469e8d389cb098a30aa9f2cbfb098a2fc2063c1e5018e075a9f1c351045d26d64da82cb05c643ea4dac9b51f8d342e11c8d0b00f14f8633f82b691a7162406581d691a3234446985baa7bf4f7c240847722a54f7e8a28479227d4f765458b9f023628a298ec63f0b75151e2ad845b263a16540dd81bf0a8e4f6e3a387be9a9b00ec6a653d9813a09829ebc73f0e8e1c829eac6e7054e0ea41ba81c5065d269e55a8071134d4bce0ee92f2a7a700dc1718d7aa7a3398469c8d98a79f19b415153cd85c60b3c68a415581fa05529e5d23f1ca54f2627b9358a78f0fb4446803b19214f1607e80fb1b654f0e16b8aa8a783067c93f53a386064e8a9dfc58316154ef6930812286030c0402353b18bee4ec29ddc2d704154ee69dc8d1505ba36829dcc2cb058e34729dbc27b04b54ed600083eea76712fc5824d65806235926eec5870b1237726dcc5870b1236e29d8c71b0c4d4ebe0cf9318a75b107c8e053a981fa4ea25ebc7e103ea169c15285e917ad4e8e0cf812ea73f0074119539d806e04829ccc5870b1232bc0688c9499ff0b9c67f53958f7a1df29c9c2e702124e3e02281309ad300ec6b4538b813a097a9bfc5f707a94de66dd920f1bfd4dae0cf8de4a69f4d3c15f82d11b414d3e6e282c51b392e4e23a8b92a68f014c9a352fb80be4b9e01e9212a5cb01249bf52c58b0a162404f846aa52701248e052538b0a1624245923ea49333d466d8cd8a41b0d240b187a307a147c617991bca387040c33987aaa37f008c009812c9f1b154462d4ea38df21a2a74ec2bb025d3a1e15d81309cc7040c1524e49893e365270ec7e10541385e27b8dca949313dc5244d2b8346160c2c28d2a9bcb0bd41dc4cd78b06161466b4de18bee09826eecd0d01a2349226ec76d09ba)) (q (ReplayFast.packedGroup 6 0x1eaa822c3c925ed40f630891f707d140e62399116a067005400e8086963f2cf410c8b1ea057123c9574b4f84821f0c4014a69969e52fc5345027a92e47927eec1e117ed12f68d48c3b235212f462747a382ca1e8c1e64f778b8e00ec9d04f6997ea0e5454a4f47807200ec7b54f418b8600e494d869495fb2c4c9d98afc80f703bc03d4eb1813e124405e4bf79d6252d2573cbf729692b6e4f78ae706862b6a77fcf41201e3bfc7674f419e823bfc11b8ee09e833c6411c907c9dff08f411d8fe2951b427c91b8f4e94df29bc5464eb1a55a19426aac07702c92fde95694b097d702546aa4aa5847a08e483f4a9784763f923aac8730b8e00ec977407b80f61d543a387530e9a0852539c05300aa3f72324c0fd2509158643992df27f9150601a9404843b0c448a9830880f71a6c10e807b0e8e1cfc1fd8720843b1cfc03d87470a821a6c1d683a900f60874a6e873f267a1d1c3a687210daa0b94553844b0ac202a4057828d0e7e1d1c39080c901e253ac4b587550e8e1d4c3a6802d297219122b0d4bb293251fc225828d0e8e1d343238645232a51ac34345418d361c8a10ed4dd08861a6c3248a73091e1584a6e80af016201ec970846d2456107c37a82bb29220ea4944843d0da6149414680d70c8203249ec80f128f652f410e85411d823aa47688ec90b9b00e483a4541a04e4ff42e38d4d102653a44358694843b173410e8a970b861504585888d0b4619aca6c880d20664eac81e4a97a02241547f2823b288529ce03d87470e7e1a6c39046498d3619224f1d23508de11f47a2494b88de426a2ebc5d72475192603d9483292a537429387470e7e01ec391948313c61c84292922b293205541d4837b0da60c1c14b84ef051a15c42a5874704e6190432383870a92059c32494d9161519265fb8beb14e62a5c25f8aa48b9b08742e39071047a2c2a10ecfdb161505562eb8283247501ee91594dd083e1bd415d873f0e9a17c4a40846d25c202c405480af092e124424c8155154e112c34d86d529220d4417282f507524f6414691b501ae1d543a387530e9a0324078896b27d61994343810f239e05fc295807b043a53b49fe85c7102621ac43086950aaa3d7210eceb11e723b0476b8eeb1e623bfc01b85c507b617bc04a8b0b01f608745e7407b8b9a150403d90510c923dba03dc0350b8e535403d45cd8b9a3da4814864982b229422e6c5cd212608e458545cd8b8a1a34a6a8889211e3ddc8348799287915062e1868d2532223203dd0a500f63df20aad4810932124424b80af015202c4970846d0be2181491594dd083e0aec06b87470c5e535c07880e90b9a10f434d86d323265244a3d864906f60c3413981fd28e615044a593eb2376199402881551e8253b47604f41a04e00ec9fe9203101a3d047718f5120563d1a813ced71e1608dc585415582aa409c01a83eb2406203481c904d1fca4114815c76f1c91409e8138fdb2056408c2968b0882ab45ac9fe85c716862034a6a823d108a41ec7b9907702aa41ca8b5c0331fb6485c03e85c50efa45aca2690929297278ca5b894aa9db3aa4a638ed0a80700d490150758cd6480a838d4d5006641d483e907320e2539c23e9402a9d71d543a9801b003a01a4a4c81d70ac205faa74cef904ce3d7aa73d07d04ce415aa6ac23929a953963368692a9c711f4a51407b87de205c3c2815900f6002c94247c9802a1f22a70c66b0d25209e4138454a9a708e4a6954df825a0c3a685c0531a1553763aa87470ea61d3410a948ea9b73c54805823920f147d61c091f4984b309460854d9a9b65374a6c8ec6a9bb08ec11e8fdea9b741d480382391e2118fe31f922f2325536611b8edca9af0a0c14654d580a6485aa69c05329a3170490b54cf9eda055c80552178066485c10554cda05a4334a65c265228d457e132915ea37707f48dd54c980aa014c84b54c78072480a9f2c68527c953162e0820a860f0c1c38e830c97b316fc8174a8d97b22a32a61cee704ce3af2857d0af04ce4002a21c5bf006a2234a51881700aa014c3dd820b1fb9425602a805321292fee2fd864893c7278c5fd5425a84a510c1338ab6a9831e9c13b4bd997b20e245a951f582d6088a5f5c22303121cb43af87a523ea2faaa5fc381072a2d125eac38917a952f63aa8753021e13b2a5dc017004a02f28d2c74d0baa51dc8c54c25a34a309246bc1e111ad52e60878686a96f4adc4be54b58ebe0f0aa59c5c7035d52c63af8654a2a704240964a83a1723ba421790be94df454c541837f14dd19463af8650a95f05647c854ad8d361b5295bc75f0ca24ab495b5153872a0e045a45145815202bc8dc4bed97da11ec238913e97db454c2379144954f0f841ef844a93c707840ee89e2937b26f41c18399150526f65f68381154d26de4c689bc931f0164114498d931a263c1c689b6a58f157c963498d87060e644c644c18982313aa55c2dd1f8d52a62f88624a37746ec01654a7833607aa9f2c11509e126ee9f289baa94b3b2c2149034a8cb1bfc1d24d6180223582731c66d1cc548663a3874d28c946ee3aa8753021a513a605ca8d17b20e346054a7d870629f28cac5d50839464e06584b4a30700cc90c4f3d9e7a3d2c8b984252305462e2ea8414981351d48dd4bfb945a07645464b93a31645cc8c98b9323292fde6048bfb097e2fdaa51c5bf1685) (ReplayFast.packedGroup 6 0x365a532c09f0171210e2bf8c2c907320743b7882b101a114c00183ec8f67068498c471387de497c290c57d0afe19ac26f413581de04d2269c05f16fd0a762be829c89a3027c01640ed8afa15fc33580ed07e10a7637c855481db497c26f404181da107c020829d1c5d0106076841f008211b4644857b085e10b4210847b08fa11bc6638e951c8a3a7c7528e5f0ba2501c257866f0bea0fe428185390eb2196c389862481db01040768d070afa15fc2688e2f007211ec23e846f1d3e3a9472f85f50fd23a2407e84e11036204c1f785c728d51346020846d270d0a76020846d07e501062698e2f00824d8c66340418a42379c2698e2f008203b468385810afa00c441c84d10c9648ac6a182d7047a4eb4411883110861dfc3d993bb298a166c7528451053a397a421cd651c8a10e453248398a42379c2698e2f107208f40278d429073210c3c28839103214846f380ed1a0e055c01884d31c5e01042c0857d1aca01fc72280090872114c1f9848b1cbd4eb63dd878500620b5c11e94c51aca3a94722843925c9381604c809f0f7d20fe2c0857d0bd61142405c07d0f0a210a290c0ed1a0e202c6638041107e148440f483f9016331c2698e2f008216042bf8e051016331c02080ed1a0e1604532864b09a220fc290c8590afe1b4c74a81590a412996a2c85e70ba23912405c4d326c638ba269c04101da341c2c0857f275a3a54405880d1026203c3b78859107614742698159198e299406b803d01014eb69d680410b0215fc21e84491c8a331c02a84030ede20349fe946ba456350a9d6d46b275a3a52a35c04101da341c2c0857f1016204c407885910761474269815901ae022466353ad81da341c02093ad1d1200e42c083eb101a203c3b7883b09a2192c2bf94591c8a13fc60b54598b0215fc20085c90bcd4eb601c83eb24be217a020c0ed1a0e107c70e8e2f007210bc2168421198e3a5472285d100c219bc27f8e8910be206c40991fd0b8e350c02080869c3b107c949485f8afa15fc07e84e08aaf206442f40ed8aae3a940768d791c5d155e0768e2f28b2397c2ab804d0b0215f42bf85eb08a220a417c93ad26c638748e04e05887238129d6c0ed1c5e01349d6545981da38bca2c8487255151660768e2f009a471c2c0946b08b6310c0768e2f009a47342c793410b221cec04b9458a8d703b4717804d0afa15fc935946b0b1e4d042c8873d012e06f42888c52a8d703b48e68e2ea4d715f462d4eb18ed6163a70ec439198e38167228d7180aa100a2abc46d01da4aa471740ed8b0215fc9158d430b8e03b46638e1d0aae391402a84030ede20346b8888c9b2f067c75845578aae35c62378d971cbd155e9158d4301da331c2ab8d7100d60f840fc8e1d0b0215f49fe880d103221140228e05005a023404f84531cbd38162be857f01ea042c2708e889b2f11ec23e8e9f1d4a01140d08eb081db365c076803f2456350c2c093fd101a203c3b7883b09a6035c0408a658b0215fc028806108063912076c03f191215ec236847b08fa11bc74f8ea51cbe06842fa809f247202dc06580ed14c9365e21684211d2a49ac72245579c3a08e42e3946b01ae155c6cb81ae8aaf38746cb8f770576155a6cbc46d08f651cc05d45578b8e00d42be83ed102621840958e05073609941ce8d970aae49fca39c1a11d3d51ae2e38e1d0472014ca6a8b43057611b423d8b171d3d387621784331c5e473474a44898ce60a8a22bc5eb08ad0a76244922c840b08dc18a8205053a1ec42d28e1ca8bf131c5d94ccf999e3042a26c3c70d521d62a25c2010c16403a5c0c0a51701177603585dca887177c2dd543d8ed618ec2ca81bf0971468e00b8025017108d68d182348bbb177420c49c5938a01c451d536780ee01d44c253278d5e144a1b2c365264d2bc633f82b28d0317149b3467d8d0219f43ac4a3185e6011a4dfca31137e01c45785431907a2042a14c6770cea1d620c4c1db074206229fac6e706f14fce1cb83d2a507049c09480cc9bb7030c9414dd99bb637640eb53d38d4a1a8c2dd53b38bee4f62072c1e301c94cfe0e684b881cb4cfc072532983be4ca2397c72f07854eae2f180be9aeb1d84390489788124cca3a5c5e5019618ec3df92310b12079405880ad1aea08442c4863b112e1d8c33083f30e9535d63a885d91aea46ac91781d7274246da6bac7450ec617d435a8d750e41225e3b188970eb21b94917474b8e96020c0d0819f0e4d09c61008270a7431424034841aa66b1a9c2894cfb8b8611643368cfaa5ef0e9c99a52ef8b5216c4278801d08314b2e20a918b255f17643ac529983f20a1a937c017003e021291bc569268101960328416a3c7078c1e9411d806e082c8f1811ca2d745ac25952358cf213aa1e8c5af07a1473e96580e692232444489802ca353021402d80610971038e26380e2a32b10548b5c41b00ca1efa131cb2504c62cda8a9c0610109445e2f986268caf18c42618656a14b178405f5093828e4c7c8f2907128611f762ef80be895309dc25488370fb904963b491de823f0494002811e981717cc92749bd937a302a83fc03127e541f62e293d29cbb00c472e414d834205325ecc60517b10aae35682aaa0f700d49fa50778ed2522283ac6e528bd41ce359944aa0e31774a14445f8dda117a834c3ab24dd13761ee84dca0a30f848e747ab83ea)))) (q (q (q (ReplayFast.packedGroup 6 0x1da40bd4c598b5616bc2088968986f05ec3b4817b0a1200042c7855d0a96496c0d987330afe2a7462c859117f925c683a812e82f751640bd857f12e23204a2c80010afe30da640d4590a1200042bf83e5190251640bd857f12e1320662a84e912d625a261bc68718a925c62048c5482f751640bd8c1a92d34c7425984b908c2073499385ba82f725a4284817b09d20f94000897112e60fcc8e0845b002e4c74259497392e6387c2108e3c92e7109c2168e0892e325a4284817b09d20f94208897108c225ac2dd4971a52605ec20889690a0e14241f28c37085a25cc20987bf0196179c63e857b12e130de0bd841112d2141c28483e5000215ec6408e1f085e32f420987bf0196179c4b8c7670eb249bc374417b8a1200042bf8c2112e2116c0bd8c370ba219bc63f4c378afe3084284897108b630dc0bdc57f02f530de2e893a5083525c62bf8c37184125a6284857f12d230844b8845b186f30dc2e88001083619bc00883f518ff25cc70f842f197925ce219842d195125c628489710a92071c20987be92e314242bf896912e225cc3a386e90ba212ca633c1c5039a4f6c2a449698a12000434389690e9a12be3a384af269214424b4c0010d0e10441f0850912d225ac374496980021a1c4b4850b082215ec0e787590ece179a4b4c00118b912c60e384b10a911a1e287850d039a1d3425c4509a4d614247524577824a1a9ca4345098aee00042848511037a04922bbc0010b0215f439e874d23be06fc2bb87bf188115de00085090e7a477c0de850f07c2163c92d86af0d56319c2be8c7f0aee25a43434c67800214243b291df037a3a9462ec6a70a211426752800124d614242c0857d18ba10246204c5d8b0215f462e81bd037e144c3a684b9188131768ef873d0e7e144c99f8c7e8b230e6411145098b2215f462e800124d6319c28489d3099630ba2c8c57d183114262bd933d03d21cfc3a187650b22043c63f857709da13c425b84b90b6214248d581d698bb49ac0008c5d18e71da499e4b85970a306262ed26b000231cc8ef81c118ce15f42bd8c1918fe274c2678c850c763172642c3e50cfa12e43df84eb09e2104422e80290b7531ce3b4926a98cf00042be81bf23be1dac60c8c7f01962e12343c45d0b75104e31d948e82f712cc8c9863b13ae133c633400198e615f462d8c730b02310c0008c73190a05ec25983e112d631920bdc63b0e8e1d340008c73190a32b44b58c1b12da317c98e84c9099e13a461889d52432152434380cb082606ec0bd80af237532b62c0857d188625ac62d896d0812319490c84e9263932166398c798afe3152639c0010b0215fc291852718e630fc60b8547185a13245be8e8918ad31ce2918ea498cb12cc3df84ff0822071c3748548989348642594b8593a6133c62e46e98dd21bb42dd47138c761efa000cc490a4600043898c3080033124389800108f611fc9c48e29013e2e141fc85f518fa0f8c6324c6b8b8a1bf416f94e080031c4c9c4800118921c4c1f18e2308fa3a642fa83f924723214632c57b12d6397a624c57f18aa15fc2938c170e26000442185270afe132462492ab16f931262bf876b18ad1c4e389845b0082148c389845b28b1311e06584b88e274fc4752458d809a4702000c57d0afe31cc0008c530b0215fc2ad845b189100062c685e5000101062c0857f187d00062c68c470a6a11249c4843d083e16042bf80011c3232dc71c803500aa100c3b7880d24b248b474140018082163421e84492712107c3898001103e206c29047139c12319465640018b0215fc20084030b32000402a87131951319601a85c30e25311e6398ea4986f16042bf8c391892308426484cb18ce48c44eb458d98e616042bf8c3f18e61634421857f186e18ec60b84c918ad30de2bf84b901962df660b84cb13a11636639857d0afe2df461c858d186d2df663983e30b0215fc62385350a7231942c68c49184212bc6358b7d0992319a5bec57f12e215ec9e98b7c98d701042e893890cde31aa2c6c53b0a6a31cc020857b0b1a0fcc64384b10ba2141433781d718d731f463c803518d5321e2e8841498cb16a42308414988f31cc2c0857d0af615fc6238c65095e162c91785a90bfa106c0089389245640ac35d81a101061d62639cc7328d6123c9174c7f8b0215f46204c738a4631ca63cc5c318fe31ac217871298e751cca3f83e7186211f468083c5190e4bac0c18c7318ea2f9c110835718f134061f1946b12d651cca3f8c3108fa520c29a857b1a02397c7414d0187c651aca39804128fe30c423e85390a42213c3cd9491291215e40c081a50342380c680803905c247a2a44c521108a220c33585c3291152460208521108a220c335896b1716170c2bd865b0c4a522637a868aa90751ac91c947f8b0251faa39c58128e651fe2ad845b188551ee00b8029025951ce29c85230b0215ec6218c310a4a1a9c1f98c1b18fa132436687590c76317aa35d3f108c2148ca2cc58118854fc6291926aa75b13fc29a93f10b6213aa92fc27b20e13a962be857f18a520e62c0857d10713a7e3b4858e907b20f440e4e958b0215f404a85ef080d3a2631d84b69cbf18a4315863b0ec61b943ac8b8b8d562e2a722c7650b1d155e41f8557053938be41d88289bcf027c9004d97803a04b26a1c4b1293d341e1359256998f004c0404c89808a) (ReplayFast.packedGroup 6 0x11dc3578f7705761b2c660826b1bfe046420494a301ae04ac65a8cfd05962d1c6dd454382324cb413984af1caa1b2c66086af081e38942e3803b081209ec6b58e710472014c2378545111a203440b87bd0f0a089403f833f0d92377a08cc4af1caa1b2c66086af081e38942e3803b07ae07bc2c385891b22099c13280950bde3a6c6ff8e7108de1964446849f101a205c720878501a235ac2a180530a8a2d0c03f876d0576035c08c812b19f912be2048d391b22099c25788671d351b2e2c486cb280e3902365c6af081e38942c28e710d963a6c1fc8e550f2711bc24f93fd101a1dbc40c8d951ad6174c02f923b17d609ec6c846cb807a103c30282671b2234e404e80ef28651abe20785c91c4919d620f85870b1210946438e408b9316247388421085e3904a038cc0881f38747388049081e390421c91c0881f10246bc8e9b04d637fc20792531caa170424f85c9274633f22e4ccc100aa338c7408d6f1bbe17243658e8e8b93161c2c481591491103e9298e5519c63a042c385891ab211147208e8f093e13dc61f44099d4210246c8826704ca3a6c6ff840f05760b8c1668cfd241e36ea207cd910b0a0fe472a85ef012a39c475085870b12103c6b580d11c82127c2e4803d01de017c042841f0cb2111c712465988de209c9fe45c99ce216141fc8e55093e17140ff8cc1085235e4712846f104e4f1a207cd910b0a0fe472a85ef07b639c4750840f0b8a07bc2a185451c4a4b942238cc10066082c3d885a70b9219622a2c5870b1211bc7bb841f084210bc7208cbb1981150e11c8cc10a131984274c0ef05291026750854305c610242748d391caa0f6c20785c5013a15142848dbb0cea1f845eb82a50b9219641aa93b71ad519d617180370b8a1ec410586af0cea0f546b546af8b8a0b8c01b87b104161e4c284840903a21d3c2d486751ad609ec968822f19820ccc44e86d31d1d19d611c93631981142604e82e3006e34e472a83db081e17140f78d1306be3a04130825b0bd216a413d8d6b0cb2169c3c987b123d2082c0c082390a1119662c385890b96390421c84148a8b0274750854305c600dc2748d391caa103c2e28e250a8a36ec1af8de11d3611dc2bbc3f10a93485440945458a863a841718037081213a469c8e55081e1d243a085451d361c8423b83f1101a205c3f0879b054a11641aa81810769151617185c51bc20d549bb82a48a873a842e284e919fa150c2fb86610c5211b42fb809d033e0f5424b93ff263239c46b58e251982035c0298239085e2d0a2a1cea109d233f420785c50e921d0474d8721013a067c9ff8de51982377c01982d9047a4d6ca624509a7fe3302274c7490e8237fc392826b1d3613962fb84d18cc2189a257c26704ca36a474d440981fa03ec204440f8cda19ac204cdbb1a263a020d9c0fd0cd6139205bc48b009202da0bdc6a70a19010617691ee800314240d98e9f07f605ec2c0857d188206cc2048001024a06f40bd85810082103c609404182f60102000c17b0b0215fc2578c3f000219d433c86770b6205ec28881c50a920e1c2a244af82f616044b0857f0b0205ec0d984d107ca1ba42dd857f0b0205ec0d984d1024a07042bd87690b1e14d42ad8c29095e17c43ac86a7187d13462bb8c3e899f00f426844b1a38210460088b98881305ec4b941b3a8b205ee0bd80010e861cfc39d857b23c105ee00081b30962102433c867502f649ac63386c70a2105ee0d9857d18b6116c00084090cf212c40d98c31082218ec0bd8c5f0992149460d44118cf615eca1484e9078e010c63a8bcf062a1b2c63b4409896206cc2678543082225ac98e8c6508c2116c2dd86af08121642208c4b1099e150c0d9857b12d610422a1c3e507c60f846244411a63a31644b486e90b7611843df81d308221d62267c1b324d512c663c81b3836615f42bf8c530a8e30b42588c570992133460b907713a112c60d980010afe12c44e886c7267912c62bf81b30afa314c2a38c2d01ae17945be41b38a46477c0de81bf0cb212c492d85430a9615f45488c1917de15740d98c1e8963477c0df8591038222cc2bd84cb099e12c42a3895d12b6210c61944b19166477c20f81bd01ae00042be857b170a18ec27484b0916715f42bd852323be4cf40de81bf038222cc4e945438b1e148c2a148438c7631122a1c57d0afe314c9558547116a150c42148b58afe27422a1c5950376150c95581c1037e00042bd857f099a259462b8b7d0c7650f4a1492d30f7d1a1e33b867927dd190e0be86f106e912c625886a70a2213c400a91c10c7646a463f44b18d4e14948ff44118e8a141c25844098196074c0e6857b0eb21a1c1f084110812190c37446878a2a14f4259464392be255c26588b68b23190c20884b88a131b1c00044e9a85219e433a81cf0a2112be6428e5908de38a20bdc74d095e1a1a000ca9902f6000464091df038206fc0de85090b1e156c99e8c370af622cc2c8895d12b613a2459c8b5116613a662c8c450e9a4c742748510988b1ba43ac87bf0d5611842dd4591953205ec0008c8123be06fc284858f0aba152c92d8c37099a132c2c88c450366318c9898c1e988b2fbc9898c028b232a449898aa0836706cc3998590953305ec28480011902163c2ae854b24b616040d9873317f231142c88a98990b11cc23e8e0c92e725cca038c7e9903)) (q (ReplayFast.packedGroup 6 0x612624c16d0a9e0e541114c4583c252d23c4c39b28a5037e3c480de96330e6433a40e58eba03924b3c96d12ce2c64467851912a52c6628b8c4492cf259c28b8b18988b41dc1ef83e124f6112a620c75d079d30de0e5875898672a9c077927a985b171ca244bed8d520cc2273c17706e1101e2bf857d09cd003e0078831080d2f8e2e38d0e975f0b7c16e8fcc916722cc88d4b9ba1ca0b3489b490380661704904820891fb240c1ff88fc954f0f7c1f08f3d154e254a5c2c5bf28312e0e2e3820896fb481c1f74b678e8a1cec36a4b478ec252b24c7c52d06350ba62e5898e849b0ba412647058c161c125a2c5ad0bcd2ce623b918c96331a9ca3a4ad78d4e148ca3a44bb8c8e0f841f180d509752b561f083e30c7612ea395cad50e56414a56ac26504d6437a563c63b09652a6e1a6890095330a9c13a418d831a0c42531d131209a0b448ae4a4994920b7c1264a4994923dbc1648f6294930b1c1708ffc93b31d6429e830493af50c426a49d386920cfc56b49d18be217cc3ac49a58d66409a4c5c6790d39260e0d0934092e711f4239902292d311dc89349658ed2496a4b0c14118b9257634b85ba92af0504288485ba5361a4a3f5c85b0fd522d62489314916744ac23e9134818b032c0628466829f1d942b3858e81ef053c07b939c910b0d5c44282569147171c6b4486981961c4a433d019047a3c8a421c7690a464cf208fd29f023d1f8e3f18843132a01dc4c1484380ea01cc4f247e3956226940388a028f971acc54d47938a6a4f923bac16123b11dc602987708a7714ec0bf4771847631c236dc5fd0a7211a2357c0a50c02097a182c67d09e10ba616682df05c63e2a126c24d05960b74876424d9f6a0b147c7424b83c60e548e74221a5660382102c5b10d3906e60dc80ff009247042f286ae83a72e6c5d2837f166d073e1358b368383125495441b9a4560f9c11081b901060c0c18241b9849634d43c98db51bf60b140dc8e91044200ec2e383e70086073c0e981c103920f24041932d1b1a0d5c132824d040a39f46ec867905fa1a72125cd350f2636d46fd82c5044200ec2e381b91d220f9c02181cf03a607040e483c90dea020c99687e31b1a1edc1ab82650ff6093410283a51cfa37640c0810b05fa4682110ce931a6a1e4c6da82cd0076171c0dc8e9107ce020c36d8dfb044232247468e51049611d417446db83723a441e4932d1b1a1e4c6da866d059a00ec2e3826510c60d5c3d887b7049a1f1c4358e7d24c639442fa87e926de3a32182c3c526e506e61f381b9030636d20dcc6db1d264dec6c681b90f961dc43ba8d35060a209e15d8046860b0c046fd83570086073c0e981c10392011c18282fb19ee376407d8315053d1dd60dc87c70f624dec6c685bf0076099c433820c8373209c9bd8d8d0b7e0f9c0ff803b04ce020c433820d0f6e1fec0dc8181033e06846fd8e8d06ae51920dcd37b1b1a099c2df803b10ce08343da886f07ce07fc04186db1d2606e442181ae8373099c37a81b91bf60d5c37f824d24c63a3473e87751ca106e61e281b890cf0f9c0ff80830db63a4c0e781d30382072415f935d1bb11b6e36d937b1b191b6e36d884388fa39a236dc6db104f48ac69a479387ce060a36dc3c5078e099c6a682bb05c60b3467b93211b691b2e33f82b883570a0491d40e786c20ae2070c0e10356039a357c3c9051919d63ae816d0aa2088a071c0c101c5196666693cd1a89193e12d80a1293519369f281128c332fb49ef915a8913040c24445c98b6a18aa2a2c54516ca0e0c5a24545872e0dfc5f145438c163262297d4750a22075c085934289f3127c32c44a58b6a18921ddc1fb25310d661e3813f289e09d6354833281ff09d407f84a524560f140c1808326f6368c6be83570a5d09d6252922b1a3e1d0c0e083c7079213e46f5808326f615146be8267048e389c1108595170503fe15d84a52456347c63e804307760f1c1e481831b46150c58c8b3b01064dec08b8d7d06ae0d6413a8deb05ea0c0c0cf8dc71c5a298c11b85c50cda077410381850f621e943f0877901fe0a8a2a1c1831b4648ac02183151b8e150c6f582f50105150e2528357158d129691580830a86010c1e283c9094a151602183c509f237ac0c1819f1b460ebc18a82f51b8d150e9158083078e0f1459c84f91bd648ac68f80430a860bd46e3823715a9150e1e383c5167213e4297d3731bd513e69158d1f04d6099471392eb1af912be1e283c705ce0ac2207c1e103c6262a0d7c5ed0c31046608c922b1a7504660d78e25081e0464720440f8b0e162421c8c86823306bc7128e7124a6395424f81190b122d9a0d7c1af095e39c20d7c40f198219d42e38119111a06bc40b823d0f76377c43982bb0d923a8417182df059a4de467e44af8b0a1624236846f247e3952207c0ef0b9239c42c494071c82171c01d81191906160c2c3857b0b0a103c72a8d39258a48fc1fc8d910bd211b474d88a307da20444378c8b0c96193c326935508923a3c25789d713b213dc27c86db10d214ba257c1190b0616242638b68881f17247388589280e1e4c72044098036331a08cce7108121b2c66081190a863a6c357826b1bfe12bc72a840f1c4a11dc2c38589093615141008239047a35ac6ef80d105ee39043b6c49f175d1abe028805316fe35aa2a2c40f1c4a12bc72a85431d36) (ReplayFast.packedGroup 6 0x46cc49d92f111c9003e2da84d103120eec13980b105224bf44a483bb122e0dcc12381fb09ce062413980b1218a0a4497e88bb02d61bdc30381fd214e1b744608835100e1ffc3c787a70fe209dc96a835d036206a4080816f03f607dc7f481ed12ea22a445b896301ba116c0198053001e42f20c4c3bb122e0dcc12384e703f61724862818923450dce111893c82d7088c45d8917077609cc0b583730ad2183c36189388ad305ac27381fd03ee00940fc80170ad2172480e90eb210e458c0d091a324023ecc06b8f2b0596456c31a91c7228d15a6111837302d6139c2da856909a2458a2b4c569127d0dce0b584e7122e0eec2da81fb048e0dcc26890c486e70eec139828b0313245c27383bb048e22ec30780ef016222c445c88f882d7088c27388bb122e0eec012801702d6238412380b501de22c445c88da82d7088c27388bb122e0eec0fd88ab126e091c0b592f121861fdc3fa87f10f521f6c44a81890d6e22bc4a6867506e522ae11188bb122e0eec96487ff0fe24bc449e4675802e40ac434437384ee2512111c4e7117607f40fd808506e2232c0bb88ab044624c433a88de8447235c0fe81fb06e61cec1b88177010a22ec111854b2556232646488e6844707f40fd837102ee245c1dd88ab11761d740b383730dae139c0fb81f90446238c46d8219119d238e97481e11179235e0fe81fb06e205dc468c025002e02d2464c55112e922ae0fd88cb125a139c48b81f703f222ac46483bb043223ca455c1fd03f60dc40bb94bb03760dcc39d84990b2a2522273c8bb122e07f40fd8397074222ac27388e29177245c0fe81fb129e22ec1bf83951286139c47548bb91a222ec48b83bb03f6242c46b8219126a232c4a1824711bb22e40778ee891af245c0fb85b503f207ec7ec905904ce134484348d19aa20eea41ad1e3116d1ebe0008df48ef30eec139828a87a7235c1e944fb877609cc14644ad8b0220d43d7877909f612b2467d05904ce3f62465c1fd03f207ec1b983710e8a5152464d0591fb2099c84348c1877607e40fd82470716416245fc08103ee07ec7748ebf04ce198479548b983ee07e40fd905904723fa2458c3bb03f60e2c1238ee88fdb08ec7f047d986a21cd60fe81f917d9150e06b8294889f4fd41d743e38ca24ab467643bb92d624942da83e30e6a1f6497081e90192189c1dd873f25564aec8ef854b0ab61fb42a180ef089e22c44a6890f0c16253a458c8b111d2260433a897691631d7c45888eb12f205b411148b18c16237433a891a8a87236c48488f311da242c48281dd0a851fb61bd87ed115a243c4718389126d22b645688dd07022432456c37f072a2382455c90f129e0e2c49b47ed83fa07ec1b88373038e1d1c1dd47d987c6249439a82948f4316bc2f34735804a005c14492fd01690f8e49283e312b51c163b485948e07073414343e3a34616d4381802508ce0a2406483bb0c521cfc3a394bb01de4b1c958933d07c6113c382891f0c1e2602382c60d0c122482227c1f703f21b4c77f43e38b6a0094233890911f624141f1844e8e07035432383ba8d8702c414546b78eb61c12042c17d01091a863208286895700643ee821485430ffc41a885109561cd4a0842298452168c15046358b8e10bca6a40078cda001c34845b786ea0dc42ff938a8b6709ec14645ad942e182c50c45158d6e1b0c3ac44bb83420f9604f92d887c723e448486091215044e3ae8703079d021e79e8113010e10b42118f3a87c3006437586ef2885044e0438f2f084e3cca043c42b086610c48b2408583fa07ec378837880431454294401980420064293896c8057400c802849f200d00662d691c90031009e2e183ee8043259c619401987c617941f180851202009c08983e100420064043802a87c3233c1f0892f116248c414489511246030c31a821904f21f643f686a112aa2b5c4ac43e3968a021445c907712f9021606b927b010a17940428967154e149c4be43df8f1a0f92042c953004e006401080d7010a00ae4b38aa7119e0f7c1f086d30f41009e1f18113097616dc5a2802718e2233c1ef842508524462013c0210b5a08cc14488cf0056009c2d9801911ee24bc49182192522244412f8fd70cc2539a2dbc96700da16da25dc4bb117e22ac4644113822600644b3802107c6021c2dbc6d3154d12ee25d88b100e223da25dc07700e622b21f2c80507990f8e2f2896e822725bc4a388c10b6e1e945e184bb24f60f841f281130bca23bc1f188cb00ee22ae03a88aa9197233c1ef83e10f433c2c62e8f0c87c723244aa813b07c516de93d83e107ca044c46785b70b6616b409b81cd15aa179447783e311a222ac46588c900ea31921f1c1e107c601dc03888b087c7233c4b383df07c20f8c7858f0d1e1e05943d0878d18ba254424f91fb116123be93d88cf07c222fc45688f711fa319a460cc7507c248c446780210032230448c88ef122a1794043891300ee319263ac5e507c20f9408980190042021c948923101ae233c01385b307be0a24330825f17862a6c63a88f711923bfca6c806f1fb6136623e9259101e20ec26c4c7587be31c42128fdb11f931c646783df07c24454217912098cf01cc7864c6587fe3c3262ec4211e212a6ea618f18919f2a6c4674c59883e179a315c7190c55314e335868095372a6c4a347a58d520cd20c2c7790f4a))) (q (q (ReplayFast.packedGroup 6 0x1d043638724919b1d042c1858918be23342638c4291b337c46d5819f059633aa1dfcd290a5a34ca061c3bf0186518c97146598b0e161466f8d13246a1962238c4710b0630c246ace8b05c634ca468c8d11a1233341668cd891a34f346e182cb1a89233e2d8862888e3233c468847108ea38546bc88d491a32344707847b1c9923466bc88d091af19ac3368e1b1a26369246ac8cf11a3234423f84791c99234672d84711ced233e2c28589247d23364ea859313210a860ef82a08abb157495548cb91861b52464ca7d150d010617b80408c3f187c1bc48c7898e317a462c03d2619230e34c837891832694838931e917f179460a48bd8336022a45dc10905e204c245cc0fd09c5216e2e3803b10b522de2e184810df21dcc1f846ab8d56050428748b1891e503a2a8ca770aa22eea2cbc5170b2d22be1718f88915b1a9c36a48ab82764832454c7692575229e06e88ec914b01a49f3489f8bc60de244ad01f059e3fda448c0d3005921068388ff10bb920d6024848b08720fd2355c50d263e1aac15a47f79eae45f421791968feb427476f842f211d1fce1f086e902fd1f9e3ad860926490a86060813b00e6037e15080de8fbb174c0fc86c123c250a42ff83788fb700c455645d58baa4aba00cc01912b9133e00c84ce8dd3006437447d980322e2a3ebc019247905ce00c81728fa700649d547c180321f723d5c01927a51e9e00c92828f47006496e473580324292396c01928851bde00c91448dbb006498e46b780324faa322c01926850aa600c82a88c7f0064914463780321912156c019055916ee00c86368b73006444844d78032494205fc019017d118e00c91b8805b00640164379803216ea10dc48d08c5005e0148017026107de22d81a881bb009448b40858b7e227a012c779010a1bdc1dd8273001e009400b828d01ba19841d783b9017a0de497086b70c7e24ca042c3bb04e607dc0fd821b051a0a2c2dc84d704321b7404286d31fdd1b7628b87d9269624ca042c3bb048e135c10c85b904e60a3414580dd010a0d44007892b075224d2042c00f0dea0ed404287d9125a1b7446f44d7801e16e417b82f506720eec139828b01ae0a3406e864b04360aec0fe81f7004a07e40fd8017047e3f4c7ea8fdf1ec23f943e0824701f619b43d382a51bb602f43f3846d1082135a2dcc21b0e5a07dc0fc85b91fae1cd435b863f069a230a2dcc3bb04e60a2c14680dd0e5a003c10c85b9075202141bc86b711be24d436ecb1912610de61dd827303fa07e42d781fb06f116e61dd821904361cb40fe81f917da0eec0fb81fb0d6e24ac4618247069a3f9a10dc3bb04e60a2c101872d05760eec139800f03fa00940fc81fb002e03bc3d182f505ee0a3406e80bd0dba1f4c7828f5f1dc23bdc75a85b90cda086c10c8249048e03ec3e588a50f551f4e23683bb03fa07e40fd82671da63b947558ef9043203ec33693cf0fce1f8440a88830cbe226c77584951de916e61dd85b903fa00a40fc81fb1e0a3d7c7708ef71d6a19b410d8249048e03ec3d591c3114e3d5404284f28dbb003c17a83bb03f208e43e9824704ce1b747bd81590da6428a3e9c1f903f63dc43e986d320c51f4e0ac88cc8f4707dc0fc81fb1dfe099c3d18239047a539a3d1c1f903f63b9c11b8ed28e5b0eec13993828def0eec139828b077609cc37b80dd05191bde00c83bb04e6003c14685b903fa07e41a983af07721aa48ea833703a22fa236ec00f06f6231445e88c7075202140ee88d911aa154464c46c383c21e8a1bcc32f291a07143a283788c7f0eec0fb81f903f608641a0863e8d6f0eec0fb81f903f624b44638219068a18fa33ac83b09a918fea738fd68393072461b4639872e3102308c37b1491181e8d38cce8b934fec00745b580762e0a2b5c3511531039e08880e6816f027c05b4569813a0d92257c109095d13ee0008cee89cf000470944bd800232c21e9c0011cdd0dce0008d2c86bb000473a42918002392a13bc0011cc909c60008e788447000471a41ed800239aa066c01904e60eec06641b187ce278a0c4c4bd184905d631f8c4682c70d240b140dd922e037400781a501624d344af897f0c1e05d43e988051292003c1bd875d07a505d6007837b077609bc138824712520e9c49f40dd877603743bc856b02ea091c48e41758ef215ac0fe9069127d04062df861081bb0eec139828b03fa41a400783ad0ad61d2c494800f06f60eec49f894912c60d1c13b87d70f4e1fcc3ff83d3079a1cb4967400f8776007c00b81b102ea13ec0c48247001e037445c88be801f040400792b1120d06c60c48101001e4ac40fe81fb0c7206c449e41898202062400741b186fe25220d4c0cb0f7d0626958891c8203040400788d125c252ea0bac00f03fa07ec31c893c82df00046c4416b800236ba080c91d020207f40fd800f0c720eec123893e820324740fe81fb001e18e40808937115a23440fd81fd001e18e406e88f08203239c1c488d1120e03760fd88dc801f0eec139828b02d6152c1118917077603749a6800f048e24f2007c5b5122e189c007822309ce22ec0fd90c50c162504474894d02ea4cbc96440dd8446245c1dd8949127e091c08088bb001e05ac464816f0446139c06e891682df003ca5d410189ce22ec48b85b503f6189c862860b12f503761dd875d07a61ffc3d387f104ee) (ReplayFast.packedGroup 6 0x237c4708cdd05a23382470c2d705ba371246fcd19199a0b4c68e441d8b0e162420e48dd82b64a1246dc2d91a290b0e16182bf1a8910762e8841c91b313dc2568d4926b12336466834b068e2892466c9ed06922b92444c889197e109471048c99a6e0b5c67c48c78ea632fc2148e6c913b336c71d44a38946381c1628dc2911310ac2118caa90e3174c2f347538856109c65946df8b0e162464346599aa608e4652457b99a208e46464559997e325465c84ad89ee486a251c2cd05be3682238c5850b0e234466d88d519e9111627b8c20886f161c2c4843d190d0efe2e282cd29c90ef6335866d05ef0bdc69943ab8b0e16146d58cdb1c9d0d6e9ff8cae8603161c2c28dbf19b63a1217bcd131a290bce1678cfa840b232454940b381664efa071cc2d0b8e4b7ca2840db84263462059c0e301b61a6c17b820501c602cc0ea81d10386072c17942058756038c3648589280e0c04669820501c6036c238846d0b0630041ad83470d3603621adc2170ea607546e48dd31b96346421085c728a220343b7828d1c920a1c69c8dce8603038c06d858312d611c418082f70d3603641ad8621003230042e983471a9d0d6e10280b308e2152c1ad43ab81b6152c2388623040a02cc1adc49b013e4ffa180c0e301b602cc0ea81d10386072c17b869b05e71b1c06c812f1a460bcc1a58dd885ef1b24071420581c607540e881c3039605c410293631a460bcc65f8cf902ae1b246ec42f38d920bbc66e816119190bbe0ac815b193d0bb612c83ae8537127c729420581c6036c059869b025d05c62218dcc827b36ac6d8849f1b4d038e3a087490a96036c071872081b7036c6a040e38166160c54f860501b635043a487410a961c942c184710c46317c2c48583188618c41bd8c0103ba4ada06dc0b30b062a7c2c185851f1903662c18bb88167160c06c8bb9027a05c40718e6101b611c405988db05c60b6c69491f11b9d038e0b8813d01b6036423880b311be060423685891a7222d496292530b6246f493a820501c60a6c07e8d8b04ce3a12071c0d908e202cc8de81710b1222d469f8d450df2038a14dc0390b8e514440b879b02460b8c9e882671d4d08167188e1b1c56348437c907c82e3236c180813d01b211c41bd858302e2124438d869d1a5219ec46c8bb882e3236c180820501c704f406d80d908e202c446d837b030211b42c185850b1227546218c5b18c215641d5886117ce300443886df02e2038c14d8d291a7e4b1492985e902023482102c8db060204f406c88df06f6160c37a8205258a34a472d826717723614a0e88d8827b04f406d80d90b0616145dc8c5b0a5a0bb4177804711a90bbe023865885db04f422688db19c60c041df429b86f627545dc8c6105ae0b2c1d58be718020d6c0f1932f079904f606c88df0b0623845dc40db81b2239446f88db0b0a036c67a813d0602333414d8ceb0a5a2edc1008b088537162469c88b519aa099c681413d91ca036c67a85830b0a04f446e8cea827b2394684854b0e921d042c18589116a340c390811f8df2318206dc0d908e2239405985830b0e16146899235237a23445dc40d98b06161406d80d918b5036e46d83ad1a81036606c88db03a20bdc3a782ed06660e9c23880b106f6160c2c3857b0b1227546008be7188631545e78a5103be0ef43ae91e302e2030409e829a81b3160c2c382ef0a52239408f8c6d05de236c1d383ad08e202c41bd85830b0e16142c48449087a32346788ce713aa30045f38c4318b6315463080d901b61d7422291e2823f0bbc21b811f007200c422184a31955047e21b82f305de236c0c0847108da047c22184ac823f107c15d85870b0a197c2e18817023e1e6c09191e901ea23ac27682e51bae11240ab8cb8895b0bcc70a88db075a11c405885830b1227546218c61118e1be43308e2a894731ec17788db074e0eb423880b106f6160c2c385850b1233cc70a8e0b13aa30045f38c4318b63154630875d03c6478c0608445893e128c0b884ad0ffd10de6e682ee85e70bbc2c18587086e1e5c40984450a5211c4236841f05e60fac7184445807200c47188445199110de21b82ef057606042c18587024600e429482f31c6110de2c3858501ea03f42768e8a85e711c42c18589091610dc7308e7b1c8e127c62142ef8576239c46d82f305ca11c42a588e5016202cc0c0846d05de333468485c511d21a44444881528a233948e088cd19e10bbe0c0847108da0bbc475889d1a8a00dc0918797102623b471885c723f923b6238854b016202cc0c091c11cf623362f288cc913b23ac0c088e911da048c44e8039006e32449b18d2091db11c423687970f32204c444865f0d223a8c2e28d3f092e3482475c5870b0a03d427693c491d31994335866d24ea36ca177ce971a6e36dc2e2803701f619b417748e78e821d3c36a48e5833e236a471c013004604c2470c201161522ae0f088aa91b7238446f88db1bed237e2c18b6e91b7236c4718d410e92160c1ce83970716239429688df17722f9c69c92f691cb160c2c28c0691c723842a581c30396069c66f8e6691c3160c2c48c4308e202c42c189d5118e13142f28c1a91bf160c5b78df1072e300246dc4710396152c0e187490e821c9c24881a719be160c2c288db1c9a399c46ec52d18b5236e0c0854b08e202c43a487410e4e188c466854b0e92)) (q (ReplayFast.packedGroup 6 0x70c0e58cdd059215646ec461380361eca2bdc03304724d1a2acccdd19be375c01980db0d8e10dc8e68de91b963724335842524050b260598119245634643a0874f0a2e1b546958dc509c6372416480db016604643aa826b1ab6378a28fc5c311c113aea6386650cd613ac6eb44e381660fec08c44a381b62842238c0fb01fa0eac23b8e8488cb339467584771a050b2620f86df1112232471f42c581b632ac9018cc88587344c6bb411787ae0f6470540db822e0b1451880da8583161c2c28c9b19b632e206dc2c9104e196416180db19223334124c1591a45036e16180db0cb2209c2c3858904920b040688d23277e05642bd42c18946339c1718e4681b7128c16282bb0166046406d92a708e1036e32c88270ea6036a124c4a319920b8c64640db858a0aec0598119254e092432c84ad0582209c271855909ee128c08b88d10ef6184c06d849f0806014402a851e81b7045c05981190b0a162406d82e319a233ac2328bc081b7128c05981190b0a162406d8e6108cb006c24384648ef7128c71882e319c9184e3098cf08ab313dc1fe858707ce108c2258c168a3f2f042ac40db8946045c06d8dc3178235ca124c2c5057602cc08c92a7103e216432c84e3104e128c46882491a1233240ac842b0a3d0926162811705760b8c2e2866b191a09246748cd08493015401988230f761dec41081ef07b2172c11c8787044e08242f482730492517466a44e38cb20b0425182c5057602cc08c8d45077a34cc27b88d5103e206c27180fd254e333246ac659104e324421582c11a66036c68a8117057612b46748d0c9193107c36f8caf0862382a32cc0db057602cc08c8db70cb223c467c44db8066136c99d4827904e1c72161c2c30589209e16282bb01660464953882719f2128c2c4847109ee501c67348278582128c2c488d50cb2501c38e84f71c8e0b8c692471d8b0e160c62a46138946184a32cc4a31d2e0b8c69b46139cf60b8c69744dba48a0b1a162c2c509471b2408b42c5904e036c15d80b302320b146a28dc31c0e0b744788d08883b02cc08c826b04ca3a9c6cc85f70932184a164c6d3022d0b1608b82c505921b4c6fe42c9858a036c6d088271a3a0b8c670810905764c1416443dd80be2f02164c2c50166046416483fb1bd90b2616288271a3a3294218907b101a1ef42e280db1b42045c1648313063a354c32c8053044a35449c842c9822e0aec1a942c78066014c11c807e858b209c16f82c71a420b8466680db1a2a045c1ee841d101a1dbc1628d0d17820044164441d81b6345415d80b3023241ec648803f034220ba162c82705be0b841ee82c5058e33341648517002200fc20e8d25282612b21eec1170da634da164c82705be0b8466680db1a2a042474342c785be0b8466680db1a2a042415d9330858b209c1608d331d160b7c6fc42c189b6338c66f8470857b344c6e14117857a0aec08b8de90582371416f82e11a32493466e42c1857a045c6f488271a320b8c1618cdc841f008c1304117857a036c6ce811719ba072c0ea81d103861b1c6ec867b057602cc08c85830d3a1c746e288df23f20bbc514838f16dd045e15e80db11b6367206dc2bd022e0b2416382c5041e1b2406d8cdc841f083c6844117852e0aec1608117008e4ee208bc2c105960b3c14b82bd057607540e881c303961d3c08b83331bd234643638dd907ba353c25188a087bb0af415d91f9193e338c6eb88c907ba372a464c2bb083a128e00891bc87bb10ac46c4117858228c408b829707b90b0614b82bd05820b0c66e8a3107bb1b24468420f9bd2083c6a242c3816604640d18e9c85830af46e28ce10582128c1078d1c85830af43648dc4857b209c16182bd0d8e0b0446442bd85860ce415d80b3023207443a782bd11e20cca160c0b302320b0c67182c1067207442c3874f0b1223dc47c88ef07ba0b4415e8d2b1bf20cd427b80d11bdd0f761618ce311ee0b0447c88ef05ae161c2c483dd01a233d427b8ce691f3162411d82371a66324427b94071a4923de16083470696161c51548f384b20dda477cd3309ee3772160c2c1058723bc16188db82120aec059936d02310b0e16188db1b850b0636380b302320ce415d81d10e9e0b04199867b11e6045c46f871d0d3923ce19c874f03a20b0419980b302320aec47988f1199923ce2c3858906721d3c0e882c1066a0344199867b05760b4434e80b30232338c2c3871d1bfa37bc6fc84f7160d0b061608ce30b0e162415e83dd01a249dc4798cf919ea339c64684f702c227ca479c2c1057a0f7493b833919c6161c16b8d371a66377417784f713e50f7666882d71a190b0619c82bb016604641ee88df11de1c7416082d7057e23cc66c42c186720f7446f80b3023223bc38e82bb199a0b0468a88f38cf61a72477c8ef1a8a0b6c66648ef85ae0b6468443dd86721d3c0e88217066a07c415d80b30232160c2c28cdf057a0b0c4778437239a23cc16c82d11d16370c7238e311c0e0f7408493210b96171c0d18cd7056a0d7c2b985711d4e19946cc86f508da17b4133920491e70af416180b302320aec68a88f182124db2477c3390e9e074410b8335057a1d0436a48ed816604641338ea711d7126438f9300857b0ce40598119235a34ac9a78d15057a3472472c2eb241d238616792968a9319b42e185490cbd06be13381ae91bf) (q (ReplayFast.packedGroup 6 0x501c0b880b3023216141ad82a50602369c10d83ab027a392416184d31a950d6e40c876f0b120474a0381cb02e202cc08c85870b0a0a5c66d83011c76086c1d5813d1c920b0c2698d62853703642e181cb00720fbc40688190b120474a0383bd05360a94124813d82e2161c2c283ab17d604f424f889c854b03640e580db03a10a6e06c85c3039600e41f7881310d6205c3cd880d0fc2036c059829b0cda147c07d8459054a1a4c0ec931a853703640e580db05363d0217bc4550012101214dc3bd01b2170c0e5803907de02cc08c86fb09d60694161880f1076205c3dd80d901b60bdc439860b0b120474a0381cb02e201b469c83ab007a0274045835b01ae0a6a17bd22b05ed0ef606c81cb01b61732161c2c31b150dd605981190b0a1624753821b1cc10b2674b8ce31cfd0b160b880d908de11f405981190b0a162469f821b1a510b066928cd30239072e06c8171023a036c2c385850b12107c210842d039632ec71f86c71c8e170c32f85491026369c4358cdb1baa38ea0e5c5890b0e047420f8cbb02e2036421080b30232161423e846f1c86086c7194171839639b40b881cb1b9a39b20e5c1cb0e3a13dc73381cb01b2108c06d8ce319be344c73d8db119e2074633694c6839704742c494071c6d036627180d88173487405c40d9823a036409a8e2082e3112408e41178b56179a06cce150b120474a038e0b022e05c471888d701b602cc08c81cb093e383c69c8cc51afe38ac0f985ed0b7a074406c83510d2249dc4418d570b96169a0e8c1710a2e239a0e5c5830b12310a0e1c4f702b6284a0b8c4e30d8e05c467284e31c42338c70d8589023a501c70584f70d92372436480db03a2161c3a78bb517fa2934178834306662f320b8c4e30d8e38846718e1b023a161c2c494071c1613dc3648dc902b6293208ec0b30232047416482c103860ce43a0874f0daa072c01d811d03860b1411b9399058232fc0b880db19c632e499d880d102e21143cd93c92752326c64682f101b10b1608e80b302320b14164c3fb19550b160b881cb01b6228a160c6c71b9a05c408e80db1992110c65582c119be344c64688e9298d0b0608e8cc902e232e433582c482e3107c6e6811d059232fa08ec11d083e3734160411d858205c49c48171058204740e181cb047a0dd41de85830b0e162429485e515fa39ea1dec0db0386072c11e8c2d0f6e21ac2e385850b0605c405981190ade1bd416085870b12075429485e50d1a2bf433292751ccd0dd62c2858302e202cc08c856f0dea04740e181cb047a00cc06d8e3111ae17149cd820a82e302cc08c84990386072c11e80db08da3ddc0b88033023a38c42e2820b0f6a21bc3dc8783058202cc08c8e2b0492383c2f584371a0e382c6f680551aca069490b8ce5237e035c3d9417182e20b063a781c306721d0408e86d483ab19ac42d411d8386072c11e80db016604642c1858503aa047427186c7058238847bb846d034215c208ec1d5016604641ba83fb02390dd62c18587083e14a4160411d8166046467181c3039608f406d85830b0a0dd42e38f7708da15bc2b8871903020924232815708e204721bac1d50d8e38820eac3bd0a2e07540e581c302c20ce4059811919c608f401980db0b061d3c2c284a3168e15bc2368f7707f6036c70d837519ca1e043cb93a8877b145c0e18161067202cc08c85830e9e16142518b47034215ca1bac7710eea36e20e5c1c3067248ac05981190e92072c3a78c91077a34dc0b0841d199a156469584a31a3a2d1c1788375145229541c18a228ab30ef40e1833911cd10769158c9100620ef469b81d50386058419c80db0b0e192469993a90f2a1dfc3b888ef14990ef69158c910166046420e83fb01b6348421b86c71a4a351421283bd298d10769158c9101b6333421b86c7239a34946a28d21077a1094a014249816604642c285891b35070e0e186d304910a6e24f84d48493092414d841d09c6388220ece6d058232fc9158d3701b60f9c22583fd1b5a08e420e8f76853739b416086df1c7e02cc08c85830b120bbc710841d0536123c729849f18290a6e2c28589247e0a6c606441d8b0a1624236846f27950b0620f86df118e38fa124c1c304920b043648cc885830b2420e866d0cd60b0220ec689016604641fd82c48593107c16442c5a4563244655803b05890b2636f8753195d09260e182c903aa48ac06d8749039603641a882490ab2167433283bd0cda19ac2f1841d0cb205642bd877b1b66358c0fe82e5124e4f8c44f801d11e60ae23bdc5870b0a344c279939f1a9519662c385852491107666f82e71b65092606c81d5245602cc08c82490cb20bf42f28d450382107232cc6c91a11156627181d52456036ca018d2100661714348888b0f76082c11c92bd1b7113ae6fc8d131b41107606d8e3111461d5411c841d1ae6381c47685b31b31036606d80d88593075416442ef892a0fca164c5831835075620f842b08661b7c71b41c383aa07440e181cb193e0b2420f8dcd1bb210ac36f8dca8593070c0e882c903aa161c0e584eb1b9a376447382ef19c628d46eb86df1c2d13ae0e181d1059248ac68c80db03aa161c0e585850ab20bbc6ec84431b921b1c2758de88ab315642718dc88c931d043a78ce30da9156606d85c70c92375c6718d131bd2147c6ce42c9a456346464f81d503a2) (ReplayFast.packedGroup 6 0x242616482328d57487c35549078dd60de2241c553090524164d78985068626b20adc8df1d6a056c7ab410f8946043c93647178e2e072a480c60f14b91ac69998d308d5b1ac435683788d8b17f40e546b98d721b140e548fd8046052247cc3dd236123de386871503951afe35f86d1039523ce34186f2914b22944798f1f08423c72479c429085e44f205fc00f017e235a478c15b1d5d236e0b088da91df10bc8ab48ed89c60c2a474c07b2909239e8858f09085e4412285c0690a1516de88591091c92441a1edc09d0b6e096a1ecc3d907b64522470c89d0c4d237e0b081571f95237679388db82ae3eba46ccf09295e443204dc09b28e10aa6359814709a60aa211ac217008605f4231823491af1a6c3b0872291ab1d843934173846605cc231817c91a316fc23e81c793ae22320d3c1c7037e069a445c8d111162a1a468c397072a2a4a464c19d032a05f22cfc03500a6167a17bc09d05ee4c62463c8231ed5167e03e8b430efa16642cf43ab907a135217bc09d05ee065c03383aa918b05240be48b9a2260b8c7c84675901e127c33a47978f2e4572452d14b1e4610948a0489d8f560b0a44ad017093e4052445c3a117e50b6e16d901e91130424016485b81e203a40be446b8dd211aa405c80b1351209e03d82c290470b5c16d904c903f1bfc37e919c90172d742628b688fe7171401b8cca8fbb17042e28fd08ea32e84509834317291d0e3a887430da91ece35394768f2f0b8c7d5479585c645823c0c3dd0569007e00e801f0036177c3f9477f97562ecc2618bbc88d717f4235477b8a7e11aa3bad12d22161bfc897421984321d741a08759969e0f0a3a9cc51098a27720b8c6e902e11d3e1e283e103951d2613390028a17142c9844741a232056c7db43bd83ca0ef238ec24d112a3d9a38cc42f1fb51b7e5898af7098626746238b048d97171ca28468d819a0a1a33fc27b0d5d19f6033806302f9196e33588b886d30da40be4659a0e613ba327c5c32541192616794008c7f063c0be462588ea263a051c0a302f9184e17187548b7316e431245d58b8a0b2c01b936126ea222c3dd93ba8b9b16e488b45a18b4216ae2d5816102b23d922d5cebd02b63aa22d0d4cf1d9516262e08206816702cc452458781664c322c2c0b31189160e05987dc8aeb02cc2ea44ab816612aa28ac0b30a2915ce0598af08adf02cc4e8455981662762182c0b30609152605993108a5f02cc8ee451f8166193a275c0b30a5d138e05986ca86b302cc1ac44d781664f82269c0b32941128e059867c88e302cca14446581664b2a11ac0b304691166059928a886f02cc605441d81665132063c0b3018d0fae05993ec842b02cc10a43dd816619fa1dec0b3266d0eae059863e821f02cc087437581664c3a1adc0b320890c06059924285ef02cc8c042c9816649ca162c0b3249d0b0e05984d6858302cc8f042bd8166196a152c0b32449092605991da843702cc8e841d78166474a0e5c0b30eb105f605981d682e302cc33e940a827b3fec18a8fe0823310a408c411d9fe24c2a08cc49f00aa202c26a40db8166229420c40c5816607e438487110c4249cc1bc40a5816649943578601014a07ec024848b245e4fdc9ca91d7018a4d140be81e520a24cca06cc5a108a902ce124813d01b2047401e80b3023203bc309921281b303642e380db02e204742c48ceb280e11bc67394510842127c406876f103239245f58cd109a6335209ec0db01b204f42df85c3039648ac66641cb816604640d0922b0166046469f85751a8904f60b880d9023a1624a03813d08420b0209ec589023a501c124817101b204f402f922b058a349469483e9093e203440c8beb16fe344209ec589023a501c0e5813d0581072e9158d0c827b0924915817101b20b1469483e9240e392206dc24901b204f42c4811d280e072c0b880db1cc2391c237849f057a3a5c2248c1281b7086c07e80d9039600e40b880db01660464152847d08de396c9158575058a06049de933a854b1b1c06c821b0b120474a0381cb0072036c1f5880d102e1dbc422879b054a394c71993a9095a4f246e78d5d07ba36aa152c0db01b200e410d81cb07d6205c3cd8589023a501c15293a9057a1b246e542bd81b2086c01c81cb07d6203442288190ede05c427b849f05ee22e2152c0d90072072c1f5880d10321dbc3638589023a501c0b88e3f093e39245f58d6709a6363a14dc49f0805086e09e8589023a501c0e580d9007205c406d829b043616fc92c880d0ede206412482a519c638ec727849f1c9217ac17b84551ac60b0c00692770d8e36cc18e82c911ba375a152c24901b200e40e5817104364964406813d0536398474582a50579086e09e80b302320c041ba821b19c633147424301827a0a6c0e580d9023a0c047458d131b860a9440693fd19a63512152c0fb02e204f42c4811d280e391c24f81cb01b61dbc3f088191c920bdc6b982a505450c0609e829b0b120474a0381cb02e2338c71d849f060220343b7881905ee0d6c1618db285ef16942d182f68603338c09e829b039603649fe922b1a650b0e07d8589023a501c71d81cb02e2036c3b787e11c920a8c6b182a5862649da14dc17101b211f4237824904370dd46718e4e827b05c406c83bd027a11bc12482a5075504f614d80d90b86072c01c83ef101a20643b78589023a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa242ef9231023212a404f81f9042e49a423580430d520852407c76724d2197420e4675947623d2254c5e50232135413380ef246248ac06b82890d5e23d425486750086325c4bd80fe8ceb035c91585e5246203bc08c84d505121abc47a84a9013e177c33a865d004a11ac29782c1058a4d2c50b89d112f919d614486af0bca027c13385df2456286432e802508d614bc162934b298608dc57b44a98b82099c868897920c2432402a82390951135624583f28233099c077826b0bbe17943b3864b01ae03a4144865d01e2135408c81f924d24b34354841d0022006c033867d0e9e007c9b280b103260fd485f88a5123d1356021937b1b02360c6c38c97085228aa08cc65d04ce03bc13585e50ece48ac32580d709aa046436386bb0da6258c33a880f11f6009450b83f308da02c449e8a24942f1704133905b215e433c16c94d491f719744b1883b81de1794915929311e9203e918826b04ce17943b3922b29863bac56a8ee9143208dc1f988fb016224f233ac2672526432208cc4d50cba099c077826b0bca48ac32580d7269619d4407883b00662744949905b21024224845856908e604641628fda9077035c9498f311dae28ac797480f901e2744949908c901f4a4c799467581de17942dbd293010d150678f84271e4d136676f84271db1135632e80ef2456192c06b83e70076135436386d312c623d426c826721b642cc868897900aa1c3a26ac3e70cba0a2407792310bca192c06b934b010e135423e81b113a2285a26ac3e7010e09ac13393fd102e203c3dd883b154e135457b82010b6e08f411c8675271615042ff82c520dd19d682e849f20bd150611c823d26ca15a41af82c1058a2a942a090668b6f0f9c04393fd101e20ec26a880d0ede00ec33a823715aa4e2c55685ff058a16da56aceef093e3bb2556d3650ad20d7c16082c51e36501477d4aa7807609ac2e0826724562a9c4e8909520c2420c2548569058a5362553c26b12f23c8c9b2856906be0b041628f011ea253646a349ad9e9e26b479b494b9296427a54cca9904ca26145499146953343348328a938b8e08e4a134a8fa2be4372395d0d904ca456a30cc61904ca1cac86c847b21992a1e3f98fc49297252c8484a8594fa53248bb8a8d0b8e4e4253ec1b11e6d29ee84b909b14ef127c26a8e2f17d513e627c9146935f3d3c79f8f37135e3d12101ca5d00665324101807d0f0a205c9fe916922de0eac8484203840608e484890972136127c0e34a5d9dc23cfc1d58f44949345dc8c28a8d213e3d3c2e38059168525b67f682692031225675f9013112a234248fc1f901ae247c0e481731dd242e485d896d217928ee14486ae946f3f8481a85ef207d28d680b85ef202928ae23983aa944b467c82c90bb075642f250cc0ef1da50eae724849f075519d676b8ed91db600ec33a9258942f423423b9098942700cc83290d321aa08e408c49d184722bda2f7c5ef13a1260620d8981082927ce7f389e384d23ffa4efcfd304d23f624ecc5bf0df240f24e8c095093e4e9c72444f989f2099486990d508de26be24f89ad93ae4ff227cd0c5229e13e48aa499185b2485a4c7d0b704ca44424c2d06504ca421a3e7d06504de08e43e78ac129822bca4c0d499091e21a24bfc0ef1ded1c3e11e82d929a105ce10b804302e61c3ca0a497b80a625ea4bec26720ba539c02a823d29c525ee11c94e28e1f0d9c24d870f076912a65798ac1168611dc25449799de2099c7634975a85a099c778843121ad23d6a1288f512ea25dc214902104ce431a4bbceeb04ce3b024bacf37085245a247ac42f08423cfc76182671dd9009601288f492df07ec20e85ff12dd24a6494918708663cfa494c42712512576a528433084e3b0a12ec1fb0bbe179412e84150d4e1d3a1c4c38912ba29ec1c58a8e91831acc46082a5212525be1e383790d5a0f74a46496d893e23424b3c5ff039524d67a7823d209520f60158fd72006135441e8d94817b1d9c02282f5033e0c0c5b386d5297602f449a87aa92c71aec3b381fb26f61d3c29785ff27b1147e12d88fd0a3d257e1e2835f05820b141864369878e051c1b491ee92bb0dfc1cb8a8487130e541d0838917b5097612e825b0b52524a4acc95917e60e2c5e947638ec61c8a4acc39706fe2f824aac42f2945254e23883dd061d25461c7839b073a2a3a4a7c683061113e604a85ef09f1231e51d8a2513be2c6451b4823918e208c16c8fc6929b46fc9d7494987ba1cb24a3c74f0761251617a812a92870d7c15985b127b11bbe35d874e82e707940c980ad018e05ca375c6ef0dd6227a4a0c5d30cfa05ca49fc937077124f62ef874f05860ed249dc5c30b8e2f6482a47158bee367c9d887ab0e2a1b5249ccef3219610bc86b4937854e0ed20b8c171039524d604f860292671d3439f86d49263171c5a1492f8ba24c9a496c3c50396241e1528906925750ac816492988523d5a3fbc7f712523cdc2168f4e925310c42199176909b398c4269358924b10c42199118923f1d1448f4923a23e3c642129124924315bc31347d7814e1f5a48fc6030d59247601e941b0b09246e31086ac91fb006c47e4919894649b248bc0b308351c5e3a28363066d1c3e3878716922b018c1194913a0223fd41678f64922302b40b9490f8ec21072486c63d04e60eec1e487670f56072a485c34315c1) (ReplayFast.packedGroup 6 0x3c4077802f02320a242ef85e5245602f441a809f0d5e015ca1686c70d761414297885b0bfa14fc3bd922f005202c4247800f0e521d3c1c48ebf202610bc4b6892a817b00bc2f28869173200448e085e5005e21a42ef84150d4e2e6407880ef023248ac02b942d01b60854291801f032a02c48208c30805f04642ef85e50ece48ac918802f209634f481b80ef0cba3b3c2148025017a027c235841d058a287480740bda4560464017904b206e03bc767865d0bca192c06b9043017a4a4c81640bd893e10a469e846f038e29dc1d585c31fe63f8c2c19054805f197408c922b0bca00bc26a805705121abc04f92310bbe1d9c32580d701de05cc012846b083a085416082c50a5e49a43d585e9143a3f9c80090071d7a4044134847d14e627647ff8085201a168424781a5017a04ca017c65d0bca4a4c3b385e50306009407880e901de0464144922b0c96035c02b802f02c225cc0b8874507c21f044ac8895127a02c494e8c1082e325cc20e82c524d2287441e4161a456015c2ef8767204a40c481d85bf006a2e1423b80550bd6203404294a3103205844b68fed03e6025418d817124d24b3433e841d0326007a0b8c76f1fbe53642e5921b0d7a137427a8171208d05869c589630bfe41241628161200d00be07880e901de48c414485e50c96035c7638ec11d8606c4762849f0756234c6068eb9005e02c40548202830703bc2f2922b252605ca0bfc95d206241242158ec682e723d44b18086823319741e8809f02e620d40bf828920e204642ef85e52456192c06b80ef06ce0094123849d09f219d41e383c5008603fc0c182390c6a36f456c829915c519d606b864b2456177c08c828902e641c41e88835013e1d9c07783670bca00940bf8247093a13e435786190e8a17f4374922f08da02c449e8a988c33179437744f989f226b42fe86e908da11a2123c5e5004a1abc04f883520e2177c3b3922b082a11ac353824709f208543a78265008603fc0418e010c6a067c15d83ae86cf03c4077828907a21abc0b9883502fe046491587f706ce186421780ff219a00a4a654619a45604640b983d1106a0d9c07787f701e20a243578cc312fe00a4254c2651e550f460b985e510d22e6400891c10cba0f44144817310d209740bf9071023248ac06b80f1095218640218e5701fe11bc54946198bca177c20a86a71732036c10a801f032a064c30c8a98895303c41e8828902e621a412e85e51732501c83881190bbe48ac661897f09f2036c132801f03263caa1e8c173023248ac2f28869173200448e083678bca177c20a9407051241c43fb86d30a463bfc585425d8bca2e6400d8767293a09720bfc28902e641c408c922b01ae39cc84f80ef01d219740788f4f151a014c0bf8e0510d24c2c41a872b22ee00a42e387f7272105fe32e8e730bbe17943b3841507a2036c12e86a709521caa0b9c1190512177c2f287672456035c918817f06ce03bc32e8173013e135433a802508d61074934824704ca13e43e780431c0203fc0418a93008a067c3ab47cfa4560464077865d0bca05cc26a86750bbe027c918802508d60a243b3841d24d21bbe29782c526963bfc57b44f99e6e330c16082c51ebe3bfc78c82d91145091e6c990cd1dee41943e782c50c6a0b4485b417381e21974074811902fe0d9c07782890bca1d9c32580d7107600940b9804907e611b405880a9040629745098a7b04722b041238ae30e9e0f8447d42038bbe1d9c40741738bca20ec01280f10cba03a408c817f06ce03bc14485df0ece192c06b891f04ca080c93492cd0d521074008801b00ce13e40b982348407192c41d811902fe0d9c07780d712aa247c2f280250cba0a243b38203129608e4560824715ee2b8c377934a92ab29f44d7491fa1a6433477b90d50b8e127c23781c690770d9c41d480fa4d24b3411a801f08390d9e0bf8119051217943b3922b26f60274a4e938b12c603bc2ff934b083a0b149348eff12522bda0bfd23102320a242ef85e50ece48ac06b91851ce603bc32e8f4f00aa05fc41d802506ce027c26a846b22ee203c20e82c50b8e2a3456c912f15ca0cec90b43678232179406b8289230a03bc32e817f0e5620ec01280f101d239cc2ef876706ce0fcc058893d0e8a23ee30187aa86cf39cc91580d706ce49a4966867d0d521074008801b00ce05ca1b3ca85149105fe7a780551ce61d9c915938b12c617fc8cb841d05820b142159269233a3bfc89785c51321046614480d704ce04644aa88350d5e05fc07783670086325c07f842f12f50d9e41a82670d5e03bca2280f10cba41c413585e52456192c06b891f093a0d9c469905b217225dc11c802926962bda469c47d13ae49621b3c835150600a41b3842f0866432a1b3ceeb085a3bca0bfc28912aa1abc08c883520e209ac13385e5245623ec86490611b0e42fc077865d01e225e411c8029269625d457b4029813e177c2f287670d7614bc28288d306ce064c29f893d005205fa4aac11904d6099c14485e50ece035c43494071732004402888fb0cba097448f80431b06325c11c847312aa470407f491f8ece197412e80f10bca177c20a86a717320044a03907104d6099c0598215003e02c40ca819307ea4d3477490591506274247dc5e50bbe10543538b9907a20a243b3865d01e209746c390bf016612a60c9893c8233)) (q (ReplayFast.packedGroup 6 0x298200fc01f16a202fc9a585170cba1984017837b003e229c10c80bf2696145c331865d005e007c45390770d76148c3a78389069a0784075829906fe01dc09d837081d7007c01786630cba229c05f934b0d761d3c1c4834d0da6177c83b81e9269a198414492fd07e6151407780e92456029c0568195046a03aa10cc7c10ec61b1c0dc82c0817f0e4c3318661005e0dec00f88a7043202fc1d5837b0bbe1f043b181330d6a0a9453740bf869a0d1c2ef80bf13f50eae10c874b0cc61984017837b0bca197400f88a70f821c9c3b1856d0d920b04a308dd084331794331865d005e007c4538289075607845908b5d16f201dc1c1821916922cfc1f0841c8757007c5034393803e2d421c8c7470e4d0e26504838313fd0dfe536839916e904a6093812900590dc60b2879f10060f0c3ae8b4a85332d7c1cc8a66838f0e4c1c88a70805f007c0178ab481073afc2b08f1c805f03bc2f280830512071c027802f01fe4e9496640ff86fe08f411d8fd8805f03bc2ef865d0cc21d9c07f8083003e229c144864b01ae442c7ff8f09222208e4837926920e210744b79231220e0a648568429005e44220e3c0ef0bca198407f8083003e0a2432580d72456071c1b888a520e2536438c837f9d7e08dc76a41c7a2163ffc8828f0911ce444401d88d30472071a1b8cb4d069a280a0b8ceaf1eea08e47b340ff8ece020c00f82890bca1b4c35e85df269603bc07f8353118205c420a8b5d06e215042198429229905c63b3865d083a0f1c2f2801f114e0a2443492310bfa25241bf40ff81de1b4c9a585e50106007c0b88b5d01fe013c1088411114903fe00f82890bca1b4c9a5817116ba177c9f180ef0cc2020c06b80ff096205fc1b889290a82170421980771a1642121b8cf2322ae10ac8a540ff857603bc369865d0106035c07f88a5058a007c45385df0dd2179432e87671732105400e83050f6505c691588690bca135400f88a710d2032c2ef8083057603bc364865d01ae03fc16285fd06e21cb40588683061e03c4057817081ff010c68d8ca31be618d407f43718dd217f491741c794062d340e38b1c8107020c0634307889e0ee2041c08306e2011c07783070287010c0a1823b046e323a183c65d0ece020c00f88a7060e1aa42558946860f03bc2ef8083008e179432e8371003e229c144926929b20c1c1d587c125c22274161852f08ba1a9c5ae841507110eae041804706e203bca6c830701620ee21c4c17f084e0f4423543078bbe179432e8661003e229c18387c1113a0b0c160852f250e4d2ca3083890e9615c2183c5df0bca19743b3801f114e0ee41d881e502ee0f843a7852f0d4e4d2c48b84a8838f07846ed87d50799059e21490208287010c64e82391a2d03aea6c8eff08fa3f6c78540c7803e2ad2041c371003e229c14487670cba177c04183c7083a1aa43e0893d0162079435483c7114e050c3d280c7038d020e32e8371003e229c14483ab07520eb43e0808325c203ac2978043163e2ae2075c69b0cc2007c45387c11aea177c2f2865d05122d1c3a187ab0d4e03ac8e084870026096c30140838756007c45387c1075a19741b881670a5e4e2491594950105059e34d8661003e229c3e08d75075a0ea42ef85e50cba1d9c5a387430f561a9c18380eba6960a2432e8661003e2d740758166860f013c1fa83f7002a138c18341679302021a079d381041903ae07980eb284640cc28f81670a76180a1d5c65d0ece007c45383ab26961aec3a7929d076912a6918946086872abc4f28343155511ae89194db1565109e0bf8ab929b210cc21384d9046e3c32230c42d084e445222ec45d10d10f4611e82371dbd0eae00f8b6e8713118443442c980860b221b8c6d306e10dfe83885d128da106a1b8c01f26962dba1b3c3c70d5212aa1b0c19310b50cbe2ba8916855f2d7c5a68a6716322d6a153c7670cba1af43a741c7839a071a14cd23b003611aa12ec95114ea0e5c53c424786fe0e5453f41c7814e02b40e34203854e0dc20f9c36d02220ae20e3c3c708c600b40be8111066d060e5778345179105ce09c86c282e3086c0964167860223120b0c6b3028e47bc0c3837905560abc1d84143a4760044a0a867c818f0f1c0088143282a0cbc063893e803f198400f41538f561d3a0a5c3c502f904ce00780190e4502f605e8ece823326147f140c393be099c1359058817b12a477b4085a15a3ffc133911080af015c75d82691d7d015e133826b1dd100be2398a768053086ca3c402583260d841da401f8cba0a2401790710232177c2f28767245603bc0148025003e20d402b80850c321d142fe86e907c21f049178959016224f480e4085823248ac017801f106a015c14486af013e1d9c2f28029004a177c32580d7010a02f43a285fd08d61ba41f087c1245e12744ac80b1127a25b44689012817b177c2f287670c96035c20e8215058a1a9c20a8a1d093a40044689006810b48ac41a80570bca009407785df0ece3aec1348ebf010a1d142fe86e9127a02c491740858bca1d9c20e82c5143a3af200fc5e5005e21a45cc801123821d9c2f28029004a00bc2ef8869082a1a9c3a78b9900a20a2412e80f101de48ac08c83730c96035c02b80db042a0b0c0b3801f0dae25640588193031e065475f9013203a25b47b3904111a202140a9814b1712030c5ee40298ece) (ReplayFast.packedGroup 6 0x16b475e4111822224cc3a182ad0492047c89b8f152266011c805893316ce04446ba91350df2136400f87670fc6107413390b512862e6c5d5936715a513662f385d329b62c5208fc743126604441568249008e2d9c6ba811f0faa13643f688b91362283c5d680710b9d22e69b38f1b1e2e3c6437c8bbe8fab1f8c78d8f171e321be45af8abd0faa28223f6cb671aea136410090111d7a403480786f9138a16b6219900689b32bdc5b38d7513ea267458a80730b9d047e5b38d750492044408f8ba916662b3c00f874316ce1fb42d684d88fdb01dc5de92a3177d047e08f8b6e8fab01dc5bc85cf9e363c5c37c8f18823f09245858b671aea011c1009011201a047c80743698ba2179a156c66106d1092612482ac867b173c1a5833d13f9173e4f2833f155517263f68eca849304444998743003e0da41244571869a2e8a26cc3b1077205dc0f2801f008e3bfc2e9867d04664b3406480eb064e16cc9fc43698e96189c2f385cf11ed09265b38d750222172414580c901d60ee405380ad08c6113a088c24906d2011c26c88ef02220a543b385df0daa1a8c2b883770eff2ea43bad367159d0dde75e8f0904d63c62088c04716ce1d0c49990e1052a0a2c3b3890d083a0f742b982b504b204441bb4751868a2c8a2a8cf571e4e09ac76544d984920ab6156876705290ab64998b67083a113a124c36916ce011c36d82ad015e02c41248b3321c2071c417845d91723ffa124c369016202bc156801f0e962d9c36d8627008e1d0c07880e90516092422e84d9177e1dd42a892bf0efd1366806910f04d644e222ec41112a214ec78488d91ffe10cc10089ec855b007c3a58b670db6189c08b80470e860da415984d5015e02c405482ad08ba03c4074824923821fdca1685ad04d6237222ec4d5159e02c405782b3003e1d2c313804701e203a4145824908ba122c2f38ff10ba61dfca6c445d803e50bc3fb823d04d623c42d642ada1c203c4074828b0726117415a86a9055a12c2208d00b221a0b7c89b439388ba0ada1b4c04706d20acc477801f0e9618a415983f308c22d8a159c2b30faa13621b4c3f312662d9c023841106d232d414a87670daa107435182b521c22ec4330846086d30fcc023801f0e9618a4230836920164434135913486d32ec400f874b022e0fcc3a190e101e203a422e8461056a0adc1c99073263e0da44208ca7245d10463a1893316ce011c47d801f0ece32d436a841d0f021a9c50e841121c2241456284cb00ea3d2c3a88519142923ee3a5862907e623ec26a43ab8fee09ac1d548fb8e5230f43fb48f596022aea1c9c393182123be3f18ebd1e123c6c16f8b32911f0f24145c88f051523a69328ff0919b2334249c0ef01110e0e249838316da3012089cbf10226309a1cccbef183e0e6454848e788fa4122469cfe9146a3f62468c2df29551e5e3cb9018899b00f497d868c89831334260449389260e0a299ca230a66293a066c0cd0d4123362f284e88c47188c14a4173967a2d440b98a04827304e45e648cb8d4e01ec3b087d30395231625f8c429183037447f48a7a2f20b3487748a38bc623822f7cf811eea3e9c2f78fa8913b317c5fb8c00912b179414a488f803e0a3238ec69b12411846308871c90d330041cb8c60907b2e047f840b9807a02e20c1c9f70c16060a41dc19b032605f222ec10d08b920d61338560867727a419d89ea90470d2c4e9480f8ade1c2431342b3964e27ec1a68aa882970444086814b05651f9e36284688fab0d2c1a38a008f9f0d2c1a3833d14351e8e3178ae68ef717e42fe82c48d8b17e436244ed8a6a13b23b1cbbd28be26ca26cd41f13c9135626a88cd09b22e721d0c3a1072a2e9238cc7190d5d1d5e3d58b468e9f1d2c31446db8ec21c921e3c6db03950d0e21b862883070f1c0c140bf817e0d0a3a5c5a90bcd0e4e1c98a408e4f2bdc600834d14651c6699991d6817f02fc59d834514011c06188893706191bbe4e58c2b098e30ea227c44f07ee2f1c1a28a288d870e645e9441188222b6a1c1ca8115460e0c54546ad8d5a12c2341c01524f119d616f856085ef2dec17b46578ece1d3a052cc9301490a8626282a0838f25440e3461f803e23a22dcc5f30b7106be2e081ae8a9b15343f346198ebe195a2aec7650ab9180e01d933a8ae315c430f44bb891e12ea0f9c68303e515c600f87788593085c16444378be210da1dec3bd153d0b7616e82df1f4515162a2847d12d11516894846f225d12a68519191230e465c2f790dc88c312a42304541994e336a29fcfef146e412229dc82326a1147e18680e7062110465e2841089f30d2c5d144dd89ba0d241a389f489bb28541a68ad289b30d3450743338666061c23144a9895211ec23f911e89ab233456544b1830e1e8a254d12f22321204896448789461442235c89d00321d0a230d139223a11f4896445d822205f2227cadd13e1109e2ef87670f56232a208ca270682287a1fbc34d068228821fac4612232108c8904183830628ba1e3c90b13f10ef62a98c608757450c4778f26873f1d74380888e8727146461c438987022f821bfc7c10ec50dc63e082c4805f2cdc0178b2684c70df413141c7838e0e7c5ab4299808a4e5a144c30d07520ae211ac6fb1ea1086605380ad005903ae1dc83bd0761031e0a287d6817f0d341a089fc803f007c063402f8732))) (q (q (ReplayFast.packedGroup 6 0xa2c289863908361ffc99987f10b9e0e9c22f82b91846005491391c107ea2f7a2e7d4d90cc20ed40c68a9b0866306a2e4c767083a144c4844289803e0eb409682890b5b0054a06451f95ee27d428c8b108a27004400e8513074e0ae2289c3b5051a0336145825901990a3600f8d27121109260088d96821b0c3428f82b9002a008c086885b0169039e14685e7251209241da4025a4560c344998b670ba6039c146851300ce349c012885a8b5709a41358fe68b071ad4360871c8ae31d2c3ab86268a5b290c3058a448a370a2c14a80e9050d0a36146819b03260a5414080ad014e2502289c7011141039e5a3890f052a1a8c56f80e710b5143e44f850d8bf617fc16044f98cb24e3226ec1fb0e291366061823913e511ae4478107a8f246fc083810510b64c62222c98f201d0f8e46b8745168d00a60cf80450116223c01443d1911e04b210ec309021247aa096c19f008a253409680e901e2086a109c3450439075604f849a82bf2b7c289402981e203a4014404d94a22c2c0ea804d02be31843a586271616317c3058f1900ee306a0afcb0b02be07561a68c0082bf01340af83e301d607540af85e3009a2c2c44782130606003c46183d10821104e40988590a3510468078eff2222099485b85fb0b0507560af804d03aa0f8e63483d198be182c63041d582be107c02680eb03aa317c15d8c6110d2182c8888f192276447c17594030cda439a0eac93302be0134585843903a90d16058829483ab317c630860b1e3201c44ea8c4703a9013652880eb168e1a9402685e682bf013462f815f0c4d07566218c010c623f720afc5f50c0a300443481e107c60f443198ff11719013658580eb168e1aa40268345179d01360758b4718be1d1434d804d1aea235c2a583ad075230043af8a9f23ea2f9a026c0eb168e1aa435386a30e8a1a6c585804d01ba227c310922b06220eb43e48288809b181434d86f5083e0aec938804d12d6227c2fa815f1e363c4c78581d524563af20afc96b18be057c03889d503520f4644e83778c62310a026c69b009a1f9495486db0c420eb4a3d889e86971a542ce868e869309cc145434185be442a0ebc0e903ad0cee411833a8283402c0dc8141226a0b0413390b505db0274156c27f2939061e859912f04ce401a0a1d131059a401a075c0eb161504463e78111141a0d045054111869a0d145c840eb8286061c088817f01d508fe7f78269203505fe26e84f9145903ae2f185e5008e06e4a6d900b03f205fc450926915be018c141827b216a0994133910d226a228c41d8d2729321884075417f83f2011c80586a902fe4a2436081b905860b04490814082ff2d9c499890f05160a542d98281216a05fc132910c830f061c15681870222178c2f28047028606e4a6d81f924d208fc141823b226e402c5a98b770ebe0bb20c3c11102860acc0c3433d87a217220c3c5e5008e536c19e86a9030e178c0dc928905820b0c37583b104c6443219ecb671266243c14582950b660a040bf841116650bb65998a0716a62dcc16f82e311550ab619e875113f5050e0a18b6e84db2a9480841a98dba06a20bfd3f9064e03aa0a1c143069205fc0a142498dd60b0211fd1b515be4cd20a1cbb902221794100823f008e03740a181110bc6011c145823b0e8e09fc32086371fce0064313867b201e4fe44f1423b8d821ad411d423f852a011c08885e304920a2c064820101ba24cc5b38a2d14b20e3c6768fff100620043e187d1047e085c14382450e2a09b4a25860d14b629042358d750ada0bb2124c29504020ab4023828b019216ac3a18248855b080402380dd1d7a01c42d5814302221ad436085e3055a0a3c1a586970c6e0b0a1a5c9db1242512c4ee42ad849203241454249825e079410d80ad026104465b78249159e044412482ad13e109260888249069315c450a4249822205fe1a583471459047e0bd8c6e8223047c023817f0692044426c8ad3008e0924208876115d90d268058f1529b608042e99367003e179a0bfc11f008e05fc57b4249808e402c0dc94dd08262d9c89b8b9b083a0b8c1ee82b502123e720bfd00b1e2a536c10085d3141e179c038801f1361047e585811f15ea2ea45198047040204442d58201008e2fc41c792a71ffd05ee8f291b50a1a143c2ed8ade8283402c1a4913482232dbc296817f0222011c0a08af502f608045d5417b803e092475e4141808e104c360948f022e179c2e98af5028616b41f583771466174480185ab02824be422290088283174435a86c1125e05ec0a0935f0d3a15644b8437786ee099c135823920ae15a483743778c0a0ddc2b48a9a8a5b2dbc088817f09b3011c2098b0b023f011c5dc8201023d104e35a86c10372402ca6e82c1069244d4330880e8693099c13590b50ad2443211dc2c308e21a720bfc111161605fc02384d904761de41a4417f89aa2dbc0bf8bb886930d2433b87c10d390d2635a8143042905fe08886b50d822c2c26c8779008e050c1a582010692177c20982c108e20b0c374872d0d8a05fc4c594d908663b347628ec90a5a295a0bfc84102fd104e2dd84130cf246940bf44d989b2135211dc23b10e20f4211dcecb047621c47f044d9856613645dc45ad82861b0435a948f0bce072c2e9880f1dfd13660238201003e0d262f385d102fd0ab61a48aea849328e403889c2823f) (ReplayFast.packedGroup 6 0x67c0c980d5050e0c3406d81cd271a0082144c14f0422012c00a88ec829f253c0a742598bda056a0dcc1b907e108fe0d092d8845b4dec4b393d8842747dc1f6410d820e04320dcd1f7020106a601a803b1d79021622285ab0109060e15c938d12ad05ee5f6811082bf24bc1bc87d9090d056e2e092090419053e18493710621050e98f815e8223044419d8ac482831bec6bd4125a7020822073c545223e40e488c4025804a039c0a0814281cf00943b4818301ce009400f815a81cf00943b48183004a48dc145814101ce007c2ef8eb10fc604940a7855b037a06a405f82750f4a08b49f2817b0836021c15741a99e2a3c44785842d16b1039e01280e70ed219840c1d33d0529039e0738141004a050e1778e9e81cf00946398125037e06f44b2814301ce0a542ef828b04e60eec44783b9076a109c2b5825905121a820a1d22b004a050c639815b92ca02ea0a1c02518e60a542ef865d1d3e156c09281bf029e48dc4478141091e349c08387bf0832021c44588c711b2056c26a88db073e015a0a0c5e5004a41dc14a413d8bfe1bca096c5dd0669039e0738567017503ae24c80ba81cf3ac414a40cd8286438a052c22d051501fe2e88916809b198414a40418ba2021a015c4b901a64b32012cb6f00fe35e403f804f008200ac0dc80eb009a07e408985d300490136015807f009e04b40208049009a2d9c49980a50e960bbc1f985e71aea16bc2e8829501ae02a436f86ad2256060c8cb40a5809a24cc015807f009e04b405280410872146c5b3807f009203ac04e80cd1aea0eb4a1b40cd80fe0124020802b037203ac06693950e32464c1b340cd809e0d14a1c80cc809b00ac03f804f025a02940248041037203ac15d869b02820c0c8cf9293238e107c21c834508da013458680d701ce0a9425440e783f6039a052c07f0092013c020802b037203ac007828b07c608fc0738311038202947f88367009e084a096c33d29b5039e34c850d113e4a4a03fc07f008200ac07581b90b0624cc91580e703f215c445182950b6217d407480f10352112c06891b500d61f5c46582a9008a1c02073c1b90b0624cc07384dd0a35039e2c18933001e146c2b885f7114501fe01580eb00fe044c2e981f9008206e49158025847e009434d80e6804b07e4096802480ff03ac0158041074e06e4915829700fe107c3a583f5027a3d5c1338ef30ad24e2c9ec827f05820d7c066413d81d601040158297074e48ac03f83f5083e1d2c19e82bb00661fdc13394c5027a432c3d8908f27164f643de805304e60d7c112831521e104f615d922b067a30b43dc8783085e107c3a581b904ce0a5406b87f521ae397409e809d05323f0a09ed22b016202a408382ad06ca257c130407f867a0aec03f8ecb1eae3cd409e8f7680ff0aec03f902922fa423c2e0826700a6534c8658d6f01ae02749d78fb880ff0cf415d807f0b8e3ddc236813d214653542bd80d711be0d660cf80ba827b1834589407fa09e239c7f080530b7e00d419e888d2946203440b80d70f7a1e14147807f04e6168411282eb02790a5e1d3922b052e15441ac83ab07eb48aca16435987c60cf415d83f508da23d414a90a3209e035c1ac4297852e40a21fac28b04e60cf415d8f771fc2150c2cf43a785763c5489a911b07ea41e478a922b29b6402c13583a722190fd620f84250bce174489143a79eee534c236848101ae503c8994335a0e610548b385d906690a9630582a50b4227e21b3c8f515fa465a1acc5c729a90a96133906329a63bca14bc29722f9067632380d480831d9c00f8779005606e407585e50bbe109c32e8661245606742d88113051608fc1408289294e0d64354841d06ce1b5432b86c50dd201041da8ff109e64a4c0d2849b0c0e2e4a0cec5e5252648ac33080eb003e1de421385df0bca1d9c01581b905760a9419e83a7010e50b43fb8267127216c428692810daa0674353841a874f179457b439f8cba007c3bc84270bca1d9c2ff841d143908fe11f8a8f04d6099c860423f847e413a06ac0d5050d0a9633088b31e2a402ca6d911b1eee10bc895404d8092107c3bc81b905764fdc693808b017611b429f84a9009a099c2e08f8520c63bcc0ab857a833b00446939395093606740ca80b2821b03341ee810c852f09ac8a1428d850e0a2a089c27b05150336186812d061101360228107024e02ac016402b809a007c3bc80eb019a1a6401586b5084e179494985df0ece007c3bc888f042a1b14374828b1fe2044c3d992ef28ad044e3938c87010d0336026876712662d9c20e844f005748ac026801f0ef203ac06686990b761a6c344888f0ece179435a842705823184362856f0a1a0a3436b8a9b15ea4a4c14b841109b2183c42089bf0966126c45f854b005609ac0894297809a03ac00f8779084e1d9c44780cd0d6a15bc2f29293051a1a642dd82c10dae1b14152869b18c21a241bd8c01076a103c1cf81a50c1e126c607428d8d6a17943b3856f0a1a2a6c9498924851308cc56f822f050220ec69340cd809a1d9c00f877901d61d0c5b389330daa177c213841d0d460a24188830902120ae4146804501990a36117828d04b24bda144c04d0bca1d9c36a86a70d4624cc5b3841d01d6007c3bc84270bbe1d0c144812d061a1724075804d0a3e0a2463086611dfe183c61894d9061a0a5c1bd801f1802)) (q (ReplayFast.packedGroup 6 0x22d488144f781a241b44668f0724563ff411c81d721f6370427b90f3085e10dc7bb94b3057604ac876826b009a440a27bc1d709b710e42c644a381de11048a94437a1f611ec2379101097643da0ebc1d7086e3c1c25190f308724a4a251c0d120da014c9158ffd1f1e43ec2e3842f09b635bc0ac90e90da643fa21bc1d7083303bc14dc441007a454a0ebc0d120da43d402c922b1ffa3e3c87d829b0cc2440c20c90e9119a3c1c11c842903ae43cc21b87b10f721dbc3c188151c921f6c87b90ff0af64e2221bd22b1ffa198488185c10cba3e3c01b8dc104160aec29f8610883348ac7fe85c101a241b487a8059006e43ec11b93bb0f72205420c8f0726c643cc2109258883310a46b7429ba1ea0a6c879841921ea4d8c78390fb08520344836805924563ff47c78037051609cc14a8bd101ae2bfa20cc0d120da48ac7fe823926c63c1a14dd22b1ffa3e3c87d80d120da10840eb823909d23c1a0ebc0370b8e0fbc40687bd06922f42068c0d125f63c1a068c28b04f642ac9158ffd1b8207e414185d303ae0a64881826701a2057e00f85e50fc503466e081f905160a0c2e981d70532440c13d90ab24563ff4133827301a21dec3a590f7083e221c3e688150eee2e14879843921f643d424f841881a3075c36990ff1b820a2c14182c50d9e1af40fc85d30532440c13d90ab0bda48ac7fe82670c3609cc1bc86e90bce057c25190fd01a21f34443825521ee02343f3848f0b1e2dba068c41f05160a0c1408821102a10dc87b87bf01a243d402a84f7053643ea21bcdc1013e15ec3f342998cc210da0ebc28b04f642ac14182731b824bec783802503ae440c33085cd0a5d075e9158ffd21d208f40eb80330b82099c2f682090f621ee43e38815110e095487b808d0af60a647c7830d278515ee9158ffd0066122c87d90f3085e49620ebd22b1ffa43b418490e104ca2aa2095c19f03ae04aa2b9c5bf08fa10bc1094459807a506c8f6885d08b115c68f987ca8adf19f44504567a0fa3d422a8d0b10e9244922a2c073133104962e081248a071b9ca23432f8a060cba063c00f018d15061328b2486770cec0a5453f803e1de435e83710cae0ec2296c34d0785147e363832481bf04ec28c8d548183030406f451387fe3ef2279d35712c204c2083c1a1020d05260a481ca886f10dc470438f86ca0e3a26ec4370c4d081e2e2820688f345dc8b6847922e912262408b3887231cfc1c843258112009217dc55f0b25097e3398489043e1e1a108c661008e08440098de11b3e1b9c5c782fb09321b6a117c325045d05262ff825e8137012404d885a80d301a40a444d9803e240400f852c827b0f7409e81ca899f1cfc3a387228983178c5fd82c4895323a4181436f8c9a47ba0e4c1c906de08b2243c93b205d117e221929288bb436c133904c838f303c5ac860d183900be0e3802e889f4da4043425d89022f8a017c25d005d111638083b8884f31bc143819d2315106e2e18772883311cc5f54417925a043220ad2210642190a208c2672171103e02b8f2a87434c7c355425d87420972158c2b10f01033e008801d019d059e0b38ab6874f35841d343858a320a821bec38506f90fe63ae93f2850b17ec14241fd83fa22221fac1e51221054e3b38152800f170c00341338ec204ca1f1c48113b1033e20680ce878f004c8e2438f855a072a1c2c38f070a0e745ed42e1a00e158488c4247848e29a216ec20f03950b6e41e819c850b0a14a3342d585ba0b4e1e382d305b63d9a169c2d505a63dba16ec45d05ba40441708f6486830d0453182d505b240621a0ca630682401a1e3c2d705a20b647da43c5878a2ebca378f6c870326dc4c689b90702264a1e2cfaf0f2a406a069cff120e2034a067c0cf09710ef6453902485630f141584207a736081a1d5c56507f10e9e3bc8abf099d0cf6059833c873f162c1e340d3896a12cc06985d6871b0e7c377435b91c604c42318109066d0cee18f832106b607240be4205840a0cec3618355071a08121cfc4c1139e12fc4ed40cf819e22421c4cf51047242820ccc54123e5010602085e6832306640c8817c86db409484682391e650d9e2e2939b04190d6e0be836d07250d162318336867b149c291841686770e245f9433594662bd403889c0856b0ef4618414b82960ad2181d333236a067215cc79711a241341708f6a855f17f491c421384261852107c5ff06d6083c27142a988fa11cc89f4247848e2f5454442a58c1e1a4a051d4170c2d028605080a28513099c7c141678512059c7604289884210bc761417389a64c62086c10909ad0086330802502e60084915865d0516258c0868287022207343d24173a456007c3bc80250d76223c01084ab0516197432b85e50a2e258c08682870762073404287a50fc6098c0b9410d8d76223c10a801f0ef2197432b86c70ed6258c14381bf039a16543d28289034a043214bcfab08fa3eca146c22d0519064e5048b4116ad04f61b5813c817b015c05e40db8d8e009206ad14122a211dc8ad4021804a1aec32e8767003e1de444781cb051600845f687a507ba07140de81cd0e5a17fc1ad4021803e1de42ef865d0ece198401286bb111e0b0c32b86c70042044402383b10ae6438459989630109008601286bb003e1de432e85df111e0b0c32b87670d8e072c14483b5051617949158963294e) (ReplayFast.packedGroup 6 0xc605b8f6b00623b1a272c08718351346053818f08c6216a259c86b113112be2e0884f108a1eec441820d0c1e5382152c56527c906ce17185bd0cd606cc42788450f76220c152886489131edc43582e31ba9117625788f8820f223c08343f583c214b2190c47d091106ae3a6832080c7018c0d5420f803e083a05ac045016a0fae0cb888f0c7d0d6e0fc83f4802f005c1ad42138b7e084a0b9c88f02e50f262e891948747231462f4211852a083e07792eb07460eac6cf83c90c3e0fac5c78351058a1d84373820f1bc2084405880130046537a1d5c3ab00490fae14585f725d607ec13f8d9f0f5623da1e4c3c907560d4c01243c9971e07ec6cf891b0dee0a2c975827f04f60cdc3b0890f0dce378401184d687574ecc272828b04fe0f24373852e874717dc0fd84d125d61c2438883eb00310cbe2748024849b11748ce40b7806600dc759409ba4563dbc1d18fcd065e3f441268fbb016e233475b843101360eaca5985831efa0a5406b8a92875709347dd832f09663f421d1cd05065e3f441d1922b1ede099c7c3809d055a09ac7da85690a5d0e8e1978fd1049a3eec7e3847d0af6233475b922b1ede52cc04dc239047a3df404d8fa2865f48ac466824d1f763f1c2bd8f6f1d6e0cbc7d1823d07460eac9fe8f77101a0aec16a82bf103203441268fbb016e23ac7e7843709223f0427b873106be3e1c31293e51f9113de1268fbb276647cc7c386251f9110de31688cf196a2c6c05d43ab849a3eec05b846d08de11ec3168fc11f9e0eac05d43a39f8e3adc1d180d7086d0e8e06b8f6f065e3e8c75b824d1f763f1c2bd80b7004a10f47df805507460b22197c32f1d6d10de05b84f70e9d0cbe05b824d1f763f1c2bd85c71a0a026c7be834300a608e4236854316850936682847f086e3f4423f832f119a3adc94984391f7e015420f80b7009e3dbc3ee824d0a86460a23fd29306cb110c4668024865f23349498443004a233475b804f1ede08e404d8f7c8533035c99e86de849b099c2c78f86816f3f1c12688cd1d6e02dc7dd80350cc23f442bd9259102e1eec23e85bf053208242c1858a816f02dc0278f6e816f007c05b8f8700924e54330809d1fa211b414c848b1f8217ac4668eb70c96240c1358fb506ca02d4a0d88bd1f8e4bf41568d050cc608541978fbf050a127c582432f87d610e48ca832f0d7a22b205bcfc7053219847e885ed119a3adc00f864b009e3dbc01987dd04ce240c104899508e61ee42658fc11572205455880b70ed6164c92d4299919a3adc14c8fa3047a093214cc8cd1d6e026c7be8239049b48ac7b7409b919a3adc0fc828b04f60a647c386611f8e3f449158f6f0066026c153824c853311fc1aa88cd1d6e341413d82831f0e168406883571f6a0a647e88a311ede00cc04d8fc68533174c0fc829888ff0a2c6828283049a174c0fc85e70dd60b12126c27b1f0e0a04141861b0ba609cc68285a124563dbc23f8fb5061e09342a0447f919a3adc9158f6f00660eec682883b05320ebc7e887dd057617b4133820d24aa094a04dc2670bda186c682835505160a0c14085a101a20d5c7da859f107611b423f847d01763f3c04d8fba8b430c745e0801d0d9e138a2cfc5c11a0a3ed441d83af076a0aec37a92c10419164e20f84431f8e49647dd458f9a0a09ac7da809d06ca0ab416244c18cfe0f5413d80d30bfe13022c5ceb71a0a3df4010823929663ddc32e826b057614fc7da458384ce044c7c3457b885e233475b44f7a5ca3eec21784911f8211b49158f6f27fa2a4c4068f7d26fe21047c38fbf012a036225ac52f058a0092259c47d1f8d109e01e8a64880b0afc06843a388da11bc9168fc08087085c0218d6100c6019c4644391936613145d940d990321dbc02a849f01b21012032cc6f033a0194213438ba44600921beccd300410b0e97a83910585042e085936c86d710b492c4263852a0a2c31e828683931d6c3af83a2824700e4091926123f9063634586650d6d059e29593e48143059c369809d26f61da435d82ad039608b42ff836b07aa0cc40504167803e148c36386bb0da61da40f4874b01de223c5f293d9020e0bbc91583d5271602740c6827f071e072c0e482d50dce0dac03f84d102f622940b3892304d62cba050c7692556007c36986bb111e1da40f4852301420e3c3a582610d8e041c915818d05aa2ea20e9c37d03a61bd4131838b072e2e5a142c4b3050a12d224ec6cd0d76248219dc3dd06750b2611e8930814323f4050422f8e8a1cf4164822e86431cf419082b083e7003c34d837e83af01dc0f0875f169e14b20e0c61b10b60c7493481f305060b12095c5c500660b6411e820a81a3075c09580d7038243cc06884db21e903469158ffd119a3c1c01980d120da08e409580d700a643ec0eb81c121e6473487f8433093a01f2095c12b09ee43d20e0d22b1ffa034483690fb119a3c1c21785c700a608e40eb863516860aec236847b162e4402095c1d7025643cc8e690ff119a3c1c87d842924563ff401980d120da07048748771093b1df43b78e49233e43da0e0c1d70382370421b910322020344836922b1ffa2334783823903ae2514876872904d61bfc55e4437892e19841a1412b919a3c1c87d842901a241b49158ffd0472075c6e084371eee4ff4a5982bb101a1dbc0958d951c9243b424e90f704d6)))) (q (q (q (ReplayFast.packedGroup 6 0xfcc291833d17fa0ffc8b4918908ea129a0edcb8703b630045a8907717de007c601849f180a182c0508bf9086a210c5fe4435803e300c2618434814341dc3b48843267a4ccc0508064893f41dc00f8c0300f64b845fa860d093e210c25b93330aba2e04032449fa0ee2fbc00f8c0325c22fd42648bf910862ff421ac3ff003e300c514865310f2209421a807715d1076e600851718e5034648981db01360b2c06841db859a22ba0c2ca6b03ba076c4d1415182a2055c0c2449d911e134224ac88f09391236447877a8587223c161448b911e145219ec88f067911ce447853e88e3223c2b7438f911e0e3a063c88f018d0cee447833a827b223c09e4417911e105a1cfc88f073d0646447819088cb223c464423b911e08ea22ec88f12310e4e447839280ff223c03f4459911e1432221c88f107510e644788268837223c3624371911e0dc220ac88f11ed1046447895286c3223c1b043dd911e24721adc88f06b50f0644786b886eb223c35f4369911e19f21a1c88f10b50cfe44785868643223c2c2431f911e15d215ec88f05790c3e44784aa860b223c2ac4301911e0c1216ec88f0a910b4e447852e8593223c27542c7911e138a162c88f09ad0b0644784d28547223c238429b911e119210ac88f04290a6644783dc852f223c1ba4285911e0c02117c88f058908b644782c08437223c10d41cb911e072a0bec88f02f9089660d8a510a323152087c88f021d02ce447818f0252065c05941fb911e07ec28741ab953e4ce462d4189911e12d20b8c745120d05260c4801f0c0d0436447810905ce06ac36782ed02920b74162810d02e20c7c38b4171911e1b3c17382c5021a1b9c44782e7021206ac22e810d082a04f206cc4811a9903164478458815f083c05d40a98642463c23a919880fb48ac1874059a6661abc142402b8c764ccc015404d80b23e9494980591f4a3eac0548fa900fa001c223844308723abc7d3849f01a6013424a8e9f139e2c140388a4a809b01647d280a900fa3eac0268fb31f5211cc2238eaf01a610e47d3849f000e2be44e38071147902a602c919f1f4901f602c8fa50092001c03e808b8916299203ec0591f4a4d8c03e81711f5601240268fb3000e3ea423980a9083e110c21c8fa70bde127c9ca808b050a48dc58240a980b24a4c7d2407d882201660548eaf25f602a47578cd31eea03647d385cb00b203147b380af101a1dbc1e084f51f5639247d4807d015204d4757407d9f5e12b47d6804d1f663eac23e84ef044a158403e82bb0cf248d434e8ac90a7a2352112c04d1f66099c2968f80815f00ec02680af1f6503660548eaf000e0a6a062c0a91d5e107c24940afa4b23eaa054c0a9015e001c14a40af815e3ebc218803500da01347d985bf001e192c32e86631f56009423e9259102221bc0e08f810d7a195c11640af83fe00d4036804d1f6616fc0578fab085e4964408886f018a192c32e866301b208f40b88f9102923e040e0c267191505264478b7f04f6006c117814881b302bc7bb86d303fe1b1c16a40c5809a3ecc0578fab085e00d492c880d01b252cc1338f811eee205c3c287bd000e0a3c8e582731eea014c1638225067e031206cc23d018b1b4c7c840af809a0a5a03ec1ff0c221d52027c5d10872179a003c04d1f66001c2368fab08fa4e1c7d240079f56223c06b804f01de3abc20f922b1ece01f47d28a931eea007c0268fb3000e10f47d3805505923e4426081c10d923e043088834800f223c7d280ef083e112c01291b503821b241898f8b01361844003407d809e03bc757922b1ece00cc20f80d708723e9c02a80c51eea05c403e877d0ede392405740c5911e013c91584431ece03bc00f804d1f66009483b84c116de099c7c040afa33e3ea2027c0ef015e007c06b804d1f663abc06286d310e23e447ba8053009e179c7b386c70ba2026c7d384290e1d031600f8871003e013ca4785e7004a05c436785d1053102be7d280af01de3abc00f80d724563d9c54988711ee902be7d2842f01de3aba035c2bb008e0b52026cfab0cc213a43308d791f4a01ac9158f671d5e01342178f91047a3ddc06d82d280d711b4057404d9d5e01347d2866110e20da47d3842515ea48ac0b8404d9f4a107c026820f01de3e04757806b1f4e164c91580c51ece3ea49fe8095101a03647d540c5911e164c02680ef1d5e007c06b841f1f4a48ac7b38a931eea1b3c2e684dd06861b242468724815f11bc9168fa880d7164c447804d003e0d0c03580a9a4563d9a035c88f1f4a107c02680ef003e01ac757820f1f02035c54993fd1eea203440c849909223ec47d486251f5a19e406284dc80d73abc06b800f0136170c915888d1ece203454987e11eea01ac8da924106263e2c30880a9015e19b420d82a28b2701347d285931f5211bc7d54593803e11b491643c98c760f24563458f97ea30143048c028743017c077928c83330e840cc426984d2533227fc9bf00ea01dc4c344ed89fe13b22c5c47d1e45160e01c80268af714d45c044ed89da008c9d64303a36a0a2c1318303293d1596254828a8a873c9c7ac86fb1ead04e609d81388a8345f437d917e81030144040441b81ea00b2013c41b004d14b693286af0c861ac227bc7c70fc219b44424411809e3e92134c26904d61042134cfeb04d2404a144c72b209502de7e282891ed5) (ReplayFast.packedGroup 6 0x3ac70f842b195103ae08d8425084632f2050c5810afe16fc23b80a110722064201880d2875033e949841f088e012425e80cf1af2471c8cf881d06ba11b40758290800b001427380ed109220ac1fd83d30b0235e48cf835d1abe0a42076c57d0afe217c07684e101ea000427d804502620bc40b540058b0215f42bf811d084604cc27084df000a043a099c5810afe211c40d82f9102610042018599276904760f6811b8d8e0002087c00b0b3a2df4201410389b6139a076c6730206101a075c82b107d037e2f9822c819f16042bf8d708197017402d83ea8003000427383fb01bd000606f827100020d742de857d24560dcc01d80ed04ee032c8fe880d10320284148848f019d032e076827708da11dc14885350af61fa40b785b104ce49f427d861310ca107c3dc88150196043c23b82910fd216c42368250819711dc14887e90b5211b429a923f02ea032c27693a103da119483d80eb097903b601d857d0a4203b40d984af09f60b3416f816b11ca1eba087c1810342069427d87af0df60bcc0b58685022a0a949f48793186a11dc14840eb88da11dc14880ef074d037e138800106ba0f4c06f84e709020a7443088130d9602ba06fc3d300020d741388049238e467c23685570521033e29a8c2e819316042bf882910320be440693b5080500e62e284888003093c6bc829109ce00040b78e95105a218440d88310f7609c433080c90dea148413b80cf07a623ac0a687af09f600e443180ae819f15f423a8554819315f4316846d0922126424b816f0522139c1e98e95105a2064430880d0aaa197c36586fd09f60dcc17f87ae815f48ac1b940018cc2181410780af000202742fb9295023a1244314400180021cdc2c081ad036e1ccc4e78791189d02be996820f0c0a000439b85810afa06b40db87330cc202bc2488ff1019227343c88c4c815f02bc958862c81934ecc378820f0e624b1c07540558b0215fc02a84250805028623b883e80f70c5415f822880df09d40884019926617c400c94a8809f09cc003c0071616028400389f103c2007c5868ac303b641dc57a804f100e20143fe883310f601bc587807b14be4bfc2648afb0ed251f203dc60b072e01ec5818ff1089a4b0c584854715f61324241407b8c62130c96b406f803e2c343af92e125622bec52f8c490aba2c22027c3f9256a2c3c9588a5e800f076c050804f027241dc0038b8d14a231841a68c450c16201443d806f188618c4328406f94a20d3462288010fa231843058397019203bc20f93331fe2191c205840d089a01bc54f80a706b609bc122828680df29441a68c45100221d440388330ffa1ea4630860b072e037c00f81812586316c0fb862d056a30c42bc8f5b25d21c1c3c4806f0db2480c2424007809e03bc1dd87d3031201ec02380cf025e02840ed9077171a294454f817f177218dc1ca82010236001c7b283af06a609fc141948a819f1d8405083bb03b6013c09c907701be03bc0f28163016205dc30681c702662b9c0eb862f0196033c25c8e05021e102c8db81650515075e06f837715cd071e3b085250d4e1f4c01281cb06721e8a0bbc04f20ee30c20b1c761009e41dc0588163186105961ad82da82c7029c05881e5003e0eec1d18b8d0196191c99980cf112e102c087835b236e0b6a09cc04f20ee007c62f404f803e04e462f80a10272037c0278133869a294206fc1e114a1013e09c8a510272306c00f80a1296a201443d88030f861e7c09c81db00ee075c30c80df0486085c5c68c4318aa07fc100819d01922ee4107813318c203bc0274133833a16447f892650c021b9c1d48132809f182c77f86d32666013c3fb413983b602841dd828b03d2007c09c8339068e0fdc1a68a110d521da45298a3302c6059440388050ffa21ec0bb8647096e210c20e844d2666165429c8c6f00ca152c29993d5027a0cc20b2c3f9256a295495889e082c7007c1a68a530ed20f2c0ee89e1256251f452a84d9147e1324329887710ea15342b18a4e827304e40b1816503c207740bb89e111024ac4404863914a90596a5a880510f605dc421816482ef28cc30c8a4682cb52d4402887b10061e7c3af801f02ca304c318817725c2307c3058bf682ef18c40e38c0f097e19520b2c61901be30fa0b1c01f14a630740f0816310061e7c42180df18ad058e1e683f9072a318c9588aa08273007c99983fd0272294c60e81631086315a0b1c1e10276037c28c879d0f3e2144401872f09f904e699983fd0c8e12dc226875f1086019404e92650c0205dc0f08c4510061e7c42987690272058ca3e856308d1058e54880df153904e60f081e90ed231cc2ca85170a96058c09c8c17175204ec96d84fd17961a7c2b586f7073d04e603b80df02ca2ed409b856b027105de1fe81e9149a05dc4f083952572200c40388530ffa1da463985950a2e152c96d8a210d52107491086d710fa293a0bbc17700fd076e0508ab503b641dc5b741db803e2dc43af8a0507ea200c3cf81e1069a2d6406f8b6b10862dba0bcc6c9004902860ed8b87173e2d440bc8a8b025e4f741cd800707720ebc3738c010ec2007c601907725c22fbc5fa84c90142210c5fc8bef17fa0a6c289417996a2007c6018b9f03ca300483b876928fa4ac45f78bf5180a18b42c784c90eb60e740508bf90c62195492e887f17fe20dc0bc855f05f6)) (q (ReplayFast.packedGroup 6 0x3e4413282111efd01b623e806d1d5a10bc04d922b1ec9026e75683e7006a3e44135867501b6026a036c0590c9613a202cc0b100b23e84915806a80b301b47bf80b108fa48ac7b2803b00b23ab42178573296617a411c83d51ee501660368f7f24563d9401d847d0162027401e80ef2656128c7ca80590842084c2b085e90bd602947cb83871a62124c34381fa816301b47bf809d07ce02c47d0922b1eca09ac7c880351d5a00f4077885d28360cfa058c50900da0eac7bf406d87ce48ac7b2806d04ce09947d08f910a1200d4756406da4563d9401d83e700d63e8423e85ed04b2084c03680b080d73d941f385091d5a10bc0648561004a00d4363806a81931424756842f1eca11b4237847b1f2e3e7c2fa88eb0c560b543aa406d885a1b1c7ce4035829e04747bf812d03fe3e4c01a806d1f42044413388170f7621cc06480b080db04f47c9806d08da18b4916871f1f2e11d47cf406d827a04b404d8f930b8e00d403683ed102621ac07480dd004a125437a870d031a0b4a074cf93006a171c1f6880d023a3dfc09e812d03fe3ddc15d80d111d605843169481119e10dc20a935301d203c41a1832b029505867cf88191f2612447cb831b0c4a14ac9f28f9a823b04f409681ff1f2600d40898f730472053c08e8fa1171e11b49d98f7706be03420a7cf93085e3e6208ec1ff1f26044440b87bb0192047209ecf930b8e00d4036864b0cc200847d08f99085e496423e881110de07040898f7e825b01b406d411d9eca3e4c2da8f7704ce02947bf41118b7e0fba064c47d1f3102c604d8f651f26099c365881110de06bc37c8f9f019202c47cb40c9891e2d82058cf651f2602947bf85ed04ce0254365880d0f8e0d2412a40a585aa034415d801586be4f6404e89430b62047415b93530726005409f8343117902268cc86fb233501be331865d0bbe029c00f87790cae02c42f2866106720c9402386c705160ce400f83250ef2072c37480c9011202941d8811109aa074c159812d081e018c0378299082e0e4c16a804d03ce4d9c0ab89f480df13540888517067201bc87091ef0a0a4d9c5689333159a279c15089968193072c0528339027a17fc449817a81630ce4052801f0cc6197405387790bbe072c37480b1019204b42f283250d8e053c193830b00960c220a7c5e50672007c19286c70bbe0294331865d014e1de40e586e901620324096806305561cb42fe884106de48ac188852903224a92096cbed0f4a04f40e68262819302c400f87790bbe197433180a703961ba40528339051603245f687a5027a1c0a064c5e5067202c42ef865d0cc6029c0e580a5025a48ac064412d8226018c14586630e2600ac20d816100c903262f2801f064a1b1c3bc85df0dd2198c096836f019209d418681bd0346046e2ca85288193177c0318327088502c632e801f0ef2029c32b85df014a0ce405880c9122a2b7c03040c9803e0ce42f28089004102c600f85e50a3e197400f87790cae198c0e5814f251e0df2053c01f0bca022432e874503110296052801f0ef2029c18786a9022102b600f87790cc20dfa053c3ad0cc207ca052c0a5015a046c19c85e305160a5413980ef077600943e986bb031210e4a4093d7014e0442052c339052a02c41d680ef004a1e8408886bb014a05aa058c0ad02361d843a5874f0192133c43893d90a3502b605680b10c4502b62b6811b01621d8439087790f820a52053c195015a029c231834282d70d8409f8218814b004400d80a5096103b698380ec82cb1f0416940c1898a03020b1c4ef20e6487a0acc01f0ef20ec40b893f882a33d4437c8f4e815302a423c413987222eaa099c5c323f904c604e932a823347dc0d740c38186046208ec27d04b5007600e82c682370474384871b001e046c30e87ab0579046e08e8709045a047434b811b051e02c4a40411d8d2e047407a870b04590476145811b84e60eec31b40f58d8e1d8407a85030ada499c373809d24020ab41e08024821f03bc01240f58d9203d40cb818f01b603bc14b40f581ea4bec081c6c901b503d636480db01ea03bc081856d034e098a081c0ef2402026413140f58d92003c34b936527b2027431b85a90dc6122c16180250ada4802000c00102a103b600087ac81d7000439c40cf83fa0cca064c6e728d102be1b482328143306c61884cb13a902061cb89ba80c3110c1da405586761842002c2a306f1000608e80af00c212f402a800108620564002406188320182000c0010446139c02a857f00924a4c20f843b097a056428e8855238e35e48cf881908da0d7441f829080ab13ec02a810300c30004111405589f615fc05780550862104c3014055897a0184000822308820152030c0ef0979015625e80012646018411140058afe215c301400180020014236811b019e16042bf84e703da0d742df842300aa00f407783e9101a1dbc0408402800b11b408d80cf0b0215f42bf849109ce07b41488423000a166c2cc845110961002002c5810afa15fc41c80c908060024229400180020284002867906ba1984075871b01da003c35b40eb894a4e1407540ed8e1208b2075c6b701be0de2002c00504ed028602a811b019e139c0f684230142379c148405581d6046c06780050002139c0f68277097a16fc050867900aa0a443b7880d111a41fc24084fb07660f4a075c11b019e) (ReplayFast.packedGroup 6 0x4aac2a58a5f0a9e008c020899b15ea132c5748b0d0ebe2bd44f8807304962ad2020cb09133639144f88af50dca1d942918b07070a2c0ca1e863b063e0dd406940238a96149c722401780da4572007c0990da6067c0c78197008a1af40118197031e03743698983008a003c0e6810505ba0d44052806908961392007c6bd008a065c0c780dd01321b4c4c1817d0082005c0cb818f02fa067c0078045024e1e9c32282928083178c2c680411835008e14a800f00460b2200bc35300c6005a04cc6d3008a02ac27986d3015603c400f819f001e063c0cb80450d4e11c404c80b31811026604c809a81e3067c0078197263e051c16080b28157065c0558d6d003e063c14b86d3130617942c680f1183502ae00f818f032e0a5c36980ab1306063c0cb85e507e601fc27240ab824e063c0cb804519fe067c00781a1015604a405983690cc2029424d852d020e0a2a061c0c304d208e47bb410ba62e0a52083c63d0d1903ae0cd80eb0049031e1f185a5116d008e0de80c68027004c01140ff8bca124a07ac1f104bd031e0e680c681e3107c22740eb81de0f7205ac0ef0189006e02d805d003602d206dc2b10652036a06fd131223250fc80340d38cde31bc01040238046027434640d1851225b41359302819703bc05d402d807a04c49e080cb0059030684682e922c902c62fd85ff045d01962f0837880c302c40664049803e03140bc8663003e22c402480c11d62093c32e802509ca0194943806080cb350c145809f071e0a1c03283030646144422185ad0609018601280491162350c285844300c2349c1dc835517324da415d82e508b613d428381ab01a2034c06f80e7983e2fbc5488b191831037e219842f22f5034e7a98f5d109a3c0a068c1ab13aa2c2c60d80751e99030600f809f196a197401280c10e8a08ba060c28b091a0e3c1828467033a047c999409588fa3c42008c01b00222174077941b0509020e16781d080cf2d5400f89a2805b003c93f809d031e065c0fe802d07b609f410d405f80be484a028d37d0fe500662e282d926b604aa002c1ff067203fc00c80050cc2126401285cd092a1b1c36d4005803211b40ff80ff047a02940028067012a21c420f8051010502560528f1d1e5a0b646a6406783fe0302002c23d1e5607fc07f80a50c96001479682d90182034a002c1ff0cba198c11e8f2b003211b407f80a51e3a00ec2e9800f000a17a404a80c100cd025615d80f0803307fc07f823d0672029404a801900a30afc0288efc8033003c00c8f2b03fe030478e88730f72205401d86c71e4e0dac79140198ba619842dc86c7003208b204ac23d03fe03fc19c80a51e5a0b6404a86610b7252040c44095812a174c03181ff1e560344325801f01a60bdc05e40d39e3a3c8c23e803b03fe020c12c88a524be3ba2068cf2b012a3c740ff80d1083e03042c5808281a307fc3a5811701a20f5405e40d19e563cb40ff80d10612042406f8f2501a6036479440df8076314a069c8730f6220641d984f11e4214ac23b831b07aa3ba2068cf2b1e5a00ec34080d90cd63ca40858f24812b3cb478e81ff009a0c4406880951e563c740ff8f2308fa35345d380bd24be2292068c5d30cc2179c20f8f410dea1254012409583fe107c30980bd0cfe497c79080d303623c7c3b68f2280cf07fc0ad80830c963162028c5d3001e19ec1bc805101e21a743a685f1046217ec0aa80f50d8e050c78f819923ce019c7938f2503860132028c5d3001e19ec1bc805101be0144178804d0576174c04a8f2a8183044c05e40958b8200dc007867b06f21b1c22c822d1e4e015c376820d27ca1ee4792879927510146178804d006e0aec2e9800f0cf60de40f7874d0be208c42fd81550bf23cac36381431dd2015c02883d91e4217042778095041a5024792406785760b6416b82bf1e5a013477e80f1117600440aa404b833a527a015d22b0ba6041c075851700ce039c1198327028e06f430d801f009603440e2813716fe198401581110d8e0c3408d87e313f6267c5988b29165a077c060411b803e061c0428139060e069497641118ba6019c0738233065a0854331866116fe041c193861b009603440fc87350d8e0c340ac8085165d041e073801f0c3606f40e283210049039e30d832f01ce173403392cd05060b4a073c1352456019c5bf85d301d6012c06880670c3607140fc86c702224ccc1418233031204fc193830d01ce2a6c04281870aa210a408387630a4e2ea2073c9fb166a2aa4596811b133e1bdc9c482af01ce2caa08dc071098e3c42088c0672599041e10c83068097019c96682830ba608cc1d0861b004a473402581110312173436680eb16fe041406881bd03f24ccc0228107005a11842ca809f0936046c1c6849d08d5046ea20818705c1044603385d30466051c1d0861b004a06f433185e5020e046a075c43d0a0903462e9806704660c9c96682bb0c360a0c07880eb008e0342078c5d303f208ea075c5d300ce08cc09f82bb271d03a64df84ff0a8a27ba06ec0ef0641036e0e583630589015615d805505a9032615c904d1ed6412c80c8141208d02c616c8404814b022c027c04f0515026e04e82628117225494940498092022a036d15b0df24562035c7df01d500d67cc803508fe3e4a02cc45f004900d69158f6500da3e842848ead00b2192c1f3806b006a))) (q (q (ReplayFast.packedGroup 6 0x1ec5bc80ff004501ee330803706f6198c01e922b003e1de403c8d2707064b9c04d40798cc2007c0c092fd262e06842af925b196a3d1c18081351e92032475980230acd01ae5a989a904420f3a034c00f08d501966a68ec6807f484401f87b70b4a12ca030c2bb0a7601841a0810901b5014e02980811015014e3a98c2680a31cf4280845c807f09ac37d80f2807308dc771403787ce00f4925402d81de00b2019c81f0111008e7a782351e450076052800080330c7400e8926802b3acc7b582391ef10026433910a800724d48974001816600048648009245640948bb801904d64504176856905a6000c08793c08007000c877922b204a002488c803d22f217547db4003a4560004864803d0012000c2d9917700324094135914105da008c88c908d046e45e416c85c506be00549c682eb22e201447db40238ad201a420e4019a2ee002488c80012192000c2d9803d22f20064336866b21de45c401186fb01724502011d3e509f213bc0b186f106be516c46b8192803300f48bc922b204a002488c82d900320d9c10380330189006600090c9013a002488c922b204a00f48bc86fb0df245048ba81a527fe00647994003801203fc0018020801302cc8bb8001219202c4004922b204a00f48bc85c507aa42344668f3306da00cc02994c50f621edc3de886b051609cc0328226801300f48bc8001219248ac81282e3077a04347db40038002044c8644001800202cc8bb4001a4564094011803700023ccc004914101de00e488c82d1022217b413385c10df600fc3e382570006023410687b70f6a1fec43783a51a0e060423692d8807f1bec3fc886d074a341c0c0846d019500e60008f33006e003c01f400987a200da000c037004617b4915902504ce17047088033020e446411e82090f621ee43e3878304ae0024046808f012600e48a0819f275e29ac06b800100f100e6915902504ce008c01985c1020e446411e82090f621f1c01c85ed04a618cc3db87fb0fc21ef401b8e1105a2072403590ef02124464915902505a200cc2e0823d04121edc3fd803d22f2025c37d83a503024682035c2d104ae023c006800904a6221414f807b062e19c40358278812f4464915902505a20dec01985c1047a08243db87fb10d645e437d83a50302025a083d22b204a00cc01b85ed04ce17040609141020e0aec17382fd041a43bc8bc84f70f61041e08880370182450400780452456409401985ed10c60b7c3d88107105e43ba060c2f5014d00e69159025006600dc2f68267007208f488c803d22f248ac81280c101e6039615d80a681831bd437d936b228100e69159025006600dc01185ed04ce1704104812512061ec423687c704ae023401c801f161900e61ac823f22821bfc8ba40379f6e008c2f6922b204a099c01e917910ca1ec43e3834904a5008e915902504ce0d5401b803d02364464011803922e247cc9c680c1047a031611b8f3325f64232060c31324560c4481291791f6e21943db87ef0f621ef488c82d9069e1d04072811722e603bc062843f0181017e22480b4807348ac81291791f6e00e44324023808a046c88c922b204a008c11e82371e66017c8464097a28201148bc922b204a087404b917518d645c2011d22b204a099c01e91790236446416c85890f6a21bc01b85ed023a0bac8a09257004608748ba411da4564094133803d22f2046c88c82d91551046e01b93931f6e00f48bc803706aa48ac8128267023645c48f983512719046e915902510ca1edc43582e30b82375208bd2fb01c900de01e922b204a43bc08b8fb7006e099c2e082cb041a1edc435835722820d548bc866d113645d40d283b50dea0d9a08bc35707a24502088c03d22f100060ae8000821701c4504410784ca13da05cc35f09f101962d18690807f00fc124921280bb2a5c136405b801e468201ec10b0d921b1c00f86610cc619743bc82a3022201940838025017200f43008683099a0a2a01ec01f0812126c973805d00b600f205cc6c70d92009400f80b8820f041c088c01f0d92147a085c6c70d920cba083c6c906c903ce2e080f2820b013c05d40f1a35e3d3a072cf3302ae3eda050c01f014100ae037802a81bb007c3bc816481ab060c03e404b8ba2007c145804b04c502b600f841f01ca035406e80c50159039620f94dc81bb007c3bc87c10311035600f87790f8208b2069c9a7140903360f781f51ff102ce33080ab809e0a52053c00f025d02863bc80a7061d01d607f8024800f2fd45b08afb051609cc00389c903c602840598a3f00ea2a547b483df248d01d605580b3186228fc0508afb181e0a2c1398007139201d414a8b612562079c61a863901ca200c0da879f0b2e4ca2059c0b315f5028657d80a101670d3451f40a1851602ac6078273000e27242628c2926660a540f18afb00ea028410b91b518de1acc059875881430a2c0558c0f04e6001c4e484c518520a5405082db189602ea059c95b0eba0c3c61a40ab851609cc003889480ef05447a64073866a01cc03b8075131101ce4cd807313e100f6232932a802300f40089212813719741f081888133007c3bc86bd0cad01b61c18203005d01a639d873f09d20622030c0cd00c25082020c0d50552455423791468047008c58580410a96042a020cb0b0a96008c0f287048047008c52f8553161d008e585854b0eca) (ReplayFast.packedGroup 6 0x198400480850035002e1dc800c8013002402c8f0a801300240598f188013007478b848124563af40d48029000a09ac37f825d001203640518ee705be192c2d9800a80530f4401a401d806a181400e8f0f08ee48ac0d081031d7a06a478d86cb101a205c3e387bb242200140148ee7153600249318d4d0dea0d5415d83b6803b007401ac3e72456181401a8a9b1d7a09ac002856905da0b4c01240359d7a040c78d8f0b006a0254a1f402d848e00b42658204807f011c24980750cba03740e983b1000a0b5401f8baa806f0f1c01b403b80760012029c5e507910146221802e805701a409a80210d7611ac02285d3032e063c01580af05820da4067404f81560a2c027863d0bca11cc04c800306a212a2027c0ab020a069498b4011809e0042026c04f00a5010e027877e807f013c3ba403d809e04e201dc04f00e500e60278042806f23041a24033809e05ca018c04f01d100be0278d26805b013c1c0402791820a9a011c04f1015007e4608656803b013c25d401b809e1f8a00bc8c10dd10056460872c8027013c0f5400d805e0012005c03d00163c6c01c8ed080172a9402e40078436016a002c00524563afa002cf23014a3c7401d80b31e5611f40028f090d923cb40038f2902661be4409800910d63ba41df8efd021a0134171834a800f152c0528f1d1e4602cc795847d000a3c243648f2d0b8e00ec1eb81ff1942001c2478f210bd6004c02b809d05da00541f88ed5101a205c40a87e1103221143cd87bb002e013417187f300363bf4005800d024604840ec801f0276196c792811527ca014429b86d10395003600680fd08ae059c792400b9e3a0f5c2e38f2d03fe015c04e80151daa11f401d83f1101a013417188170f761fcc00d879b10321ef46508f2701ee00742d1866b0cce19a414582730016048c09081d9003f007c0b4809101d9007e2f5845708aa05b425080ec8017003400580f908ae08ac29887eb0631007623e857680371f8407d86490cda087c5eb40178b8e0f5c053810d05763bf40a680e301ea3c92009c47d287e01340728d4c800f029478e80b31e463cac23e8006800b004c00280a51e3a0b6407140158226015a009c03d1e59004600783e4801304641f8400382920006009801f2456000433080d1013a19743bc800302a60982001c661002648ac00080d10162000a000c8cd0006004c060828b007a48ac330801f0062004412680b70012029430d85d30502000424384431a4e02ec119892708da0c4c8fe880d0fc2192485490f904ce3fe2004c661002a00dc0044015803e022c00040098026000c008865d0cc2030491580b7007a09341f3801500120b942394015802648ac330841f00965092004c0090c9d0046001865d0ad208ba004d22b000603044da80cd0062198400f864b101a205c3dd80090022082c00a8389018e005c00d88b11e99006e3f083d7002e3c0476e8f430cda19242f5821f0b4d005e11c808320d500468268f6b01063fe2004d04b233a2a3454340038006004c9158661007a00440688341001200b41888ace801300240104011802e002600480132456198408980d08013004c97d80032456198400f864b022600940c386c70cba198c2e9806f049a018469380bb08d608cc2368031016e111405286f5015a00042c18f770b4a06e48254003802648ac330801f0c960074004803d0cba198c00d8187049a008c2e98061002201bc0018d27017611ac119846d1e8e02dc32f881110de111437a80ad004e16940804023802e002200dc0090226005e008802080131984009922b01a2007c00b80090042000c1358b7f200e01bc6934017802648ac01e83410cc2034400e801f0c9600b40988f4700de401c8979131007e442a009c0170a96004a00bc03d003e1de4330801b002e482c39a87e2802f006c00b8023003e042c4d5401b802e00f4330801b067200cc394801d003e26ac070878d100a19745ab81e3079a01ec5bc403380360ce400b801f06f600cc4d58b5701c2078c1ef4033803a0f9c9158033007a007c3bc8661241602b439a80b51d8e3d443098eb2803748ac00e801707ce00f400f801b0066017c29d80bb00ca2d941d68b2a80cb0f9c330801f0152109c078401ba456008c00b803d0cc2007c3948341166e2d5c1888a09069a3c4400d92e680bf48ac01e801d07ce00cc29d801f0cc211b424d809f00ca017c075932a8067198400f93af03aa0d6200bc01f0cc200f400b801101a601da00bc033002d008e00f922b155e179455880ad157a1d740118995155e078c1e188070f1e1f8c0704013803e1de40098067051618f41b840678026007c3bc828b0c7a019c95881650715019e05685e516b9004e145922b0026008e1598339007a01bc05f846b0e01004e331803d245618f4330864b00d62abc0338b53003a00dc009837b004601c403c40238cc22d5c1bd8aaf0c96019c00f80712446008a009c661155e007401b864b00ce198c01e922b0c7a007c04480bb14d611b491987c500e2038412182410f16085c370801303164caca1f8f5080e301c4500406b803e02040468ab913522de43ae806b00e2281a046c663007a48ac31e801f0ef2198400e83e7006e022405d8a6b030a11b41e688070f5248cc0c592f301be0a9c4d04089803e4bf498b940f01a601e2040c37b007a18f4330801d02be)) (q (ReplayFast.packedGroup 4 0x198c0138018801b000c364807d0019003e007801300650036001922b0d92029c3088baa800f000c003804f001a1dac75891df24b6156c177848f037a06fc3898011814201445cc808701cd00360038c1b0016029404385d1190e2e64a4f814500a1002e14593331fe2174402440098fee001437d8009085e10b42a140098a8210cc79c4005800a10cc2179142800f000c01380030d7a177c3b3800b0002028432e821500120d4c003848d00220034022800f105e00da008c57123c9003600080030d9248ac8b5803d044a0f12003c0170d9248ac47989a5066e07140de81cd00fe001c25c805500790026001800b0cba1d9c91580a100120054208800f137a00ea004c0030d9202941a8800b0cba1af43b380010b62123400681490012014c00780d4801b000c005848d016202941a882bb000248ac050866108da012c2b280870046013446980c30179002e00186bd0ed6477c0df865d004e0a32004c00100061b240508661005a1f2400282c7006201f40088040800702843308009004a17942ef86c700561aec32e82d3003e48ac00b802100c600340528311061a23cc2fe87bf000650d4005400d803e179401f4009804a149c010800900170284915802f08d61b1c45084450e020b54021800a801322a498b81a500724b3413d922b00de) (q (ReplayFast.packedGroup 2 0x1244204001800e003400090710b6d00060068003000e186c00086c924560284330863d002a003c009807d0c224a4c002942d0fee00240e74015801a001c00080a10ed63ac48ef925b05de06ec0178113000a01b4450400d800e0284145800d0ed6496c1cc803a801b18f4001861b001e0034009c0030ba6) (ReplayFast.packedGroup 1 0x5588cd0bca000c3698003000e186c000804f014a001460d876b1d62477c92d855b037e002c0084005814a021c00080070ba6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30497 : (runProg 6 (evenMask 217) (s30497,get4 s30497 0) p30497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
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
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h42 h48 h70 h76 h84 h86 h88 h96 h104 h106 h114 h116 h124
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30497 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,Z7228,(R u1 Z3 1)⟩,⟨Z875,(R (R (R Z4941 u76 76) u86 86) u96 96),Z875,Z875⟩,⟨Z1786,(R (R (R (R Z5734 u42 42) u48 48) u96 96) u106 106),Z1786,Z1786⟩,⟨(R u113 Z2745 113),Z6526,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3832,Z7343,(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1161 88),(R (R Z5131 u42 42) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1941,Z5935,Z1941,Z1941⟩,⟨(R u113 Z2955 113),Z6660,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4228 u42 42) u84 84) u106 106),Z7629,(R u1 Z423 1)⟩,⟨Z1332,(R Z5284 u84 84),Z1332,Z1332⟩,⟨Z2218,Z6163,Z2218,Z2218⟩,⟨Z3199,(R Z6811 u104 104),Z3199,Z3199⟩⟩,⟨⟨Z671,Z4726,Z7768,Z671⟩,⟨Z1503,(R (R Z5436 u42 42) u106 106),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6314,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3355,Z7071,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3649,Z7248,(R u65 Z27 65)⟩,⟨Z934,(R (R (R Z4984 u42 42) u76 76) u106 106),Z934,Z934⟩,⟨Z1819,(R Z5775 u48 48),Z1819,Z1819⟩,⟨Z2787,Z6552,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z232 65),Z3883,(R Z7382 u104 104),(R u65 Z232 65)⟩,⟨Z1257,(R (R Z5175 u42 42) u106 106),Z1257,Z1257⟩,⟨Z1981,Z5985,Z1981,Z1981⟩,⟨(R u63 Z3037 63),Z6700,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4310 u86 86),(R Z7653 u104 104),(R Z483 u42 42)⟩,⟨Z1371,(R (R Z5323 u48 48) u86 86),Z1371,Z1371⟩,⟨(R (R Z2267 u48 48) u60 60),Z6196,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3224,Z6831,Z3224,Z3224⟩⟩,⟨⟨(R u70 Z715 70),(R Z4787 u86 86),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1520,(R Z5536 u96 96),Z1520,Z1520⟩,⟨(R u49 Z2514 49),Z6408,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3436,Z7116,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3694,Z7268,(R u65 Z64 65)⟩,⟨(R (R Z995 u24 24) u52 52),(R (R Z5025 u48 48) u76 76),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R u116 Z1854 116),(R (R Z5818 u42 42) u106 106),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u127 Z2847 127),Z6588,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4060 u76 76) u86 86),Z7439,(R u15 Z309 15)⟩,⟨Z1291,(R Z5212 u84 84),Z1291,Z1291⟩,⟨Z2034,Z6016,Z2034,Z2034⟩,⟨(R u124 (R u116 Z3108 116) 124),Z6754,(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩⟩,⟨⟨(R u79 Z551 79),Z4502,(R Z7690 u104 104),(R u79 Z551 79)⟩,⟨Z1399,(R Z5351 u86 86),Z1399,Z1399⟩,⟨Z2342,Z6230,Z2342,Z2342⟩,⟨(R u127 Z3251 127),Z6855,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4861 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5591 u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),Z6446,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3508,Z7151,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3746,(R Z7300 u104 104),(R u65 Z118 65)⟩,⟨(R Z1074 u86 86),(R Z5074 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1911,(R (R (R Z5849 u42 42) u48 48) u106 106),Z1911,Z1911⟩,⟨(R u116 (R u88 Z2898 88) 116),Z6628,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),Z4142,Z7567,(R (R Z376 u6 6) u24 24)⟩,⟨Z1307,(R Z5246 u84 84),Z1307,Z1307⟩,⟨(R Z2105 u42 42),Z6128,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3151 127),Z6777,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z585,(R (R Z4622 u42 42) u106 106),Z7726,Z585⟩,⟨Z1479,(R (R (R Z5383 u42 42) u86 86) u106 106),Z1479,Z1479⟩,⟨Z2382,Z6270,Z2382,Z2382⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7037,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4914 u42 42) u76 76) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5671,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 Z2679 116),Z6486,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3553,Z7183,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3619,Z7232,(R u1 Z8 1)⟩,⟨Z887,(R (R Z4951 u76 76) u86 86),Z887,Z887⟩,⟨Z1796,(R (R Z5747 u48 48) u96 96),Z1796,Z1796⟩,⟨Z2767,Z6535,Z2767,Z2767⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3848,Z7353,(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1218 88),(R Z5139 u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1956,Z5951,Z1956,Z1956⟩,⟨Z2965,Z6671,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),(R Z4242 u84 84),Z7635,(R u65 Z440 65)⟩,⟨Z1336,(R (R (R Z5293 u42 42) u84 84) u106 106),Z1336,Z1336⟩,⟨Z2230,Z6168,Z2230,Z2230⟩,⟨Z3208,Z6818,Z3208,Z3208⟩⟩,⟨⟨(R Z695 u6 6),(R (R (R Z4744 u42 42) u76 76) u106 106),Z7792,(R Z695 u6 6)⟩,⟨Z1508,Z5464,Z1508,Z1508⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6323 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3392,Z7095,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,Z7252,(R u65 Z31 65)⟩,⟨Z941,(R (R (R (R Z5005 u42 42) u76 76) u96 96) u106 106),Z941,Z941⟩,⟨Z1825,(R (R Z5789 u42 42) u106 106),Z1825,Z1825⟩,⟨(R (R Z2802 u86 86) u114 114),Z6563,(R (R Z2802 u86 86) u114 114),(R (R Z2802 u86 86) u114 114)⟩⟩,⟨⟨(R u70 Z277 70),(R Z3959 u48 48),(R Z7416 u104 104),(R u70 Z277 70)⟩,⟨Z1264,(R (R Z5194 u84 84) u86 86),Z1264,Z1264⟩,⟨Z2001,Z5991,Z2001,Z2001⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6731,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z502,(R Z4406 u48 48),Z7665,Z502⟩,⟨Z1382,(R Z5330 u86 86),Z1382,Z1382⟩,⟨(R (R Z2290 u76 76) u106 106),Z6204,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3228,Z6835,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4795 u48 48) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1533,(R (R Z5544 u42 42) u106 106),Z1533,Z1533⟩,⟨(R u113 Z2530 113),Z6418,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3456,Z7120,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3701,(R Z7273 u104 104),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1027,(R Z5030 u76 76),Z1027,Z1027⟩,⟨(R u116 Z1864 116),(R Z5824 u48 48),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2855,(R Z6602 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z334 79),(R Z4084 u76 76),(R Z7446 u104 104),(R u79 Z334 79)⟩,⟨Z1295,(R (R Z5224 u84 84) u96 96),Z1295,Z1295⟩,⟨Z2042,Z6028,Z2042,Z2042⟩,⟨(R u124 (R u116 Z3112 116) 124),Z6758,(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4538 u48 48) u96 96),Z7697,(R Z562 u76 76)⟩,⟨Z1406,(R (R Z5359 u48 48) u86 86),Z1406,Z1406⟩,⟨Z2347,Z6242,Z2347,Z2347⟩,⟨(R u127 Z3255 127),(R Z6863 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4869 u42 42) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5607 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,Z6456,Z2594,Z2594⟩,⟨Z3521,Z7162,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,Z7322,(R u65 Z129 65)⟩,⟨Z1085,(R Z5079 u86 86),Z1085,Z1085⟩,⟨Z1922,(R Z5870 u48 48),Z1922,Z1922⟩,⟨(R u49 Z2917 49),(R Z6634 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z4178,Z7577,(R u88 (R u70 Z382 70) 88)⟩,⟨Z1318,(R (R (R (R Z5261 u42 42) u84 84) u96 96) u106 106),Z1318,Z1318⟩,⟨Z2121,Z6138,Z2121,Z2121⟩,⟨(R u127 Z3162 127),Z6782,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4654 u42 42) u106 106),Z7739,(R u15 Z620 15)⟩,⟨Z1490,(R (R Z5393 u48 48) u86 86),Z1490,Z1490⟩,⟨Z2389,Z6278,Z2389,Z2389⟩,⟨(R u127 (R u124 Z3296 124) 127),Z7043,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4924 u76 76) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1733 u42 42),(R (R Z5692 u42 42) u106 106),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2700,Z6492,Z2700,Z2700⟩,⟨Z3561,Z7191,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,Z7237,(R u65 Z19 65)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z4972 u42 42) u76 76) u106 106),(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨Z1808,(R Z5757 u48 48),Z1808,Z1808⟩,⟨Z2774,(R Z6541 u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z207 1),Z3866,Z7360,(R u1 Z207 1)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5150 u42 42) u106 106),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u70 Z1960 70),Z5964,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R (R Z2989 u42 42) u60 60),Z6682,(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4274 u86 86),Z7641,(R u65 Z449 65)⟩,⟨Z1340,(R (R Z5299 u48 48) u84 84),Z1340,Z1340⟩,⟨Z2238,Z6176,Z2238,Z2238⟩,⟨Z3214,(R Z6822 u104 104),Z3214,Z3214⟩⟩,⟨⟨Z704,(R (R Z4761 u42 42) u106 106),Z7810,Z704⟩,⟨Z1512,(R Z5510 u96 96),Z1512,Z1512⟩,⟨(R Z2502 u104 104),Z6336,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3399,Z7107,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,(R Z7258 u104 104),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R Z5012 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1833,(R (R (R Z5798 u42 42) u48 48) u106 106),Z1833,Z1833⟩,⟨(R u63 Z2814 63),Z6568,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u70 Z288 70),Z4012,Z7425,(R u70 Z288 70)⟩,⟨Z1282,(R (R Z5198 u84 84) u86 86),Z1282,Z1282⟩,⟨Z2016,(R Z6003 u104 104),Z2016,Z2016⟩,⟨(R u127 Z3062 127),Z6738,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4450,(R Z7672 u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨Z1389,(R Z5334 u86 86),Z1389,Z1389⟩,⟨Z2318,Z6210,Z2318,Z2318⟩,⟨(R u63 Z3234 63),Z6840,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4816,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5555 u48 48),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2534 113),(R Z6424 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3488,Z7124,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3716,Z7286,Z88⟩,⟨Z1038,(R (R (R (R Z5038 u42 42) u48 48) u76 76) u106 106),Z1038,Z1038⟩,⟨Z1892,(R Z5834 u48 48),Z1892,Z1892⟩,⟨(R (R Z2881 u24 24) u52 52),Z6610,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4098 u76 76),(R Z7454 u104 104),(R u79 Z343 79)⟩,⟨Z1299,(R Z5229 u84 84),Z1299,Z1299⟩,⟨(R Z2051 u48 48),Z6108,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u124 Z3116 124),Z6763,(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨Z573,Z4560,(R Z7705 u104 104),Z573⟩,⟨(R u124 Z1424 124),(R (R (R (R Z5366 u42 42) u86 86) u96 96) u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2358,Z6250,Z2358,Z2358⟩,⟨(R u127 Z3259 127),(R Z6868 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4883 u42 42) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1629,(R (R Z5637 u42 42) u106 106),Z1629,Z1629⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6466 u104 104),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3528,Z7172,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z158,Z3814,Z7333,Z158⟩,⟨(R (R Z1102 u6 6) u24 24),(R Z5087 u86 86),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨Z1926,Z5891,Z1926,Z1926⟩,⟨(R u49 Z2930 49),(R Z6640 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R Z4206 u84 84),Z7592,(R u88 (R u70 Z393 70) 88)⟩,⟨Z1324,(R Z5268 u84 84),Z1324,Z1324⟩,⟨(R Z2134 u106 106),(R Z6144 u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3166 127),(R Z6786 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4678 u48 48),(R Z7748 u104 104),(R u15 Z634 15)⟩,⟨Z1494,(R (R (R Z5400 u42 42) u86 86) u106 106),Z1494,Z1494⟩,⟨(R Z2396 u106 106),Z6291,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3320,Z7053,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R (R Z4930 u42 42) u76 76) u84 84) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1737 u42 42),(R (R Z5713 u48 48) u96 96),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2727 113),Z6504,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3589,Z7198,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R Z7241 u104 104),(R u65 Z23 65)⟩,⟨Z922,(R Z4978 u76 76),Z922,Z922⟩,⟨Z1814,(R (R Z5769 u42 42) u106 106),Z1814,Z1814⟩,⟨Z2778,Z6547,Z2778,Z2778⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3875,(R Z7370 u104 104),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1236,(R (R Z5165 u42 42) u106 106),Z1236,Z1236⟩,⟨(R u70 Z1970 70),Z5978,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u124 Z2995 124),Z6695,(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨Z462,(R Z4292 u86 86),(R Z7645 u104 104),Z462⟩,⟨Z1364,(R Z5314 u86 86),Z1364,Z1364⟩,⟨Z2251,Z6188,Z2251,Z2251⟩,⟨Z3220,Z6827,Z3220,Z3220⟩⟩,⟨⟨Z710,(R Z4775 u84 84),(R Z7828 u104 104),Z710⟩,⟨Z1516,(R (R Z5525 u42 42) u106 106),Z1516,Z1516⟩,⟨(R u49 Z2509 49),Z6348,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3418,(R Z7111 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,Z7264,(R u1 Z44 1)⟩,⟨Z973,(R (R Z5017 u48 48) u76 76),Z973,Z973⟩,⟨(R u116 Z1847 116),(R Z5803 u48 48),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u127 Z2837 127),Z6579,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z4040,Z7434,(R (R u70 Z296 70) u86 86)⟩,⟨Z1287,(R (R (R Z5204 u48 48) u84 84) u86 86),Z1287,Z1287⟩,⟨(R Z2028 u104 104),Z6008,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u124 Z3101 124),Z6748,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u15 Z518 15),Z4478,Z7683,(R u15 Z518 15)⟩,⟨Z1394,(R Z5340 u86 86),Z1394,Z1394⟩,⟨Z2329,Z6218,Z2329,Z2329⟩,⟨(R u63 Z3247 63),Z6847,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4848,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R (R Z5568 u42 42) u48 48) u106 106),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2538 113),Z6434,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3495,Z7132,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3729,Z7296,(R u1 Z104 1)⟩,⟨Z1064,(R (R Z5051 u48 48) u76 76),Z1064,Z1064⟩,⟨Z1897,(R (R Z5842 u42 42) u106 106),Z1897,Z1897⟩,⟨(R (R Z2885 u24 24) u52 52),Z6623,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨Z360,(R Z4118 u76 76),(R Z7472 u104 104),Z360⟩,⟨Z1303,(R Z5237 u84 84),Z1303,Z1303⟩,⟨(R Z2056 u48 48),Z6120,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u63 Z3125 63),Z6770,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z580,(R Z4576 u48 48),(R Z7714 u104 104),Z580⟩,⟨Z1464,(R (R (R Z5375 u42 42) u86 86) u106 106),Z1464,Z1464⟩,⟨(R (R Z2374 u42 42) u48 48),Z6258,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨(R u127 Z3263 127),Z6877,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4894 u48 48),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5659 u48 48) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),Z6474,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3539,Z7177,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z162,Z3828,Z7338,Z162⟩,⟨(R Z1154 u24 24),Z5114,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1932,Z5911,Z1932,Z1932⟩,⟨(R u113 Z2946 113),(R Z6651 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4218 u84 84),(R Z7616 u104 104),(R u1 Z411 1)⟩,⟨Z1328,(R Z5277 u84 84),Z1328,Z1328⟩,⟨Z2197,Z6152,Z2197,Z2197⟩,⟨Z3194,Z6792,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z648 79),Z4706,(R Z7753 u104 104),(R u79 Z648 79)⟩,⟨Z1499,(R (R Z5414 u48 48) u86 86),Z1499,Z1499⟩,⟨(R Z2400 u106 106),Z6302,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3327,(R Z7061 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4936 u76 76) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R (R Z5725 u42 42) u96 96) u106 106),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u113 Z2738 113),Z6512,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3598,(R Z7220 u104 104),Z3598,Z3598⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,Z7229,(R u1 Z4 1)⟩,⟨Z877,(R (R Z4942 u76 76) u86 86),Z877,Z877⟩,⟨Z1787,(R (R (R Z5735 u42 42) u96 96) u106 106),Z1787,Z1787⟩,⟨Z2750,Z6527,Z2750,Z2750⟩⟩,⟨⟨(R Z189 u76 76),Z3842,(R Z7346 u104 104),(R Z189 u76 76)⟩,⟨(R u88 Z1162 88),(R Z5134 u48 48),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z1948 u6 6),Z5938,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u113 Z2956 113),Z6667,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4232 u84 84),Z7632,(R u1 Z426 1)⟩,⟨Z1333,(R (R (R Z5285 u42 42) u84 84) u106 106),Z1333,Z1333⟩,⟨Z2223,Z6164,Z2223,Z2223⟩,⟨Z3200,Z6814,Z3200,Z3200⟩⟩,⟨⟨Z690,(R (R Z4735 u76 76) u86 86),(R Z7777 u104 104),Z690⟩,⟨Z1504,(R Z5439 u48 48),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6318,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3357,(R Z7075 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,Z7249,(R u65 Z28 65)⟩,⟨Z935,(R (R (R Z4995 u42 42) u76 76) u106 106),Z935,Z935⟩,⟨Z1820,(R Z5779 u48 48),Z1820,Z1820⟩,⟨Z2793,Z6555,Z2793,Z2793⟩⟩,⟨⟨(R u65 Z237 65),Z3886,Z7390,(R u65 Z237 65)⟩,⟨Z1259,(R (R Z5177 u42 42) u106 106),Z1259,Z1259⟩,⟨Z1983,Z5986,Z1983,Z1983⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6710,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4332,Z7655,(R Z484 u42 42)⟩,⟨Z1375,(R Z5327 u86 86),Z1375,Z1375⟩,⟨(R u124 Z2274 124),Z6198,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3225,(R Z6832 u104 104),Z3225,Z3225⟩⟩,⟨⟨Z716,(R (R Z4788 u86 86) u96 96),Z716,Z716⟩,⟨Z1522,(R (R Z5538 u48 48) u96 96),Z1522,Z1522⟩,⟨(R u49 Z2515 49),Z6410,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3437,Z7117,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3696,Z7270,(R u65 Z65 65)⟩,⟨(R (R Z996 u24 24) u52 52),(R Z5026 u76 76),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨(R u116 Z1858 116),(R (R (R Z5819 u42 42) u48 48) u106 106),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u127 Z2849 127),Z6596,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4070 u76 76),Z7440,(R u15 Z320 15)⟩,⟨Z1292,(R (R (R Z5215 u42 42) u84 84) u106 106),Z1292,Z1292⟩,⟨Z2036,Z6022,Z2036,Z2036⟩,⟨(R u124 Z3109 124),Z6755,(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4510,Z7692,(R u79 Z555 79)⟩,⟨Z1400,(R (R Z5352 u86 86) u96 96),Z1400,Z1400⟩,⟨Z2343,Z6231,Z2343,Z2343⟩,⟨(R u127 Z3252 127),(R Z6856 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4864 u48 48),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5598 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),Z6448,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3510,(R Z7153 u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,Z7302,(R u65 Z126 65)⟩,⟨Z1075,(R Z5075 u86 86),Z1075,Z1075⟩,⟨Z1918,(R (R Z5851 u42 42) u106 106),Z1918,Z1918⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z6630 u104 104),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),(R Z4146 u96 96),(R Z7571 u104 104),(R (R Z377 u6 6) u24 24)⟩,⟨Z1308,(R Z5248 u84 84),Z1308,Z1308⟩,⟨(R Z2107 u42 42),Z6130,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3152 127),Z6778,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z588,(R Z4634 u48 48),Z7728,Z588⟩,⟨Z1480,(R (R Z5386 u48 48) u86 86),Z1480,Z1480⟩,⟨Z2383,Z6272,Z2383,Z2383⟩,⟨(R u127 Z3292 127),Z7040,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4917 u48 48) u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5679,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 (R u116 Z2681 116) 124),Z6488,(R u124 (R u116 Z2681 116) 124),(R u124 (R u116 Z2681 116) 124)⟩,⟨Z3557,Z7186,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3620,Z7233,(R u1 Z9 1)⟩,⟨Z888,(R Z4966 u76 76),Z888,Z888⟩,⟨Z1797,(R (R Z5749 u48 48) u96 96),Z1797,Z1797⟩,⟨Z2768,Z6536,Z2768,Z2768⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3849,Z7354,(R (R Z193 u76 76) u84 84)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R (R Z5141 u42 42) u96 96) u106 106),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u70 Z1957 70),Z5958,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R (R Z2986 u42 42) u60 60),Z6672,(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4250 u84 84),(R Z7636 u104 104),(R u65 Z441 65)⟩,⟨Z1337,(R (R (R (R Z5294 u42 42) u48 48) u84 84) u106 106),Z1337,Z1337⟩,⟨Z2235,Z6170,Z2235,Z2235⟩,⟨Z3210,Z6819,Z3210,Z3210⟩⟩,⟨⟨(R Z696 u6 6),(R (R Z4747 u48 48) u76 76),(R Z7798 u104 104),(R Z696 u6 6)⟩,⟨Z1509,(R (R Z5489 u42 42) u106 106),Z1509,Z1509⟩,⟨Z2492,Z6328,Z2492,Z2492⟩,⟨Z3393,Z7096,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,Z7253,(R u65 Z32 65)⟩,⟨Z943,(R (R Z5006 u76 76) u96 96),Z943,Z943⟩,⟨Z1827,(R Z5792 u48 48),Z1827,Z1827⟩,⟨(R (R Z2804 u86 86) u114 114),Z6564,(R (R Z2804 u86 86) u114 114),(R (R Z2804 u86 86) u114 114)⟩⟩,⟨⟨(R u70 Z282 70),(R Z3976 u76 76),Z7422,(R u70 Z282 70)⟩,⟨Z1265,(R (R Z5195 u84 84) u86 86),Z1265,Z1265⟩,⟨Z2002,Z5992,Z2002,Z2002⟩,⟨(R u127 Z3056 127),Z6733,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4422,(R Z7668 u104 104),(R Z506 u76 76)⟩,⟨Z1383,(R Z5331 u86 86),Z1383,Z1383⟩,⟨Z2295,(R Z6206 u104 104),Z2295,Z2295⟩,⟨Z3229,Z6837,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z728 15),(R Z4798 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1536,(R Z5547 u48 48),Z1536,Z1536⟩,⟨(R u113 Z2531 113),Z6420,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,(R Z7121 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3703,(R Z7276 u104 104),(R u65 Z69 65)⟩,⟨Z1031,(R (R Z5032 u48 48) u76 76),Z1031,Z1031⟩,⟨(R Z1866 u104 104),(R Z5828 u48 48),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2859,(R Z6603 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z335 79),(R Z4092 u76 76),Z7448,(R u79 Z335 79)⟩,⟨Z1296,(R Z5225 u84 84),Z1296,Z1296⟩,⟨Z2043,Z6102,Z2043,Z2043⟩,⟨(R u124 Z3113 124),Z6759,(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨Z567,(R (R Z4540 u48 48) u96 96),(R Z7698 u104 104),Z567⟩,⟨Z1408,(R Z5362 u86 86),Z1408,Z1408⟩,⟨Z2348,Z6244,Z2348,Z2348⟩,⟨(R u127 Z3256 127),(R Z6864 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4872 u48 48),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1618,(R (R Z5610 u42 42) u106 106),Z1618,Z1618⟩,⟨(R u49 Z2610 49),Z6460,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3522,Z7165,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,(R Z7325 u104 104),(R u65 Z130 65)⟩,⟨Z1094,(R (R (R Z5081 u42 42) u86 86) u106 106),Z1094,Z1094⟩,⟨Z1923,Z5875,Z1923,Z1923⟩,⟨(R u49 Z2920 49),(R Z6635 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z385 88),Z4186,Z7586,(R u88 Z385 88)⟩,⟨Z1320,(R (R (R Z5264 u48 48) u84 84) u96 96),Z1320,Z1320⟩,⟨(R Z2130 u106 106),Z6140,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3163 127),Z6783,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4658 u42 42) u48 48) u106 106),Z7740,(R u15 Z621 15)⟩,⟨Z1491,(R (R (R Z5397 u42 42) u86 86) u106 106),Z1491,Z1491⟩,⟨Z2390,Z6280,Z2390,Z2390⟩,⟨(R u127 Z3298 127),(R Z7046 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R (R Z4926 u76 76) u84 84) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1734 u42 42),(R Z5702 u48 48),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2706 49),Z6494,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3574,Z7192,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,Z7238,(R u65 Z20 65)⟩,⟨(R (R Z914 u84 84) u114 114),(R Z4973 u76 76),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1809,(R (R Z5761 u42 42) u106 106),Z1809,Z1809⟩,⟨Z2775,(R Z6543 u104 104),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z211 1),Z3868,Z7361,(R u1 Z211 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z5156,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z1967,Z5966,Z1967,Z1967⟩,⟨(R Z2990 u42 42),Z6686,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4276 u86 86),Z7642,(R u65 Z450 65)⟩,⟨Z1341,(R (R Z5307 u48 48) u84 84),Z1341,Z1341⟩,⟨Z2240,Z6182,Z2240,Z2240⟩,⟨Z3217,Z6823,Z3217,Z3217⟩⟩,⟨⟨(R u70 Z705 70),Z4767,(R Z7818 u104 104),(R u70 Z705 70)⟩,⟨Z1513,(R (R Z5514 u42 42) u106 106),Z1513,Z1513⟩,⟨Z2503,Z6342,Z2503,Z2503⟩,⟨Z3412,Z7108,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,Z7259,(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5014 u42 42) u76 76) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1836,(R (R Z5799 u42 42) u106 106),Z1836,Z1836⟩,⟨(R u63 Z2815 63),Z6572,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u70 Z291 70),(R (R Z4022 u42 42) u106 106),(R Z7427 u104 104),(R u70 Z291 70)⟩,⟨Z1283,(R (R Z5200 u84 84) u86 86),Z1283,Z1283⟩,⟨(R Z2024 u104 104),(R Z6004 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3063 127),(R Z6741 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4454 u48 48),Z7678,(R Z510 u106 106)⟩,⟨Z1390,(R (R Z5336 u48 48) u86 86),Z1390,Z1390⟩,⟨Z2319,Z6212,Z2319,Z2319⟩,⟨(R u63 Z3235 63),(R Z6841 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4822 u48 48),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1549 u96 96),(R Z5562 u48 48),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2535 113),Z6428,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3489,Z7126,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,Z7288,(R u1 Z91 1)⟩,⟨Z1045,(R (R (R Z5039 u42 42) u76 76) u106 106),Z1045,Z1045⟩,⟨Z1893,(R (R Z5838 u42 42) u106 106),Z1893,Z1893⟩,⟨(R (R Z2882 u24 24) u52 52),Z6612,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4100 u76 76),Z7459,(R u79 Z344 79)⟩,⟨Z1300,(R (R Z5231 u48 48) u84 84),Z1300,Z1300⟩,⟨(R Z2052 u48 48),Z6110,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u124 (R u116 Z3117 116) 124),Z6764,(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩⟩,⟨⟨Z576,(R (R Z4564 u42 42) u106 106),Z7708,Z576⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z5369 u48 48) u86 86) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2368,Z6252,Z2368,Z2368⟩,⟨(R u127 Z3260 127),Z6870,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4884 u42 42) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1630 u24 24),(R Z5653 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6468 u104 104),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3531,Z7173,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z159,Z3816,Z7335,Z159⟩,⟨Z1129,(R Z5098 u48 48),Z1129,Z1129⟩,⟨Z1927,Z5895,Z1927,Z1927⟩,⟨(R u49 Z2932 49),(R Z6646 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4210 u84 84) u96 96),Z7596,(R u88 Z396 88)⟩,⟨Z1325,(R Z5269 u84 84),Z1325,Z1325⟩,⟨Z2135,Z6146,Z2135,Z2135⟩,⟨Z3175,Z6788,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z645 79),(R Z4680 u48 48),(R Z7749 u104 104),(R u79 Z645 79)⟩,⟨Z1495,(R (R Z5404 u48 48) u86 86),Z1495,Z1495⟩,⟨(R Z2397 u106 106),Z6292,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3324,Z7056,Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4931 u76 76) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z5716 u96 96),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u113 Z2731 113),(R Z6506 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3591,Z7200,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,Z7243,(R u65 Z24 65)⟩,⟨Z924,(R (R Z4980 u76 76) u96 96),Z924,Z924⟩,⟨Z1815,(R (R (R Z5770 u42 42) u48 48) u106 106),Z1815,Z1815⟩,⟨Z2779,Z6548,Z2779,Z2779⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3880,Z7375,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1247,(R Z5168 u48 48),Z1247,Z1247⟩,⟨(R Z1971 u104 104),Z5980,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u124 Z3004 124),Z6696,(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨Z471,(R Z4294 u86 86),Z7647,Z471⟩,⟨Z1366,(R Z5315 u86 86),Z1366,Z1366⟩,⟨(R (R (R Z2263 u42 42) u48 48) u60 60),Z6190,(R (R (R Z2263 u42 42) u48 48) u60 60),(R (R (R Z2263 u42 42) u48 48) u60 60)⟩,⟨Z3221,Z6828,Z3221,Z3221⟩⟩,⟨⟨(R u70 Z711 70),(R (R (R Z4777 u42 42) u84 84) u106 106),(R Z7829 u104 104),(R u70 Z711 70)⟩,⟨Z1517,Z5531,Z1517,Z1517⟩,⟨(R u49 Z2510 49),Z6402,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3420,Z7112,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3690,(R Z7265 u104 104),(R u1 Z45 1)⟩,⟨Z978,(R Z5020 u76 76),Z978,Z978⟩,⟨Z1848,(R Z5811 u48 48),Z1848,Z1848⟩,⟨(R u127 Z2840 127),Z6580,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),Z4046,Z7435,(R (R u70 Z297 70) u86 86)⟩,⟨Z1288,(R (R Z5205 u84 84) u86 86),Z1288,Z1288⟩,⟨Z2029,Z6010,Z2029,Z2029⟩,⟨(R u124 (R u116 Z3105 116) 124),Z6749,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨(R u15 Z519 15),Z4482,Z7687,(R u15 Z519 15)⟩,⟨Z1395,(R (R Z5341 u86 86) u96 96),Z1395,Z1395⟩,⟨Z2330,Z6220,Z2330,Z2330⟩,⟨(R u127 Z3248 127),(R Z6849 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4855 u48 48) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1553,(R Z5577 u48 48),Z1553,Z1553⟩,⟨(R (R u113 Z2540 113) u114 114),Z6436,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3496,Z7136,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,Z7297,(R u65 Z115 65)⟩,⟨(R Z1070 u86 86),(R (R Z5053 u48 48) u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1899,(R (R (R Z5843 u42 42) u48 48) u106 106),Z1899,Z1899⟩,⟨(R u116 Z2886 116),Z6624,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z371,(R Z4122 u84 84),(R Z7473 u104 104),Z371⟩,⟨Z1304,(R Z5238 u84 84),Z1304,Z1304⟩,⟨Z2083,Z6122,Z2083,Z2083⟩,⟨(R u63 Z3127 63),Z6771,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z581,(R (R Z4594 u42 42) u106 106),(R Z7716 u104 104),Z581⟩,⟨Z1470,(R Z5377 u86 86),Z1470,Z1470⟩,⟨Z2376,Z6262,Z2376,Z2376⟩,⟨(R u63 Z3266 63),Z6879,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4898 u48 48),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5662 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),Z6476,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3540,Z7178,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z163,Z3829,Z7339,Z163⟩,⟨(R u88 Z1156 88),(R Z5127 u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1935,Z5914,Z1935,Z1935⟩,⟨(R u113 Z2947 113),(R Z6652 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4222 u84 84),(R Z7617 u104 104),(R u1 Z414 1)⟩,⟨Z1329,(R (R (R Z5278 u42 42) u84 84) u106 106),Z1329,Z1329⟩,⟨Z2209,Z6154,Z2209,Z2209⟩,⟨Z3195,Z6806,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z659 79),(R Z4710 u48 48),Z7759,(R u79 Z659 79)⟩,⟨Z1500,Z5418,Z1500,Z1500⟩,⟨Z2401,Z6306,Z2401,Z2401⟩,⟨Z3328,Z7066,Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4938 u76 76) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z5728 u48 48) u96 96),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u113 Z2739 113),Z6514,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3602,Z7222,Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,Z7230,(R u1 Z5 1)⟩,⟨Z885,(R (R (R (R Z4945 u42 42) u76 76) u86 86) u106 106),Z885,Z885⟩,⟨Z1788,(R (R (R Z5737 u42 42) u96 96) u106 106),Z1788,Z1788⟩,⟨Z2753,Z6531,Z2753,Z2753⟩⟩,⟨⟨(R Z190 u84 84),Z3845,Z7348,(R Z190 u84 84)⟩,⟨Z1171,Z5137,Z1171,Z1171⟩,⟨(R Z1949 u6 6),Z5939,(R Z1949 u6 6),(R Z1949 u6 6)⟩,⟨(R u113 Z2958 113),Z6668,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4234 u84 84),Z7633,(R u65 Z434 65)⟩,⟨Z1334,(R (R Z5288 u48 48) u84 84),Z1334,Z1334⟩,⟨Z2224,Z6166,Z2224,Z2224⟩,⟨Z3201,Z6816,Z3201,Z3201⟩⟩,⟨⟨(R Z692 u6 6),(R Z4737 u76 76),(R Z7780 u104 104),(R Z692 u6 6)⟩,⟨Z1505,(R (R Z5447 u42 42) u106 106),Z1505,Z1505⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6320,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3359,Z7077,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3654,(R Z7250 u104 104),(R u65 Z29 65)⟩,⟨Z938,(R (R Z5002 u76 76) u96 96),Z938,Z938⟩,⟨Z1822,(R Z5783 u48 48),Z1822,Z1822⟩,⟨(R Z2800 u114 114),Z6556,(R Z2800 u114 114),(R Z2800 u114 114)⟩⟩,⟨⟨(R u65 Z239 65),Z3923,Z7391,(R u65 Z239 65)⟩,⟨Z1260,(R Z5187 u48 48),Z1260,Z1260⟩,⟨Z1984,Z5988,Z1984,Z1984⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6711,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4342 u42 42) u106 106),Z7658,(R Z485 u42 42)⟩,⟨Z1376,(R Z5328 u86 86),Z1376,Z1376⟩,⟨(R u124 Z2276 124),Z6200,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3226,Z6833,Z3226,Z3226⟩⟩,⟨⟨(R u70 Z717 70),(R Z4789 u86 86),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1525,(R Z5541 u96 96),Z1525,Z1525⟩,⟨(R u49 Z2518 49),Z6412,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3451,Z7118,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3697,Z7271,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1023,(R Z5028 u76 76),Z1023,Z1023⟩,⟨Z1859,(R (R Z5822 u42 42) u106 106),Z1859,Z1859⟩,⟨(R u127 Z2850 127),Z6599,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4074 u76 76),Z7442,(R u79 Z328 79)⟩,⟨Z1293,(R Z5222 u84 84),Z1293,Z1293⟩,⟨Z2037,Z6026,Z2037,Z2037⟩,⟨(R u124 Z3110 124),Z6756,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4522 u96 96),Z7693,(R u79 Z556 79)⟩,⟨Z1402,(R Z5354 u86 86),Z1402,Z1402⟩,⟨Z2344,Z6232,Z2344,Z2344⟩,⟨(R u127 Z3253 127),Z6861,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4867,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5599 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2550 49),Z6452,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3514,(R Z7156 u104 104),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,Z7305,(R u65 Z127 65)⟩,⟨Z1081,(R (R Z5077 u86 86) u96 96),Z1081,Z1081⟩,⟨Z1919,(R Z5853 u48 48),Z1919,Z1919⟩,⟨Z2912,(R Z6631 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R Z378 u24 24),Z4158,Z7573,(R Z378 u24 24)⟩,⟨Z1315,(R (R Z5258 u84 84) u96 96),Z1315,Z1315⟩,⟨(R Z2108 u42 42),Z6132,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3153 127),Z6780,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z590,(R (R Z4650 u42 42) u106 106),(R Z7734 u104 104),Z590⟩,⟨Z1482,(R Z5389 u86 86),Z1482,Z1482⟩,⟨Z2384,Z6274,Z2384,Z2384⟩,⟨(R u127 Z3293 127),Z7041,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z4921 u76 76) u84 84) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5688 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 (R u116 Z2690 116) 124),Z6490,(R u124 (R u116 Z2690 116) 124),(R u124 (R u116 Z2690 116) 124)⟩,⟨Z3559,Z7187,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3632,Z7234,(R u1 Z12 1)⟩,⟨Z889,(R (R Z4968 u76 76) u96 96),Z889,Z889⟩,⟨Z1798,Z5753,Z1798,Z1798⟩,⟨Z2769,Z6539,Z2769,Z2769⟩⟩,⟨⟨Z194,Z3854,(R Z7355 u104 104),Z194⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5144 u48 48) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z1958,Z5960,Z1958,Z1958⟩,⟨(R Z2987 u60 60),Z6674,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4266 u86 86),Z7638,(R u65 Z446 65)⟩,⟨Z1338,(R (R (R Z5295 u42 42) u84 84) u106 106),Z1338,Z1338⟩,⟨Z2236,Z6172,Z2236,Z2236⟩,⟨Z3212,Z6820,Z3212,Z3212⟩⟩,⟨⟨(R Z697 u6 6),Z4756,(R Z7799 u104 104),(R Z697 u6 6)⟩,⟨Z1510,(R (R (R Z5490 u42 42) u48 48) u106 106),Z1510,Z1510⟩,⟨Z2493,Z6330,Z2493,Z2493⟩,⟨Z3395,(R Z7100 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3666,Z7255,(R u65 Z34 65)⟩,⟨Z960,(R (R (R Z5008 u48 48) u76 76) u96 96),Z960,Z960⟩,⟨Z1829,(R (R Z5796 u42 42) u106 106),Z1829,Z1829⟩,⟨(R (R Z2805 u86 86) u114 114),Z6566,(R (R Z2805 u86 86) u114 114),(R (R Z2805 u86 86) u114 114)⟩⟩,⟨⟨(R u70 Z284 70),(R Z3984 u84 84),Z7423,(R u70 Z284 70)⟩,⟨Z1273,(R (R Z5196 u84 84) u86 86),Z1273,Z1273⟩,⟨Z2003,Z5995,Z2003,Z2003⟩,⟨(R u127 Z3057 127),Z6736,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4426 u96 96),(R Z7669 u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨Z1387,(R Z5332 u86 86),Z1387,Z1387⟩,⟨Z2300,(R Z6207 u104 104),Z2300,Z2300⟩,⟨(R u63 Z3232 63),Z6838,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4813,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1545,Z5550,Z1545,Z1545⟩,⟨(R u113 Z2532 113),(R Z6422 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3462,Z7122,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3704,(R Z7277 u104 104),(R u65 Z70 65)⟩,⟨Z1032,(R (R (R Z5036 u42 42) u76 76) u106 106),Z1032,Z1032⟩,⟨Z1871,Z5829,Z1871,Z1871⟩,⟨Z2862,(R Z6604 u104 104),Z2862,Z2862⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4094 u42 42) u76 76) u106 106),Z7451,(R u79 Z340 79)⟩,⟨Z1297,(R Z5227 u84 84),Z1297,Z1297⟩,⟨Z2046,Z6104,Z2046,Z2046⟩,⟨(R u124 (R u116 Z3114 116) 124),Z6760,(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩⟩,⟨⟨Z568,(R Z4542 u96 96),Z7700,Z568⟩,⟨Z1411,(R (R Z5363 u86 86) u96 96),Z1411,Z1411⟩,⟨Z2356,Z6246,Z2356,Z2356⟩,⟨(R u127 Z3257 127),(R Z6865 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4878,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1627 u24 24),(R (R Z5632 u42 42) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6462,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3524,Z7166,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3810,Z7331,Z141⟩,⟨(R Z1098 u24 24),(R Z5082 u86 86),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z1924,Z5882,Z1924,Z1924⟩,⟨(R u49 Z2921 49),(R Z6636 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u70 Z390 70),(R (R Z4190 u84 84) u86 86),Z7587,(R u70 Z390 70)⟩,⟨Z1321,(R (R Z5265 u84 84) u96 96),Z1321,Z1321⟩,⟨(R Z2131 u106 106),(R Z6142 u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3164 127),Z6784,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4660 u42 42) u48 48) u106 106),(R Z7741 u104 104),(R u15 Z622 15)⟩,⟨Z1492,(R (R (R Z5398 u42 42) u86 86) u106 106),Z1492,Z1492⟩,⟨Z2394,Z6286,Z2394,Z2394⟩,⟨Z3317,Z7048,Z3317,Z3317⟩⟩,⟨⟨Z811,(R (R Z4927 u76 76) u84 84),Z811,Z811⟩,⟨Z1735,(R Z5704 u48 48),Z1735,Z1735⟩,⟨(R u49 Z2707 49),Z6496,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3575,(R Z7195 u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,Z7239,(R u65 Z21 65)⟩,⟨(R (R Z915 u86 86) u114 114),(R (R Z4975 u48 48) u76 76),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨Z1812,(R Z5764 u48 48),Z1812,Z1812⟩,⟨Z2776,(R Z6544 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u1 Z213 1),Z3873,(R Z7363 u104 104),(R u1 Z213 1)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5158 u42 42) u106 106),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u70 Z1968 70),Z5968,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R (R Z2991 u42 42) u60 60),Z6687,(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4284 u86 86),Z7643,(R u65 Z452 65)⟩,⟨Z1343,(R (R Z5309 u48 48) u84 84),Z1343,Z1343⟩,⟨Z2241,Z6184,Z2241,Z2241⟩,⟨Z3218,Z6824,Z3218,Z3218⟩⟩,⟨⟨(R u70 Z706 70),(R (R Z4768 u84 84) u86 86),(R Z7823 u104 104),(R u70 Z706 70)⟩,⟨Z1514,Z5515,Z1514,Z1514⟩,⟨(R Z2504 u104 104),Z6346,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3413,Z7109,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,Z7260,(R u1 Z39 1)⟩,⟨Z969,(R Z5015 u76 76),Z969,Z969⟩,⟨(R Z1843 u52 52),(R (R Z5801 u42 42) u106 106),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u63 Z2826 63),(R Z6575 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R (R Z4024 u42 42) u106 106),Z7429,(R (R u70 Z294 70) u86 86)⟩,⟨Z1285,(R (R (R (R Z5201 u42 42) u84 84) u86 86) u106 106),Z1285,Z1285⟩,⟨(R Z2025 u104 104),Z6006,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u124 (R u116 Z3099 116) 124),Z6746,(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4466,Z7680,(R (R Z511 u76 76) u106 106)⟩,⟨Z1392,(R Z5337 u86 86),Z1392,Z1392⟩,⟨Z2326,Z6214,Z2326,Z2326⟩,⟨(R u63 Z3241 63),Z6843,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4831 u42 42) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5566 u42 42) u106 106),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2536 113),Z6430,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3491,Z7127,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3725,Z7292,(R u1 Z92 1)⟩,⟨Z1046,(R (R (R Z5041 u42 42) u76 76) u106 106),Z1046,Z1046⟩,⟨Z1894,(R (R (R Z5839 u42 42) u48 48) u106 106),Z1894,Z1894⟩,⟨(R Z2883 u24 24),Z6616,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4102 u76 76),Z7466,(R u79 Z346 79)⟩,⟨Z1301,(R Z5235 u84 84),Z1301,Z1301⟩,⟨Z2053,Z6112,Z2053,Z2053⟩,⟨(R u124 Z3120 124),Z6768,(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨Z577,Z4568,Z7710,Z577⟩,⟨Z1447,(R (R Z5370 u86 86) u96 96),Z1447,Z1447⟩,⟨(R (R Z2369 u42 42) u48 48),Z6254,(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨(R u127 Z3261 127),Z6872,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4885 u42 42) u48 48) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1631 u24 24),(R Z5654 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2632 113),Z6470,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3536,Z7175,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z160,Z3823,(R Z7336 u104 104),Z160⟩,⟨Z1141,(R Z5104 u96 96),Z1141,Z1141⟩,⟨Z1929,Z5903,Z1929,Z1929⟩,⟨(R u113 Z2940 113),(R Z6647 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z406,(R Z4214 u84 84),Z7604,Z406⟩,⟨Z1326,(R (R (R Z5270 u42 42) u84 84) u106 106),Z1326,Z1326⟩,⟨Z2189,Z6148,Z2189,Z2189⟩,⟨Z3177,Z6789,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z646 79),(R Z4694 u48 48),(R Z7750 u104 104),(R u79 Z646 79)⟩,⟨Z1496,(R Z5407 u86 86),Z1496,Z1496⟩,⟨Z2398,Z6298,Z2398,Z2398⟩,⟨Z3325,Z7057,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4933 u48 48) u76 76) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1760 u106 106),(R (R (R Z5718 u42 42) u96 96) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2732 113),(R Z6507 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3594,Z7215,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,Z7246,(R u65 Z25 65)⟩,⟨Z925,(R Z4981 u76 76),Z925,Z925⟩,⟨Z1817,(R (R Z5771 u42 42) u106 106),Z1817,Z1817⟩,⟨Z2781,Z6550,Z2781,Z2781⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3881,(R Z7378 u104 104),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1248,(R (R Z5172 u42 42) u106 106),Z1248,Z1248⟩,⟨Z1977,Z5982,Z1977,Z1977⟩,⟨(R (R Z3016 u106 106) u114 114),Z6698,(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩⟩,⟨⟨Z480,(R (R Z4298 u48 48) u86 86),Z7648,Z480⟩,⟨Z1369,(R Z5317 u86 86),Z1369,Z1369⟩,⟨(R (R Z2264 u42 42) u48 48),Z6192,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3222,Z6829,Z3222,Z3222⟩⟩,⟨⟨(R u70 Z712 70),(R (R Z4780 u48 48) u84 84),(R Z7832 u104 104),(R u70 Z712 70)⟩,⟨Z1518,(R Z5532 u96 96),Z1518,Z1518⟩,⟨(R u49 Z2511 49),Z6404,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3432,Z7113,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3691,Z7266,(R u70 (R u65 Z62 65) 70)⟩,⟨Z984,(R Z5021 u76 76),Z984,Z984⟩,⟨(R u116 Z1852 116),(R Z5813 u48 48),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u127 Z2841 127),Z6583,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R Z4050 u76 76),Z7436,(R (R u70 Z298 70) u86 86)⟩,⟨Z1289,(R (R Z5207 u84 84) u86 86),Z1289,Z1289⟩,⟨Z2031,Z6011,Z2031,Z2031⟩,⟨(R u124 (R u116 Z3106 116) 124),Z6752,(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4486 u42 42) u106 106),Z7688,(R u15 Z531 15)⟩,⟨Z1396,(R (R (R Z5345 u42 42) u86 86) u106 106),Z1396,Z1396⟩,⟨Z2338,Z6226,Z2338,Z2338⟩,⟨(R u127 Z3249 127),Z6851,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4858 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5581 u48 48),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),Z6442,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3498,(R Z7138 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,Z7298,(R u65 Z116 65)⟩,⟨(R Z1071 u86 86),(R Z5055 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1900,(R (R Z5844 u42 42) u106 106),Z1900,Z1900⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6626,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z4126 u86 86),Z7481,(R (R Z374 u6 6) u24 24)⟩,⟨Z1305,(R (R (R Z5240 u42 42) u84 84) u106 106),Z1305,Z1305⟩,⟨Z2102,Z6124,Z2102,Z2102⟩,⟨(R u63 Z3128 63),(R Z6772 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z582,(R (R Z4596 u42 42) u106 106),(R Z7717 u104 104),Z582⟩,⟨Z1471,(R (R Z5378 u48 48) u86 86),Z1471,Z1471⟩,⟨Z2377,Z6264,Z2377,Z2377⟩,⟨(R u63 Z3268 63),Z6880,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4900 u48 48),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5663,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),Z6478,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3542,Z7179,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z164,Z3830,Z7341,Z164⟩,⟨(R u88 Z1158 88),Z5128,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1936,Z5915,Z1936,Z1936⟩,⟨(R u113 Z2952 113),Z6654,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4224 u84 84),Z7622,(R u1 Z415 1)⟩,⟨Z1330,(R (R Z5281 u48 48) u84 84),Z1330,Z1330⟩,⟨Z2214,Z6156,Z2214,Z2214⟩,⟨Z3196,Z6807,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z660 79),(R Z4712 u48 48),Z7761,(R u79 Z660 79)⟩,⟨Z1501,Z5419,Z1501,Z1501⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6310,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3351,Z7067,Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4939 u76 76) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1765,(R (R (R Z5732 u42 42) u96 96) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2743 113),Z6516,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3613,Z7226,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3618,(R Z7231 u104 104),(R u1 Z6 1)⟩,⟨Z886,(R (R (R Z4948 u48 48) u76 76) u86 86),Z886,Z886⟩,⟨Z1789,(R (R Z5743 u48 48) u96 96),Z1789,Z1789⟩,⟨Z2762,Z6532,Z2762,Z2762⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3847,Z7351,(R (R Z191 u76 76) u84 84)⟩,⟨Z1181,(R Z5138 u96 96),Z1181,Z1181⟩,⟨Z1955,Z5947,Z1955,Z1955⟩,⟨Z2961,Z6670,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4238 u48 48) u84 84),Z7634,(R u65 Z437 65)⟩,⟨Z1335,(R (R (R Z5292 u42 42) u84 84) u106 106),Z1335,Z1335⟩,⟨Z2229,Z6167,Z2229,Z2229⟩,⟨Z3203,Z6817,Z3203,Z3203⟩⟩,⟨⟨Z694,(R Z4742 u76 76),Z7789,Z694⟩,⟨Z1507,(R (R (R Z5457 u42 42) u96 96) u106 106),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6322 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3366,Z7081,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,Z7251,(R u65 Z30 65)⟩,⟨Z940,(R (R Z5003 u76 76) u96 96),Z940,Z940⟩,⟨Z1823,(R Z5785 u48 48),Z1823,Z1823⟩,⟨(R (R Z2801 u86 86) u114 114),Z6562,(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩⟩,⟨⟨(R u70 Z275 70),Z3927,Z7412,(R u70 Z275 70)⟩,⟨Z1262,(R Z5189 u48 48),Z1262,Z1262⟩,⟨Z1998,Z5990,Z1998,Z1998⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6712,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z491,(R (R Z4343 u42 42) u106 106),(R Z7660 u104 104),Z491⟩,⟨Z1381,(R (R Z5329 u86 86) u96 96),Z1381,Z1381⟩,⟨(R u124 Z2285 124),Z6202,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3227,Z6834,Z3227,Z3227⟩⟩,⟨⟨Z720,(R (R (R Z4792 u42 42) u86 86) u106 106),Z720,Z720⟩,⟨Z1532,Z5542,Z1532,Z1532⟩,⟨(R u49 Z2524 49),Z6416,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,Z7119,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3699,(R Z7272 u104 104),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1025,(R (R (R Z5029 u42 42) u76 76) u106 106),Z1025,Z1025⟩,⟨(R u116 Z1860 116),Z5823,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u127 Z2852 127),Z6600,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4078 u76 76) u96 96),Z7444,(R u79 Z331 79)⟩,⟨Z1294,(R Z5223 u84 84),Z1294,Z1294⟩,⟨Z2040,Z6027,Z2040,Z2040⟩,⟨(R u124 (R u116 Z3111 116) 124),(R Z6757 u104 104),(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4528 u42 42) u96 96) u106 106),Z7695,(R u79 Z557 79)⟩,⟨Z1405,(R (R (R Z5356 u42 42) u86 86) u106 106),Z1405,Z1405⟩,⟨Z2345,Z6234,Z2345,Z2345⟩,⟨(R u127 Z3254 127),Z6862,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4868,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5601 u42 42) u96 96) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2551 49),Z6454,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3517,(R Z7157 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,Z7320,(R u65 Z128 65)⟩,⟨Z1083,(R Z5078 u86 86),Z1083,Z1083⟩,⟨Z1920,(R Z5857 u48 48),Z1920,Z1920⟩,⟨(R u49 Z2914 49),(R Z6632 u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),(R Z4174 u48 48),Z7576,(R (R Z379 u6 6) u24 24)⟩,⟨Z1317,(R (R Z5259 u84 84) u96 96),Z1317,Z1317⟩,⟨Z2109,Z6136,Z2109,Z2109⟩,⟨(R u127 Z3154 127),Z6781,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z618,(R (R Z4652 u42 42) u106 106),Z7736,Z618⟩,⟨Z1483,(R (R (R Z5390 u42 42) u86 86) u106 106),Z1483,Z1483⟩,⟨Z2388,Z6276,Z2388,Z2388⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7042,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4923 u76 76) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1712,(R (R (R Z5689 u42 42) u48 48) u106 106),Z1712,Z1712⟩,⟨(R u116 (R (R Z2696 u84 84) u114 114) 116),Z6491,(R u116 (R (R Z2696 u84 84) u114 114) 116),(R u116 (R (R Z2696 u84 84) u114 114) 116)⟩,⟨Z3560,Z7190,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,Z7236,(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4969 u76 76),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1799,(R (R Z5754 u42 42) u106 106),Z1799,Z1799⟩,⟨Z2773,Z6540,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z206 1),Z3861,Z7357,(R u1 Z206 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5147 u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u70 Z1959 70),Z5962,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R (R Z2988 u42 42) u60 60),Z6676,(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4270 u86 86) u96 96),Z7639,(R u65 Z447 65)⟩,⟨Z1339,(R (R (R Z5297 u42 42) u84 84) u106 106),Z1339,Z1339⟩,⟨Z2237,Z6174,Z2237,Z2237⟩,⟨Z3213,Z6821,Z3213,Z3213⟩⟩,⟨⟨(R u70 Z702 70),(R Z4757 u96 96),(R Z7801 u104 104),(R u70 Z702 70)⟩,⟨Z1511,Z5509,Z1511,Z1511⟩,⟨(R Z2501 u104 104),Z6332,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3397,Z7106,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z35,Z3668,Z7256,Z35⟩,⟨(R Z965 u84 84),(R (R Z5011 u76 76) u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1831,(R (R Z5797 u42 42) u106 106),Z1831,Z1831⟩,⟨Z2806,Z6567,Z2806,Z2806⟩⟩,⟨⟨(R u70 Z286 70),(R Z4006 u96 96),Z7424,(R u70 Z286 70)⟩,⟨Z1274,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1274,Z1274⟩,⟨Z2015,Z5996,Z2015,Z2015⟩,⟨(R u127 Z3061 127),Z6737,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4432,(R Z7671 u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨Z1388,(R (R (R Z5333 u42 42) u86 86) u106 106),Z1388,Z1388⟩,⟨Z2316,(R Z6208 u104 104),Z2316,Z2316⟩,⟨(R u63 Z3233 63),Z6839,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4815 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1547 u86 86) u96 96),Z5551,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2533 113),(R Z6423 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3464,Z7123,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3706,Z7285,(R u65 Z71 65)⟩,⟨Z1037,(R (R (R Z5037 u42 42) u76 76) u106 106),Z1037,Z1037⟩,⟨Z1873,(R Z5832 u48 48),Z1873,Z1873⟩,⟨Z2873,Z6608,Z2873,Z2873⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4096 u42 42) u76 76) u106 106),Z7452,(R u79 Z341 79)⟩,⟨Z1298,(R (R (R Z5228 u42 42) u84 84) u106 106),Z1298,Z1298⟩,⟨Z2049,Z6106,Z2049,Z2049⟩,⟨(R u124 (R u116 Z3115 116) 124),Z6762,(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨Z569,(R Z4550 u96 96),Z7703,Z569⟩,⟨(R Z1418 u60 60),(R (R Z5364 u86 86) u96 96),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2357,Z6248,Z2357,Z2357⟩,⟨(R u127 Z3258 127),(R Z6867 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4879 u48 48),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1628 u24 24),(R (R (R Z5634 u42 42) u48 48) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6464,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3527,Z7169,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z155,Z3813,Z7332,Z155⟩,⟨(R (R Z1100 u6 6) u24 24),(R (R Z5084 u48 48) u86 86),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z1925,Z5887,Z1925,Z1925⟩,⟨(R u49 Z2927 49),(R Z6639 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R (R Z4192 u84 84) u86 86),(R Z7590 u104 104),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1323,(R (R Z5267 u84 84) u96 96),Z1323,Z1323⟩,⟨(R Z2133 u106 106),(R Z6143 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3165 127),Z6785,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4664 u42 42) u106 106),Z7746,(R u15 Z632 15)⟩,⟨Z1493,(R (R (R (R Z5399 u42 42) u48 48) u86 86) u106 106),Z1493,Z1493⟩,⟨(R Z2395 u106 106),Z6290,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3318,Z7052,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4928 u76 76) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1736 u42 42),(R (R (R Z5710 u42 42) u96 96) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2719 49),Z6500,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3585,Z7197,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,Z7240,(R u65 Z22 65)⟩,⟨Z917,(R Z4976 u76 76),Z917,Z917⟩,⟨Z1813,(R (R Z5768 u42 42) u106 106),Z1813,Z1813⟩,⟨Z2777,Z6546,Z2777,Z2777⟩⟩,⟨⟨(R Z218 u6 6),Z3874,Z7368,(R Z218 u6 6)⟩,⟨Z1235,(R Z5161 u48 48),Z1235,Z1235⟩,⟨(R u70 Z1969 70),Z5970,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u124 Z2992 124),Z6688,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z459,(R (R (R Z4286 u42 42) u86 86) u106 106),Z7644,Z459⟩,⟨Z1345,(R Z5311 u84 84),Z1345,Z1345⟩,⟨Z2242,Z6186,Z2242,Z2242⟩,⟨Z3219,Z6825,Z3219,Z3219⟩⟩,⟨⟨(R u70 Z708 70),(R Z4770 u84 84),(R Z7825 u104 104),(R u70 Z708 70)⟩,⟨Z1515,(R Z5521 u96 96),Z1515,Z1515⟩,⟨(R Z2505 u104 104),Z6347,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3417,Z7110,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3686,Z7263,(R u1 Z43 1)⟩,⟨Z972,(R Z5016 u76 76),Z972,Z972⟩,⟨Z1846,Z5802,Z1846,Z1846⟩,⟨(R u127 Z2834 127),(R Z6576 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u70 Z295 70),(R Z4034 u48 48),Z7432,(R u70 Z295 70)⟩,⟨Z1286,(R (R Z5202 u84 84) u86 86),Z1286,Z1286⟩,⟨(R Z2027 u104 104),Z6007,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u124 Z3100 124),Z6747,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z512,(R Z4470 u96 96),Z7681,Z512⟩,⟨Z1393,(R Z5339 u86 86),Z1393,Z1393⟩,⟨Z2327,Z6216,Z2327,Z2327⟩,⟨(R u63 Z3244 63),Z6846,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4838 u96 96),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1551 u86 86),(R (R Z5567 u42 42) u106 106),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2537 113),Z6432,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3493,(R Z7130 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3726,Z7295,(R u1 Z100 1)⟩,⟨Z1048,(R (R Z5047 u48 48) u76 76),Z1048,Z1048⟩,⟨Z1896,(R (R Z5840 u42 42) u106 106),Z1896,Z1896⟩,⟨(R (R Z2884 u24 24) u52 52),Z6622,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨Z353,(R (R Z4106 u48 48) u76 76),(R Z7469 u104 104),Z353⟩,⟨Z1302,(R (R Z5236 u84 84) u96 96),Z1302,Z1302⟩,⟨(R Z2054 u48 48),Z6118,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3124,Z6769,Z3124,Z3124⟩⟩,⟨⟨Z579,(R Z4574 u48 48),(R Z7713 u104 104),Z579⟩,⟨Z1452,(R (R Z5372 u86 86) u96 96),Z1452,Z1452⟩,⟨(R Z2372 u48 48),Z6256,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u127 Z3262 127),Z6876,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4890 u48 48),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5656 u42 42) u96 96) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),Z6472,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3538,Z7176,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z161,Z3827,Z7337,Z161⟩,⟨(R Z1153 u24 24),(R Z5111 u48 48),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1930,Z5907,Z1930,Z1930⟩,⟨(R u113 Z2943 113),(R Z6648 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4216 u84 84),Z7611,(R u1 Z408 1)⟩,⟨Z1327,(R (R Z5273 u48 48) u84 84),Z1327,Z1327⟩,⟨Z2191,Z6150,Z2191,Z2191⟩,⟨Z3191,Z6791,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z647 79),Z4698,(R Z7752 u104 104),(R u79 Z647 79)⟩,⟨Z1497,(R (R Z5412 u48 48) u86 86),Z1497,Z1497⟩,⟨(R Z2399 u106 106),Z6300,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3326,Z7058,Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4934 u76 76) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1761 u114 114),(R (R Z5721 u48 48) u96 96),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u113 Z2733 113),(R Z6508 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3595,Z7216,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,Z7247,(R u65 Z26 65)⟩,⟨Z926,(R Z4982 u76 76),Z926,Z926⟩,⟨Z1818,(R (R Z5773 u42 42) u106 106),Z1818,Z1818⟩,⟨Z2782,Z6551,Z2782,Z2782⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3882,(R Z7381 u104 104),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1256,(R (R (R Z5174 u42 42) u48 48) u106 106),Z1256,Z1256⟩,⟨Z1978,Z5984,Z1978,Z1978⟩,⟨Z3018,Z6699,Z3018,Z3018⟩⟩,⟨⟨(R Z482 u42 42),(R Z4302 u86 86),Z7650,(R Z482 u42 42)⟩,⟨Z1370,(R (R (R Z5320 u42 42) u86 86) u106 106),Z1370,Z1370⟩,⟨(R (R Z2266 u42 42) u60 60),Z6194,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3223,Z6830,Z3223,Z3223⟩⟩,⟨⟨(R u70 Z714 70),(R Z4785 u86 86),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1519,(R (R (R Z5535 u42 42) u96 96) u106 106),Z1519,Z1519⟩,⟨(R u49 Z2512 49),Z6406,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3434,Z7114,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3692,Z7267,(R u65 Z63 65)⟩,⟨(R (R Z992 u24 24) u52 52),(R (R (R Z5022 u42 42) u76 76) u106 106),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z1853,(R (R Z5817 u42 42) u106 106),Z1853,Z1853⟩,⟨(R u127 Z2846 127),Z6584,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),(R (R Z4056 u76 76) u84 84),(R Z7437 u104 104),(R (R u70 Z299 70) u86 86)⟩,⟨Z1290,(R (R Z5211 u84 84) u96 96),Z1290,Z1290⟩,⟨Z2033,Z6012,Z2033,Z2033⟩,⟨(R u124 Z3107 124),Z6753,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4498 u48 48),Z7689,(R u79 Z550 79)⟩,⟨Z1397,(R (R Z5348 u48 48) u86 86),Z1397,Z1397⟩,⟨Z2341,Z6228,Z2341,Z2341⟩,⟨(R u127 Z3250 127),Z6854,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4859,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5583 u48 48),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z6444,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3506,Z7144,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3742,Z7299,(R u65 Z117 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z5066 u42 42) u84 84) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1905,(R (R (R Z5847 u42 42) u48 48) u106 106),Z1905,Z1905⟩,⟨(R u116 Z2896 116),Z6627,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R Z375 u6 6),Z4138,Z7484,(R Z375 u6 6)⟩,⟨Z1306,(R Z5244 u84 84),Z1306,Z1306⟩,⟨(R Z2104 u42 42),Z6126,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3140 63),Z6774,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z583,(R Z4606 u48 48),Z7725,Z583⟩,⟨Z1478,(R Z5381 u86 86),Z1478,Z1478⟩,⟨Z2378,(R Z6266 u104 104),Z2378,Z2378⟩,⟨(R u63 Z3273 63),Z6883,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4911 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5665 u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 (R u116 Z2678 116) 124),Z6480,(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩,⟨Z3543,(R Z7181 u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z165,Z3831,Z7342,Z165⟩,⟨(R u88 Z1159 88),Z5129,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1938,Z5931,Z1938,Z1938⟩,⟨(R u113 Z2953 113),Z6656,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4226 u42 42) u84 84) u106 106),Z7626,(R u1 Z420 1)⟩,⟨Z1331,(R Z5282 u84 84),Z1331,Z1331⟩,⟨Z2217,Z6162,Z2217,Z2217⟩,⟨Z3197,Z6808,Z3197,Z3197⟩⟩,⟨⟨Z669,(R Z4718 u48 48),Z7762,Z669⟩,⟨Z1502,(R (R Z5424 u42 42) u106 106),Z1502,Z1502⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6312,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3352,Z7070,Z3352,Z3352⟩⟩,⟨⟨Z864,(R (R Z4940 u76 76) u86 86),Z864,Z864⟩,⟨Z1770,(R (R (R Z5733 u42 42) u96 96) u106 106),Z1770,Z1770⟩,⟨(R u113 Z2744 113),Z6520,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3614,Z7227,Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30497 ok30497)
