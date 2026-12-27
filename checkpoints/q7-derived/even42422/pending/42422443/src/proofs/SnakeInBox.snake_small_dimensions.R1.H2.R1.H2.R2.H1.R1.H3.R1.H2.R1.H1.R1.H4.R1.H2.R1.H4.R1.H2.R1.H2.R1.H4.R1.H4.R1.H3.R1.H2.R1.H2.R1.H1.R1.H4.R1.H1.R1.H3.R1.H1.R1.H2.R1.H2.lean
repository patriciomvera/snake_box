import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s9102 : Store4 := (node (node (node (node (node (lf 1597573) (lf 1056889) (lf 1597573) (lf 1597573)) (node (lf 11611226276) (lf 107214866743354) (lf 11611226276) (lf 11611226276)) (node (lf 48933972369477) (lf 7516979246) (lf 48933972369477) (lf 48933972369477)) (node (lf 1990819) (lf 9002857878166480322602) (lf 1990819) (lf 1990819))) (node (node (lf 3959660571) (lf 3522881) (lf 3959660571) (lf 3959660571)) (node (lf 1499305) (lf 138551552344160) (lf 1499305) (lf 1499305)) (node (lf 16510542034) (lf 882795691481792520) (lf 16510542034) (lf 16510542034)) (node (lf 7584211023) (lf 107759388000324) (lf 7584211023) (lf 7584211023))) (node (node (lf 1466531) (lf 3539325) (lf 1466531) (lf 1466531)) (node (lf 8389107765) (lf 92365419561000) (lf 8389107765) (lf 8389107765)) (node (lf 53332555816989) (lf 6980042760) (lf 53332555816989) (lf 53332555816989)) (lf 16577781975)) (node (node (lf 1417261) (lf 837764099630121004) (lf 1417261) (lf 1417261)) (node (lf 5973270597) (lf 9150539918246993887276) (lf 5973270597) (lf 5973270597)) (node (lf 778319) (lf 765702103586127908) (lf 778319) (lf 778319)) (lf 139105067049149))) (node (node (node (lf 1613957) (lf 3440925) (lf 1613957) (lf 1613957)) (node (lf 385069) (lf 963886881576763476) (lf 385069) (lf 385069)) (node (lf 64327135158341) (lf 138546787237940) (lf 64327135158341) (lf 64327135158341)) (node (lf 15369543845) (lf 891810589734125618) (lf 15369543845) (lf 15369543845))) (node (node (lf 10478164998020038606860) (lf 3424599) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 138001394393259) (lf 774704900902060060) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510288983) (lf 90167201529864) (lf 6510288983) (lf 6510288983)) (node (lf 16309182643) (lf 108858899628102) (lf 16309182643) (lf 16309182643))) (node (node (lf 1026915284114751620) (lf 954870333855924252) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 103916332482716) (lf 92366493712424) (lf 103916332482716) (lf 103916332482716)) (node (lf 68725987057693) (lf 765702099425329164) (lf 68725987057693) (lf 68725987057693)) (lf 17249018101)) (node (node (lf 24741897609229) (lf 107213927219244) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973270537) (lf 981879284283686956) (lf 5973270537) (lf 5973270537)) (node (lf 1892581) (lf 846766897147379748) (lf 1892581) (lf 1892581)) (lf 1153060609606975676))) (node (node (node (lf 14161436819) (lf 3424565) (lf 14161436819) (lf 14161436819)) (node (lf 925741) (lf 117660831187030) (lf 925741) (lf 925741)) (node (lf 64327672045637) (lf 963886876006727764) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781927) (lf 9002956967253887303740) (lf 16577781927) (lf 16577781927))) (node (node (lf 270363) (lf 3490145) (lf 270363) (lf 270363)) (node (lf 137451504287914) (lf 85767141883932) (lf 137451504287914) (lf 137451504287914)) (node (lf 66526963769429) (lf 891810587452260360) (lf 66526963769429) (lf 66526963769429)) (node (lf 139104933028053) (lf 1098993765584666706) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 2751782921) (lf 1116999920441557020) (lf 2751782921) (lf 2751782921)) (node (lf 1614019) (lf 94564442816556) (lf 1614019) (lf 1614019)) (node (lf 16980353243) (lf 103361341259788) (lf 16980353243) (lf 16980353243)) (lf 16980599003)) (node (node (lf 4094009357) (lf 116561319460916) (lf 4094009357) (lf 4094009357)) (node (lf 7046995977) (lf 1135001672419770412) (lf 7046995977) (lf 7046995977)) (node (lf 1925351) (lf 891802893152731172) (lf 1925351) (lf 1925351)) (lf 2105583))) (node (node (node (lf 1745053) (lf 3506491) (lf 1745053) (lf 1745053)) (node (lf 64324987412517) (lf 1117012567442522202) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106587159) (lf 136347495825504) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846250155) (lf 8117513256112264724548) (lf 16846250155) (lf 16846250155))) (node (node (lf 794657) (lf 3424633) (lf 794657) (lf 794657)) (node (lf 8389107771) (lf 774711497971826728) (lf 8389107771) (lf 8389107771)) (node (lf 137453719216338) (lf 107759387836424) (lf 137453719216338) (lf 137453719216338)) (lf 8121147447)) (node (node (lf 7046766601) (lf 878301994170105896) (lf 7046766601) (lf 7046766601)) (node (lf 1026937276495052932) (lf 819749697698054188) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1135028616763703452) (lf 6936723459416915230756) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 16846119099)) (node (node (lf 59927477723149) (lf 981891933365026870) (lf 59927477723149) (lf 59927477723149)) (node (lf 14765605060) (lf 963886874261880878) (lf 14765605060) (lf 14765605060)) (node (lf 1990891) (lf 6936777503711955402790) (lf 1990891) (lf 1990891)) (lf 140754267586798)))) (node (node (node (node (lf 1597587) (lf 8657969249) (lf 1597587) (lf 1597587)) (node (lf 12617883818) (lf 102265521045562) (lf 12617883818) (lf 12617883818)) (node (lf 64327403610195) (lf 136347495694382) (lf 64327403610195) (lf 64327403610195)) (node (lf 8929278100447367282850) (lf 891806191956049962) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 6107144219) (lf 3547567) (lf 6107144219) (lf 6107144219)) (node (lf 2039991) (lf 1135043458626453624) (lf 2039991) (lf 2039991)) (node (lf 16510542022) (lf 891802890870751240) (lf 16510542022) (lf 16510542022)) (node (lf 16040935654) (lf 1098986069003272260) (lf 16040935654) (lf 16040935654))) (node (node (lf 95119098552453) (lf 3383707) (lf 95119098552453) (lf 95119098552453)) (node (lf 8389107741) (lf 92366493302824) (lf 8389107741) (lf 8389107741)) (node (lf 68725718605853) (lf 7248478216) (lf 68725718605853) (lf 68725718605853)) (lf 13872528070710259515480)) (node (node (lf 3020251173) (lf 878304193461829676) (lf 3020251173) (lf 3020251173)) (node (lf 7047012421) (lf 963864884700430380) (lf 7047012421) (lf 7047012421)) (node (lf 106390194929471084095537184) (lf 765702103854563364) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 141304224719037))) (node (node (node (lf 13221798021) (lf 3490077) (lf 13221798021) (lf 13221798021)) (node (lf 385065) (lf 116561319559252) (lf 385065) (lf 385065)) (node (lf 51133264076869) (lf 1135024762163740724) (lf 51133264076869) (lf 51133264076869)) (node (lf 16040911047) (lf 97863514914866) (lf 16040911047) (lf 16040911047))) (node (node (lf 10478164998020239958028) (lf 3490139) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 103366643826858) (lf 774704905331245084) (lf 103366643826858) (lf 103366643826858)) (node (lf 66526963769431) (lf 801731996492808200) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007157) (lf 1098987168514900038) (lf 2007157) (lf 2007157))) (node (node (lf 1035927981128999074) (lf 963877533110681628) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 138551150198940) (lf 94561490026540) (lf 138551150198940) (lf 138551150198940)) (node (lf 14832853205) (lf 846766893925957644) (lf 14832853205) (lf 14832853205)) (lf 140754200477940)) (node (node (lf 59927477723179) (lf 94568939651116) (lf 59927477723179) (lf 59927477723179)) (node (lf 7047012361) (lf 94565516967980) (lf 7047012361) (lf 7047012361)) (node (lf 1925349) (lf 7305793448880598712356) (lf 1925349) (lf 1925349)) (lf 14093889000144529899614))) (node (node (node (lf 1286291) (lf 3359031) (lf 1286291) (lf 1286291)) (node (lf 925737) (lf 1117010368419266646) (lf 925737) (lf 925737)) (node (lf 1098999269653364932) (lf 9150548947436481200212) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 15503777959) (lf 891820484265033796) (lf 15503777959) (lf 15503777959))) (node (node (lf 1288081172622163990) (lf 3514795) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 1548349) (lf 963856087936040988) (lf 1548349) (lf 1548349)) (node (lf 8120901717) (lf 97862440861704) (lf 8120901717) (lf 8120901717)) (node (lf 1135043461982863588) (lf 9003002015344788996178) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7046766631) (lf 1135014318951071772) (lf 7046766631) (lf 7046766631)) (node (lf 1630403) (lf 94565516558380) (lf 1630403) (lf 1630403)) (node (lf 16980353237) (lf 891820483057057804) (lf 16980353237) (lf 16980353237)) (lf 16980598971)) (node (node (lf 7315365933) (lf 117660831105076) (lf 7315365933) (lf 7315365933)) (node (lf 7047159817) (lf 7516618798) (lf 7047159817) (lf 7047159817)) (node (lf 1990887) (lf 891802893421166628) (lf 1990887) (lf 1990887)) (lf 2056439))) (node (node (node (lf 1745029) (lf 3375425) (lf 1745029) (lf 1745029)) (node (lf 1387141674136125476) (lf 1135026965952036954) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 103367511432038939215052822) (lf 107756703023112) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 15772246187) (lf 9002956971651933814852) (lf 15772246187) (lf 15772246187))) (node (node (lf 1351843) (lf 3449251) (lf 1351843) (lf 1351843)) (node (lf 68723570860061) (lf 774711502401011752) (lf 68723570860061) (lf 68723570860061)) (node (lf 137453652033738) (lf 108857557303304) (lf 137453652033738) (lf 137453652033738)) (lf 7986667575)) (node (node (lf 11342758052) (lf 963877533915988008) (lf 11342758052) (lf 11342758052)) (node (lf 5839118407) (lf 94565516820524) (lf 5839118407) (lf 5839118407)) (node (lf 794719) (lf 747687705076613156) (lf 794719) (lf 794719)) (lf 114852675792889672658288700)) (node (node (lf 103915460059301) (lf 107214598307894) (lf 103915460059301) (lf 103915460059301)) (node (lf 1504262754990153798) (lf 116555749425198) (lf 1504262754990153798) (lf 1504262754990153798)) (node (lf 1925315) (lf 9002857875967457067046) (lf 1925315) (lf 1925315)) (lf 8658067569)))) (node (node (node (node (lf 106663500726404) (lf 1056865) (lf 106663500726404) (lf 106663500726404)) (node (lf 12617883812) (lf 1116999922454822970) (lf 12617883812) (lf 12617883812)) (node (lf 51132995625029) (lf 136347495825454) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443547845) (lf 93465736970282) (lf 16443547845) (lf 16443547845))) (node (node (lf 1286173) (lf 3440975) (lf 1286173) (lf 1286173)) (node (lf 2039977) (lf 756690502392545308) (lf 2039977) (lf 2039977)) (node (lf 53332287348821) (lf 90165859352584) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577896691) (lf 9003002007648207601732) (lf 16577896691) (lf 16577896691))) (node (node (lf 125905692598437) (lf 3506559) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723570810909) (lf 92366493351976) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057749) (lf 134148203937800) (lf 68725987057749) (lf 68725987057749)) (lf 13872528070710259417176)) (node (node (lf 3020251149) (lf 981891932693938220) (lf 3020251149) (lf 3020251149)) (node (lf 4765294601) (lf 963864885774172204) (lf 4765294601) (lf 4765294601)) (node (lf 12987084341976450695200) (lf 7305712384087305895972) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 141304224522429))) (node (node (node (lf 1466515) (lf 3522845) (lf 1466515) (lf 1466515)) (node (lf 925743) (lf 1135023667417153620) (lf 925743) (lf 925743)) (node (lf 64327672078421) (lf 100063075106870) (lf 64327672078421) (lf 64327672078421)) (node (lf 16040911015) (lf 7305793462074738245692) (lf 16040911015) (lf 16040911015))) (node (node (lf 14832607389) (lf 3440993) (lf 14832607389) (lf 14832607389)) (node (lf 1126003273486450858) (lf 85769423536156) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 8120901719) (lf 91266444738568) (lf 8120901719) (lf 8120901719)) (node (lf 68727597867061) (lf 1098987168515031110) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 126456052375714) (lf 981891931620196380) (lf 126456052375714) (lf 126456052375714)) (node (lf 138551150084252) (lf 819749693805674540) (lf 138551150084252) (lf 138551150084252)) (node (lf 139103053766869) (lf 90167201529868) (lf 139103053766869) (lf 139103053766869)) (lf 8389615707)) (node (node (lf 3020201997) (lf 1135001675037114412) (lf 3020201997) (lf 3020201997)) (node (lf 7047159877) (lf 1116987273641721900) (lf 7047159877) (lf 7047159877)) (node (lf 1876163) (lf 882795692824231972) (lf 1876163) (lf 1876163)) (lf 2105595))) (node (node (node (lf 1745043) (lf 3506487) (lf 1745043) (lf 1745043)) (node (lf 32439284441139) (lf 1135024766928781398) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 117655261151318) (lf 1761367) (lf 1761367)) (node (lf 8121098345) (lf 891820485607211076) (lf 8121098345) (lf 8121098345))) (node (node (lf 270365) (lf 3539297) (lf 270365) (lf 270365)) (node (lf 4094124077) (lf 1134992876326469660) (lf 4094124077) (lf 4094124077)) (node (lf 8120967257) (lf 97863514603528) (lf 8120967257) (lf 8120967257)) (node (lf 1117027414004498644) (lf 1098999263142838360) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 2751766537) (lf 774711505823563816) (lf 2751766537) (lf 2751766537)) (node (lf 1663171) (lf 1116987273641312300) (lf 1663171) (lf 1663171)) (node (lf 14832803997) (lf 107759119400972) (lf 14832803997) (lf 14832803997)) (lf 16846315739)) (node (node (lf 7315234829) (lf 13087014964) (lf 7315234829) (lf 7315234829)) (node (lf 128657491845314) (lf 100062001020974) (lf 128657491845314) (lf 128657491845314)) (node (lf 1892547) (lf 90166933520420) (lf 1892547) (lf 1892547)) (lf 2056431))) (node (node (node (lf 116558702723204) (lf 3440961) (lf 116558702723204) (lf 116558702723204)) (node (lf 1387172460931489842) (lf 13087146080) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 135254360342726) (lf 747687700647411720) (lf 135254360342726) (lf 135254360342726)) (node (lf 1126030764498567338) (lf 990899676335767620) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1368227) (lf 3506553) (lf 1368227) (lf 1368227)) (node (lf 4094074925) (lf 92362466770984) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 108858899480584) (lf 1810525) (lf 1810525)) (lf 16712130775)) (node (node (lf 128654404575394) (lf 94568939110444) (lf 128654404575394) (lf 128654404575394)) (node (lf 14362927298) (lf 954857685445673004) (lf 14362927298) (lf 14362927298)) (node (lf 778331) (lf 6936741473815424745508) (lf 778331) (lf 778331)) (lf 114852675792889672121417788)) (node (node (lf 103365704237220) (lf 1116999922186387510) (lf 103365704237220) (lf 103365704237220)) (node (lf 120410953392339) (lf 1117009263874179118) (lf 120410953392339) (lf 120410953392339)) (node (lf 1925283) (lf 6936777505910978658346) (lf 1925283) (lf 1925283)) (lf 8658067553)))) (node (node (node (node (lf 1351813) (lf 17249042680) (lf 1351813) (lf 1351813)) (node (lf 3154468903) (lf 13087014990) (lf 3154468903) (lf 3154468903)) (node (lf 64327672045651) (lf 1135007169977434164) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443547813) (lf 891810588660383794) (lf 16443547813) (lf 16443547813))) (node (node (lf 10478164998020239958042) (lf 3457359) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 11585104750433446281242) (lf 756690506821730332) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 5973401685) (lf 90166933094408) (lf 5973401685) (lf 5973401685)) (node (lf 16846332147) (lf 108858631192646) (lf 16846332147) (lf 16846332147))) (node (node (lf 1026913085091496068) (lf 878294296783290396) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 139100906021037) (lf 954855487496159272) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332555767837) (lf 134148204068872) (lf 53332555767837) (lf 53332555767837)) (lf 16712130805)) (node (node (lf 7315234859) (lf 94568939520044) (lf 7315234859) (lf 7315234859)) (node (lf 7047159879) (lf 9150548925446248644652) (lf 7047159879) (lf 7047159879)) (node (lf 12987084341976450662432) (lf 7748434241857140441124) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 1153060609606975708))) (node (node (node (lf 1728659) (lf 3490079) (lf 1728659) (lf 1728659)) (node (lf 368681) (lf 981902379597906006) (lf 368681) (lf 368681)) (node (lf 64327403610181) (lf 7516979278) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781959) (lf 7748515319844572790844) (lf 16577781959) (lf 16577781959))) (node (node (lf 14765490333) (lf 3473761) (lf 14765490333) (lf 14765490333)) (node (lf 137451571470514) (lf 819740897712701468) (lf 137451571470514) (lf 137451571470514)) (node (lf 6510288981) (lf 93465736462344) (lf 6510288981) (lf 6510288981)) (node (lf 66528305913909) (lf 990907372917162066) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 2751782949) (lf 107212853477404) (lf 2751782949) (lf 2751782949)) (node (lf 175930450870304) (lf 954857684640055340) (lf 175930450870304) (lf 175930450870304)) (node (lf 121510733455517) (lf 93465736462348) (lf 121510733455517) (lf 121510733455517)) (lf 8389615675)) (node (node (lf 7315234853) (lf 10939662382) (lf 7315234853) (lf 7315234853)) (node (lf 5973254153) (lf 1116987273641852972) (lf 5973254153) (lf 5973254153)) (node (lf 1876131) (lf 891802892078989348) (lf 1876131) (lf 1876131)) (lf 2105591))) (node (node (node (lf 1286277) (lf 3440955) (lf 1286277) (lf 1286277)) (node (lf 1089971177395601554) (lf 119859854442586) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 48934106587207) (lf 1117010363386036310) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846250187) (lf 945863679793578052) (lf 16846250187) (lf 16846250187))) (node (node (lf 6509830173) (lf 3482023) (lf 6509830173) (lf 6509830173)) (node (lf 4094124061) (lf 9298122869240100470812) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825608357357961242) (lf 107758045659144) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1135041812513980628) (lf 134148204068952) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7046766629) (lf 92369915904040) (lf 7046766629) (lf 7046766629)) (node (lf 1728707) (lf 94565516607532) (lf 1728707) (lf 1728707)) (node (lf 16980353181) (lf 108858631045132) (lf 16980353181) (lf 16980353181)) (lf 16846250203)) (node (node (lf 59927477723173) (lf 963877534855512118) (lf 59927477723173) (lf 59927477723173)) (node (lf 1810635) (lf 6443089966) (lf 1810635) (lf 1810635)) (node (lf 1892515) (lf 90167202086948) (lf 1892515) (lf 1892515)) (lf 2023663))) (node (node (node (lf 5838921751) (lf 3506497) (lf 5838921751) (lf 5838921751)) (node (lf 1396180759362289686) (lf 136352529055840) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 14430126278) (lf 765702099425329160) (lf 14430126278) (lf 14430126278)) (node (lf 1957999) (lf 107759119564868) (lf 1957999) (lf 1957999))) (node (node (lf 1400995) (lf 3506557) (lf 1400995) (lf 1400995)) (node (lf 4094074909) (lf 954855485616799784) (lf 4094074909) (lf 4094074909)) (node (lf 68725987057755) (lf 1098987168514752520) (lf 68725987057755) (lf 68725987057755)) (lf 16577880279)) (node (node (lf 128655344099490) (lf 94568939159596) (lf 128655344099490) (lf 128655344099490)) (node (lf 15436669122) (lf 954857686519414828) (lf 15436669122) (lf 15436669122)) (node (lf 778327) (lf 7305676355290286866468) (lf 778327) (lf 778327)) (lf 139105067245757)) (node (node (lf 103365704237220) (lf 963877535123947578) (lf 103365704237220) (lf 103365704237220)) (node (lf 51133264076883) (lf 117654187327534) (lf 51133264076883) (lf 51133264076883)) (node (lf 1990851) (lf 846770195682263082) (lf 1990851) (lf 1990851)) (lf 1056893)))))
set_option maxRecDepth 524288 in
private def p9102 : Prog := (q (ReplayFast.packedGroup 6 0x5341278297005300d40118026804302cc149825104fa050c01a809f042a07ac105821b0052009c05b81cf00da008414280c7054505760598145051e09e404f81eb0436091414b414f839a07fc0ed414581aa035c114814f0195050e06980d706ce045c1b24141828204841394141825209d209fc129051504c60018001048104b6096813104a5008606a80d700460084132822904c504c61508141053504b6096814302920a5a096c24f027e0932091c0d101a6038a06dc1b101b504261d7839d02120ed2090c0d301ae047a07ec0d7025e04cc093829f01fa0a42054c1990152017a08ec2c5011a0af2038c06f00e103f60de812081f70474090800f0009027606081ad013902be0ec80ae81df07540eb81828017002c1dd403980720592058c1a7034a07e203cc1d3016101de0c781f880d70a9404682a680d30edc07583aa80a7014c077403382ba00ca033c06900ce01e403580770691015e045809305f5014e045809306010146028805700a503c615f808d058d03be164808d058101a61a8837f00d20da203ec03f007601f205fc17702fa068a02cc03f00760202017c02f02620a7a017c135017d007e0fb80fd005e03ec021803b000a003c09082a90432028402c801f017b02f40788318817b04cc09682f9011a0c4200fc19f003d016607e813703ee08ec07d81230076086411581b500b202f40468135025e0bf202cc1f503e2067c102823301de0162098c129052502fe0968290812f003404b800480b300e41198167045a08d4107822100b2073c11882af0566088c158405980b20c1c18582230611016601c80bf056a016415b409782fe025a07ec175038903ee0fa81f100e503c6046830280e7016c05080fa803f03c4039808d061a007c1874073811a0c52031c07300c601bc1c2838301d60cba07dc18d009902f6091813502520c5a017c02f01220c84017809101120c1409a80bd05e503c617b82f5003e0bfa06dc0d701a2044a033c06f00ce0d72017c1af005d016606d805902cd00be078802f05dd016610980fa805f00bc07881f705d600c409a80a105b2016417280fd00320ba415582d702820aea02cc135033e007c16d402f81e20bbc17582df02e60aac17782df02620b5c02c82f1005e02cc1194059828a01620b9c131028e0aec16b413782e605e40d1402f82ae00ba078c031014a06a400c82cb038600c40508195037209540f48037040603c41168191026d070e09a81e8835306a40d7c0a5006106a60f482b904ce0b2c0988203035e06a411e81c3059506a610181a90072059a0e1c0310142070c0dc8194838b05ec0d14195811a0b3209bc195038902ee05380bb004204da133c08d059d08e60ac80f8823b035c069811c841b099c13481828237046c176812905cd046e09a812d05c5007e00f811a82c7073401181db041a009a08dc0db0376046a02cc0c102c5015e02b804f0659014602c805100aa0d6a032c33b00c9056e11c815a85870c9c04c83348237046c07d42318292030c0b140bd817a08ca0b2c20502ca0912078c20302cd038e07880e2806300c4047823101160b4a15dc0bf02c507a604682d081df02cc0f440e5806a030c1df4031811e08c415d402b80560d0c19e80e1067100ae015839501d20e82015c0e501de0ea2014c029006200aa032c33700c905460a881e6811f024404780890585014e029831c80e70c7c039806706c203ac1af406586c601941a6431f8652019c18f433780ea019c1a440e38682038c19b432181120c0216ac2d506960c840708322869703a4077836a846700e4119407386ee01cc19442d5864a0db4072836e8597023416a42b9811a0b2a118c08d01260ae20b1c16304620912119c20504660912154c16b02d2068a12ac08d055101ce075837280e309540398071069909561a5807506d1029e05d80a6848b08141dc42438112022c12a4241805a007211dc18b01bd08de04a809c830b0614112422f8162032a113c19b01e9064e0cd805e8313064c02640d98016062406c4225801203620e7c0c1077d04e60ec8138814f00840e780a6813f007c04f4219802a006c0024137826e009a109c213045d027e0dd809e8237046c11241378416086208cc0f7027500ce1138023039a00cc08c8136837f06fc0fc4049800e0122119c21f0352059a115c0170026001208dc20f023503f607e81208453076409d42238252036c0dd801f02350836106824082cb08c40ad405380a60c9a0adc15b02c908861118220806708cc019420b8466082a113c2330455084e11b8226842308ec108420f847608a20f5c2430425058612281ea8067083c019413782ba04da08dc15f023503ee0b080fa82c700e40b140478076011a02ec03f00b903d606a80f4869f01041a7404d807a013204bc041012d017e01f805e81bf034c06f40dd81a603721cfc03b07810046020801082c7056c1028162816f00d405b8021004d08e601b8235004e0836111820c815b074c056416782b6059a0c8c23b047106360c8818d03f10e4e0e980ae81e303c41cf80eb072503c607880e5074d0f060c4800b008d0efe0ff80ce877b00ec0038046809700f40254231843e06a61198230802306a400880968777062402440d981a20362024c03b00910d3e0068096867701bc0368063069d038e07180f101da0cea1dcc039019d) (q (ReplayFast.packedGroup 6 0x5c001800502ee037a001c0030002004c00b8005007a00ec020805100d2095a001c0010026005c03e80788003000c000839f002a00240068225030a05a406f806900e1000e00180010061000e0018001010a02cc00a805700c6014c0a38038800700041de816901be005402b802100a50006000801501b2028401582248003000c05280150002001c00e800b006e038a003c025000e01240028169001e037c08f801a8003009405280a1002a020c04280450086009c002806f001e03e400081590726017c0b880df023e012a001c019019a016c050805d03ca078c07c8061006a00bc0328011000500660528019010202a400f820700e5007e04080a9014a01b403a80728033016405280a1002a0114021807b00fa009c00780190196013401f804e8033005400c8033003e00a2019c01503de03ec06e804a8053011c014807703cd00a607b81e1033a00cc014804b81c6012c05e4001804a02bc02a800080bb016c06680c903a601ca02dc0a1004e012402e802e805700ac02d407583ca081a036c07501f1013e027823880bb05ac02e4065802a099c16f4019830e006201fc1d9023204e200cc1e300c9005600c8014803701b40714015802a006c01f807d8076001201fc0150036001401f8041004a0204017407980b600f4002406980d201fc04480e9010d01a6034807900fa0dd203cc07901320ccc075838681130b0c1a3408786e20eb404c838880ff039c07980790662026419f407d81320e2a03cc07901e6039c191406d8016046a006c041001901a6034834480cb01940da401d80b602840c44003803a000c036811100f901b6001806d07450076084801d074a04041d9407d820e0e5a000c001027501e619280eb06dd01c6038811c80ef013c07c4071812601c203ac081010a031c0c94065826e02c2030c06100c901c604582f280d7077c038406380c6024c035405780ae03c2038c1f303da072a037c193015e089a032c03500c901b608283b080c701ac04582ac805b0094016404d80f608ba025c12f026a012a014c02903f100de01b812f02660bb2017c02f019900de170813505b900ae0b4804c8017002c050808e80170184015800b011e018402d818900de018a015c08f00da018401580df02d20122015c02b00ea00da036c05b031201b2013c007004d01be02e8171009900de037803701c501be1a9835501d60c6a014c1bf038200a201bc0ed006d00ce01980de80db0b54037802a80cf071c0e481f8801b0034002405582e2017a027c19701e9012e0948312808f07440a8403781c20d5a01ac19b00b900ce0c5807680030004077402d800208aa002c001000900a60008182803b043400e40278082025a012c07d004a009c1354025804a00a4013c08d004d00a603e8041007e00b40568028805b00b40448026805b010401f807d04da00cc055802c806700cc03e80a5030205bc12f81b3006a009c01e803f006d00d601a8027007600f401f809906ba021c1ac403786f6021c1c04035804e010401e803f06fa021c1bc4033807600fc03f8243004d00be03c80c8805b02e4130402984d602d4141402780b20974048826e804b00ec01f8066804705bc0c081b6804304bc071401d821e040c1cc4003821a042c07f839a8003048c090800101a2035c0018023005e093c00e8113004206ac13a82a1018a009409682970052082c11f814e804b008c000802f003a00841508003049e09d406280d701a2044c0d580d504520a04051827b012a029c10b8211046d0076011828b024e0072011c1290039008600080da803b000c00080d101aa035c125801d0512044c0d58273052200dc01781b1052a05240fe80c502c60a3c114827f0176028c04a8276803b04bc14840038032012c0938019027d0006090802f000605b400080a5008d000e0018021004a00740af8115027a00bc07e828b0146054c0aa814b04f60a841278297037607ec01181cd02c2082c0618035004d009609480028043000c094829c803b0684143400382420a44001812f0511000e01781550496000c09e804f04e600740518276803b030c06a80d7012a09fc0728229043e0a3c105802880070484001801d04960554025401d8006008400e81550252093a00ec17f02da035c0168025003a00cc09f810f020206dc1c8402d805a04940ab8248805b055c127402585420494146401d818209d409280c104e1000e0128003000200b400e404b81fa0a22016c121027a035406b802d00960a4414780370452053413f80bb0529012e0168129009500ce06880d301ae00ca025c14b052d00ce1c78117071900b60908021027a054c0168129052a030c10280370046056a016c2910542073401a8033018607fc0bf816d02f605d411f81dd010a01c41064021824204c4010802d0096092c095824e809705040258020809f054c14a404b805a02cc09e8201006a033c10e821f0422082c04e8029013e04ac0368145053500860a080b3027a035406b802d0042028c128804b043e082c05b8029050a08a414c404b848a0a7a010c02d016604f40bf8175069e0084052804b00aa096c125809f04120844027809a813f035406b80b7005209fc114828e80ab05d4025814300aa027c027825880ab05d402580b3027a08540f5820b04360914036815d0052091c027c055009e0caa036c0b3027a) (ReplayFast.packedGroup 1 0x30002004c00b8001002a0014016816f030202fc01181b500d6019a001c0010026)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9102 : (runProg 5 (evenMask 217) (s9102,get4 s9102 0) p9102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h24 h32 h36 h68 h70 h72 h76 h88 h90 h96 h100 h102 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u71 := (R (R (R u72 (R (R Z400 u68 68) u70 70) 72) u80 80) u88 88)
  have u104 := (R (R (R u72 (R (R Z405 u68 68) u70 70) 72) u80 80) u88 88)
  have u77 := (R u79 (R u71 Z748 71) 79)
  have u75 := (R u79 (R u71 Z751 71) 79)
  have u95 := (R u79 (R u71 Z754 71) 79)
  have u111 := (R u79 (R u71 Z755 71) 79)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u72 Z2060 72) 102) 104)
  have u112 := (R u104 (R u102 (R u72 Z2071 72) 102) 104)
  have u120 := (R u104 (R u102 (R u72 Z2072 72) 102) 104)
  have u7 := (R u71 Z300 71)
  have u69 := (R u79 (R u72 (R u71 Z328 71) 72) 79)
  have u67 := (R u79 (R u72 (R u71 Z331 71) 72) 79)
  have u87 := (R u79 (R u72 (R u71 Z334 71) 72) 79)
  have u74 := (R (R (R u76 (R (R Z613 u68 68) u75 75) 76) u80 80) u108 108)
  have u92 := (R (R (R u76 (R (R Z616 u68 68) u75 75) 76) u80 80) u108 108)
  have u28 := (R u92 Z1394 92)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s9102 := ⟨⟨⟨⟨⟨(R u65 Z23 65),(R u63 (R u32 Z3271 32) 63),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),(R Z4500 u112 112),(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨Z2138,(R (R (R Z5503 u87 87) u112 112) u120 120),Z2138,Z2138⟩,⟨(R u113 Z2538 113),Z7443,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u15 Z621 15),Z3619,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u92 (R u76 Z1428 76) 92),(R Z4720 u112 112),(R u92 (R u76 Z1428 76) 92),(R u92 (R u76 Z1428 76) 92)⟩,⟨(R (R (R Z2238 u75 75) u108 108) u111 111),(R Z6754 u68 68),(R (R (R Z2238 u75 75) u108 108) u111 111),(R (R (R Z2238 u75 75) u108 108) u111 111)⟩,⟨(R u63 Z2814 63),(R (R Z7761 u108 108) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z3879,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u32 Z1513 32),(R (R Z5218 u87 87) u112 112),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2352,(R (R (R Z6875 u68 68) u108 108) u116 116),Z2352,Z2352⟩,(R u127 Z3061 127)⟩,⟨⟨Z1076,Z4266,Z1076,Z1076⟩,⟨(R u36 Z1820 36),Z5401,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7199 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3213⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3454,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u32 (R u24 Z1184 24) 32),Z4652,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2144,(R (R Z5565 u90 90) u103 103),Z2144,Z2144⟩,⟨(R u113 Z2577 113),(R Z7602 u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R Z696 u10 10),Z3719,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1482,(R Z5073 u87 87),Z1482,Z1482⟩,⟨(R u36 Z2247 36),(R (R Z6762 u68 68) u118 118),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u113 Z2958 113),(R (R Z7789 u108 108) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z915 u90 90),Z4164,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5307 u112 112) u120 120),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2364,(R Z6902 u70 70),Z2364,Z2364⟩,(R u92 Z3110 92)⟩,⟨⟨Z1082,(R Z4300 u112 112),Z1082,Z1082⟩,⟨(R u36 Z1827 36),(R Z5409 u120 120),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2525 113),(R Z7246 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R Z3225 u118 118)⟩⟩,⟨⟨⟨(R u65 Z452 65),Z3566,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z4680 u112 112),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2153,(R Z5840 u120 120),Z2153,Z2153⟩,⟨(R u113 Z2635 113),Z7722,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z726 15),Z3762,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1499 u77 77) u95 95),(R (R Z5107 u90 90) u103 103),(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,⟨Z2254,(R Z6809 u68 68),Z2254,Z2254⟩,⟨Z3003,(R Z7836 u108 108),Z3003,Z3003⟩⟩,⟨⟨(R u24 Z976 24),Z4184,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5323 u87 87) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u102 Z2382 102),(R (R Z6990 u70 70) u118 118),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u24 Z1090 24),(R Z4396 u90 90),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u36 Z1834 36),(R Z5416 u120 120),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2530 113),(R Z7262 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3250 127)⟩⟩,⟨⟨⟨(R u76 (R u74 Z498 74) 76),Z3595,(R u76 (R u74 Z498 74) 76),(R u76 (R u74 Z498 74) 76)⟩,⟨Z1297,Z4704,Z1297,Z1297⟩,⟨Z2193,(R (R Z5869 u112 112) u120 120),Z2193,Z2193⟩,⟨(R u113 Z2744 113),Z7755,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z3860,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u32 Z1504 32),(R Z5193 u87 87),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2344 u77 77) u111 111),(R (R Z6846 u68 68) u118 118),(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,(R u63 Z3025 63)⟩,⟨⟨(R u24 Z989 24),Z4204,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z1762 u100 100),(R Z5349 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2397 u112 112),Z7177,(R Z2397 u112 112),(R Z2397 u112 112)⟩,(R u127 Z3166 127)⟩,⟨⟨Z1096,Z4452,Z1096,Z1096⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),(R Z5488 u87 87),(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u113 Z2534 113),Z7321,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u63 Z3272 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R Z4502 u120 120),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2139,(R (R Z5504 u87 87) u112 112),Z2139,Z2139⟩,⟨(R u113 Z2540 113),(R Z7459 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u15 Z622 15),Z3620,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u92 (R u76 Z1430 76) 92),Z4732,(R u92 (R u76 Z1430 76) 92),(R u92 (R u76 Z1430 76) 92)⟩,⟨(R (R (R Z2240 u75 75) u108 108) u111 111),(R Z6755 u68 68),(R (R (R Z2240 u75 75) u108 108) u111 111),(R (R (R Z2240 u75 75) u108 108) u111 111)⟩,⟨(R (R (R Z2855 u87 87) u103 103) u120 120),(R Z7762 u108 108),(R (R (R Z2855 u87 87) u103 103) u120 120),(R (R (R Z2855 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z902,Z3881,Z902,Z902⟩,⟨(R u32 Z1516 32),(R (R Z5219 u87 87) u120 120),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2358,(R (R (R Z6876 u68 68) u108 108) u118 118),Z2358,Z2358⟩,(R Z3094 u28 28)⟩,⟨⟨(R u24 Z1077 24),Z4268,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u36 Z1821 36),(R Z5404 u112 112),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2477,(R Z7200 u118 118),Z2477,Z2477⟩,Z3216⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3456,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 (R u24 Z1187 24) 32),(R Z4660 u112 112),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2147,(R Z5576 u90 90),Z2147,Z2147⟩,⟨(R u113 Z2632 113),(R (R Z7624 u108 108) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z697 u10 10),Z3739,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1494 u77 77) u95 95),(R Z5085 u120 120),(R (R Z1494 u77 77) u95 95),(R (R Z1494 u77 77) u95 95)⟩,⟨Z2248,(R Z6766 u68 68),Z2248,Z2248⟩,⟨Z2965,(R Z7790 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R Z967 u67 67),Z4168,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5313 u87 87) u90 90),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u102 Z2379 102),(R Z6906 u70 70),(R u102 Z2379 102),(R u102 Z2379 102)⟩,(R (R Z3118 u108 108) u116 116)⟩,⟨⟨Z1085,(R Z4302 u120 120),Z1085,Z1085⟩,⟨(R u36 Z1828 36),(R (R Z5412 u112 112) u120 120),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2526 113),Z7248,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨⟨(R u76 (R u74 Z486 74) 76),Z3572,(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z4688,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R Z2183 u108 108),Z5841,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2636 113),(R Z7736 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R u15 (R Z741 u7 7) 15) u31 31),Z3763,(R (R u15 (R Z741 u7 7) 15) u31 31),(R (R u15 (R Z741 u7 7) 15) u31 31)⟩,⟨Z1500,(R Z5109 u90 90),Z1500,Z1500⟩,⟨(R u36 Z2256 36),(R (R Z6813 u68 68) u108 108),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R Z3013 u90 90),Z7839,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u24 Z977 24),Z4188,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5324 u87 87) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u102 Z2391 102),(R Z6992 u70 70),(R u102 Z2391 102),(R u102 Z2391 102)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u24 Z1091 24),(R Z4400 u90 90),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u36 Z1838 36),(R (R (R Z5428 u87 87) u90 90) u120 120),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2531 113),(R Z7263 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3253 127)⟩⟩,⟨⟨⟨(R u76 (R u74 Z500 74) 76),Z3614,(R u76 (R u74 Z500 74) 76),(R u76 (R u74 Z500 74) 76)⟩,⟨(R (R Z1309 u10 10) u28 28),Z4708,(R (R Z1309 u10 10) u28 28),(R (R Z1309 u10 10) u28 28)⟩,⟨Z2214,(R (R Z6721 u68 68) u70 70),Z2214,Z2214⟩,⟨(R u113 Z2745 113),Z7758,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z3861,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1510,(R Z5205 u120 120),Z1510,Z1510⟩,⟨(R (R Z2347 u77 77) u111 111),(R (R Z6851 u68 68) u108 108),(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,(R u63 Z3037 63)⟩,⟨⟨(R (R (R Z1019 u68 68) u88 88) u116 116),Z4232,(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨(R u36 Z1770 36),(R (R Z5394 u103 103) u120 120),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7185 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3200⟩,⟨⟨Z1107,(R Z4456 u112 112),Z1107,Z1107⟩,⟨(R (R Z2002 u7 7) u40 40),(R (R Z5491 u87 87) u120 120),(R (R Z2002 u7 7) u40 40),(R (R Z2002 u7 7) u40 40)⟩,⟨(R u113 Z2535 113),Z7352,(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u63 (R u32 Z3274 32) 63),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),Z4508,(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨Z2141,(R (R Z5506 u87 87) u120 120),Z2141,Z2141⟩,⟨(R u113 Z2575 113),(R (R Z7486 u116 116) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z671,Z3683,Z671,Z671⟩,⟨(R u92 (R u76 Z1440 76) 92),(R Z5058 u87 87),(R u92 (R u76 Z1440 76) 92),(R u92 (R u76 Z1440 76) 92)⟩,⟨Z2243,(R (R Z6759 u68 68) u108 108),Z2243,Z2243⟩,⟨(R u113 Z2940 113),Z7765,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z903,Z3885,Z903,Z903⟩,⟨Z1519,(R (R Z5232 u90 90) u120 120),Z1519,Z1519⟩,⟨Z2360,(R (R Z6877 u68 68) u108 108),Z2360,Z2360⟩,(R Z3096 u28 28)⟩,⟨⟨(R u24 Z1079 24),Z4296,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u36 Z1822 36),(R Z5405 u120 120),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2478 u40 40),Z7218,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3219⟩⟩,⟨⟨⟨(R u74 (R u65 Z440 65) 74),Z3458,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u32 (R u24 Z1191 24) 32),Z4672,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2148,(R (R Z5647 u112 112) u120 120),Z2148,Z2148⟩,⟨(R u113 Z2633 113),Z7688,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u74 Z716 74),Z3760,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R Z1495 u95 95),(R (R Z5099 u87 87) u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u36 Z2250 36),(R (R Z6776 u68 68) u116 116),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z2978,(R Z7795 u116 116),Z2978,Z2978⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z4172,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5314 u87 87),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2380,(R (R Z6915 u70 70) u118 118),Z2380,Z2380⟩,(R u63 Z3127 63)⟩,⟨⟨(R u24 Z1088 24),Z4310,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u36 Z1832 36),(R Z5413 u112 112),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2528 113),(R Z7252 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3248 127)⟩⟩,⟨⟨⟨(R u76 (R u74 Z489 74) 76),Z3578,(R u76 (R u74 Z489 74) 76),(R u76 (R u74 Z489 74) 76)⟩,⟨Z1236,Z4692,Z1236,Z1236⟩,⟨Z2189,(R (R Z5857 u112 112) u120 120),Z2189,Z2189⟩,⟨(R u36 Z2664 36),(R Z7739 u118 118),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z3764,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u32 Z1502 32),(R Z5171 u103 103),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u36 Z2259 36),(R (R Z6815 u68 68) u116 116),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R Z3015 u90 90),(R Z7845 u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u24 Z982 24),Z4190,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5325 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u102 Z2392 102),(R (R Z6998 u70 70) u116 116),(R u102 Z2392 102),(R u102 Z2392 102)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u24 Z1092 24),(R (R Z4408 u90 90) u112 112),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R (R Z1923 u69 69) u103 103),(R (R Z5439 u87 87) u112 112),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u113 Z2532 113),(R (R Z7284 u108 108) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R (R u74 Z510 74) u90 90),Z3616,(R (R u74 Z510 74) u90 90),(R (R u74 Z510 74) u90 90)⟩,⟨(R (R Z1311 u10 10) u28 28),(R (R Z4712 u112 112) u120 120),(R (R Z1311 u10 10) u28 28),(R (R Z1311 u10 10) u28 28)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6748 u68 68),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R Z2750 u118 118),(R Z7759 u108 108),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z3863,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u32 Z1511 32),(R (R Z5208 u87 87) u90 90),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2348,(R (R Z6854 u68 68) u118 118),Z2348,Z2348⟩,(R u127 Z3050 127)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z4254 u87 87),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z5399 u112 112),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7191,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3201⟩,⟨⟨(R (R Z1123 u70 70) u88 88),Z4464,(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨Z2110,(R Z5492 u87 87),Z2110,Z2110⟩,⟨(R u113 Z2536 113),Z7412,(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R (R Z3316 u96 96) u112 112) u120 120),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u24 Z1130 24),(R (R Z4636 u103 103) u112 112),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2142,(R Z5520 u90 90),Z2142,Z2142⟩,⟨(R u113 Z2576 113),(R Z7600 u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R Z694 u10 10),Z3684,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1470 u31 31),(R Z5070 u120 120),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u36 Z2244 36),(R (R Z6761 u68 68) u116 116),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u113 Z2943 113),(R (R Z7788 u108 108) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z914 u90 90),Z4124,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1535,(R Z5295 u120 120),Z1535,Z1535⟩,⟨Z2361,(R (R Z6882 u68 68) u116 116),Z2361,Z2361⟩,(R u92 Z3101 92)⟩,⟨⟨(R u24 Z1080 24),(R Z4298 u112 112),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u36 Z1826 36),Z5406,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2479 u40 40),Z7221,(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R Z3224 u118 118)⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),Z3465,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z4676,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2150,(R (R (R Z5832 u103 103) u112 112) u120 120),Z2150,Z2150⟩,⟨(R u113 Z2634 113),Z7691,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R (R Z721 u70 70) u77 77) u80 80),Z3761,(R (R (R Z721 u70 70) u77 77) u80 80),(R (R (R Z721 u70 70) u77 77) u80 80)⟩,⟨(R (R Z1496 u77 77) u95 95),(R Z5102 u90 90),(R (R Z1496 u77 77) u95 95),(R (R Z1496 u77 77) u95 95)⟩,⟨(R u36 Z2253 36),(R (R Z6791 u68 68) u118 118),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z2981,(R Z7833 u108 108),Z2981,Z2981⟩⟩,⟨⟨(R u24 Z971 24),(R Z4176 u112 112),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),(R Z5320 u87 87),(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,⟨Z2381,(R (R Z6944 u70 70) u118 118),Z2381,Z2381⟩,(R u63 Z3128 63)⟩,⟨⟨(R u24 Z1089 24),(R (R Z4358 u87 87) u120 120),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u36 Z1833 36),(R Z5415 u120 120),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2529 113),(R Z7260 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3249 127)⟩⟩,⟨⟨⟨(R u76 (R u74 Z496 74) 76),Z3593,(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,⟨(R Z1285 u90 90),(R Z4696 u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2191,(R Z5860 u120 120),Z2191,Z2191⟩,⟨(R u113 Z2743 113),(R Z7754 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z762 15),Z3830,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u32 Z1503 32),Z5182,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2318,(R (R Z6843 u68 68) u108 108),Z2318,Z2318⟩,⟨(R Z3016 u90 90),(R (R Z7847 u108 108) u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u24 Z983 24),(R Z4198 u90 90),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5337 u90 90) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u102 Z2394 102),(R (R Z7006 u70 70) u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 Z3164 127)⟩,⟨⟨Z1094,Z4448,Z1094,Z1094⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R (R Z5484 u87 87) u103 103) u112 112),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2533 113),(R (R Z7290 u116 116) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u15 Z531 15),Z3618,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z4716 u112 112),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R (R Z2237 u75 75) u108 108) u111 111),(R Z6749 u68 68),(R (R (R Z2237 u75 75) u108 108) u111 111),(R (R (R Z2237 u75 75) u108 108) u111 111)⟩,⟨Z2806,(R (R Z7760 u108 108) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z3878,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u32 Z1512 32),(R Z5215 u87 87),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2351,(R Z6855 u68 68),Z2351,Z2351⟩,(R u127 Z3056 127)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R Z4258 u90 90),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z5400 u120 120),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7193,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3210⟩,⟨⟨(R (R Z1124 u88 88) u118 118),Z4492,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2137,(R (R Z5495 u87 87) u112 112),Z2137,Z2137⟩,⟨(R u113 Z2537 113),(R Z7442 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u63 (R u32 Z3268 32) 63)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9102 ok9102)
