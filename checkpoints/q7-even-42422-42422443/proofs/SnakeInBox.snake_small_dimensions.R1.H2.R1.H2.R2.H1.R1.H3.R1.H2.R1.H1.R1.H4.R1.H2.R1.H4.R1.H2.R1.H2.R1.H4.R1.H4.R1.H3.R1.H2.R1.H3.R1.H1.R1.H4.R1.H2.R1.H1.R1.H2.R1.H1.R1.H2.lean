import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s23647 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 89620666974236) (lf 90117) (lf 90117)) (node (lf 1035927981061849222) (lf 112162266316852) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102157552558725185994768402) (lf 972882534818578482) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13872528070710125068344) (lf 909828284765143096) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 10403029131) (lf 1116998271643877440) (lf 10403029131) (lf 10403029131)) (node (lf 8929043885775664726162) (lf 1080969471202066496) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9224371956382669815962) (lf 1098989372571549770) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105535)) (node (node (lf 1482899) (lf 138548129792016) (lf 1482899) (lf 1482899)) (node (lf 32439015923739) (lf 9298122896727891165262) (lf 32439015923739) (lf 32439015923739)) (node (lf 8929278100447367282850) (lf 7969885227341442498568) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260709)) (node (node (lf 270351) (lf 11677319208) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 76973062479884) (lf 1630279) (lf 1630279)) (node (lf 8855513644349823500462) (lf 1098999263142838308) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490139))) (node (node (node (lf 1204363) (lf 1134996726765027356) (lf 1204363) (lf 1204363)) (node (lf 15772016811) (lf 9297996782744185028662) (lf 15772016811) (lf 15772016811)) (node (lf 51133264076869) (lf 1004423675531460664) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389615707) (lf 8117540271112959230008) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537246859) (lf 13691543636) (lf 10537246859) (lf 10537246859)) (node (lf 134702591025331) (lf 131955220676686) (lf 134702591025331) (lf 134702591025331)) (node (lf 139103053766861) (lf 122610042896472) (lf 139103053766861) (lf 139103053766861)) (lf 8658034785)) (node (node (lf 12282159239) (lf 85767544438812) (lf 12282159239) (lf 12282159239)) (node (lf 33539064504349) (lf 107764958093380) (lf 33539064504349) (lf 33539064504349)) (node (lf 1958119) (lf 9002839847275296391180) (lf 1958119) (lf 1958119)) (lf 3375413)) (node (node (lf 1564827) (lf 1116994970222805032) (lf 1564827) (lf 1564827)) (node (lf 12175328519691862294538) (lf 122608834625572) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846315731) (lf 801732000385220646) (lf 16846315731) (lf 16846315731)) (lf 3506535))) (node (node (node (lf 1613957) (lf 13087703092) (lf 1613957) (lf 1613957)) (node (lf 11745452175) (lf 981884780365381686) (lf 11745452175) (lf 11745452175)) (node (lf 9076798002144061571222) (lf 134153237332028) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926889558125) (lf 990910671452045372) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13892722831) (lf 1135039058432458864) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669491) (lf 136354072559706) (lf 135802102669491) (lf 135802102669491)) (node (lf 778319) (lf 990866690986508296) (lf 778319) (lf 778319)) (lf 3187075)) (node (node (lf 3959660571) (lf 837755298235498524) (lf 3959660571) (lf 3959660571)) (node (lf 1564859) (lf 882780300131205128) (lf 1564859) (lf 1564859)) (node (lf 16644964580) (lf 990885382684229668) (lf 16644964580) (lf 16644964580)) (lf 3522881)) (node (node (lf 12953329821) (lf 6862999539014284247086) (lf 12953329821) (lf 12953329821)) (node (lf 121509793800333) (lf 134148203995172) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104933028021) (lf 909818391442309158) (lf 139104933028021) (lf 139104933028021)) (lf 3449251))) (node (node (node (lf 22541129293831) (lf 112162669617210) (lf 22541129293831) (lf 22541129293831)) (node (lf 1466419) (lf 9298167921729048674362) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 1099000917779185732) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105000128732) (lf 8117540285406610391122) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 3422740499) (lf 837748701165731856) (lf 3422740499) (lf 3422740499)) (node (lf 66524816023605) (lf 136353133035604) (lf 66524816023605) (lf 66524816023605)) (node (lf 942187) (lf 7305739390291907379208) (lf 942187) (lf 942187)) (lf 3457297)) (node (node (lf 10478020867438799962124) (lf 136349911810076) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 614467) (lf 76972189581324) (lf 614467) (lf 614467)) (node (lf 1639371844329750628) (lf 118753161871396) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3178833)) (node (node (lf 55528894308389) (lf 102266661453876) (lf 55528894308389) (lf 55528894308389)) (node (lf 1071978770998018190) (lf 1098969576328912934) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130803) (lf 9002839868166017318962) (lf 16712130803) (lf 16712130803)) (lf 89620667195420)))) (node (node (node (node (lf 90119) (lf 864780749122306076) (lf 90119) (lf 90119)) (node (lf 31338833174537) (lf 8855364995867386429492) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410953375891) (lf 122607895019576) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130777) (lf 1098979471933276216) (lf 16712130777) (lf 16712130777))) (node (node (lf 13624270987) (lf 13825761358) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286643) (lf 13826097230) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332555816989) (lf 972892974609006674) (lf 53332555816989) (lf 53332555816989)) (lf 2056383)) (node (node (lf 98966516678788) (lf 1080976070419546128) (lf 98966516678788) (lf 98966516678788)) (node (lf 94905178124558541550600218) (lf 1008923970718318676) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693605) (lf 9002956938666584981512) (lf 7315693605) (lf 7315693605)) (lf 3162411)) (node (node (lf 778267) (lf 12080021544) (lf 778267) (lf 778267)) (node (lf 127008023109831) (lf 122606686879780) (lf 127008023109831) (lf 127008023109831)) (node (lf 1974511) (lf 765703200144965670) (lf 1974511) (lf 1974511)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 1597480) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082649227) (lf 9150449851752004452406) (lf 102816082649227) (lf 102816082649227)) (node (lf 12544308438262711230546) (lf 1099000916973879352) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16980599027) (lf 9003002001051137835064) (lf 16980599027) (lf 16980599027))) (node (node (lf 13758505101) (lf 138552156643452) (lf 13758505101) (lf 13758505101)) (node (lf 31339772796967) (lf 14630469716) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709890863261) (lf 120953527591004) (lf 123709890863261) (lf 123709890863261)) (lf 8657838145)) (node (node (lf 1515671) (lf 6862999529118679597084) (lf 1515671) (lf 1515671)) (node (lf 68723839311925) (lf 12818677855) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040911047) (lf 765703198936973348) (lf 16040911047) (lf 16040911047)) (lf 3473719)) (node (node (lf 1826967) (lf 1671208) (lf 1826967) (lf 1826967)) (node (lf 129207314784459) (lf 115455096930340) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727329415221) (lf 7969822193439333613606) (lf 68727329415221) (lf 68727329415221)) (lf 3309933))) (node (node (node (lf 4765048839) (lf 1135006070465912884) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 864793388674187322) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332287348821) (lf 909834883244310596) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329235005) (lf 134148204101692) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 13892706439) (lf 85771570872336) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925158) (lf 138553498501216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827023) (lf 747672308961034248) (lf 1827023) (lf 1827023)) (lf 3285391)) (node (node (lf 10537361555) (lf 105563585773596) (lf 10537361555) (lf 10537361555)) (node (lf 70922862567481) (lf 945830694914506760) (lf 70922862567481) (lf 70922862567481)) (node (lf 7315742795) (lf 972875381952888868) (lf 7315742795) (lf 7315742795)) (lf 3227973)) (node (node (lf 1843361) (lf 9297996778346138517550) (lf 1843361) (lf 1843361)) (node (lf 120960038027404) (lf 860288695038050342) (lf 120960038027404) (lf 120960038027404)) (node (lf 9298276040563618513076) (lf 9002812842170206535722) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3219847))) (node (node (node (lf 1188972292462395396) (lf 1008908582051905594) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 32439284424723) (lf 12885590080) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510733439179) (lf 990900776048754758) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056879) (lf 1098997064119713880) (lf 1056879) (lf 1056879))) (node (node (lf 5570453523) (lf 864770298930003984) (lf 5570453523) (lf 5570453523)) (node (lf 136901614297269) (lf 1135024767532761174) (lf 136901614297269) (lf 136901614297269)) (node (lf 1990885) (lf 8117396129536604045320) (lf 1990885) (lf 1990885)) (lf 3375389)) (node (node (lf 10478164998020038606860) (lf 981896879422521372) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1663171) (lf 105012756185100) (lf 1663171) (lf 1663171)) (node (lf 7584211051) (lf 945863679390810148) (lf 7584211051) (lf 7584211051)) (lf 3342673)) (node (node (lf 88255274414891845003001860) (lf 918839889179967540) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7583948817) (lf 882798991828877354) (lf 7583948817) (lf 7583948817)) (node (lf 16577880279) (lf 990889780730888242) (lf 16577880279) (lf 16577880279)) (lf 123156241842243)))) (node (node (node (node (lf 1138821) (lf 927831143905607708) (lf 1138821) (lf 1138821)) (node (lf 32438747488267) (lf 9298122882434240004148) (lf 32438747488267) (lf 32438747488267)) (node (lf 1089990970752647314) (lf 891817741928415288) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712114393) (lf 882806689282687032) (lf 16712114393) (lf 16712114393))) (node (node (lf 1155085) (lf 14631329882) (lf 1155085) (lf 1155085)) (node (lf 64325524299827) (lf 15034056800) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725987057749) (lf 122609640243282) (lf 68725987057749) (lf 68725987057749)) (lf 1958111)) (node (node (lf 3691175943) (lf 1116971880478834704) (lf 3691175943) (lf 3691175943)) (node (lf 855786745484361882) (lf 1117024657037197396) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2007269) (lf 828739301008506892) (lf 2007269) (lf 2007269)) (lf 3440943)) (node (node (lf 86441664369572614215221262) (lf 837769590141796392) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035941177349128326) (lf 122607492284452) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7852679219) (lf 8117333095634495160358) (lf 7852679219) (lf 7852679219)) (lf 3490145))) (node (node (node (lf 2483134469) (lf 131952334995496) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 117659958689846) (lf 1433647) (lf 1433647)) (node (lf 103366625961301253300994070) (lf 122608834625596) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16846315739) (lf 990899676335603772) (lf 16846315739) (lf 16846315739))) (node (node (lf 7526974222789667537028) (lf 131948912214051) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 30239992635415) (lf 16912449620) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008927827197264028) (lf 134153237332076) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 17249050817)) (node (node (lf 1515681) (lf 9297969746852769595420) (lf 1515681) (lf 1515681)) (node (lf 11658900736126696767540) (lf 860278797419986952) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 15503777959) (lf 882796790993436708) (lf 15503777959) (lf 15503777959)) (lf 3440955)) (node (node (lf 1318945) (lf 14630469672) (lf 1318945) (lf 1318945)) (node (lf 8634058124478226456770) (lf 122610042732580) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68727329169461) (lf 882796790993616934) (lf 68727329169461) (lf 68727329169461)) (lf 3178869))) (node (node (node (lf 13355786375) (lf 112162401181750) (lf 13355786375) (lf 13355786375)) (node (lf 1433745) (lf 119859250413626) (lf 1433745) (lf 1433745)) (node (lf 1549291054346977364) (lf 972885278027612228) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 114852565098911132447113276) (lf 7969939303522319876164) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1140957193) (lf 9664004112) (lf 1140957193) (lf 1140957193)) (node (lf 1515577) (lf 113263388557390) (lf 1515577) (lf 1515577)) (node (lf 123709890961569) (lf 6789167505832317108232) (lf 123709890961569) (lf 123709890961569)) (lf 3211529)) (node (node (lf 12550627475) (lf 9298023790048298139676) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705601568) (lf 990866691188293640) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040943819) (lf 891813885987192868) (lf 16040943819) (lf 16040943819)) (lf 3162439)) (node (node (lf 303139) (lf 123156980039726) (lf 303139) (lf 303139)) (node (lf 7449731147) (lf 1004410480183771174) (lf 7449731147) (lf 7449731147)) (node (lf 1135043461982748852) (lf 828755797172748330) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3506557))) (node (node (node (lf 1138699) (lf 13087801408) (lf 1138699) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 131954281152576) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510733373595) (lf 1098987168514957382) (lf 121510733373595) (lf 121510733373595)) (lf 974959)) (node (node (lf 1466515) (lf 13691387920) (lf 1466515) (lf 1466515)) (node (lf 12953526453) (lf 1135030265090900064) (lf 12953526453) (lf 12953526453)) (node (lf 1990887) (lf 891787497708158984) (lf 1990887) (lf 1990887)) (lf 3490077)) (node (node (lf 121506572230797) (lf 981870486714220572) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459212463387459588) (lf 891789698409218060) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7449731119) (lf 1098986069003108388) (lf 7449731119) (lf 7449731119)) (lf 3359063)) (node (node (lf 56628003282983) (lf 113261777895476) (lf 56628003282983) (lf 56628003282983)) (node (lf 184725470298128) (lf 93465736896554) (lf 184725470298128) (lf 184725470298128)) (node (lf 16577650871) (lf 9002893911361545863218) (lf 16577650871) (lf 16577650871)) (lf 810737552788455440)))) (node (node (node (node (lf 1138823) (lf 1008895937198424092) (lf 1138823) (lf 1138823)) (node (lf 10994736874783047434250) (lf 7084387493895012302902) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327403610195) (lf 1004418177973239864) (lf 64327403610195) (lf 64327403610195)) (node (lf 17249018041) (lf 909828287046959160) (lf 17249018041) (lf 17249018041))) (node (node (lf 1206980094371930122) (lf 16107724912) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 64325255864357) (lf 13825114190) (lf 64325255864357) (lf 64325255864357)) (node (lf 12839492374438441861204) (lf 990910678095855704) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8658067569)) (node (node (lf 1499287) (lf 9150593946049359642640) (lf 1499287) (lf 1499287)) (node (lf 9224227823600260169882) (lf 9298167939321234718810) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986798663) (lf 801717703512834060) (lf 7986798663) (lf 7986798663)) (lf 3162419)) (node (node (lf 1564833) (lf 1116992771199516712) (lf 1564833) (lf 1564833)) (node (lf 50033081278475) (lf 14965768228) (lf 50033081278475) (lf 50033081278475)) (node (lf 16443662547) (lf 7231925408891845099558) (lf 16443662547) (lf 16443662547)) (lf 3260771))) (node (node (node (lf 1122437) (lf 13087653934) (lf 1122437) (lf 1122437)) (node (lf 11142328850567594852390) (lf 138550679928886) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311441649815) (lf 122610042732604) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846119099) (lf 990902974870536252) (lf 16846119099) (lf 16846119099))) (node (node (lf 3154239495) (lf 1135026963804553306) (lf 3154239495) (lf 3154239495)) (node (lf 93696104730989123407855654) (lf 136353804124246) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1826911) (lf 801715503818375176) (lf 1826911) (lf 1826911)) (lf 17248952545)) (node (node (lf 1777849) (lf 819740899725983772) (lf 1777849) (lf 1777849)) (node (lf 516155) (lf 74771019038728) (lf 516155) (lf 516155)) (node (lf 136355549855972) (lf 91266713174052) (lf 136355549855972) (lf 136355549855972)) (lf 3375425)) (node (node (lf 4362346513) (lf 16912449576) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 12818677796) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 112434676543674628493180980) (lf 1098969576328626214) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3342709))) (node (node (node (lf 13355901063) (lf 1135007172595253302) (lf 13355901063) (lf 13355901063)) (node (lf 1974465) (lf 1135019268766662714) (lf 1974465) (lf 1974465)) (node (lf 16711885015) (lf 107764958199876) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609606975708) (lf 972885278900027460) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 9731940489) (lf 8264952072126085890064) (lf 9731940489) (lf 9731940489)) (node (lf 35737953558569) (lf 1135020369486250062) (lf 35737953558569) (lf 35737953558569)) (node (lf 1153045214564941984) (lf 7969795155348894924808) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178765)) (node (node (lf 14698373275) (lf 117658213859356) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231119008) (lf 1098983321566609416) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15772246187) (lf 101162317971492) (lf 15772246187) (lf 15772246187)) (lf 3162443)) (node (node (lf 1368227) (lf 918834391621746740) (lf 1368227) (lf 1368227)) (node (lf 131405532684431) (lf 1004423674323501094) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986896951) (lf 828760191998033970) (lf 7986896951) (lf 7986896951)) (lf 3408255))) (node (node (node (lf 2885902347) (lf 963875884313002048) (lf 2885902347) (lf 2885902347)) (node (lf 133602945179827) (lf 1117004870659801152) (lf 133602945179827) (lf 133602945179827)) (node (lf 9224371956933029675210) (lf 972888576562495562) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105595)) (node (node (lf 12013756563) (lf 119856431841296) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 1080977167783460942) (lf 1531963) (lf 1531963)) (node (lf 1925283) (lf 990866690986704904) (lf 1925283) (lf 1925283)) (lf 3490079)) (node (node (lf 14832345229) (lf 8265123215508996046876) (lf 14832345229) (lf 14832345229)) (node (lf 125358017388738) (lf 972882532268441612) (lf 125358017388738) (lf 125358017388738)) (node (lf 16175194287) (lf 990907372917112868) (lf 16175194287) (lf 16175194287)) (lf 3277145)) (node (node (lf 100617059360903) (lf 123157382692916) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033618214931) (lf 105015306321970) (lf 50033618214931) (lf 50033618214931)) (node (lf 13872528070710259515480) (lf 9002983983354093436978) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 10939924496))))) (node (node (node (node (node (lf 155653) (lf 810737553593761820) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 1008918478797406260) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438002440724053245970) (lf 1004423675128807474) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130805) (lf 972878680487854136) (lf 16712130805) (lf 16712130805))) (node (node (lf 11476770955) (lf 1135012670153392192) (lf 11476770955) (lf 11476770955)) (node (lf 8929061900174174208146) (lf 1135012667535818816) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1810525) (lf 1098989367538212938) (lf 1810525) (lf 1810525)) (lf 2056439)) (node (node (lf 1286277) (lf 927853683088670736) (lf 1286277) (lf 1286277)) (node (lf 67623924949035) (lf 8265123242996786741326) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876069) (lf 7969903241739952013320) (lf 1876069) (lf 1876069)) (lf 3309861)) (node (node (lf 778273) (lf 819754091852234792) (lf 778273) (lf 778273)) (node (lf 12027664488512300269574) (lf 1098955282677751820) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1974385) (lf 134148204101668) (lf 1974385) (lf 1974385)) (lf 3539291))) (node (node (node (lf 1335435) (lf 98966985670696) (lf 1335435) (lf 1335435)) (node (lf 12550758539) (lf 105565330604086) (lf 12550758539) (lf 12550758539)) (node (lf 64327672078421) (lf 105015709368376) (lf 64327672078421) (lf 64327672078421)) (node (lf 8389615675) (lf 972878681830260792) (lf 8389615675) (lf 8389615675))) (node (node (lf 13758472331) (lf 119860458971226) (lf 13758472331) (lf 13758472331)) (node (lf 16443154611) (lf 136353267253326) (lf 16443154611) (lf 16443154611)) (node (lf 121510733389981) (lf 1098997069152944216) (lf 121510733389981) (lf 121510733389981)) (lf 8658034753)) (node (node (lf 14429642887) (lf 95667980976156) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860085) (lf 115461539487826) (lf 68723570860085) (lf 68723570860085)) (node (lf 2023655) (lf 990868890009960460) (lf 2023655) (lf 2023655)) (lf 3424565)) (node (node (lf 1826971) (lf 12885426216) (lf 1826971) (lf 1826971)) (node (lf 120410416455883) (lf 111057050353700) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846315699) (lf 9002812839971183280166) (lf 16846315699) (lf 16846315699)) (lf 3539303))) (node (node (node (lf 1105927) (lf 112162266964020) (lf 1105927) (lf 1105927)) (node (lf 16040452267) (lf 8043744286519220420662) (lf 16040452267) (lf 16040452267)) (node (lf 9076798002144061472918) (lf 134155384815676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926889558077) (lf 118754504278076) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 11745222795) (lf 1135043456478969976) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 138553095848026) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843423) (lf 74774038741000) (lf 1843423) (lf 1843423)) (lf 3219847)) (node (node (lf 6107144219) (lf 8264979100320919928860) (lf 6107144219) (lf 6107144219)) (node (lf 1564855) (lf 1004410478170505224) (lf 1564855) (lf 1564855)) (node (lf 1925227) (lf 828760191729549348) (lf 1925227) (lf 1925227)) (lf 3547567)) (node (node (lf 15100813469) (lf 9297969756748374245422) (lf 15100813469) (lf 15100813469)) (node (lf 120960038027460) (lf 134155384815652) (lf 120960038027460) (lf 120960038027460)) (node (lf 136905641205941) (lf 9002983976757023670310) (lf 136905641205941) (lf 136905641205941)) (lf 3506553))) (node (node (node (lf 22541129293829) (lf 927843788759089210) (lf 22541129293829) (lf 22541129293829)) (node (lf 32439284441139) (lf 9298276008120105762874) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357961290) (lf 1004413780866187334) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140754468896988) (lf 9002984000946279481426) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 5570224147) (lf 9150422809263519252496) (lf 5570224147) (lf 5570224147)) (node (lf 66524279119913) (lf 138552156323924) (lf 66524279119913) (lf 66524279119913)) (node (lf 106994141370981130044981282) (lf 7453313342881852227592) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490065)) (node (node (lf 10478164982626875817996) (lf 138548935098396) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 680003) (lf 122604942032908) (lf 680003) (lf 680003)) (node (lf 1639378441600868458) (lf 120952453562404) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3211601)) (node (node (lf 10773132748219717271556) (lf 918836590645035060) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8781650092016033906830) (lf 1099000915765919782) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130791) (lf 882803388063383602) (lf 16712130791) (lf 16712130791)) (lf 10939293736)))) (node (node (node (node (lf 155659) (lf 10940022812) (lf 155659) (lf 155659)) (node (lf 31338833158153) (lf 981883680853753908) (lf 31338833158153) (lf 31338833158153)) (node (lf 1089990970954113218) (lf 882810542673657912) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130745) (lf 7305793459875714990136) (lf 16712130745) (lf 16712130745))) (node (node (lf 11476885643) (lf 13826023502) (lf 11476885643) (lf 11476885643)) (node (lf 31339638579237) (lf 1671252) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725718605909) (lf 990907373118521426) (lf 68725718605909) (lf 68725718605909)) (lf 2023663)) (node (node (lf 1237015) (lf 927820693713305616) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 1008926169741606996) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564549) (lf 9002983960264349253640) (lf 7852564549) (lf 7852564549)) (lf 3244331)) (node (node (lf 188431) (lf 112162266054696) (lf 188431) (lf 188431)) (node (lf 118211393151111) (lf 105014769303588) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105585) (lf 7231889380094826070054) (lf 2105585) (lf 2105585)) (lf 3375457))) (node (node (node (lf 872488965) (lf 13691543592) (lf 872488965) (lf 872488965)) (node (lf 8633913991695749628042) (lf 13691699254) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12544308438262509879364) (lf 107764957872188) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980599019) (lf 1098979471933669432) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537246853) (lf 117653516222499) (lf 10537246853) (lf 10537246853)) (node (lf 31339772796951) (lf 15033172052) (lf 31339772796951) (lf 31339772796951)) (node (lf 139103322218653) (lf 122610311331932) (lf 139103322218653) (lf 139103322218653)) (lf 17249050873)) (node (node (lf 1777815) (lf 7084360458003596869660) (lf 1777815) (lf 1777815)) (node (lf 68723839311901) (lf 105012487553032) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911015) (lf 801731996492808228) (lf 16040911015) (lf 16040911015)) (lf 3522871)) (node (node (lf 1564815) (lf 13825065000) (lf 1564815) (lf 1564815)) (node (lf 120410282221707) (lf 122609640030244) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727597867093) (lf 8117396146029278461990) (lf 68727597867093) (lf 68727597867093)) (lf 3342701))) (node (node (node (lf 9597689991) (lf 837769597188259894) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 8265006138411358617658) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526426882133) (lf 945863686705791044) (lf 66526426882133) (lf 66526426882133)) (node (lf 68726792364093) (lf 7969885260326791331908) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13892968591) (lf 702640712344371216) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925142) (lf 136355548954736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 7969741112153366380552) (lf 1843297) (lf 1843297)) (lf 3293443)) (node (node (lf 10537361547) (lf 864776895999770652) (lf 10537361547) (lf 10537361547)) (node (lf 11806208975238779568160) (lf 1004418174752014344) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742763) (lf 1098976173398310948) (lf 7315742763) (lf 7315742763)) (lf 3260741)) (node (node (lf 15100813457) (lf 105564793733166) (lf 15100813457) (lf 15100813457)) (node (lf 120960037978252) (lf 105014501015590) (lf 120960037978252) (lf 120960037978252)) (node (lf 1135043461982863540) (lf 7231952432688632627242) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3375485))) (node (node (node (lf 9731907719) (lf 1080966176089964602) (lf 9731907719) (lf 9731907719)) (node (lf 63225878470707) (lf 117660629778496) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003542139091) (lf 1004423676470984774) (lf 138003542139091) (lf 138003542139091)) (lf 1056863)) (node (node (lf 10109185075051814371347) (lf 8265006115321614434320) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 12953526455) (lf 1008926176989413466) (lf 12953526455) (lf 12953526455)) (node (lf 1876163) (lf 828737105475076104) (lf 1876163) (lf 1876163)) (lf 3391773)) (node (node (lf 10478164998020239958028) (lf 1008918477186793500) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1728707) (lf 122604942229516) (lf 1728707) (lf 1728707)) (node (lf 7584211047) (lf 972885277557686308) (lf 7584211047) (lf 7584211047)) (lf 3162451)) (node (node (lf 10773348927598900822020) (lf 864790090139303988) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7584096273) (lf 1004418177033715754) (lf 7584096273) (lf 7584096273)) (node (lf 16577880247) (lf 97863783120946) (lf 16577880247) (lf 16577880247)) (lf 734172510832263184)))) (node (node (node (node (lf 1204357) (lf 89620667334684) (lf 1204357) (lf 1204357)) (node (lf 58827831894059) (lf 9298140896832749518900) (lf 58827831894059) (lf 58827831894059)) (node (lf 8929206034056095482002) (lf 909832140437930040) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114361) (lf 9002893914660080746552) (lf 16712114361) (lf 16712114361))) (node (node (lf 15944059559941) (lf 15033720928) (lf 15944059559941) (lf 15944059559941)) (node (lf 64324987412517) (lf 16107798640) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332555767837) (lf 1098993770618060882) (lf 53332555767837) (lf 53332555767837)) (lf 1958079)) (node (node (lf 5838921751) (lf 1134986279256752144) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078634) (lf 8265123247394833252438) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876165) (lf 76969840771084) (lf 1876165) (lf 1876165)) (lf 3457327)) (node (node (lf 1319067) (lf 864791188308672552) (lf 1319067) (lf 1319067)) (node (lf 1035945575395639430) (lf 105015708942372) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7718199347) (lf 765703203366191142) (lf 7718199347) (lf 7718199347)) (lf 3514795))) (node (node (node (lf 4630618117) (lf 136350381572136) (lf 4630618117) (lf 4630618117)) (node (lf 25841409253391) (lf 123157516910646) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038939215151126) (lf 115455096930364) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315707) (lf 107759387836476) (lf 16846315707) (lf 16846315707))) (node (node (lf 1171471) (lf 1008923975214694486) (lf 1171471) (lf 1171471)) (node (lf 65424633258023) (lf 119861129461846) (lf 65424633258023) (lf 65424633258023)) (node (lf 1135030266232520860) (lf 134155384815724) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17249018097)) (node (node (lf 1777825) (lf 6863008536317934354460) (lf 1777825) (lf 1777825)) (node (lf 11658900734477227950108) (lf 860285394489851912) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16712081639) (lf 909818389160312868) (lf 16712081639) (lf 16712081639)) (lf 3506491)) (node (node (lf 2214830097) (lf 15033172008) (lf 2214830097) (lf 2214830097)) (node (lf 8043708269824413548682) (lf 120959097602084) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 112434676557187077582389332) (lf 909818389160493094) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3228021))) (node (node (node (lf 11208351879) (lf 981884785264377910) (lf 11208351879) (lf 11208351879)) (node (lf 1974447) (lf 131953878499386) (lf 1974447) (lf 1974447)) (node (lf 1549304248486510676) (lf 1004421477313478724) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 114852675792886373586534460) (lf 8117513256112264724548) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10035172900632860393480) (lf 79170474672144) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953558581) (lf 1008919579919646798) (lf 35737953558581) (lf 35737953558581)) (node (lf 1153045214564942040) (lf 765686707470549000) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3293449)) (node (node (lf 14698111123) (lf 13691486236) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705568800) (lf 1004423672310235144) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943787) (lf 909828284765110308) (lf 16040943787) (lf 16040943787)) (lf 3211591)) (node (node (lf 319523) (lf 138550143057966) (lf 319523) (lf 319523)) (node (lf 131405532717255) (lf 1004418176765280294) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147495) (lf 990885382684377130) (lf 8121147495) (lf 8121147495)) (lf 3539325))) (node (node (node (lf 1812045835) (lf 112163072270400) (lf 1812045835) (lf 1812045835)) (node (lf 92487031319405306755432466) (lf 136352327729216) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003542139035) (lf 1099000917913403462) (lf 138003542139035) (lf 138003542139035)) (lf 974943)) (node (node (lf 1728659) (lf 113259361976336) (lf 1728659) (lf 1728659)) (node (lf 16711622837) (lf 1135043459230433400) (lf 16711622837) (lf 16711622837)) (node (lf 1892547) (lf 909801896486076424) (lf 1892547) (lf 1892547)) (lf 3522845)) (node (node (lf 10805813389) (lf 1008892084881096732) (lf 10805813389) (lf 10805813389)) (node (lf 1459221259480481796) (lf 1004411577950584844) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194347) (lf 972886377069330468) (lf 16175194347) (lf 16175194347)) (lf 3408215)) (node (node (lf 30239724199943) (lf 12080283700) (lf 30239724199943) (lf 30239724199943)) (node (lf 184725470445584) (lf 1098983323848310826) (lf 184725470445584) (lf 184725470445584)) (node (lf 9150697582724241866934) (lf 7969885250431186681906) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 819744752043212816)))) (node (node (node (node (lf 1204359) (lf 1008913529384468508) (lf 1204359) (lf 1204359)) (node (lf 10994736881380117200906) (lf 918836590779252790) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51132995625029) (lf 972882535221231672) (lf 51132995625029) (lf 51132995625029)) (node (lf 16711884985) (lf 7969939296925250109496) (lf 16711884985) (lf 16711884985))) (node (node (lf 1206980094170578948) (lf 16644595832) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 64325524299813) (lf 117661569302606) (lf 64325524299813) (lf 64325524299813)) (node (lf 123709890977997) (lf 990910671653404760) (lf 123709890977997) (lf 123709890977997)) (lf 8658067553)) (node (node (lf 1761431) (lf 810733698323644444) (lf 1761431) (lf 1761431)) (node (lf 35738222026805) (lf 105012488036360) (lf 35738222026805) (lf 35738222026805)) (node (lf 7986798631) (lf 9002812825677532119052) (lf 7986798631) (lf 7986798631)) (lf 3227955)) (node (node (lf 1826977) (lf 864793387331960872) (lf 1826977) (lf 1826977)) (node (lf 12175328519692063694914) (lf 107764957872164) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16443662515) (lf 7453286337776762372134) (lf 16443662515) (lf 16443662515)) (lf 3309923))) (node (node (node (lf 13221568645) (lf 819754099167117364) (lf 13221568645) (lf 13221568645)) (node (lf 11142328850567594852366) (lf 963882482657837110) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804116164807) (lf 120952655151164) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298289549712696230074) (lf 1098989367538040892) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5301985295) (lf 1117015863829921888) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 138552827412566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794719) (lf 828737101985251336) (lf 794719) (lf 794719)) (lf 17248952513)) (node (node (lf 14563942537) (lf 9150404801462079504412) (lf 14563942537) (lf 14563942537)) (node (lf 516151) (lf 105012487749640) (lf 516151) (lf 516151)) (node (lf 16108011748) (lf 1098969576328445988) (lf 16108011748) (lf 16108011748)) (lf 3408193)) (node (node (lf 6509830161) (lf 136353133035560) (lf 6509830161) (lf 6509830161)) (node (lf 121509793849541) (lf 7248535588) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104933028083) (lf 7969876236634862157862) (lf 139104933028083) (lf 139104933028083)) (lf 3252619))) (node (node (node (lf 13356032135) (lf 864793393975787578) (lf 13356032135) (lf 13356032135)) (node (lf 1974417) (lf 981886979388637242) (lf 1974417) (lf 1974417)) (node (lf 16711950553) (lf 107759388057668) (lf 16711950553) (lf 16711950553)) (node (lf 140754468946164) (lf 9002983993249698086980) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10805715085) (lf 8855247882485865283600) (lf 10805715085) (lf 10805715085)) (node (lf 66524816023607) (lf 117661435084884) (lf 66524816023607) (lf 66524816023607)) (node (lf 1153045214564909216) (lf 9002812823478508863496) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3244301)) (node (node (lf 8043618171440365453450) (lf 119857237147676) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 1098953083654496264) (lf 1597507) (lf 1597507)) (node (lf 1126030764498567338) (lf 1098979471933243428) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3195211)) (node (node (lf 1400995) (lf 819754093865517108) (lf 1400995) (lf 1400995)) (node (lf 1071978770998051014) (lf 105014501408806) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986798679) (lf 7231952437086679138354) (lf 7986798679) (lf 7986798679)) (lf 3473791))) (node (node (node (lf 5033517067) (lf 981890282822516800) (lf 5033517067) (lf 5033517067)) (node (lf 102816485367955) (lf 1135019269169315904) (lf 102816485367955) (lf 102816485367955)) (node (lf 8191345281055680184474) (lf 1004421477716131914) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105591)) (node (node (lf 14161240211) (lf 123154966773776) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487979) (lf 1117005965339295822) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990851) (lf 74774038937608) (lf 1990851) (lf 1990851)) (lf 3178789)) (node (node (lf 990879889489084556) (lf 9298140883638609985564) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 112163408068740) (lf 1004421473555382284) (lf 112163408068740) (lf 112163408068740)) (node (lf 16040943823) (lf 990910671452045348) (lf 16040943823) (lf 16040943823)) (lf 3359067)) (node (node (lf 819750800901554310) (lf 131953475846196) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 63227757748243) (lf 122607492366386) (lf 63227757748243) (lf 63227757748243)) (node (lf 113643749955258445950812216) (lf 1098976173398786098) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 13087408144))))) (node (node (node (node (node (lf 286725) (lf 819744752848519196) (lf 286725) (lf 286725)) (node (lf 31338833174565) (lf 1135019268364009524) (lf 31338833174565) (lf 31338833174565)) (node (lf 102158438020456222074355730) (lf 1099000916571226162) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905775554777) (lf 990893079265771576) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 13624254603) (lf 1671331) (lf 13624254603) (lf 13624254603)) (node (lf 8929061901273685835922) (lf 8043744292016778559552) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555817045) (lf 1099000918181838922) (lf 53332555817045) (lf 53332555817045)) (lf 2056431)) (node (node (lf 1482909) (lf 112159850397712) (lf 1482909) (lf 1482909)) (node (lf 67623924883483) (lf 9298167932724164952142) (lf 67623924883483) (lf 67623924883483)) (node (lf 7852630117) (lf 7969939270536971042824) (lf 7852630117) (lf 7852630117)) (lf 3326245)) (node (node (lf 221207) (lf 837768490630152232) (lf 221207) (lf 221207)) (node (lf 12027736546106338197510) (lf 1099000914021089292) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211053) (lf 6567806593440074252326) (lf 7584211053) (lf 7584211053)) (lf 3277149))) (node (node (node (lf 1335443) (lf 102265520603176) (lf 1335443) (lf 1335443)) (node (lf 15772115115) (lf 918839889314185270) (lf 15772115115) (lf 15772115115)) (node (lf 64327403610181) (lf 1098983324787834936) (lf 64327403610181) (lf 64327403610181)) (node (lf 8255332411) (lf 9002983986652628320312) (lf 8255332411) (lf 8255332411))) (node (node (lf 9731940485) (lf 119860459233370) (lf 9731940485) (lf 9731940485)) (node (lf 16443187381) (lf 138552290541646) (lf 16443187381) (lf 16443187381)) (node (lf 139103053766813) (lf 1098997064119607384) (lf 139103053766813) (lf 139103053766813)) (lf 8657969249)) (node (node (lf 14429905047) (lf 783712102706954268) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860061) (lf 122610311200831) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892551) (lf 1098955282677465100) (lf 1892551) (lf 1892551)) (lf 3359031)) (node (node (lf 1237135) (lf 112163071459368) (lf 1237135) (lf 1237135)) (node (lf 129206509478091) (lf 122609103093796) (lf 129206509478091) (lf 129206509478091)) (node (lf 16309182643) (lf 828753594928267302) (lf 16309182643) (lf 16309182643)) (lf 3178861))) (node (node (node (lf 2617319431) (lf 1008905283517022260) (lf 2617319431) (lf 2617319431)) (node (lf 11745419407) (lf 105565599039546) (lf 11745419407) (lf 11745419407)) (node (lf 9076798001593970114710) (lf 1004411581708681284) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 1098997064119550012) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892706443) (lf 6862891436130552741904) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669479) (lf 131956428636256) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827035) (lf 1098953083654012936) (lf 1827035) (lf 1827035)) (lf 3227907)) (node (node (lf 3959644179) (lf 9150422815860589019164) (lf 3959644179) (lf 3959644179)) (node (lf 1564847) (lf 909801897895477256) (lf 1564847) (lf 1564847)) (node (lf 7449976939) (lf 97860561813540) (lf 7449976939) (lf 7449976939)) (lf 3178821)) (node (node (lf 1319057) (lf 6863008546213539004462) (lf 1319057) (lf 1319057)) (node (lf 990904631520952460) (lf 860285396503117862) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104664461493) (lf 990883184735125542) (lf 139104664461493) (lf 139104664461493)) (lf 3539321))) (node (node (node (lf 1188959098322862084) (lf 102265520816186) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 30240126951443) (lf 13691781184) (lf 30240126951443) (lf 30240126951443)) (node (lf 104576584825608357357961242) (lf 1004418178912763974) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056891) (lf 9003002015344788996178) (lf 1056891) (lf 1056891))) (node (node (lf 3422773267) (lf 105562780467216) (lf 3422773267) (lf 3422773267)) (node (lf 66524816023593) (lf 1080981572004216918) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892581) (lf 7748461248061741924360) (lf 1892581) (lf 1892581)) (lf 3424531)) (node (node (lf 10478164998020239958042) (lf 112160655704092) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1614019) (lf 1004393985764278284) (lf 1614019) (lf 1614019)) (node (lf 1639378441399517284) (lf 7248248868) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3244369)) (node (node (lf 10773348927599102173218) (lf 9297996781644673400884) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 7584096335) (lf 860288695306485802) (lf 7584096335) (lf 7584096335)) (node (lf 16712130775) (lf 909824986230259762) (lf 16712130775) (lf 16712130775)) (lf 1597475)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087506460) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333096278779019272) (lf 1008905279020630068) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 981902380672499858) (lf 882806688410271800) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17249018101) (lf 7748515317645549535288) (lf 17249018101) (lf 17249018101))) (node (node (lf 13624369291) (lf 1597524) (lf 13624369291) (lf 13624369291)) (node (lf 64325255864371) (lf 14362968150) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133398294557) (lf 1004423677276291154) (lf 51133398294557) (lf 51133398294557)) (lf 2023647)) (node (node (lf 3691175955) (lf 963849490866536464) (lf 3691175955) (lf 3691175955)) (node (lf 138001260109995) (lf 1135026961187029076) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564517) (lf 990866692060708872) (lf 7852564517) (lf 7852564517)) (lf 3309867)) (node (node (lf 778263) (lf 1008905279020367912) (lf 778263) (lf 778263)) (node (lf 1035945575865442498) (lf 122606955348004) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990771) (lf 7453250308979743342630) (lf 1990771) (lf 1990771)) (lf 3408225))) (node (node (node (lf 2483101701) (lf 119857706909736) (lf 2483101701) (lf 2483101701)) (node (lf 1400973) (lf 113261912113206) (lf 1400973) (lf 1400973)) (node (lf 48934106587207) (lf 107758515421244) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599003) (lf 945863679390810172) (lf 16980599003) (lf 16980599003))) (node (node (lf 13758472325) (lf 119857706909780) (lf 13758472325) (lf 13758472325)) (node (lf 31339772698647) (lf 16107044948) (lf 31339772698647) (lf 31339772698647)) (node (lf 139103053652125) (lf 1098999268176199772) (lf 139103053652125) (lf 139103053652125)) (lf 17249050865)) (node (node (lf 14563860617) (lf 98966515908636) (lf 14563860617) (lf 14563860617)) (node (lf 68723570810909) (lf 74773166325768) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577781959) (lf 828753594659684388) (lf 16577781959) (lf 16577781959)) (lf 3359035)) (node (node (lf 1826959) (lf 688168) (lf 1826959) (lf 1826959)) (node (lf 129207314800843) (lf 118760074313764) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727597867061) (lf 828753598149492774) (lf 68727597867061) (lf 68727597867061)) (lf 3285391))) (node (node (node (lf 10134560903) (lf 864791194952532022) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959233624260750) (lf 9298023806540972556346) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526963769431) (lf 945863680263340100) (lf 66526963769431) (lf 66526963769431)) (node (lf 114852675792889672658288700) (lf 7969903274725300846660) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7600842263877932630150) (lf 8264843985735028801552) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651826838) (lf 138554572243056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106390194929471084095537184) (lf 747672312182259720) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3318163)) (node (node (lf 12550643867) (lf 8043645193033766928412) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705601592) (lf 972882532000006152) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8255266859) (lf 101159096746020) (lf 8255266859) (lf 8255266859)) (lf 3293509)) (node (node (lf 15101075617) (lf 113261375242286) (lf 15101075617) (lf 15101075617)) (node (lf 1695823) (lf 122606687060006) (lf 1695823) (lf 1695823)) (node (lf 1117027414004498612) (lf 7453313361573549899818) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3391869))) (node (node (node (lf 9731907717) (lf 1135009371618508858) (lf 9731907717) (lf 9731907717)) (node (lf 92484965266054652776169490) (lf 119859653066816) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 121510733439131) (lf 108858899685446) (lf 121510733439131) (lf 121510733439131)) (lf 1007735)) (node (node (lf 1237139) (lf 9150449830861283524624) (lf 1237139) (lf 1237139)) (node (lf 136902151184567) (lf 1135026966556016730) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876131) (lf 9002839845076273135624) (lf 1876131) (lf 1876131)) (lf 3440925)) (node (node (lf 10537361549) (lf 1135019266753396764) (lf 10537361549) (lf 10537361549)) (node (lf 1613893) (lf 882810539720867852) (lf 1613893) (lf 1613893)) (node (lf 7584210991) (lf 990899676335603748) (lf 7584210991) (lf 7584210991)) (lf 3277139)) (node (node (lf 1368103) (lf 9298023803242437673012) (lf 1368103) (lf 1368103)) (node (lf 184725470445646) (lf 972882534281707562) (lf 184725470445646) (lf 184725470445646)) (node (lf 16577781975) (lf 1098976173398392882) (lf 16577781975) (lf 16577781975)) (lf 878287698908119056)))) (node (node (node (node (lf 1335429) (lf 963859940924637212) (lf 1335429) (lf 1335429)) (node (lf 10994520702000933650442) (lf 8855446060660679245876) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51133264076883) (lf 945860937456959544) (lf 51133264076883) (lf 51133264076883)) (node (lf 136905641107641) (lf 7969885253729721565240) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 9887580933094851559428) (lf 15033983072) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33538930286629) (lf 16644669560) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725987057693) (lf 1098993765584724050) (lf 68725987057693) (lf 68725987057693)) (lf 9445859000902036996286)) (node (node (lf 1237139) (lf 8265105194513416765456) (lf 1237139) (lf 1237139)) (node (lf 1126004372998078618) (lf 9150566962934502342742) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443547845) (lf 6789149493632830849036) (lf 16443547845) (lf 16443547845)) (lf 3506479)) (node (node (lf 1319063) (lf 12214255656) (lf 1319063) (lf 1319063)) (node (lf 8486466157489704943750) (lf 122607894986788) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577896691) (lf 9002776811174164250662) (lf 16577896691) (lf 16577896691)) (lf 3539297))) (node (node (node (lf 4630814725) (lf 138549404860456) (lf 4630814725) (lf 4630814725)) (node (lf 61026049810471) (lf 131953610063926) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311441748167) (lf 122609640030268) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846250203) (lf 1098986069003108412) (lf 16846250203) (lf 16846250203))) (node (node (lf 3154255887) (lf 1135024764781297750) (lf 3154255887) (lf 3154255887)) (node (lf 65424633258007) (lf 123159664394326) (lf 65424633258007) (lf 65424633258007)) (node (lf 1135028616763637916) (lf 6789032397843495747592) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 17249018081)) (node (node (lf 1515657) (lf 100066027552796) (lf 1515657) (lf 1515657)) (node (lf 1564735) (lf 860288693024784392) (lf 1564735) (lf 1564735)) (node (lf 16712081637) (lf 972868784883023908) (lf 16712081637) (lf 16712081637)) (lf 3277117)) (node (node (lf 4362346525) (lf 16107044904) (lf 4362346525) (lf 4362346525)) (node (lf 8634004080183119200394) (lf 120952655151140) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 112434676557187077582389300) (lf 990883183661121574) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3277173))) (node (node (node (lf 13355835527) (lf 1008906383028650038) (lf 13355835527) (lf 13355835527)) (node (lf 16174669969) (lf 136351925076026) (lf 16174669969) (lf 16174669969)) (node (lf 136904298930391) (lf 990899676537126980) (lf 136904298930391) (lf 136904298930391)) (node (lf 139105067245789) (lf 9002956971651933814852) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 9731956877) (lf 98965710602256) (lf 9731956877) (lf 9731956877)) (node (lf 31339772813353) (lf 1080977173957705806) (lf 31339772813353) (lf 31339772813353)) (node (lf 1013431976714764448) (lf 6789203534629336137736) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326217)) (node (node (lf 12550627467) (lf 113260167282716) (lf 12550627467) (lf 12550627467)) (node (lf 12953526433) (lf 105012488142856) (lf 12953526433) (lf 12953526433)) (node (lf 16846250187) (lf 945857082320945188) (lf 16846250187) (lf 16846250187)) (lf 3227975)) (node (node (lf 352291) (lf 6863008549512073887796) (lf 352291) (lf 352291)) (node (lf 113813078204559) (lf 972882534013272102) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147479) (lf 1098971775351881770) (lf 8121147479) (lf 8121147479)) (lf 3359103))) (node (node (node (lf 2885787659) (lf 927847087293972544) (lf 2885787659) (lf 2885787659)) (node (lf 102816619602099) (lf 138551351017536) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003407855819) (lf 1004418179181199434) (lf 138003407855819) (lf 138003407855819)) (lf 909407)) (node (node (lf 12013723795) (lf 9664364560) (lf 12013723795) (lf 12013723795)) (node (lf 16711688377) (lf 963883575726997582) (lf 16711688377) (lf 16711688377)) (node (lf 1892515) (lf 945830694041911304) (lf 1892515) (lf 1892515)) (lf 3359007)) (node (node (lf 14832378013) (lf 1134992876326518812) (lf 14832378013) (lf 14832378013)) (node (lf 11953940565910645915652) (lf 945832893937762316) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194343) (lf 972888576092618788) (lf 16175194343) (lf 16175194343)) (lf 3424599)) (node (node (lf 56628540203047) (lf 117659824472116) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728595) (lf 860288695843356722) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 9002902918560800620594) (lf 2039929) (lf 2039929)) (lf 837759150552727568)))) (node (node (node (node (lf 1335431) (lf 1080953531236483100) (lf 1335431) (lf 1335431)) (node (lf 12550791339) (lf 837769591886659638) (lf 12550791339) (lf 12550791339)) (node (lf 64327672045651) (lf 1004421476508172344) (lf 64327672045651) (lf 64327672045651)) (node (lf 9445854497302812229816) (lf 945857084065988664) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1206980094371930116) (lf 16912769148) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 11363716799950966136882) (lf 119860592590926) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 139103322218715) (lf 1004423677678944344) (lf 139103322218715) (lf 139103322218715)) (lf 8658067521)) (node (node (lf 12282159251) (lf 10469310492) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026781) (lf 14965792804) (lf 35738222026781) (lf 35738222026781)) (node (lf 6912794663) (lf 7231952416195958210572) (lf 6912794663) (lf 6912794663)) (lf 3277107)) (node (node (lf 1269911) (lf 12482723880) (lf 1269911) (lf 1269911)) (node (lf 12175256455500754599946) (lf 107758515421220) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577880275) (lf 7969795171841569341478) (lf 16577880275) (lf 16577880275)) (lf 3342691))) (node (node (node (lf 1155205) (lf 837768497676632116) (lf 1155205) (lf 1155205)) (node (lf 11142328850567594819598) (lf 1117004869988712502) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798002144061571270) (lf 122610311200828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 972892974139195452) (lf 2072701) (lf 2072701))) (node (node (lf 9731956875) (lf 1135030262339436640) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 123159932829786) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778331) (lf 74770817515528) (lf 778331) (lf 778331)) (lf 17248821441)) (node (node (lf 972878685320429704) (lf 7084387479601361141788) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 516143) (lf 122604673794056) (lf 516143) (lf 516143)) (node (lf 16644882660) (lf 828755793682972708) (lf 16644882660) (lf 16644882660)) (lf 3440961)) (node (node (lf 6510092321) (lf 138552156323880) (lf 6510092321) (lf 6510092321)) (node (lf 112713566560397) (lf 14966161444) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905641320629) (lf 882796793678037030) (lf 136905641320629) (lf 136905641320629)) (lf 3375481))) (node (node (node (lf 7305658333200028598407) (lf 12483584058) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16174817425) (lf 1135009369000935482) (lf 16174817425) (lf 16174817425)) (node (lf 136354476007638) (lf 1098986074036666436) (lf 136354476007638) (lf 136354476007638)) (node (lf 1153060609606975708) (lf 9003002007648207601732) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 720655664502898824) (lf 100065222246416) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279136297) (lf 119860458373204) (lf 66524279136297) (lf 66524279136297)) (node (lf 876645) (lf 828737102253850632) (lf 876645) (lf 876645)) (lf 3293453)) (node (node (lf 1286173) (lf 123155772080156) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 1099000913752653832) (lf 565315) (lf 565315)) (node (lf 68727060930667) (lf 107756703416356) (lf 68727060930667) (lf 68727060930667)) (lf 3244363)) (node (node (lf 1466531) (lf 9297978767246163886132) (lf 1466531) (lf 1466531)) (node (lf 999912930287337614) (lf 122606687453222) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986798647) (lf 7969822200036403380274) (lf 7986798647) (lf 7986798647)) (lf 3506559))) (node (node (node (lf 80396297311661228071944203) (lf 1008911880586788928) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 6863008549520194945170) (lf 981890277923520576) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9224371956933029675162) (lf 1004423676739420234) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105583)) (node (node (lf 14161436819) (lf 131951059927056) (lf 14161436819) (lf 14161436819)) (node (lf 33539064422427) (lf 8265105228598277226574) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990819) (lf 1098953083654209544) (lf 1990819) (lf 1990819)) (lf 3195173)) (node (node (lf 270363) (lf 9298167905236374257692) (lf 270363) (lf 270363)) (node (lf 125357547602052) (lf 990868890211549196) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911055) (lf 1098997064119549988) (lf 16040911055) (lf 16040911055)) (lf 3391835)) (node (node (lf 1035927981531652258) (lf 136351522422836) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 63228026183699) (lf 882810542271004722) (lf 63228026183699) (lf 63228026183699)) (node (lf 13872496543863466033208) (lf 882806686598266936) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 112161125957648))))) (node (node (node (node (node (lf 548869) (lf 837759151358033948) (lf 548869) (lf 548869)) (node (lf 22542605918217) (lf 8265069185507607035956) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605361377491) (lf 105015708975160) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775554745) (lf 101162318004280) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11476787339) (lf 1671363) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 9298167925027583557696) (lf 1482805) (lf 1482805)) (node (lf 68725987057755) (lf 972892981051457618) (lf 68725987057755) (lf 68725987057755)) (lf 2056415)) (node (node (lf 1482885) (lf 1008918476381487120) (lf 1482885) (lf 1482885)) (node (lf 94905178124558541550665754) (lf 981902372551442516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693637) (lf 8117513223126915891208) (lf 7315693637) (lf 7315693637)) (lf 3424553)) (node (node (lf 221199) (lf 864790088797028392) (lf 221199) (lf 221199)) (node (lf 12027736550504384708614) (lf 105014500835364) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8657969261) (lf 6789167522324991524902) (lf 8657969261) (lf 8657969261)) (lf 3293533))) (node (node (node (lf 1597587) (lf 105564055535656) (lf 1597587) (lf 1597587)) (node (lf 15771984011) (lf 864791189650931766) (lf 15771984011) (lf 15771984011)) (node (lf 64327672045637) (lf 1098979471933562936) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255135803) (lf 990893080339775544) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537279629) (lf 123158993854560) (lf 10537279629) (lf 10537279629)) (node (lf 134152768102578) (lf 14362001492) (lf 134152768102578) (lf 134152768102578)) (node (lf 139103322218701) (lf 1099000919121363032) (lf 139103322218701) (lf 139103322218701)) (lf 8657969217)) (node (node (lf 1237129) (lf 6715425576528734748700) (lf 1237129) (lf 1237129)) (node (lf 35738221977629) (lf 120959097626716) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892519) (lf 7969876222341210996748) (lf 1892519) (lf 1892519)) (lf 3424567)) (node (node (lf 1564823) (lf 1116998268757737512) (lf 1564823) (lf 1564823)) (node (lf 113813212455051) (lf 115461539381284) (lf 113813212455051) (lf 113813212455051)) (node (lf 2007157) (lf 7231952430489609371686) (lf 2007157) (lf 2007157)) (lf 3244397))) (node (node (node (lf 4764803079) (lf 1080962877555081268) (lf 4764803079) (lf 4764803079)) (node (lf 16040452263) (lf 918839889582620730) (lf 16040452263) (lf 16040452263)) (node (lf 1777753) (lf 909834889686761540) (lf 1777753) (lf 1777753)) (node (lf 68727329366077) (lf 1098999263142838332) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11745222791) (lf 7084252365015470014480) (lf 11745222791) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 136354475212896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827031) (lf 6789149491433807593480) (lf 1827031) (lf 1827031)) (lf 3252619)) (node (node (lf 6107389979) (lf 9297996768450533867548) (lf 6107389979) (lf 6107389979)) (node (lf 1581121) (lf 945860934235734024) (lf 1581121) (lf 1581121)) (node (lf 8255283307) (lf 882803388063301668) (lf 8255283307) (lf 8255283307)) (lf 3195205)) (node (node (lf 1581217) (lf 837765193840148526) (lf 1581217) (lf 1581217)) (node (lf 112713499443340) (lf 801731999512805414) (lf 112713499443340) (lf 112713499443340)) (node (lf 1135043461982863588) (lf 9003001991155533185062) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3187075))) (node (node (node (lf 9740061023700435124228) (lf 981886984287633466) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 32439150206995) (lf 113262583201856) (lf 32439150206995) (lf 32439150206995)) (node (lf 104576584825608357357895706) (lf 1004421477447696454) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056887) (lf 9003002018643323879512) (lf 1056887) (lf 1056887))) (node (node (lf 5570256915) (lf 918839886764048400) (lf 5570256915) (lf 5570256915)) (node (lf 12416639157) (lf 1117010369023246422) (lf 12416639157) (lf 12416639157)) (node (lf 1925349) (lf 7969822176946659196936) (lf 1925349) (lf 1925349)) (lf 3490067)) (node (node (lf 85837127663781805736280076) (lf 963882480913006620) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 860285394758287372) (lf 1630403) (lf 1630403)) (node (lf 1639378441600868452) (lf 134148203708452) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3293521)) (node (node (lf 10773348921001831055364) (lf 105565196386356) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6510206993) (lf 882810541734133802) (lf 6510206993) (lf 6510206993)) (node (lf 16712130743) (lf 972875381952970802) (lf 16712130743) (lf 16712130743)) (lf 13691543619)))) (node (node (node (node (lf 1106053) (lf 112161126055964) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 1135006070466052148) (lf 1400875) (lf 1400875)) (node (lf 1089988771729391762) (lf 1004410481391730744) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303956283577) (lf 7969876246530466807864) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13624500363) (lf 14362894422) (lf 13624500363) (lf 13624500363)) (node (lf 33538661834789) (lf 14631403610) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725718605853) (lf 115455969452114) (lf 68725718605853) (lf 68725718605853)) (lf 2023615)) (node (node (lf 5838659603) (lf 1008885487811330064) (lf 5838659603) (lf 5838659603)) (node (lf 138001260109979) (lf 1135030259721961556) (lf 138001260109979) (lf 138001260109979)) (node (lf 6778560549) (lf 9003001974662858768392) (lf 6778560549) (lf 6778560549)) (lf 3359023)) (node (node (lf 778255) (lf 1135006070465789992) (lf 778255) (lf 778255)) (node (lf 963883583311200390) (lf 105015306240036) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852679251) (lf 7748398214159633039398) (lf 7852679251) (lf 7852679251)) (lf 3440993))) (node (node (node (lf 4630585349) (lf 123156241842216) (lf 4630585349) (lf 4630585349)) (node (lf 1392780) (lf 12214501430) (lf 1392780) (lf 1392780)) (node (lf 103367511432038939215151174) (lf 122608700391484) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980598971) (lf 972885277557686332) (lf 16980598971) (lf 16980598971))) (node (node (lf 13758603405) (lf 123156241842260) (lf 13758603405) (lf 13758603405)) (node (lf 65424767508519) (lf 16643981396) (lf 65424767508519) (lf 65424767508519)) (node (lf 1135030266232520908) (lf 1099000919389798492) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 17249050849)) (node (node (lf 1319049) (lf 810733700471226396) (lf 1319049) (lf 1319049)) (node (lf 11658630518499585720348) (lf 122604673597448) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16577781927) (lf 91263491948580) (lf 16577781927) (lf 16577781927)) (lf 3391803)) (node (node (lf 8191210140627507527822) (lf 14362001448) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416439435) (lf 118753631862820) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528305913909) (lf 9002839861568947552294) (lf 66528305913909) (lf 66528305913909)) (lf 3482023))) (node (node (node (lf 11208302727) (lf 13087719478) (lf 11208302727) (lf 11208302727)) (node (lf 1581231) (lf 13691732026) (lf 1581231) (lf 1581231)) (node (lf 66526963769429) (lf 1004418178778546244) (lf 66526963769429) (lf 66526963769429)) (node (lf 114852675792889672121417788) (lf 909834884116725828) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1187857) (lf 9150287701274697891856) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 138555109113976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345474265) (lf 9002758780282980319240) (lf 141302345474265) (lf 141302345474265)) (lf 3326211)) (node (node (lf 14698127515) (lf 8265006121918684200988) (lf 14698127515) (lf 14698127515)) (node (lf 96718788228421268288241696) (lf 1004421473286946824) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7181262891) (lf 882806686598234148) (lf 7181262891) (lf 7181262891)) (lf 3342661)) (node (node (lf 1335331) (lf 11677630510) (lf 1335331) (lf 1335331)) (node (lf 5302214727) (lf 882810541465698342) (lf 5302214727) (lf 5302214727)) (node (lf 1135041812513980596) (lf 7969822195638356869162) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 3416479))) (node (node (node (lf 79174032212100) (lf 12886237248) (lf 79174032212100) (lf 79174032212100)) (node (lf 92487031319406406334308386) (lf 123158187999296) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 138003542139083) (lf 122608834936902) (lf 138003542139083) (lf 138003542139083)) (lf 1007711)) (node (node (lf 1269907) (lf 9298023783451228373008) (lf 1269907) (lf 1269907)) (node (lf 16711622839) (lf 1080987069562355808) (lf 16711622839) (lf 16711622839)) (node (lf 1925351) (lf 882780298319200264) (lf 1925351) (lf 1925351)) (lf 3473693)) (node (node (lf 14832345243) (lf 963856087936303132) (lf 14832345243) (lf 14832345243)) (node (lf 1459221260487139394) (lf 882782499154460684) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7449927727) (lf 107759387836452) (lf 7449927727) (lf 7449927727)) (lf 3424597)) (node (node (lf 30239724216359) (lf 13691682868) (lf 30239724216359) (lf 30239724216359)) (node (lf 184724396556304) (lf 1004423674591936554) (lf 184724396556304) (lf 184724396556304)) (node (lf 16577781943) (lf 7969876243231931924530) (lf 16577781943) (lf 16577781943)) (lf 89619861667856)))) (node (node (node (node (lf 1597573) (lf 981874339434151964) (lf 1597573) (lf 1597573)) (node (lf 10994736881380318601250) (lf 9298167918430513791028) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 48933972369477) (lf 945857083193573432) (lf 48933972369477) (lf 48933972369477)) (node (lf 17249018073) (lf 7969903268128231079992) (lf 17249018073) (lf 17249018073))) (node (node (lf 1206973497100812292) (lf 16107462768) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 64325524332597) (lf 16913105020) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725718556701) (lf 1099000918718709842) (lf 68725718556701) (lf 68725718556701)) (lf 8658067577)) (node (node (lf 1237127) (lf 9150548910053085855760) (lf 1237127) (lf 1237127)) (node (lf 1126004372998013082) (lf 9298140915524447191126) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892455) (lf 747674507984289804) (lf 1892455) (lf 1892455)) (lf 3522863)) (node (node (lf 1319055) (lf 112162400288808) (lf 1319055) (lf 1319055)) (node (lf 1663051) (lf 12818284580) (lf 1663051) (lf 1663051)) (node (lf 16846332147) (lf 801731997163995174) (lf 16846332147) (lf 16846332147)) (lf 3162467))) (node (node (node (lf 9463472261) (lf 11678277678) (lf 9463472261) (lf 9463472261)) (node (lf 11142112669538808283150) (lf 136351656640566) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119311441748119) (lf 118760074313788) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846250171) (lf 972888576092618812) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301739535) (lf 1008926174237950042) (lf 5301739535) (lf 5301739535)) (node (lf 93694038668630720082395158) (lf 131955757547606) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1135030266232406172) (lf 630578718649188360) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 17249018049)) (node (node (lf 1777801) (lf 918834390011133980) (lf 1777801) (lf 1777801)) (node (lf 532543) (lf 1004403881100640264) (lf 532543) (lf 532543)) (node (lf 136355549855972) (lf 990883183660941348) (lf 136355549855972) (lf 136355549855972)) (lf 3350935)) (node (node (lf 6509830173) (lf 16643981352) (lf 6509830173) (lf 6509830173)) (node (lf 8634058123378647646346) (lf 122610311200804) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 112434528969722038816768052) (lf 91266713354278) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3309941))) (node (node (node (lf 11208417415) (lf 1080963977066709046) (lf 11208417415) (lf 11208417415)) (node (lf 1581201) (lf 138550948364346) (lf 1581201) (lf 1581201)) (node (lf 15101272279) (lf 1004423676336767044) (lf 15101272279) (lf 15101272279)) (node (lf 141304224719069) (lf 8117540277710028996676) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 9731956873) (lf 7600869285471334072336) (lf 9731956873) (lf 9731956873)) (node (lf 66524279136309) (lf 1117005970976735310) (lf 66524279136309) (lf 66524279136309)) (node (lf 9445746397716005191840) (lf 801715504489578504) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3440907)) (node (node (lf 14698111115) (lf 10469670940) (lf 14698111115) (lf 14698111115)) (node (lf 17248559289) (lf 74774039224328) (lf 17248559289) (lf 17248559289)) (node (lf 16846250155) (lf 972878680487821348) (lf 16846250155) (lf 16846250155)) (lf 3293511)) (node (node (lf 417827) (lf 7084369478396991160372) (lf 417827) (lf 417827)) (node (lf 131405532717199) (lf 1004421475300212774) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147447) (lf 7969876238833885413418) (lf 8121147447) (lf 8121147447)) (lf 3383707))) (node (node (node (lf 5033271307) (lf 105564055699520) (lf 5033271307) (lf 5033271307)) (node (lf 100617462112403) (lf 963882483328925760) (lf 100617462112403) (lf 100617462112403)) (node (lf 120410684874907) (lf 972888583004946506) (lf 120410684874907) (lf 120410684874907)) (lf 115457138689183988937637950)) (node (node (lf 14161207443) (lf 117657408552976) (lf 14161207443) (lf 14161207443)) (node (lf 1116998273120780468) (lf 1008919572671791182) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990891) (lf 972852292208787464) (lf 1990891) (lf 1990891)) (lf 3440927)) (node (node (lf 121506840682637) (lf 8043744272225569259548) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953940565910645915652) (lf 1004418175020449804) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194319) (lf 972892974139195428) (lf 16175194319) (lf 16175194319)) (lf 3211609)) (node (node (lf 56628003266567) (lf 119858847760436) (lf 56628003266567) (lf 56628003266567)) (node (lf 50033618231379) (lf 1004403883919212594) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528305946681) (lf 9002920932959310135346) (lf 66528305946681) (lf 66528305946681)) (lf 864780748316999696)))) (node (node (node (node (lf 1597575) (lf 1116982328255512604) (lf 1597575) (lf 1597575)) (node (lf 11745452171) (lf 9150422830154240180278) (lf 11745452171) (lf 11745452171)) (node (lf 64327135158341) (lf 990896933730746424) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056315) (lf 9002956965054864048184) (lf 2056315) (lf 2056315))) (node (node (lf 9731940491) (lf 16913031292) (lf 9731940491) (lf 9731940491)) (node (lf 12416622771) (lf 123159127523406) (lf 12416622771) (lf 12416622771)) (node (lf 123709890977949) (lf 118760074477656) (lf 123709890977949) (lf 123709890977949)) (lf 8658034801)) (node (node (lf 14429642899) (lf 112160655343644) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311931) (lf 12818571300) (lf 68723839311931) (lf 68723839311931)) (node (lf 13208400242012120989734) (lf 7969822179145682452492) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3309875)) (node (node (lf 1269903) (lf 112162668757032) (lf 1269903) (lf 1269903)) (node (lf 12175328513094792527882) (lf 122608700391460) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880243) (lf 8117369124431514189862) (lf 16577880243) (lf 16577880243)) (lf 3424615))) (node (node (node (lf 13221601413) (lf 864790095440904244) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 963870381587464246) (lf 11745452199) (lf 11745452199)) (node (lf 8191327264458147414166) (lf 7248535612) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727732084845) (lf 1098993765584617532) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 9731956871) (lf 1117024659922944112) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957927) (lf 131956025983066) (lf 101717107957927) (lf 101717107957927)) (node (lf 778327) (lf 972852292208590856) (lf 778327) (lf 778327)) (lf 3162371)) (node (node (lf 1269787) (lf 102265050841116) (lf 1269787) (lf 1269787)) (node (lf 1581247) (lf 882810539452432392) (lf 1581247) (lf 1581247)) (node (lf 16644964582) (lf 93462515236900) (lf 16644964582) (lf 16644964582)) (lf 3506497)) (node (node (lf 1319069) (lf 1008923970718318632) (lf 1319069) (lf 1319069)) (node (lf 121509793849485) (lf 134153237332004) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104933028069) (lf 7748542329347709157414) (lf 139104933028069) (lf 139104933028069)) (lf 3424633))) (node (node (node (lf 1122313) (lf 13087752250) (lf 1122313) (lf 1122313)) (node (lf 131954281660560) (lf 8043744288718243676218) (lf 131954281660560) (lf 131954281660560)) (node (lf 1794139) (lf 1098986069003329604) (lf 1794139) (lf 1794139)) (node (lf 140754468946140) (lf 1098986069003436100) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1204243) (lf 7084387473004291375120) (lf 1204243) (lf 1204243)) (node (lf 35737953542185) (lf 123158993305684) (lf 35737953542185) (lf 35737953542185)) (node (lf 942181) (lf 7231952413996934955016) (lf 942181) (lf 942181)) (lf 3326221)) (node (node (lf 33537319477261) (lf 131951865233436) (lf 33537319477261) (lf 33537319477261)) (node (lf 581699) (lf 105012755988492) (lf 581699) (lf 581699)) (node (lf 13429788193594314408036) (lf 111055640952868) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293515)) (node (node (lf 29139809902597) (lf 7084387492795500675124) (lf 29139809902597) (lf 29139809902597)) (node (lf 1071978770998050958) (lf 1098983323579875366) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986667575) (lf 828760195219259442) (lf 7986667575) (lf 7986667575)) (lf 3539327))) (node (node (node (lf 9597722763) (lf 1080969474624847936) (lf 9597722763) (lf 9597722763)) (node (lf 8929061901273753084066) (lf 1008911876090396736) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9224371956933029609626) (lf 111057922941002) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105567)) (node (node (lf 1286291) (lf 136349106503696) (lf 1286291) (lf 1286291)) (node (lf 67624059232299) (lf 9150548944137946316878) (lf 67624059232299) (lf 67624059232299)) (node (lf 1597603) (lf 8117450172732132589576) (lf 1597603) (lf 1597603)) (lf 3227941)) (node (node (lf 270359) (lf 9298275991627431346204) (lf 270359) (lf 270359)) (node (lf 1026932878448541828) (lf 1004423672578670604) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040714415) (lf 120953527566372) (lf 16040714415) (lf 16040714415)) (lf 3440987)) (node (node (lf 1035923583015338118) (lf 138550545711156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102158438020456222141603906) (lf 1004410480989077554) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13872528070710259286072) (lf 891813885987225656) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 1008895936393117712))))))
set_option maxRecDepth 524288 in
private def p23647 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x131423e447b898a11ea23fc4c508fd135626184d489a7130c26944d9898613621cac36707293d161778f689e7f0dac79f44ff89fe3d1274ec4c71d393b060ee8ec09d570d0c75542c383b20b0a742c0411d091c1e3e087069ee7107c6a747278f821c9a7b8c21d06213dbe2db87b786ea1d343db4f6d80a6031c0ff424b8d2a092c0d7439580b614c41ca40c7818e030c014437586ba0dd27b5c4f3003e07fa7b4c3430bce04641654f6789761aa42664e7782aa39da7b2c31d1ec5103e1b5840e9ec7124c7a34f6182ae02f40d74f5f8d4212fc7ae83f70ef61df43eb87cf0f161dcc78a817f08651e560db879502ca1bce3a186f29e8f06f47a34f5d828e189c1fb84649eb718bc18949bf889e112c4df437d80760df27acc4c7098611727abc5270a793d562ba85730a013d4e1a18119058d3d463c787bf8f821efa7a7c4bb036e124c2664f4d8a4e14e27a5c67b0d061962207c5a5081d3d26356865a881f03f42074f4789761aa42668ee306a13d16279801f04013a7e01f8e9e862b0d0418a437f87760dfa7a1c0f3082135a66b4841b082a35aa6b4cd77084235a27a0c04f04013cfe26284c7081514be297852b0d293cf610e831284e3075c1384f3b86d603cc2074f398c5e0c5276bc6ad1dad3cde35883589e6b0dac20746d38f121b4a799c11905993cc60ec852703f93cbe19f81c706b13cb605a823c862f0d0418b4f2b868218bc18b4f29829a05ea727c54b0a9e393a793c42d08a50dc61ae83709e4b075403a821a89b71ae426d4f238a96075403a87a704363c863b686d88d331a643264f1f82361102744c3610a9e3a2478d4f1d80660dda78dc1d500f6086a1bbc50706ed1d363c4874c9e33064c0ce813c9a0f162c2c4869499ff341c687841f19fd3c5e27784f10c7539f62988e7c9e2b113c26641cd867e1af40e683589e2715b419e80b504753c4634e834e8cc702bc05380a10cc6014c0144f0f86ba141c1b94f0d81a2241a3d3c0751d8d1c2628286470ac9001628487a50f4e1f1c3dd87090dfe001475d4f0b8a12152c0ea80751d7e08643b686fa9e133bbc35586949e071af47814f078c16186434a4f0580f6086238cc7c70e313c0e26181cd09b53c060e28eff8182037272fce5f041608246984e5f9b4e081c6a74d6f9ade14342848e5e9adf35bc2828d709dfb03f420942bb86760aea77dc02f06e60194363c6c70e8d3b7e19b8ede9df300bc1b943b3810a0eca481c3eb07ca240a77bc7390e1f1f5c3874ef5833206ac06e4ef38f1a1bae3e786ea9de3046c09e418b8bae062a777c62b0c5214020ffc1d903fd3bb604283b49cfb076473e4eeb8a22184c29c44a58c5a129432f4ee98286119a773c56d03de08f21efc4c901960f7a772c085076d3b8e39f87918f261e42770c33b05b23b7e0de835283170cec0f7856d047a062c15e4edd8232071c175813c9db7189c0a383069db30d0431b8ed78ae61a5276ac4c5068218e434a4ec18b4a03f41404ea789c63b042b243878a3a01241c346fd840e1b460f380670d9b1bf4363c7c90da107ae28185131aae383c0e880350d8e3b540f546c79c061c0c366874d0dfe1b1c3d385131c1e0d746ab80350a22389471185030c8e0ddc2b28ea70a92385a76ac5111d5b355c7568e249da7011c0344ed18c5e1a52767c6ad0cb13b3675786fe9d9718b432c4ea7884e107c7108e1b01e63a9a764c6ff0d8e1b6c763c02b1d8b034404b4ea789d613a420f8ea69d87138c760c7a50f8e1e5a0f2c1d103c93afe0e8803103d53af62a485609d77074475cc29b03d53ade2a585609d6b191c2b14eb386e61594758c7491d5f1eec3d34ea59d4a1c22756c29b1c053aae2f8812505953aa60e881ea9d4f386c23484108eb31d64752c7c70e893a8e00c801100dd3a860978127035d3a7e1e0837e9d3b17c409284409d37180c30686949d33130c26d4e6f8c12185c34a456786d239ba161c5270586015c10045638ace13742b14e97826204a40d74e958a921592737c559011e0ed2076c0ef01da06ba1efc57f07bd0dee1b2837a8cc705b40b980a1035e03b473746618cc219e43314e6f83b202c4014816d02e639ba73dc1dd054639ea746c00700023a32749c4c907bd1d5e3c487569d23160c29d4e8f8f8e1d623a8c36506fd1b0636087509d0b0d94742476d8f8e1c22361c6c30eb5001600280010a9608623a9c11b035d1b26364876c8e3b1b2438e46c38d861d4a746c549073d3a2e1b2837c9d130e7c3afc75f0e193a1e2b287590f8e1e92742c51506fd3a0e07881088ebf1b343af470b8e361eec3854e8181e604222d9c5b308a217fa370c7af0dc10476090811d005139fe08b8115005139f602d8200934f13141d183de86a30cdc1a84999810e090411545d1853e03c414045cb8ba213a42e5499393260b8416982df1331264e4c98a2905aa269a4c9c2d705c6264a487c911121e11344864e7b81e2166c1404e79832a06740bd4e73837e046409e4dd9832e067c0bd41e783a2079a6a1cd431ce6376268ccd191a260a4c6924e739ce6359c1458dec9cef1a0433c8223062d350e6a1829705120a546a54e758d0219e40a683149ce70a3414c8d449bb337646a1ce7305220a6c6a14e739ab60a3c6f04dd99a9a37641498e089ce32a441f588f09cdf015c0d74e6d807a0422735c1bd069d) (q (ReplayFast.packedGroup 6 0x17ea07bc0fb01ee06ba80ac341029a06ba809c14d062d404647f8acb07d22a8a807cafb07ce2442806c57f01960f82805c3eb158d40261438ff91a8508ee77b823a9edb06f47b64f978c4e3e5a803cac7200b23fc1f38aa2a007053479c50018b3617322a0c143091a059229fc53f09ca15027ffc21d062d3ff6310864e8e671ccc0b24ffb815e3ca27fcc0f104f93fde09284429feb046c2214ff386d60da423d4ff187463faa7f7c1130bbe3b827f6c153035d3fae33c867d1fd311fc7f3c19f1d251cce37887329fcb050c2324fe38dbe1d3a7f0c1c31f613f7e11283169fbb00e402680289fb733e46da82071ac50dee01d837a9f0318b47c04fd999f63f5e6db82071ac93f5627384f70b993f4e28885cc9fa3129c26c4fcf838612a47d84fcd85d607327e5c35102ce3f26378873e9eff1abc7bf4fc79f4a0dd279ec6af1e79052e08d8444829305240a580289f8b166479d4f2b829a3caa7e1c67b0d06197a7e0c5651f7f1b7c3d54fbd815e3ca40bd865f029618ac7ddc22b045d3ee62f486948b3f167c34a4fb78066026a7dac62d093a197a7d9c6fb1d513e361958f8c8f2b0c943ca4f13841e3c4a7d8c6b909b13ebe28a8e8a8ea7131c3a94fad8f461cea7cac1031f293eae22b8ef09f53053c7c04fa7807e0dea7d2c7050e9d3e8e08e82cc9f4318e42404f9f814a027c0144795828212543ca4f9d82320b2a7cdc03d01613e6637987d29f2f051c2334f9581fe00a27c9c5271f23013c0ff4f8f8a4e07fa7c6c69d06a13e2e29883929f13067c06e4f87839213527c2c143091e3e0e31084669f030e8c23f4f7f894e3de27becebf1ef73b342b24f79839213627b8c1c3095213627b7c1590c7211fa79ec4ab1e793db635483509de73bcc0b34f618f221c527afc5110a793d760e584d89e7b070c26c4f33809a01ba796c1430c420fdc2324f158ae208f2788c5271e813c16292853c8d931b243a54efb834a04f277cc1c91d313ba61e583c7074612ca026c04b009a06ba373c6cb0dcd3b860c8879a9daf15dc1f04ebb8a163dba3c9c6210f253ae634d849509993ace07e85a505053a26007801b0211198e01e866284970d141254e6b86ba3aca3efc5d51ebd1f761a18f328fb70d7477d418b85ba062a37ec02d0df91f660ec8f6c8faf1a8478a47d586823dc23e7c4c51ec11f3625e8f5c8f9318ac76b47c780f63a221bfc36906fd1f0619e8f2c8f770d1479e47b5866e3c421bbc35d06ed1ebe1ae8ef88f5b153c7824793897a3ba23c4c50d1d751e063548ee084db075c13641e383a2078a1a9c33706a508ee19e823a842f075410b421b83aa086a10cc1d504310af619d82bc847b0cf411e4237867a08da1cfc361073d0ae619d82b8856f0cec15b4239867a08e20f4c1d103d108560ea821484e7075c139426f83ae09ba3a1c3371cd50d3e19b834e869b0cdc1a6434b866e0d2a1b9c35d06e50dbe1ae836e88070d8c201438386be0e0a1c2c35f07090ffe1b183fe880b0d8c202440186c61002233c4bd08cd118e25e84628e831d0c3a0472b8e861caa38bc7430e2d06463c9819081d71e4c07546f18f261bc239bc7930f011b8e3c986e2801b1cdc00647058e6e1c1236fc7370dbd1b5639b86d48d971e2436547878f121e1a3b3c7890ecd1b763c486dc8e271ebc38947978f821e5a367c7c10d9d1dbe3e0876e8e471f0439147758f821dd23d1c7cf0f991df63e7877c8e5f1f3c39747998fae1e6236bc7d70dad1dee3eb877a8ee31f5c3b8472d8fae1cb2392c7d70e491e863d687b48f0b1eb43c247798f5a1de239ac7ad0e691d963dd87648ebb1eec3ae46db8f761b6a3bbc7c90eed1d8e3e487628def1f1c37b46bf8f8e1afa3b5c7c70ed519de3ed86768f3f1f7c33b479d8fb219da3cdc7dd0ced1e663ea86768a3f1e8c28f47978f3e147a37cc7a10a3d138e3cc84e28def1e5c27146f58f3a138a373c79b09c5064637c81908dcb1bdc0c846d78dea0642075c6e701d51b3e37280ea80fb1b5c03e400d8d9e0032365c6cb00191b16362800c8d7f1afc006433983a2141475c430786720c1a184c3390611119625e8464885f12fc2174433897e10ca218c4bf08610e761b0839c87430d841d0439b86c20e6a266c4bb09993d9e0de8f669eb70d047ad437d86ca0df226dc4c309b53cde19f8f369e8307647a04e9f86ca3a7a78fc4c71e3d3ce61a08f389e870dac7a14f7785e23cba76fc6a91dbd3c6e2a78f1a87670da41d94efd8b4a3bf2772c3691dc93afe2848ebe9db70ce476d4eed86d23bb21c3c35f070d3dd62898e8a849b0d1412643e389920f8a23cc4c508f10de61b2837887730da41dc43b186d20ec22e8c1dd0ba10f7626483dc87b713241ed43e189920f82164c34305910b361a182cc859f0d0c167440b86d6102a18cc34106310c4e1a0831286230d04188420183b208020fec1d903f9080e0ec82029333076c4cc427d83ba09f2140c1dd0501104e1b58412881b0dac20641fb83b207ea1c9c3670725111626384448887131c2214441898e1102163c343058d0b2e1a182ca850b0774142427f83ba09fa141c1dd050508ae0ed822a87230d9c1c8438d86ce0e321c7c367071d0ed61b483b4876f0da41db441186d6104221ec4c7087910fe263843e86b30cfc1ac44d78986135a7b4c577134d1206262848088fb) (ReplayFast.packedGroup 6 0x249c1a289c101cb07bc4c24083972e2e4c5c78287054a2efc2858591138a03945c580831772150c3d940e597260a945df89c50b22142c1438b970d120d0434082fb134203944ed85b90f621c64137893702f2197452e4937972e0bec5c98b1f124e0d041a2833f138e29244a08233036a0bcc49b49db86820cfc3248bb302f225041958a4893430bec2c882730e321ec44d049c5884a04e45d649a18b72191c5dc499b877e3b9249dc6a30bf61f143a08352926f249c19a82b103de064439f8341067e266c4d0871b8d460d4a0fbcb5f13b607dc5c7892705520d041a18b97045a2e2c17d8a2109c605e45d9864b177107de0fb8b8f124e0aa4168834106860cfc5cb8937054e1c6c2e08ba7143e28a420d831d176605e449d49378512249c15483410686275417d822d17151c6e5c782a70b8224da0fbcb8f143a17d401e8b8f124e0aa416881f7177e107c2138ba7176603cc0bc82a7021107de5dc8937174e164c0748417083609c45d68bb30e3e1c6c38e81790da63abc0fb8b9709c60bec5c580831267139c27b85c689c70d041a1833f14322884195893283ef141c1ae892703a60d041a183450c7a2e5c8248b8b0a960bec27189c517be07dc0f8813700d22caa824c5070106150c2b2493797721a2434081a101e616642088937176611fc83c8b8b0cbe0d041a18b970c960bec51049378b3203cc2088179172e24dc2508a1b8a22171a49bc34106860cfc49b8a25063a286a4edcb8f13b628761448b9693b7249c154834106860cfc4ed8a27143a04145cb831d127116d62da9049209a0a8c5df505f864a2922826c5b5209a2d7c8248b9b21062ee427b80831716152c8238ba7083e163c1438b970f67191c2dc87b31d5e1c22826c5b51736141c5dc45b58b6a143c817c50918b13f1e009802101612d1e1ba8eb10ac11bf60228207205d16de02286fc8b6b249c1a083431cf6420c7fc84f10b1a13dc2748287053e16dc5b68c0b010608145f381e50e021bfc3d08eaf185631745a38c590c8e16d42fa8536968f160c5a38c589927096c29d4b478c8e152c2af45b786860d047fc8287006a417c84184e909e22d1c2db85f50a793096274904c81070d041a280828b6f411c1a18e7b184a00d41a08ff9050e249c2db82051f8d30966128c93082e04dc6514c25884a107c09b8c86968f0d0c1a08ff9053e0a1c73d9047124e30945a38045006a427c8174c25806a427c7e345b786860d047fc829f050e420c2c68261184a42742db509f924e08141038b34968f2d1c20f8b58a13b0d0c1a08ff9053e411c1308c25083e305284dc345067e097a84cc1e51d9b3b342b050978152097a764c0751d91425636e8ec6a1270bec5ef46c38d860e7a848c00f1d15423e2cc8f34a0e7192c8394c258686309473d8bf4a11b0bec5f3508b806a00bc595508980ea01dc5f39079188d1b9639386e4a10f420c15350858e0a0792841c3410686420607882849f8f3f1c0f45067806a419c0f4507f84fe09f4278801b0405020e041822aa0fb01d404b507b8d821d143d74fa59f4a0dca83cc341068a41de2ac808f0455249e60f8926a0eb153c1cf46cd8d9a079a656c53100b6080a60fc343068a3cc25e7cc99195a17dc60f4927924e2f3a839c5091d523b3474a5071803202c2837c37520ba1d3a5c3c6fb0e061bfc74786dd1d5e0e7c04b83e90ac1249e5c3892720db0a1c835c50f006a41a675490678e061d341b94fc99f920592832c6dd01353b962348ee4a0c701441c9505b80f6153c1d05055863a0cac52e504f8a2a3a7a826c4f10a79412e2898378a08f0d041a18f2581fa16941424bdf8002000c10d870b04e52f6e38b879e97ab0c744f24bcb85f6152c7924bc98db61bfa495c1791cd924a64958929063e24c25e2c4351e752cc621a89d98a4a0e4a493c3410686411c5c38bc50d020d0c347833f124e2f7c14989d7130627645e4820b05ca2cc44fe81370c3927661a1833f170e249c5ef82930b222f6c17b861b026a2f542fa8b31005a416a493cb8706860cfc493828b1792184c17b4927978a2f2c1a1833f13ae0d044ea86890d020c7c18e89dd124e197c25689d897b72e1c2848bda978b413c09a8bc486fb14541be4bc5a0aa2f541a1904f170e41342fa904b06822cc40168ff9178a184c5ef850d0b22416e82d90618b6e417e3dc905d8e0a3aa282dc425179f2f3c82cc51320af010474550558272413a829c51306f9413e5e4904b067e413c16c89e6a0a316647a1504fa0962622826d04b06860cfc4fe82f717920b6c16e8986a09741245e28b87051e2f2a824c34106863fe2823cff91789411602781faa0870ca43da5041a082279c18f89e0a0830c8c1948a44a07f0c7c08985df04c60b4c15d87b5207b1c9439c4aa1954223ce4798a9f07d223ea479c3eb07ca23ca550c8fd15420f9c562503b925a27fc19289e0a0730a6c32389fea06f00d41b78fa59f4a079a2cfc5a30b3d3d7635c8f5ca06b06742405033811201fc1e35031805a082c2868299205f01a436681e8a05b011401780690d8e0dc2815c0bd017e00a2814c06d00d600a27e8c6af1fa1409e0a08623060d40962f782cea047070c26b42bd8bbe044c15e5021892a059a80fc50f06e9047608e802904ee0b2a80ec48f091a2c3a80dc3e512bd3bce77984cca033049422250178baa))) (q (ReplayFast.packedGroup 6 0x1b4601686d0a2ab27fc4fc848713ed454e2a9822aa2a312242498aa8a29f14a41c6514789ca451a4a3c31b064e0ca44a3514d803208aa8a5ca6b14e6112c5345149889a29aa8a3c4e70b011b1e28386c6a28b21c440683271081450e040807f035d450602a8390a27f0404014513d833a0b2a89dc195059515061938540a27307bc15e51378a4214ea89ac0f1125544ae0da8327069d199e17386669f4b0b847d247b5836a0cac3da81f7225544ce27884f70b01048616582c9024207fa7ccc4971f3144c613a8314a25f07640ee82c89ea33d442fe47cb8f961932813c4970e67409c19281410e6544b62908536a1a715f4869512b8d2e16ac2fd5129888210f40918390a24f0dac1b3843c8ccf09e47ce46018c4e051c23245fd8c02199c2fe5125863e188c891c5ab0c99448606681aea23f06dc463411f8886047c21e511d959e2ac42d789fe95e72bcc2d78a04a23718840a18f998c9a3e640b251198b6227f288bc2751d5510ce09282ce8227044c21951158d361244266411f823e1042889c19d059d38a632586471c513e96193809c82a305640a88410979304941664a15806a07a2504c0351f4905f63be873a800300c40008bc903cd05ae30d853e82d305a40be816a91b7282446d83e71429444617a853ea21f3acc167510d89421962885c05b03fd442602286c6a20f0d3c882c1f70bfd408e02c843907253b8e22b8ff48e8703c4140409d9ece3b8c3a140998f1e175c8114001813a000404c46c7805e1b1a5dcc05117711b1e03386c70f5d3bb61df8eeca20701441c84b6789d2139415f8b6700360a12331c1d90cc5426628490988e3b164c38e4e6b8a0e39aa86fc1b921bd28862da8a20a20300cc1b95021836e40823efc44d0fbd43fe21290f2a1fb141c1b750d9836e4362865c489219543ee01881e6977f0d045df501b895a406a87cc5071d294076244901c9e5b123479647d789761f5a773c33d1dcd43d628790f4a04f0c948134f8d836a3e327c0c4a11f013eae0e48faa9f53128c7d44f1d86ba3c723d6c1d50f591d0e3548742a1ef030476b4f778d623dda87ac03506e521b687a90f710da0c7441050f7863e0cac40350f590b6220c1928808843301d42a58218a1e7142c1ba50f181da04227fbc5f11fed43be29085230d2943b62cd82a10b992e9e2938ba6a1d7175c15d50e9843a3b1a7f0c49f1fc1439e55e88f907ce2a72872c14f08f9070e0e184d4a1c70ee41e150e180aa06ba86fc34b1dee1f02510ca2116d943762cf8282a1b7132406081aea1b3122426650d7997e33641478cf6a1ab098c14e50d38af61402868c49b07463fc4867c4d90326065c23f86851d253fb60468471076d1f3e0e287cf205213147f650cd83820d62865c143217306dc0b347bd8a86152485c8c7a8b93166c2e447718ee21ef284ed04f2139432611f8316a15b131c26490aca18f42441c750c5809e430e01b80d900dd430615f828100362d9a5e9cf89098e13245e9839518c942fe26384c907192d9626384c916c942f601680450d9b1b3403450bba1760a2c14a8bfaa17730241478bf6a17313142648085077142de01f8e8aa16b1b041c34b0b891e125458550b3879e0e12637c71904dd2f7626384c9008e0114637839517b942c608284b2a15f0aa45e850ad97120e545d050ab837a1aa41a98ee31ecd3f8e7f1837287fb1afc1fe86f6a15325842448ac6a14f04e45ca50a59f12313a639c4c709922f8c1ca8c72a14703c414150a197b20e54635509f8b3603c4151828287670efc1d94385809214741c2475d8eba2da284ec6870cfe130c26283c10cb612ba837c51520ad2c3e26184c512ea2c342448b0ea09b02441175049898a1324816c08f0ab20ee2811c7bf0bfd2dce26384c516e5407e103902ca0371a1c33f8e850cb51dde3bb8746a033130c26484c711ee400655a83e715353f2e7e584c7156d3f2e80084c709923f2a800c4c3098e2ad27e5c3e515353e2e353834c96ef105c5bb8f89898e13147724efd8b323cfa772c0f308192dce1b58efc96cb2dcc1ca8b649da301441c744ab8d5e12ac8114971890e25c2763c63902b20c5a5a3c5490a0e2d1a743c05b1f152f7e80d8954977f1ab4768479d83263e22397c79d0e5e0c1a5c3c0770a922e1a5dcc5250721242e1e7890a976715641db4ba7847e07fa073c077012d01ce1b180e700e61afa5c7c14f09012e2e0048ec696d301dc2a4839e96cf0afc1004b1f8c5e196a52ec2bf0501292608d843e94531a0c33d85c50cb5276e2f89018934301dc2a48e87073d1c76074828f04e6268475444df8e3a137c0f286fb0eda1c644ed471d84de2f7c38e870103c5289e151900094432d9c835828f16d1287e287803503cd28762cc8a1988d23d0a4edc26f04da1384005821a93ab00d4287906e938f00d480f49c58a1e00d475449c1869e07dc2fd49a18e321bea49bc1b51f951bd649381d306820d140fa81f30dea1afc2a1807104551ece00582728f63152c2b241f78e821f12072c9c101ca2752041c5b517362d7c0fb8083172e2e4c5c78343067e1ec409c8bad0f6624dc131831b144d24de5cd8139175a1ecc5cb868906821a0419f8a49064e0ca44a08a5d02f2197a3d9c03d082e10845d38bb301e605e408447b186822e5c2da8b8f17362d7c0fb8083045a2e2c17d834313aa) (q (ReplayFast.packedGroup 6 0x1d2c3c283ff16ae2d442138b2887ff1d1436084e90a06130425f802f0d920ffc21284271936322c5e28b5b18d10ffe017874b0f0a1d3c38283ff16522ed419c8c3a87ff12f425d8ca90932192461f40718802140c038874521ea0dbc2128137175d01c63b58071083e0ffa038c0711d1e0e6c2748503026e317c1b784510e95317e212842718bd11463c28779097e12ec2288b2918bf326c6448a1918f12ca625e84bb18bd01c62818bbb006a1b2487a87451d1e1b046478c6d165213b427584c1097a12e401c80f3005201c41ce8c9518fd31b626084bf008601441c18c6c992b02340448ea08d93107c1ba86c907fd320e6548b8118fe266c64743ff897a12fc2c783fe880b163c59084ed09d612f425f840507fe037c20c8c51007a05e401480b1022e04cc86d4c71826e3142613c4bd097e107c2c78c2706ed317e3228498984f1b241ff4be180fe0214749439b898212f42a4839a8803100482c8c5e978303cc0144b838976130454f4b5b808e0e0a200c4c1097e2f0428791ed16b61004638804720f60e0a3b2c4c109761d92200c401184e3292200cbc123da2d6c85e8be100b60d9c0ec84c1097a12ec87a87450e8e3a3c3b5876307de03445c1803d080200a40388085073a320a200c4bd097e037c0798c95082e1002613cbc123da2d6c85e8be109763a1c80b858302d614fc6138455041626ca8f6c0391782130425d90f50e8a1d1c360876307de033c03784c1097e010c028838318e11d9687a876507dd405e26084bb202d42f6103916e828b081c85e40798eda01e410d81450d7d09c62c98270a3d712b4330440d88da104420685e91fe947a60978fdca3cf11648e651e58c8e14142af4c6f840a0aa40f184df0df613846374a0787d60fa450351e391e22a441f38a88a3c30d0c2f386949767023c5d9453180b614c28efc5350a661402298c531072147762f68442a3b713bc273853ca23b167c13f5119a23a2b844f985ad155d4186286906095c316ac88c459d8b42167434a4a0195c628042d68ae0a02f43d43b283ec8403149c10043f387e61d963b287488b2f165c2ca86949e2b06e4351901706a5307605d8f149837307460d81aea3b315c40f787c0a3af1bac39d834aa3ab178c2f08500a3a7386c712841f1c1d4746179853e85770bbc3ee426584ca0aea8e7c023076d47362f28442a3970cac49b51c9807e3dd208fc4e509d244a408f841100360e428e3c52d0d2946e682091b8a38b076412651c3802a007403751bf9f9e46fc22d853ea3830fa44f851bf8952070a8dec055071d46ee0dc8350a37329d418d8a56a36f04e40e64bdb89820cf42b88bdb047907de0dc81f6a36b13c429b51b380de012c02883e0a3630e4c8d7c0551d2546b6028806ea20b44141a951ab8aaa0ec2887c2f1219904960928ff71d3a29e488751a9838e3cda8d3c62d11f1468629a85331ddd463608c82cea313072422d915b8d6a3a62885c5250a7543fe4ce891d063a268a4a1c94322b52536249848512993ef65648a6f065625723efc4850fbd05561118154999b00bc87f46678bd6199a5e4c5f1179129e6298910a87fb0d8c1fe4a3d895a3ef22e2c6850cfa14842e2865a944b46848c48ac708922ae24cbc997147a289453c4a3d85b20b9451e4a2585ba28922e2c5c5231928de6668a3705ba0b945114a37946e0b6453951a59b7608146b551a39d620dba8c4d1a1089e46228d0caab155e113455350b583b608ba4cfc7070e79247e48f899f063a269253fc08b061603e40ad45818a42160253eca7f1296122453e5067811a11dc0ad4dcda16a1d126d6c50f20cd05560aa83168a5714ac0fe4d599b4a33741038d4c999b268c4db82db132926ee2a4854b1b99265e4dd89a505b6265a661cccd1ab246846614ccd9b5a46841028ccc9b5b33ac1038daca343082c1048d389e431e9c7908218a33f109c1ba516da2da2a4a83ac07b20e9467610582071b5d466e1048d3aa333107c75d51978a5607fa8cac02f1d75464e250815aa32316442dc518f8b1e16e21cfc759073d46362e0853ca20f06d42ea82e5220d462e5568a9907ca2aaa8c4c44b1569461e6738d57040e36a20a5c14b08b946161728a64a2eb0c748ba51839eca26724dfc9b7137e26b28c0c9b7135a113c4d9517f9cfe04f2684c417084a34228bec5491ef945962d291649f83152c03a8fc1012d45ee2838d6ea2f3107c4ea517789122b728bac141126d29460a1814114a107de35181f706a5299e5378a6714e145ce1e7888aa2e31a9c1a9516f8a1e28228b6c3e51511299e1f28a66a2d7170430e4195832a069406e51698baa10ba4a1d169063e0cac4a1516994c20c744be516781520f1a531c21d202525fe3108143091e11924a2c97f063e0cac4a2497f92fe0c745315153839219f4477c4571d31231646288ee8d231a4c34885530456454c04381aea1d743ac0c28306948f0c8c52348df87ce299a0fbc1f70bf9231e342867d095a197a462c8c5118e0c9446f495186420c8c4a847298e261ca2462c31f06562312821c5ad0d2e06e41709043202f07dc80b516581fa10428b1c4b3078544f6342868b04ea44f418a5161802a008c0585071801e41c2399c2630e65454e0459152a2bf13d427c8580a2bb1a8c1a7515b929e292c1928a86a2b30c7c49f515781820f72883c6a3220d) (ReplayFast.packedGroup 6 0x11a4626447f98a2107c2138c8908d2326a203c6ab05e6187203ec4c109762a7c23b80eb001a100425c866b09761e5c1b585f7080e224c55590d3156610ec1c484050a020eb41ef8e9313a2067c0d580c108fe1a5447d8ad7158a2a4403e8f81159216ac56386b714de3ef48dd87390ab61c3c7894ad7897212ec3e486b3159216ac5634ab3a1a60f6c1f083ad034a47742804aa38aee44da3cbc4bf09762ad423b80eb087a1e5c34589a18d0a0f4c81a84408f2f046c075843d07120d9c23b800d0976110434185e90ece3a4c1d688930a011d9e0cf83d5090110f621f843d034a1a2c1f046c9a39e140233ac6af1df111de25e840101d61d6c23b8ef88cb315dc8d0869488ef1ad435786c881d711dc25e84bb01d62af223dc1a5088903ae3b380eb08ee11ec33a836b001a12ec2fb88930cb119d625f84bb07b610d455a447b8ece03ac23b847b08f212ec56484a1152111ee23b84bf09762ad420086750b5611dc25d8459158d11e623c847b0d0a3f9a3c2cb871d7d1da60ac8fa08ecf11dc5c1467588ee19d232cc40721a511de8c48457097e11dc3b0849d154e1d9c20085ab0cb11d9e25f8ab88cb312fc55d44a995ce2ba42d58ada88ef115c25e84bf156603ac23b8feb219d11de22b8768880b18c431a8500875f15dc74940eb8f0a115c3b3800d06f200341b487850ece12ec254840101d6101432c84c109761d9c56984bd15d60ebc453878509520da40068401097210d42048477080e2b7c869842707c22c9c5be819701823c347ee8b50880b130425d8ad3097a2bac4538797086a1024203803d08091e5e25d865995be107c2138c8a81d710042548767097612f45758c5518b61914578862d0cb21ab407547878a1a1074324829b231d1e162fb84bf154e12a420084bf0f0a12fc8c48ab88f0b16ac0e484d90d5e2aea3b4c4c1097e2a6a3b3c4c1097e1e143b383a309521e1c57f84bb15fa10043b48b010b562bd23c3c4bf097613048c48afc8f0b1d9c1d184c10f0a1e1c22a8aa28f0f130425d876707462a7a3c2c767097613041d184570bea12a42008785160a18b4767853e8f0b12ec1d184c10b562bda3b4c6af1d951d9e3a387608ec712f455e44d181820f82254c401097a12fc25d84a909a21d8c58984a7160e2c5c2d5918916291d8e26084bf0976126c1d18afc89a312a425e84bf0bee134455945f7897e12ec55a44d18952130425f8a9b09521344006840108de133c24e85f70aee462489645f7897212fc1f081ab0d2a18245538abb0b562ae2268c4a9097e12ec3b18ab508e211a4254800d080212e426883790eca0f54292902320c606bc59085f7005e2c6a3b2c52507191d8e2548761897a12fc559475b897a12ec55e44a989521d1e25e84bb08ae2af2364caa9158616ac560443988720f540d744a988ae12a22fbc50b0d922c8a254c401095217dc398c4bb152117de23484c10976126c25083a315ee2c1420f8c8f0c8e30ca254c401098212ec25483bb093612841d18c5b160a191c61644a988ae11c423484a9001a10041bc85f716420da425d845902661d4c1ea814b11261be629185e90a0119d625d8aaa895312a41d483ad080217de26084bb15a6127422a8ad10b672b642d58ad68953130425e84bb09522c0c1d28aea895311548ed44998c8a158a202d0d307b60f8404280c900510ffe35784d287df1d8c3ad43ed8aee46ca0c6c3d522810036289800c80fb12f425d84a309522af2038c7a51d290036038800d0802130425d8c5b00fa06343b087a507de0fb41df83fe87db06343d283ed07ff31242a4870918590fb606783ab810a0e6e0bc8f9a831b139c747876b07363124042899b1dda0efc1db8c4d08e2101203ec00d18b601c42008b6f00fa0f1c5ce83ed01a22d045ce803109d20eac24d8f43026e04d46268c51181a163c0c682990bee41821d5c4bd09762af401c84ed09d6130425f84bb07460eac2348bb915fa04dc73f843e87db00c426084bb07de1da43828339185901f625f84bb151a2a4403e839d88ae063e0e484da831b00c42748503098210646268f4308d231245c389a10b623afa038c00d0802130425d8c5518b601c45b783cb031a1ea43b3878707de2ca4068842318e22d020c6cc5b0c8a158c2c180eb897601f629f9189152101c6006840118aa316c322850300e22d041168be90a9615943d487871652108c6384071801a100462d8b9d0a0600b462a8645045a30b45f483390a963dea006c40109d201c424c874507fe3a3c0068b57165a0e6c01a8c27168a28645a4400d89061d1c3b187451d1e139c28184c1097600bc364839d07360fbc1f680d1001a2d845d4899b17450036281800d00c22822006c745005e1d2c3bc87a10e9e1b543b2903100d2081c382800d05262712006c711031e19d411e8731097e1b0426083830e0a0ce40e88e8f0736140c364876d06ba19bc0c4818d060e16cc075800d00fa152c10b45b38cea19cc3e186f90b651d963df84bf0d8213041c1802f0e0a1b5433a8673206201a410387970b670744747839b0a061b241ae84e9138a0a1c3b286f70aba16cc62f878516ea2f145b84785807a05e409c8e81182d16ce339866b097e12ec2d9476589c216a4735439d89ce130425e8bbb0eca03445c08c83073a01ec1168bf08933140c3d78b57165a114601a8f0e87ff)))) (q (q (ReplayFast.packedGroup 6 0x364264850f006a130c03c8c7d20922fbc65583730e923abc4798eb680f313245dc843918d501d65bf807916a601d462b84010062025c087837b0a76144465789d50532099a1bdc39500f22d4c2938bd9040a099e09a8c20821f033c5bf858319563c745a3874f18fa1b7c824907d17dd025e26184c90796478a03ac07916a60dec1e4807916a62dfc018803b09922ee4635835f03a2130c262839720922fbc65580750a12152c2048ebf07f6160c75b87a50f521db436e821b012e026c0678141203201bc87380430c4e1afc2338267021e0fe4367877e87f741245f78cab0a9614245bf807500f22d4c018851309922ee4635835f03a2130c26384c50a762a8427784f10a2e149c06783b917b2025c01080490db2104c7e586bf0dee0fec646440980ea130c26487030dfe1b7475780971d6e033c4794395872a416462b439580f22d4c5bf80310a1e079c381874d072a1006261868d099210046578efd191a105c64e8bb90c22052a200c41f08110e5678e8caa80f32dfc23b8caf0a1a12a463e80790062079c38186dd20921e9c5f74079a0922fbc03a84010a1a11ec01881d1164a131c25c84c9040e2f641ca8c6b06be034423f809719561b642a58fc11d923c8c79080790dee191c320863f1d7e099c2b785190e5d12a61cb805f16fe03440d6819b01ba0f24478447788ee11ee26384c9008a011c850447796fe1a1c0d1847718fa41245f780751dfa32341b1847f01d212a223bcb7f00ee11dc23d8c568953300c18b909e88ff00c40e886c50db63b1223dc39707923a1223bc0310a1e1ebc3a786df1d8910e61e790f50e8a1b04747838517b2149c02781ff20ea08fc5f7439f873e43d2204cf89191910062c8858f18062dcc64642d7877a00fc058418985ae098c31185ad03121c8486a41898e4a1cb48754183891a3f920abc77d0ee501f60db8ef2801b01f40ab8457097e13040068a9a82af003426084bd153a01f40e4807d001a130426a849b1511054e0ab879680fb2e0c006c40102a612ec548807d02a611ec21c867d0cf2003425d8ff107463ea432b8e930b8e173c0cf86b715562b2425d815300fa257433c800d0b4e19bc0c481830cd60a8c7cc83151285054e23d840908ae43440a9440988f6434425f8a8d08f6434403e86b5152a1024006807d0d5e11ec86886bd0b4e19bc0c1866b1f0e120c24f895314ca2a5c19584a88813003403e86af0d6a11ec33d8477224e1a0425c82d103923e1c7d58f1f081211b48f480c50ea511ee25e84bb157a0034288807d0d5e11ec2fa84390b8e003223dc4bd0eb64624560443980fa00342d3859b087211ec35a86af0d7a11fc22384570cf619cc25e81830cd612fc58b8a85162a133c4e084bf097a1654542447f80fa11ec35e86af0d6a10e4006859b0cf6169c33784bd030619ac25f847f162e2a1458a8f870906133c254859585a20b6c7ce8a42899f12f425f832b063e25dc73a8a5e895319347d6915c88ff01f400685990cf63c7a23dc4bb0ec610e621c807d0cf219f4006859908fe0e8c398443980fa19e433e800d0b3211fc1d1843921ca11f40c986b50d5e1af426a85cb088e115c33984bf15b62ba4573896714ee10f43338a3a887312fc25d843908f62ad223fc3db0ece3a4a23dc43900fa003432b8483097e1ae435e90d1093e2ba4572800d0b4e19bc0c1866b097e259c53b832b06a23eb434c443980fa00342cc867d0cf219ec25c84790ece3a4c23883a31e3e195c34084cf087212da23cc47b07c110e60df8438887b0b6c3da4153897e2a3203ec15300fa12fc21e90d1151910f603e876087af05643b4840f07ad0f660ac83d78c720c521e9c2f51e5d0de63e9874106a1054e03e85f681d71494831407d81d612f425d8abd00fa065c47740eb80fa065c477873100fa06ac25c800d01d6165c0d2819f07463e041ed83670712054c22c85e50d2a110431a846b06f20f0a0a9ca1b001903ae03e81a50d160f6422184590d1601f40d283d9088a1024006859906d60f5c06480c5033e03ac7c084770b8e00a428a80ad078d03ae345807d034a0f6422184570e6101f621e80eb097601f423f8e9280fb01f4075843d09520e2c21a800d09761654548868507a612040a9815708f20d9c25085cb08ee041c014459588b201f2254c4bb07ba11fe1d18a9088ef13b427e85c6887b115c03e43798a2a3a2c00a850081d71d1c03ec07d097a12ec77c8abc80fb03ac20083e107123a4c1d683a306d2003425c84bb06f22214280807d0b2a069c220437986d21664234850109a6229a075c401001a0de42cc868b224e15ec2be80eb0a011006288800c86f31a2c4d0843c81d712ec44290d1112501f620286951d2617a41d68500801b01f40758ef900fa03ac7c3847700fa0034260849b15a211dc03e849b001a1abc35a8401098216ca006c00d00fa1ae423b90d1080203ac23f867d0d6a2a2c1bc83db071214da23fc07d08ee130425f847f09521ad457f90d115cd12a60758ef900f911fe03e847701d6003420084c1097e12a456b85ab08fe134c74c849d032e2c041bc8e9288ff100456b85ab00fa11dc26084bf0d5e2c048688ae886f30de423f4ad7897e2a9a254c5f500fa11dc0758401097e19f4269849b093a12a2559c2f504bd0de61d183788f2f054c014447f88fe1094211841918aa) (q (ReplayFast.packedGroup 6 0x26aa321c4571e05190604683b88397072c8ad45f7a28644822d9c50f206d165614c82951c89153623484b2813b122404e44df89be35b229bc599082114662dd85bf0a01145e25990e281870d14061808d035d14561968a4c89c71ac458f44e19c1a106470944df89be35ec0798d6889bf105c21080f31af113763db85b8899f179422044c185f61ecc10d44bd8236179422c844085bb0b744eb44a98d561962219c5f1086511fe234916488f708c410c44778aaa11bc1db445f8a6a475221cc59d0821104e27884e90a6d10267558f4508b90aee2f382ba8803112c2ff43d382820c940b3437f8aee0e2c1f043638d6e0f4a154c4e709ee173a04dc09b186d09be494894712a224f204dc09b1759074e057817a81370d0413783431ff230040e9800300820aa428a83631932413c1bf8c9f16f231dc284803101350d8e0e98003055214541a0826f06863fe4600828f0d121a040cc81a10906135c1fd83630c96327a1fdc6890d02197a1b1c4830b9e283c50b8599090a11f450942a9868209bc1a18ff918020a3c0e9800300821a2434081990342328c1548c8701e604241b18c990cba05ec32480af14090d8e1548c8701e6328c286834104de0d0c7fc8c010b220a3c3448681068a24ac64f865b16f2191c4f280310f120d8c42489dd138609a437d87050dea2fb2154cca3068209bc1a18ff918020a3c49381a70d121a043478345067e0fd422082a91932327c32d864713ca27b45078a11063a0fdc1fd8931142641dc5c742a98a1a120c32487870cba27744e187b903de4212137c927034e06ac0cc81a1050e09bc6009047190e0aa464c8c37053e0a8c5d68c1b194608143c3850d210a1ee2154cc3704de30040e980030552420c2748e9e85532de464f82a9194609bc600828703a6000c32385050082420c5d684e906fe45f463b42a984de300414381d300060d041a1904f0a2a166c5bc8285175a004c1bf8c9f03e631da137cbad04de0aa41fdc1d3000608bc199c5131d3d0aa619982a900622de2154cc3704de2fb417d81d30006249c0d3868903561a040cc81a107f60a94742865f183602bc15443fb866600b45a68261026a0a9a199cc9903321a0426b8c3704de2fb417d8287124e069c3448341035606846378c1b054a328c32e85910f121434324870114c21e8439a85b909260cca137c26f006208b45bc426f868a0d0483b8c77193e152461b82870a1241cc7548c990dfe3abc1378709194509be28481d30006413c04d8b7883a7327c1a081d3194609bc84f8c0084df2eb4137876d0df6141c01a83fb1d5109be5d6826f17da141c01a83fb1d521bfc75781d319461ec461b82fb0c961c7478d8c99190e287463b43fb851e30da1b1cbcb051e1db437d8ebe84df09bc01a8bac84df30dc1a2834120ee31dc0e98ca30a0e08b45bc8bad013701dc2a4828f1d7e3df437d87031d1e1b741d0809b08be0c94828871d190d074e61b8bad006a0d8c20f8c87208e30041fd85910b4e141c1ae892703a61a241a08681068a191c19c865b0df61bfc38c8eaf21f231dc83c8bed0a960bec13786f703ea2722154c2a909c50fee1498bac86c72eb41a0834313aa0a1c1498ff918010d262638fb8866b167c1424331848a07fa197c03917810abe34e8143091e24da156c3a3094215dc7f442398ada07bc156823883130c8c0c442ad8e520ae2137c59105f609ba0f9c50903e509c65008ae115e509b68b289da842b03a4138420f94422d7a0f9c0310f09079627784e70a71078e27a84ed0a71057e0ed91c481cb3fdc53c8bc881bf0b8419485ad053902562f382ca8017144c7824003985603941438b9b124e0d041a2800317ce41dc1168c4718b22db42a485091d7e42240188f7d0e0618f432386dd18ba026c0ae8325054a0a8c27183fb1815000e107800305f62ff482685b4800703940018bfd053e0d0c1a0800317fa3c946258363173616d4018908901ca0a1c49381d316420cd4605820503c61bec38187010eda1b7439a8215043608d4119854d001607cc15782ad0d9601cc06f82850b36317404a815f03221e6c1a48643066102561998095065e190c0dc8ee080172e6c4938c0b040a0d041a18990800703941438b9b124e09b40018c0b040a0aa40f284dd09bd000e13680e517360d1419f80030f4a002c018802d16da2cfc06c82a518b2097c62e854b0b064792005c0e5050e2e6c8178ea8800703941438b9b0e32002c26e84e11d52000c139426d81ca0a1c5cd89270df61c641368401181509b61548c6f000609b2200c6fb00161374204400b8e321db407282870436002c152840104e510262048135167d10265cd8145124d03965cd892706820d0c1a28413081230ac14780e48813104c5cd840916da00c421c828f1855102611684088873104c5cd8341068a30ac17d8be720ee08b46238c5916da15242848ebf21123df4381832520c9104e1a083431ff22ff2204d08d1855101e1a08343053e09f2200c59118b90fee1548bfc872b18447af437b807243c40b78ea084cf1704203410f92ca2b8c24a8ade80eb01d45db4097898e13243b240798a4e14ea03ac07500f2472462b407980ea143c03c8b53012e160c3d787491d5e32ac75b822d17dd025e03c8b530a1e1ebc504874f040e082c3828bd9184227142938eeb195e0a6c61e407980ea) (ReplayFast.packedGroup 6 0x1acc0d584bd0b3a179406080c51f362214254c0170d6613240d585770d2a477c2ab822e86d7005c12a84c90aee1acc0d584bd0b3a179434a836b0c6a477a176c0170c6618dc8ef4255802e0bcc0d584c904aa182c26f84a884ab005c27f918905da15dc17782f505e606ac2fa84c90c363c1c309853306ce0e9412a863323be137e00a802502110ef6149906084ab0e942bb863b0b1a13f42d085a3002e032c83b80c903f60304062822f077a0efc05680292366177c12a84df0c621b746b18d411ada35fc323854b005e39aa36ec02d20c20a4c14d8de88c6336046e3901f1cb9137e26f86310ce6371c85e8e5c8ce7109420c8e528c633904733829b2075095612a85e304de105472291550b62258a20ac4230842105472a45df8bbe09542f1826f19de108467b45e3891a125c2498b1884ab09541d6901d14fa29045838b0d141640fc52d45df998233e468690391a1d13fe1768577019203140d584c91e0e14cc1c983db0aaa0eda176c01706d60bb431a863123bd13ae19289ec85db0bb42bb86b30356132434a85e306cd0eb60db81b5036623aa18cc1dd03b618e418c436b804a0054179810886d306d40d987f686cf15dc064839307b50bb62bb81ab09923c1c1d683a3018218c400b91df04bb458485a425592e624944b78939124224bc4a5866f207a1e02013c017034a0314064832f0279007e17a86f4802f0dac01384eb08b6225400b83690ce5005e44c8017105213fc00f870109d60d9c42787fb21ee09544458839017615c40f7823d0e221c3c3938739057a1e0444786dd1129007e438825d0ff5005e1b58017003e033c03782ed09d6116c339889489ff226427f84ea8227177c089470189d646242758829112a1c041b188708e0313ac1b5888d05be0b64420884f1e8a09d4082885f1eca2032266c69b09991b6e2d782e11e291b3e3178f488bf7175c16d85fa8bf31dfc3df85f882270fdc08946738ff60f9c1f5888b0e422262279c6a121b113ae27584f30a7919be16a913886d30d9c1b483e522ae222a27dc32b055d13862708425082e387a074c59301d10dc63bb837086d713ec44a836b0892223227dc36b111a112c8c4889a86d7111c1b5888e88c338fc20b8e3487fb3f248dd43f9836a050c0b243c58c421a74326436b86ce0dac52442c98a1e2852139c5e7059103a607482fb04e61c2c78d43a187d23af21ccc3cf22021d645b44365829a0c42150c295138900c6339866e804f0a840188365004e38bc87a874f0e921c14757839906ca38bc4e282ed1c8a0a6409a8e02873313ec27585cf06d238dc1b28e2f0c7a43e47214027873200c4013801702110e6615082ed06ca0da41d083991c9a43d43a78705138a0a5409a8e1687430bb41b2836b1ca243d43a78705138a0a5409a8e1a87330a84018839910820a5414d888705da13ec27584ad0b9e04d4712439986ca0da4367839908c20f14452439985da0d9472b90f50e9e1c144e28295026a3882018c031050e41ac150435b8e9a43d2150c36706d235d46b983cf1116455c39083db07ba1fec44c867d032e0fac74c88948093141c2a485610f4a1ea4747874d1d1a0dca018c36506d239341fc839910e235ac14382ed09d620a402486fb0f4a0a8475480311a4e03641168e591c5e375c09a81051c1e46947b585651d6e094c7a6832b23121fb41f5881a85430d941508d6a80930d946b580490543142472c404986ca0da472683f91ad607441b58e5106ce392c1ad80491ed636ec8d2851d1c1e1bdc2c785931cb60a846f740499d1e1db41fc81d104621eb46eb823f045a36ec69380490a3a00c403b83fd07410fe62a48e5887330bb400f801704ae01ba1bac02d0a123b340f342ed85da13ac279853d06ea0bcc1cc437586d2340c1b38d0109d613cc1ba4399873220a41b383691c2e38548c38f6b0db645ca1ccc82909d613cc1b38369041635d46b983758a761c848b942ed86ca0bb46b5875b06ca210427d8027109e0a046f7829304c6396c1cc885e85db210427d802706ea0bb442782811a92098c42f8d611a920a441cc8d7c85db0dd442082ed07f20b7c41443f99dba21c2176cd5706d635dc1b48d7510823584176831b07f2118438042ed89d613cc43882ed0a790fe64208347065242ac8a2889f095622521bac74706ea0fe43adc4eb09e614ec29e84ff84a63dac15d43f989f6009c1b3828107f237cc27f8ed30daa1d3c87a44ff840e13fc6ce43f990820a3c1498e45109e2104131885f09f6009c140839989f6009c27580170b9e400c0844375908213ec01383750502435a1baccbf0eb6339c28787471082435c1b3836b13b6223c1b48d031a0a34043f284fb004e0d6c15f828319960be4024870107f20fdc1ba87450d821afc1cc83848eb70dac682884109f6009c1b3828b19b20a0414189db05f2223c38083f711191d1e0178035197d1cd628385611d621eba398c6830cf21872397c6ab22d51c96341865a878b02bc1e2472186ce0da4365470186d20dac42f876911211bd60e08f368dbb179422a91268db715fc1b3836901960f8a36cce611cae107c73346cf829e3fca365c57707b5025613a80948d6f0a6c6a446b58c423cb434b85ab0ef61f2a34cc1bf202919ce195826e8cdf09bc4a38bd488eb1a5423a84388cd714b42f890628cbb0bac7a9465987ca))) (q (q (ReplayFast.packedGroup 6 0x22a418f83a08d37029c117464f8ec221ba1a6c25d0ec20d3426dc8090ec211560ed822f015e21ca1a6c25d069a208485a80af11510d3612e869d069a1cec3d18455216a136c05788a709222282318c1d91fad136e40c84911025136616f81050e15119e254882a869b07740ec834d1eda0b443ad882e88ab1a7412e80250ec21154327864d1126076c11781bd1eda1cfc371846709b61364054880e89b32004048815f03b21fac8b080b501a613641df8db3040e357a26dc1db045e169c0af8231014e097c2c181791ac6374c31884d90426426226cc01d03b200546da8d63040e01bc67c44678742201a22ac1db0c46201c11783a1815e218212ec0250ec20574436889d04ba0e840a0885b10d23e3424a873f0de2076c117809102d10e863b0802502ba21b444e825d03b2076c1d0873f0fa23e34413885b10fa188c34d81b7092a19341178455107e1ccc2d6884d0576220222ac15f03b21d1c42681ef1b6636d41df887287431bc43b0802502ba21b444e825d03b60e8422a887c87431bc40ed83a110d211568269020874301c424a8497115d097644e802504ba0af218cc15f0462076c84b822e857b13b427a853a84bb1d840ae886d057a216c4128f8d0e7e1cdc1d083190f26219c24d825b04b90e8624b8864857b1d840b183a107a60af424b8876857b209c15e831887a7076c82643a18ec2096c1b4431983b236d46b18f5d040e470c67c42bd82820f4c374877b1f0621ec37786e102ba057c0ec849b04b61fdc8b080b501a6345c1038d1282c71ae403884831ef101c634e814103b6413449b40258ec2057c0ee81db06320c4c18887730c3e19e409f8193029a0094441883510b222e441082d9036a07bc038816309b2119a0b1c77f0f061c9c3a082bd1dbe0d4c8b888b5117a1a8c46084db08aa230a038c15f004a20d43b9885903de1d8444181dd03b60c440a68821063222e40c983130cf20be427681d9072e08bc0b1832709b21c740388d370f4e1db43d290f91d3e34c2038c71d03b60c6417c84fd09da07640388d9107423a7c7a18d8b22f2363a26cc4830912136445e416383b2076c6c48d2f1b6e01c678d85090eda01c2012c1dd03b60c440a68193027e0c4c33c87730ec2057c3bb87870f2e07bc0b1880905b242d401281dd03b60c4c3428311029a1d84404869d072e0ca44018319033e1e143cd815f0efa0d4c39c870f183a3a4c408477d83721df43f5479b83b236ac38e8647054a371a012c32902be0c6440b81ef004a1e6c3d9402586320be427e81dd004a07640ed8dc11a6636346cd85090a96164c2088dbe8f67136440c84870f0205f47c147858f0a205a3d3c1d903b634a478d8d3282c7057c3b081dd03b60c440a687770f0e1dcc3cb81ef06320cac196887b091e058c117871d86320be427681d903b634e46c98dc50f36370478d876d0df63a7c4e28dbc82c70c643b0832b10f6123c19681db0c8e08bc1d0816306d202a443943a186320be427e81dd004a07640ed8d291b0a36446ca8509209e362c01a871d0822363a0b1c76103b608bc18c82f903b2058c69b8d3b209e34c4283879b1a663c6c43987c70eda459c3d283a10fed1e6e00b84fd09da13e427a879a82c7005c2a581db045e024418c82f909fa077427684f903b213d428481631b3e368c8278d99138a1bec3b68f1b1b361e6e1df86c882c70c643b0887b03ba076c188813f0626187c17c859308ca1e0c37981628b27164c849871c8f2f213419588048f0f209c19588008eef1d840af87870eee07bc3cb478783ba076c188814d0ee60c6442688530f0e20123bbc7610eee1e5e0ee81db0622053418c8827105a20043c3d04d055d1dde3b082f9063207740ed8311029a07646c4813f02be1ddc40488170d3a0b641a6873f0e721cdc3878c1d0f0a1f1c7c147858916204a3bbc3190eee125c24788ac8eef1d8418c81dd03b60c441178091027e1ddc43d869d23951dde0ec8db50ec20c640ee81db062205341178777012204fc0b383690efb02a425a477781220abc0ed81dd0622067c189868502be1ba4387877b183a1e4c43a83971d251dce0ee81d903b60c4c188868322251d9e3f783eb106119760ee81d90cb91d8e0ec81db1b12081c69f476184b2078e1b181e28eb70b647a988548eb3082469a474785ce1c860ee81d91ea51c2e41182d910751c0608d91e685670bcc44042b186060ac41598ee08dbb206418e88688cd71fdc3fa831d0fd5199633588b70cca2062335c66b102e1214409466b8912124c4564665891a22ba0afc83704a220dc0af825311121fe41f488968ca7345468882071969057e065857f02bd055e0ab87cc8ca3126c7bc46379efe4582318c1dd1c8e358c1498de88bbf123c1e245a19b72359c1038cfc8633056418c44ff83ba076c7ad44df8ca61994328436b959225742478abc86cf3a1c33587dc84ab005c06480c504aa0d9c27e8f9486cf0dac1b384de807700ec03744df802e15dc06481ab09923c1c299839307b6155444291de86cf005c1b582550a660d9c1d291df095302bc85a436b8aee1acc0d581a50992179425e91e70d2a0f541b5801509da3d0c745846b078622121b5c01704aa03240628f9484ab005c2bb86b3019203140d584c904aa179425e859d06d6137c27f84a9015a2f0227fc0250821137e12a84c90aee) (ReplayFast.packedGroup 6 0x1bd4168817f02c607bc7738729056d058e1b188328217175c0b1800d0215058e0af862705fe08e4416410b8bae1a7c0af856d067a1e7c3958717031620aa05cc15f004a001c00a81c10d6208c451e884280e3001c79e8024800f1b8400340238d5e3ed200ac15f0462097a003c007004a076c31b822e800f07740ed80251eb6001c011801510d20e8440c40158046095c00381dd03b600947ad801507d61fd43f583211eee1fc200ac023002a001c0ee81db004a3d6c435881d064207d2011c015055e076c11781dd03b600947ad80070dba0054011831d10d601c41f5866a80e307740ed80251eb602a4430402383ba076c0128f5b000e1b7400a80b9103900560388007002a07740ed80251eb6057c12c825b0cd6008c36e810b100e200417d81ef05b21e0439e87390e4e1c3c15c86710f81042e18e885c8047096c0ed8025045e458412c858300e2001c00a81dd1eb618f40af802303b221f4404885b104e0bec19081ef1b4234ac2b187a50f563a3c38289c51b320b5c1e08d9b1b3e122482d4071800e07740ed80251eb601c40858259109a202442d8321107e0b9c390884c821701c4157800703ba076c0128f5b0cba212c7bb834c81730fac40780a90cd501c60ed8025000e07747ad8071100e201418d8747100501c60ed8025000e07747ad831d064e212c3a3883c800f07740ed80251eb6042c05c800710962014038884d0d52058c356822f012245d424184890cbe18b4429416386322142038c25704b21fcc1f58856800f02e40b381dd03b600947ad8007100e01c40b1885b04ae09641b4416383ba076c0128f5b02be058c0f7882482c7057c7b681e30e7e061c378866480e307740ed80251eb6201c05c801502be0764334856d0ae208d4435886304b2096c42d822f00e202448b0873f0de21f1c8658db30746219a003c015004a18f40af81dd039e076410981811b2e34bc135826302c615bc6db85090aca3a9c3d5800720b907d67bb884682c707740ec81811b2e098c00a83030602057c10980b902ce12ec19e81f5043608f438a823303221a840b182ab04b23694159883e84671c543898191056a19da10dc1d902be005405d8d2f004a18f401181db045e36dc28485650f4a1eac747870520ea27147548db31b6200b416b80d9199107d60ee81d90302365c135801506060c040af8213017212ec19e86a91eda1cfc39c86f10f3217746db81d91a5e142405c8167004a18f40e78ea70cca1f820f1cf6d1dee08f20c0c01502be084c05c81670976009431e833d03ba073c11a81f5030235140f1821b0d523db439c823302820c143f087991bd617642848ea684673db439c872d02be07d40f783070c4a07746a280250c7a073c6f585090fc63a9a0f1c15f03de095c12c87668303057c0f78233046a12ec19e830105621aa40b18259104d059e0de81bb036e202412b87ea82c71aa435086a510fe0d8c45f40b98216215400a815f03ba076c0128f5b10d208441e9816304261fa431e81cf03b220bc0f78d971a5e36dc135826904c6142442280b9199203643ff8f7710fa3a9c16c856f21bd02e6284815f03de073c0168ea90df61bfc35f86f71d5e02e4023856f0bba157c77387170a3d058e0af81d91a2e07bc417410b8cba058c43e8819114e07740ec8433116612fc0da81db004a3d6c434814102be08bc04880a90ffe02d4085873f23760d2c35182d104e622ea085c02502be0cf40ee81d90de206440b3810b03c5058e0ee81db004a3d6c0b1813f030208bc05484db100e1fac0a383e7102e3e0440844db827e07740ed80251eb605040a187f510ce0f9c7c08862830307740ed80251eb621840a0880e82c719740af84db016a058c3fb825b055d058e0af84db016a19740c087eb04b6058a0c0c4db1eda1cfc37881810ccb076c117809102c1193e75786c489b719740ee81db004a3d6c26d880710b61aa4430822f01220c6449b86ad0cc9136e25d865d03ba0764219802502be0cf411881db0c9e097c356822f0122458433284db0d3606dc0b386d70dd6042c39d82cf1eda3f0c2f388790942220443d87df10ed1a6e0ee81d90866202440a8f47089a0aec40f44db8dd21ce485c84da8ccb0094241865f0c5a1992327c25b09da076427a82bb0a71136e7b6880883c70b3c2418fc2802b005412c81e287430c847bb884483c7078c00a436990d60fac3fa434d900a0c8441d4015802a21ba157c31910e5005612e8015063a202a0b1c319101d005612e81d903b6362469f8163103220bc0da820506961cfc37880150632229a0b1c15f046213b427a81bd1eda1cfc37880151926097a00ac1db04b608bc048801502c6200200ac1db003a00543b1806f19a509760ee81db004a3d6c42e421b82be07bc41340719eda46ec3ff4025910a00943b0825b0631009644284a9101622743b0886f0ec20da4012815f0462097c44284a900e2076c117809110da09747c682af0e7e1b8c1a687f5016a034c3b1854f00f6416c3af821a869b3e3439f86f10ec20da40b1c14102c101c63b0886d104e20d4412880100e2058c24a882e84bb00943b0825d069a136c1d0864f03b61a6c40546e184b60af2327c76102be08c412f880b002e470c27e84ed09f2076427a84a91fc21b246d98d5f19e6081c415434d804a0d3432783a18ec221b40ed84a9045e)) (q (ReplayFast.packedGroup 6 0x105c7c48c968913109420c90a4885b00046398c610a1e100a1e0c0e30002130c2638a2505e60ae20d1c0010986131c4f982f31449038e5ca8b37035a06a426184c70336068c0718c1b07821172201c02d0df90f067c48c19005a00042fa861120b230a4607858f23310ef600089d487072d745a5841f16850a260d4819b0279038e0d4819b088e04f2070c2e5128902de27885cc80e700045a18ebb16b901a626384c9217e139486340018002136c244400189120ef414381d300ea13f40348bc3180a03c40398ca712562e1409a8b5d016e0384084815d19661424068800081c3010463084170b6502de0348bc3077a301424482870d0e068c10380b717c501ce09c848880d312240398069027230e2034c489026a13f420c807303a601d40d684c703362cf40348c2f012e42746188b6b01ba10b4068890c80d301cc59e8ccd0e9e1b545cc83bd17f612241438687034601a405b8bcc80d300b4022820700d101ce27e829b09da2e7c1de8b910912137407187450d8203845c48527057e3d0403940e38912333409a8b2e81c30a6c26e84fd099201cc5dc8387174101ce14d8b2f00e613f205bc2bf1e6243247fc4073853613b45cf802f083e0ef45c880f1163a163c7c4848905120a1c0e980750986131c25c892b16c60f0466687450e9e1d2c360876b0daa1de427c90ad171213640238f27057e22ac51f840307062c2403980650bae038c07080b703761b92276c29b09120a240e98075213a04d41e0841909d913f67c48bab192e0a6c61a4489851212246148c0905362e52244c51105120ef45fb859b03ba0a1c34381a903461a3473d909f059a0c5c51385cf0a4e089400b43bd85121224148828f17862e5409c8613077a2ec2244c261091113e602280d100c913b65978b6303a601d40d6819b0992412c1dd809701ba2e945d080d11215137614483c0891313742448b9889bb0a2460484db850e184c6128fd289b32eac21690ac85131364168868d03520a241668527225e1444165859b02be1a1c0d18fdf213d136626c8bc3052e2e6226cc299052a310a144c2d11cf642ec5c882891731085660781a90d1a0b2c5ff8f11215e0852244c48918860a3c60244bb8a22184c7ab42fb85f6164a254d0a915810e1e216838689472e245de8ba1173e2d8c5d58bb11e3a10b46e6448985260a6c5fd44678a1a0a4c8c8445f8b1a163c79f8baa86330c644b141d383a6120c343867f0cbd115612981fc83a7074c22f8455161d117e26184c50bc6117c242848b12f9117e26284c30bc625ec248897888ab074c26184c508aa25c44b944558986131458544078c223d621dec4c3098e28920e9c3bd0906066c0d181d2877b1a1c33f84830cbe0ef2202c1ed05750f4e56983e915dd0f068538bb0877b130c26283a187422bac578848b15bd0e861d08491090a2bb21d0cae3090e2b721ccc399092645da1ccc969090a25921bfc44f1e9d0da616682cf05ce0a0a1a6c5b1092e193219ec68b0cfa15f42bd832f8612187218cd15912910c262e185bd02bd0c1e53c8ff6860b143c01a841f09b90c0e34e9174860318b488642ff8bca187217ec6bd1ee10b5e28885ce857327d44fc844913e5016602c90e0856f056431c9130856b032401442b3898a128474d8f4b0d290ac61128a2902bd0abe1299076855713d4293852500ba00a2139c53505da09740ad426b8c5a196a134c529238d055e0ab8112802f005c28c4265802e117a131c017065d097600b84048473005c37c4153802e054a0a4c017029108de00b91a0846b005c8ea4233802e3e8a10dc01723bd084e00b917e8423005c89f41f5802e434a0f1c0170f9d078600b902883bf005c815411d802e04720e7c0171f29070600b8fdc8323005c7cf418b802e1f620c3c0171ea9060600b866282ff005c7844167802e3bba0b1c0171cfd00a600b802882bf005c28041478b220ef200ac015078d044619585de821b108c339410b8a0e0e62018c347006103860868264812b0ba404a40d381920dfa063c0f1080d030600b823102be031a05cc48f2235018e34e912480c30c6c4a84025836a150200ac3cb09460ee2003c1110216097400a8111004a0af43568007094a096c12c81db045e02444518627028e12ec2c1863d02be0cf40e787fd10e61f9c41580b503763db439f87390dc6064439680d31db60c2403180610c620384108864f0ac50056370801480e303047494015800e119c00a800708aa07740ec807105a23d4c26c800680e3097405c815f00e23b7c39e87390e4e1c3c0b1825d0636044442887471085058e05a81ef046e1f0417d8671057101c60388892822312a4003410b80e2229a05cc00709521ff200ac259002a02e40af81dd03b600947ad800703821ac41188a3d10c102e60128007002a1ac48878025000e005437a80b9021620c4088865d10ad04460af81dd03b213d4088410b802a009400386f50172057c0ee81d909ea042c3f7865d0fe6044613181ef1a560a6c7758da28217057c0038231004a00540e086b1094a02e451e810b0cba2142085c01702be02d427e84f509da13e43648025000e1bd416882630216058c415826302be0cf40ee81cf03b2076c0f78ee7178e36146958d9b0e221c54109821105fa07840ef83610e4e064415c8111021a17742ec86e682c7057c05a8025000e) (ReplayFast.packedGroup 6 0xfcc88045c789ca13c42e34471877211c41e546c3811a054c1dc454f8a1e081c884407b8a9e01ec1e786c32165011602282070d8d1b261e389a90d8b299416c82bb14551afe54a918513510fc650190ab13d10fbe1e78b6907de0fc235ec9f91e8e279a169c98913460b4c4ca46b1935e26b422489b285bb10cc2988ff680b301644fe82e505b917ce29185f28d4b168c153469b9d2614c234cc60f1f391a561e5849b20590b3e30782ce8d1b10ec0d746878ab6057a33fcf57204919de285850f22f6360a339c107042119c6345867d0c3919ae29291dc8c9b0d040d781e90c9919a62448f34874f0e9c7494189946a0624565466580020e4a331c0210199197628681fa887b175c21e438f80020e3a32cc6ab0859193e1738f9c8c9b18cc0af4349869217b40af463981ee3cd2307c5ef0bd6057a2aac555035d181e303860f035d18de1c385d08c63168c31d4627810e0332312caab22a2255a30ac12b026606b22fbc5c102ef1aac32d417182ee05c40d645e3837e1d4a09dc23502fd04b6096813b035911960a481ac886303c4014442f81b603540d641858f1e1e2c3ba877b085e10c4336818508c9177e12e85cc8bbb1a3c340861c812f025c4fe45d9861608ba139c3870501007600d801d003214cc13945cf8b1244da2e6c5550771170e46883e7135516f646e83e71459157e16c81ef0abd16961f389cc8a0b237c47243618a920d84282858f1d863af22cfc53d23b60ef41a0822a8b3b0d0417681ae8b2f27ec4f883e513f1121e24a848712b514be01e8127025e128c29780b102da01322c9c08d076d16361a18119035915c676391648adf040408380c08acb034467e455f841a267c76f44d189a246ca2a0c9b511a226cc26886588a5f001c251803d039e02c224ec6af093a135a294c2a50279147e35784a709ad038e24b80e28a330304126450d80ae014c0d64501974e08ba07ec0fd0b4a297227ec61509ca173227ccbc9081d13b6203816d03591376620829317f101ce1a2834300e6249a26cc5e508b21872264c08b03590b6e8da85c680b3264c4c189fd05b6261a000c00100b109a60008268898f000488e40c38002030a262c0010bed11d600084748873000421c44c380021a6225dc0011cdd0cd6000833486f700041bd44b980024372251c00122851226000859c88f700042cb445f80023cca216c00123c1101e00090f08807000475043bd800243ba1d9c0011a0d0e7e0008bbe870f00042cf43838002405207bc00101ed070600081c0809b0004026424b8002092a1b7c0010f910c16000852e830300040c042c980023c1a0bfc00102fd0a260008e9a83d3000476c41d380023a5a076c00101d906be0008694835b00040d740e38d2e448a012c1b5064e475c012407585ca113c8554067846a1872023c00100b20e42000c4c9008e00041b68067012200cc5dc807501c62e847c481e902160a247878ba509461d148248f930eda11ec5c640e3977a01d6000850f00ce00cc1d940678002011c033807516ee0b2203ac047026e0a24023813703a601d426284c302f212cc31e8001006a038c65087bd1cd5038e023822d1f1213245dc81ad0002105c0718c9118ea2fac1e7854900f60e7a144c0010972105c5d84067860a0a2400084bb0992011c5dc81ad00022e845d2836f079e019a182c28916c50b2609b8b7a85130ef40004215936626ac1f283e7136a096c46841e9826e011a071c00106da122420b80e28003000482980468003011c000813718a506a612d91e2834727e44f883e507ce27ec12d88d4833713c4274853a812f27e422689f480e728cc0f789d0800301cc00084470cfe130c263868d0c3a2892039c0010912068a000cefd00e6313c023800103521a34264840718a62ee42888c45012e289c09a821505961c7c7888757070e2f4204bc07318a6000426184c70572074c03a84c3098a1704858407386fa011a034d0b3079e1d743aa40478512130c263845d0bea011c0cd8f891696184482c8b5d16860e0c2c78072808f074c03a84c3098a01a425784b12036117c023819b041600b4000809705921c0c36981e91da610b20f4c001008e066c10584c5098601a40e98075095e18f4182800105921c0c369850f005a100c7698bd2812f117c023819b041600b4000809680d3011c0cd820b000236b4034802d08be025e630850d03d21c0c36980971da63112034c45f033600040e98075213a0eec03484d90336011c105802d000214340f487030da640c42018ed317ba2d940f98c62860b163c182445f808e066c105800108be41bc2038dad18a5117e22382888337011c16881a90336117c09e4289808e0b44144445f9eb217d459780010972184482c8bc3173e117c20f91948977141c5de43c181a21f6a071cefd18c9011e023813901c50ece0009068835b074c03a84c509920eca033c7451d1e41d41168b8c808f038c1e08bb10002074c03a80470e06019c629833316f63afc650406780022712023cbb1169e00b40e98075035a066c369874d008e081c5eb84bb194e143403380dd066643d462940678002074c03a84c30992478c1b98ca118a60ccc1dd8b7b03e631ea023c09718ce011c016800103a601d403380d116f636b41998c5280e700d403944db847e08ba26ccc85170a07cc65944b99f122eaa244c48918c2))))) (q (q (q (ReplayFast.packedGroup 6 0x331215cce451c5e107c71e42099bb6353c1498e1283d3420415341b1857207a410481b10b12096400382e305a626b44d989a3020a24747b187130fa50b8e0d882b903d214cc12981fd0fe50ae610481b10b120964129825b1006200451b823b057207b453c83e105c626dc4d689b3130224744d58c1d1ec20dfa171c2e314de0b9456342e38ed6141215cc5951ea626b44d989a3123a09d48c1423b85c6268c4c482e1136d08260d8820920b21c52104c1b11c4607ac4008007184a14f47ab85250f0236a46738d570fe6142440285b6836306c41298259047614cc0f481fd0a6a16640cc88011e3216242c5825b000e1ac415c810105aa041433486c509ee416400387650f0209941848731041217dc25983a90ec50c2630182890b82155412e916284cb23d455583e7153108ee51b80e581ca28920d8d059036214cc12981e903fa14d42cc86b1000e160c18485e10c06099479d854309c21be20d8d0590332200478c825904a64604512811b1de2178c091866b036214f428886e7047610943f4423b8b06330c35d825b11ea273c5348aab12ae1be405a86a90656152c2a2823a8e2b026c2c480070b06383c6738e230a0e00bc78787491d5e15842a187148613160c37386bb0c7a1ba429985350b12162c003861d076611ec16b830904ba0a1c3fc8f4320d6105c6aa476587261d9402a83a51d25201e8d88764900739cc401473380b2042408c801b01e23e3c163444d87ce1134227844915fd1c7e2278449122d113680783e7089a2bd2377ce0f22de355a35dccc30dce158c28386ee8c7734f46c3820719a1114e00d84528bcb155c31d4305860a1c7a14bc2971d59071e0e386bb06b1170e2e189b28613076c37283090eb107a600386b31e8a179c30e909f0b3607a20ccc199034e04f22ccc0070d66046c77885e5099e13640cc85990e664142402c9ab07ce26ca401c10500b120060cb8efa8e2b0b5435985350a6609943ac861c8ccb149433242e38e2a29cc17189e6841310541048cfe8fff1e540db47fd9aae41ac70747fb87c203247c747f999861b9c37c89d50a9634f237cccc30df21b9a3fbc3bd02bd1fce2ca91868aff15fc3f947f58e6210b23f9c0cb04991fc604285cc8fdf034465d47eda0ae0f1a229c01902b614321b8c37108a51fae0908f308413082c1048d368dcb154c2ab82888b2b1b942ca47e999da1f9e8ce8d5a8fcb14347c747598c1a180c0bf847b05ad048e07281fb14f207f409191dc8b2b1d6465f42978b2a358414b8d7c81eb03d414147e39d26478a0fac1f507b51f865238a7a8fb70c6c1948a588fb31f6453a832d12911f463e88aaa88df0f2c1e3846f0b991f0654b8a650656254a3c2c7c10f0a417c54147d986520c9c4b1426984d20e4a3e9c9b9065624723e8d0ab14d11f3e53383270f1d1f2e5258323150d1f2682091b913fd1af64ff915520821af23e3ca6915620cac4ab46958d2a0f1a3e0d0550f091ef64f690ab142d1ee63dc829b051e37c23dccd710522351a20cc425083238b2134cf1704d11ede157822e8f6b08148b7434f805203d607a834e8f5f0f0c1f086408da715541d840f981f203d4369827e8aab15442aa43d38f5e0f4a3d9ca0d215627aa3d7c90312120f9c56a43e591b6281c46b83e511b101c676890630afa01c2348c3dd07b640340cb81a50d2104762f3811c8f4f13bc273853a87a70f4c483479ba0ee0f648164797a0ee0f1a3c9d16d1521106e20d8e628f1f2f7c4ae478b865629123c3ce2f20d635823c2c94112ea0c7c4a5478183ea0f823bec5490df11dee14d906a8b3b1acc2ce436982320da236dc44b0db50d36196834c804f065c01347798a121ec22fdc6a30bf506de0db8eb886ff1a841bf43ab877e0eaa2c9c5a30b250c160f68304897f12fc7f743fd83660ff239ac54b0e691ad624686b4881b03ec20641258be2049208ed12f02391dde56f8ad107ce2412343c0070d0d1dce17387dc88e311c41e3476b85ca40123b3c2e7054d19fe33f853c8ec73cec2404233a25e08ca1a7c0f903590cbe7078e151a3e388c0858e1681cf039c7df8ebc85ab14cc3598265065d0ae615c82df05aa288a11dc23b069d1d8600381de8ebf24744dc832b13451d764c58329137901ce03989b28a2b29cc2278a6889d713ac4ef406180c214523adc31d14ad1a1e0c386868eaf268c4e581ef14451d5611b8f488117022c11544018baa1002087c4cb021d1d4e49689e7065627fa3a3cb55199a32c2087c10f0922124c4b6473384ba1cb60c381ae8e5718b41a4c349035d1ca611b82c88e431ab432f471f8a1a07fa0f4c1e904351c760da83528e2f11ec7e9471585be0b944fe4713846e3d24308809b05111c46342865e8e1732f437ed06b19dd1bee37d820b041234ba37dccbd040a332207bc0f708211ba649386e90412081459546f98a0e468c2b046ef8f521d343d790f519751ba64938b35040e2e4a373ce5f19bd1b96105820519951b8e0f681fd060b249c18246e18d661624305859c860f0c1c2194157933a26544d889af02ae26b224ac9b91366125448e46dd800e05ec01c81488b270c3c07c828482a7054c2c940bb81762f6a327c2750c9d0e661cc8aeb15be12344b546d78d4645d2369c341035901664c980588d8f001c00b865a890f00f4203436b86d6121c8a8896287e7) (q (ReplayFast.packedGroup 6 0xf82364c34104f90e9e01482b5074d0e3e86d838e83ff114c0ff430d861a0fca35ec2f31cd9118611c8ff48833106423046639d12101c33181088bb312242ec46bb853e0f62275c17b1e52022a20dc0a1015600a21edc2bf20fd0c661ee83db0192465a137c319083609bc3c542f9867e0d04018426f85f20c9418c406194e22b34195895e806313ac137803100c113ee2d084fa89d700c4275826e8d6f23444da83eb13650ad606282b48d33014c1f0469594ca0c9c4a946919ce22a4a346d18d05ed194e4b0844b12b118ee1b1825e8be705d40b781ac871b10cc1c68e9c8bb33d0c235868d098d15c654c83e911e9158647488cb063a2382211c8e912260cac46543c188460f0228bcd5d1bc60a4c71a45038b46404a187c1ad061e03d227dcd6722de38d2265cab112ae123c55444c789123cea086c3130219106e3ad8a74882b358c8358e308627105420d84270625106e20a841b1cb51206126825e86371f2c194831b14c1108e2408421084638d2240ce45084e38ba20ec4bd1d3a0bda1f8cd6313aa38c2086c6d9021a397420b8e648783390472384251c610e368b28ec71d6503ee07d906686eb33141488cb886e745948748eb286930d241b982910d6d0dce6fc828f1af90d267228de70526358207cc0f905010cd64fd89f907d62352189c41d1ca10c262b88f2485a7238c18e88ce856f09d4327868306250aae1b985608363139427784f121461a62022c2b7008a06c430480070b121674129825905561b2483b822e856f01140d88609000e16242ce825905560aec3e982d3008a06c42238589000e1c4c304859d05761f4c12c82ab0f921bea155c045055606c422c845b03621824299825b000e08bc2c4859d055e0f1c403869123c50aae00380450a6a06c430885330d660c2410882b7015e041412c82ab0eba301a184c0450362184429a853308b61acc15d800704220adc3088609088e001c2c4859d20121f4c3f742b78362011430482bb000e1ba42c482ab0b3a1f4a155c0450362184430485350a66116c22382590d660aec00385890766167412e84c70d7902060408a3684f725741f3895484e3021c30a421182ce196a023c001035a011c062802881c300040d680870051020630787dc80f714941ca404584b601147d580e104b203a4022825901c2162c7bc81c91f56096c2c18287020a0844117907107563e6c4ec808100fe16344cb807a842301147d58c250b163de479d8101020a476c12c80e10b06084431e8a6513522a5417286ba8423162c2c48a1b096a421c1538211066a17cc76a421184a61f7415b8683055e022c24040e994ca2a2c4788a95151a1b6c4f740e1808a09647e7858301c203a47bf84cb0476309450d827a81d30384022858b1efe309450d825304b23f3c7bc8fab0b0608b41df80ad1d1224ac39989d901e2350c03d40e1808a162c77c8f7f184a286c129800701c208bc1e3869520ee088c83c82a70bb219cc064861481c30a1c0228fab0b163de424d8c251efe286c12c8fcf0b12096c0038583012208b41df80a3054e19cc074807b04c228dc27d82750df61e14184831901c206cc53a9027148903a629291af071901160d8844704b23094074821104e211747e98bc900b20114367827f0cc2350c24183f084e306c422e8bc9042209644cb80e9045e06c422e82110b0609c431e86bb135109c65e48c2504b6001c50d81e9044609c48f1421181d230940d883cb078e11745e482111fa61d0c1298007045e0abc04786cf0f360f6406981cf096508460d8845d1792096451b8107020206c414380e90fd2117408d83c723b6162c2c4825b000e08bc04782110556010c069846f0692140c2e186e70ca60f046768cbb0ef63372074c1b10b12096c00380e908ba0dd405081cf01a6478a1bacf9b17c2478a074c22d184a06c422382590b0602bc056851708ba3f4c5e480591cda3a040788d430c7618f43308483077e1ecc074856313761eac38283751aaa3dcc6ad463b836211745e480590b0618ec88c875f1c11145e00380ad0146058c057822d184a476c0d8858b0b1211745e481010ce6034c15581e90d9e3b1c28b42ab88ba30948ed851114360e5411c85250556052c0d5872b20a11be624990aa8c77330c31d854b0df1132604384c884e3034c339404584e234847158d5b1c2633b46d780d100890fce07884b884f7446413d87d91c1109ee1f9875f04f50dd684c89c50dcd01ee03d906b19be38443738dcb1c9e0dd2324ce291c5619247134803954a24041f38ac88bcb0c342f247ff87b212ba3fcc6b3000e167425c47ef931e26144c687ff12351af66a186bc8fd3000c8358b928fa7184404886a5054e16d425d44cd83761332352c6a503d11dae14d8e128ea71f643a940e99c32377c6e88e1d01d2381a3b2c089076d14162828a6e86e73ac41b9475d8eba26923b1cea522011c7e8098ec723551c560178035197501ee6a88d3d1a5a01ec6a946f98df21aec57087e884f735346d68dfc82ab0554189827b062e00a40ce819f00b91b161298a788cd7128c0584669800e059c7a445998a6a415a2cac25303fd13ee4d8891d134613ec4dc41b1831e06c21f9c6e71986194c283906b0fde0fca2a2c4e123a50ea6244840a8613038446242e3921e1c7c48a844b12310a361718299051a32e2171ccdb0516) (ReplayFast.packedGroup 6 0x8d412f858303de1e6c06883ef1bed08d629382eb03f9080e175825e83df162436c406f80d601ba0f1c507055507868298df0817f0bdc4ed8eb3086502de28886110396286a053d06f014d02ae2cd82a30bd5029e8f5904a803f007c02ec173016e029c055805d2136028405780bf020a025205fc0070c2214bc0b180be82ff08b424041758cf61c9200fc01f0a22017603581e0803f02dc29f801f00d602dc84d8175045e001c12f8221047e0904121821f046a05fc29281e1039639e402e81ce83c302dc79e91eb0d2105d605b806b213600e403581e10cc205d40b7845e83c302dc885803900d61aac252822f20b2001c79e86130b761b9437a815f037e097c290845f0482072c3d7869083bf01ac34841cb8cae195423d87f6825b02bc0558750816f04b405b4167868604e43718044825b1ab400380af095a47ac4638dd91f86197c288839f02ce08bc292825320ee0f8c0f040b78d5a129412d80070396078c74283fb1f8604b432f839f06de08dc0ef81ef015605cc0b6845f016d072e35684a50cc21b3c7a4807d02f218ac0f78253039507be1178bb313323a4a0f1c179095a1ab425286550a2208bc5d9858904a6072c749857d010e0a242cf40b78a2214f47ab80b7054a01120f0c6611f8604b41cf81df015e427c117879b0791077e12d8f3d23c5072e356825b1e7a06fc51e91e2838b144c03c407180e206b20d3cdb91a5e0a4c6cb41959e6a04320c8c4e909ca43020a4c0331fc63eda0a3c51105b504b633e8710822b16ac7a89114821f00b436640f7820603fc0ed8029029209c2075c4f90611037665686990405036654988f107d22a2206bc013003601ba066c04b019903561c48442817b0b140fe40a5936226b4246891c813b274c0f78a3880e727e449689e7013a27da038c4370c7101b61c385e5035d01ae12d807100d6041407f806d017a017c09a813706fa026c0018511012a066c88582d70e0212ac847807280db01ac12d80bd026a04dc2ee853e80d702f406c80bd00da01ac03881c5024e03fc05286dc817b01c40538071020603fc3ce40b3a0061ffa052c7610be501f633e86850cb501c60e2825b00e201f4340809b1d3202cc02f9053033614fc00180bd0bba144488587011e7601ce358892706860d1419f80730eae0294224841714620b6460a40bd826a02ce0e2807100fa026c0d381ab04b6033c0cc80dd017e14fc82c867701a901f6128905900e2096c03e806b00da066c3d382bd0a7e072c05e810103c206440ef80b3080602341c9825b03c502f603e806d038a035c20340a59556273c517855f14d101f603881c501d6071412d91d1017a029403e40bd80e2096c29f81cb038a3bfc06e86250fb602f423787e881d704f408a81170fc2065206ac5f50006422c063892701221af404180f30b6e34240a340bf827a14a430980b71dd502ce08d80f7099d02a616b86550511027e4d7844b136d02562098fd280fb03542034071827202a4038904b00fa01b4349825b0a7e116422d879301d6134203ec003124e0d0419f80cf1dea024437480830a1e16dc48f8b3a80e30944054807d00da01ac407845b08b2096c06b812d00e2001c3c987130af6134203ec80f08b602a409c8447038a096c12b80b3000e02fc048809f014a03540b1842f090e03b409f8a65033618441538473096e08f4798809512a62a44137810f0d5201f211ec47305760a140ac83990f823f6a05fc80f08b602a436140b3935202a61288137101e116c22c82570152111c0e2825b1e02037405980bd017e299c3c7838f000e19cc2cb87cf036a0b7c1a587390e1e1cf4393918b1ec62b1455a89d10cde15b411e840514650e3e0e280dd017e02f40ca838f04b6033c2a0915f0ce612c43e78988901f096c29f447382ee11cc33044b18f1e299c4d68f63136511ce23984b08d2b1a544f7480d80260da2405c6af0cb51b0e0e287e883c71b0c1e3879281ef07140f180f684db09b475546778cee35ba404c1d900b600a2402c9871e8e26323f7c6611eb6464a3e8c7ef050118968a39136876b02341da444597920aec22e40b789ca02da1bac6250fa108e611c844482a70dd4147829b19b501c6831807109de13d40a947efa26609ca3f4c25b0fd11e760e2876101b9051e5998b59028e2caa126ce87049a15fc8a7438f8f3a3bd41c747e99dfe1e4a3f0c00703211f6e164853e8fa7088c0b147cb9daa0b041ec47b98fb61f8207dc0fb07851e062e883488a2f1ee428b46c98b563c52139c6c904e51dae08284b683633e440d890448e3f04c401e8129020a19aa17cc34305f20164603462781fe0602124c2490c4d1b1e0448780863f26144c7831f130d13fe57d891107d22c4214ac2950ed513b68518d4285d3159c38f411d85d20472218c1dd08610ace35582b2897f00f427642b189fe0ac219dc33b097d0bee14782fa8ad71aac36345698ad215ac37b45e98bd23d0a281c7431a8505ee0a4817a84fb03c43a1850304f917ae85187430232130a090c4f10bd604820c0c1ed124e06023c5ca0513d20c7c4f14785859a07a23aec21d21451d6e0dd911e8e6733b466f841f19c91cae6f28e3b0526357a2bec1ab0d263a4a2b2c5651a490e4e74983dd0afa0e4a01dc04f00751c4e0cf815307b90c661ef8a7906311b9e2f48f1e85a70b4c47646d9856a))) (q (ReplayFast.packedGroup 6 0x29a2088c57705b61b2a05ed1bf12ad02d612c809b816a093c04d40b5a37e255c7bf8ab1016a3e3453440b5813602f455680b521a22aa205ec73b0f461cfc39b8739231201ac00681430c42123c7c1897f072e0f7c27f8697016a22c45408af9066e0cac08883d11ffa1e642e98360816b01ac2b8409b813646247bf91bf00d62ac44e78957155e2ab405a856d03661a5c2b890d109962aa40a18621017a29a43e383fc817b462455786970c862a9c19d8fcd145d026e03588f480074164001405980d605fa001c05906821a4c0d58345000601ac8c4822f20ee0f1c3f140038006026c5c9805906820d0c1a2833f045e1e5c4cb409b80062e5c02c8341068a0cfc04d822f20ee0f1c082823481371a241a08343068a0cfc17b806b0c26097c7a487c88007000c02c820e80070d0c19f809b0006184c15282f6800702f4001850f04ae2cec59a82a10e061d34880800284af0164001892706821a4c0d58345045e41dc7498bb90f6a308c12b810b1821026e00183410686026c804906a813702f40018135071204e404d438996762d6414d842513a902f600180bd124d0e1e2a581e28707307c3f2437d8a4e1faa1a7c6a70e390cc60da871a862f01ac06c818f23c50196068802b0daa1b7c5c58064861f1db438c859109810c2603589fd23120cd217dc059097d031e0638636857b154c15e42e98d120ba217cc0590a5d08f6345823c85db014c19840d58bda0352124c053049106f60de806b0eb50556003815483b714443ac40e183b60382067c0cf08990ace31682b285d3168c18742db8a4a201a16bc7b90f150b562538660836f06dc3ca8a4482f7001c0df817a858b0edc36383b084fb1bec6ac4273888210fc2968390849b13c427e422984521a843518a6e84532b1c3548a72842729bc1f58a7083bb46243484199809e01ba0b8c1ed124e41c4029805702e105e6743857f237a09320b3c6b30c390286079892a80b301641a2833f0341020e82c804480b3416434086890142196c0cc809b0b060d041a1868f067e024400185b5010619dc0ee861d20120a9c4e2805905f227f437f8c2302f22f3c757816683bb00d449381dd0e9e1c1450f8ea9040e137409a815283bb04d478787468333249c0f6813720b204e402241679d7a126475b8c8120f22fca050c06b068a0cfc0b386130142097c49381ed20de0112050c1670c2602820b3c167033207740504199833207761a18e7b124e07b4347833f054a1a320b3c6890d020d1419f813720b2059c0d0c06b04bd02860668ea30141033603580d6814301ac0508f9b068639ec09b809b21361a24349868f045a02440978007007200a40288ff51f8a03341d5892b03c2156c16a40cd81361a0426b8689034211f4003802900a2249c34986d920a6000c04183c30a1e0ee42a180cd040a1ac2066cbe5180e2fd417d8c14814304dc097812700d6001c01c80ff02f20334340909b09ae02bc05081cf00a207bc8f140cd82da03fc25180cc81ef19247048e050c8a381a059c06b156500560578014810f021c09484c3020603fc06082f5068201ac003860b04be0bb41d94087820603fc059814d068206fc04380cd01ee100c03f8dd881ef03dc05981051ce6089207bc1bf0682053405980ff0206088c066c0070382084a043c103020a03fc059814d068206fc00380f7044a09cc18a8ec11cf60a043738671019a021c15a83830cca045c0ee83e2819b040c08280ff068206fc00380c104520dec1094087820a089408181bf000e021c3e98382810f01ac4008087019909ce1a086850e6218cc0544225829a09f418840f7820603fc059814d037e0aec739858d01823e4a059c14d0682001c22d8459044a03fc08281030c2a030415a827301660ba42078769095e1aac79582c501ee014c15d87d084e7089400380ff029a0d0430a8103056a03048258105027204dc0df8f2903020aec02282d704e61a14899874306290b5e33c822d062d09ce139822d06c908960a68341037e001c09580ff0206185415a82d702f20b6c264822520b2005216dc103029a0d0430a80ff018204140df836504fa1f9415d42d7837e3fea162c6b306821b3c32a85bb0b7e181439642bd84861602155cced05263352142c50b0b7109e6147906a84e3152c7618eb684af41e460941dd83ba41e4047834e824309e4090423d8cf60b04139418588920fdc24281851ecd08d64a98a4f063a2992108c6a305ca441206ece87201a03720f0c18f144907162848144825b01ac099812b0cd5043e29f8f57008902f6068854e806300c46d180bd19b6352c103905922de37c205ec1e10062368c6a580bd040a04d46f040bda2de352a01dc06b235900c66a5803104a637ec01d81c508a237c201dc0311bf600ec66d8ded1a9600b411f8dc90a96142411887450e9e1d243b687051d5e085c75483230ef1010e3b18218807737ec0188251009e08fc6e482311a9601bc01d80371be2346c87a8ea5043100c601885270ece07f2018c52703fa3d1429f8f9319b616242c5858303b2149c7c78043046a346c6a58dfb0a1200b412c822d1bda37242a581e31be2144c108810f0416378405e864d025a00c211acf9319b6352c6fd8509047a3e3c11a80431bc2082c06886d0847b37ec118823f1e42372211ac091045e29e46fa8f8f0036003c0358dfb03b2) (q (ReplayFast.packedGroup 6 0x14d4359800700ce1564117408da0a60f1a014c2b500520234749432f95460f82174c06b23650af68c481ea854706e4105428ba066023604681ac84f31cbc35585c10e49085e34886cb23c5084600983b284171a741bc83c483f329e429583e083e7096c1f641eb80d62a820e3c25905ed05fe174835682bf01441f1414b86c614fa032c06511fd04b608d81f90885039e1b181c70a7d015621a8ee508da2cc402a8402815718441ca833b0a6e0d0429f40958c22412c1ca85250a46171c7bf814a811f1bec105809501561bf4145808f19ad02ae10586fb012a33f414c870a812b412c8378cfd053202548e48cb6812b149c67d8ebf0dfe3abc04a8cf9077607cc67940958a263a4424c408f8a4e1444003859b02be0a8c04a8573226d01968058aca808706f41d6894e806719ec341868b20260e62016c36302fd00260048ce7005a414c707402d9c4600b42c18033045a355c6e78035070d00fe744847c8067347c0198e230a0e0db40038e031aae44040f1877b0ffa09e43a485431c4a377475784b70ac500b60048ce703d6442c70a806b1aae43d43a286c1005a093c7818f931b520e141e68aa0805b0db46ab90f50e923abc3a2876d0ffa388c035825f046200b41168dcf1c06152c3bc8323042d00b60f5910b00d6097c806823106da1ff41438e231a3e0cbc0218dcf057a023c2b3846f04220a5a015d1891541002600491c91c46002402f81eb0dde1fcc03c822d098a26ec7078e031aae00b400487fd1cd60a1c147864b1bba44d4710400980be00247118d1f0056383c78780650e9d00266738d57005a00241168e031b9e388c01f8e250f12191c37f8eaf0ef100fe6ab80091c4614241168dcf0a96380c01f8ce7005a413c710864b0ef204b43d587f30e0a149c1768ea9051e02ac6ee400981ce347c7118ce71aae07ac00480790fe5039e07384c31a3d039e71184c71c2e339c015858301a2039c2848d56898f096c67381eb01a22344262c0070fe6094c2c585891eae149c79884bb0fe9130e0f590b68557142470841db8a263d5a0ecc2ab1975025629381d903b602520b9c173045d13062d585af0f7912fe110825e896f166c14385110c7a0ca419685c90436183453890cd12bd04562278114895f12bc25b44bb8c06103c186400981a2142487d86d10e06002484a44b9800e1d5218ace87041d0bee11b83b084c719e418a41f980d6001c7788f1f00a23a8c131417382e60bea08ec1f9023901fe03f848687c7012c1f144b187c206942214441a25211040d283ae874f001c1d340b1807a02c2257cf69096512ae7bc845c894b11940ad44a38a16467a0f7c1ef0b99127e3b986a489133ac43bc427b84f623221b0c51106c214ea0c3c007030d0036006879e860b00343cc41ab851206aa150c1030541092e1258304890f04a409882fa86cb1f241b28752861b14441c7815e815702ac186448186c214f223ec03900dd02c6058812902620e4a038c46d00e111ee34182e9059511d68ed8c25000e286c2888fd30b8a072a21fc23f20ed08461448095812a172a0e6c1b90421011e023813900d646fc22d8457020a07340744273800e030410f8272887308fc27541c38592476a062c007009603140e74047808e070a139c1630359011e24f804704e60d1c8df806b020a46240744273a37e3c0c5324047887e046c00381bf087203fc081816f00aa0ad4023827309e23d0a239c67b1df110fe08d843f0bd2110a0b3c19b0bc2059a158c11b037e0a8401c8ef083cf199c15b82b10c9d025604a86ad035504b62848f7b03cd000e001812c88cb000c26441cb8006072a05bc003016d117e001871e88a7000c243406d800601b2054c003015107fe00181fe88a3000c263444d8006176221cc0030be510de001866287e7000c1f943a980060ea2070c00301c1011e0018046860b000c1824269800609a20edc00303b503d600180f4885f000c229442380061b92207c0030aa9101e00186d2880b000c3944403800618521fdc0030c0d0fbe001865c87d3000c2f1413b800604ea1e8c0030a190ace00182b28003000c00043bd800613121dbc00308e90ece00184388763000c25d437b80060dea1ccc00309710e4e00184a28723000c244438f800611ea1c4c00308bd0dbe001840686c3000c1de435780060eca0e0c00303810136001804c868b000c1b742c980060b22144c0030511074e00181d281db000c07641af800606ba0d6c00303590d0e35c865080e3000c038434180061ab431683bc867f0144861433b984a286a186c2a31d05090e01c8e82847b18bc2fb41a983521e4a101c003025e0702063c1310406090c0018619053e0b241f9862f00060a7c078823d018e0fcc3e5806c8487080c14f8619048604d411680f1047a0cfc15e8eff0c75080e14f80f1047a0cec03583410486080c0018589061a0eca1a0c29f00d6162c1ab84130eba097a19dc29f06760d5c17b433f800616243fc42438006087412183f286771744063858908250a960d981b500d6239a150c003037e119212bc38122d1083e2bb900d0ff5010e28380428357000c38b40bd8a26442a05ac2471f1d026e05e80b50136063c22b844723123dfc8df806b0356244448688d311d2108c88341aba3122abc04d818f08ae06ac2ea8aa6835702f40d980b50136063c22389ad0422) (ReplayFast.packedGroup 6 0xbb40768393035a1984138839a80af13a40c0866109ce3e3c00c801b04560a0c1178057070609c4035817080af05d479884e903023e3c00d828300ae0b2c29382ed0326074a03bc077054e19840c084e700d6067411f83bb045d06767c7801902e23eea03bc18116ce46a40c08b6700d60604273819d00ee08bc129914d174d067600f907103073e3c0bdc25302f50606293862f09ce15ac367853e82fb179c798417b8a7e0526128814882e74314026416f9f1e033c00c846e82db18bc30f91a70ac20b4c2fe87c30e6e118c0c184851199058e00382370511005e00b8f5e827713c427b84e9027630920afc29f07e50566307806d059d053e2de8a32829b162c1864149803e05dc330862f0d5609ac08184a702ea066c3988149047e091411780a3080603bc0ad4149893e13b419a413d88f610b2090c06b0eed00362c2863f0019045e7ab8f310d6604840c3842c82133de40d4405383f6014c0fc410383be03fe8c4853e81f319ec2f384aa81e329cc195896081c3038407f80f1157629d48c48acf00d6240422585d5039a26e2078c0ff231201ac24580f12296194c19580f911ee2ae42d582a281f30de479640f18c4201ac07888c9129225844ac893f0d3a16ac82185d5125a03e449a81130ee217ea07cc00702320b9c3278275058e44f434187bb03da041c080892301761b644aa40f180d603c479680f90f0629cc47f87410d3a0cac8dd40ff88ae11cc77140f99e5a1dfc3b783f70b5610a2078ca6b157206d4195838481c346dc78140cf94f2083a060c0070c16167205fc419057100fe000803e817b07a413f40a7850e13b2045c0f100020422043c5910522191c14240818d56170426c40699f1a05f47c2404f85ca401a019d1db1eae0202000c03300d6001c07f8103009e0ad40008259008e02bc1e940338066013c000822f13320d8c12c81e4809f00041278105009e06740b9804f0066000412c836303ca022a027c00103a6039a000c08700d2013c31380010066041402381bf000e094c0d880a709d639e427784f7027a07f48518408814f189c1174087809e189c035807789b6097a034c129009e189c00080ff020604140df80691d161394273818b087205ca034c04f0c4e00041e5804f054204a43138047037e01ac03481ad029e056410b4069809e0a840948139006603fc0818105037e01ac0cf80c103160fbc1ed91dd1e8a03a2027c04f01fe040c02381bf000e08bc0b6841b015e045c0d682b50351013e027806b008e040c07f81bf04e605b40a7825300d205641ef83d280d301a483780ff037e040c0278273000205b41e54069809e01ac023810301fe00040df827302da053c129822100d201dc32083c907a501de05e900c80d306fc07f8103009e09cc000804702da053c019810502ba0f2c33b866102b20b5c1d08d231c7238c403b8148809f08b40df800109d6013c2ab85530385013e08281bf000213ac03584bf0aae1c84154803309ee428c2a984e7020605ec83b80471a86013c0af81a2809f415c022400182de041407f892b020606fc003822f04e600041e883ef039e0464232400180d6041407f892b037e05bc081822f04e6097c0198047000e021c2b982270aae073c0b181c1000206b415a80a7009e0fec7ea404f89ee428c117855700d6097c83b84831e92038407c814d009e02fc17180cf063634647ec81a70e5603440348cf0829b053405f89be829b1c0435840f9809e02fc04b40e182720b441a487b3009e27f426080f8814f01ac00380ff020605bc0df8105125608bc0438227038209cc041825e810f01ac08280ff125606fc0b78103045e09cc12f84830066011c003899906f6074c2c683e908060114053906f2012021c3f9831f1009021e804809702ce086a019c06b000e03fc081814d0066074c15a80870c4e09241174087810e04140c0801f00660bdc07f8103029a04a409a8139008e06fc07085cb2232289407c40e19fee03841c6418180d6001c07f8103029a00cc0e982b5008e096455040f99afa342c73481c51b8500ce07c814d010e03fc0818105037e001c019825906b219ec73b8263039e0f441198413050103e60a680ff020604140df80c114c61f542c6863301f100ce07f8105030200cc117418180d6097c0a680ff037e001c11181cf03820f440414033844a060401943e395922b0c2428ab0806703fc0828f5300661f72150ce87023603fc081800700b614c415a82a083cf079c32743a78aee0e9a062c0c5100109c68f587ee83ab075413841b1826a06c21ecc781052d0f36003867283c3111c0f041cb8a22072a054c0a91fa50f161438502800700f400143bb80d6117a163c275058d0ece1d183188733418c743804483cf17bc0f342ad8c5a0ab21c3c26107b10e162d5820a86f305f47c64345a39201120d5c683035605d20accbb3045d023624b83fc809f154c2ab82c8809b00e409a8137025e01bc026834502ce0234082806f009e0aec0f482a702b229fc117408d826a04dc1a2816700d60234829803900de012c8d68127239a04bc06b837b032a2a2a1a2c03900de04bc02685350a661acc301837909ee108c20783450d0e007408282a886f314cc3598007061b1624186408d807201bc035812f009a3a8c82985330d66001c04683790c0612ec207857708e10de609a808d026e)))) (q (q (ReplayFast.packedGroup 6 0x2a2c23f83c6823312241bb410580561b3a07dced70351035e01b81f2815f01240d48577009a00dc19f84d0809304dc0c7401584b6096428285c30b0600543598173009a0aec26c8bb90a6614d405786691006012416c814e809303dc1df84b307ae09bc7038dff1c0237f41e78048802b096c12c85050b86401c17291db184a064c12d8ea3002a2ee406b8007026e080c524840d02a203ea071c2590065029611e8a52813f01ac0ee408d80d6052c12f4063808e1a8c1a3891d00c6187c046862d0c5e294405290ff07f9023648e834713721d7c7c68fad01c5018e2fa8347011a027c4c482e700c6002422b89af1e2a169c2d5880b1371027e023891d0372072435182e10b5e1b6c8958025127626bc39d89b10cda115c3d1849d069a26e2046c047123a06e40e486a30bea0d1c223809f0be204b416882e70e3626248a9873d0b5e0c9c0d78723053a1abc130808d05ba0c1c09f80cb03a503e631180e2811b24744d1875f011a26e2032c53f006708ec003825b146e0b440318a7300661444129806514de141407c80cf17921f748a486831e9204140ca8a7480cb0b44003803309ca144c0318a73031e115c1cc86bf031e115c5358a69008e25240e483431fa229b453a80e1064a1ad2031c06300d6001c11d806502322b1c8038577152a05b4007801b01a6032436c8ab91ed20e045608185155d05b6080806b200e041c1d3411980c601ac0328a3704760b4417289b30b8626a408c8bc907661b141364119935e04641b38e870016011208cc0f9133a1b2c1d189b10fbe26b207cc119222e0c54163406580ca0b9435b4063808e01ac0d68a3705a208ec0ce81b105ca26e43af89a9008e24747c6873b0f46026c24b80e300c618844ce89b10c9e445c13a849b01f205b20d8c1b9008e2b3c07889610d3a0d4439f86f1152a026c24b81b107f22b020d8c06b0686434480841ad9efe2a5417289a8833b234417288fe818b0314158406991922394480806911f102ae000836a80a701ac1c44021a01a014a008c021002202aa0cac1b71291064e512845d001106461028cce8307476c005823880e3276c03884108303144c29e417b85da0dba0b8c59121260c3c7d9416d89a6135433d913a82af035c1c48ea302b505368cd87e6828f031c117410f849e0d541de40ab843e1462016c40f078d00ae015806b0a2200f40558079021e051c03785cf009600b20a3c511015601e4087802b0a76004c03d880100d61484016410f8a7e02ae015803d20de01ac003807b0a22162c2c480ab23b614f4087833b0902149417c80d71d46072c1a081ef078502ae000906f000e180c144859d213e02ac8618127025e012c00e81ac815701ec022825306f900ae003807b0026144401585250a7a1834055880120de051c2c4804509761a6a0a3c511221600aa055c525009a14ea015c02b20de001c03d85110b9e043c30686030156149c03c864d04a6427c1be40b780d600e48d940ab816e00ae0358ea301ae14442e79053000e004c01c812f00de1b641c4804b0056476c29e853f0676148c2c58341015611c4203402b80d6013401540b780d601ec0098511100241bc02280b7065e2a8205bc013231219d40a340ab8fda0f7418b407b8c2614fc055800700f502ae00f86ad029a0b9c12c806b000e184c16880130a22169c8ed853d08ea1204292834107fe18bc2308a2506ea042405580b702ae239403a88fa829b184c28890ed0a22096430982f7023219fa03dc6130a22171c499814d0a71004e009807a8153100c080815a80f704dc03580a90c22111c28885a700f60e548ed853f021e0cec2918521049a1ab41688341073e11d4143848104b20f0c1e584ab072e02141dc8f7f000211e41fa83750156042420a80b702d904265638a7314aa3d944b040b78bfa07dc3e18a6d14de25243c884f2815712a42fe87c50e8202ac0fb8331119102ae4a68a6e81530e5430885c70c2202a429f83950c22148427a91db09e202dc2c5810881530e5427a84f10c22476c03d85110a7e07d41a082c4812b025428880a90c223a1408740a9812a00240548a950156113c2258a911f562a32055c095151502a604a8ceb0a22412c306860319be02a467180ab21fa1df43a285830d8214ec03c8525198e42cc67040ab99be0024210841719d23394828846b06ae0d82054c0952096337c0048a8b0842105c6748a1d19c9025683780a902e1004e7d78095002602aa0b8c3cb02f60efc0b8417b9976338c66f90f50e923abc3a2876d19d6143c1168e9520d6337466883231e3505c66748cdf0a2233ac0b8842100121844087417199be141c6748cbb138e1d247578cdd0c961ec4076c22d19a102a666f8511197641ac143810f0b9e18341c780a881b7143c15540778a4e013c29e4057832a03cc086404f81da015c03b85130302036c0bd82d50cc212840ba84e9054e07a40b88277009d036e117843f078d013e06d803d0756202418c91a90266099c7fa8a250012141402785c282f70064051850082e30604293801f02f607fa076c0570a4e0bb43308181003e0b0c5b38077094204c40d680ed094a08bc051827080af060c0b88056830713a40c081910506006c0c14191830213a42768175003e0df41298251047e08bc7ce82011cfa41c480682d507c905c60988191058608fc11782510a4e) (q (ReplayFast.packedGroup 6 0x3682c8cef19f6009c66e807b19fa00341df8cf30a92143c01a835d03a201845a383770b6627542c387450e921db47478eaf02723a541168cf70b5218fc2d68cd30dee1eb483a83710bb607c405d400d8122120c82c8cef19f6009c66e807b19fa2ce402e8cf30002254c116816919a61bb43798707001a0186212813919ed00362a4850f006a0d740e88b4706ee04642d989d50b0e1d142d4820d001a146c37b405d80f633f4042847700ba15440e1405d933633d420f8a8a804f009c047905919de0a646d64027805633f2012c02b04b2009401384a71f4e017412d90712186094c7c780451f8e1b3c25c8175184a0da41dd81c6804f1b3c02e80250d5a096c25c826b066601dc0138045006e04bc0ab402789720244012848300ba1b3c013806100ca00cc114805d05ce01d4537894914e6288c28a809906fd01d6012848304b6006c47d807511fd0196114825b11ea006c5344061897201dc0ba86ad0b121b3c0af868c804f24744db89a30dae2672012c02b0cc1008e03089008037006c0dc834700ca00cc1a9873d0f7e009c1ce8065068e00cc00d86ad04b6401c0d485c304ca008c54f844f00ea12140fb8a9d0b4e0c02011c01b04b601940dc834700660d4c39c873d0f7e009c0d485c30236309438786ad07ce009434585790aea061c0118f5f23b230741808a3303da047c09c82cc804b0f9c00d825b000e01940dc834700660d4c39c873d0f7e009c0d482650b86046c38786ad00560c04873808100fe12b413d80250346094c03b8f4900461a0c8ec8773146501fe356830100fe3b3a040c5131eea08440c1407f87861fc41e5402784b6009c7bf8a8b151a100454a4027a00e09942009000803706e41a3806500660d4c39e87bf0d5a15dc040862f0c5a009c088809303c20ea403f83e113b2006400d801f02b6074a03fc02b23b60d1c0cb87651fa247ac22e837500fe4164189407f80fe42ac56385d51569024e08891db0aee0d1c019809307c2065c3b28fd10325024e0058525073101ce04b8072804f01940dc834700660d4c39e87bf010218b431786830056001c2bb813b0e7e1cdc08d86610906024c04d84ed13ee27847cb8601072e0fd418c8f1f059a0004013409b805602043178683000e15dc09d811b00ee1e12049c6ad005601940dc834700660d4c39e87bf01021984241862d0c5e1a0c2bb809d05ce007c01384b1089a3c7a013c347088e115c04d8093021242ac013409d80ca0d1c040862f05ee094c09c81248137111c1ba4093888e115c03f408180563d2203fd0ab0bfe2b1a032c6ad000e01942bb8163080a14cc11b84d90cb2416406e80b700890196032918904b61ab400385c30a6608dc03f83b105121964164813b029e1364205826520b20b642a2407f8ae615aa032d1890c5a01940d484a11d9e16ec2df81870565019631686ad0aee0ab414486590592412c29980af09b20374022406184b601843599189152e200c01580651ed20e8c12a84d9022101960008ab100c246240558ac304b6200c4dc89630966094c06782bb1472027416c8dab004a0bcc4ff406183720d1c01983530e7e1e4454b80610002258c567834315920dfc558406183720d1c01983530e7e1e445678ac300c22b2403287d71561019656183e300c32a5c7e7896300c212345584061952e3f3c0dc834700660d4c39f87370e7a1dd4567809b031e111c22b8abb0f9a0fdc12b80e080832a5c54a88f1151a2a2c22586c8804f175c51940238b4a274200bc041231201040118aad000e2b14032806b00fe29c45508027159a1aac00f895f0df2111c2248ab70236035426c87a7002d009e0328ac500fe29c476f873b0f461cfc39b86f10f221cf43b7806b00822a8434888fd155a1aa40118007092213342238449156e1c0425e838b07ea03144af8061004e27ec2d8834d02d2137c21585470126078a032c00100820d8c032407f86c60102032cac5155a257c249806b11fa06ec53886a90d222a840308f4706a2111c224873f156e1cdc01389fb05be26d2013c0070046010425e802707ea020419e8acd134e25fc55f406194e2257c0208327063a018405289fa80832ab4565800112be052c5388041158a113c24986f91ec63d947d28a3700c2294c0f389fa8083052c032800112be052c5388a93036a2b2c3518aad0082129c24d8acd00c22afc2d580b88083052c000895f00462ab40208acd00c2125c70240419efe2a4a011c04105a22ab403582f105e60b9c47e8a71159628d40dc871b0e7a1cfc39d87750f221e8c000895f06fe2a4c562808d00462b3403084970b5603e41058a5321d22afa011c1c9155a008c28f8abf088e115c0898ab680830104000895e808327ec020832714e20cb4566832114a601ec2714041955a27ec0ae81351d1204e403f8091152608bc0588041005602fc1e080f50692145c2128ba709f503d68b2837301fa1284059911909f502c6098812908ca2ab403588fd026a27ec1b78e83033e09040598acb0b5e15947ea85cb1e7208aa03fc9fb00d604c403f91110056097c68c822f033603d203fc9fb02ba2ab403588fd036604c409c81291d120b4403f8453016202b41168431033e0c44529814102c21bac3c6873b069629c4781836302a2043c5628acb159a3e048a887d682a30bd4175818881eb090410e80f4825b) (ReplayFast.packedGroup 6 0x1ec012811102421144086401d804a007418c80410351007600e801e804b0074014801f0d8a083c0124029804a001401480950f6d00a6825858b004a30948ed825900f615dc0018131025200d401b80d31516043407983b7005217c408382f6806f015c545403584b200947f68a1903a6022406483d5079a292405c4025800a159c117402382a6003200ec03900de012c01d804901f500561178005803a012400e8135004a008c0d4801d00be096401a800506da0052012c025003a462401181a905e6414c00ac02b0029009601f801c8047035c00ec00304a60964011801d045a033c01b8f31057e01ec01285830002063c17382ef03461d4c0ed80e90b5a145c0068e490e6a375201bc025031e03f2011c259003a01ec01280910b06063c000804304de0034011805523923f6433b822d006d01564d1891d092a0c0c4ce402394ea2b2435480228087000402191c9003a01ec33b80250ea600342c1822d006e3f64719916f1ac900de02a8145006d01566c487351b61010e00e82f3184a01ec8e482870002063c01280550086040435d841106d612cc3c3841907e1010e00e82f30002010c168802501e23ef408a87c680ab0074179818f004a08a40118a74806f416469f87351ab9007601b801d006e0d14028c6b304a63cc42f3802b0c3900d60748035042900de07191c904a6011400180090246078201ac2e501b9001601a805100c600142c18001006e34747088d4f0056384c02a8ebf0dfe3abc75a8dfc806f00142c18d4f01b6384401b803b1c160d7c1298f931b4e00ac116851d1c26372c6fe854b03aa0a540b8858f1bb603ac7064005800a04dc015810307960f1c004805d034200048d4854d1dd213848c5405d83d6017480640059a9e3844015822d1c26372c6fe854b0e12001411880e70341018e01a804901fd01561438243041101468298035806a416466f403599d60db401a805519d232ec028807d084e01aa01ac36d0069015602a808119761c5467689c70e9e1c1419c800c80ab02341b68063010233b465a80551e3a04b43a58cd50f42021c0064063814232ec14389d500ab0154050906d197501560408ced084a002465a806319c6042c02a8ce0811b0db4040873280c70db465d805100fa169c399847f00c501f665d806522dd00d665d808119da337c01a8ce900fa1ccc83680a080fb01ac65d4035997600d4076406b93aa0a6c006406380d641aa028ccdf196a01442c1802b19da018c668807d0462023203ec2191e161c343b6874d0f4a271c2d8877880c708fc0464051997600340288eb5010233b2028ccdf06b61ea2027c04100a24744020918900a204e47818017008e0b440e4807d009e018a03ec95314ca0d3c39e872313de2a540a08143149e2a3c24e8a97070e037a031ca6512a6005c03b86950d4e0ff2028c0410272063a020c04108b6000c29f40419f0e01440238fab1e0619d402084b480a3072401c8053026e3be407781270072072433e8063017e0144014406380920362020c1c9093a46245458a65008201dc54a8a3705ca018a027c4831f0d007e8258044802300ac00884b906c605240d0401185e600ac03e801101c200441b181a10056186c0a4401180561aac13581770c5618a403e801f0e620354059804f002202742e68096813b40347448f43097a276204bc0b307be0af2038c68b00e102562bb80c0810301ec04a407584b24442038c67b035501ae14681d880b7059c6124043812e06f403580428043084c04040199cfa0082001c13720b204e40958133008a149c0018319041e033c065839900b639f406185f11d560f340bf40038006007409b90590272011429381330256000400980710202041c0c591db184a100c09f807503520ed44a98fb108ae096415284831e76006404e8769046a0594375873b0066254c152834b14c9027600080a90d9e12d200cc5270032165203ac3c7051611c2038c13720b204e4022852700023a242ca4003800209640128003014600f400e813720b204e402285270266004c03a8101079a20240c583d1041e0a9c038830b056e1152038cc25002610bc1a1845d01d2085407e80dd05ca03dc03881e880eb000401e813720b204e402281330a4e05ea00ec13720b204e40228527026604ac00091890c12185c22c85351d0e083c0d48075015a094c1c18f8f0176007408b4075878e103c145809d08e2092a035c1b900e9008e0358022808301ac020406980d601a2084c06b04f503f6035880281f301ac0a74007800e056207ac06b042d03a603590068053001c014404380d6010a033c00700cd038600382fa81bb01ac28240d980d6036206ac007043503160358334817f001c36c40bb80d610da05cc06b01d102c60358264815f001c0fa40ab800e1012052c06b1d45027600385de8137001c3704099800e167204bc06b0759024e003825c811f001c0e0408580d62352040c06b11c901fe035890080f301ac468407780d623c203ac06b1199013e03c802b009d0196015806519da06446624065a33a0532030c04900d646cc00a81a880bb00e401d4035806a19142138118804f05f41be400d997a4164677803519f6009c66e807b19fa003467c8427094619143a581190f42334c23380c719ad003682c8cef004e337403d8cfd001a017466b829320d50176013814719b9))) (q (q (ReplayFast.packedGroup 5 0x24b44f991190bf23cb2019c5f5238227bc86889f70062190c4f34031805a00841a380470ea624b42479119054500b67bf804e80430084564802d23122b3a016c5f50011008603f83eb002d000e0018020802f000c00b40298006027a013c0030205009600189b4803f000c184401d8006016200dc00301890066001819a802b000c3d3400f80064742005c00302d50026001853e800f000c0d04005851e00c2001c25904a6002400580070006007c00d800508ba11142f881db02de0d5a004c00b001e001c0018008801f001c001801f088e094c072400b8b1200ac00382531e62002c829803900c1002e0418007a0b20964000801f00f6001c001801b000a0f2c1e3800f00160e8c23480fd01d2037408480f901620cac20c843c8017006c00283c70016003e00281050f6d002e00783ca800f0b9c003400980660022003c0070d8a006c0028003000e002c2928f5f078e0e5c2c58589002a007c117825904a641dc0828019008a0b443e580010ea6003400e802505821d4c034807301a23462012c06d0d1900762f8806d0865006600d8003000e14940058005078e094c1179077020a06341e5801f000212bc8814007800600640c085230aea144c0ed8c25002a001c1cf880d1d15001e12c858b0056000c00c81810aea144c0ed9053184a476c00a801f000e03a40d1821501ba03f42d683290b41001e00d8005015e0f841d181a5000e08ba00cc0190b12006c00283c700e20e7c3db40198002000c00a858904b200cc00d8005078e094c11790770b1600ac1e5801f0ea6446425987cb1c11005600181c7003e309401583c5034615dc00c80b70105000e2c48002801f007c2594003800614cc29a800f003a0b24049801b000a005481687ec803b00ac00f86b300b618742f3801d078a068a00ec01f042a001402680511986019413c80fd0c8e09f2007c00f0c36001402685990089003e29a800f04a642447c7400f8a6614d41d880930c12026430d80e1001e18c41298026801f1824359801b000a00b2001c6b30aee14cc29a80030592024c012801d0052000c01285330a6a15dc16480930156026c3598f75001e12f41344029800615dc12a83e0804b006c00283c70006026c15780148007000c359801b005614d417f8067074a044200fc003031d00761088f748037013c2c58589003a0094001801f003614cc30580f505b61134220401b803e000c2c58589003a009400d825901ea0b6c226841c80370964532802900ee08a400d40298ed6007e825802503520ebc07a801f000600742c5858900f60014545810d072210ec7a183571ede18d44cc822e803f000c2c58589003a) (ReplayFast.packedGroup 4 0x43cc0eb83710e8a15a437b85db0609004e1438742800b00146a2400f800a359a006c0051ac9001e007801a800b004c00e800f000a002417a8011003600941168013002a001c1b2800d00f6081c0d38245090d0096012800900f20fac8c489b2800b001400fc013003b00ac0164005801e004c00a801b20b201ec03a80050a2e008c018916f040e069a002c01305360012009c009003a009c01a801b00560054009801f1e32016c7ff80a6803b00241798027002a007478c8033004e041c00482bb023a136c0518028803b00ac01380150ade041c099812b0806002400c801d08b202f42c9821d02f20ec41238154803b002415d823f003a0472019c0090056007c02d8fff0179009e0138033006b031c045803d045d00ce01382f1000d004e22380130065009e0738006803b0e4c1174015a0b204d4073812f026e04d401c81990056002402980150ce2067c00e4015819a029401c8137025e023c05280270056002400a84710ce20ba2019c01b052e04cc0958139000200cc293800905da185c7448201016a04f2019c0330012006415d8742806704e400d802b1a85000e0019189001100c626d8006805b0a9c6a1801b8036005a00fc02b0e61006e00f808500361a7c2fa802d006647044f7802113ea43442ea89f70062279c78182fd088e)) (q (ReplayFast.packedGroup 1 0x1d4000800700060cdc2fa802b0032002c82c82d10cee00441ec80130046145c1ae802f002e1f640108f8b0d4e003400780050c7e16a42d887390aba) (ReplayFast.packedGroup 0 0x7c09a800905de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23647 : (runProg 6 (evenMask 217) (s23647,get4 s23647 0) p23647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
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
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h74 h76 h82 h84 h86 h88 h94 h100 h104 h106 h116 h118
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23647 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4122 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z967 u84 84),(R (R Z5552 u38 38) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2105,Z6430,Z2105,Z2105⟩,⟨(R Z3097 u52 52),(R Z7635 u94 94),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u65 Z225 65),Z4546,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1285,(R Z5735 u106 106),Z1285,Z1285⟩,⟨Z2347,Z6626,Z2347,Z2347⟩,(R u127 Z3252 127)⟩,⟨⟨(R u76 (R u74 Z488 74) 76),(R (R Z4867 u36 36) u100 100),(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,⟨Z1464,Z5827,Z1464,Z1464⟩,⟨(R u113 Z2540 113),Z6851,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3493⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5212 u36 36) u84 84) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,(R Z6095 u118 118),Z1765,Z1765⟩,⟨Z2855,(R Z7289 u82 82),Z2855,Z2855⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4186,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1053 86),Z5597,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2147,Z6480,Z2147,Z2147⟩,⟨(R u63 Z3127 63),Z7678,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4594 u38 38) u106 106),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1318,(R (R Z5765 u36 36) u100 100),Z1318,Z1318⟩,⟨Z2382,(R Z6684 u118 118),Z2382,Z2382⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z555 79),(R (R Z5066 u84 84) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1506,Z5915,Z1506,Z1506⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6981,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3563⟩,⟨⟨(R u79 Z749 79),(R Z5256 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1896 u38 38),(R Z6200 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2955 113),(R Z7330 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3791⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4384 u36 36) u100 100),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u88 Z1158 88),(R Z5633 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2238,(R Z6530 u94 94),Z2238,Z2238⟩,⟨Z3188,(R Z7723 u94 94),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z335 79),Z4726,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1371,(R (R Z5781 u36 36) u100 100),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6760 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3318⟩,⟨⟨(R u15 Z621 15),(R Z5131 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5991,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R (R Z2699 u84 84) u100 100) 116),(R Z7198 u82 82),(R u116 (R (R Z2699 u84 84) u100 100) 116),(R u116 (R (R Z2699 u84 84) u100 100) 116)⟩,Z3619⟩,⟨⟨(R u79 Z787 79),Z5419,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1968,(R Z6231 u82 82),Z1968,Z1968⟩,⟨Z3004,(R Z7375 u118 118),Z3004,Z3004⟩,Z3861⟩⟩,⟨⟨⟨Z147,(R Z4478 u38 38),Z147,Z147⟩,⟨Z1235,Z5704,Z1235,Z1235⟩,⟨Z2300,Z6568,Z2300,Z2300⟩,⟨(R (R Z3228 u94 94) u118 118),Z7833,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4842 u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1407,(R (R Z5800 u38 38) u106 106),Z1407,Z1407⟩,⟨(R u49 Z2518 49),Z6820,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3395⟩,⟨⟨(R Z692 u10 10),(R (R Z5155 u36 36) u100 100),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6035 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7243 u82 82) u94 94),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3689⟩,⟨⟨Z879,(R (R Z5522 u36 36) u100 100),Z879,Z879⟩,⟨(R Z2028 u104 104),Z6291,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3045 127),Z7577,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4146,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z978,Z5563,Z978,Z978⟩,⟨Z2122,(R Z6452 u94 94),Z2122,Z2122⟩,⟨(R u116 Z3105 116),(R Z7642 u94 94),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4558 u36 36) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1289,(R (R (R Z5753 u36 36) u38 38) u100 100),Z1289,Z1289⟩,⟨Z2352,Z6655,Z2352,Z2352⟩,(R u127 Z3256 127)⟩,⟨⟨(R (R u74 Z510 74) u106 106),(R Z4873 u38 38),(R (R u74 Z510 74) u106 106),(R (R u74 Z510 74) u106 106)⟩,⟨Z1471,(R Z5839 u106 106),Z1471,Z1471⟩,⟨(R u49 Z2548 49),Z6873,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3517⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5225 u36 36) u84 84) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1808,(R Z6172 u82 82),Z1808,Z1808⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z7296 u94 94),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4216 u36 36) u84 84) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1063,Z5606,Z1063,Z1063⟩,⟨(R Z2159 u10 10),Z6492,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u127 Z3151 127),Z7684,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u86 Z289 86),(R Z4618 u38 38),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1343,(R (R (R Z5769 u36 36) u100 100) u106 106),Z1343,Z1343⟩,⟨Z2389,(R Z6695 u118 118),Z2389,Z2389⟩,(R u63 Z3274 63)⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z5103,(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1513,(R Z5947 u118 118),Z1513,Z1513⟩,⟨(R u113 Z2632 113),(R Z7173 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3577⟩,⟨⟨(R u79 Z753 79),(R (R (R (R Z5268 u36 36) u38 38) u84 84) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1905,(R Z6211 u82 82),Z1905,Z1905⟩,⟨Z2972,Z7338,Z2972,Z2972⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4419,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,(R Z5656 u106 106),Z1167,Z1167⟩,⟨Z2243,Z6539,Z2243,Z2243⟩,⟨Z3196,(R (R Z7732 u94 94) u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4758 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1389,(R (R Z5785 u36 36) u100 100),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6768 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3324⟩,⟨⟨(R u79 Z645 79),(R (R Z5138 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1619,Z6007,Z1619,Z1619⟩,⟨(R u49 Z2706 49),(R Z7222 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3635⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5453,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6246,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z3013,Z7422,Z3013,Z3013⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4498,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1247,(R (R (R Z5710 u36 36) u100 100) u106 106),Z1247,Z1247⟩,⟨Z2326,Z6587,Z2326,Z2326⟩,⟨(R u63 Z3234 63),(R Z7848 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4852 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1424,(R Z5806 u38 38),Z1424,Z1424⟩,⟨(R u113 Z2527 113),Z6825,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3451⟩,⟨⟨(R Z696 u10 10),(R Z5160 u38 38),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6058 u94 94),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2808 63),(R Z7251 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3696⟩,⟨⟨Z888,(R Z5533 u38 38),Z888,Z888⟩,⟨(R u40 Z2040 40),Z6311,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3056 127),(R Z7584 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4158,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1037,Z5576,Z1037,Z1037⟩,⟨(R Z2134 u106 106),Z6458,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u116 Z3111 116),(R Z7650 u118 118),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z247,(R (R Z4572 u36 36) u100 100),Z247,Z247⟩,⟨Z1295,(R (R (R Z5757 u36 36) u38 38) u100 100),Z1295,Z1295⟩,⟨Z2360,(R Z6668 u118 118),Z2360,Z2360⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z529 15),(R Z4887 u106 106),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1494 u94 94),(R Z5850 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6905 u82 82),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3539⟩,⟨⟨(R u15 Z741 15),(R Z5235 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1814 u100 100),(R Z6184 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2921 49),Z7303,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4242 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,(R (R Z5611 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2211,(R Z6500 u94 94),Z2211,Z2211⟩,⟨(R u127 Z3162 127),(R Z7693 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z295,(R Z4661 u106 106),Z295,Z295⟩,⟨Z1355,(R (R (R Z5773 u36 36) u100 100) u106 106),Z1355,Z1355⟩,⟨(R Z2396 u106 106),(R Z6710 u118 118),(R Z2396 u106 106),(R Z2396 u106 106)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z5114,(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨(R Z1522 u22 22),Z5966,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2636 113),(R Z7178 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3593⟩,⟨⟨Z758,(R (R (R Z5272 u36 36) u84 84) u100 100),Z758,Z758⟩,⟨Z1918,(R Z6216 u82 82),Z1918,Z1918⟩,⟨Z2984,(R Z7343 u94 94),Z2984,Z2984⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4434 u38 38),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5667 u36 36) u100 100),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6551,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3202,Z7754,Z3202,Z3202⟩⟩,⟨⟨(R u40 Z366 40),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1394,(R (R Z5789 u38 38) u106 106),Z1394,Z1394⟩,⟨Z2493,Z6781,Z2493,Z2493⟩,Z3352⟩,⟨⟨(R u79 Z656 79),Z5147,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1630 u24 24),Z6015,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2738 113),(R Z7229 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3642⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5469 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1980 40),Z6256,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R Z3017 u106 106),(R Z7432 u118 118),(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z3878⟩⟩,⟨⟨⟨Z194,(R (R Z4516 u36 36) u100 100),Z194,Z194⟩,⟨Z1259,(R (R Z5714 u36 36) u100 100),Z1259,Z1259⟩,⟨Z2330,Z6599,Z2330,Z2330⟩,(R u63 Z3241 63)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R (R Z4859 u36 36) u38 38) u100 100),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u76 Z1432 76),(R Z5813 u38 38),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 Z2531 113),(R Z6830 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3456⟩,⟨⟨Z706,(R Z5173 u106 106),Z706,Z706⟩,⟨(R (R Z1734 u36 36) u38 38),Z6067,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u63 Z2826 63),(R Z7256 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3716⟩,⟨⟨Z924,(R (R Z5543 u36 36) u100 100),Z924,Z924⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z6343 u118 118),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u127 Z3063 127),Z7596,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4174,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1046 u22 22),Z5587,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2139,Z6472,Z2139,Z2139⟩,⟨(R u116 Z3115 116),(R Z7665 u118 118),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4580 u36 36) u100 100),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1303,(R (R (R Z5761 u36 36) u100 100) u106 106),Z1303,Z1303⟩,⟨(R Z2369 u38 38),Z6674,(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4899,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1499,Z5865,Z1499,Z1499⟩,⟨(R u49 Z2608 49),(R Z6960 u94 94),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3553⟩,⟨⟨(R u79 Z745 79),(R Z5245 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1886,(R (R Z6192 u82 82) u94 94),Z1886,Z1886⟩,⟨(R u113 Z2946 113),Z7322,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4332 u36 36) u100 100),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1151 u24 24),(R (R Z5616 u36 36) u100 100),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2224,(R Z6516 u94 94),Z2224,Z2224⟩,⟨(R u127 Z3166 127),(R Z7708 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4706,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1363,(R (R Z5777 u36 36) u100 100),Z1363,Z1363⟩,⟨Z2401,(R Z6751 u82 82),Z2401,Z2401⟩,(R u127 Z3298 127)⟩,⟨⟨(R u76 (R u74 Z607 74) 76),(R Z5120 u106 106),(R u76 (R u74 Z607 74) 76),(R u76 (R u74 Z607 74) 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5985 u94 94),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R Z2695 u84 84) 116),(R (R Z7186 u82 82) u118 118),(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩,Z3614⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,(R (R Z6226 u82 82) u118 118),Z1923,Z1923⟩,⟨Z2990,(R Z7352 u94 94),Z2990,Z2990⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4466,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5679 u38 38),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u76 Z2278 76),(R Z6562 u118 118),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3224 u118 118),(R Z7761 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u88 Z391 88),Z4822,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1399,(R Z5795 u38 38),Z1399,Z1399⟩,⟨(R Z2504 u104 104),Z6813,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3372⟩,⟨⟨(R u79 Z660 79),(R (R Z5151 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1655 u94 94),Z6026,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2745 113),(R (R Z7236 u82 82) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3661⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5512 u38 38),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2022,Z6280,Z2022,Z2022⟩,⟨(R u63 Z3031 63),(R Z7567 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4530,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1265,(R Z5723 u38 38),Z1265,Z1265⟩,⟨Z2342,Z6611,Z2342,Z2342⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z4863 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,(R Z5820 u106 106),Z1447,Z1447⟩,⟨(R u113 Z2536 113),(R Z6835 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3465⟩,⟨⟨(R u74 Z715 74),Z5183,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1759 u100 100) u106 106),Z6082,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u127 Z2841 127),(R Z7279 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3729⟩,⟨⟨Z960,(R (R Z5547 u36 36) u100 100),Z960,Z960⟩,⟨Z2096,(R Z6406 u94 94),Z2096,Z2096⟩,⟨(R Z3092 u52 52),Z7626,(R Z3092 u52 52),(R Z3092 u52 52)⟩,(R (R Z4010 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4134,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,(R Z5555 u38 38),Z969,Z969⟩,⟨Z2107,Z6436,Z2107,Z2107⟩,⟨(R u116 Z3099 116),(R Z7638 u94 94),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u65 Z226 65),Z4550,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1286,(R Z5737 u106 106),Z1286,Z1286⟩,⟨Z2348,Z6627,Z2348,Z2348⟩,(R u127 Z3253 127)⟩,⟨⟨(R u76 (R u74 Z496 74) 76),(R Z4868 u38 38),(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,⟨Z1465,Z5828,Z1465,Z1465⟩,⟨Z2541,Z6858,Z2541,Z2541⟩,Z3495⟩,⟨⟨(R u15 Z730 15),(R Z5222 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1787 u36 36),Z6099,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2859,(R (R Z7292 u82 82) u118 118),Z2859,Z2859⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4198 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1057 86),(R (R Z5598 u36 36) u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2148,(R Z6486 u118 118),Z2148,Z2148⟩,⟨(R u63 Z3128 63),(R Z7680 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4602 u38 38),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u74 Z1324 74),(R (R Z5766 u36 36) u100 100),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2383,Z6686,Z2383,Z2383⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z556 79),(R (R Z5092 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1507,Z5931,Z1507,Z1507⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6988 u94 94),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3566⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5258 u36 36) u84 84) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1899,(R Z6203 u82 82),Z1899,Z1899⟩,⟨(R u113 Z2956 113),Z7331,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3792⟩⟩,⟨⟨⟨Z88,(R Z4386 u38 38),Z88,Z88⟩,⟨(R u88 Z1159 88),Z5638,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2240,(R Z6532 u94 94),Z2240,Z2240⟩,⟨Z3190,(R (R Z7725 u94 94) u118 118),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z340 79),Z4730,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1375,(R (R Z5782 u36 36) u100 100),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6762 u82 82) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3320⟩,⟨⟨(R u15 Z622 15),Z5134,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5992,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2700,(R Z7215 u82 82),Z2700,Z2700⟩,Z3620⟩,⟨⟨(R u79 Z788 79),Z5430,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6232 u82 82),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z3006,Z7391,Z3006,Z3006⟩,Z3863⟩⟩,⟨⟨⟨Z153,Z4482,Z153,Z153⟩,⟨Z1236,Z5707,Z1236,Z1236⟩,⟨Z2316,Z6572,Z2316,Z2316⟩,⟨(R (R Z3229 u94 94) u118 118),Z7836,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u1 Z421 1),Z4847,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1409,(R (R Z5801 u38 38) u106 106),Z1409,Z1409⟩,⟨(R u49 Z2524 49),Z6821,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3397⟩,⟨⟨(R Z693 u10 10),(R (R Z5156 u36 36) u100 100),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6036 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7244 u82 82) u94 94),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3690⟩,⟨⟨(R Z885 u22 22),(R Z5523 u38 38),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2029,Z6292,Z2029,Z2029⟩,⟨(R u127 Z3049 127),(R Z7578 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z3907 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4150 u36 36) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z984,(R Z5567 u106 106),Z984,Z984⟩,⟨(R Z2130 u106 106),Z6454,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u116 Z3106 116),Z7643,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4560 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1290,(R (R (R (R Z5754 u36 36) u38 38) u100 100) u106 106),Z1290,Z1290⟩,⟨Z2354,Z6659,Z2354,Z2354⟩,(R u127 Z3257 127)⟩,⟨⟨Z512,(R Z4876 u106 106),Z512,Z512⟩,⟨Z1490,(R Z5843 u106 106),Z1490,Z1490⟩,⟨(R u49 Z2549 49),Z6877,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3521⟩,⟨⟨(R u15 Z735 15),(R (R Z5226 u38 38) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1809,(R Z6174 u82 82),Z1809,Z1809⟩,⟨(R u116 (R u88 Z2903 88) 116),Z7297,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4218 u38 38) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1075,(R (R (R Z5608 u36 36) u38 38) u100 100),Z1075,Z1075⟩,⟨(R Z2161 u10 10),(R Z6494 u94 94),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u127 Z3152 127),(R Z7687 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4649 u106 106),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1344,(R (R (R Z5770 u36 36) u100 100) u106 106),Z1344,Z1344⟩,⟨Z2390,(R Z6696 u118 118),Z2390,Z2390⟩,(R u127 Z3291 127)⟩,⟨⟨(R u76 (R u74 Z595 74) 76),Z5104,(R u76 (R u74 Z595 74) 76),(R u76 (R u74 Z595 74) 76)⟩,⟨Z1516,(R Z5962 u82 82),Z1516,Z1516⟩,⟨(R u113 Z2633 113),(R Z7175 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3579⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5269 u36 36) u84 84) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1906,(R Z6212 u82 82),Z1906,Z1906⟩,⟨Z2977,Z7339,Z2977,Z2977⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4422,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1174,Z5659,Z1174,Z1174⟩,⟨Z2245,Z6546,Z2245,Z2245⟩,⟨Z3197,Z7736,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z346 79),(R Z4761 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1390,(R (R Z5786 u36 36) u100 100),Z1390,Z1390⟩,⟨Z2454,Z6774,Z2454,Z2454⟩,Z3325⟩,⟨⟨(R u79 Z646 79),(R Z5141 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1627 u24 24),Z6008,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2707 49),(R Z7226 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3637⟩,⟨⟨(R u79 Z793 79),(R (R Z5454 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6250 u94 94),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R Z3014 u106 106),Z7424,(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z3873⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4502,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1248,(R (R Z5711 u36 36) u100 100),Z1248,Z1248⟩,⟨Z2327,Z6588,Z2327,Z2327⟩,(R u63 Z3235 63)⟩,⟨⟨(R Z429 u10 10),Z4855,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u76 Z1426 76),(R Z5807 u38 38),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2528 113),(R Z6827 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3452⟩,⟨⟨(R Z697 u10 10),(R Z5161 u38 38),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6060 u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2811 63),(R Z7252 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3697⟩,⟨⟨(R Z889 u22 22),(R Z5535 u106 106),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u40 Z2050 40),Z6328,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3057 127),(R (R Z7586 u94 94) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4162 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1038,Z5580,Z1038,Z1038⟩,⟨Z2135,Z6462,Z2135,Z2135⟩,⟨(R u116 Z3112 116),Z7651,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z258,(R (R Z4574 u36 36) u100 100),Z258,Z258⟩,⟨Z1297,(R (R (R Z5758 u36 36) u38 38) u100 100),Z1297,Z1297⟩,⟨Z2361,Z6670,Z2361,Z2361⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z531 15),(R Z4888 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1495 u94 94),Z5853,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R (R Z6906 u82 82) u94 94),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3540⟩,⟨⟨(R u79 Z742 79),(R Z5236 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1815 u100 100),(R Z6186 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2932 49),(R Z7305 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4246 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1141,(R (R Z5613 u36 36) u100 100),Z1141,Z1141⟩,⟨Z2212,(R Z6511 u94 94),Z2212,Z2212⟩,⟨(R u127 Z3163 127),(R (R Z7695 u94 94) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z300,Z4678,Z300,Z300⟩,⟨Z1356,(R (R Z5774 u36 36) u100 100),Z1356,Z1356⟩,⟨(R Z2397 u106 106),(R Z6712 u118 118),(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u76 (R u74 Z604 74) 76),Z5115,(R u76 (R u74 Z604 74) 76),(R u76 (R u74 Z604 74) 76)⟩,⟨(R Z1525 u22 22),Z5978,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u116 Z2678 116),(R Z7180 u82 82),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3595⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5273 u36 36) u84 84) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1919,(R Z6218 u82 82),Z1919,Z1919⟩,⟨Z2986,(R Z7345 u94 94),Z2986,Z2986⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4450,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5669 u36 36) u100 100),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R (R Z2266 u12 12) u36 36),Z6552,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3203,Z7755,Z3203,Z3203⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4777 u84 84) u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1395,(R Z5792 u38 38),Z1395,Z1395⟩,⟨(R Z2501 u104 104),(R Z6782 u94 94),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3357⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5148 u36 36) u38 38) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1631 u24 24),Z6016,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2739 113),(R Z7230 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3644⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5472 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2015,Z6272,Z2015,Z2015⟩,⟨(R u63 Z3023 63),(R Z7440 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4518 u38 38),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1260,(R (R Z5715 u36 36) u100 100),Z1260,Z1260⟩,⟨Z2331,Z6600,Z2331,Z2331⟩,(R u63 Z3242 63)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4860 u36 36) u100 100),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u76 Z1436 76),(R Z5816 u38 38),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2532 113),(R Z6831 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3458⟩,⟨⟨(R u74 Z708 74),(R Z5174 u106 106),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6068,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2834 127),(R Z7260 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3718⟩,⟨⟨Z934,(R (R (R Z5544 u36 36) u100 100) u106 106),Z934,Z934⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),Z6346,(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨Z3068,Z7600,Z3068,Z3068⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4176,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1048 u22 22),(R Z5589 u38 38),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2141,Z6474,Z2141,Z2141⟩,⟨(R u116 Z3117 116),Z7673,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4584 u36 36) u100 100),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1306,(R (R Z5762 u36 36) u100 100),Z1306,Z1306⟩,⟨Z2376,Z6675,Z2376,Z2376⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5059 u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1501,Z5875,Z1501,Z1501⟩,⟨(R u49 Z2609 49),Z6970,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3557⟩,⟨⟨(R u79 Z746 79),(R Z5247 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1892 u38 38),(R Z6194 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2947 113),Z7324,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4370,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1153 u24 24),(R Z5619 u38 38),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2229,(R Z6519 u94 94),Z2229,Z2229⟩,⟨Z3175,(R Z7711 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z320 15),Z4714,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1364,(R (R Z5778 u36 36) u100 100),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6752 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u76 Z609 76),Z5125,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5986 u94 94),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 (R (R Z2696 u84 84) u100 100) 116),(R Z7187 u82 82),(R u116 (R (R Z2696 u84 84) u100 100) 116),(R u116 (R (R Z2696 u84 84) u100 100) 116)⟩,Z3615⟩,⟨⟨(R u15 Z767 15),(R (R Z5283 u38 38) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1955,(R (R Z6227 u82 82) u118 118),Z1955,Z1955⟩,⟨Z2992,Z7357,Z2992,Z2992⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4470,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5688 u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u76 Z2287 76),(R Z6563 u118 118),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R Z3225 u94 94) u118 118),Z7762,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u88 Z393 88),Z4823,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1401,(R (R Z5796 u38 38) u106 106),Z1401,Z1401⟩,⟨(R Z2505 u104 104),Z6817,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3375⟩,⟨⟨Z669,(R (R Z5152 u36 36) u100 100),Z669,Z669⟩,⟨Z1659,Z6027,Z1659,Z1659⟩,⟨(R Z2750 u118 118),(R Z7237 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3663⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5514 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2024 u104 104),(R Z6286 u118 118),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3035 63),Z7568,(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4534,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1267,(R Z5724 u38 38),Z1267,Z1267⟩,⟨Z2343,Z6612,Z2343,Z2343⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z4864 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1452,(R Z5821 u106 106),Z1452,Z1452⟩,⟨(R u113 Z2537 113),(R (R Z6837 u94 94) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3488⟩,⟨⟨(R Z721 u94 94),Z5186,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1760 u100 100) u106 106),Z6084,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u127 Z2846 127),(R Z7283 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3733⟩,⟨⟨(R Z964 u84 84),(R (R Z5548 u36 36) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2099,(R Z6408 u94 94),Z2099,Z2099⟩,⟨Z3094,(R Z7632 u118 118),Z3094,Z3094⟩,(R (R Z4012 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4138,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z972,(R Z5558 u38 38),Z972,Z972⟩,⟨Z2109,Z6448,Z2109,Z2109⟩,⟨Z3100,(R Z7639 u94 94),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4554 u36 36) u38 38) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1287,Z5738,Z1287,Z1287⟩,⟨Z2349,Z6628,Z2349,Z2349⟩,(R u127 Z3254 127)⟩,⟨⟨(R u76 (R u74 Z497 74) 76),(R (R Z4869 u38 38) u106 106),(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,⟨Z1467,Z5834,Z1467,Z1467⟩,⟨(R u49 Z2546 49),Z6869,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3496⟩,⟨⟨(R u15 Z731 15),(R Z5223 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1788 u36 36),Z6100,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u40 Z2862 40),Z7294,(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4206 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1058 86),(R Z5599 u38 38),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2150,Z6490,Z2150,Z2150⟩,⟨(R u63 Z3137 63),Z7681,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4604 u38 38),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u74 Z1330 74),(R (R Z5767 u36 36) u100 100),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2384,Z6687,Z2384,Z2384⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z557 79),(R Z5095 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1510,Z5938,Z1510,Z1510⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6991 u94 94),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3572⟩,⟨⟨(R u79 Z751 79),(R (R Z5259 u38 38) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1900,(R Z6204 u82 82),Z1900,Z1900⟩,⟨(R u113 Z2958 113),(R Z7332 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4406,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1161 88),(R (R Z5653 u36 36) u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2241,Z6536,Z2241,Z2241⟩,⟨Z3194,(R Z7726 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z341 79),Z4756,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1376,(R (R Z5783 u36 36) u100 100),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6763 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3321⟩,⟨⟨(R u15 Z630 15),Z5136,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5999,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2701 49),(R (R Z7216 u82 82) u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3632⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5431,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1972 u104 104),Z6242,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3009,(R Z7393 u118 118),Z3009,Z3009⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4486 u106 106),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1238,(R (R (R Z5708 u36 36) u38 38) u100 100),Z1238,Z1238⟩,⟨Z2318,Z6580,Z2318,Z2318⟩,⟨(R u63 Z3232 63),Z7839,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4849 u36 36) u100 100),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1412,(R Z5804 u38 38),Z1412,Z1412⟩,⟨(R u113 Z2525 113),Z6823,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3405⟩,⟨⟨(R Z694 u10 10),(R (R Z5158 u38 38) u106 106),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6040,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R Z7246 u82 82) u94 94) u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3691⟩,⟨⟨(R Z886 u22 22),Z5531,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u40 Z2038 40),Z6302,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u127 Z3050 127),(R Z7580 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z3934 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4152 u36 36) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z995 u24 24) u52 52),(R Z5568 u106 106),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R Z2131 u106 106),Z6455,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u116 Z3108 116),Z7646,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1292,(R (R (R Z5755 u36 36) u38 38) u100 100),Z1292,Z1292⟩,⟨Z2355,Z6660,Z2355,Z2355⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z524 15),(R Z4883 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1491,(R Z5846 u106 106),Z1491,Z1491⟩,⟨(R u49 Z2550 49),(R Z6879 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3524⟩,⟨⟨(R u15 Z737 15),(R Z5231 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1812 u100 100),(R Z6176 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2912,Z7299,Z2912,Z2912⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4234 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5609 u36 36) u100 100),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2191,(R Z6495 u94 94),Z2191,Z2191⟩,⟨(R u127 Z3153 127),(R Z7691 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4654 u106 106),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1349,(R (R (R Z5771 u36 36) u100 100) u106 106),Z1349,Z1349⟩,⟨Z2394,Z6698,Z2394,Z2394⟩,(R u127 Z3292 127)⟩,⟨⟨(R u76 Z600 76),(R (R Z5105 u36 36) u100 100),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1519,(R Z5963 u82 82),Z1519,Z1519⟩,⟨(R u113 Z2634 113),(R Z7176 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3589⟩,⟨⟨(R u79 Z755 79),(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1911,(R Z6214 u82 82),Z1911,Z1911⟩,⟨Z2978,(R Z7341 u118 118),Z2978,Z2978⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4426,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1181,Z5662,Z1181,Z1181⟩,⟨Z2248,Z6547,Z2248,Z2248⟩,⟨Z3200,Z7743,Z3200,Z3200⟩⟩,⟨⟨Z349,Z4764,Z349,Z349⟩,⟨Z1392,(R (R Z5787 u36 36) u100 100),Z1392,Z1392⟩,⟨Z2477,(R Z6777 u118 118),Z2477,Z2477⟩,Z3326⟩,⟨⟨(R u79 Z647 79),Z5143,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1628 u24 24),Z6010,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2718 49),(R (R Z7227 u82 82) u94 94),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3639⟩,⟨⟨(R u79 Z794 79),(R (R Z5465 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1977,(R Z6252 u94 94),Z1977,Z1977⟩,⟨(R Z3015 u106 106),Z7426,(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3874⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4510,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1256,(R (R Z5712 u36 36) u100 100),Z1256,Z1256⟩,⟨Z2328,(R Z6595 u118 118),Z2328,Z2328⟩,(R u63 Z3237 63)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4857,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1427,(R Z5810 u38 38),Z1427,Z1427⟩,⟨(R u113 Z2529 113),Z6828,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3454⟩,⟨⟨(R u74 Z702 74),(R Z5164 u38 38),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1712,Z6062,Z1712,Z1712⟩,⟨(R u63 Z2815 63),(R Z7253 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3703⟩,⟨⟨Z917,Z5541,Z917,Z917⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),Z6330,(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u127 Z3061 127),(R Z7587 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4166,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1044 u22 22),Z5581,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2137,Z6470,Z2137,Z2137⟩,⟨Z3113,Z7655,Z3113,Z3113⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4576 u36 36) u100 100),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1299,(R (R (R Z5759 u36 36) u38 38) u100 100),Z1299,Z1299⟩,⟨Z2364,Z6671,Z2364,Z2364⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4890,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1496 u94 94),Z5855,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2575 113),Z6920,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3542⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5237 u36 36) u84 84) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1817,(R Z6188 u82 82),Z1817,Z1817⟩,⟨(R u113 Z2940 113),Z7306,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4250 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1142,(R (R Z5614 u36 36) u100 100),Z1142,Z1142⟩,⟨Z2217,(R Z6512 u94 94),Z2217,Z2217⟩,⟨(R u127 Z3164 127),(R Z7696 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4690,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1357,(R (R Z5775 u36 36) u100 100),Z1357,Z1357⟩,⟨(R Z2399 u106 106),Z6719,(R Z2399 u106 106),(R Z2399 u106 106)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R (R Z5117 u36 36) u100 100),(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨Z1553,Z5982,Z1553,Z1553⟩,⟨(R u116 Z2684 116),(R Z7183 u82 82),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3602⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5274 u36 36) u84 84) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1920,(R Z6219 u82 82),Z1920,Z1920⟩,⟨Z2987,(R Z7349 u94 94),Z2987,Z2987⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4454,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1218 88),(R (R Z5670 u36 36) u100 100),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2274,Z6555,Z2274,Z2274⟩,⟨Z3209,Z7758,Z3209,Z3209⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4816 u36 36) u100 100),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1396,(R Z5793 u38 38),Z1396,Z1396⟩,⟨(R Z2502 u104 104),Z6806,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3359⟩,⟨⟨(R u79 Z658 79),(R (R Z5149 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u88 Z1649 88),(R Z6022 u118 118),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2743 113),(R Z7232 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3645⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5509,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2016,Z6274,Z2016,Z2016⟩,⟨(R u63 Z3024 63),(R Z7443 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4522,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1262,(R (R Z5716 u36 36) u100 100),Z1262,Z1262⟩,⟨Z2338,Z6608,Z2338,Z2338⟩,(R u63 Z3244 63)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1439 76),(R Z5817 u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2533 113),(R Z6833 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3460⟩,⟨⟨(R u74 Z710 74),(R Z5177 u106 106),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R Z1736 u36 36),Z6079,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2837 127),(R Z7267 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3719⟩,⟨⟨Z935,(R (R Z5545 u36 36) u100 100),Z935,Z935⟩,⟨Z2083,Z6402,Z2083,Z2083⟩,⟨Z3071,Z7604,Z3071,Z3071⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4178,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1051 86),(R Z5591 u106 106),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2142,Z6476,Z2142,Z2142⟩,⟨Z3120,(R Z7676 u118 118),Z3120,Z3120⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4586 u36 36) u100 100),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1311 u10 10),(R (R Z5763 u36 36) u100 100),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2377,Z6676,Z2377,Z2377⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1503,(R Z5886 u82 82),Z1503,Z1503⟩,⟨(R u49 Z2610 49),Z6972,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3559⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5248 u36 36) u84 84) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1893 u38 38),(R Z6195 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2952 113),Z7327,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4374,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1154 u24 24),(R Z5623 u38 38),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2236,(R Z6520 u94 94),Z2236,Z2236⟩,⟨Z3177,(R Z7718 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z328 79),Z4718,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1366,(R (R Z5779 u36 36) u100 100),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6753 u82 82) u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u76 Z616 76),Z5127,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5988 u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 (R (R Z2697 u84 84) u100 100) 116),(R Z7190 u82 82),(R u116 (R (R Z2697 u84 84) u100 100) 116),(R u116 (R (R Z2697 u84 84) u100 100) 116)⟩,Z3616⟩,⟨⟨(R u15 Z768 15),(R (R Z5284 u38 38) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1957,(R (R Z6228 u82 82) u118 118),Z1957,Z1957⟩,⟨Z2995,(R Z7360 u118 118),Z2995,Z2995⟩,Z3858⟩⟩,⟨⟨⟨Z139,(R (R Z4474 u36 36) u100 100),Z139,Z139⟩,⟨(R u88 Z1228 88),(R Z5692 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6566,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R Z3226 u94 94),Z7765,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4828 u36 36) u100 100),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1403,(R (R Z5797 u38 38) u106 106),Z1403,Z1403⟩,⟨(R u49 Z2510 49),(R Z6818 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3378⟩,⟨⟨Z671,(R (R Z5153 u36 36) u100 100),Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6028,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2755,(R (R Z7238 u82 82) u94 94),Z2755,Z2755⟩,Z3665⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5520,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2025 u104 104),(R Z6288 u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3036 63),Z7573,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3885⟩⟩,⟨⟨⟨Z218,Z4538,Z218,Z218⟩,⟨Z1282,(R Z5733 u106 106),Z1282,Z1282⟩,⟨Z2344,Z6616,Z2344,Z2344⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z4865 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1455,Z5824,Z1455,Z1455⟩,⟨(R u113 Z2538 113),(R Z6838 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3489⟩,⟨⟨(R u15 Z726 15),Z5189,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6087,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u127 Z2849 127),(R Z7286 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3735⟩,⟨⟨(R Z965 u84 84),(R (R Z5549 u36 36) u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2102,Z6410,Z2102,Z2102⟩,⟨(R Z3095 u52 52),(R Z7633 u94 94),(R Z3095 u52 52),(R Z3095 u52 52)⟩,(R Z4014 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4142,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z973,Z5562,Z973,Z973⟩,⟨Z2121,(R Z6450 u94 94),Z2121,Z2121⟩,⟨Z3101,(R (R Z7641 u94 94) u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4556 u36 36) u38 38) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1288,Z5749,Z1288,Z1288⟩,⟨Z2351,Z6654,Z2351,Z2351⟩,(R u127 Z3255 127)⟩,⟨⟨(R u76 (R u74 Z499 74) 76),(R Z4872 u38 38),(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,⟨Z1470,(R Z5838 u106 106),Z1470,Z1470⟩,⟨(R u49 Z2547 49),Z6870,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3510⟩,⟨⟨(R u15 Z732 15),(R Z5224 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1789 u36 36),(R Z6170 u82 82),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u40 Z2873 40),Z7295,(R u40 Z2873 40),(R u40 Z2873 40)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4210 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1059 86),(R Z5601 u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2153,Z6491,Z2153,Z2153⟩,⟨(R u63 Z3140 63),(R Z7683 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4606 u38 38),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R (R Z5768 u36 36) u100 100) u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2388,Z6688,Z2388,Z2388⟩,(R u63 Z3273 63)⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z5102,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨Z1512,Z5939,Z1512,Z1512⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6996,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3575⟩,⟨⟨(R u79 Z752 79),(R Z5266 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1901,(R Z6210 u82 82),Z1901,Z1901⟩,⟨Z2965,Z7333,Z2965,Z2965⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4410,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1162 88),(R Z5654 u38 38),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2242,Z6538,Z2242,Z2242⟩,⟨Z3195,(R Z7729 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z343 79),Z4757,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1388,(R (R Z5784 u36 36) u100 100),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6767,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3322⟩,⟨⟨(R u15 Z634 15),Z5137,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1606,Z6006,Z1606,Z1606⟩,⟨(R u49 Z2705 49),(R Z7217 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3633⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5447 u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6243,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R Z3012 u106 106),Z7394,(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3866⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4494,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1241,(R (R Z5709 u36 36) u100 100),Z1241,Z1241⟩,⟨Z2319,Z6584,Z2319,Z2319⟩,⟨(R u63 Z3233 63),Z7845,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4850 u38 38),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u76 Z1423 76),(R Z5805 u38 38),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2526 113),Z6824,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3408⟩,⟨⟨Z695,(R Z5159 u38 38),Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6050,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7247 u82 82) u94 94),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3694⟩,⟨⟨(R Z887 u22 22),(R (R Z5532 u36 36) u100 100),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u40 Z2039 40),Z6310,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u127 Z3051 127),(R Z7583 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z3939 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4154 u38 38),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R Z5571 u106 106),Z1023,Z1023⟩,⟨(R Z2133 u106 106),Z6456,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3110,Z7647,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4568 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1293,(R (R (R Z5756 u36 36) u38 38) u100 100),Z1293,Z1293⟩,⟨Z2358,(R Z6667 u118 118),Z2358,Z2358⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z525 15),(R Z4885 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1492,(R Z5849 u106 106),Z1492,Z1492⟩,⟨(R u49 Z2551 49),Z6880,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3536⟩,⟨⟨(R u15 Z739 15),(R Z5234 u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1813 u100 100),(R Z6182 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2920 49),Z7301,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4238 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),(R (R (R Z5610 u36 36) u100 100) u106 106),(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118)⟩,⟨Z2210,(R Z6496 u94 94),Z2210,Z2210⟩,⟨(R u127 Z3154 127),(R Z7692 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4658 u106 106),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1350,(R (R (R Z5772 u36 36) u100 100) u106 106),Z1350,Z1350⟩,⟨(R Z2395 u106 106),Z6700,(R Z2395 u106 106),(R Z2395 u106 106)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R Z5108 u106 106),(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨(R Z1521 u22 22),(R Z5964 u82 82),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2635 113),(R (R Z7177 u82 82) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3591⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5271 u36 36) u84 84) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1912,(R Z6215 u82 82),Z1912,Z1912⟩,⟨Z2981,Z7342,Z2981,Z2981⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4432 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R (R Z5663 u36 36) u38 38) u100 100),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2254,Z6548,Z2254,Z2254⟩,⟨Z3201,(R Z7746 u118 118),Z3201,Z3201⟩⟩,⟨⟨Z353,Z4766,Z353,Z353⟩,⟨Z1393,(R (R Z5788 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2492,Z6778,Z2492,Z2492⟩,Z3327⟩,⟨⟨(R u79 Z648 79),Z5144,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1629,Z6012,Z1629,Z1629⟩,⟨(R u49 Z2719 49),(R Z7228 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3641⟩,⟨⟨Z811,(R (R (R Z5466 u36 36) u100 100) u106 106),Z811,Z811⟩,⟨(R u40 Z1978 40),Z6254,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z3016 u106 106),Z7429,(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4514 u36 36) u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1257,(R (R Z5713 u36 36) u100 100),Z1257,Z1257⟩,⟨Z2329,(R Z6596 u118 118),Z2329,Z2329⟩,(R u63 Z3239 63)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4858,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u76 Z1430 76),(R Z5811 u38 38),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2530 113),(R Z6829 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3455⟩,⟨⟨(R u74 Z704 74),(R Z5172 u106 106),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6063,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u63 Z2824 63),(R (R Z7255 u82 82) u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3710⟩,⟨⟨Z922,(R (R (R Z5542 u36 36) u38 38) u100 100),Z922,Z922⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),Z6336,(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u127 Z3062 127),Z7592,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4170,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1045 u22 22),Z5583,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2138,Z6471,Z2138,Z2138⟩,⟨(R u116 Z3114 116),Z7662,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4578 u36 36) u100 100),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1301,(R (R (R Z5760 u36 36) u38 38) u100 100),Z1301,Z1301⟩,⟨Z2367,Z6672,Z2367,Z2367⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4892,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1497 u94 94),Z5856,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2594,(R Z6921 u94 94),Z2594,Z2594⟩,Z3543⟩,⟨⟨(R u79 Z744 79),(R (R Z5238 u38 38) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1871,(R (R Z6190 u82 82) u94 94),Z1871,Z1871⟩,⟨(R u113 Z2943 113),(R Z7321 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4330 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1150 u24 24),(R (R Z5615 u36 36) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2219,(R Z6514 u94 94),Z2219,Z2219⟩,⟨(R u127 Z3165 127),(R Z7707 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4694,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1362,(R (R Z5776 u36 36) u100 100),Z1362,Z1362⟩,⟨(R Z2400 u106 106),(R Z6720 u94 94),(R Z2400 u106 106),(R Z2400 u106 106)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u76 (R u74 Z606 74) 76),(R Z5118 u38 38),(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5984,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 (R Z2694 u100 100) 116),(R Z7184 u82 82),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3613⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5275 u36 36) u84 84) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1922,(R Z6220 u82 82),Z1922,Z1922⟩,⟨Z2989,(R (R Z7351 u94 94) u118 118),Z2989,Z2989⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4458,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5671 u36 36) u100 100),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u76 Z2275 76),Z6556,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3215,Z7759,Z3215,Z3215⟩⟩,⟨⟨(R u88 Z385 88),Z4818,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1398,(R Z5794 u38 38),Z1398,Z1398⟩,⟨Z2503,(R Z6807 u94 94),Z2503,Z2503⟩,Z3365⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5150 u36 36) u100 100) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u88 Z1650 88),(R Z6023 u118 118),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2744 113),(R Z7233 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3649⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5510,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2019,Z6276,Z2019,Z2019⟩,⟨(R u63 Z3025 63),Z7448,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4526 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1264,(R Z5719 u38 38),Z1264,Z1264⟩,⟨Z2339,Z6610,Z2339,Z2339⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z447 65),(R (R Z4862 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1442 u84 84),(R Z5819 u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2534 113),(R Z6834 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3463⟩,⟨⟨Z712,Z5178,Z712,Z712⟩,⟨(R Z1737 u38 38),Z6080,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 Z2840 127),(R Z7278 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3726⟩,⟨⟨Z936,(R (R Z5546 u36 36) u100 100),Z936,Z936⟩,⟨Z2084,Z6404,Z2084,Z2084⟩,⟨Z3087,Z7611,Z3087,Z3087⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4182,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1052 86),Z5596,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2144,Z6478,Z2144,Z2144⟩,⟨Z3124,Z7677,Z3124,Z3124⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4588 u36 36) u100 100),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u74 Z1317 74),(R (R Z5764 u36 36) u100 100),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2378,(R Z6682 u118 118),Z2378,Z2378⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z551 79),(R (R Z5064 u38 38) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1504,(R Z5887 u82 82),Z1504,Z1504⟩,⟨(R Z2619 u52 52),Z6977,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3560⟩,⟨⟨(R u79 Z748 79),(R (R Z5249 u38 38) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1894 u38 38),(R Z6196 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2953 113),Z7328,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4378,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1156 88),(R Z5632 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2237,(R (R Z6527 u94 94) u118 118),Z2237,Z2237⟩,⟨Z3182,(R Z7722 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z331 79),Z4722,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1369,(R (R Z5780 u36 36) u100 100),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6759 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3317⟩,⟨⟨Z618,(R (R Z5128 u36 36) u100 100),Z618,Z618⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5990,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u116 (R (R Z2698 u84 84) u100 100) 116),(R (R Z7191 u82 82) u94 94),(R u116 (R (R Z2698 u84 84) u100 100) 116),(R u116 (R (R Z2698 u84 84) u100 100) 116)⟩,Z3618⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5299 u84 84),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1959,(R Z6230 u82 82),Z1959,Z1959⟩,⟨Z3002,Z7371,Z3002,Z3002⟩,Z3860⟩⟩,⟨⟨⟨Z141,(R (R Z4476 u36 36) u100 100),Z141,Z141⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5693,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2295,Z6567,Z2295,Z2295⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7768 u118 118),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨Z406,Z4838,Z406,Z406⟩,⟨Z1405,(R (R Z5798 u38 38) u106 106),Z1405,Z1405⟩,⟨(R u49 Z2511 49),Z6819,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3380⟩,⟨⟨Z685,(R (R Z5154 u36 36) u100 100),Z685,Z685⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6034 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2775 u22 22),(R (R Z7240 u82 82) u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3668⟩,⟨⟨Z878,Z5521,Z878,Z878⟩,⟨(R Z2027 u104 104),Z6290,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3037 63),(R Z7576 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4542,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1283,(R Z5734 u106 106),Z1283,Z1283⟩,⟨Z2345,(R Z6623 u118 118),Z2345,Z2345⟩,(R u127 Z3251 127)⟩,⟨⟨(R u76 (R u74 Z486 74) 76),(R (R Z4866 u36 36) u100 100),(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨Z1456,Z5826,Z1456,Z1456⟩,⟨(R u113 Z2539 113),Z6844,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3491⟩,⟨⟨(R u15 Z727 15),Z5192,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1763 u106 106),Z6088,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u127 Z2852 127),(R (R Z7288 u82 82) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3737⟩,⟨⟨(R Z966 u84 84),(R (R Z5550 u36 36) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2104,Z6412,Z2104,Z2104⟩,⟨(R Z3096 u52 52),(R Z7634 u94 94),(R Z3096 u52 52),(R Z3096 u52 52)⟩,Z4034⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23647 ok23647)
