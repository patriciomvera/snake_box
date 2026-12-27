import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s38460 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 7231925394598193938444) (lf 57349)) (node (lf 1237135) (lf 1117015865977405536) (lf 909834884653596740) (lf 1237135)) (node (lf 963883583311200390) (lf 9298167919530025418806) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108807456308923179341512744) (lf 882810541734133802) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 79791760605869319544422404) (lf 3211625) (lf 990873288056471572) (lf 79791760605869319544422404)) (node (lf 57728185999399) (lf 9298239956233342550032) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410953392339) (lf 8043735292514105196622) (lf 120410953392339) (lf 120410953392339)) (node (lf 8255348851) (lf 122608700391484) (lf 8255348851) (lf 8255348851))) (node (node (lf 10035244966473436856328) (lf 107214866432024) (lf 1044943972181000228) (lf 10035244966473436856328)) (node (lf 32439284424723) (lf 1080969474155085852) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003542139083) (lf 990866690986729480) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 120959097798748) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 927848737836482614) (lf 120952453562416) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 9150512894450206359592) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2105569) (lf 1004411578487455764) (lf 2105569) (lf 2105569)) (node (lf 3211529) (lf 7231952413996934955016) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3293511) (lf 8117450174931155845132) (lf 1204363)) (node (lf 12953329809) (lf 702640711539064848) (lf 1044946172009840714) (lf 12953329809)) (node (lf 7181393995) (lf 116561118134344) (lf 7181393995) (lf 7181393995)) (node (lf 1925227) (lf 12818284592) (lf 1925227) (lf 1925227))) (node (node (lf 10403029131) (lf 3408249) (lf 8560280123490093989908) (lf 10403029131)) (node (lf 101166412513416) (lf 1008901980485435416) (lf 101166412513416) (lf 101166412513416)) (node (lf 51132995624981) (lf 9150666041026793046100) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936103172250681428) (lf 1004413780731969604) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10134659219) (lf 878301993364799516) (lf 882796790993518630) (lf 10134659219)) (node (lf 12349489300) (lf 9150566931048665137180) (lf 12349489300) (lf 12349489300)) (node (lf 51133398294557) (lf 747674510333100044) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007735) (lf 8559919828922833928200) (lf 1007735) (lf 1007735))) (node (node (lf 14698373275) (lf 12886237256) (lf 1044956066809086000) (lf 14698373275)) (node (lf 173731159187484) (lf 9298239969427482083368) (lf 173731159187484) (lf 173731159187484)) (node (lf 1990887) (lf 105014769303588) (lf 1990887) (lf 1990887)) (node (lf 3326229) (lf 8117450172732132589576) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9463472261) (lf 3490127) (lf 81367887282196) (lf 9463472261)) (node (lf 1368103) (lf 8264925050528321617936) (lf 1368103) (lf 1368103)) (node (lf 182525104832580) (lf 1008922877649223764) (lf 182525104832580) (lf 182525104832580)) (node (lf 2072817) (lf 127550328922160) (lf 2072817) (lf 2072817))) (node (node (lf 9731940485) (lf 3408255) (lf 990885382684229668) (lf 9731940485)) (node (lf 102816082649227) (lf 131948912115736) (lf 102816082649227) (lf 102816082649227)) (node (lf 121510330671253) (lf 105015709261880) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 945864786217418822) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981044251920580612) (lf 105564391890984) (lf 8117477210822571278374) (lf 10182981044251920580612)) (node (lf 101717107859607) (lf 864791195287994408) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890977949) (lf 909832137485139980) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023615) (lf 882780298319003656) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280076) (lf 136352328081528) (lf 8560172056890246201400) (lf 85837127663781805736280076)) (node (lf 581699) (lf 1116998272382074926) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 115461539381284) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 1044909888126124040) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3539291) (lf 891794094777827348) (lf 13355786375)) (node (lf 127005338427527) (lf 1008911879311720464) (lf 127005338427527) (lf 127005338427527)) (node (lf 16175079569) (lf 1117024661869101168) (lf 16175079569) (lf 16175079569)) (node (lf 16040911023) (lf 1004410481391730744) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706443) (lf 105564056190992) (lf 990893079265738788) (lf 13892706443)) (node (lf 131403384938639) (lf 8043537106642709839900) (lf 131403384938639) (lf 131403384938639)) (node (lf 136354475983060) (lf 122604673695752) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712016057) (lf 1044946177043005514) (lf 16712016057) (lf 16712016057))) (node (node (lf 5838921751) (lf 105564794544174) (lf 882798993238163498) (lf 5838921751)) (node (lf 12953526455) (lf 954868685393788968) (lf 12953526455) (lf 12953526455)) (node (lf 778327) (lf 122605478903828) (lf 778327) (lf 778327)) (node (lf 17249018081) (lf 8117333079141820743688) (lf 17249018081) (lf 17249018081))) (node (node (lf 778273) (lf 1080977173353726030) (lf 990900775847247932) (lf 778273)) (node (lf 1026937276495052932) (lf 864793395250806838) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 1004410480183771174) (lf 15503777959) (lf 15503777959)) (node (lf 3326251) (lf 945832893064970252) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 155655) (lf 3277117) (lf 7453313345080875483148) (lf 155655)) (node (lf 1826959) (lf 1135039060579942512) (lf 8560280149878373056580) (lf 1826959)) (node (lf 57729259987013) (lf 963875885856505914) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803303) (lf 909832139498405930) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 79174032212100) (lf 3375473) (lf 8117450179329202356244) (lf 79174032212100)) (node (lf 57727649128485) (lf 1134992876326060056) (lf 57727649128485) (lf 57727649128485)) (node (lf 133605361377491) (lf 8265105228598277226574) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 111057050353724) (lf 7718199347) (lf 7718199347))) (node (node (lf 88520417976457) (lf 113262784528408) (lf 111058459639844) (lf 88520417976457)) (node (lf 11289920815357025861650) (lf 981870486714122268) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003407790235) (lf 1044940126038065160) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889558077) (lf 127551134302303) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 3959644179) (lf 1008913531129298998) (lf 945863679390810160) (lf 3959644179)) (node (lf 138001260109995) (lf 8855392010868080934952) (lf 138001260109995) (lf 138001260109995)) (node (lf 876645) (lf 945860935041040404) (lf 876645) (lf 876645)) (node (lf 3244301) (lf 8117396129536604045320) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 8560181039900245147660) (lf 7158066364012550996100)) (node (lf 303139) (lf 6715371526736136437776) (lf 1044956067614490716) (lf 303139)) (node (lf 129207314800843) (lf 131954281152584) (lf 129207314800843) (lf 129207314800843)) (node (lf 1958123) (lf 108864469516336) (lf 1958123) (lf 1958123))) (node (node (lf 13624270987) (lf 3506553) (lf 828753594659684388) (lf 13624270987)) (node (lf 1044936279962468488) (lf 105565598990360) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327672045637) (lf 9150593984532266614870) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023543) (lf 990899682979577924) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 107212853280796) (lf 1044926379994775590) (lf 12013723795)) (node (lf 1499191) (lf 9298167905236374257692) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 105012756086796) (lf 6510321749) (lf 6510321749)) (node (lf 909375) (lf 666607515668217864) (lf 909375) (lf 909375))) (node (node (lf 33537051025429) (lf 113262785462350) (lf 8117450195821876772914) (lf 33537051025429)) (node (lf 516143) (lf 8264961095818015064110) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 122607492284452) (lf 1925315) (lf 1925315)) (node (lf 3473689) (lf 7748524298456525225992) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221601413) (lf 3293523) (lf 1044916484390027284) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 864791193677381648) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12322920488879339945998) (lf 981902379396579414) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211051) (lf 882810542271004722) (lf 7584211051) (lf 7584211051))) (node (node (lf 1171471) (lf 3539327) (lf 107756703318052) (lf 1171471)) (node (lf 1433647) (lf 1080980466318344216) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248573974) (lf 860264503768612872) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528440393785) (lf 990900776048754758) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 117108525670547) (lf 963877533915988008) (lf 8560280133385698639910) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 8043600163634562908200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218709) (lf 945832893937762316) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105473) (lf 990866690986508296) (lf 2105473) (lf 2105473))) (node (node (lf 88521223348365) (lf 113262784528456) (lf 891813889074315320) (lf 88521223348365)) (node (lf 1630403) (lf 1116988373153153070) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 127556167467044) (lf 7986815079) (lf 7986815079)) (node (lf 3227941) (lf 666609714691473420) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 81371645476884) (lf 13355901063)) (node (lf 8486285992611741450374) (lf 1008885487811231760) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131956429406352) (lf 1008922871206674504) (lf 131956429406352) (lf 131956429406352)) (node (lf 70926084153393) (lf 909832140437930040) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 7600842263877932630150) (lf 963877532305375248) (lf 111055640952868) (lf 7600842263877932630150)) (node (lf 1071961176664227982) (lf 9297915703657241051164) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16644833494) (lf 105012487749640) (lf 16644833494) (lf 16644833494)) (node (lf 8389615707) (lf 111058459811914) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642887) (lf 981891932828155950) (lf 909820591002435626) (lf 14429642887)) (node (lf 136902151184567) (lf 1080969474960392232) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827031) (lf 1004396185324437524) (lf 1827031) (lf 1827031)) (node (lf 17248821441) (lf 74770817613832) (lf 17248821441) (lf 17248821441))) (node (node (lf 516119) (lf 1117009268907638868) (lf 990907372917112892) (lf 516119)) (node (lf 47833655336967) (lf 954868686333313078) (lf 47833655336967) (lf 47833655336967)) (node (lf 66527500755017) (lf 945860936248999974) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309873) (lf 7231871351402665394188) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 828739305035202572) (lf 1138821)) (node (lf 2214830097) (lf 783705503086870544) (lf 8117477228414757322822) (lf 2214830097)) (node (lf 1477237857281687620) (lf 1116998273187381306) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 136904835899561) (lf 1044940128319766570) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 92368641532036) (lf 3506545) (lf 8117459186528457113620) (lf 92368641532036)) (node (lf 31339370061833) (lf 92363808899096) (lf 31339370061833) (lf 31339370061833)) (node (lf 8929206034056162730178) (lf 9298140911126400680014) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315699) (lf 127556167467068) (lf 16846315699) (lf 16846315699))) (node (node (lf 720655664502898824) (lf 123156241842200) (lf 1044956066809085988) (lf 720655664502898824)) (node (lf 12550824083) (lf 1134992876326420508) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029609626) (lf 122604674252808) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227422780) (lf 630578717843881992) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10537361555) (lf 105565599850554) (lf 990900775847247920) (lf 10537361555)) (node (lf 1126004372998078634) (lf 9298122875837170237480) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 942187) (lf 1004423673115541524) (lf 942187) (lf 942187)) (node (lf 3440913) (lf 891787497708158984) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 8560235083095773691916) (lf 2483101701)) (node (lf 1368227) (lf 8264898028930557345808) (lf 1368227) (lf 1368227)) (node (lf 981897982089117834) (lf 963883582840553550) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943819) (lf 111057050353712) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 909818389160312868) (lf 7453250302387237781643)) (node (lf 10994520702000933650442) (lf 116561118134296) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14832804051) (lf 9298167939321234718810) (lf 14832804051) (lf 14832804051)) (node (lf 16712130803) (lf 1044942872669577284) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161436819) (lf 1008913529384468508) (lf 8560118003799113007142) (lf 14161436819)) (node (lf 65424633258023) (lf 864786797241417768) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510321693) (lf 828739303625916428) (lf 6510321693) (lf 6510321693)) (node (lf 2105583) (lf 8117233999950018412552) (lf 2105583) (lf 2105583))) (node (node (lf 33537319477261) (lf 119859653664858) (lf 990889782341763122) (lf 33537319477261)) (node (lf 1564847) (lf 8855274920576303972398) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 107764957872164) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 8117477194329896861704) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 8117315071340380995604) (lf 1006706695)) (node (lf 100617059377319) (lf 837748700360425488) (lf 100617059377319) (lf 100617059377319)) (node (lf 13893197967) (lf 1135024766727454806) (lf 13893197967) (lf 13893197967)) (node (lf 7449731119) (lf 909832140035276850) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301739535) (lf 107212047581200) (lf 127550328537124) (lf 5301739535)) (node (lf 26941189316623) (lf 1135030259721961496) (lf 26941189316623) (lf 26941189316623)) (node (lf 16577650887) (lf 1004384089891045384) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710259417144) (lf 108864469893190) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14295474325) (lf 1080956280485314600) (lf 828755793951522858) (lf 14295474325)) (node (lf 9076653868811560468630) (lf 9297978760649094119464) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520916) (lf 1004423672578670604) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658034801) (lf 6789149491433807593480) (lf 8658034801) (lf 8658034801))) (node (node (lf 720662262378037388) (lf 123156241842248) (lf 8560280143281303289912) (lf 720662262378037388)) (node (lf 5704851525) (lf 8265096203806836424750) (lf 5704851525) (lf 5704851525)) (node (lf 16040927463) (lf 860280998456541222) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 8559955859918876213260) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133852209159) (lf 3490145) (lf 7305739396888977145876) (lf 40133852209159)) (node (lf 26940786663461) (lf 8265096187314162008080) (lf 26940786663461) (lf 26940786663461)) (node (lf 50033618231379) (lf 1008923970718318664) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323209264) (lf 990896933730746424) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 26939175854089) (lf 1080971122617221136) (lf 909834881834975268) (lf 26939175854089)) (node (lf 62125695688721) (lf 864791194482688028) (lf 62125695688721) (lf 62125695688721)) (node (lf 67626206978123) (lf 891817738707189768) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599027) (lf 1044950575089516626) (lf 16980599027) (lf 16980599027))) (node (node (lf 31337759301641) (lf 1080971124630487086) (lf 882806686598234160) (lf 31337759301641)) (node (lf 16711622825) (lf 954855485617012776) (lf 16711622825) (lf 16711622825)) (node (lf 1585320401457348640) (lf 860288693830090772) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3219847) (lf 990866690986606600) (lf 3219847) (lf 3219847))) (node (node (lf 1319063) (lf 1080981571400237142) (lf 127551134302268) (lf 1319063)) (node (lf 98531217785703672605851654) (lf 1080969475899916342) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738633) (lf 1044940128051331110) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227955) (lf 828739301008605196) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 1044912086343712780) (lf 1138823)) (node (lf 6509830161) (lf 1080943082922508304) (lf 990900777458040902) (lf 6509830161)) (node (lf 1663051) (lf 7896134307331279798330) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461608) (lf 97862910623792) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5033287691) (lf 3309941) (lf 8117477200926966628372) (lf 5033287691)) (node (lf 101716168335497) (lf 1134999473395925016) (lf 101716168335497) (lf 101716168335497)) (node (lf 8929206034056095482002) (lf 8855419056655101018196) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306159701) (lf 891820491177246788) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5570207763) (lf 138551552344088) (lf 8117333095634495160358) (lf 5570207763)) (node (lf 8929061901273685835922) (lf 9298113862040845713436) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057755) (lf 105012755988492) (lf 68725987057755) (lf 68725987057755)) (node (lf 140754468946140) (lf 7305541231908302716936) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 12550627475) (lf 1008913531397734458) (lf 990902974870536240) (lf 12550627475)) (node (lf 68723570860061) (lf 8855446054063609479208) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 105013293514772) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 74774575808520) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 1044912087149379596) (lf 4630618117)) (node (lf 1315106069458231330) (lf 6862972500923845558288) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 6241738821) (lf 1117005970171428942) (lf 6241738821) (lf 6241738821)) (node (lf 15772246187) (lf 120959097602096) (lf 15772246187) (lf 15772246187))) (node (node (lf 1946296333) (lf 3506557) (lf 93461709930532) (lf 1946296333)) (node (lf 11745452171) (lf 131954281152536) (lf 11745452171) (lf 11745452171)) (node (lf 121510330785941) (lf 105012756471820) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880279) (lf 122608700784708) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944596496389) (lf 783718705078321192) (lf 7453367402570055188518) (lf 15944596496389)) (node (lf 93696104730989123407757334) (lf 8264925063722461151272) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556701) (lf 1004410478438940684) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056431) (lf 765686706262540296) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569869) (lf 131954281152547) (lf 7305793459875714990136) (lf 51131384569869)) (node (lf 140750441922720) (lf 963875885051199534) (lf 140750441922720) (lf 140750441922720)) (node (lf 7852564549) (lf 122608834625572) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 8560235080896750436360) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 8117333085738890510356) (lf 4765048839)) (node (lf 127005875314855) (lf 927847086018904080) (lf 127005875314855) (lf 127005875314855)) (node (lf 8781650092016033906830) (lf 1135026965750710362) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194287) (lf 1044957721042681906) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956871) (lf 783715955024183312) (lf 990889780730806308) (lf 9731956871)) (node (lf 91277957943850287122169870) (lf 756690504137375772) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101255893) (lf 1004393985495842824) (lf 15101255893) (lf 15101255893)) (node (lf 16712130745) (lf 945866978798223434) (lf 16712130745) (lf 16712130745))) (node (node (lf 1677910035) (lf 819750800632234030) (lf 7305793452179133595690) (lf 1677910035)) (node (lf 66524279136281) (lf 8855274917277769089064) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135030266232471708) (lf 105012756643852) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17249050865) (lf 765686706665242632) (lf 17249050865) (lf 17249050865))) (node (node (lf 990878240020267148) (lf 954876383787122766) (lf 945863679390810172) (lf 990878240020267148)) (node (lf 125358554259650) (lf 8855446057362144362542) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040911047) (lf 860288695038050342) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 76969840771084) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926016521) (lf 3260771) (lf 882786895388966932) (lf 40134926016521)) (node (lf 31339370061863) (lf 8265123208911926280208) (lf 31339370061863) (lf 31339370061863)) (node (lf 102158438020456222141603906) (lf 1135030259721961544) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17248952553) (lf 105015709433912) (lf 17248952553) (lf 17248952553))) (node (node (lf 10035172900632860393480) (lf 107213658325016) (lf 107759924707364) (lf 10035172900632860393480)) (node (lf 11216124826914795094032) (lf 954868684588482588) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 104576584825608357357895706) (lf 1004413776705437704) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 115456506323026) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330428900450345598996) (lf 878304194132918326) (lf 1044936275599491120) (lf 10330428900450345598996)) (node (lf 33539064487979) (lf 1116985074618269736) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843421) (lf 882810540257738772) (lf 1843421) (lf 1843421)) (node (lf 3326211) (lf 7748434226463977652232) (lf 3326211) (lf 3326211))) (node (node (lf 1269911) (lf 1117012567442522202) (lf 891820486144081988) (lf 1269911)) (node (lf 118211393151111) (lf 1080963973643829302) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129453998121) (lf 122606687518758) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506487) (lf 909804095509233676) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90117) (lf 3440955) (lf 7453286323483111211020) (lf 90117)) (node (lf 1564823) (lf 1135030262339436640) (lf 8117513256112264724548) (lf 1564823)) (node (lf 1035941177349128326) (lf 105565599105082) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108807751456828358694338600) (lf 1004410480452206634) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 92918464454791) (lf 3309929) (lf 1044916484390223892) (lf 92918464454791)) (node (lf 57727112241161) (lf 756690501989793816) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605092925651) (lf 8265096221399022469198) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679251) (lf 108864469516348) (lf 7852679251) (lf 7852679251))) (node (node (lf 79724190736521) (lf 12886237208) (lf 945866977925742628) (lf 79724190736521)) (node (lf 63225878437907) (lf 1116998271174115356) (lf 63225878437907) (lf 63225878437907)) (node (lf 121510733373595) (lf 990896930509520904) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298289549712696230074) (lf 120954064461916) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1946378259) (lf 963877534855512118) (lf 127550328635440) (lf 1946378259)) (node (lf 94905178124558541550600218) (lf 9298086847040151207976) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843361) (lf 909832138022010900) (lf 1843361) (lf 1843361)) (node (lf 3260681) (lf 7305739390291907379208) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335435) (lf 3342663) (lf 8560172032700990390284) (lf 1335435)) (node (lf 15100813457) (lf 7822122127965194256400) (lf 8560280157574954451026) (lf 15100813457)) (node (lf 6107521035) (lf 117660629778504) (lf 6107521035) (lf 6107521035)) (node (lf 7449960491) (lf 107764957872176) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476770955) (lf 3424633) (lf 990873289667346452) (lf 11476770955)) (node (lf 127555698237606) (lf 1080959575597105176) (lf 127555698237606) (lf 127555698237606)) (node (lf 64327135158341) (lf 9298239993616737894484) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724918087124272316500) (lf 945863686705791044) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10403094675) (lf 878304192388087836) (lf 891803990382477350) (lf 10403094675)) (node (lf 12349489300) (lf 9298140883638609985564) (lf 12349489300) (lf 12349489300)) (node (lf 8389369947) (lf 1004393985764278284) (lf 8389369947) (lf 8389369947)) (node (lf 1007727) (lf 630578722407284744) (lf 1007727) (lf 1007727))) (node (node (lf 8043618171440365453450) (lf 12885491779) (lf 120954064437296) (lf 8043618171440365453450)) (node (lf 1564735) (lf 9298275998224501112872) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 12818186276) (lf 1892547) (lf 1892547)) (node (lf 3375385) (lf 8560172030501967134728) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000343173) (lf 3162451) (lf 909808493555646484) (lf 10000343173)) (node (lf 30239724216359) (lf 8855220860888101011472) (lf 30239724216359) (lf 30239724216359)) (node (lf 182525104832524) (lf 1080980471687282772) (lf 182525104832524) (lf 182525104832524)) (node (lf 2072805) (lf 12818743344) (lf 2072805) (lf 2072805))) (node (node (lf 10537279629) (lf 3441023) (lf 97859890708516) (lf 10537279629)) (node (lf 8633913991695749628042) (lf 138546787188760) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 990909030104334484) (lf 122608834625599) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9150697582724241866934) (lf 945864779774967878) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182981046450943836164) (lf 107215269986344) (lf 8560199068592405823526) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 819747495990444072) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766869) (lf 909804096918732812) (lf 139103053766869) (lf 139103053766869)) (node (lf 1958111) (lf 891787497707962376) (lf 1958111) (lf 1958111))) (node (node (lf 86322065875085) (lf 136352529645688) (lf 882806689819557944) (lf 86322065875085)) (node (lf 614467) (lf 1135012670891589678) (lf 614467) (lf 614467)) (node (lf 1876165) (lf 122609640030244) (lf 1876165) (lf 1876165)) (node (lf 3522847) (lf 666609713080860684) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3293533) (lf 945837291111579668) (lf 11208351879)) (node (lf 127005875298439) (lf 1080969473349779472) (lf 127005875298439) (lf 127005875298439)) (node (lf 16107962574) (lf 1135039060378615920) (lf 16107962574) (lf 16107962574)) (node (lf 16040714415) (lf 891817741928415288) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222791) (lf 107215269789712) (lf 1044936275599491108) (lf 11745222791)) (node (lf 855780147877691534) (lf 8264898035527627112476) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15034138836) (lf 860285394489851912) (lf 15034138836) (lf 15034138836)) (node (lf 1153058410315186360) (lf 1044946171204460618) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12282159251) (lf 107215270035502) (lf 7748524317148222898218) (lf 12282159251)) (node (lf 12416639145) (lf 963875884648546344) (lf 12416639145) (lf 12416639145)) (node (lf 778319) (lf 860278798225293332) (lf 778319) (lf 778319)) (node (lf 17249018049) (lf 8560054936911655288840) (lf 17249018049) (lf 17249018049))) (node (node (lf 221207) (lf 1117005970372755534) (lf 1044943972181000252) (lf 221207)) (node (lf 1630279) (lf 837769591081353270) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 1004411579695415334) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359023) (lf 990868890009763852) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155659) (lf 3326269) (lf 7748461250260765179916) (lf 155659)) (node (lf 8191210140627507527822) (lf 1135043458626453624) (lf 990899677946413124) (lf 8191210140627507527822)) (node (lf 40136939708425) (lf 981890284366020666) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404841) (lf 909820589593149482) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 756683911430455428) (lf 3441009) (lf 8560172037099036901396) (lf 756683911430455428)) (node (lf 31338833158153) (lf 783718697226534936) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410953375891) (lf 9298122896727891165262) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880275) (lf 120959097602108) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940489) (lf 117658683621400) (lf 990907372917112868) (lf 9731940489)) (node (lf 12550856883) (lf 1008892084880998428) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029675210) (lf 1044957718224109576) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329235005) (lf 127558315049064) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3959644171) (lf 1080971125167358006) (lf 990899676335603760) (lf 3959644171)) (node (lf 138001260109979) (lf 9150539916047970631720) (lf 138001260109979) (lf 138001260109979)) (node (lf 942181) (lf 1004418175557320724) (lf 942181) (lf 942181)) (node (lf 3293453) (lf 8560117987306438590472) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3490121) (lf 8117477196528920117260) (lf 1089541)) (node (lf 319523) (lf 6862945479326081286160) (lf 319523) (lf 319523)) (node (lf 120410416439435) (lf 136352327729224) (lf 120410416439435) (lf 120410416439435)) (node (lf 2056427) (lf 108858027065392) (lf 2056427) (lf 2056427))) (node (node (lf 11476885643) (lf 3539321) (lf 91263491948580) (lf 11476885643)) (node (lf 127555698237576) (lf 102259413696536) (lf 127555698237576) (lf 127555698237576)) (node (lf 51132995510293) (lf 9298167937122211463254) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147479) (lf 990899676537126980) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 927848736091652124) (lf 8117369124431514189862) (lf 14161207443)) (node (lf 31339772796967) (lf 9150666010240467468316) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057749) (lf 76972189679628) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457138689183988937637950) (lf 7231790284410349322248) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537051025421) (lf 116561118781524) (lf 882803391284674610) (lf 33537051025421)) (node (lf 1581247) (lf 8855256906177794457646) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 105015708942372) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 8117459179931387346952) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221666949) (lf 3342675) (lf 81371645378580) (lf 13221666949)) (node (lf 88859811120685952419553314) (lf 819734301850910736) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12322920488879339913230) (lf 1008923977160851542) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211023) (lf 1004410480989077554) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973579) (lf 107212852977692) (lf 108856349163556) (lf 1140973579)) (node (lf 26941189349415) (lf 1117009263874179096) (lf 26941189349415) (lf 26941189349415)) (node (lf 14430134471) (lf 630578720997998600) (lf 14430134471) (lf 14430134471)) (node (lf 70926621122665) (lf 1004423676470984774) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14295408787) (lf 981891932425502760) (lf 1044926380800540710) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 8264961092519480180776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890928797) (lf 990868890009985036) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658067577) (lf 1044909887320260616) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506840682645) (lf 116561319460936) (lf 8117477220718175928376) (lf 121506840682645)) (node (lf 1663171) (lf 1135002771931070510) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 12818743332) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 7231790286609372577804) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 8117369114535909539860) (lf 13356032135)) (node (lf 8486322021408760414342) (lf 1080943082922901520) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131956429406352) (lf 1080980466318344264) (lf 131956429406352) (lf 131956429406352)) (node (lf 1657395039200723048) (lf 909828286174543928) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1187857) (lf 981891930814890000) (lf 120952453562404) (lf 1187857)) (node (lf 8781505959233624260750) (lf 864786796436111388) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16644833492) (lf 74773166522376) (lf 16644833492) (lf 16644833492)) (node (lf 8389615675) (lf 990907379560972370) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429905047) (lf 1008901984982138926) (lf 990885384295252010) (lf 14429905047)) (node (lf 136901614297257) (lf 1116998271979421736) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827023) (lf 105013292957716) (lf 1827023) (lf 1827023)) (node (lf 9482761497348356702400) (lf 882780298319101960) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 778255) (lf 981902379597906006) (lf 1044950569250865212) (lf 778255)) (node (lf 56630687883271) (lf 963875885588070454) (lf 56630687883271) (lf 56630687883271)) (node (lf 66527500754985) (lf 1004418176765280294) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326257) (lf 7453232280287582666764) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 882782497342455820) (lf 1204357)) (node (lf 6509830173) (lf 105562780139536) (lf 8560199086184591867974) (lf 6509830173)) (node (lf 1477220814650114056) (lf 1008908577555415098) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 136905372803241) (lf 105014769909802) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1138699) (lf 3539313) (lf 8560181044298291658772) (lf 1138699)) (node (lf 57728186064937) (lf 1008898681950502936) (lf 57728186064937) (lf 57728186064937)) (node (lf 8043744303020015894674) (lf 8855446074954330406990) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16309182643) (lf 127550328922172) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 123158389325848) (lf 120954064437284) (lf 1204243)) (node (lf 16308986035) (lf 7896134290838605381660) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956382669815962) (lf 860268902083624972) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025498824769596) (lf 6789032397843495747592) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10537361547) (lf 107215270133818) (lf 1044943972181000240) (lf 10537361547)) (node (lf 1126004372998078618) (lf 8265123222106065813544) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 106994141370981130044981282) (lf 1044940126843371540) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 945830694041911304) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 945832895347048460) (lf 4630585349)) (node (lf 1400995) (lf 9150341744470226436112) (lf 1400995) (lf 1400995)) (node (lf 1053955576127045770) (lf 981897981350068302) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943787) (lf 122609103093808) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 3391869) (lf 945847186716147748) (lf 1155085)) (node (lf 10994736874783047434250) (lf 117660629778456) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14295916741) (lf 9150666047623862812768) (lf 14295916741) (lf 14295916741)) (node (lf 16712130791) (lf 1044957722250641476) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 1080971123422527516) (lf 882796790993616934) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 783718698971414568) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725987057693) (lf 105012756185100) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105567) (lf 8559955857719852957704) (lf 2105567) (lf 2105567))) (node (node (lf 33537050976269) (lf 119859855229018) (lf 882806686598266936) (lf 33537050976269)) (node (lf 106115624272032) (lf 105564793798702) (lf 106115624272032) (lf 106115624272032)) (node (lf 7852597349) (lf 107758515421220) (lf 7852597349) (lf 7852597349)) (node (lf 3440925) (lf 8560199052099731406856) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3473751) (lf 8560036929110215540756) (lf 2617319431)) (node (lf 96218610196615) (lf 7822257235954015617040) (lf 96218610196615) (lf 96218610196615)) (node (lf 16040714439) (lf 1008926176184107098) (lf 16040714439) (lf 16040714439)) (node (lf 16175194347) (lf 945860937054306354) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154239499) (lf 878287698908119056) (lf 7785021476) (lf 3154239499)) (node (lf 61026184060967) (lf 6420223628153316507676) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430036119) (lf 105012487553032) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710125199416) (lf 108859436556358) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14295408773) (lf 1080971124227833896) (lf 7231952432688632627242) (lf 14295408773)) (node (lf 1515577) (lf 864793394311282728) (lf 1515577) (lf 1515577)) (node (lf 1008927827197329564) (lf 1044940126306500620) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658034785) (lf 747672308961034248) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117288054694580748428) (lf 123158389325896) (lf 990893080876646456) (lf 8117288054694580748428)) (node (lf 6778593349) (lf 8855392014166615818286) (lf 6778593349) (lf 6778593349)) (node (lf 16577798375) (lf 105014500917286) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 666609718449569804) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40133852209157) (lf 3514795) (lf 7453313349478921994260) (lf 40133852209157)) (node (lf 31338833174565) (lf 8855391997673941401616) (lf 31338833174565) (lf 31338833174565)) (node (lf 47834460741651) (lf 1008926169741606984) (lf 47834460741651) (lf 47834460741651)) (node (lf 1657395039200673840) (lf 990893079467360312) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 26939175837705) (lf 1116999919636250640) (lf 945863679390810148) (lf 26939175837705)) (node (lf 62125695639569) (lf 819740898920677404) (lf 62125695639569) (lf 62125695639569)) (node (lf 51133398212635) (lf 1004411577682149384) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599019) (lf 1044950569250971730) (lf 16980599019) (lf 16980599019))) (node (node (lf 31337759285257) (lf 1116988376039227438) (lf 891813885987192880) (lf 31337759285257)) (node (lf 136902151184553) (lf 981877083783888936) (lf 136902151184553) (lf 136902151184553)) (node (lf 12987084341976450695200) (lf 1004403881905946644) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3260675) (lf 1044909887320358920) (lf 3260675) (lf 3260675))) (node (node (lf 1319055) (lf 1117010368419266646) (lf 7453376426261984362564) (lf 1319055)) (node (lf 98531217821732469624815622) (lf 1116998272918945846) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738601) (lf 1044957720237375526) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326259) (lf 76969840869388) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 76973599064076) (lf 1204359)) (node (lf 10805813393) (lf 6198808649475800924176) (lf 1044943972986585158) (lf 10805813393)) (node (lf 6107553867) (lf 8855392020763685584954) (lf 6107553867) (lf 6107553867)) (node (lf 1117020816129425576) (lf 122607492284464) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 2885902347) (lf 3342709) (lf 909808496374530068) (lf 2885902347)) (node (lf 128105521160359) (lf 105564793585688) (lf 128105521160359) (lf 128105521160359)) (node (lf 1744981) (lf 9150566961834990714964) (lf 1744981) (lf 1744981)) (node (lf 68727597867109) (lf 1004411581708681284) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3422740499) (lf 756694358065217564) (lf 801731996492890150) (lf 3422740499)) (node (lf 12416606357) (lf 8265105201110486532124) (lf 12416606357) (lf 12416606357)) (node (lf 53332555816989) (lf 76972189581324) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056891) (lf 7453115184498247565320) (lf 1056891) (lf 1056891))) (node (node (lf 14698111123) (lf 1080971125435793466) (lf 990907372917112880) (lf 14698111123)) (node (lf 173726931304476) (lf 9150593959243499175976) (lf 173726931304476) (lf 173726931304476)) (node (lf 1876163) (lf 122605479559188) (lf 1876163) (lf 1876163)) (node (lf 3195157) (lf 7305793433487435923464) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483200005) (lf 3408207) (lf 747678904554389524) (lf 2483200005)) (node (lf 10773348921001831055364) (lf 864786795630805008) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5033730061) (lf 1135020368680943694) (lf 5033730061) (lf 5033730061)) (node (lf 1974507) (lf 120952655151152) (lf 1974507) (lf 1974507))) (node (node (lf 9887580933094851559428) (lf 3539325) (lf 93462515236900) (lf 9887580933094851559428)) (node (lf 15772016811) (lf 136352327729176) (lf 15772016811) (lf 15772016811)) (node (lf 14832804037) (lf 122606687084582) (lf 14832804037) (lf 14832804037)) (node (lf 16577880247) (lf 909835989198389318) (lf 16577880247) (lf 16577880247))) (node (node (lf 46731190542357) (lf 878301994170105896) (lf 8117450189224807006246) (lf 46731190542357)) (node (lf 101717107957927) (lf 8855220874082240544808) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369885) (lf 891817738975625228) (lf 8389369885) (lf 8389369885)) (node (lf 2056383) (lf 74770012209160) (lf 2056383) (lf 2056383))) (node (node (lf 85835946946058649289785356) (lf 131954281570416) (lf 7453367412465659838520) (lf 85835946946058649289785356)) (node (lf 1153027620231119008) (lf 981890283560714286) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852564517) (lf 111063492804644) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 945830696323792904) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 828743699055116308) (lf 9597689991)) (node (lf 127004935774343) (lf 954868683783176208) (lf 127004935774343) (lf 127004935774343)) (node (lf 16175079631) (lf 1080987068757049440) (lf 16175079631) (lf 16175079631)) (node (lf 16040943823) (lf 105015708975160) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745239183) (lf 878297594512916496) (lf 101159096746020) (lf 11745239183)) (node (lf 91277957943850287122137102) (lf 7600815248872875294748) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16711868629) (lf 860280996443275272) (lf 16711868629) (lf 16711868629)) (node (lf 17249018089) (lf 990902981514461258) (lf 17249018089) (lf 17249018089))) (node (node (lf 3691192343) (lf 878301994572759086) (lf 7748515309948968140842) (lf 3691192343)) (node (lf 66524279021593) (lf 9150422822457658785832) (lf 66524279021593) (lf 66524279021593)) (node (lf 1826911) (lf 76973599350796) (lf 1826911) (lf 1826911)) (node (lf 17249050849) (lf 7231889363602151653384) (lf 17249050849) (lf 17249050849))) (node (node (lf 990879889489035404) (lf 963883583041880142) (lf 990899676335603772) (lf 990879889489035404)) (node (lf 116561454579844) (lf 9150593962542034059310) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040911015) (lf 1004403883113906214) (lf 16040911015) (lf 16040911015)) (node (lf 3162411) (lf 882782497342259212) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40134926082057) (lf 3309923) (lf 891794094777925652) (lf 40134926082057)) (node (lf 26940786663433) (lf 8855419019271705673744) (lf 26940786663433) (lf 26940786663433)) (node (lf 102157552558725185994768402) (lf 1117024657037197384) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1974505) (lf 122607895478328) (lf 1974505) (lf 1974505))) (node (node (lf 10035244958226898321416) (lf 95668450738200) (lf 909835981346619428) (lf 10035244958226898321416)) (node (lf 1369155862660497424) (lf 963875883843239964) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 121510733439179) (lf 945860934235734024) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 1044956072647655516) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330428896601853558792) (lf 105565331415094) (lf 101162854842416) (lf 10330428896601853558792)) (node (lf 33539064487963) (lf 1134999473396187176) (lf 33539064487963) (lf 33539064487963)) (node (lf 17248821469) (lf 882786897200971796) (lf 17248821469) (lf 17248821469)) (node (lf 3350935) (lf 8117369107938839773192) (lf 3350935) (lf 3350935))) (node (node (lf 1269903) (lf 1080987066810892384) (lf 7748542345840383574084) (lf 1269903)) (node (lf 127007486173319) (lf 1135007169977581622) (lf 127007486173319) (lf 127007486173319)) (node (lf 66527500509225) (lf 105014769352746) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522871) (lf 945832893065068556) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 7231952416195958210572) (lf 155653)) (node (lf 1826967) (lf 1135030264486920288) (lf 8560235113882099269700) (lf 1826967)) (node (lf 1035945575395639430) (lf 927847088837476410) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751488355205487591464) (lf 891817740988891178) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 92918464454789) (lf 3342697) (lf 7305793440084505690132) (lf 92918464454789)) (node (lf 31339370061861) (lf 105563585478680) (lf 31339370061861) (lf 31339370061861)) (node (lf 118211795902611) (lf 9150539936938691559502) (lf 118211795902611) (lf 118211795902611)) (node (lf 7852679219) (lf 108858027065404) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956877) (lf 13087801368) (lf 990902974870536228) (lf 9731956877)) (node (lf 11289920815357227327522) (lf 1135012669683630108) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 138003407855819) (lf 990866691188293640) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 122610311397468) (lf 2072701) (lf 2072701))) (node (node (lf 3959660571) (lf 981891933365026870) (lf 891820483057057840) (lf 3959660571)) (node (lf 94905178124557991190806554) (lf 8043735271623384268840) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17248821409) (lf 909808494965243924) (lf 17248821409) (lf 17248821409)) (node (lf 3293449) (lf 7453313342881852227592) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3375433) (lf 7453376395475658784780) (lf 1597579)) (node (lf 15101075617) (lf 8855139796094808195088) (lf 990907374527807570) (lf 15101075617)) (node (lf 58829979607051) (lf 119859653066824) (lf 58829979607051) (lf 58829979607051)) (node (lf 8255266859) (lf 107758515421232) (lf 8255266859) (lf 8255266859))) (node (node (lf 13624254603) (lf 3449251) (lf 1044916485195890708) (lf 13624254603)) (node (lf 127554691580040) (lf 105565330522136) (lf 127554691580040) (lf 127554691580040)) (node (lf 46734814781461) (lf 8265123247394833252438) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936101522781798484) (lf 945863680263340100) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12013707411) (lf 105564056289308) (lf 909818389160394790) (lf 12013707411)) (node (lf 1458324) (lf 8855446047466539712540) (lf 1458324) (lf 1458324)) (node (lf 6241869853) (lf 860280996711710732) (lf 6241869853) (lf 6241869853)) (node (lf 974959) (lf 666607514057605128) (lf 974959) (lf 974959))) (node (node (lf 1286173) (lf 13087801416) (lf 7453367409167124955186) (lf 1286173)) (node (lf 516155) (lf 864791195690647598) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 6375735332) (lf 1892515) (lf 1892515)) (node (lf 3408153) (lf 882780301540491272) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221568645) (lf 3227987) (lf 945837291111481364) (lf 13221568645)) (node (lf 30239724199943) (lf 9150368766067990708240) (lf 30239724199943) (lf 30239724199943)) (node (lf 182525104783372) (lf 1117009268706312276) (lf 182525104783372) (lf 182525104783372)) (node (lf 138554573144292) (lf 7785406512) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 10537246853) (lf 3473791) (lf 101158828245028) (lf 10537246853)) (node (lf 1400973) (lf 1008919572671741976) (lf 1400973) (lf 1400973)) (node (lf 1761367) (lf 108864469721158) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 1004418178912763974) (lf 2039929) (lf 2039929))) (node (node (lf 10182981046451145187332) (lf 107213658587176) (lf 909818391979180070) (lf 10182981046451145187332)) (node (lf 100617327796375) (lf 7600878305864728363048) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733455517) (lf 1004413776973873164) (lf 121510733455517) (lf 121510733455517)) (node (lf 1958079) (lf 909801896485879816) (lf 1958079) (lf 1958079))) (node (node (lf 121506572230805) (lf 138551351337084) (lf 8117459206319666413624) (lf 121506572230805)) (node (lf 680003) (lf 1008901980485648430) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 120959097602084) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 666609713886167052) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3342685) (lf 990873288056373268) (lf 13355835527)) (node (lf 6715398561535624495238) (lf 1116998270368808976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15034073232) (lf 1135043458425127032) (lf 15034073232) (lf 15034073232)) (node (lf 8855513644349823500462) (lf 891813887665029176) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706439) (lf 107212047974416) (lf 101162854842404) (lf 13892706439)) (node (lf 1071961176664260774) (lf 8855193845887406506012) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 136354475983060) (lf 860288693024784392) (lf 136354475983060) (lf 136354475983060)) (node (lf 2056315) (lf 1044957722653294666) (lf 2056315) (lf 2056315))) (node (node (lf 14429642899) (lf 954858789453594670) (lf 8117459198623085019178) (lf 14429642899)) (node (lf 16711622839) (lf 981890283158061096) (lf 16711622839) (lf 16711622839)) (node (lf 1843423) (lf 1004393986301149204) (lf 1843423) (lf 1843423)) (node (lf 17248952545) (lf 801715503818473480) (lf 17248952545) (lf 17248952545))) (node (node (lf 221199) (lf 1135020368882270286) (lf 108859436351548) (lf 221199)) (node (lf 47834058006599) (lf 105565330669622) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 909832139229970470) (lf 1908841) (lf 1908841)) (node (lf 3211569) (lf 1044912086343516172) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 8117396131735627300876) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 702640708586242064) (lf 1044942873474957380) (lf 1318945)) (node (lf 57729259986953) (lf 1008911882130292794) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915945) (lf 945849386612178986) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 92368171745412) (lf 3457393) (lf 882786898610257940) (lf 92368171745412)) (node (lf 57728185999397) (lf 819747494782369816) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605092909203) (lf 8265123242996786741326) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880243) (lf 120952655151164) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805715085) (lf 117660831105048) (lf 1044950569250865188) (lf 10805715085)) (node (lf 12282388627) (lf 1080949679992668188) (lf 12282388627) (lf 12282388627)) (node (lf 8191345281055680184474) (lf 105012488208392) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227619420) (lf 5460866824533992112136) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6107127819) (lf 1116999922186387510) (lf 1044942872669356080) (lf 6107127819)) (node (lf 138001260044443) (lf 9298113868637915480104) (lf 138001260044443) (lf 138001260044443)) (node (lf 876647) (lf 990873288056496148) (lf 876647) (lf 876647)) (node (lf 3375377) (lf 828737106011947016) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3162443) (lf 8560199054298754662412) (lf 872488965)) (node (lf 352291) (lf 864783497095872528) (lf 352291) (lf 352291)) (node (lf 129206509461643) (lf 138551351017544) (lf 129206509461643) (lf 129206509461643)) (node (lf 1925323) (lf 122608834625584) (lf 1925323) (lf 1925323))) (node (node (lf 13624369291) (lf 3187075) (lf 882796790993436708) (lf 13624369291)) (node (lf 1400875) (lf 12885491736) (lf 1400875) (lf 1400875)) (node (lf 64327672045589) (lf 8855446081551400173658) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147447) (lf 1004423676336767044) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 963877533110681628) (lf 828753594928267302) (lf 12013756563)) (node (lf 65424767508519) (lf 6715398561528040243240) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332555767837) (lf 860285394758287372) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105595) (lf 7305577260705321746440) (lf 2105595) (lf 2105595))) (node (node (lf 18143888187405) (lf 116561320345684) (lf 7748542335944778924082) (lf 18143888187405)) (node (lf 1564859) (lf 864793394713935918) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 12818284580) (lf 1990851) (lf 1990851)) (node (lf 3522841) (lf 891787500795248648) (lf 3522841) (lf 3522841)))) (node (node (node (lf 882786900221427845) (lf 3359063) (lf 6789149498030877360148) (lf 882786900221427845)) (node (lf 88859811084653856798556166) (lf 8855256889685120040976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198023) (lf 1080981571198910550) (lf 13893198023) (lf 13893198023)) (node (lf 7584210991) (lf 891817741525762098) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140973575) (lf 107214597963811) (lf 115454224236580) (lf 1140973575)) (node (lf 26941189349391) (lf 1008923970718318616) (lf 26941189349391) (lf 26941189349391)) (node (lf 16577650899) (lf 1004379691844468744) (lf 16577650899) (lf 16577650899)) (node (lf 66528306077753) (lf 1044943978019749958) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537312389) (lf 1008898686447255592) (lf 801734195516145706) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 8855256902879259574312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218653) (lf 990896930777956364) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067569) (lf 74774575611912) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506840682637) (lf 117660831105096) (lf 8117513249515194957880) (lf 121506840682637)) (node (lf 1728707) (lf 8265069182209072152622) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 7785406500) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 7748299120674179547148) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7305658333200028598407) (lf 3440993) (lf 828743699323617300) (lf 7305658333200028598407)) (node (lf 8486322024707295297670) (lf 1116971880478736400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16107962512) (lf 1117009263874179144) (lf 16107962512) (lf 16107962512)) (node (lf 1657386792662138928) (lf 945860937456959544) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 9346855575561) (lf 1008895936393117712) (lf 127550328635428) (lf 9346855575561)) (node (lf 26941189333009) (lf 783712101901647900) (lf 26941189333009) (lf 26941189333009)) (node (lf 1794139) (lf 882810539452432392) (lf 1794139) (lf 1794139)) (node (lf 8255332411) (lf 990907373118521426) (lf 8255332411) (lf 8255332411))) (node (node (lf 963870385950048390) (lf 1008913530592428078) (lf 909824986230177840) (lf 963870385950048390)) (node (lf 12953526441) (lf 1135012670488936488) (lf 12953526441) (lf 12953526441)) (node (lf 1843297) (lf 81370236190740) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 891787497708060680) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614215221262) (lf 1008923975214694486) (lf 1044956066809086012) (lf 86441664369572614215221262)) (node (lf 98531217821735768226848834) (lf 981890284097585206) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 57731273269289) (lf 990896932522786854) (lf 57731273269289) (lf 57731273269289)) (node (lf 3162419) (lf 8117315066942334484492) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 945832893065166860) (lf 1335429)) (node (lf 2214797329) (lf 79169669234704) (lf 8117513257211776352326) (lf 2214797329)) (node (lf 1477237857281687560) (lf 1080966172667084858) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1117024664621465828) (lf 93466273767466) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 2885787659) (lf 3178869) (lf 891794097865015316) (lf 2885787659)) (node (lf 57727649128457) (lf 1080956277062172696) (lf 57727649128457) (lf 57727649128457)) (node (lf 8929188018558074372242) (lf 8855401042256591503444) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1126035163082014898) (lf 12818743356) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1812111379) (lf 131954482479128) (lf 127551134302244) (lf 1812111379)) (node (lf 16308920467) (lf 8265096193911231774748) (lf 16308920467) (lf 16308920467)) (node (lf 1810525) (lf 666609717040283660) (lf 1810525) (lf 1810525)) (node (lf 16980599005) (lf 630578718649188360) (lf 16980599005) (lf 16980599005))) (node (node (lf 12550643867) (lf 927848738104918074) (lf 108859436351536) (lf 12550643867)) (node (lf 1126004372998013082) (lf 9150566937645734903848) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892581) (lf 1044916484390510612) (lf 1892581) (lf 1892581)) (node (lf 3490065) (lf 990866690986704904) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409392645) (lf 3391821) (lf 8560280119092047478796) (lf 1409392645)) (node (lf 1466531) (lf 9297915697060171284496) (lf 1466531) (lf 1466531)) (node (lf 1053962173196812426) (lf 1008919579114340430) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250187) (lf 115461539381296) (lf 16846250187) (lf 16846250187))) (node (node (lf 1140957195) (lf 3416479) (lf 990883183660941348) (lf 1140957195)) (node (lf 10994736881380117200906) (lf 119859653066776) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14295916693) (lf 9298240000213807661152) (lf 14295916693) (lf 14295916693)) (node (lf 16712130775) (lf 107764958265412) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 1116999920441557020) (lf 990883183661121574) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 7600842277067709333544) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369941) (lf 882810539720867852) (lf 8389369941) (lf 8389369941)) (node (lf 2105535) (lf 666607519426314248) (lf 2105535) (lf 2105535))) (node (node (lf 51129237020685) (lf 123158188548192) (lf 891813885987225656) (lf 51129237020685)) (node (lf 140750441922744) (lf 927847088032170030) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047258181) (lf 122608700391460) (lf 7047258181) (lf 7047258181)) (node (lf 3473693) (lf 909801899304763400) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3490135) (lf 747678909788897300) (lf 4764803079)) (node (lf 127005338443943) (lf 8855274904083629555728) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893165199) (lf 1080983770222166106) (lf 13893165199) (lf 13893165199)) (node (lf 16175194343) (lf 1004423675128807474) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301985295) (lf 756694357259911184) (lf 882803388063301668) (lf 5301985295)) (node (lf 25841409253391) (lf 6715371533333206204444) (lf 25841409253391) (lf 25841409253391)) (node (lf 16577650839) (lf 122604673597448) (lf 16577650839) (lf 16577650839)) (node (lf 16712130793) (lf 122608835002438) (lf 16712130793) (lf 16712130793))) (node (node (lf 954848892909928580) (lf 1116999921246863400) (lf 7453313361573549899818) (lf 954848892909928580)) (node (lf 31339772715033) (lf 837761894499958824) (lf 31339772715033) (lf 31339772715033)) (node (lf 1135030266232520860) (lf 1044912086343999500) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657969249) (lf 8117315064743311228936) (lf 8657969249) (lf 8657969249))) (node (node (lf 990879889489084564) (lf 136352529055816) (lf 891820483057057852) (lf 990879889489084564)) (node (lf 4899512325) (lf 9150539919346505515054) (lf 4899512325) (lf 4899512325)) (node (lf 15638257863) (lf 860285396503117862) (lf 15638257863) (lf 15638257863)) (node (lf 3227943) (lf 747674506507878412) (lf 3227943) (lf 3227943)))) (node (node (node (lf 22541666230281) (lf 3539297) (lf 8117396136133673811988) (lf 22541666230281)) (node (lf 22542605918217) (lf 9298113855443775946768) (lf 22542605918217) (lf 22542605918217)) (node (lf 63228026216531) (lf 1080987063388209224) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194345) (lf 1044940129259290680) (lf 16175194345) (lf 16175194345))) (node (node (lf 26940249612297) (lf 1135014318145765392) (lf 990899676335603748) (lf 26940249612297)) (node (lf 1369121227842846736) (lf 105563585839132) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 50033349713947) (lf 909832137216704520) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599003) (lf 1044957723190165586) (lf 16980599003) (lf 16980599003))) (node (node (lf 84626873552489231146975240) (lf 1116999921649516590) (lf 909828284765110320) (lf 84626873552489231146975240)) (node (lf 1116998273120780456) (lf 1008898681950765096) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 12987084341976450695200) (lf 81368088805396) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3285391) (lf 74774575710216) (lf 3285391) (lf 3285391))) (node (node (lf 1564833) (lf 1135024766928781398) (lf 7748524331441874059332) (lf 1564833)) (node (lf 98531217821735768159698950) (lf 1135012671428460598) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642313) (lf 105014501474342) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359031) (lf 882782497342357516) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 7305793435686459179020) (lf 1335431)) (node (lf 12953329821) (lf 6420169578360718196752) (lf 8560235117180634153034) (lf 12953329821)) (node (lf 7181295691) (lf 8265105217603160948794) (lf 7181295691) (lf 7181295691)) (node (lf 1117024664621465768) (lf 105015708942384) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 5033517067) (lf 3252619) (lf 8117513229723985657876) (lf 5033517067)) (node (lf 128104447402121) (lf 95662343831576) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132995625029) (lf 8855446078252865290324) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867093) (lf 909834889686761540) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5570224147) (lf 878294296783290396) (lf 828753594659766310) (lf 5570224147)) (node (lf 12349489300) (lf 8265123215508996046876) (lf 12349489300) (lf 12349489300)) (node (lf 6241869909) (lf 122604942032908) (lf 6241869909) (lf 6241869909)) (node (lf 1056879) (lf 7748263089678137262088) (lf 1056879) (lf 1056879))) (node (node (lf 12550627467) (lf 1116999922454822970) (lf 1044950569250865200) (lf 12550627467)) (node (lf 173731159187514) (lf 9298167911833444024360) (lf 173731159187514) (lf 173731159187514)) (node (lf 1876131) (lf 105014500835364) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 7453367386077380771848) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3440975) (lf 81367081975828) (lf 4630683653)) (node (lf 10773348921001831055364) (lf 783705504831881232) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6241738765) (lf 963886881375436884) (lf 6241738765) (lf 6241738765)) (node (lf 2072811) (lf 122610311200816) (lf 2072811) (lf 2072811))) (node (node (lf 9731940491) (lf 3359103) (lf 882798990016725028) (lf 9731940491)) (node (lf 12550758539) (lf 138551351017496) (lf 12550758539) (lf 12550758539)) (node (lf 14832803989) (lf 105014501302310) (lf 14832803989) (lf 14832803989)) (node (lf 16577781975) (lf 909835982755938374) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182728842672787832836) (lf 837761900606865448) (lf 8560172046994641551398) (lf 10182728842672787832836)) (node (lf 101717107957911) (lf 9150368779262130241576) (lf 101717107957911) (lf 101717107957911)) (node (lf 105181121531399715726983196) (lf 891789698409218060) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2023663) (lf 828737101985251336) (lf 2023663) (lf 2023663))) (node (node (lf 85837127537679366701088780) (lf 131954281152579) (lf 7748515317645549535288) (lf 85837127537679366701088780)) (node (lf 1597507) (lf 1008911881324986414) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 111057050353700) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 8560280116893024223240) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134560903) (lf 3473755) (lf 81367887380500) (lf 10134560903)) (node (lf 100617059360903) (lf 963875883037933584) (lf 100617059360903) (lf 100617059360903)) (node (lf 15101190289) (lf 1117015865776078944) (lf 15101190289) (lf 15101190289)) (node (lf 16040943791) (lf 882810542673657912) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892722831) (lf 878301992559493136) (lf 882806686598234148) (lf 13892722831)) (node (lf 96218744414351) (lf 7822176177757792567324) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711950551) (lf 105012487651336) (lf 16711950551) (lf 16711950551)) (node (lf 141303956185273) (lf 990902975072010314) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5838675991) (lf 837765199141748782) (lf 8117450191423830261802) (lf 5838675991)) (node (lf 1405189058262908968) (lf 105564391145512) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 794719) (lf 105013292859412) (lf 794719) (lf 794719)) (node (lf 17249050817) (lf 7305676339897124077576) (lf 17249050817) (lf 17249050817))) (node (node (lf 270359) (lf 981897981551394894) (lf 1044942872669356092) (lf 270359)) (node (lf 125357547602052) (lf 9150666020136072118318) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781959) (lf 105014501015590) (lf 16577781959) (lf 16577781959)) (node (lf 3195179) (lf 891789696731217932) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79790579942186610048679940) (lf 3342691) (lf 909808493555843092) (lf 79790579942186610048679940)) (node (lf 57727649128487) (lf 8855446040869469945872) (lf 57727649128487) (lf 57727649128487)) (node (lf 102158438002440724053245970) (lf 1135039055815114824) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2105585) (lf 107764957872188) (lf 2105585) (lf 2105585))) (node (node (lf 10035244966473436872716) (lf 107214061027352) (lf 945864778902454308) (lf 10035244966473436872716)) (node (lf 1369155862660448272) (lf 981890282352754716) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 138003542139091) (lf 945830694914506760) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 1044956066809110620) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330428900450345598984) (lf 107215270101046) (lf 107756703416368) (lf 10330428900450345598984)) (node (lf 67624059232307) (lf 8043708250025619996712) (lf 67624059232307) (lf 67624059232307)) (node (lf 15101304993) (lf 1004410478975811604) (lf 15101304993) (lf 15101304993)) (node (lf 3482023) (lf 801715508247674888) (lf 3482023) (lf 3482023))) (node (node (lf 1564827) (lf 1080987068958376032) (lf 8117477227315245695044) (lf 1564827)) (node (lf 127008023044231) (lf 8855392018564662329398) (lf 127008023044231) (lf 127008023044231)) (node (lf 108807751488355205487820872) (lf 93464864096298) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3277113) (lf 990868890009862156) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 548869) (lf 3522875) (lf 7305739392490930634764) (lf 548869)) (node (lf 1564815) (lf 1117024662070427760) (lf 945863681672626244) (lf 1564815)) (node (lf 8486466157489704943750) (lf 954868686601748538) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205353373736) (lf 1004411579963850794) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 756683911430455428) (lf 3285391) (lf 7748515297854340235284) (lf 756683911430455428)) (node (lf 26940786647049) (lf 85766739034136) (lf 26940786647049) (lf 26940786647049)) (node (lf 133605361361107) (lf 8043744299713359953998) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986896979) (lf 111063492804668) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731956873) (lf 13086818328) (lf 1044946171204288548) (lf 9731956873)) (node (lf 11289920813158002606098) (lf 954848888547246108) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003407855771) (lf 1004423672310235144) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084797) (lf 127556167565416) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 6107144219) (lf 1008906383028650038) (lf 909834881834975280) (lf 6107144219)) (node (lf 102816351084699) (lf 8265096200508301541416) (lf 102816351084699) (lf 102816351084699)) (node (lf 843877) (lf 1004413777510744084) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 7748461248061741924360) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3424585) (lf 8117459182130410602508) (lf 1597587)) (node (lf 1008911880453062800) (lf 6420223621556246741008) (lf 1044950570056351826) (lf 1008911880453062800)) (node (lf 99740291233317385788735498) (lf 123158187999304) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181262891) (lf 122608700391472) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 3473785) (lf 91262686642212) (lf 11476787339)) (node (lf 1044936279962468488) (lf 1008906378532012056) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327135158293) (lf 8855446079352376918102) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936103172250566740) (lf 1004418178778546244) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14161191059) (lf 107215269888028) (lf 990883183661023270) (lf 14161191059)) (node (lf 1507476) (lf 9150593952646429409308) (lf 1507476) (lf 1507476)) (node (lf 68725718605853) (lf 765688908842614796) (lf 68725718605853) (lf 68725718605853)) (node (lf 909407) (lf 6789068426640514777096) (lf 909407) (lf 909407))) (node (node (lf 15944730714125) (lf 113262583898190) (lf 7748515314347014651954) (lf 15944730714125)) (node (lf 516151) (lf 819750794525327406) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 105015306240036) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 7453376393276635529224) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000375941) (lf 3277139) (lf 990873288056274964) (lf 10000375941)) (node (lf 56628540203047) (lf 9297942718657935556624) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 1135023667215827028) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 14966226992) (lf 1957999) (lf 1957999))) (node (node (lf 702640716170477700) (lf 3506559) (lf 4026925092) (lf 702640716170477700)) (node (lf 1392780) (lf 1008922871206674456) (lf 1392780) (lf 1392780)) (node (lf 12618104422856248672278) (lf 127556167467103) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528440393833) (lf 990900782491205702) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537312403) (lf 927848736896958504) (lf 8560235097389424853030) (lf 10537312403)) (node (lf 135801968418983) (lf 7896026211044618059816) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766813) (lf 945860934504169484) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 945830694041714696) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572230797) (lf 138551552901244) (lf 8560181064089500958776) (lf 121506572230797)) (node (lf 1614019) (lf 1080959575597318190) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 122610311200804) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 6789068428839538032652) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 1044916484390125588) (lf 11208417415)) (node (lf 8486322024707362447522) (lf 1135012668878323728) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16107815056) (lf 981901273039798344) (lf 16107815056) (lf 16107815056)) (node (lf 1974385) (lf 1004411580903374904) (lf 1974385) (lf 1974385))) (node (node (lf 13892968591) (lf 927848735286345744) (lf 107756703416356) (lf 13892968591)) (node (lf 1071961176664260750) (lf 9150341751067296202780) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16644751572) (lf 1004403881100640264) (lf 16644751572) (lf 16644751572)) (node (lf 8389615723) (lf 111063493148746) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282159239) (lf 963877534318641198) (lf 8560181056392919564330) (lf 12282159239)) (node (lf 106115288719529) (lf 1008911880922333224) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827035) (lf 860280997248581652) (lf 1827035) (lf 1827035)) (node (lf 17248952513) (lf 828737101985349640) (lf 17248952513) (lf 17248952513))) (node (node (lf 188431) (lf 1080980466318344227) (lf 111058459639868) (lf 188431)) (node (lf 56630687899719) (lf 927847088569040950) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243913) (lf 1004413778718703654) (lf 62129454243913) (lf 62129454243913)) (node (lf 3244337) (lf 76973598867468) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 8560117989505461846028) (lf 1106053)) (node (lf 2214830105) (lf 756683904919994384) (lf 7748542346939895201862) (lf 2214830105)) (node (lf 57729259970569) (lf 1080969476168351802) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803301) (lf 990896932791222314) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 92368641532038) (lf 3482023) (lf 7748524305053594992660) (lf 92368641532038)) (node (lf 57727112224777) (lf 105564390883352) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605361344659) (lf 9150566958536455831630) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315731) (lf 122610311200828) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805715081) (lf 119859854393368) (lf 115456506216484) (lf 10805715081)) (node (lf 16308953267) (lf 1116978477548503068) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956933029675162) (lf 74774576095240) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227619388) (lf 630578717038575624) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 6107389979) (lf 1135014320695902262) (lf 107759924707376) (lf 6107389979)) (node (lf 855786745484361882) (lf 8265105207707556298792) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 942183) (lf 990873288258060308) (lf 942183) (lf 942183)) (node (lf 3408145) (lf 882780298319200264) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409359877) (lf 3195211) (lf 8117513225325939146764) (lf 1409359877)) (node (lf 417827) (lf 756683907067609104) (lf 417827) (lf 417827)) (node (lf 1053962173398212802) (lf 954876383585796174) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1925291) (lf 111063492804656) (lf 1925291) (lf 1925291))) (node (node (lf 13624500363) (lf 3219847) (lf 891803990382395428) (lf 13624500363)) (node (lf 32438747488267) (lf 113262583201816) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327135043605) (lf 9150593986731289870426) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 1044942878508122180) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 981891931620196380) (lf 7231952430489609371686) (lf 14161240211)) (node (lf 30239992635415) (lf 6862972514117985091624) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389402717) (lf 860288693293219852) (lf 8389402717) (lf 8389402717)) (node (lf 2105591) (lf 7453151213295266594824) (lf 2105591) (lf 2105591))) (node (node (lf 33537319477269) (lf 117660831973462) (lf 8117513246216660074546) (lf 33537319477269)) (node (lf 1564855) (lf 837765193034842158) (lf 1564855) (lf 1564855)) (node (lf 8929278100447367282850) (lf 6375833636) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 7748542312855034740744) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3408215) (lf 747678906030800916) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 864793392700669968) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040714443) (lf 1117010368217940054) (lf 16040714443) (lf 16040714443)) (node (lf 7449960495) (lf 1004411580500721714) (lf 7449960495) (lf 7449960495))) (node (node (lf 3154255887) (lf 113262784528419) (lf 120952453464100) (lf 3154255887)) (node (lf 61026184060971) (lf 1008926169741606936) (lf 61026184060971) (lf 61026184060971)) (node (lf 14430134423) (lf 860268901815189512) (lf 14430134423) (lf 14430134423)) (node (lf 13872528070710259515448) (lf 1044957722384859206) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 117108525670533) (lf 1008913530189774888) (lf 8117369126630537445418) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 9150404808059149271080) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053717661) (lf 990868890211549196) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067553) (lf 747672308155727880) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506572181645) (lf 119859854393416) (lf 945857084602859576) (lf 121506572181645)) (node (lf 1613893) (lf 9150512897748741242926) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 14966226980) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 8117234002149041668108) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3473761) (lf 7231952420594004721684) (lf 1122313)) (node (lf 1384489) (lf 1134986279256653840) (lf 1384489) (lf 1384489)) (node (lf 1728595) (lf 1135023662652096584) (lf 1728595) (lf 1728595)) (node (lf 1657395039200722992) (lf 1004418177973239864) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 26939175854093) (lf 1008913528579162128) (lf 891820483057057828) (lf 26939175854093)) (node (lf 62125695688745) (lf 8855220867485170778140) (lf 62125695688745) (lf 62125695688745)) (node (lf 51133398278219) (lf 1004410478170505224) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 1004423677276291154) (lf 8255135803) (lf 8255135803))) (node (node (lf 13745439023113) (lf 1080959579020197934) (lf 101159096746032) (lf 13745439023113)) (node (lf 16711688377) (lf 927833887450136616) (lf 16711688377) (lf 16711688377)) (node (lf 1585337444088922204) (lf 1004400583371014164) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3187075) (lf 909801896485978120) (lf 3187075) (lf 3187075))) (node (node (lf 1319067) (lf 1008923977362178134) (lf 120954064437308) (lf 1319067)) (node (lf 98530627489893313900199942) (lf 1008911881861857334) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642341) (lf 1004423674323501094) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195187) (lf 8560036924712169029644) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 990868890009960460) (lf 1597573)) (node (lf 6509830169) (lf 1008885487810838544) (lf 8560280150977884684358) (lf 6509830169)) (node (lf 1477237857281671176) (lf 1116994970222919738) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 9150666052579048063144) (lf 105015306240048) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5033271307) (lf 3277173) (lf 7748542319452104507412) (lf 5033271307)) (node (lf 57728185999369) (lf 1116985074618007576) (lf 57728185999369) (lf 57728185999369)) (node (lf 8929206032956583854226) (lf 8265123246295321624660) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867123) (lf 7785406524) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3422724115) (lf 136352529055768) (lf 765703199339659302) (lf 3422724115)) (node (lf 133603213598867) (lf 8855392004271011168284) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510321755) (lf 1004384090159480844) (lf 6510321755) (lf 6510321755)) (node (lf 17249050845) (lf 7231754255613330292744) (lf 17249050845) (lf 17249050845))) (node (node (lf 14698127515) (lf 981891933633462330) (lf 945866977925742640) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 9298140890235679752232) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 1044957719029415956) (lf 1925349) (lf 1925349)) (node (lf 3522833) (lf 1044909887320457224) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483134469) (lf 3457357) (lf 990868891620835340) (lf 2483134469)) (node (lf 1315073083908046852) (lf 6715398548333900709904) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8634058124478159274122) (lf 1080977173152399438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250155) (lf 122609640030256) (lf 16846250155) (lf 16846250155))) (node (node (lf 1946263563) (lf 3441021) (lf 1044926379994693668) (lf 1946263563)) (node (lf 12550791339) (lf 123158187999256) (lf 12550791339) (lf 12550791339)) (node (lf 121510330785989) (lf 9298276037806919712880) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130743) (lf 107759924928580) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944596496403) (lf 1135014318951071772) (lf 1044926379994873894) (lf 15944596496403)) (node (lf 93696104730989123407855638) (lf 7822203205952626606120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820701) (lf 882782499154460684) (lf 6241820701) (lf 6241820701)) (node (lf 2056439) (lf 747672307484622856) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569877) (lf 123158390112352) (lf 1044936275599523896) (lf 51131384569877)) (node (lf 1153027620231119008) (lf 954868685796442158) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047258149) (lf 108864469516324) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 8117513223126915891208) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764852231) (lf 3539287) (lf 765693304540315668) (lf 4764852231)) (node (lf 100616656707719) (lf 105562780532752) (lf 100616656707719) (lf 100616656707719)) (node (lf 16040714383) (lf 1117012567241195610) (lf 16040714383) (lf 16040714383)) (node (lf 16175194319) (lf 1044940128856637490) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956875) (lf 756683906732064784) (lf 945853783786012708) (lf 9731956875)) (node (lf 61026049777679) (lf 864783497901178908) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798001593970114710) (lf 860278797419986952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456441) (lf 945866985240674378) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237015) (lf 1134999476013858856) (lf 8117396148228301717546) (lf 1237015)) (node (lf 66524279136297) (lf 7600896320263237877800) (lf 66524279136297) (lf 66524279136297)) (node (lf 1135028616763703452) (lf 1044957718492545036) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050873) (lf 8560036922513145774088) (lf 17249050873) (lf 17249050873))) (node (node (lf 990879889489084556) (lf 138551552344136) (lf 909834881834975292) (lf 990879889489084556)) (node (lf 97926681115941660810297348) (lf 8265123225404600696878) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 1004400584578973734) (lf 15638257831) (lf 15638257831)) (node (lf 3309863) (lf 828739301008506892) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40133852274697) (lf 3162467) (lf 8560117993903508357140) (lf 40133852274697)) (node (lf 57727112241189) (lf 8265105194513416765456) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033618214931) (lf 1117015860944044104) (lf 50033618214931) (lf 50033618214931)) (node (lf 1974511) (lf 1044936275599810616) (lf 1974511) (lf 1974511))) (node (node (lf 82208726765350394861289480) (lf 107212852920344) (lf 1044942872669356068) (lf 82208726765350394861289480)) (node (lf 1369155862660497448) (lf 927847086824210460) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 104576584825608357357961242) (lf 909801897895477256) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 115461539659858) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330320810210796666888) (lf 1135002774548742190) (lf 990893079265738800) (lf 10330320810210796666888)) (node (lf 1531963) (lf 1080956277062434856) (lf 1531963) (lf 1531963)) (node (lf 1585337444088922144) (lf 81370236289044) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3293443) (lf 7231925392399170682888) (lf 3293443) (lf 3293443))) (node (node (lf 1826977) (lf 1008926176385433690) (lf 8117459212916736180292) (lf 1826977)) (node (lf 127008023109831) (lf 1008906378532159542) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 91267250511910) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424567) (lf 891789696731316236) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 7453367388276404027404) (lf 1597575)) (node (lf 15100813469) (lf 864776900026007568) (lf 8560280153176907939914) (lf 15100813469)) (node (lf 5302214667) (lf 113262583201864) (lf 5302214667) (lf 5302214667)) (node (lf 1117024664621449384) (lf 101161445556272) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 9597722763) (lf 3375481) (lf 945837293393559572) (lf 9597722763)) (node (lf 128105521160329) (lf 927837185984806936) (lf 128105521160329) (lf 128105521160329)) (node (lf 64327672045651) (lf 9298167936022699835476) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936103172250681444) (lf 909834883244310596) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5570453523) (lf 783715955829489692) (lf 91263492030502) (lf 5570453523)) (node (lf 1507506) (lf 8855419025868775440412) (lf 1507506) (lf 1507506)) (node (lf 68725718605909) (lf 860278797688422412) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056863) (lf 8117197971152999383048) (lf 1056863) (lf 1056863))) (node (node (lf 14698111115) (lf 1135014320964337722) (lf 115456506216496) (lf 14698111115)) (node (lf 1423205656064114716) (lf 9150666016837537234984) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1925351) (lf 122606686879780) (lf 1925351) (lf 1925351)) (node (lf 3293461) (lf 7748515291257270468616) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 828743699055018004) (lf 4630814725)) (node (lf 1315106069256880132) (lf 7895990169053459496976) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6241689613) (lf 981901279884951636) (lf 6241689613) (lf 6241689613)) (node (lf 1974501) (lf 127556167467056) (lf 1974501) (lf 1974501))) (node (node (lf 10537246859) (lf 3383707) (lf 891806189405683748) (lf 10537246859)) (node (lf 15771984011) (lf 123151745351704) (lf 15771984011) (lf 15771984011)) (node (lf 14295802005) (lf 12818571312) (lf 14295802005) (lf 14295802005)) (node (lf 16577781943) (lf 1004413780866187334) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981046451145187346) (lf 878304193193394216) (lf 8117459196424061763622) (lf 10182981046451145187346)) (node (lf 135802102669491) (lf 9297942731852075089960) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218715) (lf 1004411577950584844) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023647) (lf 74770817515528) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280084) (lf 131954483134576) (lf 8117450199120411656248) (lf 85837127663781805736280084)) (node (lf 565315) (lf 1080969475363045422) (lf 565315) (lf 565315)) (node (lf 1908965) (lf 122609103093796) (lf 1908965) (lf 1908965)) (node (lf 3473695) (lf 990866692597579784) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 882786895388868628) (lf 11208302727)) (node (lf 127005875364007) (lf 981890281547448336) (lf 127005875364007) (lf 127005875364007)) (node (lf 16174932113) (lf 1135030264285593696) (lf 16174932113) (lf 16174932113)) (node (lf 16040911055) (lf 882806688410271800) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222795) (lf 878304191582781456) (lf 945857082320945188) (lf 11745222795)) (node (lf 131403384971431) (lf 7895963154052764991516) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711950549) (lf 74773166424072) (lf 16711950549) (lf 16711950549)) (node (lf 17249018041) (lf 1004423676739420234) (lf 17249018041) (lf 17249018041))) (node (node (lf 5838659603) (lf 878304193596047406) (lf 8560172049193664806954) (lf 5838659603)) (node (lf 1405189058262794264) (lf 927847087629516840) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 778331) (lf 81370236092436) (lf 778331) (lf 778331)) (node (lf 17249018097) (lf 7453250292487068925960) (lf 17249018097) (lf 17249018097))) (node (node (lf 270351) (lf 1008919579315667022) (lf 107759924707388) (lf 270351)) (node (lf 1026937276495052932) (lf 9298239972726016966702) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 882810541465698342) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 909804095509135372) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79791760605864921497911300) (lf 3178857) (lf 945837291111677972) (lf 79791760605864921497911300)) (node (lf 31338833174537) (lf 9150666003643397701648) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438020455122562727954) (lf 1135043453861691464) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990771) (lf 107758515421244) (lf 1990771) (lf 1990771))) (node (node (lf 10035244966473436872712) (lf 107214597963800) (lf 990900775847247908) (lf 10035244966473436872712)) (node (lf 1466419) (lf 1008911880117026844) (lf 1466419) (lf 1466419)) (node (lf 121510733439131) (lf 1004418174752014344) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250171) (lf 1044957723861254236) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428900450345582600) (lf 107214598111286) (lf 108856349261872) (lf 10330428900450345582600)) (node (lf 33539064422427) (lf 8265069178910537269288) (lf 33539064422427) (lf 33539064422427)) (node (lf 17248821469) (lf 891817739512496148) (lf 17248821469) (lf 17248821469)) (node (lf 3178761) (lf 828737102253850632) (lf 3178761) (lf 3178761))) (node (node (lf 1826971) (lf 1117015863829921888) (lf 8560199085085080240196) (lf 1826971)) (node (lf 1035945575865442498) (lf 8265123229802647207990) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 108807751488355205487820840) (lf 105014769451050) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359035) (lf 1044912086343614476) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p38460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aee34992baa54b0f2c952535b80c24a02955c3cb25554a6e1e0929a87bb0f1c1ee44878ace121a92fc3b124bd4d6602487f0a497170492552418a8e49023f7c04b0fdd0b961d882e485d70ec417544598ad61162285c5670a150f6e1e383da87b30f1c1ec4437879610da218c3cb086110be1e5842e86970ebc1a5434f875e0d3a1a8c3af06a112461e68490872f0eb41cb4391875a0e421c7c3ad071d09ae118826a84cf08c4133426d846209b224cc3cd0931124e1e6849284cb08c413244058792101226bc56909ad0d261d78348869b0ebc1a64319846a0c62161c2330585100e1e4840287ff0f241ff440187921002219c3cb086510d61e58434892f0f3424b43b587560ed21d9c3ab0765144e2b385128a1f159c287450d8ace1432288c5670a2148de1e59236880f0f242035307879a4c1a9abc21d259d49ee1d7927aa6ab012492752c9822e0c1c9648142a6a705e49a8c86d0f4f22943d3534f807a0f5a42ac87310a91fde45287f6a69b1a8c9a5c3d7102e22629a4c11725c14d1e10e83b8a68b1e7c44c53438bbe175c37153418e8e0b84105440780d61784203533f846a1bdc3788318a67b038c06f802887af0efc1eb533ba0ca46040d98ffca6731bd42a38718a66f2ab45f2835516b912561e68494a66b0ec406d925ea66706140df5331894e480a997c0d704154cb62df861a8f73203c3dc532b831e1bbc23884f6a6531bdc1c845778aba15da993c5d70c354c9632a86530b5d4c8e43688a3914a228a990c55d042614b42b9531fa63e2a3c1ac8b40a63f0d6c1ab8aa4a63b030c0ec531b988631342388c54a6334c6498d81b703723c3298dcf3103663c7a98ccf291e2a06d47ca5317a146482c2529224a5c30efc01e814125c20f5a24ac69309294c4e9898abaa62b064c05f81d0a26b463c83484a5233d12560988494a0a30f2c31c85ae9fdb41447f681b322690e4e1d683928fc320343f0531396d60d545f95311824e125a987c017003e021a986d30526114c2e2b4856509c94c2602f826aa60f159c2b48490a60b177c2ed8746860f08bc183530385e22f02980c3cd024e125297fc6f707250ede3ae83b6a5fb0f3424a478590ce1e1297dd2c70c5216ba97cc04301194bde1e485d5080520b611885d704cd1f8e41687e2a5eb033c16d4395875a0e52979c3ad0dee0e52978c19503ad0ba61d882e8a5df0eac10e83b2a5db16d430152eb845a025415852e985ca1976330865d0b5d4b9e20785b507ad4b96116809d0569205e4338816a5c7046401d84a724e649ac0a0479f90ce1e7a970c8190f4320343d052df9f6e3efc2518fa0a5bb167c2d08702a5b7165c2cc8702a47f178491f52d98b7e175c95652d787561da411283b6a5ab1d54326877ca5a71da411283b8a5a319341d482f1019e0b62967c75d077115d62ae87550ae94b3611083b88fb3030c05f87d900c600a2965c7db0f894b263f68798a58f4ab43ab8746a58b0f242b58569080d4b0e36b86dd0e8d4b0604e82b2a57f0ae415d84348fdb22b43f652bd85de28ea95dc13109310cde1d38336a5731e0440952b7867648fa95ac0a508614ace45f87e2a56315742ba81bd255f21ac3d8c8b50f614ab637986f10b5d09a61188268a5570294219523f846248fa1ddc3ab07754aa60c384f8a54f19341778670a54b029421a44878df2121c287487190e621c2951c3ad0dfe194c3a352a18ace0eb4380874687bb012c1ee529f81b6076e110811083b307640f781daa53b12bc08b8142847b16dc11e529b8b9e01641f95299815616942d1859f05860664014529784ea4a5611d929380fe4a463e38781915e1e02947c10b01154a3608580c6a5171bdc3a35289909a22fc3d15287851e08ea942c76f10214a0e144823aa503166c2ca8402847f08a401b823ea4ff06940a1527d845208fa93dc6c102d60d3293cc66708cd49de0858088a4eb129c08c8142a4e716ec11f5271842607b42b987bb117e21a2937c3c50d06046423f526d828649ae3e5879d910e1e72934c15d0d56499e0be92658da2498e3d58873115149860f981f105d21cf41a7525f8cb20ba292ec3a702b61ab419c86d124b71fd445f889e81231bd4287408f8122003c04752598c2a495e36a86db0e8d49561e58639015e10ca929c1230242082a173c3b105cd48b62b5866308b11f660e181c9017e082c0908231018e00a40e181c924591dee3bd87d8a4a31f5c410c867104120b645f8888903722b4416476f8ede206a423c81b115a21fa41bc88f106d1f6e45687da8eeb1dd44234007800e0004440c5cb07e11dc63b88880903b1dc440e47ef878e12fc1ed47d38fa622bc3f7524f878e17041ee42e387620b8a3eec7d3115e1f72926c7510d9d492e25f83df878e0f7a3e8c8ad0fa11fc61e383dc8fbf1fc444e87dea4931734301524790de1e4e4478792a48b05940b48028a487059c0b1802887730eac1dc52418dea065c287523f80d609aa3bec86f0efa2234337523d81060214014523ba01a03cc7c4523983e207e40eb51cba47246fc21d91caa47310f421f91baa46f064c0cb8434a46b08c400f85a304d948ce0f981fb03ad473e254849d239d08ee114823aa46326fc47182f112c548be031922d80ce082a1f0c04907c148ae915922d005a00c47e1522da4563c9401b8f0ca45700bc01a803b1e1d) (ReplayFast.packedGroup 6 0x5d2a2fc053049d51063319440a8bb4ddc233545b84020d42a2cc07702f9515e10992bea8ab1ba4388545385e219baa28d439037d513e297853b164d51360218088a89720fc43754498ff623025e7c0d1019e2f3aa23c49909854db63a7936ca88b4cf41745443879a0f2c286544181ce0ba2a1fc19503a94f1e9e3883ca87b066c105542b86ce0eec3978731285550ee3dc81c0a8731edc40248bb830a1bac45d81c0a86f1e9c3dd543580a61734986543385e601d49b4543185720b9aa17c3a50ffe1de41c08157285b0bfc1a6542b84a20ba4100834ea85306241c05427856e4dde0739376a84b01bc12085e505514fce1d693f2a847010c9898028a6d74dac9af5421808a0f6a9fdc21302764fec990541f8ace065c105541d832e15040eb541b83420e4aa0cc0c90ef1505e09d81bca82b216c43553b7a76e0f5a9ebd3d7056e0ee40f781f327a5504e42688690aed50463b392cc832706440c9923ca81f0adc979540d826a05e29e6c1852799502e0c8819300514f361cc93cca813056c0be540784424b3aa02c19703ad1efe3c987bea80709041a7540190b620ea9ffc5f900f24dca9fec57727f74d440bf53f99ffa3fd421c8ff8a7ef1ae43a353f58836194422453f38df60e4c346c68d0e8d4fc610e93ef8ece0ee29f6c60327d71dc43e353e98e620ba29eac19527a9461e9f4843f087a461a9f4d18b087646629f3c63705854f963b693e38f8a49f2449c0cf0c9a224a9f0c2b7273607ec97953df904e10529eec211257e4e8e1cc93a2a7b71e4c4378570a7b31d3c9af53d7856e1cb4398839503f64e6a96ac2f125a94f5615b93d3a7364f4639c8394a79f06149e6c6eb07054f2e0598442a79320a4437487b90f64f1e42884c8a78b21c42b753c3843201dc9e0c57726a205f29dfc04907b54ef6037824105494eee0e087b110d615c29dcc23b276f1f3c40c53b58dde106c27c53b3a4860d3a9d8c0d508954ebe3808512a75b18fc2d753ab818202f401453a98a2614442408558a74f1abc9d2c16109914e8e0c28533042621ac3d880b903814e8602380c6a73f158c06a8778a73b036c9cdc2b705cd22ee38887b98f7222ea9ccc18f09f14e5e2eb8268a72b170c1ec539382ba05f29c8c1970a214e3e3258448a71b1784202538b8dd213e29c4d3830cdd21860d087010a211eb60bb871d8f5a2182339c383055a0b9a336c6730e3a19b29c3c21326bd4e1606d82e6a6f3036c9bc52af83824abc9af5383a6fa15da9c0c3e508294dfe0c386e908e311c427b537d90e222429bdc0db056e4de632c82e6a6ef198c17353758b820f629b9c0ff0f2e19c29b8c77510294dbe37484f6a6db4d7c388936b912e21aa9b4d24701fd4d9e14190d0a6cb225c388536390f221a29a0c77910d14cae10e83baa627016c02e820aa61b1ddc3e052f583da21f2449c0fd0cde1e5e3cb8892a5d3006404352e78b724d32971c6e911494b6606880fea58343242dc90d2a57f1d3c95ec53326bd4ac6251905ea55320143a7853310e24d7a94ec65905c91f6602387d8a52f0ec49a052718aba49c2947c3b125d14a0e118930ca4e7084c958526180624a5a2b9c7530ae549761ac925c9193157c99548c780664b9a462c3a925e9230e98f9312917f0bcc95e48b584624b62459c22925c522be31392c0915b0f2c95f48a58abe4aa244ec1f524c122061e08880911f00ec93948738b7649f211ec2290479219e01e929c90bf0104947480f8b6e4a0a11bc229046d0b661d482d8856b08b415a42b3845a0aca213c3c3084d0fb61e083ec87e70f041f94339874e0ce2127c22b049d092e115824a849b08ac12642498456092216dc3a905b50cd61d3833486670e9c1994239845208e2158c22d05610c261178308860b08bc182447d878a11f21f7c3c107dd0fc61e083f087eb0f041fa4479878a11e223dc3c508f513e62af84f88893158c22447bd901e1ef2403c80f100d1fee40787fa8f5b203c3d64797901e1e5a0f6c87303d91ede43987b6908321cc420482b90e6217a3cac8730f292036439882a8f5721cc3d5400d901a0032405c80d10151fae40687ea8f9f20343e74787901a1e1a3f9c80d0fe51dde433877690c7219c431478b90ce1e2a424c86710912236447888c907f223c41f4829911e20a2428c8a510a1209e4528826912f22d4459485b916a216a41ac8b51069200645a880090f322fc43c4779917e1de242cc8bf10b1213645f884c907322fc41c47ff917e1ffa3fac8bf0fe9221e44388969013221c40447fd910e1ff2418c89d10611f9e44e87e68f1322743c447e5915e1f9243bc8ad10ed1db6456876c908722b4421472b918a1caa460c8c90e5522f6460872a90fb231c395487b91861caa43cc8bd0e55164e43c859290ef21dc2c947c390fa164a3e0c87b0b2507b63e081ec8f7f1efc0f647bd8f8607b23ddc7bd03d91de63dd81ec801b1de400647778eee00323b9c77300191db63b6800ca6c3012c26083de870b0e941c24381874a0e021c1c3a5070513de2af84f6898f158426344c98ac21322225c563089511fe1e2847ea6bf15742b9456f8aba15ba2b8c55d0ae14ca61d693288123159c04843b787560eda984c23126110f861e383e0a0a308cc82852ff875a4bfa988c3cd26214ade2f092b6a6bb08642ba52e58c4e4b9295ac3cb2569)) (q (ReplayFast.packedGroup 6 0x376633d84629bab113492a4dd386e20a8a6e8c5cb07d936760e781549ac7132c68fc061080932f62bc84e48e1315e4271437d86fa377234fc06124ed0df66fa8d9d06fa37c42db869f007649f43e588870f9a1e7c3e288430e1204d465e83ad07460ebc1d883ab29e20c9c192835305fe53e46f49275094e11f40d981a9035e1a9468f839917c22eb416294671ba20b346e9469f9b3a0df46f885b71ac637641a9831b1bba3754a24826f04721f2c404869f1bca0de46ef8dd09bcb0eb41d783ab17c22aa41cd949102b6083c3fc87ab02f1377e1be8d63289237741d683b10c5e0b1415282c31a3e010c01080af1bca377c0d281b902aa12f46f64ddf9b3a0df46f88df50b6e512413782390f9620246ee83a10e1610ec6f68ddf29a712ec1ed469f9b3a0df46f885b7289209bc11c87cb110e358c6ec83711bea53c418d8dd51bba0eb41d883ab18221a7c35183790732126c6e88b030c5e0b140a683db0586347c6ef80af08763792a24cd631bb237d4a78831b1baa37746ce837d1be216dc1d683b107565404a69823916a61f2c1bc88871ba21a8c31782c509360b0c68f8011015e0f6ca248de4a9a70df46f894d31b39540e3e588870d3d54061d783ab0d8a0dd2a7fc3af07620eac5d28359153537666ce837d1be2376414687350e820eac6fa86e30d9a0a8c5b5437d9b3a0df42dd8df486fb0df46fa54fd8af2154aa78c68529e23752384c119022e37a4a7c8dd486fb36741be803b24fa1f2c44387cd0f3e1f143f687091baa045c342830729fe53f435254ff893612bc9ba8ddea9fb367401d85e50d460504a7dc74b24b91c266ce837d007649f43e588870f9a1e7c2f283ad075e0eaca7894f91bba37a493a84a711661a943518709073249745f054f9875a0ebca7bc1310d260c62a7ac62d0c8953ce2e094d487c317041f054f1875a0ebc33f8683063204c46f4437d86fa358aa76c6c5097a4d862bc84ea86fb36741d683af1bba0df46ea831b024a37646fa83190b7619fc9b094f324fa1f2c44394ed29e21a8aa79cd9d005600fc9278ddea6c30eb41d7812506321a4c6f493611be953c63858ded075e0eac34e84bd17d20d6455854ed875a0ebc09283190d2637a433f8d9d1bea16ec35293618946377c925c04b24950df61d683b10b7e0df4162862f1a3e0b0c05793611bc9512621d8ddea6c310f421d93611bd90df66ee85bf06fa010c6ce8dd106f20b1ca24924f1bbe16f401f927d0f8a1f2c3ed880925ca0ad41cd839d1bca024c0d2870529e1000e0018005056a1f7c184544986f216fc6ce85890b2218843138de5014a10d4a24927d007e53b2a24c7c50f961fb4404830907360e7408f853b1bd213ec6f6437d86fa374a66bcc6106b22fc21becd9d19ae00c46ee8cbd075a081c1d181f5075e0ec41d58287046e1f243f394f31a3e04440798a2d149e292451d82fd05420df432683711426299435694910ea25122a79cd9d19ae00c414382370f9620243e287db1bba011c1628dd106f216fc1cd92e5073a06946f28705014a53c631692ab0c8a117c06354ef82824d1435154ed8fe2377a9b0d3611bbd53ae2bc85588f131e243e454d9a9b208ea935c14124d608f2a74c40d0b9601541f954e780760504935823aa9cb10242e592eca9c7132c98054e18996537e2ea8404a9bb1a2408f847ca9b749f4a6cc6a329af221c3e554d5808a1fc2a69c2891ba553461d783b1299f017c13254538c9a514aa66c3a50dd621e2a65c23304620b92246c48d09ad1a36348868ca9931bac38854c78af21192a18c029267a50c2a62c03b046d530e05c82110381530617382e9057609542d754bf8c5e1912a5ec7750b2552ee355815d099152e6018828b0b764a460409291047552de0d087010a1d52d610b807727f952ce06b80d9005152c60c286eb0701527e35f8350a92708841b9949ea53f088406d929f29260b9aa57c15d0d56131a9e7c399279e5244401c7f71005200640088bca95b14ec45d54aba326102c8c654a985fe0c9294fc2c5253d529e11083b2a94b0a2c86854a38b7a0f5aa50c36f293f1d8c1dd549da93a527c871828722f1527e14a828f218952767b38f8b05123cf245dc3991175526e436886f1146223436887250cd552662bb9491292f1fec43a5495a48600a4186834ca9271cc41dc548d86220e4a600c22118014a7e110929f18030db41d94ad1996a2b44600948d18f151d61ac9474a9230d64a47c15b0d5a0ce2a46c5f524b9522e0b584d6a9130e649b65487842e05f2a42c6ab0d9d51d60ad9476a53f4a7c966876701b61cc4174822128ea501c15d83b306c24c242ca8644825f06440e8412b825e04ac1055483890213a2591c52f0a62145c5915481808a0232a3fc45908c551f60a881d0a8f714bc58cc5310a522c62a3cc01100320232a3bc7532783085c9e0547585ce0b8c398866107760db41b09308a8e706540e85471875a0654105546f832a0e52a04c07728114e663779398a8db1534a35c21f25e1187e108874d0172224a30ec61d0b2a187a95fc0b904224afca34d24701f9503e0ca940e915b198c9bb80e705d222b41298255080a1162a33c1610d5e07b43fc8336a8cb038c12e82e8a8c71efc07e53418aba05749a08576a8c306141d2821128c206ec07780f30f761e9c0ba54618f661ebc3d3877901e2) (q (ReplayFast.packedGroup 6 0xc7a65ec40f25da1b347318e7100aa0fcc2628cbc9103000442083af0762394ca8b803f04761f1c3b887cd102e1f143b783bf045237c410381f519e21024a9883d70c021a6424d84a90cce21dc68184e7098a0fb42239501022215e42344841807e0efc11483ad075e0ec4137828f04ca099ca6895052a2e00642cf8ce305861a1466d927d0f8a1dbc43b862711011f8e692837d10820df46928e5104720df46f88d251d32172c3e387710fc617fc30086cd081a3974a928cec8fc71f1c3b8837d1be2349474c85cb075e0ec43f18603081a33b4729c05f2a4a09b42d09537064d1f8e3e687850f8a1dbc1be8df11d32172c39d873507620eac36686cb0bea3974a928ced0062015403f83f107e6192c26284e50fc615e45db869d0e322f0a728cdf11d32172c24d8e5119da00c402a828f081a394a728c3af0762534402f952504de09b472e85950b3e1b3472887050d4e215642a889a9ca337c474c85cb047219143e386670ee217fa0afc37d1a4a057c75a8df108123b42420c26f051e5344676415f86fa3494000884102be221644288558f9e08e2420c3af075609bc146828f29a20dd4672415f82be131e6928eb4883f047c3b6415f86fa37c4768837d1a4a000401f823b0f9a205c1eb87c50ede0efc11485cb2a6218047288135094a0c9c1a9952502be0154686415f8ea20fc41f9864b0d56521445488551082131c0f3815f0892107c3bb4e5186fa349400095310b9600fc11d87cd0f0a1f143b78e511b3254f4a928d0caa7b34341d783b100be09b42d09537863e54d61d683af2893049418c5235aa2a0b1a728c75100aa54bc03f83f107e6085432587e329fe0574a4288c5a4c605e23f1c2f128a61f8c46240019be236c46e48db70812512472880012a6e208c3b787871016204491a8dcb2a6a35746f88db70812172c1df83b1075609bca7286010d9a1b2c6d595250636334c6d38dad1b4600cc02a807f118e03cc17884a90d3a0e741d08dc50af20dec9398bbcaa770bc45db55398cce1802a9bcdb12892372472880011be236dca9b8dab1b961b34a72826f052e534466955379be236dc6d88dc90812172ca928cd300aa0fcc003c4c509cd00066f88db71b92102443f88830ede205c0008dc51b9612a41eb8039000e10e468c84471b76326e31692aa800337c46db8dc90812220c40b92351aba21fc6e5876f1be236dc20485cb077e1cec0fe83af076254dc46383d719a6000401c800700be54941f98d1904da36ac26285a12a3a1b349808dbb0a26106c64d55378ede0efc2518dc129f2369c117868510ee37c46db83af076254dc13685a126024c4426284fb07da10746dd55378c42013c00c83f1088e10742198dbaa46b00f41eb84af1b9539466f88db70812172c1df83af0762126ca9a826f1ca2334c02f952504da36aca9b887f11061dbc40b83d7000200e468c951d1b7648d401e8d5ca46b0ebc1d8805f04da168491a8231075a010c0a580290632369c11780a31b42189c43b86851b9554dea7286cd1b9539462e580550812126c1df88c710221dbc1f8844710261dc440c8787006601fc7288600aa6b0ebc1d588c306ea36aaa24cdf11b6e372420483af07621b14a99952506e2334c13282672a0a00cc00780190036167c2d08da72892126c1eb8dcb102a1a1444386a2a8930eb41d882c31b4208bc02a84090b960efca9a88110ede0fc41f98447098a10cc97e8dbb1b82189ca245535877e231c6e584a9094612bc6e28dc11aba125c0aa84fb039e36ec21d8d18aa671cd43a086e2a69312bc9a45531807e548c11d552f80aa0202a96cd0d0d9a3392a95c03b02e60a2c948552981e601faa93c2c52a2a34ec21d8ebaaa4b0a64a6855238f8e1dc4a725521a76e08eaa82c3ad075e0ec4132826700365412a8fc0a3058554762cf85c52556111c1f8551b821654662bc846c910337c41d783b104ca099ca68804f0032167c6788cf5086610242238880aa2f37c41d783b10b8a172c136805f19e154561d683b12a2718e405782c2aa2320643e7823caa1f00c411e4d258b863492a86c8770f8a08e2a85d3eb0c01542600983deaa0f167c21955058b420c62692c37d07b234943f85501888e188420e92ab19e953c62db93ed047949e6738843d1cd138262b180d503d9349624d8df1075a0ebc1d8800f0022004c015804b008a0124132826d04de167c2d085c50bae0c646928e091d9a35fc6db8e4d0b6e045c11d87cd0f3e050c0da84bb1d8d38267048d93199e35742db840d00aa394e11d87c50f9a1f1c3b787850ee20fc403f8601088e394607592789c130eb41d78319093638246698ce3022e08dc3e6879f028606d425d8d029c130eb41d7831907620b0c6fa84351c1210f404b94f11ca2103425d8efa9ca308a402a83c1075a0ebc18c8e510ede1db41f98119022e131424c8e52a9e312ec6e254678f8a1f343b6879f016e050a692c3ad07620b0c6a98d3b19923464692840d00aa10cc11e84470f8a1dbc440484990921f32a24c68910ed39463e294c49c13360c75d8e0919ea36ec72883c1045a025402a811724d65312692cd531a2634ec6968d411992346469283c1045e045c02a809d047a49ae3bb87cc9beb1cec0fe84b30976143a6f8c3af076237b62f0806b04d937a601d817324d5379631692a49bbf02246eec019018d) (ReplayFast.packedGroup 6 0x332466d8ce300a6103c03f824d01024bb430082f1042a1d444494ce399f63434a9684a30d4533266a38d59199234ba66dc5e500020904151869e9993128c38ec6cd0d451a7e085808e88e70be4a7c84731b12344c34f84a31b311a7e01f83bf000209dc34f8ccf2a22231a34fc041007e000413b823d0f9a205c1eb84090d3e35fa239c2f9007e0efc00085cd04ee53e4115823d0f8a1f343e5879f102e221c23984af118e0f5c2048cc90e3a33ec76080410d3d1c7642181190d0649d40a0887708fa11fc35186a5041e057421086e90a4a2294366871d02f9332642180010456351c6648d3b02321a0c030887708fa11fc2628421080211346a044739ab211cc6628e1288e700fc0008277047a11cc3e688170f3e0efc00085cd075a0ebc08c84a50286231c0d28cdb0632004c01080c70216343266dc67f077e000411587c5108621dc23f862709da379477342f9800209dc11c8d350f8a1f243ed87d10fce336c6768041198a38046718e230002173413b82cb049a0be402780eb0111338e6628e010002173413b822b0cce388c165824d115e042c02c8e9d1d3211342334cdb8f8a1f4469a80010b9a09dc029824d198a38041658e22998b0eb41d8862f2a3d32f62048e2890a71684136437d8b96180209ec2f1153501f61d683b10d3100061be83af07623494000882d053a04f403e8853197a00fc0198cd2997b372c72185bd075e0ec4416826f04761f3440b8785075e0ec4416829d1a1a0ebc1d885d704da006c027800f105a09bc14d8df11da2102c03f83d701e6126c6ac8155039e3c0418f849d08e522065f283591855214e09e8eb48fc7169c161407d827a057c03e8eb48f070464239407d875e0ec4416829d0536175c1368019009e003c1378df10f06366401f85bd04761f343cf87850fc6214c0a08145022e04640d2847300fa338a429c1731a191f8e252831d08e753e477b407d88e601f407580c68f070ebc1d8882d053a0a6c1378df11b6e334c6ae840b006605cca9787830f3a1f040a084a510a637023e0c1170232369ca7c8dc0827b057c1d783b10bae09b400c804f001e20b4137829b053a37c43f1813d0b721f046db8cd31aba102c0198173095e54bc95c83d68f8316e401f823b0f9a1f2c40b88870f8222040b98d7f08160f5c25188531b1122062dc82030e82333c25788810af2214c26b8cfb09d21a0c460c6c50d45214ea7c83228f8316e401f823b0f9a1e143cf87c101d601f466784af0282045c08c8ce329f233ea3e0c5b9007e08ec3e687850f3e214c3e0888090a70204239840b018e35fc0d284af028904f66d88ced1c4635e42dd803102e608ec3e6879f0f0a01f407580f31a6a031c0d288b3027a3a8c08b94f91c911f8e1d783b10bae09b4416826f05360a746f882030e821f8c6d88853097a15e42718cdb09ad214e2dd8ced006208ec3e58809110e006c0078ea90b76214c4608e7c90a73aa40d28155093612d475186830a761a923f1c3af0762175c1368019009e003c416826f05360a746f887e310a612a42518cdb1dd5214e2dc88810066214c1eb87fb103203ac3e7880b197a08ec6d180f31a3132f606381a5047636b46e288c18e160e82429c73b0e6a102c763843910a63aea440c73b0e6a340c21c8cf510a718b42df867b0e3219123f1c3af0762175c136801b001e20b414e87e31083073c25e81548ff700cc1eb92b900fd1f8e10381f502221f062bc867b08d91a66163862f058511ce040807d081638a40798d3a82bf0ebc1d885d704da0064027800f105a09bc14d829d1be236ac72e8ce51cc616f401f840b04761f343c2881700fe057c1eb80eb018e39e425784a91ae2073c738439d8cf61852157c8210f81057e7318e1d1a5e0154a9440019a4a000408dc11b0b6e16d46d8411b9d5e16f46e440019a4a0df46f880010452046c7578ecd007e057ca928d0900aa102c34c823b0f8a1f343e58785102e2024040807f07ae38fc10a837d1be23b346928eaf2a4a342402a8353077e331c1d683a3075e0eac07880f31aa60b147088e91055e0dc45a08b5302b61f8a157ccc706fa37c410183ad075e1d041d883ab073a2f841bc8e5729f22e9415784d71de21db42398bea873b0eb41d183ab02b61f8c1ce94fb18211f8e1bc837f06661eee3fb87ba8d3334241438e3e82bf1cd43a0815f0dc639d41d783ab0556230a0afcdf100be057a324c0eb2899189626b84e882bf131c0af92351dc1131e020927682bf1d141038419087210ec22c8efb1aa6042ca63411b86fa349400087350e82046c0af86e287e7167c322415f86fa34941f986c51be20ebc1d8952506e2099c2e284c702be0a3c686415f807e057a1f9c6c51be21cd41d7874107621b8ca92837104ce17141f98e9919da0a3c20693ed2a1d0fce6f8803f1082057e11d95310f8e33c43b8840f25d9046e1be8d25000208a40af87e3077e00fc420823b0f8a1f343e3876f0fda1e1440b87711102103c463849b095e12a42518cbd1ca24bb430086c70d961a6443b864902360154a9783f107e601fc20e80d1295e112441f885282370d4c1be8df107463314a938d7f1c0a0c6c3128e4d1d0623041bc87fb06120c1408d83389ca337c41d783b10b8a172c1368d7f1d8e003c027801b1c52055403f80f3039e34ea65ecdf1197a172c7608cdba9f2)))) (q (q (ReplayFast.packedGroup 6 0x33062de803f24f932e6344847e9083382443e47f3800208ac1d683b1048e09143e1876d0c42024c16147eb854e0c923e0c00b06111e0e178824c8ef70a9c68c861b8c36369a340c3090fe61f0a30dcdad00020eb41d883ab198a36846d183790c35164e093815487471dec40c42f78496163c18342a7854e372c1538d1905ee33146d042f7854e53e46e0868305ee34646d884a30d0254d46ae83ad075e0c64089801b07461a94351874b007a000439d81fd07620eac2c98de509da143c23f851510961e840a18141041e22ec6d1861b85962eb22c9cdc109461a0c1d186a30d8a1a941df800104561cec0fe8dbb0a26189c30d85930b8a17346928dc88c371c1401e879d0eea050c23f81a50a4e186c6e243a389461a0c1df80010456225444387db108611f423f84c509da1e0c9528dbb074622ba3c1c001045618842cf8593080a173c6db4681a9f2370425186830b4e336c6d087830f821a9444a884308fe13b49528dbb013a189c34047c1a9f2370425185a719b6368418a85ad0002368c1658dad0e1637143e0809d1b7637941d683b107562eb45db83990a8a2baa3e0c00105960efc11a822b075a0ec41d58bad07322bac0e780bf018a3574014803d0286013c3b687988f0753e400587c11aba0c6c6d585a719b636846e084a30d061e0c3518cf51b451e0e44d87eb112a011c66d8da100021cec0fe86810c4e36ec0528de50a1e073c06380eb1b4609e442046818fb6336c6d0800105660e8e1658da285f31f4412642f7854e0bdc2dc8db085ef372c153c2a70b7a16ec75a42a785f20a9c6648cc105ee356466482a705f2330417b8d1329f2351c2528119197200fc1d683af07561a0c3c1823b07461f343e5879f110e05040a186a30d4a083c3404783800209c469442f7a9f2000417b87831de23c1c66382711c7d331e2528119198e00fc11d83a30f9a1e7c0a0814302e606946a08d088f07000466786c519c61e0c1388e428f0753e46b38783007e08ec3e6879f0282050c0d28d411a1a05cc3708e7899c700fca7c83ad075e12bc671823b0f9a1f2c3cf88870d4619fc18c811324fe33ea671c03f000208ac138827319c6223a6b3c4a51ded333ea7c8ccf094a12bc77b4ccf999e0c9a6a0c0411bbd33ee0098021018d333e1d783ab199e0dd4137829f1a1a1e0c01f94f90e7607f411d8e950f9a1e7c40b814307ae06940db840b1e023b442bc94c708da113432085130aa9333e1d783ab06ea0d4c01f94f904de0a7c11d8e4d0f9a33ec40b83d7081634ec76042f7807e0efca7c800104560eb41d78d931b1233c46b88d9909461a0c17b831902261b846a0826f053e08ec66787c500a6210c3b6847f09da108c6f28d829a830ebc1d5837485ef33c46b886e11ad6169c66d8d670b32168401f800104e208ec3e487e70c2a199c17b4cc199820a9c678468186b21a041cc8be099e30d4c1934681a9f20bfc1d683af07560d645f08be9030a130c28a81c10f5e1ffc1c094b10d021a92660ccc9054e0be4678803f29f235fc7098cc11c4212bc11d87cd102e0f5c7268ef119f6102c6a08ec09c9b08ec3e2884302320e8c341856108f9388607594f900023c1c77b8d0d094a014c3fd840b1a823b42660c03f1981384e6bf803f29f2384c660ccc11cda0e8c73c4e13807e53e46ff8cc71de23c1c1d1c3a3047535fe6c98d711afe333c6ffc29f075e0eac6cec6e106e935fea7c8d891b32128c075800100a61fec2058d7f1a831b8469dc5d51a4b16fc1ce4cf1800209c46b5800104e2390c0008271007e53e493e8ce39c6a32fc1d14cc9854e33246bc43a38d06129c08c83c5000208ac1d187c50f9a1f2c421879f110e11f423f927502821a8c35286ab02ba1ba42938187041e1d2c36892691152014c41581ed0eda026427c4cc98002388c138803b29f23a8c11d87cb110e1f343cf87c51086046475a84a70d0649d4352847f034a1c1427685271d52186e2bc8554854f0be400095350b4e166418d82a71a6a3974023827304721f143e487db0fce336c70080010c3603ac711884185960bd230dce2319b63804000822b0e6a0b2c45782f71d3a199c6f280a50c8a4ce406342a78636000401f82a711361f3c11d827104e63872153d5350b32169c33f94f9054e354c6a38d5909461a9438284738cf61912153c31b2a6a16642d3867f0b420494a7c8235008e0a9c2398cc90d8a336c67186a50c3637fc38588411c1d186e362803f0b321684000861b1d22396c139823b0f921f9c30a866705ee388230dc67f0d4a1b14023803f0b5a16642d08001045621cc38587c50fb633c41658cf5115e39d47388e690c36073c052923d018d33d600082cb29fd33c602388411c71338e01f80011e0e39e4709827304761f243f386150cce390c17bc2cb05ed336e1d683b12a3d3326a7c812508e654d42d3867f0e7607f43518cc90a1e3c0495284391dcd3326023884088e7011c24d8cc90936011c67142a7808e0c6ca9a85990cfe168409294f9054e11cc24d8cdb19c7128c2548d9d1dd5336e239849b008e332677b849d1b3a3c02239c00104821a8c78382a10cf61862153c6c5063654d42cc85a108e6000412083af075639d4153931e88e7000412082a10c350be6a7c800104ee173417c803f08e654d433f831b047a1f143e687cb0f8e1f443c288870ee2) (ReplayFast.packedGroup 6 0x33662b4856b19e6101c66c554d8ad215ac73384071bb539b62b4856b1cd954fe14c93088eff1f443bf5521807e5482a9ac31b1ac94a462b4856b2a7d361e11682cb115d22163c388228c0722143014d6f893613826b4c053252135966c8800d1a2e3594a9a928b1af935966c88d17001a3b046be8d61007e366c6b785670b6e15a46b283d70946362c1e692bb064935962b38de51b0e0f0c2db82291aca204443b8627058a35a2aa5c5670ad6029421b4d6f8ad2159c34186851b1639c46b75549839e15942b384bd0aa521fe43f876f2535551e34186a2a4c3014c9305535aa6a10246c04d919cba364276fc037101d36466c88edf2a8b12f4a885543823e0c22aa0c5cd00a60a0c126553f8b9a172ca9ecd9f080e36e2a9bc4bb24fd3b7e6c88edf1b0d54d62b4856b081e10040308cd09dbf02cc0fb81ff03a23b7c21d8d7c9dbf15942b384bb0aa5364676f8d909acb15a42b585cd0b9635942038d80a6fb12cc9be4edf9dbe49de25f95109dbf3b7c21f9276aa5b1e8c0be5529a86e05da95ac5b5081e0a3c3015277887a3a82792c5690ad617342e584f39bc2101c74d44f189e613c497a4f0b80863bfe14c8ef580be0232772c5690ad637e42038ed49dbf3b7ca8884bf08763ab2759c5650ad213a272cc04b07b5365e6f784071d9536466c8843d1b0d08fe2db823e997313bc65c4d578ace15ac95a400d8aca15a42b38f0b1d823acc72e85b91dca10e421d8eff1aae003479285530aa206940e787051b2e00f46858ef5079a4aec9838e590cfe49da685c6831dee49d2006cec11d66397477284391dfe3c2c2dc85650ad2126c2588ef50d062304a968d971d823acc72e8ee508723bfca948d0b09623bd408c8f0b0d0600cc24d85b9077e225444c889b1086205c23f83d70846102c006552d9d823acc72e8ee5087212f477f55299d823acc72e8ee50ad6159421d8d572a4f042c23254d38092534a760c5650ad61dd676084648ee71dd43b955258aca15a4a8fc4bb09c5545e24d95118aca54262b484e29d9f1b8c274400d801a3b3aa80c75326be4c8c36854ff8ace49d43528f2f834a3cbaa7dc6850d49522e25e930aa8cf057410b874f26a64d7aa2fc35b24d14fe62b28569118139d625a8e74801b15a42b58407080237cc027822b00194b1603092c4a7db014c3b64f25895e128c7928d96a7c71b8c985538d8966159c2b4937d89264c1c9a2c5992a114ae62b4856b1ca14a2e2e19358a4ef15942b393bf24ee15442a98eb30e0a06942dc86a5268a219a93fc56503ee07fc2b381d10aa549de2b48567093612bc2538eb31dea0f6c0098492a46b170c8c3c4bb07b13ed62b3856b015e18e421b4f2f8e0a1552792ce751de9230646084e89e0f1b142744f018ad2159c7384ef7a68a1a92778c34d069e0c3c775c2590b5d3b4625e83269d9b39c42614ec1841207dc2e194d526b2044274cc75526ba4df43384e9588020ffc741c00f0b2a1fc273cc2cb049939d62b48567024e124a738c3cd25751e0e300878300fd39b669f84071a4539762b3856b1cb718b42174e5180c21002389c74f0e25357638081a1072934061cc8aa89167461c9fc475984620a8a1f5c06b271906b62ae852b0d3a15cc99186ce834f1d649454057a72a396c1f58057008a012c79281190d06126c0158011035a3d1421a84ed08fe212c3d081a6835b011473641a7a4ea06d472e40578056394472d85bb272a126c6ae8e1304521a0c02283c5111e22cc3e287cd0f96210c3cf888708fe11f493a86a50d46157c0ae81ad034e06d43a586e90d561c4445b88b910a220ac26484f9012e1ddc02b81ed09763402734c059049935767288e5b0b760fac341939509360114025802b002249f43e2884308fe13b421a8f2f09de3572728ce5b272a012c02281190b761a0c24d802b24fa1f2c44386a51ca21c2c6ae4e518096011408c8f2887d74e54022804b0c5a0fac08c8f2f087a357625d8f3087d74e5472d862d0d06126c022804b0056003c6ae8f251e5e08a42dd809727c6167c31083c5108621dc3b6847d098a0fac7284d5d9cb64e540228e751ce2357473885bb008a39d43108683093600ac1e2884b0f8611f473483eb28ce223a734c00f0b3e1314202862d008a3e9c21e8e689ce301143168e709ceb08a4116862f1e7139c67a28e6d887a3972734c4bb1f55397625d8f489cb7011472d8fb51e9a012c79a8119272a126c01580110c5a10d42768e5d108611fc2c58e131f3139769ca804500963cd408c802b0f32126c72e81429cb701149ca843d1cb5398e33d86450b3e18ac31492c31a4939760da8e5b89763efa72bc14308fe394e42187989ca310147964e4d836649d2710c6f50a15384e0d9926d24f9382631684329bbf18e421a4dcb86e213aa6e4c57908c537162758da10ebe1d1a6e0c551032e15626dbc5510ab2369e0cb85129b4313ac35a84e29b270a3ca874d898b96103402a83f09aff0cec1354d718b9a517a6b3c5cb081a180a6aec7cf111d351e42587a10281346636284e69a271b04a454d0d8b2e1654226840319eb00642194ce3806e00c478b4cdb857a06741c742f7823e0c2417b927c999f09c411d4cc9913e1b423e9c5bb0d0a08ec18382f78fda1f12125c2f70f8a08ec2c58587060e1f4c12542f78fa21fb417b4cc780420b0a65cc11f1971)) (q (ReplayFast.packedGroup 6 0x48f2ac1c29304f242daac0c35b157155feabf8f8b04fa3d42abfc29504f644c2abec29104f23cdaabdc045011155e602e84d6aaef01ac13455659e6e09f47a5526580ce55927e0c6ad24ca4fd20d6c6ad03593eb67d68fc108123e92abac06909a61012ab9c22308c555c63a5956f8d5a056c97a503ba09209f481d556d8ea655ae10b8576aad3056c9e047dd8fba0932ab3c66308cd55961a0826aaac7114c0358402a9a313641ff53df8022534241ed3df107955861f2938109922134412555f899e082a9e4d3c90aed55769a98576aab70804088555984420eeaaabd35f26c71bbc9b1555382561262aa8c44f24a9553e35686d0aa9b0c6c0e8554b80c24bdaaa3c195072554f61c98129247954c63a89530aa6b114c23155318d5a549e33586d12a1f228c445550d81b60b8aa7fc86f111a19aaa71c6e10c39534600c8088a98307bc0fd81108eff00cc20780532a821dfc03f54af84360742a52c44f255551a60ae93c0a87b01842015431843604423c3c1171bcd1e0e02988111032204c3e887870ee21e0aa0ec2f10c0135fe2cc8595067635fc00d83188fb308c43ec4d0b894e342a17bc68905ed504ea659430a8131974a6053fd842e4ff29a0c2172681224e17888928e3b16cc38e4cc38942330a2f4c03f0bd1384e01b8e12835b1d2c0d653f5842a5022941d4d1250549b62e8926c921b084c4864e038432380a9f1c0370475393601d823a9bc316d46f041a7875a069a01ac0351c994ee606a93f4a76b063c9da537f8a424dfa2b9c55d0ae54e363a9925c9e0f059c7834d71850635c2671c03f19c5123635c848ca6fb0e64a58534f896a538a920c21f2839231e1df88c6915f08b4457488f8452223a6f9c567248118863108df2a69b26444e2839912494d16a4e828505263d2a985c4fb08694c1e2da803f2a9d4b2e2e885d30e8d0cde3568336a58b0adc6ae40a38146027c17352bba6be512c225529180f60d54a43528d8b46166c30a528780d2100293bc1f903e2074a936c6290b7e16ba7dac5d908053c96032820a9e0f095c1a74effa93a3b96148829729493b3e1b2837104cd39d62e6824c9cdb000413a827119b9393e2b580dd041538b611883c90bc24ab2486c51b26bd242e485890d0b5d381e32d85ae9c070bc4067946926b937e60568503086937be2b3943c8ce706040fd86729bd71d4ca424de987821dbc43b841d1b11379e34283069bc71d4c10b9413295d3786204934e9bb7210c23e4dd785e603fa6cfc03b24da08ea691c2c51c053366426889e9973199c23146218bca378c6c88d651a4639d46f586211bf2128c24f8de129a637ba310c5e51bc635946c88d231b3e39d46f585b7045208141e0855b1bf21a0c6ed8de91bc2102466c934d07ae1b14408948b108621dc6f786212a96379ca9a8cb91bad37a625f93be9bb737e42f28de31aca367c2db82050e661cfc3718ddb26160a3436684bf2a6237826f1d517040a3b046f0840919b216d41eb8815110e20643d08de31bd637a46f78df90d061594a7f4de99d82378421c8e5d1bcd378ea8b8205271a37842da8cd908124e346f085690ace0f3495d8dd70aca37e43428f072699336601f8d9e918308a444792cb115d172641087cc840b08142b4856b2a790816a8885c92aa23b94341820519b200c414785b70aca15a424d823b0f96221c460479ba5964b922e4cee50ad2159c1e692bb0b921e6c6f1849b095e124c983934509e5378e1028cd9051e543c3e588870d0a16dc9fc479b8bca39d46b244f38ad215ac27945ed851e16dc6f480092a55081695c82050b3e16542b3856b0bda042c736842f29aa3afc21d8e9a8bdb15942b58464840b4b146dc82050b9217b4aa6828d0b6e08a47809551078a4b142ad879b1c0e378c7368d571d7e189c77286832a19378e10285c90bda553414685b71e0255442f2803704761f2c44393e31dca126c366954699e710ec72e8ebe90f715942b595268f3708142e492c51bc6017c11885e50f3636446b28e6d008604940518029078e3a6c7da8ebf08723b2c0e7804101464a323cdc2050b923c04aa885ed2a9a1e6c3418ee48f370a342db803b04761f2c4438f012aa23b943668209894e1a8a102d2c51bc6017c3a18209040a1cfc17f879b069a09b4173887b197704d418e487b9b220b14736479ba58a378ca9f8db90f36378c14c805f0ad2159c2db803b1c5a0a2411d87c50fda393c33f86892aa21264009808c8f37378c2f28f0b1ac917b6962879a8b9315a42b595528ab7172c2e685c50bca3b3c2f68f2519e6378c2e48cd90ab649dc6b245c9808a3bfa2adc5cb0b9a3b942f68f25197617242e385870b1e15a42ad8567005e4a4494387c50f9a1f2c421879f110e21ec9be955090f70464253847d028211fc35186a502ba1b2c374887a998706dc3858d0a8bdb172c2e685ed198612bc7724cc38b9617346618ee49c9f0ca419d8e4f022e0c1a661c5ed007a17a49484cbb8ad215ac6618407197517a62c3858f0bd117b62e585cd0b0e163c2f28d65252239d401f95511dca128c2f4c5e9269a0f5c2f593b88bd3161c2c785e90bda5362aaad4d704751e6e6f1829900be35fa3c0c7810f35554e72784071bad55462b4856b1bd6101c7624ecf8e6615942b4873f0bca3b3aaa7c28d04754f8e399873f27c533ce2b4856b07fd) (q (ReplayFast.packedGroup 6 0x5a6c33285db05454f269e48414ada31cf41a6968705455b3e11a812d24795b362d285ab0cc95b2e57f8c0d0732317ab50c55309720c92b0ac7390e62150c38c55c78e624b3431486772b8e1174b5046d38bea1d4436955c789d6585433b969f2ab618a4323873d2d420aac15280dd08a60904b5b95a106a60d8cb6594a92b8d585616280bd0182030c31487450e721d0c3238677020a0434b50969f0cbe117422982ab054a13a4275835304620904b0a8481079a04ac26793ab0416095c0d1839105fe571cb65d69d18b9571eae387552d962ab4615949917c9571eae38bf0ad975af4ae095b310da2aec3fb8bf30667056c19956c98fa235c2b63c75318b55b1606c806c891f123c34a56c380aa5b060189294a52700c49498236ad7f019cb434b1f8a62145c58f56bd8426085c5424f079e0e5252b2dc5612cb55aee31982c2ad73393c231564d8b825932b5bc21b01860442b5acc5b042e2ae2b59c5d907fd556e0f8955a82cf03640b3806cad331654b4c56b1803a00640078257248601b2b57cc6316020e6460756159a261cf426b9615054a5934946859d24895ab615282ab06c65a1ab55c06b1f6958e639e84d72c720f3470356a989d25a9e39e84d72c720f3499256a5956e083c57f56a18cca5a6cb5056a38ba25a862ed82a4ad3f16fcb26569d98b6309c2fa95aaad371d1439c87430e624b2cb2696998b2e1992b2cc5a32cb1313e39c87311b921c62225cc2b189e30e42258bf2ad0f1d1439c87430e625a1ab4bc63108655a56905922908124862b49c5f52d233ef490bd21708164822b47c0dd08c55a363a287432d17028404f820aab6b019420144c98d560f94ada84c8ad1317ec5b45687a60a09b2b42c3d115615a0e18592ff2d0307e41a655a1ab4213a2b3fc02102a959f6b1f8324a6c71abc9b1558f827614e43a7958eacf714b4b0153638aba4d8c48652af8a624aba991c36d264559e61ac9530acef1a744625675a8fa13aab1cd63909ad59cea3a8bf0ace314c4939554f8bca553aaa3c3132a8d59be1a982a0acdb0d64991566b920a0d644be566986de4b5ab33c5d92ac5599600e8402a4b7496caa7566384620a82b30c2190aed091e0b584e683071ab40ad83a90e96083c3fa877910f2524419b8183048d23160ad86ad1189506e189941aa84b0d341a5816704d14c8e10b960726461d4ca12565f83de0ee2b2ec1350379596e35594ccacb316a43325657832a59561858392aca708c411a834aab1f083c9af886d10d61e9c3d8958f02f159469be8399030a5142b27c57920e959362e88614ac970d9caac4e078cbe381ab05c2152c1559263a5869d0d9d591e296813b2c8b15c49a88176ac871d143a1925302a9332666495d8ac83011c0aa563f846a0f3434985aea8570d9ca15825111395096a4c9475284a553ab1ec36d076958ee187834ca6a7085cb0395fb10d94c8610b813b26a64c82880d101081643da664c6ab109a3322b1cc48309d558de11982312a194d1635586d0a4274d14148949ca3e73e9c909840f23e558ce3a79632ac6b03a410556338a5e15bab18cc1f27723092b17d3b52c5b50049dc562b8a2658a60fc84d6a523056c9485627842e056cb01562581aa112e0b0844a8f731ee40df536ba6d65322b11c4db16c1112e1f286af089558862588512ac2713a4b0984eaac3f0a241388f56ac3b1d3c9e042478dce091c340561b8232367ab0cd43d0549585e25984d6ac2b1cf4ab1826d00ce135ab09c4811a25584614a827b050e42dab07c3d10889583602f80888a8f151c9c8560b80ee57aa462c8c50d9d582632b8464ac0f1d4c2bb56058042006c0745603a6a615c2b00c30b24f557fe0b58350abfb144c25885588e274dac38955fb82b61e9c451817d052a553aafcc07528e94ef69de9474968f056c0ae8b46abef094415155f5842e085451855f3910a01faa98c5f52a611b4e335950f0da557c63d588a92a9d57be1858324a78f1e4c07c444ba78e112aaf6c21b1c9d57ae0ae95d925134a240be55e98a9e1c62af3c363064d4e063a885f50cd620349c055e5842e53faaf1c15b06b25694aa755e187a2105aaefc2512bbb0d8c15155db86e21b8aaecc15d2b85575e18592feabab078c93955d3a1ee0a1c7d155d183f20d42ae7c15b066d5736288850b03364bf2ae5c3d10a6e1112ae4c4391f65571e6308ab918b657163a99498ab870f9435584c89143225c4505499842e5262ae0c7550aed56fe0ad8178ab7b1d542b755278ea2549aaddc3d10a6e04ec84455b98a7e1442adbc5790e3156d60f3844aa4bb17d492e50ef881e103487755b38bea53faad8c36d2ab156be2e594f0ab5b494c0b655ab98ba54c45f755a98d5a0d6436854ff8eaa53fc2bb5437a86e05e2ad3c12d0415499e356815b24cd5696931817cab471d549e05483a90613aaad0c4b509ad567e25d87ef0966428408c9222ab3b00c46c9840d00aa4a4aacdc17d24c61b3aaccc16b069d565e1b692d6a4bb1d4492e5595807e08ea17cc2f90f89564e00d8088901b20344485591806200fc7ad5573843215dc923d24701f139a62e78e68a8ab55cc088543b830e50eca2a53c58cd64f14448417f8da622a43d5817b82fe07740bd558f83c606faac6c40301c60b8aac5d57700d6198c7da5589898a13a2ac3c4eb09d212c426b55858332) (ReplayFast.packedGroup 6 0x15dc437879314b201bc15288691072194c955855d0c8e0d8cb5696bf00c6190454f8be7074e1ab49de8879157a1ba455a4be7974a2f9c9dc8bec953f1d1439c8743032e14440e6820a94bb02cc2258cbb0cae19541a982190ea615dc437879314b201bc9e34a59843203e478380d1019e2a7a32ac1dd2cea195452c80c5017e238cb0c4a59acea195465d844b03ba37742b682270cae1d4cb56960d00825b34063968d02d628ec50f8a591426297452783a901aa06149a0465586c632ec32b86550ada59d40ee863f289e5b1ca1e801d00ba5aa2a27c63f2d3a0a929e3d67503ba58aa783c7530aee51dc43781e7278d32ee65d87312c7932ee225967503ba513c3ac813d042e48c42b687450e861cf415582a32c1a01bc0208f07017e028404f82272c0e082c4368157068a1e9c65d8176ad5718a4b53c6430b5d58663ac873d1e0e583615582a300be5a1aa27c1dd027a112c05983532d4e0d8ca275557ab66295aa4cc8970e19513e0ee813d089659d49de8a4894f71454aab8a7aa77b1d4c9de9498a65f569c0144bcf85460104b06444b8e6258f455d81dd0e6258f498186570caa15b4b3a80b30e7a085cb6e89c113862f3c3208c650e9e112c15582a300de010402f826d1e0e02fca27924688975b74b3a83632dbe031405f87312c7a270c4e081dd2606195c32a856d0c8e112c31f932f2d565862b6fc7312c7a0774981864118ca1d3c32b8bcf042e15b4b3a80b31bba513cb56806f248f491c9af56dd83ba1cc4b1e8a64adb704c424b5683ad062fc2b6ccb0105e22baab66c7390e7a5a061859681072557c663182f117853f060c2853b2985335e66b96311f820bc4af84cd786b25a0c66b56c780820222b53d5732c615a7632b82312d565afcb54569b86b22922b41c2f11749112e5e7844aaceb19d4b4f56738ea2298ab2cc3f900d957c663195f117e155ce3a980772786079cab94fc19f822efaaf8d3f50e9657c2b18d63118513f063a88bb31f822e92b25d64b14b92b065608a60ac972ee41788c4c95832b0462d530394ca4c0c630413d957204f45094ac185e22ef254eca1515820bc454e563185e22eca011c0150046031ab15d6ad1bbb003c6ee55438d0a550aae3c14703a156ae39c873d2c55558e204837c83bb19dc0ee55278e0e21e29cfc74b18bd4cbe92296a683bb18a4b4f932f2b564cbcae381dd0e624e7c9a380c304365a7c042808300de1d14323873d08ba113ca9383530eb258c448a95dd2ac65252b18cabb156e1d4c55685f50cd6222c448882710e2105c2b795b9887254f621f902caa4f0774398939f268e2ae49cf95c70e624d1c0ee932f1576086c3a28647155a17d4a93890512061aac0c98ab302d6393a997d39f03ba18a4a9e95b90e624d1c323932f157154f6ae3939f0186117410d80832d0e5a7c39c82a32ce60b1a9cfd69f0c5254f49cf845d2b5719942ed95dca73f0774ad5953d0c521174adc81dd0e62191c9cf553d83ba1cc4323953d2c962adc55d96bd157256cc55655b986a65a6aa9ec1dd2a7a56ae39895b1157154f60ee87310c8e54f4aac8ab7155a2aecb5e95b2aa7b0774398864706a64e7ead8932f955a2aeca988aa483bb18a4ae381dd04464cbc061845d2cb25a64b6681930c8a15340eb532f83ba18a422e932f06c65a6a997c1dd2b8e020cb4f968705460d4c9cf862901060214085845d0cca5b34b4c96590e6256c4111806f0e720b1c99792992a7a055ca8986452b722c04107817d0f4620e45df8c37277231529cfc1dd2b8e5a7c9cf80832d0e0a8c1a9862901060214085845d0cca5b34b4c96590e6256c4111806f0e72191c163932f2532055ca9e95130c8a56e4ad5817d041e2bd4a988af0ab571d443d187a91072223433585f52c622eca9cfc7312b622c0c31481dd2b8e042c22e86652cb2088c9cf932f810a020c39c82c7265e4a64ad58392a73f0774ae380830e6256c44e0810b08ba5964107969f2d0e0a8c1a9806f0e72055c0fc817d0f460b1ca9e8bf31782304461c83a7030a4e7a0eec1dd0186086cb4f86290e8a1ce416396752cae0d8cb5d969b2ac60a8ab3ac1dd01860b1c10d95c72d3e020c39c9687054659ceaa696d32ce9077639895b12d3a0774ae3969f0c520214041873d2ce61d64b4d82a30cbe5a1c08596c70c865a0c16396bb004a5b46b6b85aead8f5b1c39e8b01137e318c62d96b5292a568460796af26d559ce0ee8c5b2b8e01bc0ee969d06c659cab4ec7312b620774630536b8a664daaad0c30b19b50776ae3969f0c52020c3a2873903ba086c06182c72b425a6c15196872cae558cb5d55a183ba030c163821b0e6256c4ae3806f0e72191c1a983632a9a4cbc0ab969d2b463172aa6c1952a9a0e4aab1c2c7063e02ac1a28e4e83bb571c041969f03ba0a8cb4386292d36197c39e956309d213ac0b595a12bcd0776ae387312b625b441b181dcab5708d415e831124790776037864706a65a740ee815b17ca17d4ad995aaadaf0c3c18f56d1ab8e020c39895b118ba042cb5e969f00de5b5cb6c82a32da25a1c185810f265e0b1ab6cc35306c6568c0ad8bf2adaf1d54b4f81572b824f0443683530f4e0a8c0bb96bf068a32eaad3c7450e8604a4ad356d5857a02c2997c7450e865aecb69932eab0b0674ac2553d857a54f2b69c0ab2d755a76a3b969cad37))))) (q (q (q (ReplayFast.packedGroup 6 0x57a2166d2b120c5077639895b10e8a1ce432381dd0436030c44f82c7059a0ab452f83712a9e0c9c18f93390e32179409a8151038a0bfc62785150a9a393c0ab955b00de28ecad28755278928ee6138c41136e314c1e88a3b082e3034412818f0dde1ffc1c255a595725ad4b225485a2e245d421d8ff094bf077406182cd058e190c10d8739290a020cb43969f0546553431996d3247251f42a684ea83bb18a439c87310c8607741b8954f0e320c9c18f85d1189e15e425e963f089e114c27195ab0aa50b36163889f059a297c01296baa90b18a4b51866508ba5a7cb5682a500ce095ca4284e8aaaf04940aa554f8e621cf4aed5029881640a29c4c7552711551e3be8570a82f083ca0b553b8e621cf43714ef186c6594c7784eeb86c6594c0b595992c763baaa42c2310bb65a1c332806b2c71513e275848509d11c4637581850e211ee615b831326511c463dc8710a877569c18c542f86320c92a0dc443106a21aa9ded6990ca94af67c680f320214abe4dc8a66a55318c4227842e8c671d143a1863305865b4c053820a9f83166418c4c0f8432303a66bc21325524f3264cd3b9289615c2607c0b9255d2b0605c88ba94f70224152489f84660b1a364c059049d194e05c9246889714eca1d42cd86c65b320c1c677030506b6a1788688307112c0ee873103064d1c981813d059a06b43298ac1043e51b42a681d72da60b1a329c2152c0e21b445187530e624d1c91882c70466297c9e383592a9e4ef228cc15d2b4a52120d6c183035a087c0ee8731268e48c4225889f058e18a41198a3b0586006432a85bf27be5ab20d6c73103064d1c16681dd08964c0c09e8ac10ca657c410a87390c8e0b1c53d96d32a2606b460786c90a2a14642888c548d931bac3a9855d26be21a443594cd112e1b2438641ad8306112c31482c703ba1cc49a38ac1260604f4166865314f60b0c00c95132da608ccaf88753042a48c439e81ad278e0d8c64c81d9247204d4b1d926d2d5a01bc9fe4c9983ba1cc40c1934708964c0c09e82cd042a2b0432995f114f60b1cb699513035a4f1caf38a9f897a13aa0d6c7530e72191c0d68a9f26be145428c81d90a22054464c4a9f8d5a1d4c2ae8869299a303a53dc18308960b1c11981dd0e624d1c09e930324621ce4aa3965724da506a329c2150e624d1c32395b32c610b360ee873103064d1c09e92312606112c1638233059a297c9e386531582087ca36854d2da6075a52fc7450e721d0c39883632dae5aac93693052bb9194e10b855d2ce648c439c87310c8e0e9c356865314be551c99c871914f6295252fd26d2779194e10b94ff0bca4ef2166c18303ba1cc49a3813d26060b345608653113f087c2258629058e1d1439c874306c6595c16196d3014e082c32a85bf063e0d14aee46538e6207740c19347260604f422582cd1582490410f8a67058e08ccb3992310c8e4f1cb4d83a70d5a28ecb69947d14b6297cb24855f0ca6227a51dc7392a9a551c936960c859b1cc49a382cd14c51ede0a881d8859b1cc49a382170c8e555a0dfc5990ca9060e398963d030607749188a9f03ba04f451d818306c65b340df95f12d5e5b6460781dd260608543a58bbf059a20143db8fc098171d2c95e41bfabe25b640ee93030ea208541b196cd05e22eb43238c0b0a7606141cc9651037e0bfc3d7927b2cb6592a605c3632d9a2eb409a8cd7100a14ec3db81850732530a51dc1dd2462060c51d8a9f8e7a0d8cb2986290c862a7cb6b926c9477077409e818314ce077450f81dd06c65b3452789b914ba4c0cb3981851476513c16688050f6e302c0df42cd830a1bac1d286470e7a4df49e682ff059a49ec1a6964b02ae158435592f4a89f077498183632d9a59cc4dc8a4f026a335c3ff88b11816532266bc363137b4df417f83229373287c1cc8a4e8307513c0ee92d3260604f49e3953b2c3208540ad83590e72060c5f396d9188602e429b813b02f21e8c3d287f50f62573ca0b82ff030206141c98c0e8307112ca2781dd25a64c0c09e93c72a76586416382ad177e5b644dc89bd019e57c43a586ad06b21ce4323963119ae4fd42f887a30f561fd43ff88a92b9e4f3436782ff0d0a303c0c183930abe068462a5619a5a6191c1ac95312c6154eea9d81dd289e4b4c531553b83ba513c9699303278e04f41ac86472a62295aa3bc12302a9513e398963d2d3e07749818ac1027a506e9de93c7ad0629229c8c7390e621c6439e941b06265a8434a52ab8a824e42225c677089532ee02080c6981714ec50f4a5980365b1a225c44b03ba1cc452c9347158232ec6054f0789ae139a65dc7390e62153438c4c0b981629640ee8731268e04f491880bf018a59d439c961906a60d8c162968328de1cc49a393030d5a02cc3238cbb2be21d2cb18821500ee4fd43d187a90f2603e40f580cf299a2ec265dc731268e191c17895311765302e52c81dd0e624d1c98196750e624d1c91880bf018a58641a983631492191c52b953114c52fb6a9d8c4297cf1ce43988ab58a921c6254fc3632bba0964b684a5d841e287a52cc1dd2cea37746a096ac8cab18a4322444b8e6258f4225465390f253343748c0a889759d465d86570caa194c10c844b0ea602cc2bb886f0f26296403782aa94b3086407c80d1019e2ed2329c44b1976195452e96750166195c1a982190ea6) (ReplayFast.packedGroup 6 0x1852b88c6b30d6216bab53c63d2d4d5c3e1b882aaae1b1d8c1b7932aae17192c33757098ec655629c1d383254d516610a9458ab4701ecad1570786de0ed2b30c7552cc14a9621584589def1bd495248678b72219c3428ef6adef5bdc5b44bed97da296a5c4cb8916e15c161ff96b32e0717743a35701a5961852b7fd6f10c395bf62eb82a0adf758c452b56f98816463ab7bcb3105e228b2b7ac3eb05d2198cb595227893a12a49135221a99600a499e805f05d144c613882852261022e00a801d01154766910922909de489a7c9d1d923d6103c7c956f38e7a0d3ab78c2a10bae1852b77c5f50da159962d29664addb1684ada55bdab7a462c8d184af20c95bae8c5840f1ee12e265c585f517115ba67118cbd997a38fab73c1f303f6030ca5795c7029a52ca0a2c635085d04fe3078609255900160a28005027d5b962ea8618adc708a413a80532dc349ac11b56df8536538ab6ecdc1295e1562b5cc1b503724172b55c5c30c8952360579513291a00a2b54caf7180a0e6461d563b95ae2db41cc8b52a6970b7c9a555cf8eaa1d3c6315363a6c62d9aaccc5f90cd9187e178861ea73f1d4c9cf4a5d842a2972abbc75d2c79529635d963aa7630d64ae74e638ca24ec22a3c6f50a8d37a63609598989f1784abb448d8c6252920b2c165091913c62af84f094bf172c6f44681845e1a0227fc5bf1cc507760ee967309fe54ec52f845d0c82313aac5d17922e210248b9557980c255e252fca5f09d5176e2ed958aad37114c7da56738cea58aa52fc7390e62297ab0fc0130036023227fc64109fd54d62e885c10c311ee63dc865ca957005400e808ca72301847da511f85720b1a51dd5a316d1250e5ae8c2905de2eca27fc7390e621c642bc84fe8cd32d8cb128b4089ff077433487390e621c64b0f9479223e18a4a03864309fe28ec25e8325046a52ac4a182c705864e447038dc8a9571ce4398871909fe12f41928235280e19a451d95a70c86587c0ee9479223e18a4323846329560b1c7039391058513fe0ee86690e72587ca3c911f0c5213fc10d954d05860b1a27fc7390e621c643348107021e54d4231844f09fd590e0219642ac3f198c62756178b8653529a5c05f2d3544d62dc803d095e4d2c35342cdace60b3489a50c7a18e460aaded5bd20d212a482f55bd895a12ac8c7511f821619a2863d0c704ee447a334c6770cd21174627477d8eaa1df4ade561581b604428a4d6a92c3e0a3c13a91488cd30774b1596150e721cc439e87190cd254ecaad95352b0d19a60ee962b0cd2585c1b28c4f0cc658e497d56178e721cc438c940703ba13aca9a9616ac73176c1335565856e0e525f5c15d17d5551e5f78355156d52ae4db9389137d4d9e3aa9546a5f755949b34945a982556cb5c466983ba19a4b15953b0c865854aad889f2a6a58e4231474386164ca2334c1dd2c56190ca0396150e8a1d0c39e94c12ab6227c16384632a6a393c331865f089e083410d963906ca19a49c892fb078e25144a18f6c8cd31ce439887190c52191c16196ab002252ac2a184db0cd158e6b1c84e8adb73d9c8bc828322395b6603d8ab8acf7084c09d967aada717642298664ac07085cb0156d19e26103c80256cda2f245c42078f66ad7f01ec0be56abad562da278ccf1908123c82b52d6a51e91486e207840b24355ad62fd85f919415ab6254849d1f755aae9c48b66ad533d547a482771f795a967a0843f1e1d5a8e11083b6ac3f444414190b4ac2306cc685477f85961dfaab2d6112c3e55929dbccc10b7a00fc9db56a184ba0dd285bd0b706e95a7e2dc9114ad3b0a1c9494f4f85163d3a970c119094a4b82aabc3272aae0c7ab46c327216f0cec1924f37a16e5a347a58f3705023cf2b46d68d051a09cc7ab568dad1a3e2a85bd69d052e09fc14590b6ad3b5a74854828321c55a76147827522615a6e2ed8268ad1b09dc7a8568384ee53c2b35c03325cd164e25a8592a5834b042dd85bd231d1dfe141877e9ef31a0c3428f78a6cf4d9c7b9966b1e754d9eb419367214d5a0e1478275225159f67b9828d1e7559ce89a84a7095e4622b35c28f04ee3d3ab2dc6830d49595eb2b8f971e7e09dc7a95657acae43b414190aaacaf09d41479136ac2b19040ee962b2c294eee2988213277558ae2e896198b7e1862b0ac6290e721cc48318105021a118ca5284530c86030405e80c326b258ac38c940703ba585427f56178962585ab0ad5a72c2a145433189430cbe191cb0c953b06ca3b3c1a984bd09b60c9411a932f1c0e01b49c881570cd258449b1857110da1e9ca43964595720bbc54d536398b60bbc5de4669951e2da45b38b5316c62d9456b8b412bca19a41d293629287250c4df82ef12c558ae7b694070c8e569c6149389184d586625e84b1064e585e1ba960d9a2613a2b03c155064952ae2a994ab0a260554b3e54ab8aa6144c093813106493db6a558f731eda10247b554aba95610342079184a65f08d499755ab807a12bc9734fdd9fb6102c7ee46938d265b6aaafc789046d13fe3a287430e7a138c2a984ff2abe56aa27fc1f909c6154c27f84d6abd313acad8d61709d123161ac88c4ab4f5af4b5255a58e8a1d0caa7c12b09254f16b3589c2a56342742519088866b1ab419a41dd83ba198c32c8c4ea0c71ce439895b694bf3b4438c41dd8c82077251dc7390e62)) (q (ReplayFast.packedGroup 6 0xbcc5325767a8824952bb2c2f316c15d8659e82f11465450e5db82ef188544f65db82ed14b542b689e90ad04fa43da89ec28904e244f2858d0b1051209c48a150b1a20e09f485857078b4e5c1a5dfc27d1fc922fe45f9761177d5d8e0f982e8aec30bb4531575f81ba035c219575d8d0a0c22871d131215209f48715131851244c2563c0bf2cfd06a60d4811502852ac65638ab0aeb70a14a90c5bd2a41101e627923f26ee49ec203575982ba4a24a5d575781b60ba227bc18709ed4e0e2fc875527055a262fa9688abff1b04aff570785764a3ab77c6350a0210d2b72c44d1e955ae66ef937708615a7e2d085990c2905162808144aa0f343422687f1001e0044a838402ac4b111c6c455ad8d565bba3ddc15b0f764ec20e0c1850732070227bc2130a3615d4a0a84f6ab3b0a3cace557196da0bcc53344738b7e11caaacc2cb2a81545e1079570a7ef15a49fb485d8d1a0c623dcc5990c89112632187b883bf106c377818f276a13e442e81df107e1122a7ec399299153be341811929dd395e14e967505d1040608c8e130b16395a07dc0fb03be040298ac3a702b61ef2669c00119a609ec6d1529583f20e4a7f9c517083613e27a7c6bb061e0d4227cd35f282a13e2565c36f1d690dce3b1837307692b1e5638acb1e0b1d8cb834eef84fe0a0c3684ac79dde4b4c5634eef8d8a15b42754eb58ece0ed2754c22129413a8e3b395589d3b0d841d94e7d84e609d47b34e559e9e4472724c6931a25388e31684349c03183430885ae9b6356b41054d798e6e135a69ac5a50b3a1852676c5b52d3d1e2601b927d0f1202ea3f9c5a50b3a185a3e0c5ab0b3a19123c5c5a90b361912183c59f0b2e1852158c6b70699092ea0581d084931e7c01a42459cfa388c1d683b10492395431782c5058634d41258db1006e39540008271046e1f143e687cf0f3e1e2c1588e49048a1f040d281b91d521fb41d883ad2a263a741e1967f09723ad475185bb0d0a047c3f983068f8336c401b83b1075a3954a898e9d012e02ec07580f327be33b2324c5cd0c0109161d883ad1caa544c74e80970786000411581f5075e0eac6bc93150366045c3b6824515e10ac61d683af29ee0c6c7518eb5006a35e2125ce23049239541628d35064e388c0008db104e200dc73e82370f9a1e2c1d683b11caa544c74e8097049602ec0d281b91d5219241588e488c931cec1d681fd075e53dc28984bd29f90ac617f831e8497388c1d683b11caa18bc161801901d603cca268cec8493388c0008db104e239f412083ad07620eac1588e012a2618bc1628e9d058634d41e18097003200dc1258249166208dc76586490541092e0fa83b1075635e498a81b315d5092669a80371c460004138831b1c921f0411b824b0f8a00243e882488f8334d401b8e23000209c411b87c50fa21fb477787c10d0a3ad2777c00104e200dc11b83012dc633b476580eb27bd3b2e3e48eaf8fce0bd23e0cd351c4600041d6820703ea0ec45978309001239d4757829f19da04440798a388563388c0008db104e20ab416380b3054e39241bc8eb50b761a1411c87c50fb61fb43e082b09d5b16fcb724e8f8b76540c11d4e5580020b2c7004e3d8ca258926e3d6b91f8a06dc7f94d079a0e371a6cbc22d012a1db26a8c5690ad65d0a683cd511a0e4a2c7564d079b2e19ec6cb86671caa341c76585bd001a3bbc2ad950b1b25365e72a8d071d96365c2de803f0aca15ac23480eb1c7a0a1c94a4e5590f635466a885bb1e0935466a88d912a2e39547098e8e9b2f15a42b5805300aa365a765c5690ad6103c205800d2e863b2aaaac5bb2aaa596a72ac119022e3952777c00d051238f272ace551e023bba389c74f0e251f7608c84a70d0611fa2c6c5c329e90ace2c685890b0e1f74159458d84760be43e2858d0fb60acabaac5b7051e364c9f58d6685f30be411d5753989e039c7a55751832e087c2a081d4ae9f07c41dd574d876219843a3574b8436030c0eb57438baa0ffa0cfc19f2e855cce020973288531be42d784290a215d260d097478e020e4aba2c5d51a3d2ffe6f48bfeae87066c01453af8baa135a647c1a1275d1c461cc87108dfb158c2af8c8e8df31be437e85aeae8316ec24f870b2cb5346624d8d18ae7f18b4646c0ad086932062b1855f0aba323426c8c80acff0044b3f4c918ba61ae42d74c8f991e1a74648573d89664e52b9dc5630abe02743138426ae731a0c23c8843112a1c72b9bc01b02a95cd667d8154860b1a141824de7822e0cac6f344798abe15843418478ae6702940144dd18ac615846e857318abe158408c847a83131dbca74409b8fb6026c15a81890ed90c1e3448306ae5f1d741da4ccf8b7a333ab96c02d00fd55ee1d786b70e8d4eb631d93aca8bf085403a945e9bbf02bc6ef522f88be036c92f8f4b80d63d2a8afc60f0c1216ba8acc6b50dc54406917826ca1df45648af840d1eb5409e81a9027081a102478f957b20413d0e7a190ef22013d2e2f084029e873d2c7a084091e85530e13583430e8d50e60c293cd2872530aa6dc5bb29b551460c2945127995cae10a807524d15ca6071826aae4f09ac92f468b8d1e1a2c3a357258d721d1c34784d6ae47127c87957218946442ab8fc5c30fe15c76704925501be0b9ab8dc4b727295c662eb826aae2f0a640475715828e053499e57138b7e) (q (ReplayFast.packedGroup 6 0xf241e6815b02ba262468989ee86d30da496988ee86d31454bc988d306d223c49eb88df2cbe1aba47ac1f327dd1abe1098641291223d21b4d79311a6084cbbe88e70a2a192c3aa935f10e25e7c47987632efa239c2b183c9079a4f5c46f83a52cbe21f43548369077223740f886af09ae23a2bcfc7550a2a5e4c46982132efa239c9af88710c96158c1e483cd27ae237c1d2965f2f3b21f435686ab11ba344c474565f87960f3437286eb0dde23d4475875d2cbe144abcdc1ef07755e4ebbe88e70ac6145474e88dd074e5c3447987530d5a4fc4478864b2f3221a443c979327ae237abccc7530add5e4e1e583cd0dca1bbc6d388ea9d3b087474e578baf1628043aa8a06af171d443a989fcae57253c50089fd122627bc2fb972aa9870db497743b7843a0eda0fbc1f70ce54c8e1ac9322a8d72484689892ca05b1cb41dc501f8bee517a0fbd02d2efa407c0fb544387960f3471041f78f161d9c32c93d7076216b400f85a90b464fbc75a81ef03e607dca21925f0e06530a816d02d0f1650063b3963ca05b5df480fd2d30c8211a26f9d0371f7e03cc8d146738ce619646f948a5a71e50044524673aefa26a46f9978b136e19cc4c98579079a0f2c64789b30836238c816946b203e2692a35c025002e031c3209797138d40b605980b928d6249a339cdf30ce6409632089c6a03f0f1c1e483cb204a407c33d8409205919cebc9978b136e238cbbe89a9004a005c1e586eb2f2e249c0638211017214ec1cc979120561ebc20d87ff0ce6510c4d95797878e0f241e597831366269420d852323fa4844bcac3d107ca26b426c89aeaf275e2c2bc89b6af2302e40e0578f87920f3435686ab12fa344c4d7578d8c8237cabc5c56d2efa1192bc4c2ad19ad5e1e0a884c2a81f0c2c18f4df3aefa119a0efd77d13520f346f9940f1366264c28b81deaf0b102c4d257838a825b52bc0c4ef1f715df6331977caeff264c3748c8f13655df61e483cb01ce1162bbbc5ad004e0c9c192836506315dce8e8840f1f115d4e1e483cb0cae1162b6ac19728855a2620691f6ad0b1da49665623a822501c3c554978dee1c62916c0e724590ac618582b086d30da41da53c98322051c0ea468f8d1e124272cd3bf1cb2074a996c21d03a94aee10b8c0b292e4ec2871c3611d693ed6ba982e6882b105404780db00c23ed404680432d1a48fa7dad4411f6a0ba2858c7470a0a2b52659c7170e2a1d1a649c36505612f6e876827d2155105620a808e947b0bbc51e4ba9889a382256ac68b092d28eebbb8b98882b313c030806f07c628ec95d808d10be51e40228415175208845ed845f089a3fbc649875315a9324e5cf875515ab0ee41d986990e5a0d8456a4bdb9752501c03084030b2a167ca08864495ab0d4caa68ad52ad22a4454a8a97265a2a0a56acb4d16862d3c9968ad497531054030947910be28ec627806f2d0a2ea472896231bd22a3c5b5947516812ea622f841514765a145b58a8f128601bc1f18ba8979b0c2c1a84ba98ea6085cb4493c8901b17743608d1e882b28ec03783e317521054b42880d16ce11845b5894316be2f6c5b4480d88ba2d9a20acba9147601bc1f1940725a62f345ce8b9b16ea1d2c649845f173217d43268415101a19aa649cb75173601bc1f18b7f17b650445cc4bdb8bea20f25e6cc4f14764b4c5d48061011a011442f92bb00de0f8c85682ef179a50446598c75192617ec41e4bcd979a2efa5d4c061011a011442f92bb1476313cb6a92d316722f6c5508bbf215a0d6c5d48bcd889a10ec8584ba9978a2f6c8718bcd06c250445d48bd90c9654c2b6acb312d0b0184a3c885f257628ec62790e32c46394422e84e8ac470dd4aff958386161a62996c2132659512e0ce96d4a65b1d542fa93c8907b20f473152bb947617549964a3ba5763ab451d4fd5a752155251dca3b1faa4aec1f197092b06394454784dd28964d8aac1cfd525762a3c4a1806f07c611749b182172b062da4ae0886d104e104cb115583a902018420285950b3e1914a50c7570dc54ae695c8fdf007243c295cc037007e407a51dcfd522620d4c085947925721b7c51d52b9875a1a6251dd4790466520495d8107021e0184b4d92b900de1d1c31b82c307720e34bb98a8f0416055c51d936308ba4d6c32254818bba1ad468f513182160b1a7eacc4f1faa520485850e3a262560c871548180c21134201859f28f210ca7eacc4f29023f54856548180c252027eac10b1fa94aee08794a125753fbe85690b11fab10ec5dfcfd504e22efa7eacfef05123f5295dc45f26b6535423092ba9db710fc21d8edaa577394426d954b189e0f8c3209685257514a6297852917194aee5988b5f16da2a3c95d8b66ad0b0f8c856977d2efe5a141e88c2f188e4aec620577f985a309c5568c1f257714bc95d577d97660f445db441387a2104abbdc50509855de65988e6316bd512e10b8b6916622d7cae0944b1cc54e4632b9390a5771d3c10b92baaeef28c41788b38aeeb18a43158746a90f056c1ac9486a577035432892baac6b5a2cb1a4a8b95160bc450757738dee0f249f987470bba5a9a9f4c1f104024fa41dc43f38b2a0fcabb8ca8f05e6284abb7c2b7058d5dae32e85af0c5e0b9ab4bc6290c5e4e129d2d4412d2e5daa944c6af02ba4a249d2576d83e61cc4173576ba4aa0b92bb4cb6b18c2) (ReplayFast.packedGroup 6 0x14744d684df09b2270c94689a5120a5b1c4d7978f0ea217d403b821502ba13c47d940fd82c202cc33989bf11c606b44b1851501fa380c4db416191c607044e38837136e0584464854d123923260d6867324620f1c1e588b2900f14743db89ac82c307044e38837136e07dc4d981ad0ce648c41e583cd02c23fe42778ffa82c320dc4db80fd035a19cc9188ffc81fb07044e381f71366157c0d68673246226fc4b188e3019e0ea428a854d0a92249c4d68211030e03f4a31878d100e4acc42c89af25a223240b082ad13261d0c4be491d8172249a41bc8e3043206b44b18673137e193491893888ce7070481244f585da03f20e0c837136e14bc48e89bf0e9e070449381ad12c619ccb6a89b3127621a441c93b91352117cba988e3134a03249198219016613d492347b5a772106c41d8835088519ce38288370f6a13b42a88673126624ee41b9633136d24ce48e89bf0382249c0d6896310d220e49dc89a92ea607ec0f9947c8ce7070449380b30ce6030c4714673906e26dc297874f035a258c06782190ce51ed641b89b70a5e1d3c0e089270f6a0f2c1e689b3191e15144d6893326be21ac44b870d0d3a270c49d81cf2eed24ee0d680250d3124ce41b89b7042e241248ec66712391df6326877c906f15e441b491d8e0a1e2a41bc1c1124e1c143c5979708b626a2403c3c9079a344c4be815b12091ed61e583cd0dd65dfa1b4c53304261d3c9bf941526bd0706382878b06d2070423088e283830f341e583690e0a1e2c22d89a90382323c4c981ad12c6035429d821101725e443d787b510721e4c41b8e6301f25e1422243698e0a1e2c29d89b706d21d3c109845f2ea6238c06480b90ce7491c4d284f580ee24121b4c9b704261d3c29d81ad12c60f2c1e689a926be21a44358839112e4ee44d98c8f29fa264a0e0c9b30a7606b44b1841b2c5a4b8a0d6c3690f1607040d68369253e249c23089b726f20ab44e38cd726f6264a1b4c1ad253e0da432089be86d30da4bbe8cb886d30704493977d13520f1c1e483cb03ee26cc20d85250af247f49089795134907de29f944283bf138c6d084d6838306b494f83cb0382151c4d9821b01865854037977d135203ac164801f078e19044df841b0c96077c4db854d134a22cc98e92f904de0bd43f292b90f8e07dc28e89ad09be13644e19381135d07de1e383cb23fa44141e9823a83bf5df40d6929f1352070432089bf0c961d540ef41c1835a4a7c4e3878b035a4a7c06d93d51326086c061961500de5df44d485a307920f2c1e6933508c226dc4d2852f2c6621b4434882710b24ed44d996d51b4e151439b872d135a0f44209841707ca17944d78d132a7e1b8c27541ad8ce607dc0d681c106520da440384f525a64fc449b89310e9e500448e88f700ea0d54ab444f58652201c1b485152efa24ec10a84f5125624dc499874d128e247403a89e513c20dbc49a494786da4b5c498932306e624d227ac3690a2a5c340ad8215074e0ca4bbe801f0b460f241e583cd25a64bbc9a3978b06a60db4397872d0e6209ac6d393e905d2135c064972b0aba4d7c434886f10721de43c984f512a657e450344f5932a251c4a4894b12aa4e3c27a8de2932b0854565493b86d21454bbe88f72e1a242448a89170c964b4c977891306da23e4179899e900f24ec9ab880711ed24ee3ae801f0b460ee4abb81f32e4d201e1b485152efa1d741dc9577100d07060d6867303ee0da428a899512761d740e0942b2efa0d848718807077524ee1e483cd1276344ca15836121c62824499895313e25c34995807502ba281c96b874906b64f044fe4a09aefa28246eb892b13b6251cb86901f13c5375e50489e525de24724f2c0d1042a01d417980ff13ca1e4c437935e94131d243a6932b126d279617980d10c964ffc4f089292e1a4b5c5004807842a0874112892b123a24c449980d100ea1d54403935e92770854bbe89211302263c10e970d131a1d2c977836d127601d44f093ef13152786068864b05e617dc9b94995932a23fa4cfc5f71d3126560d688f71d3a19ca357d357126907069ab8920835b19cc0fb83692f1a06b40e093d72efa0f241e692d30d5e27944cf898f140a03441d281851a26438c4fa8a090eaa4d02357d77d132a0e6435789812856438c987894713c201d41798f688d5f26540c283a525a608442b180d127ba2624357942b21c61de44a789fd0f1a2b2e03a8dd6932b4b4c9eb82112efa26544bc899901a250ac871893f133650cca2b480785e64da20e0c1ad27ae0da410885152efa007c2d183cb079a0ca41d3815b25a6201c0e089951332158c068945710d21de40c08187132e144c39687392c7a0ee413597628383084428a977d0382277c3a793a326bd07060c2815b074e08442b180d10ef207b43d7880503824f3405989ef855a0b1a403c21113ca267c502856301a2061498a887526ba55b45048acb141506b61b4977d035a034448441adaefa27bc9eb836904221454403891911fe24043758399030a4b4c8718361076a244c48a872f035a4d72403d77d13de4f5c4038185120127be2b18908900f201c43a891925a6515c4894807874e0ca49eb82110b5a007c2cd85a90b460f241e688070f7a055c0b089ef04d62464480890b279a135c156873d05c927be2d6859b0b52168c1e483cd1216135c397963c8d5f)))) (q (q (ReplayFast.packedGroup 6 0x15bc0f48eb511be24ec4cd45c78a661d3c109935f10d6225c43687f729fa2674193856f835a257c1b0836d12f224fc121949085af14cc3a7821326be21ac3d8886d0f4e0f241e6824d132e0b5c0bc946702b626ba16bc35306b2503c4c2424d87324cca076c1870a661d3c109935f10ea15740d680d501da25d40f488f3019e4b5498a8a0721c62632076c5330e9e084c9af80d5035a1ba443687a7049a03b416b815b06b205e216bc21326be256c96a898b1d6a0d4ca5a897e81db1d3c299818704264d7c43587b1035a1ba406a824d037a21b43d383c9079a0ca468990e305ae05740bb80f301da49c41d4872926ce25c216bc9f125aa259a126c74f26be21b43d3824d03d223c475a90e306a656fc46e424d8e9e4d7c438855d07920f340f488db07521934bce41e984421d3c9af886d0f4e0f241e692cd0e5e0ecc1a9836102f2519c0ab815b09ae260a0e0c137022a245c299874f04264d7c43587b1034a15b41e383cb079a0704468979101722404647890f0aaa061cb2e84c28383084c0e089092efa117c47e8907122a1934ad941c18a661d3c109935f10d6225c434885907960f34499890f191e53f44804115826e1d3c1e383cd022a23dc0a884c30a2a151448786e90382242420d856f10d220e442c93b9276a23f4480874f0ade21ac41a82b727960b1a0e0d77d11fa0ea448b856d0aba0f241e583cd09d2344c2b788ff10d21ab443c864708b2080426b872f268e241208ac1370e9e0f1c1e483cb079a085c08a893502a2130c28a854526be27e443688690f4e20e40c589f31a2626344ea929112aa07044f1977d03d25d4c22c8a070c8e060c9b341e987920f34689898d03e6080406e84d711e61cbc45293f483834ee40d68974831715b4ac44115822a1e9c436956c822b04dc1e483cd022a344c4e34115822a0d4c1ac93c525de248208ac2170e9e157424d83bd078e0f241e6818b098614549af886d10d2228c08a8859290e05f449088cd02ae078c0f4815d02b215144c1898509ae1ba49c5936f0d5221e421081c10d9e1b442e3847d0d3652f20c5c13502a205e40ad8920822b085c3a7855d077a0f1c1e687f7022a07040c5815b0d5a4ec4ad4949102f21b3c11781170b660a0c2e68053026a00bc93a84c30f3214543e887ed10ee4d7c73a82d710d2193ca66418b8e9e04540e08851042e126c1e383cd124223340a884c30a2a15149af898510d620d40c58119005e050c3cc879d1086205423e94bb1bd64d146f0869b14be11020e0c6870d2e1b3a0c5c2170e9e4d7c434885907920f2c1e6817928ce055c0f189832716135c20d897f0e7a260403b845901ba237208ac7f7042e0f1c1e483cd022a05e40ad892102a2421c847840b12fd045610b874f0aba126c1de83c7079a04d401784c30a2a4d7c4348875049a04540a187990fda062c0e0818f031a0b5c466876d00e225fa16bc6ad27625d74367418b877a0f2c1e68c8f0a8a248c465892103164fb4a48424d90b21454017849b07960f349b781c1191e151449189b31242533436893b1262a524416b85c7022e0144141824d02861e7c3eb41c1878e0f241e689852b52273c206840f23e904de24d83c707920f3448c8a0b042e1d4c0e089bf0a2a4d7c43687a70fee228c09b89c71a26263c4eb83592762521cad485f1136e05e4433840d23e917c60e08753042e0d64a4395a9136e05e401785b31a1504de48c821714161d4c4df851526be21b445187f70f4e126c1e383c9079a270c09b89c7098a344c4c789d706b24ec4a4395a90be226dc342840d081e1a948fa8ddb1129271e2b684e89387085c3a9851526be21b43d381c102f20d4c76849bf9232070450582170ada0f1c1e483cd098604d40a88937137e21b43d3817906b258344c741c187920f340ae815b038126fe3a982170a624d7a4dbc75307920f343678deb0d5a07024b3c3c9079a256c689896693670f241e686ab0d5a51aa420c651108126be4f58d13130926b69af949910d5047e344811e93530f241e589a588c611b44cfc0dd08b126561d481ad12d9264e325864d12fb277cbbe896c92c727642a5892a92a727a42a589349293272c2a58928928f10ec8f3493b8172380a499c41b25c522961a988a4924f09d41388f64923b4b5c06a41ff83fe1d1a3efc5bd2b290c2635b834a823f047c1bc83090fbe4b92471c195071d23261148037012e4f92452c3bb278920de9f880d4900f07749c2471b8ec60ed2364c30b06960d2439b92948313062440846738a2a14bc28b8a0b288627e2278c5cf0d9107de12882a08383263c68989f481fb0e9c1d4895a81ab0f2407e80d513520f2c0e089c701ba077422c40d58382271c06a84470c82118a0b0c5172c5d03564d281c1138e07dc4d980fd035a258c1e483cb08c211744df89a90c9a035420d93b9107620e441a888902c2249c29288a50e36110433583d1081226b42a4921082c305840e089c703ee26cc0d689630a9a51b44c988072c5d058607e80b3018607044e381f71366249c29281c1138e07dc4d980fd035a258c22e87b5135103f64d28161135a13c407e81ad0ce648c41e383d1231505862788837136e03f40b08673137e007c1e383c909be5b1c4e1928d2d262692278c1c1138e20dc4db80fd288626cc0b081ad12c619cc4df864d11c6033c1d4801f0796) (q (ReplayFast.packedGroup 6 0x1a74452d35712ed093611a824d12ee23ec18f832506a60db41b0813512b2056ca03893911f621e44ae801d002a2364043807519d651847b4424d846a09343d9c36f063d093647d853b046a093449c836d063d09364b9835b041e21e44ae8235063e0c941b0813512b2093442087b290f308d4119838f03de40b41c8439783420e5a43bc23504664ca2433c7370e5e5e6c1c94449802e1122426d7672a1921060ad87a70fee05e49d88135295120de2eb829d26111f5e26583ea8f5f4d1466c94ba8f2702949d0479198f22c2c2938c728f1b16f42da90d08f171acc2f14729850642ca344cf791efa1a247dd46af9b8e4cea1cbc23504661c041cb4653842614c432946a98046227a34dc8bf2ded04060d981008d0f05ac36095868ce7310cbb28a5a8c9f5dc455c45c78b7e191206ac0d51f1e10348ee40d5881610247cb401781aa3c1400b45ad83ba19522d4c5b907ad168e20691b88b37086ca3e45739f0610247c5456f8816103c8e344f58af222ca264c75f0c261b8a23bc1dd0c8911d68ac84e287d339f472a43e78e721c621e6c40f22cd0f2e32683c98a5e4d9a1e3c6b7069d0ef63bc87af03750ede251921485af472c80641e9a3b6128c8f440fd8e6e1c6200bc0fd002d06b69049023087a47fa0c7c2151189062e1a992d681db158c4204017802e13aa012cfa11f5610247de401781da11dc01289f90abe245c32788f3042a06b406a89750752033c0c58a01002e13644f189d513e6116c03b815d140e0bc407f87910f1a1e9c3bc817d030e0d4c1db89348317009432788f30316278c0d68975122e0854076847713f219cc64c418b8ada062cbc580d511ea5d4a0c5c025122e193c47982150aee0354012864f11e603b44378793031602e4357418b804a193c47981ad12ea033c48b821501f201dc4ea401f8eb62ad200bc0250c9e23cc48b80ed08ee27e400f801707920f2c2a484d913e62754044807707ca0fa47d340c983ba5d5a012c0ed0c820092013c2172ab9009601280ed08da07744d4402581da19042d485a3004a03b42cd85ad0a92136448589cd08ee27ac4f8928d0bea009c00f83c7002e0f2c044845d0216276c20d921f2a7a47fa013c0ed0a9213644e6928d08ee27ac1e383cb004e11744ed841b077a3ecc20591fe804f0f2c47483e700ee3eca012c0ed08ee0f241e58475004e243c47b818b1072216401289130a3603240ee818f133e24220c7d3b5277224049ce88fc819323dc46880b911a211dc48788f7019221bc3c98213035a035447e875d2c7a033c27a88f8804b009c23a88f70316213441c80ed08ee243c00f80250b46005c1e48549120e14940c788d1018e02e46929026831f241c230845d122a242432584c8831703b423b890f10d2032448980fda5a60352064c7531219009e23a80ed08ee0f1c1e6815d004e24bc10780c90f4621a40c584c3026a03f40bc418b88ee14542a4857313ed0326076847708ea009c497820f02ba15843fa884d0192062c4ee977d12d20ea43bc8181030a265caeb92ff130a0bfc1ac83368317057423b95c3139d03f61ad85c7129503260768027098a0324274847707920f2c4e795d913ba2f9c22c402781da11d40c5818f0c9e0b5c0ae80d5004e1e8c0be83532e5d009e06a875d075606b416b815d0ac2131423b8027003e00941e383cd0fea03f4498899511de061c0f48778831f062c23a80ed0d361e8c32782d70fea05742b084c508ee009c00f8025078e0f340d680d507561d7434380fd8aca152411292d709861c641b086f701fa068c2b78db1031e506234dc18b01da057423a83c7079a193c16b80d50d0e152496b84c306a65032343c75d11de01d4b1e894e8c9f03b4a0380d48be34d442b945c7aaee035223bc543288511d6076854f078e0f34bc344238436030cb0a42d7841e0854469413786160c7208ac5f9254d03b608a80ed026e0b5c4fe883712610b5e07681371402274c4c9891307920f34b3c84e91a26262209bc115026e0b5c3c543e987920f347d584ef1f510f9e2d6859b0b520f1c2d183c9079a242c4f988e913e227ac03b85f52f025a4a1dec3c707920f2c8f942d787920f2c22d82d708c2234c47288e72f06152c26c88eb077a23a216bc45b0b5a166c2d485a307920f2c16b88f7120e242426c97830a96242c48783bd87ca106c291921085af03ac22d849b003e0ef41e3801707920f2c1e6808909b20b5c4b1892b13b6233c4e4978302a201dc4ee85231f623edc7d58f311f42108c210847708ea0f9c1f4803d07a64c3216bc49b078e0f2c16b892912925e0c4e7841b0a4647f47d880752a42441216bc49b078e0f241e580770b8e0f9416b8f9b1f4e254c21c8faa8b8f13641e5892d2f06152c4f5841b0a463ec216bc077042a57ac1a9891c826f04541e383cd126e05442a584c2822b03b409b8a05022a03520f4c0d1019e25f209bc0ed01aa0454500874b1226083c0d28115079a0f2c29d81370aaa323c4cc878b28222b0447741c18a7602cc45d4137822a009400b81372c46031a09bc1ad12da166c2d483c707961914b118eb511de0db445982ed129d045611293ef0f1503b61e383cb079a15b409b8115034a07040f48c8f0aaa130c09a80ed05ae27e20f4c1c1026e045406a85330e9e084c9af886b0f6221b43fb81ad0b8e04d4126899d12be) (ReplayFast.packedGroup 6 0x1b4014490f8df20e340d1490d82b6009a485cc35177a2fbc71e8c4a9213309c9dd8af48c0f08a4b7046058bae0a7430c45878c0e161c30245d98bb25c0a483c5cf00b20b2c1fa92511cd1005e00b948c920b005cbb54903802e5112480c0172e0d23fe00b8e0091fb005cb9948fb802e5a9a214c01708511be600b86f891f3005c648419f802e067a125c017049523de00b922091eb005ca0548f3802e5b9a09fc017027d23c600b971091df005cb8a48ed802e4eca475c01722bd23a600b93ac91cf005c99748e5802e3bc2471c0171dd5238600b95848327005c0c948df802e5ac246ec0172d9d236e00b8e0691b3005c93648d5802e504a469c0172965234600b9408919f005ca4a465d802e1972465c0172845231600b93aa917b005c99248bb802e4a3a3ecc0170fb122d600b88b4913f005c9634893802e4ab242fc0172485216e00b92449083005c91e4029802e00a22d7c0170b5d1fce62f8aff28a230323dfc23504620d941844681822e1a1434046218002188410541ff83fa07fa168c21305a106463a981908f771d3444947b38a4624ca121c24312811d9e1388e7c8e1f1d44ad646a9842e4e0a30bc03f199d16760378efe85630d94158444b9cda334a1cbc03710e50dfe2de8cec86f7005c164817526790de61d3956e86730d54afd42d38432491a168c74f26d509fe107964683230d649a940ed841e302a043c1912b8d00761f490a7218a09fc79d400381da000c32082d100064d5c1698087003a08c400a8a7a810f250400e8231002a021c97d433786e20c7a198d56d065f0d64420886c85a708d469a86e1063d0b4635480ed81da0b4444f859d0b4a042c452861485a30b4445d823112820a94085889e85a3227c13780ed0462093408592fa849b16742d28618848705d417789ba81ef1494b1740ed8c82000a045d26b1b25008e01896e28007090c04589c50006008c4c88397049a26c449288c506e2240c4e0820f0e96112a011c023046a022c4bd8363063d008e01183710b3a16ac3ac86130c89008e045823513820c7c045889f06a6240c0118215041e238406189248047022c4e2874b113e02cc01188e1018652b449240238116271407582d10e961bac44f823511721c3c34e83251356054401140038116227c4e2824302ea0ea407b800313224d3437580c30f82238446280cf06a60dc41b18903138225ec0ad82150e961ab416887f906720cdc169837b2ade03b42ae89a708b626d2168c7ab27ea2682001c08b138a090c1378175075208d41198377072e0e441c78617049a37944d886e5030225ec492855f0a4e1d9c00182d305960b448a7832b22ae0dc448195171381000e11a82310466450485a91190c4e4b943ed87c5047208dc2c58003225503de119808b113e090c137823101ee429c88b88cb13220e5c3f992e50fb61f143d987df224103de119889f011627140ba83a9046a03dc47080c30f824d3449283970722185c29d8de513621b944bd845f0abe269c328841b126645b48cc885b066215542ab88bd09be1d2c4e040f7811605d41d48235019e03dc197899106f20dfc70c88c506e20d8c48189c112f608543dd432f81d60cbc44f40f781d6227c07b832f849a008a07bc08b046608d48a68dfd113e02cc4c8837b118a03dc4818077134103de0ba80cf07520d8c481897b042a0cbc3df80f68487022c0ba801d0466005412189411322227c42f934d0186238417688cb119e0de485c8275010e3d62467c235003a00548618087124d232e11a82310466445c1bc911a90bf227c0458941003a08c446588cf21560a1c42f8f52919f05d411982cb04e242ea465c08b128216ac1188473218d090e04589c5046a08cc1c781950116090c49247f39bca44923d9c59d002a1fc2121c175011608d4119838f032a250430b897b04860e5c4d88527058e0e5c4d88175046237943b39141224e0bb417788e11376117c20d89a68ecf16742d586450aaa1184011408b9176022a30bc235046208cc1c8838f0e6e5742045c8c506da1fcc04587670b3a169446587b30c2d233610e94048fe71d9c96987f302ea23544a8895705e208641e547f391da253448880750ece280c3d989ff129a23b400e801513f61d340438911042a1fcc1188f3706a605d411a85f724d23d5c4f682432bfe261a3b3c767268e1aa2338c5f70ce11ece11a87b2919708c497d48b7abfe139a452c59d0462169430c86e1054105d60ba8879ac6e08c4a208233253a119a0bac17512c1112e11982c70166112a1a4c6f50e31093611a823311c505d612689770c8225bc0ba88a50eaa08944b5417590f225741a4891f030a09344bb940711b205d44528225181e25aa452c24d259e25da1a4c8a5049b05d4465891f043a4fbc4b7874d049a21e44ae86eb0e1e22dc47d88bb11b20854466834912b25c344208972919b0d244ac88fb06b20d544b983731271232e0d282331176008c1634803a762200c9be434986c208d4118834b06921cbcba74175918a0d4c11a836f06da0d844ac8175026a0c92462c235063d093611a831f06da0d4c1268235064a0dbc1b0813512b205d647d815b12e624e443c895d003a08cc00a88bb11b2021c03a81750f461fd49d8949106f23ce41388f589177501ca0887c082eb085403a8174849b093448f82352e1a25cc192815112ca))) (q (ReplayFast.packedGroup 6 0x143a4bcc8b50b8d247e0d0839507264954b1f8c8e801b003448f45d9801a17624bbc00d2c6925ce006977492e30034858496f801a2b524b6c00d196525a60068db092cb003492b485d801a21724afc00d2e99256e006954e929f0034b9248cb801a5c02463c00d2d151a2e006868a913f0034b824899801a440243dc00d2af5205600692ca834f00340d344ff801a13fa3ecc00d1b891a36006868c8f130034a38412b801a04aa3bbc00d11951dd600693f28e8f0034989473f801a4a5a399c00d260917f600692828ad700343ec4569801a4b0a2b3c00d113d159600692a28ab7003492c44f3801a494a272c00d0e8d082e006820a89c30d4c77292132cf913067d88f9d087e3c6a217c00d0d16554a102cb6f16662dd45aa816116e5022e006891f0805003627084c1085e0034102856b0ad2022c728840919e634fa217ceb30d8a13042178d070aca15a427284e3093612f425884f31b16366c10286831a2e00e497344f389820f3c01e84f32b561a0c73787752eb6256a279c4c1079e39ec3ba975b1b9d13961a986c5098210bc68385650ad2138c370849b097a00346b2855b0b6a00f41eb88130ee217f41b78365184e022c0378755155a55a45f244e18ad615946ec44c19d82081469c84c11afa3ae42178d0724fe12c475384e111321e7c01a8e8089c313042178d07040a49fc24d84e11d72253c9fc44e18aca15ac2318eb90b6619ec00644c1885e5514683446983661e22212c5a10b321862102c87b011710bc68385650ad2547c2178d072a8a081467784251a2216ec045842f1a0e15942b48cd109c613a423484b10d8a33fc34186a311361f3c3ef828519c10816212808b06a610bc68387330aca15a439f803105160814a88849b097612c427486c50dc635444b485bb29b2253c341840b1d8908162b2950901161094145842f1a0e126c25e84bb2a4235f475c817301161094145849b2a4210bc68385bb297209d4004820500aa539c00684f31aa213046c0442599aa022c2178d071d6610940b995250d8a36d44b9800d1aa236e46e7840b12b656aa212cd61026a36444bd8d1c8117022c2708db5084a34746c881350eed1386212808b1a3a33544b88eb30d8a1b840068d911b9e103c4ad84af2cd5022e4b884e501163acc01886c50dc200342ad828f081e53c2045c42512e210bc683808b09c236446b28d3909825442270c6e109c225e46be408b89ca00c41148425085e341c2b3856b026a396c3bb8d391d420f0c04b881509623ae475385bb0232231c00682050115231e2b585671cb63a841e18d511d3601544644815884a04d44b74777885e54dc68344e5884a10bc6838777026a1394a9b8cee89cb10942728ccc8eef10946c88ccc89cb10ec72e8cf8884b10bc68385650ace534c2128cd519de16f401f897b19a211a4a8884b11a2233fc08c84e50f9a1f2c3cf888712da050a272c425085e341ca698cef19823352234c4af1a2110964b8897712be0034102855b085e341ca6985650ad225ec4b28d6509ca08a42db8d9308d21f143e687cf1086138c1e1842f1a0e126c2588eb91d4e253c08c847f0f8610943bb44e5885e341c2b285671b6a16d420784e5093612c44638dcf1b86206440a895b02321e8444386a51e5e050a272c42f1a0e15942b4856709ca15443628705226a373a4bdc42f2a92341a4b9cdb50b6a103c9708dc31e02373c4b98da892f310bca458d0692ef355c2178d0729a615942b58cf91d4236fc234800d1aa2119475f8e3301d60154205969c88d316f4102828f081e5b0407585bd0aca15ac2ad828f1b261f1c3b8953908d125d63e3877106f925b6797965a8eeb15a42b38e4712da1a14341877492e3339c2b2856912e2138a13ac03104ea35a24b9c5b9269125c673d842f1a0e1ccc2b285690e7e12c425e84e91cde35cc25d86c50dc61a0c7308d512b56102c733496f885e49fc683496d9c4e4b9c723478384fa1e0a270c42f1a0e12ec2b285690dc213824b5c03907ad1e0e2078783118d25a66888eb908163b524b3c031051655524b2c965007a00cc66849659afa00bc67749638bae18624b0c03729b5257e2b285690dc213a24aec5bb29f5256e34186851b863c046d447758eea386a4acc5f50bf22b9a4aac4092a41254e01d96828eeb39c471b45ab82a24cb2217c42f0aca15ac231442f92a615ac2b385ab085e15944aa87751d4125564a9856b0ace16ac2178e330cf600342ad86670aca10fc2da8d4508ca03ac0858cf9081e00cc14a860111061e1403f820580a6015410249538cf610e421e800d0aca15ac7608d3908ca36d4713810b19de03ac6918031101e56743e28951040916ae2cf85ab0b4e23a24a8c7d12ab1253e34186851d4e3c04725494b8d661ac44744949892e24fe378871892770eb42b2875b0dee176249cc3db07b2003c94049378a025dea49ac74f278524ce6808a8490cf0d844339681069a1cb4ba7493186de5a8a497c2a3011d24b60b994ee92570464252847c9253357418c49278e9a514a492c6e125f5248e298893a924358b43d9491f80d23c9248ec755270d24660d087012ca9245e0d08701296e12541c949159e423ef464d95c88ebb1d7438c491381ca00a242ac0c5017e216a27cc187042613e21f8c5bb051a215438e42af855e0fc2488c11908fd16962d285d70baa) (q (ReplayFast.packedGroup 6 0x178c20a88b29d8b19dcb0f81070ebe3b141d8939b1dab4cd442e8f0b06493b1622f806f155d353676d8d4c97d71b642b6810b28f2043c3af86771d8a136c0d3c1a717d63c2c763d3350d313b1633b86d90216043c3af856d09c651f40a881fd13ae342a5f5d6dd26392abe1a98c3b155e1d3cb0e956917d53b0635c84830406135a75fc10f020e082a64ccc9909c90b461cc82d09d77180475cd3eb0fbd1d9e1f490c51e7a09ec85443e987d21d9c14382851ea136ae70e82711b553ace25a83249d4f13a427584b51a25342e0cb8d0a93e7000c4f98326834f069c9784ea1828e3a6e0a680289a1707f40ff81951a153a660088e229d233a4474c90ed05163e5a74cc28d052e3cfa748d1b721b60a3c7bf4e83897e5a32740cbcd0e0539f6021961f02a939ee009885c9cdf0904133873380021cca733d2871ccd39b600d896e9ccf313ca4f83fe8c6b13944b8868b126e18d26e3cdc7155927ce0a689f29cc7067c286499b83fa266a730d0eb1f2a0a3c8f64deb9bd62d9a72ec5170a622b8272dd4830a19376e2978dda9cab21741924e4d871604b418c4e4ba36a3dfc86d959d236d391e49b8de49c7b1c046ec4e37875e217c014820b025a0d42719c7770649389e55a820a9c37155426f8556991b067c6464e1980423822703c37506320c72701c32528e60c62673c6b719cd380626d944698a33e248e8828f21c130ee6168c3b17ea314471e8bc29bd74db45b64aaf955e2ab25c7c747139d2dfe5a58b39171e38f45bf4de3972614945714de189c252726edc53b15c51af635e85e29bb3144428984b125f91a1e34384e89baf217c1ba492d805e24b26e7c35b1605371e1ad8c2a8c6b18d43814dc5803209926e1c389141526fe00689bf041536fe0e69159113d36e61d7816b0d8236d6105838d09c936c61338e8304c936a68c18f69081e45f26d3c16b0d822f32544c9331511366e1228cdd081e38fa036c06d11e922064408aac959b1a4418f4ac586222102553c10f0216000c0c9947c95432a9c5628aa11c7a2b323c8cb230f21364646994309acb04246b248eb8d1a23aa6c5c62b0e05360696e948309ad35f650d807715b1355e519807716f1255ea2d925e929b355c150493d927a255c4a682d1123535ce31589649ad31d443684cb58ea61d2c65a4d65820613cc420494584420eac4a24d61814a11626abc5d71131354616f82a099670eb427285658aca32ca6a2c14b005134fe77d84391dc134e676384391d75348e272810f14be082a559d37112552abe5528ab3153638f45574d1d8256126268bd4f709853446470885b0415342e4b98702956b006455a4d07a4f60faa680c68b25f933fe0fa8207022133e64c4826499e733ac46381a299df1ccc44c4ced8976155a675c10d020a082a674c6bb09c9339e1b286e293b700644ed4ccf999e3c64207902899c31374006840099b315642aa84b1191d33563ad84e899a71adc1b294a099a31964164817507621d7c47884e4999f4074811840d1e2d12ae2558980999b26042579316997318ac659c6fb0b5d276e00789da99334fdc35e85ae88eb11d42754c91881e10348fa91f9093e47da640c58309d128265f78a0918b9303e5f28c2b291e2ab2606c217142525a62c1857909b225a2605c4e70b0613541054bbd8d16130a5b9c68b16df04ac97e4ad58bb2100a565cacb21163ccc205909295972b2c20784091e592b2e795840d21091aee35f86bb0b5d265e31a84e491bb23744cb4ac18c5e16ba55ac02102d925a610584e712d205b453dc12b0985297e26a84e894171b6436f84e4939740644e5901294130d6455b4a079efe46cc20591b4940b3c4c802840b200d03a605380e8940737a42744a01880250f42699299041527fe42088d3016127f61228ce9081e3a424fdc85b250d27e61fe84e8879b43bc4fc83cd1eb927e6204840b1ec504ce18881328c4b513c31249f78ebe273647886e281ab03544e691d493eb5b4480749f3828e234a4f8c5e311251bf637e8c8093db5304a5749eb8d6e1b8a477c1fb03e623bc0e849e99ebe3d8421c8f5a868f0904000868d068e27964b985ae93c715542ac86f92c4127868ab9153087245524efc2410002082c42f889893bb45848b4843922d5276e00d88f693b307ec0f981d4839b1cdc39686e2838f07340e3820a834f069c950855093af1a3419249d589463f824e9c043064d273e0b6820a939b478c2078f909397103c78a49c987620b7c2eb89c4938f0a241438f96938b18544e1c8f10acd2706875843921d126fe2698400937743b42078f3e936f0d8c6f649b5867637b24d9d6670ab526c6399826c935f049401449ab90b6135a4d4c1dd0acd142e37c850a91bb02ac46e49a7825205b24d0c99d00ba02224cec3c7069e174c30a499b8e7614424ccc5bb1c99265e094820a932b0bbc5e144378a1218d421b49938a0e07fa4c8c6f90a21263e1c682c2931b1bd40d1498b81c2035c23546939aba1a4a433c3a702b654a2160c30b10cd0676160819d27a5262603380630415261e207828f2a4124ae341892a930b16cc9244813a93e058c24c458f8b52204c3b892ed0b1e4b9a2edc5db1f6a313a4c1c1c3041526064c08983213e12a48434983893a127c8464981a562428a4bfc7532b52498ca43497d8156082a4bdc21d28e510c621984310c6a) (ReplayFast.packedGroup 6 0x1af447486b9090655e23f9c4bf02661fcc470867719fe378433e81331d4658ec31f863b09d223cead38b6d127a376c64c86e51bd5238625f94791d8e04cc75193090b42587c77a80431c0d1fce31d81330436021c00182c711e619dc33e96b728f20b0c03e88f710ba010c18e44bf8266126631f863b071f1d7c00189cc82671904230813282f714dc29d8c9e826719ec099863b0c7e0e3c33b867d02160a940bd80c328224d6422f8f4b09321fcc25f84e88fe709040008003018202f464c885b197233ac12d8199118912fe1b8838e89335b2c06a8c26871f50446ce849886230c441c744998266117c64d810b0c7e4d6416293792822030c0bd849919b235746138ab718be2d9c57f8c3518a601ec29d841b1f611266b658c2701aa37b497d8b6686670c4c1c8413388c204ca0d3c20d19b24f9a099c003034e0dc416384eb09d218ec31f8333075a0af4099955b0cee117c33d867d054a32647a5873707123acc26b413389d213ac04288e11082216ca27814b02650cce0d3863f0c7605eca08833306e2309c27484eb00065b2c24c8cff2ab619dc22f867b0cfa326415287371e9656c406a44998c760b1c1b88003053e0a640418085266a2c64087867d0cee4cd434c80d7058e544c31d863f08be585ca0896cb055a569c00184990e76278c38189d7026a317c57f853b0fe51266691820d048a3b6c6994333834e0dc457841a782f60ccc3af86e1034e50444858cff093219649bd922f2d96309c06a9395097e5c7c73d83248933242caad94c119fe0ccc22f9411034e1b64370875f0d8a05ec33b8a0b16fe126c26d849915412d2621e84c089332d2416392fb24aa48fc13282671b62006400d85a10d3238f41c48499184e333c03d8f431f5a1a244b04b7f89c615645b382c725f63bfc92a923f04ca218473684d692170ccc3af961f12160ec432c937b1da9242ea6794790666117ca0881a70db21b840bd96171216136c72886990c7e000c3af86770f1632ca485ce7d2dba242a5a4cb7f16e9242e6138ab715fe56ec62041a780063b14a3c93f10436117c19986d90ebe05ec33b81a728fa136c68585a12a7e4cd44858c2695432a8455f41a78436069a58cc8e10ee91dfe3f589d682f719040bd417dad760064b43417b96321dfc0be82c526f218fc31d80c1017a000c0bd856d0cf619dc33e84e9054a216c1208ded0002253c64c88e90e6e096c26b944f11892d1668b83249633042c0bec67d0cee19ec22f877f0c7e18ec0bd80030ada0b1c27584e902fa33fcaad82a519323d2c39b894f09ae23a4a4184b525ba0e24192417d88be05ec16392550efe15b42748b192822000c1a9806f0532585c083810f266a2d2434c80ab168a05f25a4c085075a512c6884b458ada145472d8b2282fb15b40be815704161cec122820d1a992c660bd856d15e3000c47984eb154e5ada102c2051f29142e345850a924b37b4152417dad7a24942b8886d0f4e05f4499c933157929ee0cf80290aaa29ea557c08510822a2642d812b09ad278e39b819f0df226fc2f149258ae221b443587a7112e24940be815b17e62fd45f087532991249655e8aa90e9e53223bfc37102f719040bd477581560b0a1c5d317199a4cc44c0417b82f60ccea08837482f750440bd94ab046224944a0420dabfa1552102d1ed21d65d548f041e3825625ba0bdcbeb1d8a117c31d86770c7e078c9bc937b01b64cd4b8e8cd1058a04440ed82410dca5304106817b0a2a2c8c28694f70a5e0c9425a8b1882f70d4c2b8886d0f4e1fdc1028abd16da05ec09a832505fe0ccc5fa417bac4e05ec03d8bfa840b15c4435889710da1fdc3d3874f26da24cc1c58775026a0c9417f8333040a53f45f04775ac4e05ec03d8be4871758ec9b6420595ea4a4457841e397d63b14a088ee5040a0b1406080bd0c7e4d64082810d01661d7c5f58ec50c7619ec47894110cee5af422f856d06a603ac2b8886b0f6220d4222838b09b61dfc3ba84e50dca3bc45448d5d085e130c09a831b071e06040de89e303c62ba24f1d2fb247e278c7b68af495135af42b8886b0f6221b43d3963b01664bec1328cf90036060442e8325026a06f457a8a8900f605ea3bfc555097a4a8419287eb10ba04a46f7438b8ada138c2ac885b2d7a15c44358835016603ac222877509ca33ac3bf81990716581a3bfc77f25f62d84b078b5c8eff48fc13384d713264b723bac0011a063bec71c877f1c1d08163af8beb1d8a18ec31f88f10cee117c67f94c1058e139492a82050a2a2c8c380850d1dfe12d4a7b8324840b1d7c5f58ec50cf619dc31d863f11e2504467f84e50dca117c16392552ab653042b683530eea136c10292a10712386c19281350fde22cc4f1cc3b06a6078c5578295050e4442102c4db09360b1c92a863f0cee19ec362869900220064b8f826508024bec3c588e90df2278c33f82051e86333c4b096948eeb139437282c70ada138c77f877525420e2419281352622135c7a592fb16da078eb5e874f151e009cb1381e316923fcc5a24eff8d320084b3f8e549de315b47308dea9dcb14bc2988b049d8b23ccb5b4beb8dc250445f594792c3e041c085845f0ebe19dc70496171d8a136c73e8ee507624e6c72a4ee59cfa51e42b685590c7618fc478875f00fa275c77288e89dd7091476d87ea935b1d3c4d64ee5a99e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1814950884d0d310b36691861d28f217f471184ed011e382422e880d021e52ac7ab92c1290613ac2749613059a130c2a284c506ea140c1d58e4f10b600ac6818ab31eb610244ac8ff722fe06cc8304f5b9ffe43448c1919d0202419a559d3b721a64edc1eb903d156643327abc31b1e163ccc163497bac260dd22fecf5706ca22cc047810f28f225ec398873903ba17f42bc8f5b28821a64aa68cd892f7348c459880d011e041c4bd4f5b9a4637244594f57901a023c0838d231eae22cc3988f590af21a1a7acd2cd06e91a1e34388b29eaf22cc4bdc4591b912036030808d00865a6c047810f020e587ca3c8ba9116620341b2923f2eae15e471e8699058e0c9403e838728e60e247ea8b8e901b01840468043011e51e4459880d253e501c969869912f63362406cd23011e0dd41d7880d1e363d5c22e857f26b625cc3224f5780c2023402194791a463c642314f53ace654ea7a8c7570e313ce6a41809099d30ebc6744f3791e25282799d3a51d453cbe3228fc106493cb631c82c31e575d246ef4d039a06417a792c63d0d763c6a6d5cdab16013c6e0ee896c9e335a3419294412b051f8e1c387e306313c0666b8b528f730aec3dc48cf8d6e233a77fcb692b0231822cbc59f0b2e1862295c52d0a562c4277dc1950ee9254e0008e3f048a32f44a98da29de3002c7094ed580c25a6a763c4631d671164751cddf2e92544a5cccb4d173251d454a4e7d93a63bd273dcb67151e39b6ae793fc9a672b5c9b18bdf2b9e34ca72dd34b299e4e7442e4e4d96c22fa41aa8ab09c970e1c34c4e3d80fa0774bab8e1b14152f7e8a18b6097bb08cc09894f7057a00a24a9c5cd04ee254ca7880371f892cae02188f6908f211ca72495992b22cac2fd8ae494ff17ec2fa8a7e965b291471e4a8185e22cb2523ca8105de0bcc5234a8195020bb45ef4a7f95ca2e845cc8b4d25762a52522ca7f05de0bcc5224a7f97ba0bb453f4e3daec22e7a32ec65d05d1386e37b869888ef5a5c23b93849c1f587c42f8ef52de623da6e3cdc716b9381e25a95789bd7519446a4db18bf217d45b54dab95ae0bbc5754d8186160e4c5e6c7371799353696e87328f73097c2d745a78b4e1ee2699d3fb151d348e099808e9a2f0cec688c68d1179340e7fa90c922fa04048c44cd199a2340c87a843d1fb5340e21c843b1fc533467ef90f1087e441265ac30b0721317e0f881d0925b129c49644f98a3613e258ac74b18bd241643c89048497000c12549fbacca27ea4bcc62b12f1112643b84489207532c48149018b2e2402471c53b1629238636088e291a321e446848bb90f222ea139c27311c106763a88cb481bf037c0ce4ccd807e528a348c6911c991cce1208732993f177c27248c98786232262fc3592ced08b63a8949a813708b404d4c3b82665152452c8a51a69040601d810096ff0e64a284b15873250e2467d653119d254e2e68952917b18fc00188e9117a178a0bdd47b02f62c5257fc30f06392abe1ad8a6493f305449d049c78c72323400b493d9aba39c241ed13d16c1118652b82ed1765117e00892e88267118409943e596c62d7c59883e5107904ce33d813308be1d7c6734679938e3cfc14a90ec88bf19e4099845f09d213acaff8f4b11db344c25a968c91d70d34b29885e8eb32abc5b344ab8eda20441eb44a1894212ac90346798cf223ac09983af0c761d643af823516fd23ae09983650cf11d663af82350cea23aa33cc759026602f411a80c110be18fc31d86bb0c820ebc186830f0616231447488bd04c623b433c85d5127923b64fc85e28eb3117c31f8133046a18ec35d88ed0cf62a84476863f026608d431d86bb0c820ebc187830b11d222f433e87592ab60d3c2f0893c8eb31d64099810728f21a6412f925e955f2adc1ad8c5c91e72d845b38529071523b633d813306764cd419e863f046a18ec35d94111e9e2f3418d88e9117a0b1c34c85e30eea52bc00c863f0c7619043ac8133075e51e420092fb0cfa58ec479475982660d8c099867b0eb223b412c96d711d123b633d95dc8993594c47644bfa37e47142058f88862b48642058fbe826719ec2649379097e036c0998759057218fc46882ab010a196447b8315063d132625f8133187612fc09982ab020e043c33e8677097e020c099875909920a8c1208ded04da00042ef84e9155e008457f4955a1c246fc8e2895523a12bfe25f813305460904000863f0c761d6426482c7063e2bfc42e44c9897e04cc30987591296132261dc10b055512fe32084be890b174c2ea84eb09d2216c26b84850b492fce646820a93c704b41054279858e278c34c4273800209cc13c8da291c336ac00044bf8cf612fa3f9c94f11d112fe25f87f311c2042c06181331d460b146f08d5d11864a2c5f94c35833233aa5f9c55517d646fc7c490e123a213ac24d898697d72c8c6f14b7f8c7e2732470c8e1026637847518941058e1fcc25f867d0cee18fc31d813315ff0eb42748c9907120c7a578c63f0c762732550c75f0dc5238625f87f3058e4deca6781330cfa19dc001863f0c760eb427488e11932010c4f1c3890639254631d863f13ed1fce4f187f3018612fc0998ea301d60b146f093792c76230c86d91b722a245bc7258f7f1b2637b43e289512259278e08587f2927b13a464c87371b01242eabf96da91c3023427484eb00c2) (ReplayFast.packedGroup 6 0x24b2310c3ff0802167c67a45a389ba10021e9c7411815019633d876708b601941e989f50af2160c16b8e09015a02a42d185dd887e5dca1e9c0650ece4b5c33b845b0cf60aa4099857905ae5c7423082b3a2e23fc421f917680cb19ec485876725ae19dc22d82a90c821d9409982c519363aec94e96cd151e15e42c189e100ca20f41e88f81225e3de48dd90dd00e60b2c04e82b280cb15bc64d849b09b20ffc94384010b4217142ee80651bba342c2d1800d0c4234fc1e983d50f0633922b9caf9187e149c623456f9efa15bc2b945a3848a47047c089bf0b452abe5578a2c92e313344b84af181e63e823b3c0030ece1d7c33d8af09f6b0fdc2714f9795520d545f04f918052138c7c1c1691f212b365668f12956b2ad4463476785423ad43b38a031185358604f8d608ecf04cc33d82a912163eecb66846509d237a47cb89f50ece03cc7c08f8b08123ed42268f828ecf13a46f487669f2f04cc0598eb51f2e283a198c21706613eee33d82a912163ad45ae4ebb8266199c1628ebb1d6a4a74230476782661d9c1508a0f9466283c51895f5066228a27dac0f31f0210ec7c24ebba2e244748bc90c50f1a173475d4fab9462286c51a82d114553cce0578f329f53073c9d04f97951e2dacab98b669f230394b2c4f7f8a5e26b27bed1c10b463e027bccf8100a644ba7b2c4bd0ab13d8e2f18cb2941b08641098a0c9ebf3ad46e34f5d9bba09a27adc0c5017e13227acc2271eaf231c063446188c22d727a9c077151d3cbe3458490955f2abc5094f198cb237aa789c31f28920c9a785c1470ad53bd67c080f320093b2e32c89029cfb003c2024e7b8a7e45da73ac01b1a89396e05c8cce9ca705441934e339e9638ca727c13308c9392e789900f051e3f5a1f4d7190039078e0f1820a803b00743b383e92af938f635d834e9c6737a41ff92870bba0d3a707c6631c1d38067008a909c1f039c1754e0196860d645bc4df9a67e1d726d8c4e50bb21b0a6a2c01903462622699c6bb06951a9ea12882c8d4300cc01e8f268b171a9c2c586a08f031e040024d2382a6351268ec989272d340e3269388837f21740df831898bf155468e84c2987358ecb5785f717b72c0c608839918c92efe6158b998bee30a25c7caf9188e0e646034997932e1012559d5a30d5205745dc4a95a67e1c624c0ce23130253d2545c9730b8d29fe61c8bc118ae58bc60849e393c640840db8fca93c706e40d99088861f0c3c1924997a5ba176234fc1f918bd023634f808c93031664494497b8c5a37e24afd645151d254e01484a18252278a1c5c38b130212b425046d7887e593a1c3c699070e0b1a343d25505af472c16b86d708724022166c2cd0d0d24ae76f82892a4523de144952083c7264c0f1484d845a55b2424c5cd224520663cb970a901b2a2c54a46318c62265a405c21b28e51cfe4af92650e7d1edea038644811b585c04646d7a3964012287c54b0f6d0f9632189cc84933264273408d8492023c046961f28f252ac03e831f0d320b1c1938387021e1dda124c08d2c3e51e4a55808f1a460924bab950d0b5a0adc2cc831f064e0c640218e0e84933bd40218327011b09241b29479011e02340ee875707ca533c71e43e5ac3e51e404783b111ee5d5c9c280431cb60c92046cd2304920234b0f94792956023c1f2822308ba3824287807d058e1a6431786452d32282c1c4838d1c6515162cb85c68a1f0dbc1b282c92d2e19142e385950b624c24a868fef09be0adc2bc8f2f19a24be411c8b5d009e1f143e88b6107a206b473a8503a27244ec21e8fe887cb348c124808d28f20f9403e82c70d3218bc32285c70a0649546ef8701089e282a281c59906de0d94a6783532c3e51e4047806f1fde39ec09a83250fc60e24a57820d1a66218470043e59a4609241b2808f2d2e19142ca93092882118a166c5fb1b623182124cd230c3a0d4c04684152c3e51e4a55808f00de0f943168e091c465d7c22e850307560d8494f8221280e533ca7a844f058e3d647ab85b10b323b1c34c87490e5a380c17f87e306ee393c5c7815710b6131401584eb2906126c287851504920b342a28b9914fe08b4bcc8b4b16721934a9845fda10643b48f891eb23ba223c424892a8a8b2a5c9e08b9a849342b45df85450bfa1b5c1249049222a443401a8e531255092693e82710f9a451c829824922951b5e144827d081242ba2fecbdb051209c489b454587ae4edc40c8bdb10160e6c0d9903a8a07023ca3c83e51c121174711808d082a25ea1f2c08d082a023c691810707ca0d849698f5908c61cc422c43e5811e348c30e808d082a51e403783750a8a250c2818fef0bfa117434c830b2bfe0f94343cdb116d117f61ba846309d613a468984b51e311516691808f011a041c30e841501d60b249168dc919a215147f782e90b5a16c476582388a8b0dd4281cf0b2d190b365bc8a9115b22dec5ba92bb16850236047947929560b340468f53021e587c73e807d058e0c9c18f97571c961dda046c08f059a529c691861d021e041ca3c808d0a063824711845d2c2613ac461849b22e2562c9db90c48a0752144598dc90af2116434387310776230a046c2cd00c2274c04642cd859a0d9436285fd28f23824227808f1c4618b4406961f1a463d5c28189530db21b7c50592a10dea3cba281ce09089e388c36b86dd0b7e)) (q (ReplayFast.packedGroup 6 0x50c2295c52b2187450cad38943218514ae8a18181058a11b467f82ad08460adc15c84eb1c5a33947738c2729d639842958c209c5b190c23194410cc6282c37a8e2d1c4648b27efcfdf0aed450e8a182a506e20d4c1b18c2d0482309cb19886d0fee303a0a4d4c1029252ba8a1c181054a0b142368cff1b960dc423180dd0c8618bc11988d109d226dc0ee842ba27a10ac22c84c3225b520c6ef48d18c8608cc15b82b904a60b7c89688d0a28308cc12a82df138544f678d87170e8144e688d9208a26f18bc1198643138544d619296a11a4544ce69189d6a25b348c856871713ad0dae152836b1bd9254e4a981d8a24f43248c6828f1ed5125624a902d064942160e28fca93bf07ec05395d70d31254e0a3814d11a91df6120800104660b7412982b912a510ae32182330636054c0a584bd096a244c76b80fd08b21a546ef842b0052098479641818302118c9bb90850efa0fcc76784ea8efb0b1c236818108c64ddc8428241000226dc08281dd08b2379437a8a0b09d50606163846d0186030405e800308c604140869377224e0fcc2d39085048226dc76789df000207e40c0968d04da099c00d832512f624a40c187910ef9060618d84b509d2135c0c0873707223b9a893c2c708da118c9bb810d020a000c05981dd06661fac19284a1118a42144bdc0b30fd626dcb46898908b225ec6f28d5d16890cce0ee8643021a0414001831b029612f425a88c501fa1a541fd85e304b6098c1998374a24b011c53d9734a10b0a947cfd2fb16b91fee3fd8f4908723d127bbd6c1276e27a47ce8f9f023e3dda813d0250e1642224e0c9c12d824edc7c74f0b89e62312710c0bf018a00a2187c63d0c86000c18786bb2109351606180c104820004001831b0b2613cc99488c52c82351425e8e2094f709040008f0a936f26dc6274909820a043453d8cea830302cc67581811211386670c9026a13f30b4613909f15e9448e5b694c916a5446e8fb959d1f414466ade8c20a187430c6135117a6ee036c61d510185120a54b5250ef81e63f9a871c2f31851436eb57963b2ae20bcc4dc4d91a6ee3d2c45d96ed05c51a5647d88930d29153e2a781d883a307ec0f981d0829f090400041498292053c6c850d987e609a244cc3f3113143361bd82e6a18f02a470450ab9aba336c21a500981aa272c8049028a02717d4336950f1ad13cfe3a5945e9dcf30b4601839915e925ae32596a88747404c77390ed2156439c79f8d71074625aa773cce320be3b9a861cc291a062eca559d63b2d5e24cc55996caa183313c132963900c611623becbb318521df461350bb9226116285cc4e9096a0fe426b487d8c9a21f2701c0871c0542ce88290c121b2047c8854cb7833a1d3c3aa8cb6922703844894e7592e65b4c272433380061d5c1208c4f00020ccc399865f0dea1164711801100322fcc1a08264866709040008643000623ec449906704d20ccc2a1854f1ce942c646d8b349dcf08eca9087c523ba44ccb648f8e91db313c4764ed78e620f9a6c1cee71b06584476b50af894221726f1ce5d1bc53a6674c8bf2a0273f64a909012a15b1bc407e90ad061e2d12856c4b506361a52766cecd064903f639780fc9f5b3eb450d4e19a3d2420425291da966b0fdc35e449189224bf470c95cc928f19343258b348397251c80d41c5839607141054fc584ce58e47e285df12d942a62e9896c9b5b0914a908dac9e4b0ebc3218f24a13f0b44601509387e653d4289508f8b76540c93e508b863622de45b8374a113481c90091ab023e4582843d1a505ee47ea842c8fb11b6178a833c0030c86224c38c49f18006190c38c873913e11a3e37a868e93c74c6481489e3081e4284830c1b32069417e1bf85bb0b6e4832804c43d087e2ea48eb4ffbac5214326a6cd4d04d13eee7fd8fbb2011414e6688ce3198249f42db81aca07b0a3c7d2503ba5be3fec1478ff69fab0c6c1ba8fd516c131be6378b070a4e319a816c68b260140a67ca91db081e47b2813ce6121d654848ed4fb19f6e3dec7ca8f61023e3ec27ffd2271ffd40968d4915d2406047c8fe50238a6e14d4574501f89ce0fdc2335009ae4643e27ffd205093e4832588c5350a6e2c427fdd1132e4243d27fcd1b105ee48927fbd2292412128c91141e983d247ba7d2d6ad1f3e127c7d24ff5887a10fc8eb4949a67225227f9cfc106493fbe90490350876487a7f4c5f7254d27064e090e69fbf17dc1164fbfaa0a3efa7ead5ef2d1a2e3cb2b4fcb801e5cda7e2c26719f20994b1c85df1f7e1684685800f0036581a7e0c31b0d260e2a7dfc26719f21a443994fbb895212748874fad946a0e645154f7d817203ea7bccfc9087641f24b5c37f12d524f619284c3127a2d123a0c7370e7a1d0464c46938d2653da5f9c62d08a22fca65acf0f052e3f9237fc6ff1969263613387330dee0904000826704ca33e439980190036263275dc28b052e4442688c40501a933d67d6921b23f210349064ce596ea2d545bd8cd715b1144e37c851298170f4441e49e195ae02e4516497d8af23b442ac403da3163dc42059190806700f40198f28925b0034105808b01c200a2485c00d0416029c0144767a74e2d8a1a5c0a712f9019600187670eca19ec31d863f139a18fc33d82a90c7601943b387650006116c33b92d711860ebc35d834b1c6634423c1c6cd0b66) (q (ReplayFast.packedGroup 6 0x4ce47bb8de5018a11649e4891299e7060467994e29fe7426c21d8fd29f3f400421e91a499e706043708f9f1fe6066c3ad81812cea16fc30a826f0baa15e4082829b10ee088c16292d30e321cec37a8de519e61284813c4f3064933ce38c86f50e7604140758003118a33cc027816702d24cfc273842f0936409c849caf50a4a3092813cb99252642cc8754ff383021b847cf82c503020a6c0cd92d30b7e1854b3a85a10baa0b94b7d8cfb0eb6119c2bc87190dea379422c809f274256f46108fc589b2511a7cfc1810536066c2df86e10c2a59d42ea8f779ce214aa46fc8df1c6d066e0c0819b1ebb171c3708306996314946584f3183e2135a477c3070b8d071615c88ef038935be082947e8337066ca7181808dbb1b742608b4908723c5a36ec8b3050e33420cdc46d03020a6c0cd86dd10ef21dc1d6863d0b7e0b1405e80c125e654340fc81fb033223142d296c52da6271236ec19b030211b4163846301ba35bc36e96752e26175422c8f2d9bbe520ca5b419b830235bc796819b0dbb1b7430690668337118c2368105018202f40c096752e26175422c8de51e7207e40cd85a49e5b060414d84630dc259d4b8985d50f0135be0c0846d0b7e1c5438b8f2d018202f4059826f020a1b842df9713119617542e98203048a1fac3bd85a5024e548426b8d6e9e5b33fc1b888ca8f035104163869918ce1e020e2c14d10b60712633d7672a251e06053845881031e04040418183024b4c633437b86f60b8a710c25300512bbe1798aee849309248324e1997462e6c2998ae698df2d144308ecc98cf060423692cd0e62501c1f98ea9128a0b149c2836d06c2099c97d8a9116f22dd41988b42924b3644627436786ce24925ecc0e7283e2ad25a6cc671f9659fc13593a117b12a065408b4c98cf0c9418c8021003633ec1358bd9a8821a625cccfa1276e3d22577caef05da2b924f8c96d13e12c2607e89f0960f0bcc1768bd89383248c59e493d927a319c2928b06927b147429b8b088ff72b9c05c8a328afb15e41c54343852a0a247a042499e6203cc7e741e986365d220c0c1e903023e7a0f4c1810549072e0e591de830307a412481810afa0d0c2bd80c307e6099c1348b5d1286449c1b2968d18563f2c24d93b7173243422bdc2230222036486c434383d215f4124818106860b147108e18868707a42be824903020d0c287821f04820004163862f162215ec7e283f306825a34134806303890d0e0f4857d0d3609241f9826704d20064163968d06863f2a3c4c789058515f60f48249030215f4075826f048200041b8836311320b141f9826d0af2160422e8c9b018630b402785a707e631bc24d84d9127a1b0c18d84b512e619142d889c11eee1fec8134c6f98423f2c7f948998446090400088988afb07a41208001049206041b1857d043e3884162862f0a1e2c441f985a704da380c0318067210915f60f483630492060463781e90492060416396fb06c6090400083f304da006400d857d06860c943f1858313110d0e25e83428afb006c00c96fb048200046108fcb064a56f43f1857d131138861638a7b2d1a31ba70cc3f31eb931be1f985a704da006c03180671bba087c53d8789285d2266a6088989623075c978877486870c6c79688b28677088cb0a41e9830207a426f9119162209241b2834306760c947e08c2086770b1c53d833a868707a41b286d9048200040c0876112e6137426f9119162209243e082c5056e0b7c50584951c423b9c19d8e19064a0e2c6378d7f0d22424a19dcfcb07e609aa0f4cb1104921f041ba834306820cecb4681e926ee0b1c53d80470b263d2c26b84e7226a02f423341e996220dd412e833b223209243e082b912a644d40f48c20a24b58ec61c8fff2075388692085a70e052c4612982490f820604588821f0af24f244a98e21058d254e16282df12a52c461b8825104a6090400082490f82060488c8b1109b2438c163893d02a6052c691837b014225a2871c2b70572348c5a24b11a2320dc412882530492139c61081e926ee0b1c7e08f4b064a5904093812109ae1cf49c2912483d30b148718b1103d2405c8c091ed21d63e543eb80f32b3a478288cc5790301438e16282b705be254c77350c3a312463c24f918a9d370b1c701808705723a6a738d4412eae119a224c44927c1098e5ae90e314ad0926124818104c63e7a4c6d4410192119a131c5830af21d6c31e82410002419c38c85e10dee1bd413184df06ca39c44a1898d19f23084ade81c30eea0b1a738c643156a119c23b82c52c292ad69bb8ddf2459098e2bc875b0e321bd483385e10b420dd41a0825f04c6250c55a82410002160c001968d0a56231c6914ab589ce344c98891188493060412482a500060d8c1208001058a1d6c2bc858320ce1c6412d86f70dea37947388b4509b22ad46914e7198423f041929125020a3512409c5a11ce2204a124c2490302430c15251418eb615e4295906707d60fdc7a550c3936e14ae163875b0af2160c38c8ed70dee1a64a8980a708b20444233424983021d6c1d880030c7a190c15282c704a6095415c914105be224c47d9133049106068a1818104660b14236852b0292430a8a1c18104660b14236852b0292450c15b8e2d213d451e6bf91349c5b0ae41628cff0466118ca208e2d06ea0cec89a452b83020b14236852b2d1e) (ReplayFast.packedGroup 6 0xa244264899ac7610ac61c828708ba15e4426c9151f4517f662792fb0af617f4b1d845d0af20ffc81484d920462f7a2bdc30b179a0e4223dc423061e044c0c1818102fe044c1f980c1054a090413780c3058a0d4c2a3836301aa0f34136801b08f611742bc8c9b0af60ddc1cfcf4301aa33d482f82390f8a1f2c3ed888710124b945ec80310da61c2cba0839f036e2b2c18d8593210e483c204921c8da747f490f8409242115ee4998bdb2d5e25ac92e86d32d261c2c5fa447b817a030c16283531ade10ac31689812155108e1878113000605fc0c083532ab6108c1ba8ec51b5611ec06a8ccf03662b2c42685830af60444b62908b01ae348a426c4e909d610ac4768da688f7000c76294c12ab6313c6c0847b0bfb257c6d5820f26c610ac65b85772cae0b345b5822d16d1108e18781130306108a23dc58308ba04441f995b4884705fc0c08547054a0d8c6678899058e13ac24d8f4301aa03ac231905f01ba3b1c18d8acb1de211a2089c00302fe0ec406d811306ea108c162810d2a1a0974785968c8847044c0bf842303020d4ca60833b0e8610ac06a84eb03360ae4b4b80db0006191461d91472881044e001817f0762036c08982c5017a030408682a5270a094c47390271189044e0bf969708460ec4001818106a6530419d876b0e8610ac4e580d509d213ac0cd84c509a2132c24d82b91f260a94b33806b04a2139432292db1a460c9427685fd037e044c23d884b0f9e08fc4dd90e68e874e7415b93d088572f6cb5789332d9617d44264333816635bc9b18419283615c2187c42b00061d0c0bf818106ea077479288d113be0b140868105061e160422e88ad19363514b46430f858a05fc46881dd08c613ac4bd8333061d277e06a94c1199e5d2c6d581b9059a5a42468c17f0c86000c7928477131a11243dc82c5215a277a215c74311a2060c21588d102fe0a941b18241058e0004086810512f616042bc845d0e32326c37b8d45215e0c924bdc17f058e041408680c1017a0904000800308c613a42758d6f10b60ccc4bd8bf288572344152817f058a33fc001863d0c86450423184e909d6037421548d18c8605fc1d880db054a11dc16288d113bf0cec275474382fe36444ef8e2d02fe18f4b698351989e04b6001863d0c860dd41d787430d760b1c06180bd018204340828dd7041638dc7a78351025a068c47d86f507fa33546744e2d9b22151a4efc547189e0b14aad800306ea3d3c4ef88fb022230ec11183f709d13646321817f0762036c6c882c5067630ec275944111a238b274dc5d50dc25c4a733c29b12c5342e0cd854697b33e9c7d984091f392cfe5238b3f17420bc451a4b4dabfe399a3fcc3070c8905fe0bf94e302fe1b843fc88ef02fd27c696995bd0d5e2be44dcc4d918dd264e01e90c31f4a12a420591949027477c8f2840b1f311fe6236817f053616fc1b886152cea17542bc836308ce1d6c00190010e323ddc37a8cfb1bba379499f8459064a027c69196408a8f26dc152417f8a8e11b40c092d302fe1fe434d881309be137436c899325a61a6c2bc90b30b02160c7b68c4f25f6169c23389b908a6342c0ea49b98b4e4c045478b61145a01dc7d24993830215e48598f6d189e4bec8118b609027204c0c0846d25a605fc3fc869b0af242cc7b68c4f1326143c05f92fb17522a3c51680771ed610e47b749938af2422cade92fb16c1204e0c0846d25a605fc3fc869b1eda313c2a3881309b20dd42bc8da9189e000c97d963b06165684af78e671a4611346ee88b290274b4c1ba857909ce422caff95bd1fa9151e0c0846d25a605fc3fc869b1eda119c22a85810af2160c2a384df09ba419c7a885a10e762dbc0c0869b1eda313c97d869b16c20f44861454782fe060423692d30ff21a6c7b68467189e264c22685470b0215e4969837520ce0fdc4099787203d264e0bf818108da4b4c3fc869b1eda18f4b6984670c8615e48598581189e000c1a9837519d2419c37a83f725f62da44c98b950a4a2b9a4c9d0130d562d8a3fcc17f08da1fe40c04953abe2299a456c63d0c860ebc35d89f08ff34b4c1a98363054a0dc412089b71eda4f1c981813d24ba52443fc87ab27ea298a0cdd37703350716b7a80e301ce10020bfc46d02fe087c45686c10762000c1f985a708ce4ddca2080e7058a0adc932890517b235fc03583eb064a07144a946c193720d9436048ad843e0d8c1528253115a000c2d3846726ee0b1474d417f88da05fc1b883650d820fcc2d3846726ee0adc26f8b4c8d831d84233898d0af248fc38c86f5156905fe0c0846d02fe26e41d892d300060fcc2d3846726ee510433180e7058a0ae415b9265120a451c6bf83250b0615e42c084f304160dd427381a30d82264c8049125171d26e696980030c8618f43ad8467131a4ddc33183750f721bc4674417f88da06041a98363054a094c456824107624b4c001846726ee198c07382c505720adc2c185790b0242bc8718325026a4024b578bdb171e24cc3a885f524ba2fd44dc869d00ee05fa456c2550762000c321863d0eb6224c83384670a7e22b43318c98a1b30b14aa68698a1675bac8d0419b9b223d2c2ca958c8047045c011418183021b840cd88ee99e70eb4225963a8337066c0c085bf0eb633cc2a686e12dbe0f9c30a85d51eee40040618466a003000c10f854d0eb6)))) (q (q (ReplayFast.packedGroup 6 0x33ec47e41818002091471f8da31c863ae44c2408b80fa000c045417f810a5d5c0bf810b03fa1174163807d1ca237546e484d91dd65d2cb3f417f8446018422e810b020e2804163414980c213ac274808909a2132c096c04312da130a08fc43b1b75044e26984e881171c5438b8c990bb2347a039c18100e6022c2df811f02260fcc322865502925c4c3158568823f05fc09682230302022c2df8e6700e61d6c089845d0af20f9cbab852b058a030c05e80c110ee041464d81490b7e399c45286e10c2a174c30e88df023d05261228cdd081638a208fc61d04de0f9c38290af064a164c4c981490666047a0a4d1952df23dd2096c08b025a1b840d3412d811616fc0bf955b08c6037408986e10c2a59d427485d308b2135c89682c682273a6c045c07302fe06047b6808b0dbe366c089822308ba13742d183ff113e006400d80d9001a0fcc49d86f52d6e068a089c18100e6366c04586df0db23db40bf8149058a030c05e80c1021a066c0018da9259a2ea41b58c4f25f639d408983f32c7604b4aba83051259044e7b6846308a6366c4b686f5022505260bf80730302022c36f92cd1b5205247b6846301ba1134a1888b306a6156466c84db038a0dc4559414982fe33fc039818101161b647b68463089a114c17c412dac76068466c81139bc642ca045c07303023db40bf811308ba15e47a5808b058a030c05e80c1054a4bec6d492d313f60dd42bd963b1dae04b2045c18100e63db40bf811308ba088c67f94c10676044404580d707e624ec34c411380e606047b6817f06a613a42698149058a030c08681050336000c6d4846308a60fe44628113060a10ac1d583671bde313c2aa92fb17d642ca182c3ad1869044e162819b280e044c1a8414980e606047b684e909a20c140bf83531eda36a400184eb02920c5427484cb128a118c21580dd089a0fe4261944b1a450c5627484cb1b9215544a2844d191e10aa182c17f19fe01cc0c08f6d0c7a501c6c884632da6113417cc96d1165044e1628d0a80e701cc7ae80730dc201cc0bf85bf1cce044c0d3875b05f21cecadb42f980e6060430e836302fe16fc7338113034e117464d875b020a043443b80c101860b14b3a86150ba617542e2826f0e0a000c4b690af064a164c27988c52c82013c24d82f9023f0c1418a90d521e243cc08f90e6862b0c5421c90fb08163d1218acfb1081643fa182d0bf13d2102c85e42f9860a0ccc17c908910250be61ea85bd062a10e417c9144866716ec11c87cb110e596c4ae91a7235e10e48d6430593ba56444f4955522c6102c8ad41a782fe04140bf80c1017a16fc30a80030909044eb3a97570b7e18542ea852b0b7e18542e9967519fe25b416394c10baa118c06e84591e72377a039c17f02263aa4089817f01d606040d382c501860304086810500e60fcc2d3830508ba326c1b884dd07fe03547a18cf3066636ac2bc84df17be2dbc1e8853722363fda199c45d07fe0f343b082c9270a543439e873909be15e439f849128ee33d4565838b07210c160d3807307e605fc06182c50166044c0c0846326ee0dc49b18dab2b9e084c298935f10d620d4ae5844317be106476793631b56084cae7853126be21ac44b92fb060a40a466c85fc860b4bec9b195cf06a658ec6ae855506ca257c26d8b471d9a04d4013407382fe069c06182c5022603ac0c0833309be0c140398f43073e36ac5ef83d10a6e15e489c439fa0c64e12039c305022605fc0d3833309be1174321875701860b140c0819b124a36ac5ef92fb0af20f4429b85a320ce457487a8fa12276417c4af804f0b8a01cc17cc2cb05f10cce0d3817f01860b142319377060a4d8c6d5853104260e7c0ee8332873f069c162818108c64ddc182936302fe030c6d582130a62190c08980b306a6249497d857110d620d4ae5844517be136c4af936316d22cc45b187550c9a51a420795e4860b0dc408941a7858e18bc001811302fe06041b88ec5073e069c111845d067604441f985a71b56036406b95b50586035466781b303722b2c18d8d232e922f7c98885571fee324496f41a7822605fc0018ec52b4e0dc4a6082c70c5e0e7c23d895f03024d8cae7857710d6225c6d583652ab60d4c1f985a70c8a118c76785b11dca4bec2fe82bd034e035466796c503661b6456596030636348c5a397492622135a0d3c44d06ee069c18246ff968e580a182c35320a63fbc4f18cd10f8a04d418d934f19c61f443f693fd2c4e3fe41828d71225517f6b1d912288f705fc0018ec5022606043a1836506e20d4c3228463288248fc6bf80d5064a24ccb65963b026a01ec736439f82fe000c762811306ca0dc4163862f298233fc1a9864303ba23c489b8a0b12da1bdc37a8ddf073e088c22e833b19c214aa1cfc1dd08c6037422c923f1f6a0fdc4c692fb168a257c9b18135168e3974b01411382264b4c1cf846302fe4b3439882c5270a041406080bd280e0fcc397800304420eac1b6836104ce13ac2748f83118a348c54480c300060fcc133846309d23e0c27580c1017a55d448444239f0613a21cfc17f02264b4c4a2439191822d841438bd8861f066c6f6411380060c3c0bf818106a6044c21180b3058a030c1f980bd018211ec1ba8dd70bfa03547a188990dfe0c2c1bb83cd1e86041406080c301660e4485587391ade11642bc839f050e) (q (ReplayFast.packedGroup 6 0x8d611a89ae902708cc56047c1898623ca3c0c4df12d106760ce8ad08eff22046074777846227223b5c08513fd0abe1e082ae8e8754cc6df4347846a0d1a3a0c701123d1cfe055890e8d83000c47d46b9876a5db41d94695ab3a3e52331caf1204118ce7a48f4d09523d0230dc8f503ad17f68e791c28b633eec81d903d1ffd167e3a98fde8af7085c50643498eb614fc1a4406da46648e403681d68ad71b344c244c9a8ca097439e84c88ad30904000856a8a571cbc3a04513964e1494657417ba04605ea285c5310a2e2c8226acfa525bd133e35d88e4890b0ae471044838ea219aa23dc25520cd0f4e29d8cb0870f0e1c1e98b048893170c1ee854e87f316844cd850a8293028c17389d9018d008e0a4836706ca060c00180730b860fe436f86d90fe2004c224858d0caa19141f985a7085618bc4b98319000237ec66e8e2f1ad6368c70b83c3013a008a224c36500e6170c192933f230e3d421fcc14906ca0dc40c1800300e6170c34d83b107f21d5c22487f100260c9442e92351dad0fe632283f30b4e2404b94890486ff48fc91690c082930dfc30e837f060e171c03985c30fe20044b3a83d925160a6c2368e710a921d6c0a4437f80e6170c1bf83918c8a18bc94582c6870f149429d8c5886ff0dfc1ba818300e6170c94587f12bde004434c86c108d90dfe1bf838700e50dfe1bf836300e6170c3f88011001e4a2c0c180032d0e09b42cf83f3072205243ad846c87a7148c57e43918482000438a871712da1ccc4eb8c990d850dfe039837f070f585c152437f84a60954039846d25160dfc00180730b860ec4163862f05720b7c32285af0eb644ca1bfd39500e50daeab88c62862b0b7413241bf84a623520c1c7ef00e504f676b865480e701cc00b829f0119005e0398017011904262c0876a820718cc22c408ba3c247b420491da810f004cac940178116169c0818003002e1d1439c873106c601cc14c8315064a021c08482c728de030c52c81be82130b140c1821b1c05021e3318109027a119c162821b010d0c5604580730532000c3a28739028e04f49de8315058e02fc0e181c90eed0c56001807306ce060c0c9974b08ba2a7a0c1c07327be11b410f90d8827b198c084846705722102087d05f06fe43e42d990f682135434ab34103802e1d14039810f1a82000c041810906d6040c192410f80e60b1c00b836306ce022c2d3813d064a060c0428083021e041c47382bd2875060e163955108da119c33181830af227c209ec2c72aa2000c1b3813d0106043c08396430722060c25e88b2827b554423684670cc6060c27a401787f20d8c039836705320c5404585a70f8204f4192801708da160c2bc93c9287e0c62081c0b3020504f6039813d0532022c3e083f906c60d9c18a801683c7133c26681e2802f041c087810b01065d5c0428325058e18bc58c8bdd002e118c6e492550b02130c1e98eeb09ca0e248574017858e1e0422c8389002d04f61fc836d06c601cc1b3829901160d4c6a093df08da39c423385790b0616043e085a707e601bc192807d0d320b1c1c383890e8e139436184d9099a135409e94b71d3227c2081c103118a1fac25043f9863601cc1b6836306ce0a6418a808b0906020cbab8003008609bc085810f020e0b1c1ff862f16323b1c2bc974b08f6126c691896919b609141fc8d3f081234e2241c31b00e60db41b3829904de0c54021808900b6276c02793df08da119c2c1844708b218b41ff84351bba065c0a8874709ce091430d84c50fbe1f143b784832dd20f445f64483adf60fbc714447b82aa59fc03e84f288570eb465c8a0a83a30b9417482c503a1100e6638318827b4c0c4a98bed0d3a1d2c09e43ff9e660b1a1b5c0bd1ac90c560398ed500e6022c18a806107e6100c22e807300c20fcc20187c10b4e02341b8836b09a6132c1b1808509d60ffc26180610216043c2268e030aaa067c9d4873b1d7d0ffe039808d06e213ac24d87c106da0a64bab826f06a60c6c0a88d23097a02f466d82c718ce18bc58c8ebf048a0fe42158e8b08723a1a1fccee71b5904f6981813d278e2974356815b2b350c5603980612d8e4f7c046829901160fcc23684671ce255d420285810b061154268831487cf067c289439f85720dea1c8d11f1a450dae1f98d1e862b0b1c03e8db50d3105fe63585f718d9022e04581dd00e60d9c0bf41a79bca0b1a0bfc17f034e0c54039417f8116069c039808d053205fa17ccee11b0e38420d3c08b00e6023414c84eb09d2069c35e800305f1069e03984e909a6132c26884eb011a022c14c9757010a1c14231844d07ee0dac39a824502362a9c00188fb034e1dfc01c843b1b063a1a1b5c10b0c7a3afc0018b19058d0c164e386f72a25022e045906308d904b6a818238811704b4039808d05320c143ad93df00c25b1c0458e71029104b6039808d06e204b20a4ce1b0e31022e31e8643011504b6046829927be000c27584e902921af447d86b90906059426b95790052080c0964149a7be01840a496c700f90d9e1b8808c86a316dc70943158af2023414c875b16110c16039875b011a0a642338579060a5b1c6a0805b08b24ce46f24305a92e1e0217cc2f91d8223ea17cc07308c6042c087810708b202340418085053218f46468781058e1bdc15e839311ba21020d3c6430b260c6c34a41a38006) (ReplayFast.packedGroup 6 0x377c05785051e561be42d882611a46138c4f484d724722e3a0a9c4eb09d2052c0a984b50a560e341ba923f1e624fba1c6cf1911d90df625e8a9f1b96138c2a887d906ca1be4280837f0cbd078e3f780730c8219f433b863b0c7e02ac23282c70cce043c18d813503c61b141b7837106ca1b641be8151028e48cc91c84e3071a3ccc22c84cb16c203a44608fbb09aa338c11b840f0f8e1dc42ff85cd0a050e3691f837f12e2135a1beca0b055a01cc31f864106a6000c11387d508560adcba486fb071a33e41e990b116ce1bfc54741e388ca1fbc03982c7055a18fc31d86770cfa190400184eb09d2126c0a8814b02a612d4295891303c60df41b093ef141e07c426b90b91baa0fdc7318cb307a6339485986631fde33444c384c086fb0ab411383751b721f520f1c14b02a6244c18d8547054902ae16386670fde160c969857908b6495405583711416137c26e902d03c61b7447e41e389ba1b1408780e903c649049788b110e06071433f812d81aa3d0c67a812d16c21c2c1db41e38d8a3f2c2d18b6120460eda074c8cf16e102ae96982c7000603a413792fb06ea1aec0f180aa81d34b4c163800306fa0dd435d80e903c7051c0a68f19162103a61ba8329058e0c6c00180ab2bfe255c5a684e71ec6126cb1d80d5074502ae1a081e30296054c78c80ab131203a410541e39e963f2c27380e903c6344a1bec2c70636000c1b182a506fa051c0a6848516210df61528f4b058e4954969866700060df47e584e701d214ac0f184f31ff6055401586370d4a3b9c49e88d10d291a9606a8933255e2e3c03b84d48c6f199c087800306ee32cc2e286371eda3d0c66781ad0d4a03cc6488a5a8d4b2d247bd82f71f6d18de0d6950b20a50df615282c7021e000c24d814b02a6136424280a7057a00a4027825b0b5e19fc1be80d5199e3db47a18cf519c608dc3e588870d4a1c2c369843b0cc618da1bec1ad1166334482988f70f8e1dc41be8f9b203a03ccb604547890a151c75947678ece2d0236fc6df1b8642ba3eacb6715ae3c045b647499f3e10fc21c900283070cd40998182866b0cd437083350e92556c099893900e634942e985d52bd11d2619a813326aa01ca285cfc509cd11de73c82cb1d5e1f52208d28b00e50e462e18072866b04cc03985c3054a000c1b183710b5a0e4431e83350e2a1c5c89e8984866b24e4152836306e20db41c8813300e60d4c07e8335136e4a2caad95e8866b4c74ad3863d0e0a0c9417f85c30b5a0a9412083cf04de04cc12a84772c7e419c16282b90e9248aca6080912d72118c9ca8411133e126c35783e3066a2402208c2c92b4e0f3c137813301d6118c9ca899f09360f8c4dd833505ea1fa43f2879f0f8e08dc7f1910b222600d4823433590f2142c84985f5045a10442bb88250fea0cd45f749bb84de26ec4ff91ef21d655548f449ff826621e428585f5212526ee8f890ed2aaa47aa1c8c13300e6170c1c84939844604cc039928b2e3e4e54b0a82c7002218bc16196ab003f1bdc00f45139272136474a40df81be00a2285c50b0a2521e643c8b1f137527ee26c8400884704cc2118462938f18742cb824d0b7e59cc2a288f112d90b364e382cd16b927c615e82c6931f169c78944058bb21012260c4c11e3d18de89c90f4835b3fbcadc81ac8a13044486388b283ff1164056850903fd02ae05581ff0c6e263a4f4c0d5184127964ac8ad9161e17dc586417f97125ad40bf49e39c9249ea4a6c94d0555277e6a3926e8d2b47848f6869521d5226644c8c508a13142421a49dd8006224c7a849db8a56135a4ecc1c51569040e15e80af02050bae1f582eb1c1e5aca4e4c1331391272e6d5853126c5271e13789c693935a3c08849c7859a2efa4e1c8c52ab51f8e10584a10fc526ee2928cac935f2314088487f90fe0854530488396b22cbc1788a2a90ff264c55b48498af6540221bce6f086e33e21a1c3432ba51e363c690c90b6e4632410c82110fe1f7c3e287c70ede1dc44249193253644a243fc87f21a120868c2912125362084441837d231921fe86590a710fe0df2424c60106fa21224cdc2512881264e10c8c0c931b140c21c843f1fd52616399896a930315446e08db7099637624bdd18b2a42433a218c4310a191276254849d233d233e0878fbb09aa00c4467823a8e531ca47a3496b93ae1b0c4f24969a06a3c7c1478fe292bb0d1426749538aba15842b18c88928b14ec388493b85da2f02260c43b0981203e3e7880e925b1ccc136491f8e961c3246fcddb11be2ba21e9c3d316462ca42918b1c921f1ccc474490984ce58e496e8c9e90a7214c78949059be609242578662870b06141c240a785861dd40538e269203468486791a3233641942d9961a91fb22cc66882891fdd2346468918091e713942f186f891bf14c45ce48d191a23e5246ed19b0946468a468c0f3202d0b765638fa881d30b7407448cf8f8e1dc42c388c19ffe3fda456c63d1385227e7878f4508763d0244ccebb1f7a0a347a44879963e2c92301c5b70c0521de7bc9078876f3eec26a8ff72eaa47dc1db921887cb18f438b83e48e7f08cc39f456b850215aa0d1cddd03450f4e29883d28fc702ac3f145ad826616b23dbc1330f6d19761b288ce862b21e432e41158eaa0452031c0630629197e32f8b349017030c405484d86c6023221bc0ad086d))) (q (ReplayFast.packedGroup 6 0x11b400d867b00e613fc927924b26ea1d6c009854900460d84050401b80360204051846d08ca19f433b83670006023cb63829900ba0184274865f0fe5031e32080728147020400d9617109a000c03984650cfa19dc31d863f06ce5c5ca2084e90146067c64c40a3811e0a6404380030636010ca2683ff1226018422c40a1952a0c92040c01b2c2e2134039867d0cee02042c180872d8e35043a381c3032a3952040c01b2c2e01cc22d93df1c1218fc31d86770cfa190433380808117132c35e4081a7be021c2bc858306ce4b4c4268003058e02041bb82b710c24bc404589d7033e3264285408b811e15e4b8b944d0636010c2c980611f96126c04581ad0b9617344c6913e811709bc050810f035a33440e582390f8a1f1c3f687710c02022c3a48ff52a864052050c10f035a334411c87c70ee217fc30080a1070e5a52050c2390f9e08a419986970e161b4c1e187c3083a1084619408190ba1a64595832480c72d5456c8a2f11c62dea017c02f0101006e03180b30142000c162928b064a01cc08786410cfa19dc31d863f13ae16bc00d826f06c60dc41b682a5061e1ccc34880c708ca372c274849b1c8e13140748459096204c4a7b948303e6244c0ea837700560f4cad380a31732309c2b8886b106a1114a9083d721fe062488840a399ea3d0c1e680a30da5031e0508063064a006c1b1928b00e619f433b89d7000618ec31f85af054a1ccc34882c5061e095412d836d0c82116c2c18579193625dc4dc81d502523f04494812c81471e6c439401b80c6028494580730cfa19dc4eb80030c7618fc2d78641064a0b14095968d124a1ccc348801b08ca326c96994c70b06031c0ea8fbf0d263f040518431025b15cc61f8c21185e106c369401b86fe4ddc6f28265003624a2095c063251601cc31f863b0cee19f432080a1064a0b1400192fb02a6119409681d106ca0cf409541d18142018c9458073025a19f433b89d7000618ec31f85af058a4bec0a98465216207443c5837483a30c9422a844d0bb20fec34884e3134e31bc10581c7044d054e03986770cfa000c31d863f064a160c2bc845b25a6054c1b295ef067e33a468b840109ce132c2be8b6082a7031c7e08b6081d348b422c81fb03e608046bc8cee818f137c1ba40ab874e2f92031c0a101d218fc31d86770cfa000c055806306c60dc406384e9193218ec4eb819f04aa23a2063c0a1018e018c026836301d219f433b80ab0006160c31d8325058e054c3be801b033e26c2031c0a101d219f433b863b0c7e031c05581d100060e8c1c6840308ca282c1b2864108560764113806288570dfc28096ef156a27c44844403814203a433b838d06ca02ac33e863b0c7e031c0e886410b0615e422d84df08060764459842b16c228b48118904885744040d64403ae3a10da031c365064a0b1c03186de874719dc33e85e113ae23a21c6c0ab014203a433e86770c7618fc06381d1216d0d064f08cce83a3000c1b6836106de4fbc969923f09d613a40f9846508b2326449b8ab51b8a10d2055c0a101d218fc31d86770cfa190400182a5068202ac0e881d90d3e15e4a63812b06ca282c0cfc2c7064a275c1c4840282570dd41c68ce90d763d3c74040ab8142031c1a080e9054a18fc31d86770cfa190400183a301560d9436c863f0cee19f43208003009a4bec2158465044e1f0434588e9117a42c47da845507f6317c095819f139d10ae33b867d08b6137c26e8b610afa1a2c68088bd0036168a055c63f0c760a941ba86bb0cfa19dc674804d2bde10ac27584e70b0657fc0b582c701560c3468b8775121510ae31d86770cfa19042618bbd117a1c0c26594831902116c200c63b0c82130c5de84d9117a1c0c200850700190e8e1a980030a2a15e4a6385590aaa12c4113849b071a1b141b286d91416136c95088f30a020f8c22a90af2b4e48ac97d8a2d16ba58ec5b18a8f00ee227c344928929b62d2c3898b50871b0dd42748ce906fb197c37c4341825a03a2063c0a101d25c7c00986770cfa000c0a980c686333edc02b8f1e82a7275c0a9890e84c314ec5b64153858e0c944eb968d07120c62063c0a101d20a9497d812d0c7e461c0ec971f0026003c9ca86770cfa1904163832513ae0ab40a983652bde031c3ea415386ea370c18c412d8c7e19dc33e800306de4b4c4eb84e908ca42c447440e98006008c039839108da0d841b787692e3e4e548c3813d064a004c26c8df907e625aa063c6770cfa4b4c22d8375067e27ec68b40ab864a5a341868eca81430d4c0018135063602ac02382c5251601cc320867d0cee18ec31f80e908ca0df41308793018e164c0968cdb014214341b68f0506c20f4c0a991491f560d045ba8b432c4e2a421a0cfb1205201dc8128a97151a2a4c20786ad109109860238151028e29ec05f8f90825b119402387931eb2031c6ee859303f2080466d850d08b2134c4cb40e981564a2c03986770cfa1904333810f008e000c2c192d30af2116c1308151028e29ec05f81c300520a9497d8341001a1b1436c84dd117a125433f812d01d10d060a8908a84c34b4c2c180470636031c6ee8f57158e027c66d80a10f0226fc1b1834125f658ec06a8b5c83c7135464888c081570c6c00187ef00e6190433e86770c7618fc16380ab08ca0df40f1826f25f6054c1b783650db2282c91f837f1d46) (q (ReplayFast.packedGroup 6 0x4232141d055031e42342e1971f230e0044851906901e6567484a8ba904eb10f484d418f850617340298031047a1f143e8824f0f8e1dc43e687850b6e103c95a807f0c9209d43a8818e89a7113464d44978c5a13ec98592a90042125c4b785990e2e19f4a7a44c18632488c206921486fb0df464c449d8b7e59d430a90a907e5071eb638d4100b601740e3449591e213a216ec4bd05b9123e22487ea834f377c0d34347a4f60d1c6f4448590b6276a20fd1651ec2102c8ae422f845e107a238d17722ea10e48b8446588ca17f48e9446588ca473425191be88cb473c24f91bc88c712f4b3f445f950228a2224c7ef086e02cc153838c886f10dc0998001048202843f782f900c910de21b800104820ebc1d583252496367403244378c16184c692414f80fa3afc0a782f886071bb4181942888575b1c02f82f8883b021cb6384eb2c82017402d821f1305106e28b8523173910160c182aa84131a0c10444038c3a02347c541cb82ba083c29081cb02761eb2200c5250f690ffeaf7837487fb182c15543fb81d6231402796c087cf1a0c08c879d110e596c0a086a30e9605cc3d743d7896a4c021e1c61d264e01921dcc5bb00620a2c11d42718b9a185c3e387710f8a1f442de8271081e5504a0e92608747010c2c9438d80e60c7a1c2cc4f06cf0b140cd433f80aa102cb96433d853a0232199c5b7051e364c2068974864b01f4047431789f6377a14cc29901190c1664c840484fb02841dd425b80063b120c9c01704f902264e98088802f00a43208317060a096c17580170006030c0c9974b295e0f9454f4317811a0c16014864108da00a410d80c313910bae014827d0436030c03e89c884b7096c9ca427d80521904236425ba5161122103c5131e9601920ecc5c1264d05361ec83db0b2a39f209ec2eb245901b67aa840f227500a62a6802900da4c74320846680db053401485830eb6153422d800303b207540fd80c511ea190c09e806c829b18b491b85830a9a075c1a48de481ef430c24e88dc80db419c1fd8458805309f400185830a9a4f240a68151040e00a491c861b0c7a190c07b806d00d603f478340f780c2276c273406d8a9a160c001861b0eb601b427383fd20cd00a62c1854d2792081c0a8814d04fa096c00180bf14f600a406180030c82119c273885501ee3e0c17cc2a3011909f612d85830eb6153407e814d29421c6483388b50dee1754306808d00da3d6c566406d800601b212dc7ef018d08e667f8182841b048467542078eb6153425a8948806f00dc0188f1083eb09bc0468de083a3060c6f882a48397061c238419f9c9e118a0cac15d28b106260ae96be82f3085c2f8817882974b4c54f4113a5a60dbc27584b509d202340c482210296000c469811303b60ee439784d702d22312089c18909d6052c00188d3011a0884088929f189e044c00184eb04420eac46384231a450626099804b00e50606b0b8072823f0eac1d788c2814f085c0bb87a710da4d7c9ec8755174101f60468085014e18443f8807c8127000c65c8acc80fb44c4046829d026601f42319441014e18443068083010a0a7c137823303021d141d69515133e5d14409862f0586169c39a8d630126419c26d83e70aa5024e049824501d6069418f82a70176047a0c0c233011a029c308860d03021cf44d481330ca90606046808501060a74053860d0c2204cc03e846304660624a40856703010626119899f015e18e48288c671bbe00a447886fb062e123a0c0c5a71025054e2dd85bd238504c64568d730b8d041e35a89aa81ef34d418385bf2e2623e49d740a7811a0a74099807d08c6042c0418085288204cc69a83070b7e5c4cb3a86450baa267c18282c680fb04cc22e8dc902620c1c2df86450eb65c4c2e9954b0216023414f829d014e139c6f480f703fa080c26b94f92e960c74b3f807c81ef04cc18385bf0c8a232c37b8acc814f04cc22e8dc902620c1c2df86450eb6029c09986450e761c62053c4d9026611746e48131060e16fc322875b011a041c72b8d3502160a7c96b8223053a020c04285e500de232c37286f50dee0b1c30d8775014e0ab475f8d3302ae0bfc07b81810ac2054c53f8b030a4a315a0c0cbb3184a307c60190932c5d054e07b86ab2ac22bdc6028c37176a0e941c287510c9a200207bcc311772302462480f715f504c622e808d02661834308876122623724096c62f20ce191205dc0372abe02ea095c8a1123d046e0999608821f16fc4e240a38af2393c6e440a180360eac031867b0045018e00d8063251602cc0008241075e0eac06387eb021e0dd404686c525f602846cd81808143091405181510141043e03180b32516006c3f58073048a1dec66087c70ee21f143e887db0cce046c6628001048209bc1b882a527be51344fc804f00c2372c273845b098a326c0878cbd1041043e000812b0b9a043c300412b85f20002087c0010b9a102473c8e0480c7006c1d683b100c65c7c081c0110d31028600083ad07620eac23089fd2c7609ec13e8d0880c7043c23280c700360284101873b040e07d40fe83b100fa0b1c03180af02060834a3e84e3099636da087c0c7003602842bc806281470ec41d58c0b08c1018e0008241075a07d40fe83ab00fa0b1c0eb845f055a33cc97d89fd00c5028600d800104820eb41d882a527be1a6200dc01b0cf6) (ReplayFast.packedGroup 6 0x169c2e3808d2bee3c4a053c0930eb6088c04182c52c2a06042bc807d011a11ec17c40938106035c04182df02120b14aad94c10126029c15c94070c86036c1d8862f046630ec0b4877712da02bc79b84eb064e42e469140af8c8601cc3f783d9216e12cc26d809113b1024e31796ab00e6020c15b898f064e024c16281090106036c0ed961505720adc31796ab015e0ab4119889d04ba097c691961929d607d4b1d817b20523392084c07d0106585c08482df0505042604180db05d20a64049808c814f029c04140d7a882067a053c3b10c5e060c15582a10b7e1dda049c08305720ec41198327063e049442082ab054235442df825504a2024c2ad40838c5e02bc04180a72d5601cc4be40a7810618bc2e38109010618bc16280d72d560234aad812f029e0ac405782c5010604bc06b862f2d5604240a7817d011a53040e6839303ea529c5b68b69064e0c4c3a6813516622a3c56b8b410c9a083c0ad81fd16ce15742bb853329fe029c4348b69166219341d48b4116da1d3431796ab07e6099c99b9029081e01b4905832d2a4d07f60e686c503ea023467f94c1294e137c111845d09ba33842488b61122e0e1c1db417d811a53040e6839303ea529c193830b026a2db40be8b69151e2d045b3874d121905f60468cff2982529c111845d19c214242b78942829f503ca5388c3029e1174343414f9e5a0b5a084c0830c5e0b1406b96ab011a556c67f94c1025e529c05782ad2a260b0c00880190696088c2e381f52c76053c0be808301ae18bc1618019058a0234aad8cff0696088c15680af025e5304b5595130022171ca5381f52c76053c0848a03189e0994b098d4c829f07d404686c5039a14440a783c7189e081406a8790829f555c78984db0b42344467240d7825e18bc119831f029e0c4c04282ab0b7e23fc06b414f858a18bc11982c30eea00640a7955b05560a842df84cf10a5053e18f807d05f2053c1a28852825f020c31783910c89021611982bd1589020e162862f025e190ca038083010a08e403987ef0fe2004416186f71ea20ffa06bd6f10555021616280832ab604bca0380af04660c7c19387ef024a021437b82bd06160c4ca4b8f5111f61d6c06b800f01b2164c2d294b70556377c0be40d79a4613aa042c3270fde0b14041812f280e190c31795130586006406b955b1dae03f461d8459010a0a841a78ead294205f646182d6810b313c47288528107190c057862f046601f40469617010a020c03982832aae0c9c18f8d23057a2574429412f825e08cc792412f858a04bc0fe820319fe06040a7412f825e12f425d8073064d05a62958494825f190c3178233025e14ac47884e6825f15e49ca807312da02bc31782330aa6138c27583e500fa271c47f82a109125544647817c815f064c05780db0762086c11982c52d6e0ae4046884109e604ba057c62f02d202bc322839113e65ada0b4c62f1df60b142cd40af858a086c31780af0af22c42057c38507b601f4162821b0c5e13ac2718169064a092c01080d7015e01cc58881cd2a76169c0cf898108b1092e119838511ea0234162821b0c5e2104161824b024a5d1a1c2c62f0022010c40582c282d3086c00c80d902d21e22192c2c5043618bc2a88b10850701cc17c42758c521992098c92f055101fe5358bc705da2dda031c44d0145001e13a908d00fe42940038409212a018c0399069081e3cd420a82a32dca426c21d84391fa6546c851400780fe42940318275211a412c01f85bd085208ec3e387710f9a205c3e2876f199a04c484a85cb000e0a0c26283ed088e119c051810b214610fc7e942839a325392003c42904ea4234825803f0b7a08ec3e3877100fe4294098909529ca1b143e68817199a126c3e2876f1e6a001ca74413184ea4234825807f214a018c03981311e6a0aac14183852dca3fca098c275211a412c01f85bd20d210a411d87cd102e333403f806300e6105415196e50fae426c1c5843b2a363f4a03fc3251e6a16fc031827500e642346cc88a500fe102c84a8ead0baa0a8430a9667026101fe1928f3500c609d4039906900fe03ac079846d08ce3f4c96b82c526ee58c203fc275211a10a482583251e6a16fc01f85bd04761f343c280631b32498403f9055009e01542eb8979212a5a6c2ad44879126156a214d04b20d20a1c14484d487a71134a1e427587a609d427d832526aa17041ec84bb2146018c6cc906908da067ca60955b2bda2724a20822113960cd415043d384ea13ec2e087f1002a4d541ec832500c636642eb861509761b54851846d033e5304aad95ed085226a41e94429890e10a2283c0eb08d9140e26f861c84eb13ec2e087f100224d547e983d900c648d426f90a30c2a0fcc1a48e2304e913ee27d96171e6913ee83484fb25163f4a27dc5c30a0613ec84d4503a14a03cca8390952b3a412a182c67b0549018e82580630cf64292031c3051e6a17940314305ac2e423409983cf0a0642540309391060a5b1c7e94305800619f41824503a096423419290a50cce41a427fc03f0b6e0a2411e93eb2ac50c166cc843f0876428c84d8d0d0c5a11340a2830480c7429433383330506425403185c32a0e4a2c84d8fd309f710f48c390a280c701bc099908d2dca426c21d8fd3070a018c15544d59e6a4294192c325053f0a7c1934283a0aa0a0c7e9818f2516))))) (q (q (q (ReplayFast.packedGroup 6 0x385c34281170d4612b4b8d8e38822f1b140aa80d31c6a12cc0008093041a387412083af07560dd4a1082a481a700046d180931c7e09dc1228d6b007608f43e6879f0f8a210c0aa8683094e555448892750e0a13b429381a519da38e2049cda3048a35ac2dd803b041a387400085e504e637fc4cc8cdd0f8a1f2c3e88843110e034c70b94f91c6a1a0c08c84a72aaa082423e94e70e960f9c04984f081a7368c1228d6b04e626643e588870f9a1e7c3e288430fda1f44000820d1c3a37fc66e80530bca16ec01d8cbf022e1a143c382811c6a129caaa81e91222537493a820929ce1d2c0c683e7041e0a0c0698e68850300041068e1d1bfe33740298da3048a35ac13989990f8a05542e085bb00760eb41d884b307c20f7c694800f119253847178e292a260f046cb8dfa84e70554a79844a848b1fbc0aa420d82aa0d4c1068e3f048a083471f8e4302aa0d4c9258d6b0d8a00046d182730b7626643e287cb0fda221c1048e3529f2379c70b42458002090408f94f3054108362f2835300020904151820c82ab000415382a9065638741408155048a00e4153800105520cac70e82810bca09046d1823d0f8e1dc417c82a90656387412282a70b6a17940008d9b19ba15ac029952b031d0aa61a782a9065701cc09980a085530a9c2f2800104820be415385e5000209041d883ab0552019467f869a854f09141d683b1054e0d3c6a9843b1dc2544c16342a7854e0d3c1958245075a0ec416395130cf6546476d42a7854e19ec1c6434f8166123a043c043097a021a195c07d19fd0836a99811e82ab00042e68245054e1dec3f5803f047a11243e28d591a5a1f44195820c810f021c0aa434b8bae1a9a19ac6cd052e359a196c0f3143d0c96442833e86230efc02a840b09550b7e74680631d110b6e02a85cf04f639e215ec2bd036e06d480c42bda0c247b214cc11913bd08e634292c8832308e414c82ef1482064451b4299949a064453e4239960e0bb4179823885074c5445595a8849f06dc0d99036849712ec840423996762eac117d56d10da228c3a995c50d5a3bbca3a42198ea219c20afc365078d008e0af80230b7e08641ee83268433057c31e85bf04320b14117801722e252147f8846d1bbe10fc73d422f8eee086ea2084668433057c2df82c70432005c10d85a10bae22ea10dc5bf0c2a1d5c83382dd064d0866175863d0e0a16fc0019171218a00fc10c8d410542175c30a85af0d8a19fc847917a8433387431e85bf0c3a18644e3875708e23bdc40a415f810601f431e85bf00060b1c945807304320a842eb861511e2057c4d442198b7e258cb399757002e020c03e80eb0c7a000c163928b00e645c48628f671c3a16f408792610bae4472106c7d30012093a102c6672a31080e08581c683fb5904091c123041a33ea0f4c3c5045d04f6073813c83b70384952419983320c420e8c99310fd020e0998082838307242248982830f01f44d0417b92e234020abc26f15dd04de11987b8810b2f3c155401b90d24acc43a83a90f7a0b6c0ab9402802f021400b801b176604bc0618c2515ea02cc22e8401183d021600d801704462ab40998c29128604bc05980c315ea083c1a48c2d0e9a52b460183ad1aba5d240d08919010a25340f48334802f006c097801b026605ec616801715ea04dc60181851852309c3aa80b32ce204d42088326826f04dc00d81618266020c6ae4137984a04dc60186ef003604cc4a1817b185a005c57a8187184e146c61487551766077409780b302c213e49398c1f083204d44cf8327021607441b88d3a826f006c099894302f630b400b8af5184a061c613851b18521d54556812f016649cc09a8137064e2f941b88331185505ee0bd8c030e0a006c5568133184e085c61487551286053c0978af5016614cc9af886b0f6220d42228443079e10640e08c250aaa061c37484f7037a505c2378135098630820e0c3ad1aba5d244308c8f010a156425c8183064d05ee00d8aad0266309c10b8c290eaa053c09781c115e904be099812e829f04cc061812f81060b1a084c13307e5006e23096fb14ae2ecc0bd80cf185618fc320863b0cf630b40848af5025e006c22d8c251242307a097c74b184e58cc329886d00de1fdc15284e9048223843bf410982f630acb7d8641185a1d2c0848c250036309c0a7963317ca04bc43686ad114622043674109adf61904616846102f630ac5d98a570dd2148c0848c1f08b6309c10c89ad025f05ec61596fb0c8230b434e8c2102a2028419341098a461ba42af8651277220ec41f88970212247c0978be4826f0d8c09b417da8ae4e8c601417badf61184309800312961d7caed401badf611840bd8c2b0e96295c00d817d03030854556401b94ae5bec230817b18561d2c1b18be5155a08540c08af5017252b460183ad00350606ba8813502a22c54610417d94ae05f40598181180652b457a975102a210dc53d841d054106061628d5c82fb1d9492082c70c7e18ec33d8af5055a0a8c471845b18061d04380873282f71d94001894b0c260dc4a9d92a105564f7c2158698829f1184615812f184e13ac230836314ae08640a8813718061bac7bf412f8d3a30840a895e682130e9c3a586ad0e55035e3a8874d18fd02be10782111425029e42887668127496c9d84083810618bc0498223014e0b1415b96150302) (ReplayFast.packedGroup 6 0x3ada225c5d500fa19ecba2846d067f1374b8940ad83b602a65d4844d015202b419f819e83b7373476996171d6e158c2b081db1e1216fc33d86051bee01642e783f510461f3c30b8e4483b73b4cb0b8eb70bca10246e8881f0ede20c44088ccd03b63ba421d973b1ab60b1470a41dbac2e3adc0ed8f03087e356c08580a10855076eb0b8eb70936157c2b0855d014615e41f0844f18e231cc4e88ef903b6129427580070086041a224ced3088b10747224437adca37da1f7c5630ac2015420583ee885f0a1c11d442989663be220ec03f0ac615841438055081608ec2e483ee880b4e141ef826681d3344c07444018eae4ddc15d94410eee273207ec3e501fa52821f6c07d026616fc94580730542175c4bc97130b5a06fa191c67b00fa16fc31694f508ce11b4227875b27be043c71186f504ed092e125832285130a241d4845708ce19641f643ff8e72123495543edab4a581424943e797be19cc16480da867720f43098bec85c71d34a564161a5ae13aa06dc2e307ce3aa45db816101b61d84099833b272a0e4403986e281b7036c39e808305cd058617183e71d522edc0b0834381064dda0b0c2e307ce3aa45db81610677020c403416185c60f9c754814f15f22ac417183e71d5204cc6218c41042e57044348859188e30bc62087b305a230fc0b08c0685c72ac4171929f18020cec9698bd08677085c59b835b0266167c5e942e38d8a2ac40998bb718861d4461085f506760b8c5f495a924ba229c120888d2eae191c24142e381b609441b195df2eae0b8c03e8d50867713ac5588c2116c201ec099861d08ba0234051833b1ee602cc9df891506850f9e622929f17a90ef66c480552be50cfe2c1833e82e3442c0da9044824705c40b983bc8003000409143e18002125a1bec00106f90f7e000840487b7000424343d3800212720c1c001030502060008080821f000408740e9800203a21dbc001138d0ec600087e2875f000445643ad800242121d5c001227905ee000817a87530004797439f800234721c8c00115150e3600084a0870f0004318438580023c6a1bdc0011d7d0d3e0008c98867f00044df4321800218d2187c00115a90b6e000842e855300044b942a7800225b2152c00110b90a26000895a850700044a742818002232a13bc001102909ce00087d88497000434642458002159a106c00109c9082e000820a840700045b941fd8b7e175400086150df225920f4c0751559003600081c31d42072400641138186529c046811313d9071e4ca8b6c837f00044b241a38e6e15920c6c00103f90086008802082f3181c7eb402180420e7a0acc1bf1205055619780ec8237515c43688a30c9a21c443485330aba1d441ac92bb0d5a056cae295a9299a493408d81790b9a17bc37386808293113431040f584de023497d407f84de01fc1798a3c818f109418a869a814b102cb61409389b6024a037c12f08d90106316845d2ebe326c61d403380663ca4b0b907900de0104840843f08723f2483e810b1bca068cba8846c8083000403780410e0a00cc794961720f21c5438b80070c86029440a88cb138e410436086c504de00fc33f8e8e814b00cc79496170082031c836800721061b3482e829320f2029476a907b0b9610243019040814b000400180331e52585c02080c707ca420c190972f0c7a190c38b871500de41e482e896d19d232643468db10d8641ec2ef84091ce2005a04dd2a9089e14fc0cf406f8c8201060198f292c2e41e482e806f210210fc21c8fc920fa0104162862d014a3794269848d021605242398cbb2ea241ec841846d08124fc400b406fa08200cc794961700de026c43b809d8c5a11ca04dc00100663ca403e81c680df00cc794908300de199c1f9951b20ba0a240198f292c2e41e443b83d320f6001c204815480df420c0198f292c2e41e482e84ff20f601bc031887680df00cc7948001040500ce01985c307b2092c019928b058e170c03794bf0cce18bc8208fc9087a41f4239950721060ccc83d406f813601bc840409b8c8200cc945812f0b860f642a4846c80df1904019928b025e3f2421e907d08da0d240d34033a0ba00cc14390408067000483c905d20821f7c3e287db031a0b1482b8033026601cca53806f20fa22bc16482cb002e413c207840b210641ec2df85d512f226ca037d05d1936134c9bb907b0816005a019c001058a415c82e90410fbe1f343c287c50fa21dbc3ed85bd045201bc01981e920f6102c02a82db2a5e5b0482780f101ea026c83e8c9b2a3a12342238d89210616fc33d89790ab5026e3ed83bf1aea35dc21c809d0c4e22bc840876d01360b24a8c8159286e005c1a98eb483d30b1482b905d09a641f445782cb209e0c3caf385da831b417483c90410fbe1f343c28fc9058e21dc079833f24aa113483d4155800241e4a9088770936128c24b907e823f532438888b1026a1ffc4de411b875221f208bc25306f5034e08d846c8127132c0318579039a52846db400181a6024c0aa80010482585c05082a0815f02bc52e8a8481a70554b0b811681270ec404983ab031a1a6c0f4800301a605542e1867b0c765c7c00884bb1bea10d405089f7023e49e469741e9a51605520c6c08d022f05549458cfe81a74e540aa40939c86368c1228d6b0076055400085bb012638fc13b823d0f96221c0698e3529f2)) (q (ReplayFast.packedGroup 6 0x1c6c1c88c4109b6150c6524149800610ec21f867b0b7e39cc76e94f506463b5c1ed8d050baa07cc7644059829219ec02c862901f318ac0df830680b300fc040808b029219ec0ba832b00b21754b8980f90cf61754b89855f0ac215740f084db194a05ec4a941e18cf6158c2af855d192e320c0bdc45303f903e696b817a80b300fc04581490cf634dc1958d3d01f24b5c02c817b8ac2137c26e8c3c80b316fc2b185610c3a185413785c50bae348402c83f502f6208a07ccd3d0cf61794698872703c207ac38f85610aba08cc1028ca718e219ac205889119961e5403e80f914ed081633d85bf0abe157426d8205159e185465785d706b22ffa119c5e50e4e07840f5871f0aba31a464e840b0cd6332c448807d0f2a03e453842058b7e19ec24084db1a2628243db846c829300fc1958d311a6e02046aa8293029218b43178d431a4e5cec419817b8f9e1f7c68d4149803200fc0458d37065634c46aa8081052605ec0a48d1b0d9a4c1c3e588870c8a1c142c5417b8d9a076c69e85951a3654841f8840f0d06332c6b18d4882eb08cc11881751a4e0b2c6904149807e34dc6aa832b1a62020414980190d9a076c69e808b0c7e18ec33b867d000627340bd8d4f087205246a1417b8abe15842ae8579014632bc0bd8ca883b710244238dd08293158c2268149033e1364642417b869e0df428086f909fa1784074408b8656020400c803f011605ec69b8e5f03b602e46d9812f050a063c3e487e7040a0bf20edc019007e02040458db3003200fc040808b1cbe34dc0bd8e7f050a063c163812f0f9618bc3fe880907420e6c382869d06ee11cc1ae832903b63a94a7b831e83b7126c00c84a71af615e454f846d0ebe11d20bdc03f003202040458d3709363aac256849f1af63a9409385350a6e10f474f817b00e6397c6d9818f0f9620241d08e7e834f1f3c6d9818f8b760a149f1408b8952069c6a784a909463bb40458127093610ec76e862d03b63b240bd807304e639cc0c781f3089e341421983a3029e4f7a0bdc6770cfa05ea139c43b1dba076c76480731ce607cc68283a3029e11b20f9c29101e60c941f741db899605220d3c4a30936069c6a4857907c2350c1e881db1a4e5cec419882f0fc2207445782cb1a421f5c69e8dd107de355419e8cca83b7157c2b0855d0466020c31781da834f128c24d89ef07a210ec0d38e0d07c2382a0d3c003010607cc76c81a72aa215e4280827308d907ce041862f0abe15842ae857903b711b40698c7318e218fc33e84fd069d02b620485a9250a3742040c081007e02b400c418f8936128c0458eed024e16040bd40ad8ac6157c2ae8d2b1b4a02b471d843d087e38c4712862d2c2e541c2e1939507ba337c715849b1ada223c0da87c50f9a1dbc4318d890a7a39043828472815b48d471280ad2a3219ec72086670f8e1dc42dd80a11c3e1b3414685870bfe0f442f440ada46a33047124081825e00fe00c82c5015a37f46d2803f0216337c01888730f8a1dbc40d973b1c62134c715928b07de389201fc0ad1b4a00641628dfd01024a2c01f846d1c4a390466085bf0f8a206cb9d8e311bca05161a494f4815b02041628561015a4a2c039846d08ce4b4c9bb869b2c9602140a282a10bae0cfa0a2c46d1a820bac26e88ee815b0204162855d021602b41ef81452516067c0399377294e4d8a0a2c10b015a0f7c0618081058a02cc2b1855f03c21c7c22e928b00e6484c5be8adb1aba0d245ab94ad170502b604082c50ac6157c2ae935500e6529c0568c330aba0b1404080ad033e0d241f68544815b4d5403994a726ee11741f69362811712a42578d8e81030b1400c867b010237f4720803fa5163694712803f10e61f143b7881b2e7638c42698e2b08123742040c2c50102067c9bb928b0cfa19ec33b80b303c21c7c2b0855d0c7e18ec320808b1aba02b460e8cab295a2c6c9f88c4a815b04cc001834f0a560df437c85e11ac202b400b8145018a1214245850521750516b658cbb01a902b66b0813327de4fc40f881f319f64e8426b832108b1022e099855f0aba29e45eb82ed18a658f45c940818032158c2af856108b619040408c8709ba1bf2040c6410c7e116c64d867d0cf619dc00182c50166158c0f0871f0ac23574045808116263064a568c8a810304cc67d8ddd25a619ec26c84dd015a3504b20814501020aaa0a2d0b7064d02b6945867b0266131c0408064811702fc2a081972ea210c44c883f907ae049c2b4808a803300646ad82c51c2a373400c8d5b1c8a4a2c75b80ad1a1e16f4143841d0fbe3b4c3e284d310365cec77440198032373205ac19f028a15fc187401983b63ba431680ad1a1e08a400c8e15010637546ef8ed3031e3adc1e080b52b3a3c2433d8473069211b20c7c1db1dd2006470a8dd51da602b468785bd0889006604a822903b63ba40568d0f07823adc21f85bd1e0610a477c8311089202b468796e5175211346fb801925ee063c7844311877e076c77480ad1a1e00b4252811908960c4402984371da510a625883e08783076c77480ad1a1e00b43f793952a0e001c24d8ed307820154214844bae6204643b941db8abe10ec75b87ef272a001c24d8dcd087a3c0cb8d8ef902023a5a056c45703b6112c78480ad1dd2585c75b8dcd007e0b1470a973b1c8a203c41944579ab602b477496170876) (q (ReplayFast.packedGroup 6 0x1fbc7e68d930f9a1e7c9ca849b061e115400481a5000a05cca1880a12015002605d80992c2e05343f7939520663f8478e90311f9a364c3e58887051e16cc24d90150e1606dc2c58d9f0d8a1b34004900b014203ac099818312b25b0205dc7ef2c2e48ac0a68099087a0a44a839097036a4e5424d96170fde0264a838faf2206425c8cb82390b6e03cc6cf800b01750a46a83921c847309bc1478297221e41140b8872921be48fc95b83290472435a0a6c29126e9026626584b30299014602880990c0d08ae1159434861f144c0cf42918b821754927839d001e136ca6f416782ce09c60b189c283db16fc155418f830a063c4028382821b0e9c1d28be080c707b4031923520dd018e82d903f0b7a04347e380631e4e03cc148843b014a41cc0549070821b018c1e7903f061e41dc086866700ca416c15584ff058a18fc4929070821b40fc0318f27061e41dc147840f0b7a000c82d82ab04e24134162831501d6043408283fb014a0e342039070862b11b496b8262861f19ec0f685152c9e11b41f683b683db07b47e39075061e40fc0f68fc720b60c5483b8edf0f8a1dbc83a971f002210f41909072862b416c0f68fc720ea018c2df867b06465c7c9ca8011002a10f4839862d1c12163421a844f08a2153cb97810f0dea16842eb8277062a0a843ad89ca864707b47e3830f20e90c860318f272a0e3824b129070861f10fc83741eda51641bc83a80631e4e416c21c907309a6326c3169071088e102c187907708e60b14b9781ec861f018c793905b0d4216d46c488230f9e10bc81f4063ac2e41bc187907706420234085905b04de3f1c21f843b20ea41cc0319071081240fc49595210d8a126cb2784ea8643023c190830f2c2e11b483780850dae3f1a190d61720de000c187863f0c764f7c04780851f8e10fc21d907520e619f433b8e092dde116c0b4820c862f00849d24311a5ae005a187d61720de01f4001867b08da593c191843920e505ee0bd952c82770d84b9740ad827614b405643078bca57820ffc6e10e3507ee0fd81fe85230a1c148903e85bf19ec16f835305560d4c16f813300de017c04442df80060d4c33d8951011a0d4c16f830700ca170c001863b25160f7434f8e3c860f0d4c16f8307189e33c40a88a7b09ce278c92084ea860f0d4c16f825d04be000c18382b91d422bfc47443078cb2000c1738201294a23a216fc35325de230a165d54716cd04fe09f81be85534b5c275876308e909f60419384844b17dc36282f30cce09bc30e82a9044a01d403c8aac844b199c075846d0ed2089413e42a9811a3dca02ec05b00ba0eb2149c13303ba0a4c32d85c6852709cc0cf428584e601f49aa955b026654d4b2685c10e621cf40c182a911ca598c398873d05521914b8f82a1033e1004007968684e71744139827582660fb4b0c4273844611742e8807d0266585413a4253870e10b43b0819e846714bc5c942058dc6073435b8e6e83e74e7c368403f807e350201dc03b03e507f687790d283e726643e6879f0f8a210caaa87dd0a4e49d20f6d377002d07ae49d8b6a83c3160c113412385460aac02f892c80330064091401b8032006a0edc01910cd074e00c92f4839f00641bc41c1803253320d3c01928c1063e00c81ec82f700643bc417580321ef20a4c23511d502061298080828b0174a2640b5832e16aa056c7552baa59ea048c133000618fc31d875f0cf602844e6403f807e5132045c1270ad24e82040d44d055501be33d813301420a8a031c44d00c202d202cc541032e087c0e9403f80ba016c0e04039839e12f40c64019807e00e42e194d500b25c7c9ca80111c4612ec25980190266530404894f48033006401f80810072016403185c329aa18b4a83971f272a12cc04580f30022388c25d94b71c12113c00a87ef0ac21574037846d0c8219f453b8a6913b60d3c50b92770df201ec7d580a107f9022e02b8cfc80df116c0a2406382ea170ca6a8ccb2a0e34f402a862d0ac61584b8f87ef0022345468d8e09111e113c3e2876f29d20fd46aa85c50cf6043c23940598072006401f87ef272a126c02c8d151a36223c3e2884308f212cc6a44059807200649ca849b0fde01646c28dbd111e1f14421847909663b6202cc039003202049ca971f0b86535421e805900ae33f425b8d0480b310f42e187ef272a126c02c84b3230e3bb202cc0970ac6157c23c884b108a1e843e78831084e162402c8d5f050e4f8a02cc035111e36ba01cc32b0116020400c805900de052401c843b00c63b8c73582930d9a02b475e97391db2163c2078cf70fae0a8c20a4063831e052402c8019011610ec21f803900de0cac0bd80631d2602b416f8e8482f739dc056817a80c7063c00c808b00b205242dc806f00c610a477984790d06212c42187a1112a00d435194ed1b29018e0c780190116052404082930d9a076c031973908523b0a0c7c14900b2020400c843b087e01bc195803f1dfa39cc76e82930d9a076c7648dd5058d05ee0318e648293006404080590656397c0378eb1011600fc2b1855f1cfe05ec7558db3058e063c1f887c50b221a0c40d8ea5062e3a7c04b842680df0164195808b010200fc00c867b0292397c73f817b1d5615e4037417b8abe157438581b9034e219429e41498102022c02c832b0cf6157c2b0855d02920f4c2bc86d50db6) (ReplayFast.packedGroup 6 0x3e348e48153050e02920bbc4a914a629cc511810f14e9006609a8043001e00540088d231d4205d40b381a91e0a05940d782c9015e012c015801914b629245098a1f14c60d5451682f50fca1f1c11b81770a6e043c87a808114cd05de1e88a56803304d4021800f002a00446918ea102ea059c0d48f05035e02bc02580470032310c6148ab916022fc403b818503690066007804302ce06a478286c500220054691804b00560bcc00c8aa506ba2fa45f280770379006617981350086003c00a80111a463a840ba816703523c140b281af015e012c023802b036206cc30880191562308457c807702b606140bb81db0f4a034407787b1185e06ec2008b8e80333c140b281af03620bcc0d9810d0c22183478280af036e2ab457a818503f200640dac1b503b603bc78b401981e203cc00c41f99e0a3b9c0e9c08113b906de17986c5036e01dc079835f0ffa1f2c11b8fdd1fb653844ea81fc836f179417986c5036e0d7c0dec7fd0f9608dca8c8632836f056c0bb87a9105257820dac15b02ee1e943d8818503b603bc0de84a91e4506ce057971904c6193c56b944100ee06145af80d103b506c617980af0556098c32783e715ae01dc0ad818504fe076c16580ef09ba071466741af9e0a02bc0d78c03180e293c5f08aa902b601dc0bb87a910520aac6018aa900ee0c1a0d7cf9716a506a60b38175001e00540088d230086012c0d48035055506a60d48161043605920d4c26b247e09942d081a927ae3c4a0d4c61d04c6230c2b74167808605d40c1804b00ca3ad4007801500223a8469180470c7e059c0d483c3242606bc00b8c4f068106be12f88e9048e52920d4c67b02ea00544a84167808605d40c1804b00ca3ad400781672e3209ac91f85df1542230c0d2c56f16b9060e33d82aa82eb011c09780a082df16fc1e140c78402031a0b6cc7d14de0bc45e5416787d2484a0b2c69b05560a842eb826c82c709f4136414d826610440974143a5a604742364141a47e37ac627413182662da44a38b5f11864cdc0cf84dd0cd22cc2091c167078d0486099807300a1047608094a6821f1d344a2410186da0884099808d25a610444e440d38c9a0bbc1e44089845a58ca043c6cd2b5d017625e805c8103022402887170e2a0c9c043812301020a8a043c31f0e2a0c9c31e864103260144001871704ee0f4c08788ff0626118c16e8087058e354434c408980a2034c2df808903d9034e31e80d281130be412b808881a7014400187170e2a33a4b6b88d90b5e0964098409b8cda1e5c7be40518e2a1c5c02980232d46000c31e864307ca01441c240538b7e0a4c02940518e7a1aec13e81231185008e02880030c8618f4011854902d20e12011c0510046000c1f286430c7a0eac27340518c825462011c7170e2a09dc2df839d00a206fcb39867506e6008a028c7170e2a034c04d85bf00a1026e321864101a6000c05191870af211b408080830e7a026c22988db09d2561c2b7816503f2546c3b5808c82030a9c23680d309d613a452f8543097613442b789a52e7e0dea069c00307ca1c542bc81bf0526034a07cc2e10e7a08c412e834d03e203e201ac0352e2503e60b189ae8177175cb0c4099846207c4100806702420a744d78067024219ec2eb8d25012e05b41a28336812f13742364053837e014613b839c807739c44e54035adfa187200fc5c10fe2005401a88d90cf6007c07c96aa803f17043f88015006a23641ec867b00224d5447d85d71ce204bc34c801f08d900d62e083d90cf61fc400a85a12d3e1ac42d38245050a137c0694033a01a402c808803b1fad002e20d8233172d00262948b9d0a6a2e1a002d28b246a00142e187f100221fbcb0b922b272a126c0a680990012002c01980350b765d043858cc3113655543e783971e1a0a3c7e84035800e093c08c81430f3a1f2ca628035020208fc2768e2323b100d6791828f207100ce3f7814d2c2e001404c800900164e5424d8033023200d480d91f11f3206d42db828f1b3d00d624d814d007609bcb2b8e83247d002e01a800b1fb210f4a8390e8806b3f9c21e95072211002e915800b1f8610f4a8390428017330c2d98fe5087a541c8834009878a170c3f8801124564e5424d831900123f8c87590472226444401a81190d0616cc3cc88430fba11f427684c51c460fac88290b5012e10841154009a4560f8c00480331cc247bc8f681191332555434185bb0f8a1f2ca738843110e1f7423e82090dd252ec3659365109d00260048007245240dc08c8350801348ac1f185bb001604640048e130f3a40d43e58d9280171a0c9158fcf21420e5c147896107e21f2c3e495550d961b1c03188090fce1c14005839b06ee0b1c31794bf0586199c832824905920bea005d5550e0e1c147e783970f921f9c3e288430fb636342dd81b103560e6417b906b00a2002c08e805320b20ad497586230592074c4da82d51fd9014ea5f86670d5e092417e40519f9e16ec341847f08fa13b42628e2307d642647f680531191002634183c5023249d401a81a902820af40d78d4b12d205bc6c987c51086536c3ee847d09da52ec7118857205601440ba4005a72a126c2e187f12c2e05343f78099001248948859223063242742d98d930f9a1e7c8f4902f0366384c002800b02e611a48e680eb0141002604c80bb1fc2585c78e814d2062)))) (q (q (ReplayFast.packedGroup 6 0xaea53813316d20234041819b189e0f8c0998a8f16622504326808b16ce1d54ab595e510d20b3441c977901ba00ec1e3802b03e201a4053403b8106066c1f1808b16ce1d54547956b10d220e4bbc808d1662085c68180dd2d6e313c0998453007621b442888270c9a579416685e7128203ac3b383f7028a01cc5b093950ab2104c1e8806d00e211dc8ae408b951e11740458e331681029e09489ae811704cc756845d128e59e408980778ec21d0a039c64d07c601cc5b68a8f16822d9cb3c9633022621b426d80a680e71174a68403f996a0a341458f20801b084405c82e2801700fc0c98009807e1454039800b0012087c05a81970116040c29a8a35153202fc1b5808d05be39645bd83d100ee3e040eb800d2ea102fe54c8a35032e087c72c8b7b011e0f4405f41038116002c5b0408b816a00fc00580090a2a022a05fc0771ed5022e04592d6816b002c05a8b8d0a3a2e5a05ac5350a462e12005c0bf25a600fc05f8515016a002a05fc0bf0a5e2d9c05f8523007e2d940a89750817f01cc0818b6d09be044c54c8a3509b22dec5c892d706a60654b0587ab170622a422d80be820700fc28a800b032e16ac5b6408b843a065c466800d03a901ce0a7803f808e237c01f968500e614ec56b4073808e237c01f968516d900fe01f804720462b7429d8b8c807f011c46f8073143600fc56b8ad909be2a0c03b808a817f1c3c5d04073808e237c9698261008f011c05f8b67008e01cc05f8de30a6e040c5c340bf80e614941a492d316c901ce0238ae300e62b7428e834915c101ce0238ae3150602fc0898ad9020e04cc26c807315ca279422e8adf0ea2332456d410795b22a0c50d8d7d15ae136456f808b83160854089808b2bd62b9422d8ada817f011c26f8ae281171d44333821500ee256493440478a62011c72e407386a65a8c56b40478c822a0c10b86f515ca011c56c95c100e61d5c029808b0dc6040456b408b842e2b94ae0807312361cf4359814480e72b940898959045a0d4cb978ad6808f15b4236403f89b22b7a006c151001a4efc039809109cd0036061803f0392070c0018855041602fc023800d096a049c045831b020e137496988b7060a1042083c4eb012205d2006c00d018600fc0e481c300062154105804709ba4b4c0838375028e29ec182891308cd041e18d8a7b2bfd00360a88003017e011c275800d020d05d6001891308d500be02a802e801f003c264416b8ea23fa20b3c72d0345045e007811682cb16cc19a4049809213020a9c0610845011602283188297007cacf41458c860eba02ec67b00b71b5436d83908087010ca26805f011a028417c867b0b7e061c02e93df028a052c18f805b0db61834096405b8b7e023433d805b0c5e395c1ce82c30762174c1c482810b0a13ac70384e8829700fc16341378cfa1cca089c0d517364b4c5b540d581aa2b9c0898ba3026e0b445ad4137829604dc54b8b3d02262e8c3a780d50ada386451987fb019e355c169414b829604045b5414b826e052c51994a716d5052e59e8113174603545738923019e2e7c95f8eb503d504de9eb8b6a82272dac09b8a33022619045cf80d515ce4f5c4e0411381aa2b9c0898b8b0a5a2d6c0c28641173e084c2ba886b0f6204dc3fd9417152d04dea038b6a82272d6c3208b9f16d6501c51980d515ce248c2988b3d123a21a4b97885906c2040c5ca9399276a10645c0837f2881040e37a85430eb903560c98ba316d64bbc1a9811314660d8454b8b4f02b624d45bc40c7864e012caab40af881a17b2049c2151571012e0ba80148057341c1844015802a16fc021802b03060a84b7f85d703a616fc32a8979037d00ae00880150086012c023816f005619ec1db402b803259cc2df86410c7a3d4416389630dee39c416140198cf6151200ac00f002a004469180470096010c00980930056010c6f0804b0026003c00a80111d42348c023801905562dc456c8537015e28bc05c8ffd018e052c6e340c79e0a2d72057c047025d024e7b68ba9116615e43848da101262a7a04bd0c91e76103c86840199bc23d9c8629179047a1f14a42876f17523824b1291728027011c0978175001e00540088ea11a46010c09a81670026503c04b80191c6607140cd81f7288205ac1fb82ad294a04dc321961924260aa405783e7018e0daa04bc0470086003c00880151a4605d40b380131d42012c04b40c796a62b5c29c8b7e814b138c27380998ec227aa04bd40f0d3207dc04c85950d7e097c33080970bc50266b0c8099014a4b5c78284ea814b098c86d80d481335b5c47d4097adfe258c4ce8f05018d006602381028027059c0ba800f002a00447508043002606a4782816502a600640e2969b09ba089c23580e728820fdc91f82ab0c220264105873f037d0066023800f008605d40b381a91e0a0594bb78019012e0294a8c923a814b011c025804302ea003c0b381a91e0a0594bb78019012e3bd400a80111a46029425492bc814b308421f8a04812f003c021817502ce06a47828165008e5dbc00c801500223a840578d23009604d404b8515035e02945668f50814b029478292af02ee46ca0d7c515038a3c14265846514b5025e007816703523c14023804302ea0594bb7801914ae012c04b846d0af212fa04bc0970389054e007804302ea059c0d48f0528ba0592052d1c321ca) (q (ReplayFast.packedGroup 6 0xac484f40019d52008c016825b2b4e00f409980a1055601049b195cf0aee21a443587ff106a042413480d90001013e4c580b0809b197402a804c800300b405082ab00020104028800701063aa400b83cd04b61b14011813304d2099c02782b11396269420c8cf50882110c1df83d507a202540fa8f4329b6181cb1d830316a501463988ce72c7101060508068800308c4016825b03e2556c03388c500020e3418e403d807a00fe05080ae807b00fc09986e103ba06fc01688a5016a01cc49880230326569c02080c90bca001c0418ead00a22d7401e89cb26c6107ca7f82cf166100f6005803c8083077409982310082175c2df83da80831d5c0ee802d19a602840419343080900fe050826f005a00740ee813301761d5c13e820480770a4ca9d403382665b646144023805a016c050803b004600cc099858100a625e4b37403b805a00c4019c0a1026600cc139861d084a00ec0df85450dee3c4a01dc13300661874016845d0142021c3b0827310f609344bc8122806700ec01f806300b65a1422e802d026601b477f8077008200ca03bc5f50bf2044a036c03f00c60284b42845d005a13742bc84df00ee029426f81331c9a01b4057c00301f901b626f84dd0b4e01b439b849103c501de22e80a100ed00fe050805b08ba00ec01f4023803e008a031d68500c6005c003805b005a010427a406380b6088c016961480b7028402d9685005a018c05b81f516ba00ac05740b781864a2c02d802d02de030426f955680c7030c945805b2d0a00b409980b702de58642a2876109ba137c13b868f00c502de02d968503ea02dc1b3802b002d02de02d81f525165a1401681a500b607d4b42845d016e230c0348130816f016c0fa800b026601cc06080bd2d0a090c061928b020a088c016885f016e005c4af8dab0af2083cb498025022605cc07e82b1020502de041827d2a1a003c47380f8815f4a2c7b6408789ba5d0a031c3e7031a15f202dc0a1005a015e15582a10bae09d202ac04b046901265168f5316b90116b3982c50b7e05bc172809112c500fe051803e8067028c0d6402d821604ba011c67b0022008c02d83d280230b5c316802d007e00cc008867b08e60bac23684670eb6113450284bf087e160c7c08a0703720eec19682b2802300cc01680110bba27d2019c033007e00b416b862d056607b4022846d08ce191496b844f08a21d6c00b82e7062e09540964045805a060c019c03f005a0b5c31682b3008a004418a866700ca5b9401940458cf611ccb978262807f0acc16b862d2ebe020c099802d1876010488b94310222111c227844d0442005c502856f097e16fc239843f139622941ed91b922a609bc2eb860d225e13a42628906805b04bc0164033805e10fc7eb8ff1200e13fc807402fa2ee43848e284ff23a100b6021832680230b5c8028f81005a00cc00880650cee45c4b7280f30ade00bcb8e8311033d00ce8028f81005a0b5c31680eb2ebe30ec017cf812382111c22691b90ade0ef414a917080233e048e084670022208c3e78d9321b90046223844d1b1246e2003d235000e585c94580a1003e4e54b8f84b3008a004401f80571f723d1c1468f868023007c0574007a72a007c00396170fde001494580a1093612cc25d971f002200bc870859d010d00be91580a1009200bc8898033222901260509049208e00ce14b8086805f05cc0198fe1221a43f40b88297081a00ba019c1730f060a6488884ed09de388c8834007803e02842ce973d000e4e52018c0a10555001eb0b80a1000e002c00f82aa800f12ec00380a100660124018801f2451012600f92228067007c8e840318d0616ec25d849b000e1fbc4b383b90e0a1f2c44386a30d8a00c4850814b02e6539a018c5c30cf61fe2003c0312c2e1fbc002928b0142179414785b7020e5cf49ca849b0976001cb8f804900aa1a0c01983b929ae1c72019c063006602dcb0d4107851e1794b0b80af8142021e155800a800f474c90c80af000d0156024805500c64244206808680ab08a44cc80550f89012602491cd010e485202ac3c502321e0c3b68055238900fe01f8e4a80fb01f4150410190324b62068cac9028a01cc0808a7300ea041c65080d106ae043c651874b024e2c5c108817f24cd03460878ca3020e32840a28073024e2c5c0808a7313ce2ff45648c4306c20b0460d8399030a1bac0688c9524f60bfc1c0880510e203b496b8c9c81a306141d2835b00ea1d2c10886ab02ba4e4ca2f97590a3205ec3d185fb0bd617cc34b80cd01a21ffc0e082af0c464f32087c1071592310c0878bfd028a01cc6218ca1045e04a2087c361021d041e6358127162e051c64e8531020229cc0a28073020e084403c93db1ef9051eb348c42828b310c0a29577194505160a28ca11886049c58b810114e62b241b692d3193a59b49ee8bfd0582306a0a2c3731885049e621812702534b4c64e41278ada5c34275410198860404b848ac918d604a4093807300f604040bf8402824f0404093412986a6529c6214127a9260582087d72f1885041e78283e6820736ac5a9810f038d02fe50d8a310a6628d2050c14d014102d637986f111fe073203ec07d011a010c14f40a78e123eda045d4a9276101ce045807308d9022e9698b6880e72da4a53810116d101c6107815480db1d843714069aa7609f201dd28b025d) (ReplayFast.packedGroup 6 0x1d940138ce7266d00be0118035011e371c01381d902dd009e333845b040e15e400381f5001600bc8df40238142008c0138be5007630ac1318aad007a59b4613403d8046098c013803b110202845f28c2b0d5a005c01e8c2d009a5dbc60186eb008249042878c2518421a74b24851f02550106011801704c6009c01d80a1009a00f44408aad18562f940558a570082011c57a404d858a0214b4f85bf003620dc45d4047985a056c10a826f1346005cbb78c031dce200c02381a70602032c07780cd027205e201ec02304c6028401e8016808f0e64375818502b61d440c781cf055a192c9bb8c1e8077008c13183710046098c00b804d04aa014401d8c2d015e16fc4ee403b8046013c57a8aad14ae085401d8c0300821d341cc811f0046013c57a85390a66011c61040518082008c1318081185a1d34027803b1dce145457a8a57155a085408f8c02809f00ec0138193131d00ee0118263002e0134001804f053600ec0258326809f008c00b826301420214bb7404d8046098c6e9802304c60dc403e404789be309a013c023002e098c12895df06c601f2011c0410046011c51782f116664f5c01392d302760d8497786b9055a3392013cf050082008c02381130ea22d0c5178a9125a638040ad8b75004e598409a886d0fee022a023c02300823c14179861d14da03d42fb8241008e292c50a938d25a629a2023c36100820bcc03f93d714a24b5cb9792ef14d229bc51097890d7101065358c2900462ddc03f93d7182a028496b972f25de31d463e93dd161900f618f8327024a004c0ac80811dad00ee15b8199022e037a01ac0a10cf6008c00b865900060aac151805f0067513412a802d8cfa092c4744023804600ae0508eb48047008cacb846a8047530cabb836d25ae3c14b1e83b30e5e1cb40f78033153a05b4015802d05a2008cb40839305fe00d401d82f118f64aec5fc403b949601c4536403597924aec5d34033a882266ca13824100662b0c63f819d2b8a2fea019d377055a5104120899b006631dc6098b0b157e4f3c5fb4033a6ee0ab44cd803319ae2c3c579966d150d00ce5558c172cda2f8a016cc7514d20bc45e2402b94422c341788aec8047305452882f1175d006e05080348003028400d814f018e126c001831f064e049409788c500025a8c01681dd000e008c099861d03ea044c023827d024200ac753931f12a900ae0118c4f02a5006e01e8001805a04cc2a28001005600cc00d814f0046035401d811d2b4e2b5c5ae95b305a2191c3268b53273a2cc201dcb6d15d22a6402682132ada0cbc5a840338266006c039802d805a04bc05080568037008c00d8343033d006e015814f0066006c01d811d0eaa008cad38ee526be21b443788a3111a010402782ef178217dc044404f8082008c02783cb1781013e2fb81f30e4a0862020cc6502d62f0a01dc02b029e0d4ca538ee5029e00ac019801b06a6529c01195a70eaa4d7c437888d00760d6c5e080d318c900ee54d816b1575006e00d803b1d5200cc015814f00822af43548c2c8083008cad383ca8037006c1a9814f1d5209bc015802d15d62f0c54d853306aa2e9435b82d1175a580448c830b0d922ee45dd834b06d2036c76888988077006c1a9814f1d5200cc137802b02660bbc0e3895f1b560d545d2803b05a22eb201dc6b706161b241a580008037053c7548033005600ec00d80410a6614b4623401b8076053c0118ea92b4e00ac019875504de04cc9af886f111a006c6d58051002d006e01580330eaa053c0118ea92b4e4d7c437888d007601040288aad185a2ecc610804f0c9a02b4990958f06ca1adc0d581e7003501463aa81151536036c03d93fa809f1d5401195a726be21bc446886d0f4e013c1e58bb2809f045454d9291174900ee7548033005600ec2978c2d157a1aa45e14041950a2bac3548af48077053c0118ea92b4e00ac019875504de04cc9af886d0f4e01044af803b002d010601580330eaa053c0118ea92b4e4d7c437888d00822a6c08a8aac808300ac0198755029e008c75495a726be21b43d3803b17660f2c616403b8d52062426d8bb8806701040f8802b026600cc75495cf029e008cad3826f009e00042bb886d0f4e02ec0af803b25222fc2027c133185101060198001006609bc01181330b2e0a4c020882d189e0e7c35b819f0db607ea020c041005a0072020c0330dc20002019c11d026609bc0168eff059a00cc020404d86c2529a01dc133157100ae08e8133007600ac2a28000808302842a28f8a8057008c55b80410076008c5b38c5d0bee1d6401681330c3a309c03d802a807700ec050802d05420aac2eb8d24807700b41b882a1007601acb8782930c22008c09994f5134900ee01d802d2e1e0a4c1b882a10c1a058a01dc02d06e20a84b31970f0c22001c01181330d6e095c01d4041804604cc62d403b84e2324c472830d118a530402682bf04a6013a015c0a11f150006050802b000200b401d87bf024500ee000803b2a765d5a01dc1331d5200b4b878023000e000407a802b008201cc12d803d038e005c6d593630ade020c09882d101ba2d4c01d81cd1aba1164b9f839480833db45ae402b805a5c3c00080f51d5202840158b5c800300b4b8780012cce09f46274001805a00f400380011eda3aa4011802d04b604cc050804105560fcc134826700ce))) (q (ReplayFast.packedGroup 6 0x12a4002802b007700cc00d40358af2004a015cf3d1f1600147b382ab1bc223dc001802a802b00541558de101ee002c4bd4033807e1b840c9801309be031a016c003010d00ae03b8072804f01840384021a5a6004a00fc0a10542010c1934013800a009a004c0a10012004c17882ed0055004e00480030026044c035802125a63ad41da92ef005a0294039872f0e5a0194056811b017a5a0416880b08027004c00f80031d6a187200fc003003e044c0478eb5005d007e00f8705001200cc035800500c601cc96983b525de0ecc052872f0e5a019405681f101da046c43480bd0ffe5a041a680b101460bfca584033803e1d2c00482ef00264b4c75a92ef009a00ec04c808d00de03b433c886d07320ce402f82c10069007e0168033010a190400f40339d6a5cbc048402d807a5cbc0314009800a00b403f92d300122c1c029400980fe4b4c001808b005a00cc1798aa3018200b403f805b011a00cc01682f3154601d4004807f06c20b049778bb10732055a019c003011601fc01680330082015402b8e9d005a000c04580330082015402b807f008a016e09d809080ab17dc4bf827b2b89011602d8041042e000c045802d06b600cc2fb875300fe03b4299886d10d202d419c87ff0e421aac02b804506c20b0493d806d05fe06141cc8380805b00b459c80690006044c0108005015a55b443487ff06622a041b0813b05820ed497783b3015602c43978ad303e21bac0c28399285a0e02016d2d30043001403f4013800a0212001c00500063c1403f40038142000a007c0050059000e01080051e0a020c046800f015e02eca9d81f5063e0c9c17f8135002604940a08deb219a235415682bb056e019c5a98f1329ee0a94086859900061d845a380b700aa394c0ef40558dd658ec56b8009031e594407880be8043003ca9d802105d2038c18f8055064d003e002831f064e004c092800f2c564332007c31f064e001415c82b700aa003c2128f1280932b0c5bd8075009d00060008048817f000405f40438002010a064c00103c1030e0008288818300040c840bd8002117a05dc00106d5000e00189da816f00040e840b580022122058c001110502b6000880c8157000459f40a5800228ea051c0011f590266000857a812b000455740918002291a047c0011489022e0008b2c811300049d0408780025da2042c001117d020e000864e81030004ab8407f80021a6a03ec001260501c6000944c80df000450c406d800228e2035c00111ad01a60008a2680cb000450d4063800228b202fc00114a9016e0008a1c80af000451b405380022902028c00114ad013e0008a6e809b000453e40478002298a022c001147d01060008a10807b000451a403b8002289201ac001149900ce0008a4280630004509402f80022992016c00108cd007e0008a66803b00046a04009803e02847488005001200747b482ab00e601dc00a40098142024400f8001039a3a44a8c8f951ea20aac004401f805a007c7c7402d9ed200bc002802d002a07fc00082c508ce11b49bb83d109be0cea016c005000200b478a402f800a006a016c43f2a323e52012c005004900ae0028072804f0004236402598524b4c2838a6b023a30a2011cdc701324cda00ec005000211b42bc801d23da001c8ee843f2031007600280a100020b14233814323064ddc042869a802f2a146e78ad6800b190400b8657000a007422c820108b619f433d8003014218fc31d81690046012c48989cd0c49008e00b86570cfa000c22d863b0c7e05a410680230142001400e845901c248b413c4023802e001c33e80a10cae001400e845901ca080422d867b02660244b6384e900ca0a0c07484cd290608346c582ab2c020dfa00ec01d0142060c05080170c7e001c316845b0cfa19ec32b81330006010c9ef843502d2083449b8474803b023400b845b0cf600140508007004615bc6f0800b003a009416f8f64804b001433d8023000e02842b782df000a19ec0118007002e02846f0800b003a019422d86570006155428081370059008e316867b014218fc1c780a11ebe005433d80050cce02847b3917922e60ccc862401d804a485c2079688802f005c00e8015000a199c050867b0306378400580a3219e3dc48d083332321007600380a1002e060c00286670cf6067c7a1856f09c215e40058025242e103c19991f6802f19ec0508133085619ec050808d0546017c33e86770266000c00b801d13e2513401682790e65007609993df0d32005e33d80a10546017c33b8133000600ca002c0a1002e3d2c00280652a960be200bc017003a195c2f0813300c2513400180a10059007600b806f0119005e00b867b0061005e0508017189e001c03240178cae02840e2944107ee48fc33e863f068d00560008023005602840118035002a023400e8b5c802b00540118035002e371c047802703b213ac24d8a5716ba2ab403a8f3d276e3e02013c023006a023c6f08b5c802f008c24c80170046005432c80030c12183c0df813f02ce30b401382df14ae309c0be8af4804f008c00b8659037e000c30786090df204fc00a8035011e009c26d89d9033d009e9ca8551008a004200ac023006a023c00b865900061d9401784dd09be30849ca80270c12183c0df86d5027e1be41d480150af2119200ac65905be4cdc2ab946507160054b3f8148804f) (q (ReplayFast.packedGroup 5 0x315c00383d10136148c6228b030a9602347de4009811a0024000835b014200aa004c00b000208940044007811a002c0008007001e17e420b8829104e229c44580110016001400080812b3100462fc874d2b3219ac001802d05e61c9404a8d68801f001400080490a6a308426c84df00ba00d2003c579000e3e82005c0050002011c01b802500f2002c022800f00c20f4429a808d0af2011c7d0928b0fde016478f80b90099002e0058061001f137c020804700be00040128079000a00dc025805b00ba1d2c93484d9007d002e0238001004a01e400280370936147c046800b00a601749b08fbc80170094020808d000a00dc28f849b0dd213b4023800100f21d8426e803f00aa072c026821f0186029a000c013001e1b1402e8053000202342bc800b1f79003e009811309be2d840168b5d000202341e893951ed500260108030800b15e4002800f00221b041fb80330011001600a8349014200cc002801713c6139a00bc6f701422b3200ac75b0e3100463ad893e8013139c002c63d014200a4002801d002a00ec1554005805215243ad8007001200cc01080a10022007c04680050046025472d8016803f028438c86f720ce2b3412c801e80131d6c2a4800f000e0d2476b84d9004200a406480a1089a0fac22a944105b6130c01382a1002a0024459404f809e3044025802f00ae2c0c006834918c9015e0178abb042a012c0148c6500ae2f04031c1970a82087c0eb93c92ea2031453d83ff1205015e3dd80b32481013e0d08701009e559402b404f8096013c63281a10e0200bc9628bc10c9a033c493888925660b641568394809f1c043ad853f0e310126561804900c630b4012836f01ae013c10a802506da0dbc1b08b7b18fe2fec2fb95e280c7018c616404980920194616406380c64b5c63c406580c6565c63c40638ada004a002c0050a05018600280d080bf0014049405d800a0b3202dc0051dfd00b6002802c80af001403e4055800a4c6a029c0050c39011e0028046809b0014580404b800a3182022c00518a901060028ab8807f00146264037800a318a00ac013000a00cc2a4802901424a2c1628643011a5bfc01c804b0112027c5f382e70012164c00a8037012d00e60508326806f00dc01c80a10026010c00d8de10556002c01f91768037001400d803300b900fe96b8de10556008c00590b2806f010c01b80a1002615e427a82b30c5a02a401d878d007d00ee002803b08e500fe6f082ab0476002c3e38f712342468c8c8877102c900f6031807b006100d60288c2d1856308c79f8aac805700ac0038f80805700d401e8f8d1f1212a421c8f85013a00aa01ecf8d1f12) (ReplayFast.packedGroup 3 0xe401080010142010c00d82aa8003004c0018001000a07a40284005800201e401e40038012137c000800b001e17e4002804900a21d3400480030302040460f8c210a6a001c57a80b91efa187c006878f1766300c41a82b70886106426e813c800f0014000800b001e17e40248c210a6a01443a68009000606040808c1f000e1d8410f808d0022224445c89270cde2ecc391864701ce1c3425184dd040615e47db401180a2060400280490f2a20ac07d80ff08760794067938b1766018c612400f800a0064046800900063dca004c00b000a014c02e8009005a3194027802f1856)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38460 : (runProg 6 (evenMask 217) (s38460,get4 s38460 0) p38460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h32 h38 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108 h118 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38460 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,Z6961,(R u1 Z3 1)⟩,⟨(R u79 Z751 79),Z4716,(R Z7747 u122 122),(R u79 Z751 79)⟩,⟨(R Z1813 u100 100),Z5649,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2670,Z6310,Z2670,Z2670⟩⟩,⟨⟨Z165,Z3794,(R Z7124 u94 94),Z165⟩,⟨Z979,Z4902,Z979,Z979⟩,⟨Z2110,Z5818,Z2110,Z2110⟩,⟨(R u49 Z2917 49),(R Z6496 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4076 u76 76),(R Z7262 u82 82),(R Z379 u40 40)⟩,⟨Z1247,(R Z5145 u32 32),Z1247,Z1247⟩,⟨Z2329,Z6013,Z2329,Z2329⟩,⟨(R u127 Z3166 127),(R Z6698 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,Z4440,(R (R Z7518 u88 88) u94 94),Z618⟩,⟨Z1470,Z5290,Z1470,Z1470⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6136,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3352,Z6819,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,Z6997,(R u65 Z28 65)⟩,⟨(R u79 Z792 79),(R Z4758 u100 100),(R Z7816 u122 122),(R u79 Z792 79)⟩,⟨(R u38 Z1879 38),(R (R Z5710 u32 32) u100 100),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2700,(R (R Z6358 u88 88) u94 94),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z225 65),Z3859,Z7167,(R u65 Z225 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4962 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2143,Z5850,Z2143,Z2143⟩,⟨(R Z2988 u26 26),Z6540,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z434 65),Z4140,(R Z7310 u88 88),(R u65 Z434 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5185,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2355,Z6039,Z2355,Z2355⟩,⟨(R u63 Z3237 63),Z6728,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4514 u32 32) u100 100),(R Z7561 u88 88),(R u79 Z660 79)⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),Z5311,(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,⟨(R u113 Z2531 113),(R Z6174 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3420,Z6844,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3686,(R (R Z7042 u82 82) u94 94),(R u65 Z62 65)⟩,⟨Z917,Z4809,Z917,Z917⟩,⟨(R (R (R u38 Z1945 38) u40 40) u54 54),(R Z5734 u32 32),(R (R (R u38 Z1945 38) u40 40) u54 54),(R (R (R u38 Z1945 38) u40 40) u54 54)⟩,⟨(R u118 (R u86 Z2794 86) 118),(R Z6391 u88 88),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨(R u86 Z285 86),Z3882,(R Z7198 u82 82),(R u86 Z285 86)⟩,⟨Z1063,(R (R Z5018 u76 76) u100 100),Z1063,Z1063⟩,⟨Z2180,Z5907,Z2180,Z2180⟩,⟨(R u127 Z3063 127),Z6578,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4210 u32 32),Z7373,(R Z483 u26 26)⟩,⟨Z1375,(R Z5236 u32 32),Z1375,Z1375⟩,⟨Z2378,Z6070,Z2378,Z2378⟩,⟨(R u127 Z3259 127),(R Z6754 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z695,(R Z4546 u32 32),Z7649,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5462 u32 32),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),(R Z6210 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3465,(R Z6882 u122 122),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3741,(R Z7086 u88 88),(R u65 Z118 65)⟩,⟨Z962,(R Z4855 u32 32),Z962,Z962⟩,⟨(R u104 Z2076 104),(R Z5750 u32 32),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2850 127),Z6456,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4006 u32 32),(R Z7234 u82 82),(R u79 Z341 79)⟩,⟨Z1174,Z5068,Z1174,Z1174⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z5976 u88 88),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u108 Z3117 108),Z6618,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4326 u32 32),(R Z7452 u122 122),(R u15 Z531 15)⟩,⟨(R u90 Z1421 90),(R Z5261 u32 32),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6104 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3296 127),Z6789,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4640,(R Z7701 u94 94),(R u15 Z730 15)⟩,⟨(R Z1763 u102 102),(R Z5587 u32 32),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2636 113),Z6256,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3525,(R Z6911 u82 82),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3602,Z6974,(R u1 Z9 1)⟩,⟨(R u79 Z755 79),Z4728,Z7763,(R u79 Z755 79)⟩,⟨Z1821,(R Z5657 u32 32),Z1821,Z1821⟩,⟨Z2678,Z6318,Z2678,Z2678⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3826,Z7133,(R (R Z189 u76 76) u100 100)⟩,⟨Z983,(R Z4920 u76 76),Z983,Z983⟩,⟨Z2121,Z5824,Z2121,Z2121⟩,⟨(R u49 Z2932 49),(R Z6503 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z390,(R Z4092 u76 76),(R (R Z7271 u82 82) u122 122),Z390⟩,⟨(R Z1260 u26 26),(R Z5152 u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2341,Z6018,Z2341,Z2341⟩,⟨Z3190,(R Z6707 u122 122),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z630 15),Z4456,(R Z7525 u88 88),(R u15 Z630 15)⟩,⟨Z1491,Z5295,Z1491,Z1491⟩,⟨(R u49 Z2510 49),Z6146,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3375,Z6825,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,Z7006,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4771,(R Z7850 u122 122),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1911,(R (R Z5714 u32 32) u100 100),Z1911,Z1911⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6366 u88 88),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u65 Z233 65),Z3863,(R Z7176 u82 82),(R u65 Z233 65)⟩,⟨(R Z1021 u88 88),(R (R Z4991 u32 32) u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2153,Z5858,Z2153,Z2153⟩,⟨Z3018,Z6554,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),(R Z4152 u100 100),(R Z7317 u88 88),(R u65 Z446 65)⟩,⟨Z1341,Z5189,Z1341,Z1341⟩,⟨(R u38 Z2359 38),(R Z6046 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3245 63),(R Z6737 u94 94),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z677,(R Z4524 u32 32),Z7593,Z677⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5439,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),(R Z6184 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3436,Z6850,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3704,(R Z7050 u82 82),(R u65 Z68 65)⟩,⟨Z938,(R Z4827 u32 32),Z938,Z938⟩,⟨(R Z2001 u40 40),(R Z5738 u32 32),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2808 63),Z6410,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z300,Z3886,(R (R Z7205 u82 82) u88 88),Z300⟩,⟨Z1129,(R Z5039 u76 76),Z1129,Z1129⟩,⟨(R Z2214 u44 44),Z5954,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3075,Z6587,Z3075,Z3075⟩⟩,⟨⟨Z492,Z4232,Z7392,Z492⟩,⟨Z1388,Z5242,Z1388,Z1388⟩,⟨Z2386,Z6079,Z2386,Z2386⟩,⟨Z3264,(R Z6760 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z708,(R Z4560 u100 100),(R Z7659 u122 122),Z708⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5471 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2596 49),(R Z6222 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3491,(R Z6890 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R (R Z7094 u88 88) u122 122),(R u65 Z129 65)⟩,⟨Z966,(R Z4864 u100 100),Z966,Z966⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5770 u100 100),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2877,Z6462,Z2877,Z2877⟩⟩,⟨⟨Z349,Z4028,(R (R Z7240 u82 82) u94 94),Z349⟩,⟨(R Z1180 u88 88),Z5072,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z5986 u94 94),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u63 Z3127 63),(R Z6627 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4352,(R Z7467 u122 122),(R u79 Z556 79)⟩,⟨Z1427,(R Z5265 u32 32),Z1427,Z1427⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6112,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3300 127),(R (R Z6795 u88 88) u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z736 15),Z4668,(R Z7719 u94 94),(R u15 Z736 15)⟩,⟨Z1774,(R Z5601 u32 32),Z1774,Z1774⟩,⟨Z2655,Z6270,Z2655,Z2655⟩,⟨Z3550,Z6922,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R Z6981 u122 122),(R u65 Z20 65)⟩,⟨(R u15 Z760 15),(R Z4736 u76 76),Z7772,(R u15 Z760 15)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5661 u32 32),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2688,Z6338,Z2688,Z2688⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3831,Z7141,(R (R Z193 u76 76) u100 100)⟩,⟨Z987,(R (R Z4927 u76 76) u100 100),Z987,Z987⟩,⟨Z2130,Z5831,Z2130,Z2130⟩,⟨(R u113 Z2956 113),(R Z6522 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4106 u76 76),(R Z7287 u82 82),(R Z400 u88 88)⟩,⟨(R u90 Z1267 90),(R Z5156 u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2345,(R Z6028 u122 122),Z2345,Z2345⟩,⟨(R Z3201 u54 54),(R Z6717 u88 88),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4470 u32 32),(R Z7535 u88 88),(R u79 Z645 79)⟩,⟨(R Z1495 u94 94),Z5302,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2518 49),Z6156,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3394,(R Z6830 u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,Z7024,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4780,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1919 u102 102),(R Z5726 u32 32),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2738 113),(R Z6371 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z244,Z3873,(R Z7180 u82 82),Z244⟩,⟨(R Z1044 u22 22),(R (R Z5005 u32 32) u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u108 Z2163 108),Z5865,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3045 127),Z6559,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4176,Z7340,(R u65 Z452 65)⟩,⟨Z1356,(R Z5211 u32 32),Z1356,Z1356⟩,⟨(R u38 Z2363 38),Z6055,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3250 127),Z6744,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z685,(R Z4534 u32 32),(R Z7629 u122 122),Z685⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5451,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2541,(R Z6194 u82 82),Z2541,Z2541⟩,⟨Z3452,Z6859,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,Z7064,(R u1 Z89 1)⟩,⟨Z948,(R Z4839 u100 100),Z948,Z948⟩,⟨(R u104 Z2007 104),(R Z5742 u32 32),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z2826 63),Z6418,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3976 u76 76),(R (R Z7212 u82 82) u88 88),(R u15 Z309 15)⟩,⟨Z1135,(R Z5053 u76 76),Z1135,Z1135⟩,⟨(R u108 Z2223 108),Z5960,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3096 u44 44),(R Z6598 u122 122),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u90 Z504 90),Z4242,(R Z7423 u94 94),(R u90 Z504 90)⟩,⟨Z1393,Z5246,Z1393,Z1393⟩,⟨(R Z2395 u102 102),Z6088,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3269 63),Z6767,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4574 u100 100),Z7682,(R Z718 u94 94)⟩,⟨(R u38 Z1723 38),Z5490,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2621 113),Z6234,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3498,Z6898,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z150,Z3762,Z7109,Z150⟩,⟨Z971,Z4885,Z971,Z971⟩,⟨Z2084,(R Z5775 u100 100),Z2084,Z2084⟩,⟨(R Z2884 u40 40),Z6478,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z359,Z4040,(R Z7249 u82 82),Z359⟩,⟨Z1192,(R Z5116 u32 32),Z1192,Z1192⟩,⟨Z2303,Z5994,Z2303,Z2303⟩,⟨(R u127 Z3151 127),Z6662,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z573,Z4360,(R Z7502 u88 88),Z573⟩,⟨(R u90 Z1435 90),(R Z5270 u100 100),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6122,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3320,(R Z6802 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z743 79),Z4684,(R (R Z7731 u94 94) u122 122),(R u79 Z743 79)⟩,⟨Z1788,(R Z5605 u32 32),Z1788,Z1788⟩,⟨Z2661,Z6282,Z2661,Z2661⟩,⟨Z3557,(R Z6947 u88 88),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R Z6989 u94 94),(R u65 Z24 65)⟩,⟨(R u15 Z767 15),(R Z4748 u76 76),(R Z7793 u122 122),(R u15 Z767 15)⟩,⟨Z1871,Z5681,Z1871,Z1871⟩,⟨(R Z2696 u100 100),(R Z6351 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u1 Z207 1),Z3848,Z7148,(R u1 Z207 1)⟩,⟨Z1004,(R Z4936 u76 76),Z1004,Z1004⟩,⟨Z2135,Z5844,Z2135,Z2135⟩,⟨Z2968,Z6534,Z2968,Z2968⟩⟩,⟨⟨(R u1 Z415 1),(R Z4120 u76 76),Z7303,(R u1 Z415 1)⟩,⟨Z1287,Z5177,Z1287,Z1287⟩,⟨Z2351,(R Z6034 u82 82),Z2351,Z2351⟩,⟨(R (R Z3226 u94 94) u122 122),Z6722,(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z656 79),Z4500,(R Z7542 u88 88),(R u79 Z656 79)⟩,⟨Z1510,Z5307,Z1510,Z1510⟩,⟨(R u113 Z2527 113),(R Z6166 u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3412,(R (R Z6838 u94 94) u122 122),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,(R Z7035 u122 122),(R u1 Z42 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4801,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u38 Z1929 38),(R Z5730 u32 32),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2745 113),(R Z6386 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3878,(R (R Z7188 u82 82) u88 88),(R u38 Z262 38)⟩,⟨(R u86 Z1052 86),(R (R Z5009 u32 32) u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2169,Z5879,Z2169,Z2169⟩,⟨(R u127 Z3056 127),(R Z6568 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z470,Z4194,Z7354,Z470⟩,⟨Z1366,Z5218,Z1366,Z1366⟩,⟨Z2367,Z6064,Z2367,Z2367⟩,⟨(R u127 Z3254 127),(R Z6749 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z691,(R Z4541 u32 32),Z7643,Z691⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5458 u32 32),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2549 49),(R Z6200 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3458,Z6871,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,Z7078,(R u1 Z104 1)⟩,⟨Z952,(R Z4851 u32 32),Z952,Z952⟩,⟨Z2029,(R Z5746 u32 32),Z2029,Z2029⟩,⟨(R u127 Z2841 127),Z6440,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3990,(R Z7223 u82 82),(R u79 Z331 79)⟩,⟨Z1153,(R Z5063 u100 100),Z1153,Z1153⟩,⟨(R u108 Z2269 108),Z5968,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3107 108),Z6607,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z513 15),Z4318,Z7444,(R u15 Z513 15)⟩,⟨Z1404,Z5255,Z1404,Z1404⟩,⟨(R Z2400 u102 102),(R Z6098 u122 122),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3292 127),(R Z6779 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4624,(R Z7691 u94 94),(R Z722 u94 94)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5503,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2632 113),Z6246,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3506,(R (R Z6906 u82 82) u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z160,Z3771,(R Z7118 u94 94),Z160⟩,⟨Z975,Z4894,Z975,Z975⟩,⟨Z2104,(R Z5785 u100 100),Z2104,Z2104⟩,⟨(R u118 Z2896 118),(R Z6490 u122 122),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4056 u76 76),(R (R Z7256 u82 82) u122 122),(R Z375 u40 40)⟩,⟨(R Z1205 u22 22),(R Z5141 u32 32),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2319,Z6000,Z2319,Z2319⟩,⟨(R u127 Z3162 127),(R Z6671 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4424,(R Z7509 u88 88),(R Z588 u44 44)⟩,⟨Z1452,(R Z5275 u100 100),Z1452,Z1452⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6130,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3327,Z6812,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z747 79),Z4704,(R Z7740 u122 122),(R u79 Z747 79)⟩,⟨Z1809,(R Z5614 u100 100),Z1809,Z1809⟩,⟨Z2666,(R Z6292 u122 122),Z2666,Z2666⟩,⟨Z3578,(R Z6951 u88 88),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,Z6963,(R u1 Z4 1)⟩,⟨(R u79 Z752 79),Z4718,Z7755,(R u79 Z752 79)⟩,⟨(R Z1814 u100 100),(R (R Z5653 u32 32) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2671,Z6312,Z2671,Z2671⟩⟩,⟨⟨Z173,Z3799,(R Z7125 u94 94),Z173⟩,⟨Z980,(R Z4904 u76 76),Z980,Z980⟩,⟨Z2112,Z5819,Z2112,Z2112⟩,⟨(R u49 Z2920 49),(R Z6498 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z380,(R (R Z4078 u32 32) u76 76),(R Z7266 u82 82),Z380⟩,⟨Z1254,(R Z5146 u32 32),Z1254,Z1254⟩,⟨Z2330,Z6014,Z2330,Z2330⟩,⟨Z3175,(R Z6699 u122 122),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z619 15),Z4448,(R (R Z7519 u88 88) u94 94),(R u15 Z619 15)⟩,⟨Z1471,Z5291,Z1471,Z1471⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6138,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3355,Z6820,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,Z6998,(R u65 Z29 65)⟩,⟨(R u79 Z793 79),Z4761,Z7837,(R u79 Z793 79)⟩,⟨(R u38 Z1880 38),(R (R Z5711 u32 32) u100 100),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u49 Z2713 49),(R Z6362 u88 88),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3860,(R Z7169 u122 122),(R u65 Z226 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4963 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2144,Z5851,Z2144,Z2144⟩,⟨(R Z2989 u26 26),Z6546,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),Z4144,(R Z7311 u88 88),(R u65 Z437 65)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),Z5186,(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨(R u38 Z2356 38),Z6040,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3238 63),(R Z6730 u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z669,(R (R Z4515 u32 32) u100 100),(R (R Z7563 u88 88) u122 122),Z669⟩,⟨Z1553,Z5312,Z1553,Z1553⟩,⟨(R u113 Z2532 113),(R (R Z6178 u82 82) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3432,Z6845,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3697,(R Z7045 u82 82),(R u65 Z63 65)⟩,⟨Z922,Z4810,Z922,Z922⟩,⟨(R (R (R u38 Z1948 38) u40 40) u54 54),(R Z5735 u32 32),(R (R (R u38 Z1948 38) u40 40) u54 54),(R (R (R u38 Z1948 38) u40 40) u54 54)⟩,⟨(R u118 (R u86 Z2797 86) 118),(R (R Z6398 u88 88) u122 122),(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨(R u86 Z287 86),Z3883,(R (R Z7202 u82 82) u88 88),(R u86 Z287 86)⟩,⟨Z1075,(R (R Z5020 u76 76) u100 100),Z1075,Z1075⟩,⟨(R Z2187 u122 122),Z5918,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3068,Z6579,Z3068,Z3068⟩⟩,⟨⟨(R Z484 u26 26),(R Z4212 u32 32),Z7374,(R Z484 u26 26)⟩,⟨Z1376,(R Z5237 u100 100),Z1376,Z1376⟩,⟨Z2380,Z6071,Z2380,Z2380⟩,⟨(R u127 Z3260 127),(R Z6755 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z702,(R Z4548 u32 32),(R Z7651 u122 122),Z702⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5463 u32 32),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6212 u82 82),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3467,(R Z6884 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3747,(R Z7089 u88 88),(R u65 Z126 65)⟩,⟨Z963,(R Z4856 u32 32),Z963,Z963⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z5751 u32 32),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u127 Z2852 127),Z6458,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4008 u32 32),(R Z7235 u82 82),(R u79 Z343 79)⟩,⟨(R Z1176 u88 88),Z5069,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5978,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R Z3119 u122 122),Z6619,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4328 u32 32),Z7455,(R u79 Z550 79)⟩,⟨(R u90 Z1422 90),(R Z5262 u32 32),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6106,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3297 127),Z6790,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4644,(R Z7702 u94 94),(R u15 Z731 15)⟩,⟨Z1765,(R Z5588 u100 100),Z1765,Z1765⟩,⟨Z2645,Z6260,Z2645,Z2645⟩,⟨Z3536,(R Z6913 u82 82),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3604,Z6976,(R u1 Z12 1)⟩,⟨(R u79 Z757 79),Z4732,(R Z7765 u122 122),(R u79 Z757 79)⟩,⟨Z1822,(R Z5658 u32 32),Z1822,Z1822⟩,⟨Z2680,Z6319,Z2680,Z2680⟩⟩,⟨⟨(R Z190 u100 100),Z3828,Z7134,(R Z190 u100 100)⟩,⟨Z984,(R Z4922 u76 76),Z984,Z984⟩,⟨Z2122,Z5827,Z2122,Z2122⟩,⟨(R u113 Z2952 113),(R Z6518 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4098 u76 76),(R Z7279 u82 82),(R u104 Z392 104)⟩,⟨(R u90 Z1262 90),(R Z5153 u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2342,Z6020,Z2342,Z2342⟩,⟨Z3196,(R Z6708 u122 122),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z632 15),Z4460,(R Z7527 u88 88),(R u15 Z632 15)⟩,⟨Z1492,Z5296,Z1492,Z1492⟩,⟨(R u49 Z2511 49),Z6148,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3378,Z6826,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3658,Z7012,Z35⟩,⟨(R u49 (R u1 Z827 1) 49),Z4772,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1912,(R (R Z5715 u32 32) u100 100),Z1912,Z1912⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6367 u88 88),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3864,(R (R Z7177 u82 82) u94 94),(R u65 Z237 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4992 u76 76) u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2154,Z5859,Z2154,Z2154⟩,⟨(R u63 Z3024 63),Z6555,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4160,Z7328,(R u65 Z447 65)⟩,⟨Z1343,Z5190,Z1343,Z1343⟩,⟨Z2360,(R Z6047 u88 88),Z2360,Z2360⟩,⟨(R u63 Z3247 63),Z6738,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z679,(R Z4526 u32 32),(R Z7596 u122 122),Z679⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5440,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2536 113),(R Z6186 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3437,Z6852,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3706,(R (R Z7052 u82 82) u122 122),(R u65 Z70 65)⟩,⟨Z939,(R Z4828 u100 100),Z939,Z939⟩,⟨(R Z2002 u40 40),(R Z5739 u32 32),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2814 63),Z6412,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3902,(R (R Z7206 u82 82) u88 88),(R u15 Z302 15)⟩,⟨Z1130,(R Z5040 u76 76),Z1130,Z1130⟩,⟨(R u108 Z2217 108),Z5955,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3082,Z6588,Z3082,Z3082⟩⟩,⟨⟨(R u90 Z495 90),Z4236,(R Z7396 u122 122),(R u90 Z495 90)⟩,⟨Z1389,Z5243,Z1389,Z1389⟩,⟨Z2387,Z6085,Z2387,Z2387⟩,⟨(R u63 Z3265 63),(R Z6761 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z710,(R Z4564 u100 100),Z7663,Z710⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5472 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),(R (R Z6230 u82 82) u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3493,Z6891,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,Z7103,(R u65 Z130 65)⟩,⟨Z967,(R Z4865 u100 100),Z967,Z967⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5771 u100 100),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R (R Z2880 u40 40) u54 54),Z6463,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨Z353,Z4032,(R (R Z7244 u82 82) u94 94),Z353⟩,⟨Z1181,(R Z5091 u32 32),Z1181,Z1181⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z5987 u94 94),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u63 Z3128 63),Z6658,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4354,(R Z7485 u122 122),(R u79 Z557 79)⟩,⟨Z1429,(R Z5266 u32 32),Z1429,Z1429⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6114 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3316,(R Z6796 u88 88),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z739 15),Z4676,(R Z7720 u94 94),(R u15 Z739 15)⟩,⟨Z1785,(R Z5602 u32 32),Z1785,Z1785⟩,⟨Z2656,Z6272,Z2656,Z2656⟩,⟨Z3551,Z6924,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z6982 u94 94),(R u65 Z21 65)⟩,⟨(R u15 Z762 15),(R (R Z4740 u32 32) u76 76),Z7773,(R u15 Z762 15)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5668 u100 100),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2691,(R Z6346 u122 122),Z2691,Z2691⟩⟩,⟨⟨Z194,Z3832,Z7142,Z194⟩,⟨Z988,(R Z4933 u76 76),Z988,Z988⟩,⟨Z2131,Z5832,Z2131,Z2131⟩,⟨(R u113 Z2958 113),(R Z6523 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z406,(R Z4108 u76 76),(R (R Z7289 u82 82) u122 122),Z406⟩,⟨(R u90 Z1268 90),Z5166,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2347,Z6030,Z2347,Z2347⟩,⟨(R Z3203 u54 54),Z6719,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4472 u32 32),(R Z7536 u88 88),(R u79 Z646 79)⟩,⟨(R Z1496 u94 94),Z5303,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2524 49),Z6158,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,(R Z6833 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R Z7026 u122 122),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4782,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1920 u102 102),(R Z5727 u32 32),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2739 113),(R Z6372 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z247,Z3874,(R Z7182 u82 82),Z247⟩,⟨(R Z1046 u22 22),(R (R Z5006 u32 32) u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 Z2164 108),Z5869,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3049 127),Z6560,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z455,Z4180,(R Z7343 u94 94),Z455⟩,⟨Z1362,(R Z5212 u100 100),Z1362,Z1362⟩,⟨Z2364,(R Z6058 u94 94),Z2364,Z2364⟩,⟨(R u127 Z3251 127),Z6745,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z688,(R Z4536 u32 32),(R Z7633 u94 94),Z688⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z5454 u32 32) u100 100),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u49 Z2543 49),(R Z6195 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3454,Z6860,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3721,Z7065,(R u1 Z91 1)⟩,⟨Z949,Z4842,Z949,Z949⟩,⟨(R u104 Z2009 104),(R Z5743 u32 32),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2834 127),Z6426,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3980,(R (R (R Z7214 u82 82) u88 88) u122 122),(R u15 Z314 15)⟩,⟨Z1136,Z5058,Z1136,Z1136⟩,⟨(R u108 Z2224 108),(R Z5962 u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3097 u44 44),(R Z6599 u122 122),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u90 Z505 90),Z4244,Z7424,(R u90 Z505 90)⟩,⟨Z1394,(R Z5247 u32 32),Z1394,Z1394⟩,⟨(R Z2396 u102 102),Z6090,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3270 63),(R Z6768 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z719,(R Z4576 u100 100),(R Z7684 u122 122),Z719⟩,⟨(R u38 Z1724 38),Z5491,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u113 Z2622 113),(R Z6238 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3500,(R Z6900 u122 122),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z156,Z3763,Z7110,Z156⟩,⟨Z972,Z4886,Z972,Z972⟩,⟨Z2087,(R Z5779 u100 100),Z2087,Z2087⟩,⟨(R (R Z2885 u40 40) u54 54),Z6479,(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩⟩,⟨⟨Z365,Z4044,(R Z7251 u82 82),Z365⟩,⟨Z1201,(R Z5117 u100 100),Z1201,Z1201⟩,⟨Z2304,Z5996,Z2304,Z2304⟩,⟨(R u127 Z3152 127),Z6663,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z579,Z4362,(R Z7503 u88 88),Z579⟩,⟨Z1438,(R Z5272 u100 100),Z1438,Z1438⟩,⟨(R Z2477 u44 44),Z6124,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3323,(R Z6803 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z744 79),Z4688,Z7733,(R u79 Z744 79)⟩,⟨Z1789,(R Z5606 u32 32),Z1789,Z1789⟩,⟨Z2662,Z6284,Z2662,Z2662⟩,⟨Z3561,(R (R Z6948 u88 88) u94 94),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R (R Z6991 u94 94) u122 122),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),Z4751,(R Z7795 u122 122),(R u79 Z786 79)⟩,⟨(R u38 Z1873 38),Z5690,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2697 u100 100),(R Z6352 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u1 Z211 1),Z3849,(R Z7151 u122 122),(R u1 Z211 1)⟩,⟨Z1005,(R (R Z4955 u32 32) u76 76),Z1005,Z1005⟩,⟨Z2136,Z5845,Z2136,Z2136⟩,⟨Z2976,Z6536,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z420 1),Z4122,(R Z7307 u88 88),(R u1 Z420 1)⟩,⟨(R u90 Z1317 90),Z5179,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2352,(R Z6035 u82 82),Z2352,Z2352⟩,⟨(R u63 Z3232 63),Z6723,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4504,(R Z7553 u88 88),(R u79 Z657 79)⟩,⟨(R (R (R Z1521 u22 22) u26 26) u32 32),Z5308,(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32)⟩,⟨(R u113 Z2528 113),(R Z6168 u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3413,Z6839,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3682,(R Z7037 u82 82),(R u1 Z43 1)⟩,⟨(R Z887 u22 22),(R Z4802 u32 32),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u38 Z1931 38),(R Z5731 u32 32),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z6387 u88 88),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨(R Z268 u22 22),Z3879,(R (R Z7191 u82 82) u94 94),(R Z268 u22 22)⟩,⟨(R u86 Z1053 86),(R (R Z5010 u32 32) u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 Z2173 108),Z5890,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3057 127),Z6570,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z472,Z4204,Z7358,Z472⟩,⟨Z1369,Z5219,Z1369,Z1369⟩,⟨(R u38 Z2368 38),Z6066,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3256 127),(R (R Z6750 u82 82) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z692,(R Z4542 u32 32),Z7644,Z692⟩,⟨(R Z1657 u88 88),(R Z5459 u32 32),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2550 49),(R Z6202 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3460,(R Z6873 u122 122),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R Z7083 u88 88),(R u65 Z115 65)⟩,⟨Z953,(R Z4852 u32 32),Z953,Z953⟩,⟨(R u104 Z2064 104),(R Z5747 u32 32),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2846 127),(R Z6450 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3992,(R (R Z7227 u82 82) u94 94),(R u79 Z334 79)⟩,⟨Z1154,Z5065,Z1154,Z1154⟩,⟨(R u108 Z2271 108),Z5970,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3114 108),Z6614,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z518 15),Z4320,Z7447,(R u15 Z518 15)⟩,⟨Z1414,Z5256,Z1414,Z1414⟩,⟨Z2401,(R Z6099 u122 122),Z2401,Z2401⟩,⟨(R u127 Z3293 127),Z6783,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4628,(R Z7693 u94 94),(R Z723 u94 94)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5504,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2633 113),Z6248,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3517,(R Z6907 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z161,Z3773,(R Z7119 u94 94),Z161⟩,⟨Z976,Z4895,Z976,Z976⟩,⟨Z2105,(R Z5786 u100 100),Z2105,Z2105⟩,⟨(R u118 (R u104 Z2897 104) 118),(R Z6492 u122 122),(R u118 (R u104 Z2897 104) 118),(R u118 (R u104 Z2897 104) 118)⟩⟩,⟨⟨(R Z376 u40 40),(R Z4062 u76 76),(R Z7257 u82 82),(R Z376 u40 40)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z5142 u32 32),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2326,Z6006,Z2326,Z2326⟩,⟨(R u127 Z3163 127),Z6690,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4426 u32 32),(R (R Z7511 u88 88) u122 122),(R Z589 u44 44)⟩,⟨Z1453,(R Z5276 u100 100),Z1453,Z1453⟩,⟨(R u108 Z2492 108),Z6131,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3328,Z6814,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z748 79),Z4710,Z7742,(R u79 Z748 79)⟩,⟨Z1810,(R Z5616 u100 100),Z1810,Z1810⟩,⟨Z2667,(R Z6294 u88 88),Z2667,Z2667⟩,⟨Z3579,(R Z6953 u88 88),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,Z6972,(R u1 Z5 1)⟩,⟨(R u79 Z753 79),Z4720,Z7756,(R u79 Z753 79)⟩,⟨(R Z1815 u100 100),(R Z5655 u32 32),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2672,Z6314,Z2672,Z2672⟩⟩,⟨⟨Z179,Z3800,Z7128,Z179⟩,⟨Z981,(R (R Z4910 u32 32) u76 76),Z981,Z981⟩,⟨Z2113,Z5821,Z2113,Z2113⟩,⟨(R u49 Z2921 49),(R Z6499 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4080 u32 32) u76 76),(R Z7268 u82 82),(R u104 Z383 104)⟩,⟨(R Z1257 u26 26),(R Z5147 u32 32),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2338,Z6015,Z2338,Z2338⟩,⟨Z3177,(R Z6700 u122 122),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z621 15),Z4452,(R Z7522 u88 88),(R u15 Z621 15)⟩,⟨Z1473,Z5293,Z1473,Z1473⟩,⟨(R u108 Z2499 108),Z6139,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3357,Z6821,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3652,Z7001,(R u65 Z30 65)⟩,⟨(R u79 Z794 79),Z4765,(R Z7839 u122 122),(R u79 Z794 79)⟩,⟨Z1891,(R (R Z5712 u32 32) u100 100),Z1891,Z1891⟩,⟨(R u49 Z2718 49),(R Z6363 u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3861,(R Z7171 u122 122),(R u65 Z227 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4980 u32 32) u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2145,Z5853,Z2145,Z2145⟩,⟨(R Z2990 u26 26),Z6547,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4146 u32 32),(R Z7312 u88 88),(R u65 Z440 65)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z5187,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R u38 Z2357 38),Z6042,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3241 63),(R Z6731 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z671,(R (R Z4516 u32 32) u100 100),Z7589,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5432 u32 32),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),(R (R Z6179 u82 82) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3433,(R Z6847 u122 122),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3701,(R Z7047 u82 82),(R u65 Z65 65)⟩,⟨Z934,Z4811,Z934,Z934⟩,⟨(R (R (R u38 Z1950 38) u40 40) u54 54),(R Z5736 u32 32),(R (R (R u38 Z1950 38) u40 40) u54 54),(R (R (R u38 Z1950 38) u40 40) u54 54)⟩,⟨(R u118 (R Z2800 u102 102) 118),(R (R Z6399 u88 88) u122 122),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R u86 Z290 86),Z3884,(R (R Z7203 u82 82) u88 88),(R u86 Z290 86)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R Z5032 u76 76),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2189,Z5919,Z2189,Z2189⟩,⟨Z3071,Z6580,Z3071,Z3071⟩⟩,⟨⟨(R Z485 u26 26),(R Z4216 u100 100),(R Z7376 u122 122),(R Z485 u26 26)⟩,⟨Z1381,Z5239,Z1381,Z1381⟩,⟨Z2381,Z6072,Z2381,Z2381⟩,⟨(R u127 Z3261 127),(R Z6756 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z704,(R Z4550 u32 32),Z7656,Z704⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5469 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,(R Z6218 u82 82),Z2594,Z2594⟩,⟨Z3488,(R Z6887 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3749,(R Z7091 u88 88),(R u65 Z127 65)⟩,⟨Z964,(R Z4857 u32 32),Z964,Z964⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z5752 u32 32),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨Z2855,Z6459,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z344 79),(R Z4012 u100 100),(R (R Z7237 u82 82) u122 122),(R u79 Z344 79)⟩,⟨(R Z1177 u88 88),Z5070,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5982,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3124,Z6620,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z551 79),Z4342,Z7457,(R u79 Z551 79)⟩,⟨(R u90 Z1424 90),(R Z5263 u32 32),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6108,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3298 127),(R Z6793 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4648,(R (R Z7704 u94 94) u122 122),(R u15 Z732 15)⟩,⟨Z1770,(R (R Z5598 u32 32) u100 100),Z1770,Z1770⟩,⟨Z2647,Z6262,Z2647,Z2647⟩,⟨Z3546,(R Z6914 u82 82),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,Z6978,(R u1 Z18 1)⟩,⟨Z758,(R Z4733 u76 76),(R Z7767 u122 122),Z758⟩,⟨Z1828,(R Z5659 u32 32),Z1828,Z1828⟩,⟨Z2682,Z6327,Z2682,Z2682⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3829,(R Z7136 u122 122),(R (R Z191 u76 76) u100 100)⟩,⟨Z985,(R Z4924 u76 76),Z985,Z985⟩,⟨Z2125,Z5828,Z2125,Z2125⟩,⟨(R u113 Z2953 113),(R Z6519 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4100 u76 76),(R Z7280 u82 82),(R u104 Z394 104)⟩,⟨(R u90 Z1264 90),(R Z5154 u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2343,(R Z6026 u122 122),Z2343,Z2343⟩,⟨(R Z3198 u54 54),Z6713,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z633 15),Z4464,(R Z7528 u88 88),(R u15 Z633 15)⟩,⟨Z1493,Z5297,Z1493,Z1493⟩,⟨(R u49 Z2514 49),Z6153,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3392,(R Z6828 u122 122),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,Z7013,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4773 u32 32),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1913,(R (R Z5716 u32 32) u100 100),Z1913,Z1913⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6368 u88 88),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u65 Z238 65),Z3866,(R Z7178 u82 82),(R u65 Z238 65)⟩,⟨Z1023,(R (R (R Z5002 u32 32) u76 76) u100 100),Z1023,Z1023⟩,⟨Z2155,Z5863,Z2155,Z2155⟩,⟨(R u63 Z3025 63),Z6556,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4168,(R Z7332 u94 94),(R u65 Z449 65)⟩,⟨Z1350,Z5209,Z1350,Z1350⟩,⟨Z2361,Z6050,Z2361,Z2361⟩,⟨(R u127 Z3248 127),Z6739,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z682,(R Z4528 u32 32),Z7606,Z682⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5443 u32 32),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),(R (R Z6190 u82 82) u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3439,(R Z6855 u122 122),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3716,Z7056,(R Z87 u82 82)⟩,⟨Z940,Z4835,Z940,Z940⟩,⟨(R u104 Z2004 104),(R Z5740 u32 32),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2815 63),Z6414,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3922,(R (R Z7209 u82 82) u88 88),(R u15 Z305 15)⟩,⟨Z1132,(R Z5043 u76 76),Z1132,Z1132⟩,⟨(R u108 Z2218 108),Z5956,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3086,Z6590,Z3086,Z3086⟩⟩,⟨⟨(R u90 Z502 90),Z4238,(R Z7398 u88 88),(R u90 Z502 90)⟩,⟨Z1390,Z5244,Z1390,Z1390⟩,⟨Z2390,Z6086,Z2390,Z2390⟩,⟨(R u63 Z3266 63),(R (R Z6763 u82 82) u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z712,(R Z4568 u100 100),Z7674,Z712⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5484,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),(R (R Z6231 u82 82) u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3495,Z6895,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z139,Z3760,(R Z7107 u94 94),Z139⟩,⟨Z969,(R Z4866 u100 100),Z969,Z969⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z5772 u100 100),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R (R Z2882 u40 40) u54 54),Z6470,(R (R Z2882 u40 40) u54 54),(R (R Z2882 u40 40) u54 54)⟩⟩,⟨⟨Z354,Z4034,(R (R Z7245 u82 82) u94 94),Z354⟩,⟨Z1188,(R Z5092 u100 100),Z1188,Z1188⟩,⟨Z2295,Z5990,Z2295,Z2295⟩,⟨(R u63 Z3137 63),Z6659,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4356,(R Z7493 u88 88),(R Z562 u76 76)⟩,⟨(R u90 Z1431 90),(R Z5267 u32 32),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2454,(R Z6115 u88 88),Z2454,Z2454⟩,⟨Z3317,(R Z6797 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z741 15),Z4678,(R Z7727 u94 94),(R u15 Z741 15)⟩,⟨Z1786,(R Z5603 u32 32),Z1786,Z1786⟩,⟨Z2657,Z6278,Z2657,Z2657⟩,⟨Z3553,Z6928,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R Z6986 u94 94),(R u65 Z22 65)⟩,⟨(R u15 Z763 15),(R (R Z4741 u76 76) u100 100),Z7783,(R u15 Z763 15)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5669 u100 100),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z2694 u100 100),(R Z6347 u122 122),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3842,(R Z7144 u122 122),(R u1 Z200 1)⟩,⟨Z989,(R Z4934 u76 76),Z989,Z989⟩,⟨Z2133,Z5840,Z2133,Z2133⟩,⟨(R Z2961 u122 122),(R (R Z6530 u94 94) u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4112 u76 76),(R (R Z7291 u82 82) u122 122),(R u1 Z411 1)⟩,⟨(R u90 Z1271 90),Z5174,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2348,Z6031,Z2348,Z2348⟩,⟨(R u118 Z3211 118),(R Z6720 u94 94),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u79 Z647 79),Z4484,(R (R Z7538 u88 88) u122 122),(R u79 Z647 79)⟩,⟨(R Z1497 u94 94),Z5305,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2525 113),Z6159,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3397,(R Z6835 u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3672,Z7031,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4783,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1922 u102 102),(R Z5728 u32 32),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2743 113),(R Z6378 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u38 Z251 38),Z3875,(R Z7184 u82 82),(R u38 Z251 38)⟩,⟨(R Z1048 u22 22),(R (R Z5007 u32 32) u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 Z2166 108),Z5870,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3050 127),(R Z6566 u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z459,Z4184,(R Z7349 u94 94),Z459⟩,⟨Z1363,Z5214,Z1363,Z1363⟩,⟨(R u38 Z2365 38),Z6062,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3252 127),(R Z6747 u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z689,(R Z4538 u32 32),(R Z7634 u94 94),Z689⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5456 u32 32),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2544 49),(R Z6196 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3455,(R Z6862 u122 122),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,(R Z7067 u122 122),(R u1 Z92 1)⟩,⟨Z950,Z4846,Z950,Z950⟩,⟨(R u104 Z2010 104),(R Z5744 u32 32),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2837 127),Z6436,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3982,(R Z7217 u82 82),(R u15 Z320 15)⟩,⟨Z1141,Z5060,Z1141,Z1141⟩,⟨(R u108 Z2225 108),(R Z5964 u82 82),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3105 108),(R Z6600 u122 122),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z507 u76 76),Z4248,Z7426,(R Z507 u76 76)⟩,⟨Z1402,(R Z5248 u100 100),Z1402,Z1402⟩,⟨(R Z2398 u102 102),Z6091,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3272 63),Z6775,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4584 u100 100),(R Z7688 u94 94),(R Z720 u94 94)⟩,⟨(R u38 Z1725 38),Z5492,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u113 Z2623 113),Z6242,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3501,(R Z6901 u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z158,Z3764,Z7114,Z158⟩,⟨Z973,Z4888,Z973,Z973⟩,⟨Z2095,(R Z5783 u100 100),Z2095,Z2095⟩,⟨(R u118 Z2886 118),Z6482,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z370,Z4048,(R Z7253 u82 82),Z370⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5138 u32 32) u100 100),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2313,Z5998,Z2313,Z2313⟩,⟨(R u127 Z3153 127),Z6664,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z586,Z4364,(R Z7504 u88 88),Z586⟩,⟨(R Z1445 u76 76),(R Z5273 u100 100),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R Z2478 u40 40),(R Z6125 u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3324,(R (R Z6805 u88 88) u122 122),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z745 79),Z4692,Z7735,(R u79 Z745 79)⟩,⟨Z1791,(R Z5607 u32 32),Z1791,Z1791⟩,⟨Z2664,(R Z6290 u122 122),Z2664,Z2664⟩,⟨Z3572,(R Z6949 u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,Z6992,(R u65 Z26 65)⟩,⟨(R u79 Z787 79),Z4753,Z7805,(R u79 Z787 79)⟩,⟨(R u38 Z1874 38),Z5694,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2698 u100 100),(R Z6354 u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3854,Z7159,(R u1 Z213 1)⟩,⟨Z1006,(R (R Z4956 u76 76) u100 100),Z1006,Z1006⟩,⟨Z2141,Z5847,Z2141,Z2141⟩,⟨Z2977,Z6538,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z421 1),Z4124,(R Z7308 u88 88),(R u1 Z421 1)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),Z5183,(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R u38 Z2353 38),(R Z6036 u82 82),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3234 63),Z6725,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4508,(R Z7554 u88 88),(R u79 Z658 79)⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),Z5309,(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,⟨(R u113 Z2529 113),(R Z6170 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3417,Z6840,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3683,(R (R Z7039 u82 82) u88 88),(R u1 Z44 1)⟩,⟨(R Z888 u26 26),(R Z4803 u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u38 Z1933 38),(R Z5732 u32 32),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u118 (R u86 Z2788 86) 118),(R Z6388 u88 88),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨(R u86 Z276 86),Z3880,(R Z7192 u82 82),(R u86 Z276 86)⟩,⟨(R u86 Z1057 86),(R (R Z5011 u32 32) u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u108 Z2175 108),Z5891,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3061 127),Z6571,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4206,Z7359,(R Z480 u26 26)⟩,⟨Z1370,Z5220,Z1370,Z1370⟩,⟨Z2371,Z6067,Z2371,Z2371⟩,⟨(R u127 Z3257 127),(R Z6752 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z693,(R Z4543 u32 32),Z7646,Z693⟩,⟨Z1659,(R Z5460 u32 32),Z1659,Z1659⟩,⟨(R u49 Z2551 49),(R Z6203 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3463,Z6878,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3738,(R (R Z7084 u88 88) u94 94),(R u65 Z116 65)⟩,⟨Z960,(R Z4853 u32 32),Z960,Z960⟩,⟨(R u104 Z2065 104),(R Z5748 u32 32),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2847 127),Z6454,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4000,(R Z7228 u82 82),(R u79 Z335 79)⟩,⟨Z1167,Z5066,Z1167,Z1167⟩,⟨(R u108 Z2274 108),(R Z5974 u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3115,Z6615,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z519 15),Z4322,Z7449,(R u15 Z519 15)⟩,⟨(R (R Z1416 u26 26) u32 32),(R (R Z5258 u32 32) u100 100),(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6102 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3294 127),Z6784,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4632,(R Z7694 u94 94),(R u15 Z727 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5506,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2634 113),(R Z6250 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3519,(R Z6908 u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z162,Z3774,(R Z7120 u94 94),Z162⟩,⟨Z977,Z4898,Z977,Z977⟩,⟨Z2107,(R Z5787 u100 100),Z2107,Z2107⟩,⟨(R u118 (R u104 Z2899 104) 118),(R Z6494 u94 94),(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4064 u76 76),(R Z7259 u82 82),(R Z377 u40 40)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5143 u32 32),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2327,Z6007,Z2327,Z2327⟩,⟨(R u127 Z3164 127),Z6691,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4428 u32 32),(R (R Z7512 u88 88) u94 94),(R Z590 u44 44)⟩,⟨Z1454,Z5287,Z1454,Z1454⟩,⟨(R u108 Z2493 108),Z6132,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3335,(R Z6817 u122 122),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z749 79),Z4712,Z7744,(R u79 Z749 79)⟩,⟨Z1811,Z5635,Z1811,Z1811⟩,⟨Z2668,(R Z6295 u88 88),Z2668,Z2668⟩,⟨Z3585,(R Z6955 u88 88),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3596,Z6973,(R u1 Z7 1)⟩,⟨(R u79 Z754 79),Z4724,(R Z7758 u122 122),(R u79 Z754 79)⟩,⟨Z1817,(R Z5656 u32 32),Z1817,Z1817⟩,⟨Z2673,Z6316,Z2673,Z2673⟩⟩,⟨⟨(R Z188 u76 76),Z3823,Z7131,(R Z188 u76 76)⟩,⟨Z982,(R (R Z4911 u76 76) u100 100),Z982,Z982⟩,⟨Z2115,Z5823,Z2115,Z2115⟩,⟨(R u49 Z2926 49),(R Z6502 u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4084 u76 76) u100 100),(R Z7269 u82 82),(R u104 Z386 104)⟩,⟨(R Z1259 u26 26),(R Z5150 u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2340,Z6016,Z2340,Z2340⟩,⟨Z3184,(R Z6706 u122 122),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z622 15),Z4454,(R Z7523 u88 88),(R u15 Z622 15)⟩,⟨Z1490,Z5294,Z1490,Z1490⟩,⟨(R u49 Z2509 49),Z6140,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3359,Z6823,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3654,Z7005,(R u65 Z32 65)⟩,⟨(R Z810 u76 76),Z4769,(R Z7841 u122 122),(R Z810 u76 76)⟩,⟨Z1897,(R (R Z5713 u32 32) u100 100),Z1897,Z1897⟩,⟨(R u49 Z2719 49),(R Z6364 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3862,(R (R Z7174 u82 82) u88 88),(R u65 Z232 65)⟩,⟨(R Z1020 u82 82),(R Z4987 u76 76),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2146,Z5857,Z2146,Z2146⟩,⟨(R Z2991 u26 26),Z6548,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4148 u32 32),(R Z7316 u88 88),(R u65 Z441 65)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z5188,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2358,Z6043,Z2358,Z2358⟩,⟨(R u63 Z3244 63),Z6736,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z676,(R Z4522 u32 32),Z7591,Z676⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5433 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6182 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3434,Z6848,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3703,(R Z7049 u82 82),(R u65 Z66 65)⟩,⟨Z935,Z4812,Z935,Z935⟩,⟨Z1977,(R Z5737 u32 32),Z1977,Z1977⟩,⟨Z2806,(R (R Z6400 u88 88) u122 122),Z2806,Z2806⟩⟩,⟨⟨(R Z295 u102 102),Z3885,(R (R (R Z7204 u82 82) u88 88) u94 94),(R Z295 u102 102)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R Z5038 u76 76),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨(R Z2212 u44 44),Z5943,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3073,Z6586,Z3073,Z3073⟩⟩,⟨⟨(R u90 Z491 90),Z4224,Z7385,(R u90 Z491 90)⟩,⟨Z1382,Z5241,Z1382,Z1382⟩,⟨Z2384,Z6078,Z2384,Z2384⟩,⟨(R u127 Z3263 127),(R Z6758 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z706,(R Z4552 u32 32),Z7657,Z706⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5470 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2595 49),(R Z6220 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3489,Z6889,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R Z7092 u88 88),(R u65 Z128 65)⟩,⟨Z965,(R Z4858 u32 32),Z965,Z965⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z5769 u100 100),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨Z2859,Z6460,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z346 79),Z4020,(R (R Z7238 u82 82) u94 94),(R u79 Z346 79)⟩,⟨(R Z1179 u88 88),Z5071,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z5984,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u63 Z3126 63),(R Z6626 u122 122),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4348,Z7458,(R u79 Z555 79)⟩,⟨Z1425,(R Z5264 u32 32),Z1425,Z1425⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6110,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3299 127),(R Z6794 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4661,(R (R Z7711 u94 94) u122 122),(R u15 Z735 15)⟩,⟨Z1773,(R Z5600 u32 32),Z1773,Z1773⟩,⟨Z2653,Z6264,Z2653,Z2653⟩,⟨Z3547,(R (R Z6916 u82 82) u122 122),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z6979,(R u65 Z19 65)⟩,⟨(R u15 Z759 15),(R Z4734 u76 76),Z7770,(R u15 Z759 15)⟩,⟨Z1834,(R Z5660 u32 32),Z1834,Z1834⟩,⟨Z2684,Z6334,Z2684,Z2684⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3830,Z7139,(R (R Z192 u76 76) u100 100)⟩,⟨Z986,(R (R Z4926 u32 32) u76 76),Z986,Z986⟩,⟨Z2128,Z5830,Z2128,Z2128⟩,⟨(R u113 Z2955 113),(R Z6520 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4104 u76 76),(R (R Z7282 u82 82) u122 122),(R u104 Z397 104)⟩,⟨(R u90 Z1265 90),(R Z5155 u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2344,(R Z6027 u122 122),Z2344,Z2344⟩,⟨(R Z3199 u54 54),(R Z6714 u82 82),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u15 Z634 15),Z4468,(R (R Z7530 u88 88) u122 122),(R u15 Z634 15)⟩,⟨(R Z1494 u94 94),Z5299,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2515 49),Z6155,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3393,(R Z6829 u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,Z7023,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4774 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1918 u102 102),(R Z5725 u32 32),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6370 u88 88),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u65 Z239 65),Z3868,(R Z7179 u82 82),(R u65 Z239 65)⟩,⟨Z1037,(R (R Z5004 u32 32) u76 76),Z1037,Z1037⟩,⟨Z2156,Z5864,Z2156,Z2156⟩,⟨(R u63 Z3037 63),Z6558,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4172,Z7333,(R u65 Z450 65)⟩,⟨Z1355,Z5210,Z1355,Z1355⟩,⟨(R u38 Z2362 38),Z6054,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3249 127),Z6740,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z683,(R Z4532 u32 32),Z7619,Z683⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5444 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2540 113),(R (R Z6191 u82 82) u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3451,Z6857,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3718,(R Z7057 u94 94),Z88⟩,⟨Z941,(R Z4838 u32 32),Z941,Z941⟩,⟨(R u104 Z2006 104),(R Z5741 u32 32),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2821 63),Z6416,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3942,(R (R Z7211 u82 82) u88 88),(R u15 Z308 15)⟩,⟨Z1133,(R Z5047 u76 76),Z1133,Z1133⟩,⟨(R u108 Z2219 108),Z5958,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3094 u44 44),Z6592,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z503,Z4240,Z7419,Z503⟩,⟨Z1392,Z5245,Z1392,Z1392⟩,⟨Z2393,Z6087,Z2393,Z2393⟩,⟨(R u63 Z3267 63),(R Z6765 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z715,(R Z4572 u100 100),(R Z7677 u122 122),Z715⟩,⟨Z1712,Z5486,Z1712,Z1712⟩,⟨(R u49 Z2610 49),(R (R Z6232 u82 82) u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,Z6897,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3761,Z7108,Z141⟩,⟨Z970,(R Z4867 u100 100),Z970,Z970⟩,⟨Z2083,(R Z5773 u100 100),Z2083,Z2083⟩,⟨(R (R Z2883 u40 40) u54 54),Z6472,(R (R Z2883 u40 40) u54 54),(R (R Z2883 u40 40) u54 54)⟩⟩,⟨⟨Z356,Z4036,(R Z7248 u82 82),Z356⟩,⟨Z1189,Z5099,Z1189,Z1189⟩,⟨Z2300,Z5992,Z2300,Z2300⟩,⟨(R u63 Z3140 63),Z6660,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z567,Z4358,(R (R Z7501 u88 88) u94 94),Z567⟩,⟨(R u90 Z1433 90),(R Z5269 u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6120,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3318,(R Z6798 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z742 79),Z4680,(R (R Z7729 u94 94) u122 122),(R u79 Z742 79)⟩,⟨Z1787,(R Z5604 u32 32),Z1787,Z1787⟩,⟨Z2658,Z6280,Z2658,Z2658⟩,⟨Z3555,Z6929,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R Z6988 u94 94),(R u65 Z23 65)⟩,⟨(R u15 Z765 15),(R Z4747 u76 76),Z7791,(R u15 Z765 15)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5670 u100 100),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2695,(R Z6350 u88 88),Z2695,Z2695⟩⟩,⟨⟨(R u1 Z201 1),Z3847,Z7146,(R u1 Z201 1)⟩,⟨Z990,(R Z4935 u76 76),Z990,Z990⟩,⟨Z2134,Z5843,Z2134,Z2134⟩,⟨Z2966,(R (R Z6531 u94 94) u122 122),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z414 1),(R Z4116 u76 76),(R Z7293 u88 88),(R u1 Z414 1)⟩,⟨Z1280,Z5175,Z1280,Z1280⟩,⟨(R u38 Z2350 38),Z6032,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u118 Z3217 118),Z6721,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u79 Z648 79),Z4496,(R Z7540 u88 88),(R u79 Z648 79)⟩,⟨Z1499,Z5306,Z1499,Z1499⟩,⟨(R u113 Z2526 113),Z6160,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3399,(R Z6836 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,(R Z7033 u122 122),(R u1 Z41 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z4800,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1923,(R Z5729 u32 32),Z1923,Z1923⟩,⟨(R u113 Z2744 113),(R Z6380 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3876,(R Z7185 u82 82),(R u38 Z256 38)⟩,⟨(R u86 Z1051 86),(R (R Z5008 u32 32) u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2167,Z5872,Z2167,Z2167⟩,⟨(R u127 Z3051 127),(R Z6567 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z460,Z4188,(R Z7350 u94 94),Z460⟩,⟨Z1364,Z5215,Z1364,Z1364⟩,⟨(R u38 Z2366 38),Z6063,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3253 127),(R Z6748 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z690,(R Z4540 u32 32),(R Z7640 u94 94),Z690⟩,⟨(R Z1655 u94 94),(R Z5457 u32 32),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2545 49),(R Z6198 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3456,Z6870,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3724,(R Z7071 u94 94),(R u1 Z101 1)⟩,⟨Z951,(R (R Z4849 u32 32) u100 100),Z951,Z951⟩,⟨(R u104 Z2013 104),(R Z5745 u32 32),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2840 127),Z6438,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3983,(R Z7221 u82 82),(R u79 Z328 79)⟩,⟨Z1148,(R Z5062 u32 32),Z1148,Z1148⟩,⟨Z2241,Z5966,Z2241,Z2241⟩,⟨Z3106,Z6606,Z3106,Z3106⟩⟩,⟨⟨Z512,Z4250,Z7430,Z512⟩,⟨Z1403,Z5250,Z1403,Z1403⟩,⟨(R Z2399 u102 102),Z6092,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3291 127),Z6776,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4588 u100 100),(R Z7689 u94 94),(R Z721 u94 94)⟩,⟨Z1736,Z5499,Z1736,Z1736⟩,⟨(R u113 Z2624 113),Z6244,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3505,(R Z6905 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z159,Z3765,Z7115,Z159⟩,⟨Z974,Z4890,Z974,Z974⟩,⟨Z2096,(R Z5784 u100 100),Z2096,Z2096⟩,⟨(R u118 (R u104 Z2888 104) 118),Z6483,(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩⟩,⟨⟨Z374,(R Z4052 u76 76),(R Z7254 u82 82),Z374⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z5140 u32 32),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2318,Z5999,Z2318,Z2318⟩,⟨(R u127 Z3154 127),(R Z6670 u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4366,(R Z7508 u88 88),(R Z587 u44 44)⟩,⟨Z1447,(R Z5274 u100 100),Z1447,Z1447⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6127 u94 94),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3325,Z6808,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z746 79),Z4696,Z7737,(R u79 Z746 79)⟩,⟨Z1808,(R Z5613 u100 100),Z1808,Z1808⟩,⟨Z2665,(R Z6291 u122 122),Z2665,Z2665⟩,⟨Z3575,(R Z6950 u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,Z6993,(R u65 Z27 65)⟩,⟨(R u79 Z788 79),(R Z4757 u32 32),Z7812,(R u79 Z788 79)⟩,⟨(R u38 Z1875 38),(R (R Z5709 u32 32) u100 100),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R Z2699 u100 100),(R Z6355 u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3858,(R Z7162 u122 122),(R u65 Z221 65)⟩,⟨Z1016,(R Z4958 u76 76),Z1016,Z1016⟩,⟨Z2142,Z5849,Z2142,Z2142⟩,⟨(R Z2987 u26 26),Z6539,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z426 1),Z4130,(R (R Z7309 u88 88) u94 94),(R u1 Z426 1)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z5184,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2354,Z6038,Z2354,Z2354⟩,⟨(R u63 Z3235 63),Z6727,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4512,(R (R Z7556 u88 88) u122 122),(R u79 Z659 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5310,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2530 113),(R Z6172 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3418,Z6842,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,(R Z7041 u82 82),(R u1 Z45 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4807,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u38 Z1942 38),(R Z5733 u32 32),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u118 (R u86 Z2792 86) 118),(R Z6390 u88 88),(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩⟩,⟨⟨(R u86 Z281 86),Z3881,(R Z7193 u82 82),(R u86 Z281 86)⟩,⟨(R u86 Z1059 86),(R (R Z5017 u76 76) u100 100),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u108 Z2177 108),(R Z5899 u88 88),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3062 127),Z6572,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4208,Z7366,(R Z482 u26 26)⟩,⟨Z1371,Z5221,Z1371,Z1371⟩,⟨Z2377,Z6068,Z2377,Z2377⟩,⟨(R u127 Z3258 127),(R (R Z6753 u82 82) u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z694,(R Z4544 u32 32),Z7648,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5461 u32 32),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6204 u82 82),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3464,(R Z6880 u122 122),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,(R Z7085 u88 88),(R u65 Z117 65)⟩,⟨Z961,(R Z4854 u32 32),Z961,Z961⟩,⟨(R u104 Z2066 104),(R Z5749 u32 32),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2849 127),Z6455,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4004,(R Z7232 u82 82),(R u79 Z340 79)⟩,⟨Z1168,Z5067,Z1168,Z1168⟩,⟨(R u108 Z2280 108),(R Z5975 u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u108 Z3116 108),Z6616,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z525 15),Z4324,Z7450,(R u15 Z525 15)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5260 u32 32),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6103 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3295 127),Z6785,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4636,(R (R Z7696 u94 94) u122 122),(R u15 Z728 15)⟩,⟨(R Z1762 u100 100),Z5507,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2635 113),Z6254,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3521,(R Z6909 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z164,Z3793,(R Z7122 u94 94),Z164⟩,⟨Z978,Z4901,Z978,Z978⟩,⟨Z2108,(R Z5788 u100 100),Z2108,Z2108⟩,⟨Z2912,(R Z6495 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R Z378 u40 40),(R Z4072 u76 76),(R Z7261 u82 82),(R Z378 u40 40)⟩,⟨Z1235,(R Z5144 u32 32),Z1235,Z1235⟩,⟨Z2328,Z6008,Z2328,Z2328⟩,⟨(R u127 Z3165 127),Z6692,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4432 u100 100),(R (R Z7513 u88 88) u94 94),(R Z591 u44 44)⟩,⟨Z1455,Z5288,Z1455,Z1455⟩,⟨(R u104 Z2494 104),Z6134,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3351,(R Z6818 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z750 79),Z4714,Z7745,(R u79 Z750 79)⟩,⟨(R Z1812 u100 100),Z5643,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2669,(R Z6306 u94 94),Z2669,Z2669⟩,⟨Z3589,(R Z6956 u88 88),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38460 ok38460)
