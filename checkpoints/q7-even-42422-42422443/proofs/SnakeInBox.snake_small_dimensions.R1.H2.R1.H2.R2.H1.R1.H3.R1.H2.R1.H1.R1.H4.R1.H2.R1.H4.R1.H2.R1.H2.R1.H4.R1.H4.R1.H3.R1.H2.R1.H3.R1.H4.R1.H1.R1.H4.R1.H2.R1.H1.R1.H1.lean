import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s32593 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 990899676335603768) (lf 57349)) (node (lf 1564827) (lf 9150666010240467468316) (lf 1564827) (lf 1564827)) (node (lf 1941725) (lf 122608834625572) (lf 1941725) (lf 1941725)) (node (lf 1974509) (lf 9003074032256896827400) (lf 1974509) (lf 1974509))) (node (node (lf 79791760533807327459983364) (lf 1080971122617221136) (lf 9003074065242245660740) (lf 79791760533807327459983364)) (node (lf 4093943821) (lf 9150485886046581620800) (lf 4093943821) (lf 4093943821)) (node (lf 135804250415315) (lf 108858027065400) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153058410315186392) (lf 8707908114877520871436) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1187977) (lf 1080973874818842696) (lf 1187977) (lf 1187977)) (node (lf 1405189058732695576) (lf 122609103093823) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 942187) (lf 118760812568650) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 891806189405683748) (lf 1958079) (lf 1958079))) (node (node (lf 7969714099905612644488) (lf 9297861658262689251352) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 98531217821732469624815622) (lf 1004418175020449804) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803273) (lf 666607515668217864) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309861) (lf 118758396362790) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335431) (lf 3260777) (lf 1098999263142838328) (lf 1335431)) (node (lf 10805813393) (lf 131953073193006) (lf 10805813393) (lf 10805813393)) (node (lf 13893165199) (lf 129755190755364) (lf 13893165199) (lf 13893165199)) (node (lf 16846315699) (lf 1044912086343516172) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033517067) (lf 864780749122306076) (lf 9002956974950468698186) (lf 5033517067)) (node (lf 1581231) (lf 927851480038883400) (lf 1581231) (lf 1581231)) (node (lf 119311374549144) (lf 122609103093820) (lf 119311374549144) (lf 119311374549144)) (node (lf 9298289549712696230074) (lf 81367887446036) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161240211) (lf 14631329882) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311931) (lf 122604673761288) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990819) (lf 1044950569250971730) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 14495973412) (lf 3162371) (lf 3162371))) (node (node (lf 12550627467) (lf 8043645190834743672856) (lf 12550627467) (lf 12550627467)) (node (lf 57729259970569) (lf 122605478903828) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 6272640657369000624136) (lf 16040943787) (lf 16040943787)) (node (lf 3424567) (lf 882798990016839722) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3342709) (lf 118761349333052) (lf 2483200005)) (node (lf 30239724199943) (lf 8855337975369133785142) (lf 30239724199943) (lf 30239724199943)) (node (lf 50033618214931) (lf 122610043371558) (lf 50033618214931) (lf 50033618214931)) (node (lf 1135043461982863588) (lf 9002776796880513089548) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1171471) (lf 13087653934) (lf 9003074085033454960744) (lf 1171471)) (node (lf 102816619585683) (lf 13825114190) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003407855819) (lf 945863680263340100) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719085) (lf 972885281584218132) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537312389) (lf 95667175669776) (lf 10537312389) (lf 10537312389)) (node (lf 1564847) (lf 1004423672310235144) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 134154915668084) (lf 16443613413) (lf 16443613413)) (node (lf 3178765) (lf 990899676335603748) (lf 3178765) (lf 3178765))) (node (node (lf 86322065875085) (lf 9298140881439586730008) (lf 86322065875085) (lf 86322065875085)) (node (lf 128106595131529) (lf 945837291984273428) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484325) (lf 1044909887320424456) (lf 16980484325) (lf 16980484325)) (node (lf 3506497) (lf 8560181056392919564330) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764917767) (lf 3441023) (lf 9002902928456405270596) (lf 4764917767)) (node (lf 3959808043) (lf 8855301948771138011194) (lf 3959808043) (lf 3959808043)) (node (lf 64327135158341) (lf 1062954526829281322) (lf 64327135158341) (lf 64327135158341)) (node (lf 70926621122665) (lf 1062926485121630220) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1187857) (lf 963872585778118714) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 1117024657037197396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839492372788973043740) (lf 945864779774967878) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 974943) (lf 8560280123490093989908) (lf 974943) (lf 974943))) (node (node (lf 14429905047) (lf 981863889644453904) (lf 14429905047) (lf 14429905047)) (node (lf 1663171) (lf 1004393985764278284) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 1099008064269221996) (lf 16577781927) (lf 16577781927)) (node (lf 3522841) (lf 120960775323684) (lf 3522841) (lf 3522841))) (node (node (lf 778273) (lf 105563585773596) (lf 778273) (lf 778273)) (node (lf 15772278987) (lf 122606686879780) (lf 15772278987) (lf 15772278987)) (node (lf 8855513644349823500462) (lf 8117459179931387346952) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3244363) (lf 9002902918560800620594) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 90119) (lf 3440987) (lf 118760543928376) (lf 90119)) (node (lf 1826967) (lf 102266258800686) (lf 1826967) (lf 1826967)) (node (lf 14832672909) (lf 115455096930340) (lf 14832672909) (lf 14832672909)) (node (lf 1990771) (lf 7231790286609372577804) (lf 1990771) (lf 1990771))) (node (node (lf 10268778631) (lf 837759151089598488) (lf 8707809067571555745862) (lf 10268778631)) (node (lf 1433647) (lf 9298086860234290741312) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 14496292920) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615675) (lf 81367887282196) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570207763) (lf 1080977173353726030) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550600218) (lf 630578720997998600) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 1044957722653294666) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 990885382684229668) (lf 8658067569) (lf 8658067569))) (node (node (lf 972865490711117960) (lf 6863008534118911098904) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 127008023109831) (lf 990868890211549196) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 8559955857719852957704) (lf 1925227) (lf 1925227)) (node (lf 3309863) (lf 972885282792177702) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3244397) (lf 891820483057057852) (lf 1597579)) (node (lf 12953329809) (lf 7084387493895012302902) (lf 12953329809) (lf 12953329809)) (node (lf 1974479) (lf 134148203995172) (lf 1974479) (lf 1974479)) (node (lf 112434676557187077582389332) (lf 747674507984289804) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13624254603) (lf 89620667334684) (lf 1062968273408983122) (lf 13624254603)) (node (lf 1974465) (lf 981894675970031688) (lf 1974465) (lf 1974465)) (node (lf 136354006106264) (lf 120952655151164) (lf 136354006106264) (lf 136354006106264)) (node (lf 68727329366109) (lf 1062930883168108564) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182728842672787832836) (lf 16107724912) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4362575901) (lf 1004410478170505224) (lf 4362575901) (lf 4362575901)) (node (lf 7852597349) (lf 1062972121699680338) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 107756703416356) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 9298023787849274884120) (lf 1286173) (lf 1286173)) (node (lf 110514274869385) (lf 122605479067668) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 765686707470549000) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359035) (lf 891806189405831210) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3506553) (lf 120960775323708) (lf 10000343173)) (node (lf 12282355879) (lf 981884780365381686) (lf 12282355879) (lf 12282355879)) (node (lf 102158438020455122562727954) (lf 1062954526560845862) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130803) (lf 76969840934924) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301723147) (lf 878304194132918326) (lf 5301723147) (lf 5301723147)) (node (lf 1999026) (lf 119860592590926) (lf 1999026) (lf 1999026)) (node (lf 8191345281055680184474) (lf 990899676537126980) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606975724) (lf 9002893894868871446548) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5838675991) (lf 8855256889685120040976) (lf 5838675991) (lf 5838675991)) (node (lf 96718788228421268288241696) (lf 1062924286098661384) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 1044957723861254236) (lf 1892455) (lf 1892455)) (node (lf 3408145) (lf 118760543928356) (lf 3408145) (lf 3408145))) (node (node (lf 121506840682645) (lf 9150666008041444212760) (lf 121506840682645) (lf 121506840682645)) (node (lf 128107668906121) (lf 990896931314827284) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960527) (lf 891787497708158984) (lf 7449960527) (lf 7449960527)) (node (lf 3195205) (lf 1062968270724628522) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208302727) (lf 878285499884830736) (lf 8117513256112264724548) (lf 11208302727)) (node (lf 129204361715851) (lf 113262180548666) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132995510293) (lf 1004411580500721714) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259417144) (lf 8117450174931155845132) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1224996691971784716) (lf 1116994973108994106) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 855784546461073558) (lf 131955757547606) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980353181) (lf 990900776048754758) (lf 16980353181) (lf 16980353181)) (node (lf 2105591) (lf 765703198936973348) (lf 2105591) (lf 2105591))) (node (node (lf 31338296188937) (lf 117657408552976) (lf 31338296188937) (lf 31338296188937)) (node (lf 11953868501719538221060) (lf 105012756152332) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 66527500755017) (lf 630578717038575624) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490077) (lf 1044956066809085988) (lf 3490077) (lf 3490077))) (node (node (lf 188431) (lf 9298059818845317169180) (lf 188431) (lf 188431)) (node (lf 129207314800843) (lf 105015306240036) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657386792662171752) (lf 972892977360420872) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3359055) (lf 1098997068280528946) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244381) (lf 118761349333048) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 7600959373956556062766) (lf 1318945) (lf 1318945)) (node (lf 61028197556295) (lf 14967046180) (lf 61028197556295) (lf 61028197556295)) (node (lf 7718199347) (lf 765688905285795852) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268844169) (lf 1080971123154092056) (lf 1062968272603676742) (lf 10268844169)) (node (lf 11745452199) (lf 1135012667535818816) (lf 11745452199) (lf 11745452199)) (node (lf 9076798002144061571222) (lf 127558314950712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599019) (lf 990873288056274964) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570453523) (lf 1597524) (lf 5570453523) (lf 5570453523)) (node (lf 138001260044443) (lf 105012487553032) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925351) (lf 1099000918181838922) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 97860561813540) (lf 8657969217) (lf 8657969217))) (node (node (lf 3959644171) (lf 8855256894083166552088) (lf 3959644171) (lf 3959644171)) (node (lf 7896134315035445444742) (lf 1044957718492545036) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255266891) (lf 882780298319003656) (lf 8255266891) (lf 8255266891)) (node (lf 3408175) (lf 990910676418134054) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1089541) (lf 3441009) (lf 1062957271447273532) (lf 1089541)) (node (lf 319523) (lf 7379562420672666271798) (lf 319523) (lf 319523)) (node (lf 1646737) (lf 122606687027238) (lf 1646737) (lf 1646737)) (node (lf 13724936103172250566740) (lf 765688906493804556) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 7453250302387237781643) (lf 13087506460) (lf 9003056058540317540434) (lf 7453250302387237781643)) (node (lf 11289920815357227327522) (lf 1135017065582329928) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 67626206978123) (lf 129755190755388) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658419804) (lf 945837291111677972) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10182981046450943836164) (lf 1135043456478969976) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11658900736126696767516) (lf 909801897895477256) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 7315693637) (lf 120960775348316) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 14496006180) (lf 3318163) (lf 3318163))) (node (node (lf 33537050976269) (lf 9150485864056349065240) (lf 33537050976269) (lf 33537050976269)) (node (lf 128107668906183) (lf 882810540257738772) (lf 128107668906183) (lf 128107668906183)) (node (lf 8389501029) (lf 8560054936911655288840) (lf 8389501029) (lf 8389501029)) (node (lf 3522875) (lf 990885382684377130) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 1044956066809086012) (lf 13221666949)) (node (lf 15503646887) (lf 119858981978166) (lf 15503646887) (lf 15503646887)) (node (lf 1089990970954113218) (lf 1099000915765919782) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880279) (lf 990868890009927692) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956871) (lf 12215148598) (lf 9731956871) (lf 9731956871)) (node (lf 1998996) (lf 14362001492) (lf 1998996) (lf 1998996)) (node (lf 1810525) (lf 1044957722250641476) (lf 1810525) (lf 1810525)) (node (lf 1153060609204256988) (lf 9002902902068126203924) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10268893331) (lf 9150422809263519252496) (lf 10268893331) (lf 10268893331)) (node (lf 140750441922720) (lf 1099000913752653832) (lf 140750441922720) (lf 140750441922720)) (node (lf 6912794663) (lf 1098999263142862940) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 1098987168514752548) (lf 3522833) (lf 3522833))) (node (node (lf 8117288054694580748428) (lf 819740899725983772) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 50033081278475) (lf 1044916484390510612) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194343) (lf 1062924286098374664) (lf 16175194343) (lf 16175194343)) (node (lf 3342661) (lf 118759201636402) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208417415) (lf 878301992559493136) (lf 1044953873959944260) (lf 11208417415)) (node (lf 1053944578863022218) (lf 117660227125306) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12544308438262509764628) (lf 1044932977064927282) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 141303956283625) (lf 972886380558991372) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 9731956873) (lf 981890282822516800) (lf 9731956873) (lf 9731956873)) (node (lf 9076653868811560468630) (lf 138553095848026) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 1044957722384859206) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 945847186716147748) (lf 2056439) (lf 2056439))) (node (node (lf 84122774184073) (lf 138548129792016) (lf 84122774184073) (lf 84122774184073)) (node (lf 1026930679425286276) (lf 882810539720867852) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196222757368004680) (lf 630578718380752904) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440927) (lf 1099005860212703268) (lf 3440927) (lf 3440927))) (node (node (lf 86441664369572614215221262) (lf 10469670940) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1941707) (lf 12818284580) (lf 1941707) (lf 1941707)) (node (lf 132507192107241) (lf 1044953869933412360) (lf 132507192107241) (lf 132507192107241)) (node (lf 3162451) (lf 107756703416376) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 120960775323704) (lf 1335429)) (node (lf 2214797329) (lf 113261375242286) (lf 2214797329) (lf 2214797329)) (node (lf 13893198023) (lf 127556167467044) (lf 13893198023) (lf 13893198023)) (node (lf 16443662515) (lf 891789696731217932) (lf 16443662515) (lf 16443662515))) (node (node (lf 1138699) (lf 819744752848519196) (lf 8707908146763358076998) (lf 1138699)) (node (lf 16040452263) (lf 136352327729216) (lf 16040452263) (lf 16040452263)) (node (lf 119311441666201) (lf 107758515421244) (lf 119311441666201) (lf 119311441666201)) (node (lf 16846315707) (lf 765693304540315668) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161191059) (lf 14362894422) (lf 14161191059) (lf 14161191059)) (node (lf 1126004372998013082) (lf 1004393985495842824) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990891) (lf 990907379560972370) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 1098976173398310948) (lf 17249018097) (lf 17249018097))) (node (node (lf 12550643867) (lf 8043618169236979400728) (lf 12550643867) (lf 12550643867)) (node (lf 1646665) (lf 1098955282677751820) (lf 1646665) (lf 1646665)) (node (lf 16846266603) (lf 990866690986508296) (lf 16846266603) (lf 16846266603)) (node (lf 3162419) (lf 7231925411090868355114) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630585349) (lf 3539313) (lf 1044943972181000252) (lf 4630585349)) (node (lf 1400995) (lf 9150449851752004452406) (lf 1400995) (lf 1400995)) (node (lf 50033618231379) (lf 1004411579695415334) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 972870987395973132) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537246859) (lf 878301994572759086) (lf 1062977069904658536) (lf 10537246859)) (node (lf 12282388627) (lf 136352864600136) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825607806998102042) (lf 891820484734795844) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 114852565098911132447113276) (lf 1062930883168141332) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10537312403) (lf 83572547584016) (lf 10537312403) (lf 10537312403)) (node (lf 516143) (lf 1004418174752014344) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 127558315868264) (lf 6778560549) (lf 6778560549)) (node (lf 3211529) (lf 134148203708452) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280084) (lf 10201235480) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15638012101) (lf 1004411578487455764) (lf 15638012101) (lf 15638012101)) (node (lf 16980484331) (lf 882780298319167496) (lf 16980484331) (lf 16980484331)) (node (lf 3375425) (lf 972885283060613162) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1543577607) (lf 3506557) (lf 7748524331441874059332) (lf 1543577607)) (node (lf 15637733513) (lf 9150666024534118629430) (lf 15637733513) (lf 15637733513)) (node (lf 8929206034056095482002) (lf 1004411579963850794) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 891789696731414540) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222791) (lf 1135014320695902262) (lf 11745222791) (lf 11745222791)) (node (lf 31339772698647) (lf 1135026961187029076) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725718556701) (lf 1098986069003329604) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007735) (lf 8707809040083765051412) (lf 1007735) (lf 1007735))) (node (node (lf 12282159251) (lf 9150449830861283524624) (lf 12282159251) (lf 12282159251)) (node (lf 614467) (lf 105012755988492) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 1062977070374420584) (lf 15638257831) (lf 15638257831)) (node (lf 3326229) (lf 990907372917112868) (lf 3326229) (lf 3326229))) (node (node (lf 990879889489035404) (lf 8855274910680699322396) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12175328513094792527882) (lf 1062972117538930708) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943791) (lf 8117450172732132589576) (lf 16040943791) (lf 16040943791)) (node (lf 3293511) (lf 1098976173398392882) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122313) (lf 900809545336029200) (lf 8707854102468317904964) (lf 1122313)) (node (lf 7315218469) (lf 9298276008120105762874) (lf 7315218469) (lf 7315218469)) (node (lf 12618104422856248672326) (lf 107764957872184) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9445854497302812360920) (lf 990910674673303564) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 9731940489) (lf 1135012670153392192) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023577) (lf 9298276037806919712880) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827023) (lf 1098987168514957382) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 801734195516096548) (lf 2023663) (lf 2023663))) (node (node (lf 119307817394325) (lf 7084252369413516525592) (lf 119307817394325) (lf 119307817394325)) (node (lf 47834057990151) (lf 1004411577950584844) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257865) (lf 972854494452875272) (lf 15638257865) (lf 15638257865)) (node (lf 3178789) (lf 7305676356389798494246) (lf 3178789) (lf 3178789))) (node (node (lf 1564833) (lf 119857237147676) (lf 1564833) (lf 1564833)) (node (lf 15906463885) (lf 107758515421220) (lf 15906463885) (lf 15906463885)) (node (lf 1974511) (lf 8707854069482969071624) (lf 1974511) (lf 1974511)) (node (lf 3342675) (lf 891820483057057848) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 90117) (lf 3490135) (lf 1044942872669356088) (lf 90117)) (node (lf 1826971) (lf 9298275991627431346204) (lf 1826971) (lf 1826971)) (node (lf 1810573) (lf 111057050353700) (lf 1810573) (lf 1810573)) (node (lf 17248952553) (lf 666609713080860684) (lf 17248952553) (lf 17248952553))) (node (node (lf 9740205138888510980100) (lf 1134996725959720976) (lf 972888583474593862) (lf 9740205138888510980100)) (node (lf 7315365925) (lf 9298059838636526469184) (lf 7315365925) (lf 7315365925)) (node (lf 119311441748119) (lf 122608834625592) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153058410180968664) (lf 9003074034455920082956) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1319057) (lf 1135017070347386952) (lf 1319057) (lf 1319057)) (node (lf 1531963) (lf 122609640030271) (lf 1531963) (lf 1531963)) (node (lf 876579) (lf 122610043666506) (lf 876579) (lf 876579)) (node (lf 9445859000902036996286) (lf 909820588183601188) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 972865490711134356) (lf 7084333434206809341976) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 98531217821735768159698950) (lf 118760074739724) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712081641) (lf 7231790284410349322248) (lf 16712081641) (lf 16712081641)) (node (lf 3326245) (lf 990883183661121574) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597575) (lf 3309929) (lf 1062977062656868408) (lf 1597575)) (node (lf 12953329821) (lf 136351119769646) (lf 12953329821) (lf 12953329821)) (node (lf 16040714383) (lf 129749620613156) (lf 16040714383) (lf 16040714383)) (node (lf 16309182643) (lf 1062926485121433612) (lf 16309182643) (lf 16309182643))) (node (node (lf 9597722763) (lf 900805692213190684) (lf 9003002010946742485066) (lf 9597722763)) (node (lf 1433745) (lf 8043708267617806041160) (lf 1433745) (lf 1433745)) (node (lf 136354006220952) (lf 115461539381308) (lf 136354006220952) (lf 136354006220952)) (node (lf 2072701) (lf 882786895388934164) (lf 2072701) (lf 2072701))) (node (node (lf 14161436819) (lf 1080983770423492698) (lf 14161436819) (lf 14161436819)) (node (lf 4094124061) (lf 122604673794056) (lf 4094124061) (lf 4094124061)) (node (lf 8929278100447367282850) (lf 1044957723190165586) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 127550328602660) (lf 3187075) (lf 3187075))) (node (node (lf 14698111115) (lf 105563317338136) (lf 14698111115) (lf 14698111115)) (node (lf 13490512069) (lf 1004393986301149204) (lf 13490512069) (lf 13490512069)) (node (lf 16846250187) (lf 972868788104249352) (lf 16846250187) (lf 16846250187)) (node (lf 3277113) (lf 118758664765482) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 990907372917112892) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 9150485880549023481910) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 102158438020456222141603906) (lf 1004423674323501094) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147479) (lf 801717703244398604) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973575) (lf 1080971124630487086) (lf 1140973575) (lf 1140973575)) (node (lf 8929061901273685835922) (lf 1117005965339295822) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410684874907) (lf 1004418178778546244) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719069) (lf 8117450179329202356244) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 702645114753925252) (lf 7084369458605781860368) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1581121) (lf 1044940126038065160) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 134154915053663) (lf 15906676933) (lf 15906676933)) (node (lf 3244301) (lf 1044942872669356068) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230805) (lf 131951596797976) (lf 121506572230805) (lf 121506572230805)) (node (lf 15638143177) (lf 1004418175557320724) (lf 15638143177) (lf 15638143177)) (node (lf 1135039063399416036) (lf 1062924286098341896) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522881) (lf 8707755008982864412714) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4765048839) (lf 3506559) (lf 972888583340376132) (lf 4765048839)) (node (lf 90068884532267569981440010) (lf 9150449853951027707962) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 46734814781461) (lf 1062972119015325738) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306077753) (lf 1098955282677465100) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9346855575561) (lf 12483584058) (lf 9346855575561) (lf 9346855575561)) (node (lf 100617327796375) (lf 1135039055815114836) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353243) (lf 1004418178912763974) (lf 16980353243) (lf 16980353243)) (node (lf 909407) (lf 9003001981259928535060) (lf 909407) (lf 909407))) (node (node (lf 7896026202252887867526) (lf 9664364560) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1728707) (lf 860280996711710732) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 1099008059235991647) (lf 15503777959) (lf 15503777959)) (node (lf 3391773) (lf 127557845188644) (lf 3391773) (lf 3391773))) (node (node (lf 221207) (lf 8855301932278463594524) (lf 221207) (lf 221207)) (node (lf 13893197963) (lf 105014769303588) (lf 13893197963) (lf 13893197963)) (node (lf 1974385) (lf 8707754990291166740488) (lf 1974385) (lf 1974385)) (node (lf 3260747) (lf 9002920932959310135346) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 155655) (lf 3490139) (lf 1044943972181000248) (lf 155655)) (node (lf 1564815) (lf 7379562416274619760686) (lf 1564815) (lf 1564815)) (node (lf 15906611341) (lf 122609640030244) (lf 15906611341) (lf 15906611341)) (node (lf 7852679251) (lf 972858892767887372) (lf 7852679251) (lf 7852679251))) (node (node (lf 13490004103) (lf 878304192119652376) (lf 9002956972751445442630) (lf 13490004103)) (node (lf 61026049810471) (lf 981890277923520576) (lf 61026049810471) (lf 61026049810471)) (node (lf 118211661586583) (lf 14967046200) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255266907) (lf 882786895388770324) (lf 8255266907) (lf 8255266907))) (node (node (lf 5570224147) (lf 1135020368882270286) (lf 5570224147) (lf 5570224147)) (node (lf 102816351084699) (lf 1004379691844468744) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 1062960569982378058) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 1044928579017981988) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269787) (lf 7379517368183718068248) (lf 1269787) (lf 1269787)) (node (lf 118211393151111) (lf 1004423672578670604) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 765686706262540296) (lf 7315742795) (lf 7315742795)) (node (lf 3326247) (lf 8707745999584586399782) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3285391) (lf 118760409694268) (lf 1335443)) (node (lf 864779649611399312) (lf 837769591886659638) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1695889) (lf 134155384815652) (lf 1695889) (lf 1695889)) (node (lf 13724936103172250681444) (lf 8707610877302113878028) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11476787339) (lf 107212853379100) (lf 1098997070428012626) (lf 11476787339)) (node (lf 1974417) (lf 13422461000) (lf 1974417) (lf 1974417)) (node (lf 1794139) (lf 122610311200828) (lf 1794139) (lf 1794139)) (node (lf 68727329366077) (lf 1098959680723943444) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 83418980732527781374738436) (lf 16644595832) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8389140541) (lf 891817738707189768) (lf 8389140541) (lf 8389140541)) (node (lf 7047258181) (lf 1098993770618060882) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 108856349261860) (lf 3260675) (lf 3260675))) (node (node (lf 33537051025421) (lf 900803493995544600) (lf 33537051025421) (lf 33537051025421)) (node (lf 14564270279) (lf 105013293056020) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 7231889363602151653384) (lf 1941613) (lf 1941613)) (node (lf 3391803) (lf 909820588183748650) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3539321) (lf 127557845188668) (lf 13221568645)) (node (lf 11745419399) (lf 12214501430) (lf 11745419399) (lf 11745419399)) (node (lf 102158438020456222074355730) (lf 1062940778773078054) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130791) (lf 882782497342423052) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301723143) (lf 864791194952532022) (lf 5301723143) (lf 5301723143)) (node (lf 16376021140) (lf 131955220676686) (lf 16376021140) (lf 16376021140)) (node (lf 9224371956933029675162) (lf 1004423676336767044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975708) (lf 972886381095862292) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3691175955) (lf 9150404794865009737744) (lf 3691175955) (lf 3691175955)) (node (lf 11806492703664705601568) (lf 1062972116733624328) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274567) (lf 1062970465587028060) (lf 7047274567) (lf 7047274567)) (node (lf 3440913) (lf 990900775847247908) (lf 3440913) (lf 3440913))) (node (node (lf 121506840682637) (lf 9298275989428408090648) (lf 121506840682637) (lf 121506840682637)) (node (lf 8560262138234951729288) (lf 990873288258060308) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960495) (lf 118756383096840) (lf 7449960495) (lf 7449960495)) (node (lf 3227973) (lf 8707854088174666743850) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355786375) (lf 734172510832263184) (lf 8560235113882099269700) (lf 13355786375)) (node (lf 837765199679471754) (lf 9298086856935755857978) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327672045589) (lf 1004418177570586674) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775554793) (lf 8560172032700990390284) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1224996691971784712) (lf 1135009371618508858) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1107989974220161190) (lf 138552827412566) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 138553297944732) (lf 1004423676470984774) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105583) (lf 91263491948580) (lf 2105583) (lf 2105583))) (node (node (lf 10330320810210796666888) (lf 119856431841296) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11953940559313576148996) (lf 122604942196748) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642313) (lf 6124949611188743929864) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522845) (lf 1062970465587003428) (lf 3522845) (lf 3522845))) (node (node (lf 778263) (lf 113260167282716) (lf 778263) (lf 778263)) (node (lf 8634058124478159274122) (lf 122607492284452) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200723052) (lf 8117513223126915891208) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3440975) (lf 9003001997752602951730) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1106053) (lf 3277149) (lf 990907372917112888) (lf 1106053)) (node (lf 2214830105) (lf 900815588623450158) (lf 2214830105) (lf 2214830105)) (node (lf 43435743043599) (lf 120959097602084) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 76969572335628) (lf 16577896691) (lf 16577896691))) (node (node (lf 13490069641) (lf 1134996726496591896) (lf 1098997069622706246) (lf 13490069641)) (node (lf 11745452175) (lf 117660629778496) (lf 11745452175) (lf 11745452175)) (node (lf 9076798002144061472918) (lf 129749620613176) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599003) (lf 1062930883167944724) (lf 16980599003) (lf 16980599003))) (node (node (lf 10134659219) (lf 131954482479188) (lf 10134659219) (lf 10134659219)) (node (lf 855786745484361882) (lf 74773166325768) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990887) (lf 118761350226002) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 891810587452260388) (lf 17249050873) (lf 17249050873))) (node (node (lf 6107389979) (lf 9297978751853001097240) (lf 6107389979) (lf 6107389979)) (node (lf 8486430125394151096454) (lf 1062954524816015372) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181262891) (lf 891787497707962376) (lf 7181262891) (lf 7181262891)) (node (lf 3457327) (lf 1044953871946678310) (lf 3457327) (lf 3457327)))) (node (node (node (lf 872488965) (lf 3457393) (lf 1098986069003108412) (lf 872488965)) (node (lf 352291) (lf 864791189650931766) (lf 352291) (lf 352291)) (node (lf 1974417) (lf 105014501015590) (lf 1974417) (lf 1974417)) (node (lf 139104933028083) (lf 7231889365801174908940) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1155085) (lf 1080953531236483100) (lf 9003074072938827055186) (lf 1155085)) (node (lf 11289920813158002606098) (lf 117661166649416) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51133398212635) (lf 129749620613180) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672658419772) (lf 118757188403220) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10182981046451145187332) (lf 6715299469142098378768) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 532543) (lf 1004413776705437704) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 122610312216668) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 120952453562404) (lf 3326211) (lf 3326211))) (node (node (lf 51129237020685) (lf 9298059816646293913624) (lf 51129237020685) (lf 51129237020685)) (node (lf 119310502125705) (lf 882786897200971796) (lf 119310502125705) (lf 119310502125705)) (node (lf 13429788193594314408036) (lf 8707628889501600137224) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277117) (lf 1044928579018129450) (lf 3277117) (lf 3277117)))) (node (node (node (lf 882786900221427845) (lf 3391869) (lf 1062970465587003452) (lf 882786900221427845)) (node (lf 8486322024707295297670) (lf 131953610063926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981902380672499858) (lf 105014769451050) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880247) (lf 1062926485121597452) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892722831) (lf 13087719478) (lf 13892722831) (lf 13892722831)) (node (lf 1499191) (lf 14630469716) (lf 1499191) (lf 1499191)) (node (lf 68725718605909) (lf 1062957277017636932) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056891) (lf 972888580119150612) (lf 1056891) (lf 1056891))) (node (node (lf 10268893319) (lf 9297996761853464100880) (lf 10268893319) (lf 10268893319)) (node (lf 1597507) (lf 860268902083624972) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 1099000919389798492) (lf 16040927463) (lf 16040927463)) (node (lf 3178773) (lf 118760812396580) (lf 3178773) (lf 3178773))) (node (node (lf 990879889489084564) (lf 8855256896282189807644) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 58829174300683) (lf 1044957719029415956) (lf 58829174300683) (lf 58829174300683)) (node (lf 16175194319) (lf 1098953083654209544) (lf 16175194319) (lf 16175194319)) (node (lf 3162439) (lf 118759201669170) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355901063) (lf 837759150552727568) (lf 1062968272469459012) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 131953878499386) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1761367) (lf 1044957721042681906) (lf 1761367) (lf 1761367)) (node (lf 141303956283609) (lf 8560181039900245147660) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1187983) (lf 12886237248) (lf 1187983) (lf 1187983)) (node (lf 35737953558553) (lf 136355548954736) (lf 35737953558553) (lf 35737953558553)) (node (lf 778319) (lf 1062958370959122502) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 118758396182564) (lf 2056431) (lf 2056431))) (node (node (lf 119307280507029) (lf 9150666003643397701648) (lf 119307280507029) (lf 119307280507029)) (node (lf 1630279) (lf 882782499154460684) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860028488) (lf 630578718649188360) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3473695) (lf 1099008059235991588) (lf 3473695) (lf 3473695))) (node (node (lf 1319067) (lf 1116978477548601372) (lf 1319067) (lf 1319067)) (node (lf 1663117) (lf 6375833636) (lf 1663117) (lf 1663117)) (node (lf 16175194349) (lf 1062968268442927112) (lf 16175194349) (lf 16175194349)) (node (lf 3227987) (lf 14496006200) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 127557845188664) (lf 1597573)) (node (lf 4362346521) (lf 11677630510) (lf 4362346521) (lf 4362346521)) (node (lf 16040714443) (lf 127550328922148) (lf 16040714443) (lf 16040714443)) (node (lf 16577880275) (lf 945832893064970252) (lf 16577880275) (lf 16577880275))) (node (node (lf 2885787659) (lf 878301993364799516) (lf 9003056051943247773766) (lf 2885787659)) (node (lf 96218744414351) (lf 138551351017536) (lf 96218744414351) (lf 96218744414351)) (node (lf 136903762043033) (lf 122608700391484) (lf 136903762043033) (lf 136903762043033)) (node (lf 16846250203) (lf 8707628896098669903892) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013723795) (lf 1080981571400237142) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 860280996443275272) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 990907373118521426) (lf 1925315) (lf 1925315)) (node (lf 17249018049) (lf 4026990628) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698127515) (lf 102264782405656) (lf 14698127515) (lf 14698127515)) (node (lf 57729259987013) (lf 1099000914021089292) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 1044909887320260616) (lf 15906726091) (lf 15906726091)) (node (lf 3195187) (lf 7305712387385840779306) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1409392645) (lf 3195253) (lf 1062958370958917692) (lf 1409392645)) (node (lf 1466531) (lf 9298023804341949300790) (lf 1466531) (lf 1466531)) (node (lf 63227757764691) (lf 1004413778718703654) (lf 63227757764691) (lf 63227757764691)) (node (lf 16980582645) (lf 8117333081340843999244) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537279629) (lf 900827139535339566) (lf 1099008065946943596) (lf 10537279629)) (node (lf 16308953267) (lf 138551887888456) (lf 16308953267) (lf 16308953267)) (node (lf 121510733439179) (lf 1004411581708681284) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792886373586534460) (lf 1098959680723976212) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86321931657349) (lf 9150269686876188377104) (lf 86321931657349) (lf 86321931657349)) (node (lf 1581247) (lf 118756383383560) (lf 1581247) (lf 1581247)) (node (lf 15906709733) (lf 129756869156972) (lf 15906709733) (lf 15906709733)) (node (lf 3227913) (lf 891820483057057828) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663781805736280076) (lf 1134990677303263256) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13490495625) (lf 909808494965243924) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091621) (lf 891787497708126216) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408193) (lf 8117450191423830261802) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617319431) (lf 3539325) (lf 972886384317087812) (lf 2617319431)) (node (lf 1908873) (lf 9298276005921082507318) (lf 1908873) (lf 1908873)) (node (lf 51132995625029) (lf 118760074985514) (lf 51132995625029) (lf 51132995625029)) (node (lf 9150697582724241866934) (lf 118756651532300) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892706439) (lf 864793393975787578) (lf 13892706439) (lf 13892706439)) (node (lf 30239992635415) (lf 16107044948) (lf 30239992635415) (lf 30239992635415)) (node (lf 1567320846287716436) (lf 1099000917779185732) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1007727) (lf 9002956945263654748180) (lf 1007727) (lf 1007727))) (node (node (lf 14429642899) (lf 9298023783451228373008) (lf 14429642899) (lf 14429642899)) (node (lf 680003) (lf 76972189581324) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 1099005865245966440) (lf 16040911047) (lf 16040911047)) (node (lf 3375385) (lf 1044950569250865188) (lf 3375385) (lf 3375385))) (node (node (lf 270363) (lf 9150422815860589019164) (lf 270363) (lf 270363)) (node (lf 12175328519691862294538) (lf 1099000914557960212) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911055) (lf 8707745983091911983112) (lf 16040911055) (lf 16040911055)) (node (lf 3342663) (lf 972885283597484082) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13745036271623) (lf 900827137522073616) (lf 9003002007648207601732) (lf 13745036271623)) (node (lf 4093992973) (lf 900825484228100160) (lf 4093992973) (lf 4093992973)) (node (lf 12618104422856248672278) (lf 107758515421240) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153058410315284712) (lf 1044953870201847820) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10805715085) (lf 109962102210632) (lf 10805715085) (lf 10805715085)) (node (lf 1405158271937331224) (lf 122605479125012) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 843877) (lf 1099000917913403462) (lf 843877) (lf 843877)) (node (lf 2023647) (lf 93462246801444) (lf 2023647) (lf 2023647))) (node (node (lf 119307280490633) (lf 702645110390882328) (lf 119307280490633) (lf 119307280490633)) (node (lf 98531217821735768226848834) (lf 909804096918732812) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136904835899593) (lf 8559919828922833928200) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195173) (lf 8707628905994274553894) (lf 3195173) (lf 3195173))) (node (node (lf 1826977) (lf 131951865233436) (lf 1826977) (lf 1826977)) (node (lf 1810629) (lf 122608700391460) (lf 1810629) (lf 1810629)) (node (lf 16175177961) (lf 9003001974662858768392) (lf 16175177961) (lf 16175177961)) (node (lf 3424597) (lf 909834881834975288) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 1098986069003108408) (lf 155653)) (node (lf 1237135) (lf 7084369475098456277038) (lf 1237135) (lf 1237135)) (node (lf 1941645) (lf 122609103093796) (lf 1941645) (lf 1941645)) (node (lf 1974505) (lf 666609714423037964) (lf 1974505) (lf 1974505))) (node (node (lf 9740205143286557491204) (lf 878287699444989976) (lf 972892981521170502) (lf 9740205143286557491204)) (node (lf 7315169293) (lf 927847081992372288) (lf 7315169293) (lf 7315169293)) (node (lf 135804250415303) (lf 122609640030264) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056315) (lf 765693303332306964) (lf 2056315) (lf 2056315))) (node (node (lf 1204243) (lf 13825761358) (lf 1204243) (lf 1204243)) (node (lf 33539064487979) (lf 14967046207) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 990902975072010314) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 945849385739436068) (lf 2105473) (lf 2105473))) (node (node (lf 972861642219094152) (lf 7379481339386699038744) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 127008023060679) (lf 118756651819020) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712016073) (lf 7305577260705321746440) (lf 16712016073) (lf 16712016073)) (node (lf 3162407) (lf 1044926379994873894) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204363) (lf 3506539) (lf 1099005860212703288) (lf 1204363)) (node (lf 10805780625) (lf 138550143057966) (lf 10805780625) (lf 10805780625)) (node (lf 8781650092016033906830) (lf 129757338239012) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 1098955282677268492) (lf 2007157) (lf 2007157))) (node (node (lf 10403029131) (lf 900827138327379996) (lf 9003074068540780544074) (lf 10403029131)) (node (lf 1974447) (lf 113263120072776) (lf 1974447) (lf 1974447)) (node (lf 1117012018962432152) (lf 122609640030268) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 68727732019261) (lf 945837291111645204) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1220629) (lf 1135026963804553306) (lf 1220629) (lf 1220629)) (node (lf 8389107771) (lf 882810539452432392) (lf 8389107771) (lf 8389107771)) (node (lf 1876069) (lf 1062964973599031378) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 129749620293668) (lf 3195139) (lf 3195139))) (node (node (lf 14698373275) (lf 8855301930079440338968) (lf 14698373275) (lf 14698373275)) (node (lf 119310502125765) (lf 1004396185324437524) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846250155) (lf 6567806576947399835656) (lf 16846250155) (lf 16846250155)) (node (lf 3309881) (lf 1062942977796014122) (lf 3309881) (lf 3309881)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 1062964968028782652) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 9298059833138968330294) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 102157552558725185994768402) (lf 1044926379995160614) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147447) (lf 801717703512834060) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154255887) (lf 1135014320159031342) (lf 3154255887) (lf 3154255887)) (node (lf 16443138197) (lf 1135020364117213262) (lf 16443138197) (lf 16443138197)) (node (lf 138003407855771) (lf 118760409915460) (lf 138003407855771) (lf 138003407855771)) (node (lf 139104664527069) (lf 8560172037099036901396) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1237015) (lf 819734302656217104) (lf 1237015) (lf 1237015)) (node (lf 11806208975238779568160) (lf 1044909887320743944) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443547845) (lf 134155385634932) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 1062957271447273508) (lf 3326221) (lf 3326221))) (node (node (lf 121506572230797) (lf 136349643374616) (lf 121506572230797) (lf 121506572230797)) (node (lf 14564270217) (lf 118757188689940) (lf 14564270217) (lf 14564270217)) (node (lf 7584211023) (lf 1098953083654176776) (lf 7584211023) (lf 7584211023)) (node (lf 3547567) (lf 990910676686569514) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3539327) (lf 8117477227315245695044) (lf 9597689991)) (node (lf 102816082649227) (lf 900822185693216826) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135158293) (lf 882803389875388466) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259515496) (lf 7305793435686459179020) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 18143082815497) (lf 13087752250) (lf 18143082815497) (lf 18143082815497)) (node (lf 135801968418983) (lf 1135043453861691476) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832853149) (lf 118760544133190) (lf 14832853149) (lf 14832853149)) (node (lf 115457138689183988937637950) (lf 9003056024455457079316) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1253401) (lf 1116971880478834704) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 765688908842614796) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 1099008066416705644) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440925) (lf 129756868476964) (lf 3440925) (lf 3440925))) (node (node (lf 221199) (lf 9150449837458353291292) (lf 221199) (lf 221199)) (node (lf 15772377291) (lf 93464864047140) (lf 15772377291) (lf 15772377291)) (node (lf 13577380161132323242088) (lf 9002902895471056437256) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3293515) (lf 9002956961756329164850) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 155659) (lf 3539291) (lf 1098987168514752568) (lf 155659)) (node (lf 1826959) (lf 864786791604420654) (lf 1826959) (lf 1826959)) (node (lf 1062970471896088716) (lf 14497079332) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7852679219) (lf 9002677717688710758412) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268778629) (lf 83568521142296) (lf 990910678565617734) (lf 10268778629)) (node (lf 11142328850567594852366) (lf 12885590080) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061571270) (lf 127556167467064) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255135803) (lf 945837291111481364) (lf 8255135803) (lf 8255135803))) (node (node (lf 3422773267) (lf 119859854393428) (lf 3422773267) (lf 3422773267)) (node (lf 138001260109995) (lf 666607518017028104) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 1062972121162809418) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 1062942977795899428) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959660571) (lf 819738700702728216) (lf 3959660571) (lf 3959660571)) (node (lf 127008023044231) (lf 1044940126306500620) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315742763) (lf 74770549080072) (lf 7315742763) (lf 7315742763)) (node (lf 3162411) (lf 972886382303821862) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3375473) (lf 990899676335603772) (lf 1597587)) (node (lf 1335331) (lf 9150422830154240180278) (lf 1335331) (lf 1335331)) (node (lf 16174932113) (lf 860280998456541222) (lf 16174932113) (lf 16174932113)) (node (lf 13724918087124272316500) (lf 6567806579146423091212) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11476885643) (lf 981874339434151964) (lf 8560280157574954451026) (lf 11476885643)) (node (lf 131954281660560) (lf 1080973869248577608) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133398278219) (lf 127556167467068) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329235005) (lf 882786895388966932) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10182981046451145187346) (lf 16913031292) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 68723839311901) (lf 891787499385962504) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258149) (lf 1098993765584724050) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 111055640952868) (lf 3285391) (lf 3285391))) (node (node (lf 51129237069837) (lf 109961363914776) (lf 51129237069837) (lf 51129237069837)) (node (lf 15638012103) (lf 81370236289044) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930667) (lf 7305676339897124077576) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473723) (lf 945849385739583530) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 129756868476988) (lf 10000375941)) (node (lf 15503581351) (lf 1116992771199762486) (lf 15503581351) (lf 15503581351)) (node (lf 133605361377491) (lf 1062972118746890278) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130775) (lf 945832893065134092) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301985295) (lf 900827140072210486) (lf 5301985295) (lf 5301985295)) (node (lf 16376021140) (lf 136353267253326) (lf 16376021140) (lf 16376021140)) (node (lf 9224371956933029609626) (lf 1044942878508122180) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606910172) (lf 8117459186528457113620) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 5838659603) (lf 7084387473004291375120) (lf 5838659603) (lf 5838659603)) (node (lf 11806492703664705568800) (lf 1098983321566609416) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274535) (lf 1062972122370768988) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 1044943972181000228) (lf 3457297) (lf 3457297))) (node (node (lf 121506572181645) (lf 95667980976156) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663051) (lf 1004423673115541524) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 990866690986704904) (lf 7449731119) (lf 7449731119)) (node (lf 3260741) (lf 8707908131370195288106) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208351879) (lf 878297594512916496) (lf 9002956971651933814852) (lf 11208351879)) (node (lf 1053944579064422562) (lf 12482936890) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327135043605) (lf 118759201955890) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554777) (lf 8707745985290935238668) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1224996691971768328) (lf 900825489529700416) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1107989974220161174) (lf 131956025983066) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1826911) (lf 1044943978019749958) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 882796790993436708) (lf 2105567) (lf 2105567))) (node (node (lf 10330428900450345598996) (lf 131951059927056) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 97926681115941660810297348) (lf 105012756185100) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196226605860044900) (lf 6272523563778688778248) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 1098999263142838308) (lf 3359007) (lf 3359007))) (node (node (lf 516111) (lf 9150512887853136592924) (lf 516111) (lf 516111)) (node (lf 1663173) (lf 12818251812) (lf 1663173) (lf 1663173)) (node (lf 1657395039200723048) (lf 9002956938666584981512) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3490127) (lf 9003056040948131495986) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1044950569250865208) (lf 1138821)) (node (lf 2214830097) (lf 109962840309806) (lf 2214830097) (lf 2214830097)) (node (lf 12322920488879339945998) (lf 120952655151140) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846332147) (lf 76969840771084) (lf 16846332147) (lf 16846332147))) (node (node (lf 13490135177) (lf 1135014318682636312) (lf 8560280150977884684358) (lf 13490135177)) (node (lf 16040452267) (lf 119859653066816) (lf 16040452267) (lf 16040452267)) (node (lf 9076798001593970114710) (lf 134155384815672) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 1098959680723779604) (lf 16980598971) (lf 16980598971))) (node (node (lf 10403094675) (lf 138551552344148) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998078634) (lf 122604673597448) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892547) (lf 118761349439570) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 118759201587236) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537361555) (lf 7084387477402337886232) (lf 10537361555) (lf 10537361555)) (node (lf 8486466154191170060422) (lf 1062926485121916940) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133265261412394) (lf 945830694041714696) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3506479) (lf 1062968270456193062) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 118760543928380) (lf 1409359877)) (node (lf 417827) (lf 105565330604086) (lf 417827) (lf 417827)) (node (lf 131955221397648) (lf 882796792805621798) (lf 131955221397648) (lf 131955221397648)) (node (lf 16712114419) (lf 7305676342096147333132) (lf 16712114419) (lf 16712114419))) (node (node (lf 1946296333) (lf 1080971123422527516) (lf 1044956074325377116) (lf 1946296333)) (node (lf 11289920815357025861650) (lf 119860189937736) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104576584825608357357961242) (lf 129757338239036) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 990873288056471572) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86321931657363) (lf 7084234350616960499728) (lf 86321931657363) (lf 86321931657363)) (node (lf 516155) (lf 945860934235734024) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 127557845901416) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 127550328635428) (lf 3350935) (lf 3350935))) (node (node (lf 51131384569877) (lf 113259898847256) (lf 51131384569877) (lf 51131384569877)) (node (lf 128106595147913) (lf 1004410478975811604) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091627) (lf 972875385174114312) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309885) (lf 1062942977796046890) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1105927) (lf 3416479) (lf 1062977062656868412) (lf 1105927)) (node (lf 1368201) (lf 136351656640566) (lf 1368201) (lf 1368201)) (node (lf 1089988771729391762) (lf 882810541734133802) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781975) (lf 1098955282677432332) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222795) (lf 1080971125167358006) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796967) (lf 1080983764853276756) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398294557) (lf 1062957271447494724) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056879) (lf 972892978165727252) (lf 1056879) (lf 1056879))) (node (node (lf 12282175639) (lf 864770298930003984) (lf 12282175639) (lf 12282175639)) (node (lf 565315) (lf 666609717040283660) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 1062977068226936936) (lf 16577798375) (lf 16577798375)) (node (lf 3277077) (lf 1062960569982205988) (lf 3277077) (lf 3277077))) (node (node (lf 990879889489084556) (lf 9150404801462079504412) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12175328519692063694914) (lf 1062954525352886292) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194287) (lf 7748515291257270468616) (lf 16175194287) (lf 16175194287)) (node (lf 3211591) (lf 1044932977064640562) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13356032135) (lf 878304191582781456) (lf 1098997069488488516) (lf 13356032135)) (node (lf 4093992997) (lf 136351925076026) (lf 4093992997) (lf 4093992997)) (node (lf 65426781003847) (lf 1098983324385181746) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641238745) (lf 8707754992490189996044) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88520417976457) (lf 13087801408) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524816023607) (lf 138554572243056) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827035) (lf 1062972120894373958) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 990883183660941348) (lf 2056415) (lf 2056415))) (node (node (lf 119307280507017) (lf 9298275985030361579536) (lf 119307280507017) (lf 119307280507017)) (node (lf 47834058006599) (lf 1004410478438940684) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835915977) (lf 7231754255613330292744) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490079) (lf 765703200144965670) (lf 3490079) (lf 3490079))) (node (node (lf 1319063) (lf 1134992876326518812) (lf 1319063) (lf 1319063)) (node (lf 15906611403) (lf 14965768228) (lf 15906611403) (lf 15906611403)) (node (lf 16175194349) (lf 1098997065461956616) (lf 16175194349) (lf 16175194349)) (node (lf 3277139) (lf 127550328635448) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 129756868476984) (lf 1138823)) (node (lf 4362346513) (lf 1116988373153251374) (lf 4362346513) (lf 4362346513)) (node (lf 13893197967) (lf 127558314950692) (lf 13893197967) (lf 13893197967)) (node (lf 16577880243) (lf 118756651335692) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033271307) (lf 837759151358033948) (lf 9003074066341757288518) (lf 5033271307)) (node (lf 131403384971431) (lf 9150666030031676768320) (lf 131403384971431) (lf 131403384971431)) (node (lf 136903761928345) (lf 108858027065404) (lf 136903761928345) (lf 136903761928345)) (node (lf 16846250171) (lf 7748434233061047418900) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161207443) (lf 1135024766928781398) (lf 14161207443) (lf 14161207443)) (node (lf 4362575931) (lf 1004400582565707784) (lf 4362575931) (lf 4362575931)) (node (lf 1925283) (lf 1004423677276291154) (lf 1925283) (lf 1925283)) (node (lf 17248952513) (lf 107756703383588) (lf 17248952513) (lf 17248952513))) (node (node (lf 12550627475) (lf 9150422813661565763608) (lf 12550627475) (lf 12550627475)) (node (lf 40136939708425) (lf 105013292859412) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 1062924286098178056) (lf 15906726059) (lf 15906726059)) (node (lf 3277107) (lf 9002812842170206535722) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2483134469) (lf 3277173) (lf 118760812396604) (lf 2483134469)) (node (lf 1315106069256880132) (lf 900819986669961270) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 47834460741651) (lf 1004418176765280294) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712114405) (lf 8560054939110678544396) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537246853) (lf 927848737299611694) (lf 9003056064037875679324) (lf 10537246853)) (node (lf 12550824083) (lf 9150666034429723279432) (lf 12550824083) (lf 12550824083)) (node (lf 138003542139091) (lf 909834883244310596) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245805) (lf 7305793440084505690132) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537345173) (lf 85771570872336) (lf 10537345173) (lf 10537345173)) (node (lf 1564859) (lf 122610043125768) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 129756868477023) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 945863679390810148) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663780156267462668) (lf 117657945423896) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 128107668906181) (lf 1004413777510744084) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175177957) (lf 945830694041878536) (lf 16175177957) (lf 16175177957)) (node (lf 3440961) (lf 8560172049193664806954) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764803079) (lf 3359103) (lf 8117459212916736180292) (lf 4764803079)) (node (lf 15570616456) (lf 7600923351756606799930) (lf 15570616456) (lf 15570616456)) (node (lf 64327672045651) (lf 990896932791222314) (lf 64327672045651) (lf 64327672045651)) (node (lf 2039929) (lf 990868890009960460) (lf 2039929) (lf 2039929))) (node (node (lf 13892968591) (lf 900827140340645946) (lf 13892968591) (lf 13892968591)) (node (lf 65424633258023) (lf 16643981396) (lf 65424633258023) (lf 65424633258023)) (node (lf 1567303803656110108) (lf 909835982755938374) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 1007711) (lf 990910675210174484) (lf 1007711) (lf 1007711))) (node (node (lf 12282159239) (lf 109960827043856) (lf 12282159239) (lf 12282159239)) (node (lf 1614019) (lf 122604942032908) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 1099005860212703327) (lf 16040911015) (lf 16040911015)) (node (lf 3424537) (lf 1062964968028782628) (lf 3424537) (lf 3424537))) (node (node (lf 270359) (lf 7379562406379015110684) (lf 270359) (lf 270359)) (node (lf 99740291233317385788735498) (lf 105014500835364) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 9002893888271801679880) (lf 16040911023) (lf 16040911023)) (node (lf 3162443) (lf 9002893911361545863218) (lf 3162443) (lf 3162443)))) (node (node (node (lf 40133852274697) (lf 10939924496) (lf 8707908145663846449220) (lf 40133852274697)) (node (lf 7315365931) (lf 109964048269376) (lf 7315365931) (lf 7315365931)) (node (lf 12618104422856248573974) (lf 122608700391480) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153058410315284696) (lf 1062968268711362572) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1187981) (lf 13423108168) (lf 1187981) (lf 1187981)) (node (lf 1405189058732695606) (lf 14965792804) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 876647) (lf 945866978798223434) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 93462515236900) (lf 2023615) (lf 2023615))) (node (node (lf 119307817394313) (lf 85772107743256) (lf 119307817394313) (lf 119307817394313)) (node (lf 98530627489893313900199942) (lf 945860934504169484) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016101) (lf 8707493781512778776584) (lf 16712016101) (lf 16712016101)) (node (lf 3227941) (lf 882796790993584166) (lf 3227941) (lf 3227941))) (node (node (lf 1269911) (lf 136349911810076) (lf 1269911) (lf 1269911)) (node (lf 1941701) (lf 108864469516324) (lf 1941701) (lf 1941701)) (node (lf 16175177961) (lf 8707908112678497615880) (lf 16175177961) (lf 16175177961)) (node (lf 3359063) (lf 945863679390810168) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 945864778902454328) (lf 286725)) (node (lf 1564823) (lf 100067235512366) (lf 1564823) (lf 1564823)) (node (lf 15906611397) (lf 115461539381284) (lf 15906611397) (lf 15906611397)) (node (lf 2105585) (lf 666609714691473420) (lf 2105585) (lf 2105585))) (node (node (lf 9740205143287027277828) (lf 878297595049787416) (lf 8117513257211776352326) (lf 9740205143287027277828)) (node (lf 7315365901) (lf 113262583201856) (lf 7315365901) (lf 7315365901)) (node (lf 119311441649815) (lf 14497079352) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615707) (lf 81367618846740) (lf 8389615707) (lf 8389615707))) (node (node (lf 3422724115) (lf 13826023502) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550665754) (lf 860264503768612872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 1044946171204460618) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 118758664650788) (lf 8658067577) (lf 8658067577))) (node (node (lf 972865490711134344) (lf 95667712540696) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 118210990497927) (lf 122610043158540) (lf 118210990497927) (lf 118210990497927)) (node (lf 9150666052579048063176) (lf 972858892499451912) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3211559) (lf 1062940778772791334) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335435) (lf 3178861) (lf 1099008059235991608) (lf 1335435)) (node (lf 12953329817) (lf 9298239972726016966702) (lf 12953329817) (lf 12953329817)) (node (lf 1695945) (lf 134153237332004) (lf 1695945) (lf 1695945)) (node (lf 68727597867093) (lf 6272640659568023879692) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11476770955) (lf 927831143905607708) (lf 990910679370924114) (lf 11476770955)) (node (lf 1581201) (lf 963880277192114248) (lf 1581201) (lf 1581201)) (node (lf 1117012018962432152) (lf 14497079356) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 70926889492573) (lf 118757188370452) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 46731190542357) (lf 16107462768) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570860061) (lf 882780300131205128) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315726437) (lf 1062964968028889170) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 134148203675684) (lf 3219847) (lf 3219847))) (node (node (lf 8043618171440365453450) (lf 9150449835259330035736) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 128106595147973) (lf 1004400583371014164) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772246187) (lf 765686707202113544) (lf 15772246187) (lf 15772246187)) (node (lf 3326265) (lf 882798990016872490) (lf 3326265) (lf 3326265)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 1098993765584617532) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 113261912113206) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 102158438002440724053245970) (lf 1044957720237375526) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986667575) (lf 9002812825677532119052) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301739535) (lf 837769597188259894) (lf 5301739535) (lf 5301739535)) (node (lf 1458324) (lf 117661569302606) (lf 1458324) (lf 1458324)) (node (lf 9224371956933029675210) (lf 122610043617348) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345131228) (lf 8707745989688981749780) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3691192343) (lf 100065222246416) (lf 3691192343) (lf 3691192343)) (node (lf 11806492703664705601592) (lf 1044957718224109576) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1099008067021611204) (lf 1044956066809110620) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3375377) (lf 1098986069003108388) (lf 3375377) (lf 3375377))) (node (node (lf 88521223348365) (lf 138548666662936) (lf 88521223348365) (lf 88521223348365)) (node (lf 15638012041) (lf 122610043224084) (lf 15638012041) (lf 15638012041)) (node (lf 7584210991) (lf 882780298319200264) (lf 7584210991) (lf 7584210991)) (node (lf 3178821) (lf 1044953872215113770) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134560903) (lf 89620667195420) (lf 972892981386952772) (lf 10134560903)) (node (lf 129205167055019) (lf 109963645616186) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045637) (lf 1004410480989077554) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710259515448) (lf 972885281047347212) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1224988445433233416) (lf 1080971125435793466) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135801968320663) (lf 119861129461846) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103053766813) (lf 122610043633734) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 9003074038853966594068) (lf 2105595) (lf 2105595))) (node (node (lf 31337759285257) (lf 1134986279256752144) (lf 31337759285257) (lf 31337759285257)) (node (lf 11953940565910847266882) (lf 801717705861644300) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1908841) (lf 5460866824533992112136) (lf 1908841) (lf 1908841)) (node (lf 3473693) (lf 134154915053604) (lf 3473693) (lf 3473693))) (node (node (lf 778267) (lf 109961632350236) (lf 778267) (lf 778267)) (node (lf 14698504331) (lf 122606955348004) (lf 14698504331) (lf 14698504331)) (node (lf 13577380161132323242088) (lf 972888579313844232) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342667) (lf 1044953872751984690) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286739) (lf 3178845) (lf 118760812396600) (lf 286739)) (node (lf 8191210140627507527822) (lf 105564793733166) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1695823) (lf 14496292900) (lf 1695823) (lf 1695823)) (node (lf 8255332403) (lf 747674506507878412) (lf 8255332403) (lf 8255332403))) (node (node (lf 13490004101) (lf 13087473688) (lf 1044953874094161990) (lf 13490004101)) (node (lf 11142328850567594819598) (lf 1116998268757901376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8191327264458147414166) (lf 127550328922168) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599027) (lf 118757188206612) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570256915) (lf 688163) (lf 5570256915) (lf 5570256915)) (node (lf 138001260109979) (lf 1004384089891045384) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876131) (lf 1098989367538212938) (lf 1876131) (lf 1876131)) (node (lf 8658034753) (lf 1098971775351734308) (lf 8658034753) (lf 8658034753))) (node (node (lf 6107144219) (lf 100065759117336) (lf 6107144219) (lf 6107144219)) (node (lf 8486466157489772093634) (lf 1044912086343999500) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449960523) (lf 74770817515528) (lf 7449960523) (lf 7449960523)) (node (lf 3359023) (lf 972892979373686822) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 1044942872669356092) (lf 7158066364012550996100)) (node (lf 303139) (lf 9297996782744185028662) (lf 303139) (lf 303139)) (node (lf 1974473) (lf 1004400584578973734) (lf 1974473) (lf 1974473)) (node (lf 13724936101522781798484) (lf 765688906225369100) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13624500363) (lf 10940022812) (lf 9003002015344788996178) (lf 13624500363)) (node (lf 1466419) (lf 1117002666804412488) (lf 1466419) (lf 1466419)) (node (lf 51133398278171) (lf 127558314950716) (lf 51133398278171) (lf 51133398278171)) (node (lf 68726792364093) (lf 891794094777925652) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10182981044251920580612) (lf 1135039060579942512) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8389107741) (lf 1004411577682149384) (lf 8389107741) (lf 8389107741)) (node (lf 7852630117) (lf 1099000918718709842) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 115454224334884) (lf 3293443) (lf 3293443))) (node (node (lf 51129505521677) (lf 8855337958876459368472) (lf 51129505521677) (lf 51129505521677)) (node (lf 13490512009) (lf 122605479100436) (lf 13490512009) (lf 13490512009)) (node (lf 8389533805) (lf 972870987127537672) (lf 8389533805) (lf 8389533805)) (node (lf 3506491) (lf 118758664798250) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 134154915053628) (lf 13221601413)) (node (lf 12282290311) (lf 1135007169977679926) (lf 12282290311) (lf 12282290311)) (node (lf 120410953375891) (lf 1098969576328912934) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130743) (lf 118756651499532) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956875) (lf 981891933365026870) (lf 9731956875) (lf 9731956875)) (node (lf 16376021140) (lf 138552290541646) (lf 16376021140) (lf 16376021140)) (node (lf 9224371956382669815962) (lf 1044942872669577284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1139548161054703836) (lf 8560181044298291658772) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5838921751) (lf 102264245534736) (lf 5838921751) (lf 5838921751)) (node (lf 17248559265) (lf 1098953083654496264) (lf 17248559265) (lf 17248559265)) (node (lf 7449927719) (lf 1098999268176199772) (lf 7449927719) (lf 7449927719)) (node (lf 3490065) (lf 1062958370958917668) (lf 3490065) (lf 3490065))) (node (node (lf 720662262378037388) (lf 7084369465202851627036) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 58829979639883) (lf 1044940126843371540) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194347) (lf 1044909887320457224) (lf 16175194347) (lf 16175194347)) (node (lf 3293509) (lf 9003074050948594499626) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355835527) (lf 819744752043212816) (lf 990910678431400004) (lf 13355835527)) (node (lf 1053937981793255562) (lf 1116994970223018042) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12544308438262509879316) (lf 122610043469874) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 136905775456473) (lf 9002893890470824935436) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 9731956877) (lf 927847087293972544) (lf 9731956877) (lf 9731956877)) (node (lf 1107989974220062870) (lf 136354072559706) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778331) (lf 1044943972181205062) (lf 778331) (lf 778331)) (node (lf 2105535) (lf 891803990382395428) (lf 2105535) (lf 2105535))) (node (node (lf 10330428900450345598984) (lf 136349106503696) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11953940565910645915652) (lf 76972189777932) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282160193960349040712) (lf 6567671468958578475016) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408159) (lf 1062977062656868388) (lf 3408159) (lf 3408159))) (node (node (lf 778255) (lf 981870486714220572) (lf 778255) (lf 778255)) (node (lf 1810635) (lf 14965735460) (lf 1810635) (lf 1810635)) (node (lf 1657395039200706664) (lf 990910674404868104) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3539279) (lf 9003074055346641010738) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1098993765584617528) (lf 1204357)) (node (lf 4362346525) (lf 9150485876150976970798) (lf 4362346525) (lf 4362346525)) (node (lf 12322920488879339913230) (lf 122610311200804) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443662547) (lf 882782497342259212) (lf 16443662547) (lf 16443662547))) (node (node (lf 7379382255801213173892) (lf 878297595318222876) (lf 9003002008747719229510) (lf 7379382255801213173892)) (node (lf 11745419407) (lf 131954281152576) (lf 11745419407) (lf 11745419407)) (node (lf 136903762043081) (lf 107764957872188) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846315739) (lf 765693304271880212) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013707411) (lf 981902379597906006) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998078618) (lf 747672311309844488) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892515) (lf 122610043732050) (lf 1892515) (lf 1892515)) (node (lf 17249050817) (lf 1044932977064558628) (lf 17249050817) (lf 17249050817))) (node (node (lf 10537361547) (lf 837753099212242968) (lf 10537361547) (lf 10537361547)) (node (lf 8486466157489704943750) (lf 1098983321835044876) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 118756382900232) (lf 16040960235) (lf 16040960235)) (node (lf 3522863) (lf 801734196187250730) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2483101701) (lf 3506545) (lf 990900775847247932) (lf 2483101701)) (node (lf 1368227) (lf 8855301946572114755638) (lf 1368227) (lf 1368227)) (node (lf 1728595) (lf 1004410480183771174) (lf 1728595) (lf 1728595)) (node (lf 16980549875) (lf 7748398199865981878284) (lf 16980549875) (lf 16980549875))) (node (node (lf 9887580933094851559428) (lf 1134996726765027356) (lf 1098999269853921372) (lf 9887580933094851559428)) (node (lf 12550856883) (lf 131954818023496) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357895706) (lf 134148203995196) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672121417788) (lf 1044916484390223892) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10268876947) (lf 684626313834856464) (lf 10268876947) (lf 10268876947)) (node (lf 516151) (lf 945830694914506760) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 127557845188703) (lf 7852564517) (lf 7852564517)) (node (lf 3178761) (lf 129749620326436) (lf 3178761) (lf 3178761))) (node (node (lf 51131384569869) (lf 9150512885654113337368) (lf 51131384569869) (lf 51131384569869)) (node (lf 14564270277) (lf 891794096455729172) (lf 14564270277) (lf 14564270277)) (node (lf 16175177963) (lf 9002812823478508863496) (lf 16175177963) (lf 16175177963)) (node (lf 3350935) (lf 7305793452179133595690) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3441021) (lf 1099008059235991612) (lf 1006706695)) (node (lf 1908903) (lf 138550679928886) (lf 1908903) (lf 1908903)) (node (lf 1089990970752647314) (lf 882798991828877354) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781943) (lf 882782497342455820) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706443) (lf 1135007172595253302) (lf 13892706443) (lf 13892706443)) (node (lf 31339772796951) (lf 1117012562409111636) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725718605853) (lf 1062972120760156228) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056863) (lf 8117513229723985657876) (lf 1056863) (lf 1056863))) (node (node (lf 14429659287) (lf 105562780467216) (lf 14429659287) (lf 14429659287)) (node (lf 581699) (lf 1004384090159480844) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 1062977062656868447) (lf 15638257863) (lf 15638257863)) (node (lf 3293461) (lf 118761349333028) (lf 3293461) (lf 3293461))) (node (node (lf 990878240020267148) (lf 102265050841116) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12175256455500754599946) (lf 1062930883168428052) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943823) (lf 972885280778911752) (lf 16040943823) (lf 16040943823)) (node (lf 3227975) (lf 1062947375842558002) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7305658333200028598407) (lf 864780748316999696) (lf 8560280149878373056580) (lf 7305658333200028598407)) (node (lf 2885984269) (lf 138550948364346) (lf 2885984269) (lf 2885984269)) (node (lf 47834326425623) (lf 1099000916571226162) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956185305) (lf 972892977628856332) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 9731940489) (lf 1080969474624847936) (lf 9731940489) (lf 9731940489)) (node (lf 66524279136281) (lf 138555109113976) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827031) (lf 1098987173548294214) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 1062940778772611108) (lf 2056383) (lf 2056383))) (node (node (lf 88520954912905) (lf 6715317487938654404632) (lf 88520954912905) (lf 88520954912905)) (node (lf 56630687948871) (lf 891789698409218060) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712016103) (lf 7305541231908302716936) (lf 16712016103) (lf 16712016103)) (node (lf 3522847) (lf 7231889380094826070054) (lf 3522847) (lf 3522847))) (node (node (lf 1319055) (lf 117658213859356) (lf 1319055) (lf 1319055)) (node (lf 14832722061) (lf 107764957872164) (lf 14832722061) (lf 14832722061)) (node (lf 16175194345) (lf 8560280116893024223240) (lf 16175194345) (lf 16175194345)) (node (lf 3293523) (lf 129749620326456) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 134154915053624) (lf 1204359)) (node (lf 10805813401) (lf 117659421818926) (lf 10805813401) (lf 10805813401)) (node (lf 16040714439) (lf 129749620351012) (lf 16040714439) (lf 16040714439)) (node (lf 16846315731) (lf 990868890009763852) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885804043) (lf 878304192388087836) (lf 8117513259410799607882) (lf 2885804043)) (node (lf 8781505959233624260750) (lf 9298276011418640646208) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 136354006221000) (lf 111057050353724) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846119099) (lf 9002812830075578630164) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013756563) (lf 14631067738) (lf 12013756563) (lf 12013756563)) (node (lf 35738222026781) (lf 105012487716872) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990851) (lf 1044950575089516626) (lf 1990851) (lf 1990851)) (node (lf 1157563659344281792) (lf 108856349229092) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 14698111123) (lf 7379562404179991855128) (lf 14698111123) (lf 14698111123)) (node (lf 57729259986953) (lf 81370236092436) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 1098953083654012936) (lf 16040943819) (lf 16040943819)) (node (lf 3359031) (lf 93462515351594) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3309941) (lf 1062960569982206012) (lf 4630618117)) (node (lf 1368103) (lf 109963377180726) (lf 1368103) (lf 1368103)) (node (lf 63228026216531) (lf 118758396649510) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980549861) (lf 8707628891700623392780) (lf 16980549861) (lf 16980549861))) (node (node (lf 702640716170477700) (lf 11678277678) (lf 9003074078436385194076) (lf 702640716170477700)) (node (lf 16308986035) (lf 981897974504915022) (lf 16308986035) (lf 16308986035)) (node (lf 121510733439131) (lf 1004413780731969604) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067245789) (lf 7748515297854340235284) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10268876933) (lf 9150287701274697891856) (lf 10268876933) (lf 10268876933)) (node (lf 1564855) (lf 990866691188293640) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 129757339123820) (lf 15638241477) (lf 15638241477)) (node (lf 3326217) (lf 118760409694244) (lf 3326217) (lf 3326217))) (node (node (lf 85837127663781805736230924) (lf 119856968712216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 119310502109321) (lf 945860935041040404) (lf 119310502109321) (lf 119310502109321)) (node (lf 16980517101) (lf 118756383064072) (lf 16980517101) (lf 16980517101)) (node (lf 3473729) (lf 8707746001783609655338) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 8707755023276515573828) (lf 2617368583)) (node (lf 1400875) (lf 105565599039546) (lf 1400875) (lf 1400875)) (node (lf 51132995624981) (lf 1044940128319766570) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528440393833) (lf 1044912086343712780) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7600842263877932630150) (lf 102265520816186) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855638) (lf 16912449620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567320846287716380) (lf 1004413780866187334) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 974959) (lf 1062968269248233492) (lf 974959) (lf 974959))) (node (node (lf 14429642887) (lf 113259361976336) (lf 14429642887) (lf 14429642887)) (node (lf 1630403) (lf 747674510333100044) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 1099005867393450088) (lf 16577781959) (lf 16577781959)) (node (lf 3490073) (lf 1098993765584617508) (lf 3490073) (lf 3490073))) (node (node (lf 270351) (lf 864776895999770652) (lf 270351) (lf 270351)) (node (lf 14698537163) (lf 91265840758820) (lf 14698537163) (lf 14698537163)) (node (lf 16040714415) (lf 972886380290555912) (lf 16040714415) (lf 16040714415)) (node (lf 3195211) (lf 972886383109128242) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9739988966106397196292) (lf 13087408144) (lf 9003056050843736145988) (lf 9739988966106397196292)) (node (lf 7315218445) (lf 8855337980866691924032) (lf 7315218445) (lf 7315218445)) (node (lf 119311441748167) (lf 108864469516344) (lf 119311441748167) (lf 119311441748167)) (node (lf 1121531563521933528) (lf 1098997065730392076) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10805715081) (lf 13423370312) (lf 10805715081) (lf 10805715081)) (node (lf 1405189058262908952) (lf 122608834625599) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 942183) (lf 1004418179181199434) (lf 942183) (lf 942183)) (node (lf 1958111) (lf 882798990016725028) (lf 1958111) (lf 1958111))) (node (node (lf 720660063086346376) (lf 9150287705672744402968) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 98531217785703672605851654) (lf 945832893937762316) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241481) (lf 666607514057605128) (lf 15638241481) (lf 15638241481)) (node (lf 3260709) (lf 118758396330022) (lf 3260709) (lf 3260709))) (node (node (lf 1269903) (lf 138548935098396) (lf 1269903) (lf 1269903)) (node (lf 1613965) (lf 108858027065380) (lf 1613965) (lf 1613965)) (node (lf 17248952557) (lf 9003056017858387312648) (lf 17248952557) (lf 17248952557)) (node (lf 3408215) (lf 118760409694264) (lf 3408215) (lf 3408215)))))))
set_option maxRecDepth 524288 in
private def p32593 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8d4159516b88c6375a8b4c21f02fd459e191832914c527ce4f98a6f063e2a3a8b2c363023211528b1c695062d45866f7845f1bd1457e8ae8e8d08b63a428aec46908c63d62427c715109d456e38b8350a2b30d8c22a51578a9601742b8808522ab208c39ec8150e79439e19d822706a11e3e873878ea2a70884274914e86330cf418c5151867a1a5418c514f833207528a6c5a7015e09c28a5c52b0ae145262ee85d90a450da61aa8368a11f423c838839f20b5451e86783caa11f0e841ce908ea28b25bc05a89fca2870e84295836ca2831bc43738680a27f055c248513d8a620dba3e7c8150f9d1d5e0f981fd030d180e40a87568bef180c2fb8702a2770d540d99103105237ee3e887598f6e1d626f5cdeb1bf611846ec51398a22144c35051378e2e1b3289ac5c706720314146513390a6215441751318b8e16bc2f5512f8e160d22896d1170e261c0a895c35f09f213dc1cb4799909a1e620c4c1890a6e14cc84041899e8a14bc7a34185830a07d40c451298246116216fc33705bd449e01c836b0102449634187c8a24700e41b5512186be01bc06e8396a23f13dc86d802f032a083a88ec85f0f1d1d8e42a8762a237089c88cc157030d445e348868f0a4544362cf85e0a217171c2f65107809a207c01750f382aa089c0c34fa3867a1a74427c5cf0e05076627a833d0d3e1c0a0ebc1d703e60762414c46d020e04c211ec52d04791f762a8806307011ce604187238ef61a0e42787388a4b3fcc292901b1e4214ec41445258ace1c8c12e8f210a4a150c80e850f0a1209e488690f31f4514963918dbf1ffe0e84790822f220e1f7480783590a4a445c1b5467f8d061ba433f5107806e3c823eec7dd07da3ffa7bfc22f04791f763ee83650ace0fc42a347fd8ffa217c3ad4731800e1f1a391d119203a14943ee901f0e46150c7ff910b220e1f3c39887811e4208bc7bf823ca2334464790510786aa0dac01f8e4f014a441a88cd10d0e473c843918fff0a86407488ac2831fe51c8e790804506aa08bc3ee901f0a4a1c8c0248ea7222e440a391cf21008a08bc39187dd203e1494287850d005e445488bc7cf0e621e0411e511586aa440c1b78ea708c204648085111843e060a391c7231fe53dfe2a18f21008a3ffa391c7231e4201147ff854310530a0c80e47d3817e07040e3820e8f0b210c41447238e463c840348f7f04624442391cf21003e015403590090e463ffc2a1901d0f0a09e47d147238f021cc43e787790e461f4c2a583570fba407c292850d0a160e6c1c0836d08e6118422a90108f0b1424287806b2012152c0348f7f0ef21c8c3c2805504620914144826e8fbb14942a28f211ffe0d5402287dd222a1e0439887cf06d5445679085451ffe011411791118a4a08f23eed1111e4215147ff8045045e150480e85250a1a141c1cc839b074240246df806b07261064807858b0fba08f2885c39922151f763c087310f9e3c842a28fff008a0d5429287dd1d4e0dac2a28fff0a7a406c287850d0a0e321c645839907360e848048dbf00d60e4c0248421005e207c0bb80ff012d1f763c087310f9e1de439187dd1e4215147ff804506aa14f480d85250a1a141c88a900f06de0dac234839907360e8480c90091b7e01ac1c9840f07b202742018e4ea22b15147ff911508d20fbc80c51159e4215147ff804506aa14f480d85250a1a141c1b6839907360e848048dbf083201ac1c951138cb20584176510ba226403c05780a91f46442c7275113a226445c88a87cf0e621e043e387230fba0d542928507013200a400e839b20120e4c20783d90a0608f47905117990e322c01f80430072393c7538dbf221302948845115a22a407c888c541222144561aa852506de440c23384611d4e40648089117222a402288bc0290a16009422b81a308aa141c00e8015190e322c1c9848b01ae083c0e4814302ee36fc1d09112a22b0e6c889d01b0a764446790910d2039443e3ee884d0f8d443613c82851f46029c727510b84ee3c82884c01d002a028c07c9105012d441e1aa91031d4e009400a8c8719160d9c1b58467007e00e480c8e4f1b7e07340518143220b05dc0b8820ea20714d4021846d06dd44062328109026143fe3bf875590561d5287ec66b0ce21c0a424c6690ebf1d7c40b8848a1f7029c05f50f98786161c87bc66f0cee1c0a87ac35d077a0dc2879c29104dd207e08a8113041d00062a680010ae2207c3c250f189f2177c21250ef84fa3c22368cf0304fa3cb2367c6cf0dce1b42876ceff04fa3ca23c5c15502fd1cd639a878aa1d71e243ecc8150fb143a637285ed10ba439e42f882ca1cb21343ee40078e461f4a000c0070002153412250e38fa6207e426881c8f1b21343c647f582ae083a3d3c7350f4d1cb639687f48e4f1c9c40f479d8e5a1e723eac7270fa943863f088430fe5437e1ae8370904f1f7442688268f0f213c3c347e58e621f9286ec84d0f091d3641a874ca1b7056c0af802ea1b305740ac802ea1af054c0a8802ea1ab031407541ed83da079434483090d6e434e3d4885f10a10d2e199834aa1a33ffc22d9010a19f0e542138396a19b07d40fe81d4a19707dc0ff81d4a193119c22d9016a18f0e6c1d08ddea18b1bbc3738199062d430e0368071041d359e8618d67006600dc7014d67a18635fc01e8d66a18700d401d80411ad1) (ReplayFast.packedGroup 6 0x1944381522b8b9a1052914c699062e187630e8702a44f173414652258446453a911c57124431c9c3bd521f8d3a0c6290ec0c50b8e433a90dc18d063e06ea8e7c32d239d45c68b880e8a43303140745217831a48563448308a427167413652118a8a437a3fac4f70fe9483e385920d86961adc905c82b0f75482609d8135005d481e1308308a40b200423e520380fa03aa900c19b238d47862e391e0a3ff02d48fb51e18e2247828fec75d0e9547ee7bf91f98f061f428fbc0c504c203a489a911d0e8d47d6102817ea3e7436417751f1819a105a8f7c215016a03142e3870923db16bc86751eb8d3e133a8f4c15505d9479e0638417073e17b28f2c0c523c70d2c8dd80e8a3c346fc8efd19b0bd547760d284cc8edf1d8c3b751db8d6e1dae3b5885aa3b3064c3468308a3af38e41428fc8a3ab06ec3b3c76701d10b0616082e8a3a7055417751d1a3760d2a8e7c70b069547360cd84cca397158c1ca51c9831e135c25bc687096d471e1ef84cca38b0f8c058518f8d12214c2e38261105a44743d4918f051907b634486b703da21448e1d11d051947061ef85ef834a1a7c26645e98bde1b542f451bf842e46f6388834aa3771d3c3e051b9906617b28dbc693099946c62e28375082d466e3e18838a31f0794184486590ca03aa8b8c7e90e8d455e2e6828e8ecf1d343b351438e5a1f3289ed1330d6d44ee1028186a263005c8ac512f80ca019c10751278e5e1dd2891c1f11035433e07485eb10cb1d4441c48638a6a46c2430c0c701d5217e11d91708fa701343e9485d873e455a42ac355224d214e3849130909f13bc8cd484d8072450a423c691109d210e11b918e907b0ccc897483586aa44f2414c3552245205e021913a847b08bc11e4815808620a21a6c33306990a3619c828c84c708cc13143dd86b20f72405c21d21a90dee1ab837a87030d5c1c042e1866e0b82123c231048d09161188244848708c4121428f86720a3a1ecc35907b10ad611a82b4856308d4158434986660d221a3c333068d0d1619983448f8b0d7c867436b86aa0daa1b3c35506cd0dbe1aa836e888f0d6c223437d86ae0df21bfc35706fd0e0e1ab838288870d6c221444b86b6112a222c35b088912de27784b6882b13cc20a47718f8a1dc23e1c7c50f851ec63e287b08f2f1f143cb47618f8a1d823a8c7c50ea107c640b81f08ed3205c3b447ed902e1fb23dbc81710151d3e40b874e80231edc00847838f6e1e0a3a2c7b70e891cfe3db873e8e5f205439747f7902a1fda419c83510651e4e41a87928ff7211c3fd4801908e2002415c85510a5201e42a88068f5721543d5477790be1dda399c85f0e65201642f88048fd3217c3f447a990be1ea23cfc85f0f3d2096415883c902720ac40947b390561eca3d1c82b0f45204642188108fc3210c3f0474390861d0a282c84d0a091c8642687208fe321343f846e590ca1b9240dc8630dc9206643086e48eef21743724595904a1652282c8190a091dd640d850483e31dd40f847738ee607c23b8c77703e11db63b881f08e671db40f840118e660042397c72f00211cae39580108e531ca400847258e4a0042390c72100210c1e19a830686130cd418444b989de12e225ac4ef096911e6278847888f713c423d447d89e211f220bc4f3082d0f5e1ac83d687b70d641ed43d586b20f52224c35b089146b611c91aca32f0cf48cb437186ba0dc28adc33b22b544fe27b913ea30308e48c05163867a458a8a9c0bb22a545de1b19176a253188c894510386aa440a3eec3570fb943d629f90f4853f0d0414f442589f21092135c23904d509be11c826e84db08e413644c789ea131a1f5c36107d50bae19f82ea85df0cfc17742f1867e0bc2228c36308a10c6e19e831a862b0cf418a4313867a0c4a129c23704a509c611c827088b30d8c22c445386c6114a1cac35f0729125627b8494892713dc249449189ee1242174c33f05d10bb619f82ec858708ec1614273847209ca1cbc35f072d0e4e1af8392871f0d7c1c7439186be0e4222bc36308ad123627b848c891f13dc247435186760d42267c4f5099d132e27a84ca899313d426444cd89ea13328d2c35f2349462624c9188a2df0d8c8b7514d84724532889c33f22251d76423875c8edf1dbc0f851b580860db28d9cdfb06d9200e40b88028f43211c3d051b18c5a20fe1b687cf107d46be0839166a35b0a4c055826ea357180c41f51a98ac2156433d45bb8b6a16ec29151a780d201d41e551a580ea158c1cb51a384761a5434782c2a343036406a802e86db0d541b6519f867e193c0aa82ec88ab0d8c22a518982ae46228cec46520d11dae3e2876aa337064c346843909694666112817ea32f1a5418a515fa2be3cf4745845f1e810dc60258370a32b13dc24f51938ba2173c2915191867e05541744845908e21128c7c29104d94636771907b08c642ba8c5c6e90de21b1a8b3c355008604bc6fd836c88ab188c22a49dba2ce279418e89daa31313dc32a83850925461e5ed8d2f08c6336a823cebb208e118c8194455824611528c2c4d515dd460e4d3831d133946061b085a70a4545fe02690fa862f0cf418b517d83e607f40bf517b83f608240bf5179a2d2087c0fe81d2a2ef046422b51759eae116c79f517389ee128a8b8c2c3005e09940d08318a2df13d427b8450a2db15842ae87028567)) (q (ReplayFast.packedGroup 6 0x349267bccf71a824c36035933097931184331862c977f33b487a930d177e2d4c9a6845b08062f229a9d31310994d3602292ed847a4bb43c0530d99da011411e87810f9e440c022823d0f021f3c301835521ea0cf419f930d16fa2e5c08484630c3221341b6812f05862c1c1cc8165266f005c00f92c2a61b011411e87810f9e43d4986836f08d2100c68c530d8f021f3c983c46306dd33b65b88c492671318619e83410b3a4c6262fcb1b047e09725eec77b0e4e1e0439e8083010a15c40628219028e0bdc32280e905be1e843a54b2b813a12b41ed4b1b96364cdc5ee933f1656317c13b828507fa318262fcbdd267e4cdc5b1827907fa2e4a595c3ff16372f745958c5f261a2f7499f933704ee2c6a62fd33716562f7499f8d5518be14b49a98cec9aab2dc413b8c5496572f7412a8d55269a2f7499b8c5f0a5a4c1c595836b26a71f443c18d55266e08f462f534d97ba4cfc99b8c5504f21014669530d84aa2c1a6aacbdd04aa4cdc01b803d008a2c941ff8b0698bf4c349a68c5f080a355262fd337261a2f7413c8c5ea69b4c345c69337261a2f7413b8c5fa67e317a676d337006e33b41b5533797ba095499b9353162200cc5ac5337a66e4d4c9a6935ea6a74d5c9a9935f87fe2fda9aec3b721bd4d6e2a5856ea6af4d5c5ac8c2126b609fc5f1535ba67e2f729acc069265d4d5e9a983fd17ed4d5600990dea6a74c3460c852b17ba4c1c12a8b2b06d61f2439387d10e7e1f1c0038bfd162201742a592d326460e0432e816508e6128c6064ceda61a2f7498383a1073a33b29a8c61722b14d3e7bf91f9a3f20daa9a6c04500722c42540c6170a4528c651882f715014d2e28c8272a69319d42c35347873a4c8a9a2c03906da449404153438bf6161a9a0c0390fa21f2439f8727010a0bdc8a54b2b87360e84595533f867a0cfc1a0930184da4c04135533d8742452a99dc2d1266a0b2299ccc5504ea325a99bc25517b94cd619e833f2667045c161533181f24cbe024817b078a025a996c75f02d94cae0bd81cd02854ca6231846d08d2301c6138c130c2e4c9e2a086c50c8146be23691aea64b197498fc045263e3dfa991c05d01092c7e5a68663163d4c860208167255d4886910856ca63f1dec39392d2a47f48fc7bf531d80724c5c7bf531b80ba059c0425319814e09ca58dc25516354c5e1cf87810f9e20a298ac33d0682169c0578272a6271f443c1823ca623200c40d530f806e08f2986c25717b94c2e2c983d8a44714b4911823ca61313cc06681f0926b1f54392493392660bd449a52df820e4b7a3fbc7f70f014c1e19f8341260b158c03a82529a6b321c6a086631a694c0e020816725bd4c06288801d04a54bfe1a0833b0c0203f415652fd808a14e48fdd1fb06dd4bee3c18f7ea48349040dc52f98cba12a297bc13d09510dee2a5837aa5eb11fc979c06b07294bc6050859307b54bbe23f84a0a5db1f3c1b752eb8a8a0eec1b84a058efe20943154983867e0d0419d8a0505ee260a974c6170c8143d619e833f1867048c31182c297bb2f746194c2d80a243d25eecbdd050609d46164a37953a0bdc51b52e786820cec972c6050559312619e834125c130b66248c2d25c70cf41a09212a35704bc8d5862ca57b4af47bf52e1814e09aa96fc12f21fe08f296ec39f0a9601741c052db8a8a0dc296cc041025e4b5e87f8f7ea5ab4b1c12e52d38736152c8a552d186820cec15652cf88fe4592966c47f07624b2e2ab8394a593096c34052c78a8a4b161df8370a587040404b52c1809215141df90dea57b18b4412877e87830f0495e52bf8c1a18b295ec53f06e14aee30b9176a5730cd43448776a56f1c448f1c21d23c51876310861ca56b1a2435b52598ace49641e5522b819a48aa959c0bb256308840ea52af810a1c8c7bf52ad80b600e4042912506d14aae0d2869f09954aa606780d1005d4a9e8dd834c860f06343448306a54b0cbc1309216a5470524321847aa5430abc31282cea3b70c9c8ed529fa1b200bc15c82eca53b17142f55107814e08e4883529b89ae135456f42e185ee051c32282e09c1706d40db8e0aa53316bc35d529782c2125294ac121023a083a949c199039d4a4619e8199041d4a3e0cc8318a51b066c1f284cca47701f491d528b8446456a944c249053d4a1e0cb91c581ae4712942c31d23b309848ec52838b0e0972940c30906961eac3dd527f814e49ea93ed24d06d549ee2ce826ea4f306648b1527782f6097293ac7b906991dce3b980e8a4e7011c05f527180b6091a937c07d02dd49b634386b6a4d7012404b526982b20ba2933c0c510ca214a932c1610925498e0ab849283db09840f6526186c60d84264525584c244d492a8308a4bf0f9c92ec1a30999481638482150b5e02d486747eba40a1faa92dc7710fdd496603c80eaa4af1dac0dd52558f561e428edc18d0d12476c0dd5253809a02fa928c18f0969493e0ff84cca49b15c4925c7270f9148a619e9228a4930124897802ea48f1d743de834ca38f1a4c8e351dd84de09ac2d391dca48b097c18c5243869606ec920c7690f8148fe8fc836c8f3b1254246815709511cae3ce872aa42b063490a523d832a065c0175215864e485291dc14702dd48e60cd81d4a46f185c8b25235841e0b8c14f47738e9a1dca919d1fd01d548c60cc9150a45f1ba437886cca45b) (ReplayFast.packedGroup 6 0x414285899901961a8c27581a91a7200ec04e81290ea61d5439087cd00ba440c5a392c519a1270620189988e87490c69140cb933227045e983fb19a21d0c4dc40c98192032c39049c1937a13d49218d2326c6270421c89baa6c74d8c31d93398dda13dc37d867b2671482e90586b2a6d313dc27a929693331bb437d89990cf64d8a9b3c2ed05de0aec4d0c2510a4526666a484f5133226849b2c97d137e135c4e349a189ee26824cccd490dea1bb427b81fb040632bc1a881d3058a0c5c4cc89a18c764ce24ccc4f526ca26844cc832113814d964e384d313714d8e27b9339894634e2913c0cd244d4cae2df8434937b13dc27a9339265635244de8ae726c6490c69184ad08b634241f68cd0a6c708240fd8bd3030645ec23584691abe4b1c6685361880a1b324dec4f713794d7e1408caea657100c200932aa6af18ec275534d876647ea9a1c3f307e24cae9958b90a67313dc568532ba61a3562994c045183937ee6fd812aa633042430591268e8711b42318d5f25f6348a39dc7430e754c568dc834ca61b0a1460e51b9a3721efa97fc8251041490e27b84f525ad4836921920d17214bee30b916ea5af0464229529786c644a2906d20d0a560dac3e887831efe2d725bccb79234a2d82921c04516b9483627b84f907320e841cd8b0b16f247ee0358390a3971a7c0d28318a1eb1c2c343920c8c1f183c34482b49ab701d48e54d4f8e321a026a0c0ff086934d629584350bc60d9c695d24b0add347e94a91589a33018c1224d1384ee36ca67bc501089133362ab8392888f111c0058380995b06c48804ca38d26131a64bc29124f532362548c7f0e321c0a63fc4a90c9a128263cc54d00b60912630c09d183131762a5839f00ba0dfa60cc58b07b1304e1cf909097db1a543644bd58a9a49c25e7c54b073e15c25dfc759025d2e7637886e90c7e1b225c6c659252d2dc601e80371ae92d8e8a1836e860b0c145b64b538f0e1dea5a1c53917552cd629b860d1efe0acc527c7990ef1293639987b8947310a41564a33842e490a517d2d702612746088861108911bbe2d682c6860b09d41418b6325c62e4a17fc2d505fd082e1d08084813f16b45fb820b17d9017e118809f00be0042105cb5913a2082c5f48b1b05aa0cf419f833b17e231245f1830514520cac517420b84162fa458d82d5067a0cfc19d8bf1058e0b24377863b180e28b451c845b063e304c0e689d48ddf2fc45f4833d067e0b1c164863b145a1bbc1828c6117c5082e1058b52945714244c1c5190c811bbe61086f70dde080408c861708ae100c60984cd262a2f8c366833d067e2fc43578305145d082e32e8be91306082c9948b9c84172fa41648b1b05aa082c603845b1669082e2a0804d18c22f8c58d823f040e1bdc19e820b04020cfc1b181190c2e115c32086c5099a2fc40548305181a262446392cf02f601dc01749d197d22c6c16a8b5913a214c45158c20930731845f18b1b05aa0cf419f833b02ca0be44c18261145128ae6308be314560c145f84a2b867a0cfc51549d197d22c6c16a833d067e0cec5a189d1146628ac17c8a4d059218ec5f88321149d27465ce8b1b05aa0cf419f833b14662634515813d17e20c7c4e84b4397d22d64083804301fa2d0c09787550f9a0dba5a1c04316360b545ac81671622011c5a18b1b00aa01ac5fe855104b630641cd836d048e2da639a87d096872d0c1e28c0c8b5b16b45ac92ff16a72fc46248be304fa30825a1c16502ce025c5884b358816304a592c3ad0b0d2c1e0b383a122cd16b62d685390a662dc46698c61267116b65928bbf0b5a2c1c59a8b69168601145a94b43a1ea347c2318109008a0cf419f8d5b0c320b0c6468017003e3dfc3c086030f9e04bc1b6816502ce0e6404b8b4296d32da40228b53008a43d45c691fa975701147bf4b8d88c6344c33a8d2a96d343d45ee846308d211b46958d190a7a186432086c519460a0c6924b539efe1e043e79102966b2f3c5d58c5d05062f52583cbbf160e03f45a94b0796362da40708b25008a16b487a8f7f0f021cf403f8b0717ba118c07b8b34960f2c6c02280e11efe1e0439e807f171a096c5834b6981fa2da262fc55716992ec629d9342964b2efc2d68ccd16e22ec497380e100822c6c63c8f7f0f021cf403f80f7164901fe02d816700fd31761a0833b0bfa0ab262ac1a9017d2efe2d693350a322efc5b88c9718fe09d462a4bbf808a2efc5e4d2fb10812efe02293350a16182428982c521ea2f245c68b7d172e11843168f7f0cba1e043e78bbf06d92f2699a85190c12045c16290f5009a2f2462f8c7f19ee18bc6568c530d5a316c9958c5c995b09d412d8cac99ef096c6ad4c7f867a0d0498c4c5f809a317c695845b1a824cac6a74c5f809a11842338d13265634625e4d3350c120b1487a8bc917ba317c23084670c56328c68c86ab0816349262fcbdd1a56116c2018d4e97bb01148fd4bc98cba011499a850b0a263dfc3c087cf18be0dac5dfc399169b18142c34b1f80b602122d6d0f5055e2c6c118854d19da0d540228bbf058a4cd4304823d0ef21e043bf877b21ba14143e788250e4e2f242d68b1f00b60e841238bdd048916b62d6836a963f2cd45a68b1f08c218b25e4cb7d172e2f245b445ad8736159c97f8cf70b5a198c69a930d18fd16b658d854d0ada0dbc31584610b5a))) (q (q (ReplayFast.packedGroup 6 0x4cf49a2865f0cc201648914057874214ac02b80e281931404406843d17222b5c01f80990a5613b422d836f0f8e1f4400387f10e8a032c5808d1118e62ccc1d080c908920034005810b021e0de42e480e5035e038e0719344835f496c20a40e5807e06bc07280b686f313d427c8c5d195e2a8a064c3a1160200fc295845b06de1f2439387c721ba001c27e84f709da13e434584af0192317466f91a51876016c5ea8245255a15c49a2856f0c8a171c0a3866101c6039489140c98d160e8401f852b08b60dbc3e387f1000e1f442818355088e11041bc80c901361652223c4f7088e2acc657c3ab19bd0de627b84f908820de40088cdf00b6469461d459581661652639c43d019634444068b9115ae02642808c728b2b172420685ab0b2932b63b086e4888f140427e844686f311041bc8720995713dc27c934c98e700fc295845b06de1f344128afc8197203421e8ad7007e0264295845b06de032c61587d10f0600fc11e40cb887a203456b845b007e0264065852b25d9032e280843d101a2e4456b845b007e0264295836f0f9a20940658afd8c5a05ec27b865d078a129a065c43d101a2b5c22d8099095a13d40658b1507422aa2065c43d101a2b5c22d803f013214ac1b787c70fe21f2439384fd073215c404c86610cbe140457e80cb16292b5e04c8cbf19b62b5c3318c7c801f12b41ac8b2b0fc61f943968775001e112223ac4f709f215342a5814d986e469465d40cb8b1e13b42c8881b10060e64256809d09ea13e4221844900160534087847d019611d456440cb835e039406580b695af336c9218cc308ba12b437686fb0cf62b5a5c8cb91198d2b5e27a8ad6896712cc2589122972310f440680990a5600fc5c8836f0fa21e0c11e8c10988f2cf460ec05d0a960e6c29584f91a6a03849a24baf89ee13e462091a519cd2e462338d44968f13dc27c8c51234a33ea4e0c10108691ec637686fb076e183e33d9194887b1ec421e860f101b305c1408caa8c1f183c406845b13812b6627b817b078a12824e0cbfb121f0a0464d480da5f62032307c60f25f62704256880d98160a0465248098b3a170a2cac4150fda1652307cca10502301221ec0990a8a014486f839907fa0edc1dd83a31a064bec1ac809d1a66345c4068d3f167a339c2c5803300ba152c595860f0fce1f5c1c0843d10120042307c7e10c1d203627a84ad15a520261178c108f634bec05981fb040613d45e68bbd03a22f0c25688090f6227ba404cbcd036e2eba3d8c45b176a2f1c3a1c545258a45ec170473b895a2742307c58b16560a14605443f8c02170a1e8c665108a2062065c73b0105026669c80990c1e334204cccaf183a02641418d58813330743a192fb1a46026422d8d4908164d7c5c8409981964ca404c40cb8a72307204ccd391012032c1b680990f8d0dde031855106fd02663a184f725f6348c1ad84f509f22b4c5688ac1121e110421f809919e246941d9825c813313d427c837906ee1c84282809907a216241f58d088197032c0b284f70f612026065816509ee0e643d8c4a11a71183e065816505c313dc1db84a080bf18343ac853506aa2054083862f0c5a084c0c7860f056a0acc26b84b5064e051c404880d0f421ec43b882e100be485a3b6c8010ed91d0e06581652671032e9a18d090e86162c0658cd115b235246238d23095a116c6488b471abe182c224800d000a0f6c5e9d10f10692d1e6238d2315b235249a18d09095a032c668845b0e8632444e88c73168e0b145e94c918b161fcc39687e10f9a0f6c0018834968f032c6688ad91a92311c691845b0e86010c0848b46988f2b646a487430196334427b84f506c644a4639924317a6010c2348107168f26f441a4ad988062e44986874281970fec0658d23168e357c3a185ab2686342437a86ed09ea3524363845d095a06063548ad88197490c065820909ee07ec27a845322de005c28590df07760edc0c04b478a8a032c69c92c522f629262a2899980a24d723a1c743172210146ac47439ab24d0c68480cb041213dc37d84f509f21d0c2008d4907fa334401f92fb1a4612b440b845b17a634e40bd8c91168e26641ce8cf1234a311c17782c514920b546394999a5f6348c1b487c70fe20b144e88c72902f02cc0fd820309ea04940d981d1095a117c4f747439ab2357c3a18d49102e490c691860b019613d42038cd1007e14d4230836f0f9a209431786a31331205e6af8bd300764d8c6918cad0eaa1f348818816995b00ec6568caea6c74d8c27b84f508a60414203812f19a21d543e69102a6c711b440bc40719a11d0e6ac8743007e0ff466847439abe205c1fe8743268634242568d5f19a2119c4e04bbf8cf6127a4e0c4f515a5205e5e9881719a2150c4e0481788d606cc40b910318e61f449b487591a46042409549c1819608240fd8183258a45ea4decbbf0fa1266609e84ea88ef13d427c80af0b4e0faa23ac47708ea104c2089122911b007405f40cb9a7213dc250888d1a12032c1d58cf0911b0fbc4cc40cb937a032c691936319a227045c884f71a7212841cc8999111a10046ac488d813a00fc1ad85310b160dac3e387cf21ca31841ed8377087210fc4468774a6c70fec4cc40cb819627045c840cb89ea45bc28c84f909ee114c01283eb1a120d64289801f225633c49218bd30c2e357c22a8c73046a) (ReplayFast.packedGroup 6 0xe942a28aa3a6aa0e424ddc4f709ea4bec229916f168e007c289846b08da44ac345cceb197610242038661050a33d2087c68b0212041c4dd82b50c46043a345c99715ae4c0c3454997932e2c024ddc4f709ea041408484590569265e1d7858c901b01047bf410f89ee13e408747b1824a1d0a3c2c4f709f20e941c7457389f648fc27d84ff0ad24af223ac7cb03031e142d9410b8a9615340858bae821f31a48d28c2e821715342a5868b09f606049b4810f15ae042c092917b056a15cc17084748ae704242318b06856b13dc27c8c3d234a338a085c10b0302159c1628060821715342a5810f15ae159c15a80570cc2042c01b880d019113b62308ce2856b1bb437d85670cf6043c097c4f7024a45ec251410f825e06049b4854b1956338c15a810f0ae613b427d84f70ace183c23a87b10f021f3c1b6839909411ec627684fb1efe042a3aac4f7094104be0c093690a9632ac67182b5021e15cc276810909f6159c0b2812f0eaa1f34307836f08e9183e1df86ed0df64b1c30745738a961534231846508ea4b1c5a342b582f61ec20c0c181021e0ad4276c04102150ad615a810a85af26ec1928996856b0604087854d0a961a2c27d854909ee13e47bf87810e7a0ad48d28cab1632059c57d42b58a9a152c34584fb1efe1dec393877f0f461e0439e86030ef21e640c08aa3021e13fc27b84ed15fe31a408382b505660b5c5818ad702ce04a48b984a1031a19741cc85730602021c9908711063e085c0618a4d06952c0e2a6854b1603095461c4aa3821e1bec2a586ed0ace05948bd8cab18d2025408592df232a19ec97d92c719c6118c23a418184121bec176854d0a9613ec2a48567024a015c08586610f6205940bd8ad7006e3dfc3c0873d15f630e40c08b0107422a8a580c4f9010a021c02a80e104a62bf61528434830315342a585490ace0494085816502f62b5c01b8afb1872015c3308399010a0154129829118b209e4202818095f713dc27c838f22560e6402a808495af13dc27c8b2f234a2c623d8c54d0a96159c092810b00ae198427b87b109422034022803708ea0e949608b2e901b0e6427d8f7f0f021f3c4068aa387fe11d2406c4fb06d51ec62b386ed09ee1bec3a2c67b09451a2e27b84f919064694618466189ee13e45bc465f808a48fa085c4f709f2042a2cac0a704dd163627b84f923f515be22d8cc68a03469412e44b38e7e1f6a258c03700b64aba030c05716ae01842028bd880c3015c5ab84b30132015c5ab84b100c21402258cba1045e16342b78bdb09620264087852d06b21dd43e78595176a1726022836a8b2b015c1ff8b568adf2e8402b8b57013214042b7852d008a47e411e4591808a4d3a2b7c0610ade15145da458f89ea13e405483ea8b1b162c2c68bbd08ee2e922b7c39900c22ed4281c04f21bd14061ff8bb489670fcc5de44b189ee13d4305860d095f2f0c94b8ba6888f0e6c663444182f645ca20acd0d095a34a21e7c057080a48341fe8b7486ff0aac2e1405780ae0fc41e7837f082a015a21ec4d715a5105623b827f17cd0f66925914a879f0dfc612418189ee13e42a6854b03010186030839b17710dfe02b847706fe0a1413b8c6286ff0fc402b4379874220a20d7c1a909d5060667a91a51899015e02b8181196a0a0461241ad87424d020c0c285050e2fd202bc40100ad052e2ce8270821715342a580e597c24694600406189ee13e41cc83a1072201ac5874057813213dc27684f9087a015c5e68bbd15f62f6c1ac809d0a52042c5da803f08ce0dbc3e387d10f924374872873f0e8a1c9c5e3810f00c20f6c281858f0b2206045dc91a519562e8c587805b07420394390914b010a091c0a5865f0cc61984656816c83032f6c5e68bb500c22f6c5e68bb508ce0e6c05981fb0406074427a89ef155210c405a896080c3043c2338529007e0dbc3e688250f8e001c1ac8afb09ee13b427a84ad09622f0c1b19129174e08d430692bf0cbe1984282858f079e206c401818108f211ec1cd806106fd060627b84f9158d043e27b84f90a9a152c5d191a51771042e5ed8099178e14a40858bc30c1611741db81811772152c087418189ee13e41c78549021f003c1fe858b17b1042e27b84f522de114c28580e3802e4d72064c6ed0df6183a02bc80d087a015c06492430f62351437a86ed09ea345c22e84ad07fa1b1c0c08d3e81931ec46814057901a10f404c8b9124862b5c1aa852b007e032402b8cff1a22116c305836f0f8e038c282822f1809038e27b84f90a9a152c61d91a519bd015e01f80990a560d5492184f709da13e404e810f160634bc08584670742213402b87c70fa21f2400390dd21ca1cfc3a2872707b60f6407284b101c6338c8d28c3d0a9a016c5ea8245255a15c42b786450b8e051c33084b281c7152c02e841101c5043e01f845b1656443c1b7410b813214ac92184f71a5e2ce4233817b19560dbc67187c90e4e0f1425380cb8cba4b4a064c80d087a2e4456b803f013214ac92184fd019233fc697809d0b16163c2c884671a520dbc3e6882501962ce49218d2f0a022bf2065c03f0a56119c1b787c90e4e1f4439f87c7000e490c58184ed09f20e8406580e10c0210d41d58ce300ba038e1c08571010a197c33093112545032e2338057007e14ac1b787d10e8a03941d087c90e4e2c0c27680b7035a)) (q (ReplayFast.packedGroup 6 0x32ee8aa8082996b009405f4caf8492474a656c03919590ed61da806b199932b60418caba24a20a2639c199062d31a632285e50cd220c6422883098c70a742f04c59803a025a626c221039d311e0358392988734ac1b54c4196d20daa61ec107021d30ee056826e98730a741364c37a5f6347a270c45b09c115ce02285729863010c9834c2f8a564c7a612c7092531307610c923a980b0c948c74bf5843a4792581c55316052f9e07b927281c714ac0714be1878a35025ecc03f06dd2f5619c930895b3087490c45c98a7217220aec15d15b12f3619491be96e301145b84307864e0c1a5dfc4e525192ebe10b91ce974f138c8e34ba589ca4802426c35510992e4638b90e686f314ac1bc4b818a562eaa5bcc65924c92d862a985550e050b7e32282de968f066c2654b33a11a42142569082965f14542868586960f1a5c5834b1d80e60e4258cc1fd03ea0742583c19b089a13942654b038b2e14ec2914b0189ca115a57fc55b07252bee037820e95b3093c1774ad78a9a0912517c21b02d91386256873b09c21fce40887f29377171406387c10f7e1d3c3f6883323ce03aa4cbc5d70a45243e2d787090bd5205e06385c5082d1ec630c86408ecf029c13847458dd61bcc36346618d2a0adc18b81fd05d115be1118350888f0bd417989c48883085c05a80c70ece486a087c60d0565038e1cd91b48197043c06592fb01c62e1c68b83fb0ace015c699881707da340a071c3ff019703241b98567021e1104071805700c2490c065844704aa0f2a223cb871a2e111c08584f9080634cc2b78c1d1a6a03e459e40e381c6095406540e38882043c06483730ace0f2c071810f188e0322220c10f198d053608492d8821f05340878bfb0882183e4878b748b1f01045174441821e0534220840519ad1106087814d17f60a0c64d414d8f6215142b3899900c1043e0a6810f019214ac2b3844100ae183c5ae931d0b1d1106064839b0a56038c021810906da1f443ac87831efe2fd42208b5c8c1f159c56c80608b1f03241cd852b0ace2c2c58a80570076038c91f4441836204c20a6c10f25f62e042b38057007603241cd852b01c60db43e8878300761102087c0c9073614ac97d810f029a038c021836d0fa21e0c220cf7f1815053629584f70ace01849218c0b008a3dfc98f93170cba2ce40bd84a2821f043c064839b0a561104071804302120db43e887590f0604c47bf8c2508160532220c39b0a5613dc2b38061079e30940228f7f263e1e0432e873d094605940bd93231695053660b81b517e9043e064839b0a56042c27c8567021e0534030804306da1f4439f87831efe2fbc07e8d35078a4c6c58a42b5814e0a44135414d873614ac32f814d00722b6458a414d873614ac085836d0fa21f2439f87270ae219748b98ad902ca4c8c58a410f8192159c071845b00c2043c27a8039008a2c5460b8441039a4d5a087c39b0a560d5c085810f029a001c15a8505045e08d41628bea856b0e6c295810b087618441c0805d058a2c745f59325088105363e3836a821f14ac2c4858b0b1e301498f8f7f0cba4c5c2208b32819703241ab810b0ace032c02b806116c22f84921822f0a5a30f415a860f058a30bc3088661186e043c1e78f7f189a1de40a685048cc3159c0658c4100c2015c5b09243187a0ad496a860f98a2118422e8c370812310a15ac2b517c214b4064860f186e0e6c087923e8c1f159c96a8c40856b31042b38be10a5a03246288c310cc64c7c61b860f04b9032e07180c90cc230dc1cd810f0a560db43e48727056a31048b38165019645ca3a1c4ad19ee2caa330c12518821d0c62086ed09ee1bec2b383b7177d0f4e27b84f522de114c285801721bd0ad627b84f50212041c61e9297185d043e0228be081c70f4c97d866101c603243a2810f1986117c66582b5198d043e97d80410a5a118c0878d168e8b0f4c97d86610a5a032427b899708c6345c98f865d0e89265e33080410a5a038c6638f7f137619744cb49bb8ef61c9c296810b09f215c42b683990bc627024cbc4f70e8b128c04a849e87a7038c09284f709ea0f4c66d846519860d8c89482cc87a71984020852d01c60494064810b09ee13d427c846d230e3514229916f020a0094304851907d6344498f865d0946127c1e9809516a10f4e296822f06ae01747bf8779000e1c8428283d318b91986071866117f611b461546618cc24bec605410f990a049459c917b021d1986071846317f50ad615a852706b7100466b42b5965200d4092917b18fa043e8b981670cba2172071c0e30a1645bc2a283fb0569038e1fd8125021e038c3a182b5856a354c2328d1c856b11ac22f8d2e81c7043c27b84f501c6114a087c10f25f634cc2358d44821f34cc22f8d1681cb1bb427b86fb22f61d12064c0c909ee13e407240c98ace043c03080c924860ad20a6c5890b16163c61d40c986b6043c2b380570cc203241ff814c8193043c064899715ae00dc9a9468b81fa45fa0a6c4f709f20532064c56700ae198403084f709f2490c15a80c9234a1a2c65d845b080633aa345c56700ae0ffc33040c98ace018492182b518721a2c5a38461175e30dc1d280c88d17159c0309243056a015c330804d0d1630dc22d840318851a2e61c854521be0e945d7410f89ee13e45d7810f13760ad4232846308be2d1c34591a5186e) (q (ReplayFast.packedGroup 6 0x34349b7842b0bc216848ebd3c704f2475a9bdc42b26f54dc615582a301264e84215937104b94f1e70e827f1e0d0a7614e9354a7431bac37c93a0a78b3a3c0b38f208e7300dc39c8f7ea7873d147df827520614f0686b8186810f20a401c8086a72709d48265373a0e642ec23090a8a6df41cc84890b926e637ca9b5c04308da218a049d31b0de61bac049863b0d914436305862a8dff188c9c940938dfe024c04884a88dff0aac15186ff08564dbc9b54cff8082360a4cac5331efd1bfe9e082ab05464c6c07e825d0862157411b93c302e604fc09b82250df2127c67f849506c64aa4215834926de443437f90df132a10329e1c22508624eda9e0c43109514efe9df827f050a3bfa9dfce3304f2385a9dec53103114c4e01c931306f14ee69dc89e0a7373e8413c8f1ca6eb0c7c4725285a7364dd28dfc7a9250946e638891b9237d4eee1e1825ca7730c8c52f49958e021fd425f8994a76f05fc8dac18502ae127a4bfc2f7236925de4bb897ea76b1eb43c99226a767397c1428f3494ff39847da82771e6d2766194831d13b125de17c8976945b0984913498f8ad617b2223c447145a0be44c746ff8e021bfc53f53b19dae1184761537380ba4dca9d7c71106994eb652982f313854ea608b81429ce70e747395389846e097298dc2ab0546165c38086f30dfe1bac080842b06924c6c9c485e116064ea29d5c329063a275a9d4d16d04b94e9e37586f9274b18ec33d53a38a9a488a9d0c63b0cf9179e38885e7233646f29b3d30926cd268698481611aa649944d0531fa32e4c7c8b1539f8e2217aa23cc64308f14e761af835d07954e6e10d821712f9295652a8321065a275a52aca77063e27fa3f5c689031a1faa4eac687031e135c25a47eb8fd61ada4bfc9d505e625fa516c44714a926764ce82f31459296e4e582f314b54e660fe82050162435a9cbc063048d4e5606380c514314e4e09184569b8b37141ce9004a68b01bc24a4df1827a45a24a5c2b7268a0c5a4a1c0631be124ee0238096926724ec49982f905ee250a49dc95912760bcc4a55391873a424a9c7ce71073e39ea8fcc1f505dd265637986f923f125de4bc82f512ed26264ca82f513114e36804901b07363ffa9c5c04500823b029c4c5170a3a178252cc9e114be0c9c54d49a58232050a068c0d100ed26464c882f5134928de52c8a36a70f017402d8f8c8e43041c390538582ba4a7a9c1d06f1bde4e061ce908ca6ff412c81583a11b954df62ad838ea6df141c9b7402180420074009824f21b201da9bdc07515fd4de67a48d97073e3d8a9bbc9ad05f22ae292bd28d24ad4dd64d1821313c14dce2958caca6e31c0437986ff0dd62d84976936f8a1217829b6c70b15ed4c6e28a931aa6d70f0c9765363a0f642f41cd9096a6bf15ac6fb9095a12a0e7483b535d814a028c107535b809e02fa9abc013002a037a037c06f07254d562d0826ea6a702b4107534f88c62132994d0d7265200ba9a6c21f027a45e40e9808d011206540cb802f04760b1a9a2c1fd05d94d0e1d08d78a68300940a153258cc642da0f1c70f05f2078a3add3250eb54cf62d0826c83c70ca409384d503c54ce615f8c7299ff156c67f532d80420e4a994c13702fd4c960c787328693144c28c85e083c7084c1a487bd0f821d743b481e2a36b051c32291b48ffb1ff49514c3b862a30ec18b531f834209ba98bd31705e1479626c91e4a63b0eac24a531b8a36178298bc1fd06354c462cb85c2a61b066415b8316a61308dc11d82eaa60f16842ca41e383c605b2981c6f30dd61b22976c5530b0d46c606691b0932f176c4cb52df857e0c5a96ac7070c4e199a960cec11d960e746c352bf849601da956c24925594af61248d52a55f01340a152ad85760baa94cc6eb0df218d433d5297892212340af8392a51b0d8c1af848ca4db08ec1b186230a45499615d82eca4b70aec8f44f4d9e9a0e747a15257a1b6124a925c19b08ad48fe0cd81d0a4770c84344921b8c4e1ad290bc4e30999056e249815b09194836055826ea403456426751f9899e479e0fe84948c8f03340a78646a3cb1ad43f5c76b0371191e1ba86470fd5473e09381bca38f139c8e651b5a65a199a8c7c16105e1461e0a7847a8967017496e84b3010531a62b58c68a2571bac37c867a8fd71fac20b4a5985f20bcc52c415b82b6115a894c2b722c544960fe82f0a247051c16f47258d061c92847c4cd098e067c8ac447d8c8611f2686d08f1a19431e1d0839f1e7542662a592229bfb01141b74cbb80ba32ec9ad4df18aa20e0a6afc1a5033a115a6acc45709211d7e0b7875f0ccd2d4e5a98f7e9aa705841774d49803e025a6a0d0730736424269ccfcd1f7e0e6c7e14d35806e00f46be4d33873a3f02695cdfd20fa0e7484c4d198aa23462694c13d24a5348e40387ba94ff4a5422b4a41831e495c93641bf9be641cc1ce9090837b06f40ed81be83c7078c0dc49af94fe290417989ae9a3f3dbc6ce83a11e8934760338494810f449404348498c8a212460e4d0d9be2431c6eb4d099bca37fc1cd8ddc9a0701cc2438394911b004c4464cdf9e3a337c6c647d98f121f643ee4cff883e01d41c94c59802a316267bcd9f073a3d4267acd971e7e0e747a44cf1873a32b266fc39d1e3d334637586f90c7a15f433d4c698e1a31a2666c0351b2132fe1cf83a120bd) (ReplayFast.packedGroup 6 0x11a45d6549da90a51d4266549b8a8a1902a4cc45b1a410fa6a42852307d21332a4bc6150c2e2d1aa4ac1a50d3e0c5a42dc85b0f860d2aa49cd2708c633529d6d3ad152d524628785210c81523e29e8640a91b33549638b48a8eb0d842a09474a917067c01754898e2619f2424c2f7109147ae0d291eaa90f13bc56954858d2e1a6c291548380a2437a8a1c5352285520600c802b02854d0600a93408ca315543288522a8ff13cc560400389e613bc001547da59e144c97a547b88ce34c2a3cc1b30fc651de40984dca8eb166c29154738faa0deaa38c03f28aa443c1b545f58bea1c0a97ac3b325e951be27984ef0142164c1ee482789e229c41928aea8b67162ca2b88270b65512ea2b944b28b551b600f8142a8d74b3c693546989de139455a546787665196024817b012d000e3eb80070fc21f1c1eb800306d5515627984ef28a9518e0e69252a8c3119ca2dc4ef28b5450e230836d2286110e27784f10c16110aa2fc3830aa2095c61a47f389de13c4305845d28be1fcc221545f89de1aa422e84da81eb02949ae910501ea24eaa2ec0a7005d516600f9158906b13bc27884610c16516441a545b8d52136aa2cd1430885515e27984ef0b160f521bdc4f309e20deaa2ac09d07ad514e8a1944ea8a306cc26e544f89de13c40848444a89b0f5ca25d0e5101d512608c802ea88f01741be54458c220acaa21c58b07b506b62a6805b0f8e06b486e9270a217126ca1350c7867e193c38141ab842e171c38880c5221620dc8dc874f03e206ac56c50c380ea51127dec64d0cf53ede86182529a670e846994dab9f6e3ef41cf8daa9e9b510c8638f4ca88b158c1c954439b3636441cd8d92a8831954249543f8c3e186c3814f3d88ba3cf2a1ec4611eb1434e8698308a42b1c1c344921521a61ad2a1dc6150c261c0a0ddc215065e02d40dd46b18d0e134c3585439843a50de195834aa2af04e40a091a0991703348ab4c879916321c10746df8dbe19a2a1ac53b0b0d192632586490a45491e10e82f3248e3072a19d24702d950c638d856e8b771c642dd86490c6619ea953c21d254d16062c08d4ea54f4a9c075542f8292190c387834d0f7a1d744008845145e4a8c232866688fb052423e526f843249baa16c717274950ae36f85eca853122c0398394a84f193424953ff843e4ffaa12c53f21bd508e0a080bd03ad50861af806b011a447aa0fc55f0e050a3e066828ea83b2d842c3541b8a86437a9c8d075272237d26e2cdc5201942c622d84672161506609d81350682468410781972411505e11b829ea82b453414f5413843a35ea95fc089257d50462e3898ea81f2c640c1540d843a0d2a3c7c21d0e2226ec1a5428f8b8e17ac3c7828e931f1c344c7434784c20d1a857c4d3087242baa05d2a701d119962b58664a81306640e950ff80823dfc87f8128a80f096c0bf5283846e145c2879282930715044c185c2a80b1c3c8f154038a26161a996c517265950062e28d7aa53b16bc94e51d1a3a203b295bc0c7256d4ffe88281d2a7fb1a243ca53fb8c320b0a9fcc5070a22170a332c6650bd94a0613e8f349483085419780b51481477e2cc85c2a37b09540bf4795863a098438885c70f2a0a340ef81e525011e563c8911d0f561ee418481db23790d1e913922b0fda1e520a6c0cb013104ce38891df068d04b629c8463029900160998005025929662a9934894ab295452c483195da2bd426b89fa8ccb20c4332407f806a01fa631c5a118c54f5629c93d4a77b16ac9de52658ca64992956c65325594af632792bca2470bdc89151f18b9a47c261cc5a11871496e329925aa6731a6499c51c78d26471a6a9c6591aa52efe34d8bbea46b0d0491a5147a73a451a68ec06b1a392bfe20f8afea7ef0a1477d4a7f9c2229fa9fac91b124610e44894e119c224fd29bdcf6f26f63a02708c28704fa0a0c70853f5a772385413c8e30a7730a149dc53f3815a0c2c08f81a6a7e340ac2c88f30a7df01ac57f53df8aa6178272fcf351cbe09dc7d953cf8a860dc29b7c36f1023136c3e5c8110f9538de7198e3727be09ec70d84611c4938de14082751c6e118472045918a72164277fce0f04f63ba2719ce331dfd3b9685884631dc938ce13a82811c653a3674693cf1d293a36230846d1d1918c629a804308da20fc31851d7a3ae4dba9f6c2b7232d318e2ae8c62a7d70a0471f53e98a5a0e7c02e8738a7cf3c9472982771f494ee613f82871df94e869d0827f050a362a9d5c55b083e17828cdd3ab277135ee8cd91bc9aef35dc1cd8d7aa1370e841ce909aa337466c9cf530b81424c2a77fceff04f6385a9f2c28104ea389a9f1ce5b1e6209dc7d753e184ea35b29efcf0f1dfe118478253dd88ce116c6f653db8452456a9ecc27b1b15449e03191269ddf14d47b84eab80b601747774ea59d463aac2308ea4a2cf04242319166a7530b449d482c8a7af1184431458f88c6163a9eac5310a563dba9e9c52d0a6614e483e53d18072218a80bd3d108da118c80b53d1a00a11947fe53cf88c63d7a9e6c60d0c5d4f2e3e390e507b54f26305862ea78f3cf474584651e8d4c6e254849f02ae1252049c10126361bcc37586cd0862024a9d0cd6d04f235a29bdc2771f99344e6be8d131b394dc602d8738a6df39f47b282771f91024e1fd93710aba095c15582a301fa4c6c04980e126f6))))) (q (q (q (ReplayFast.packedGroup 6 0x10048eb826f05220a24a8c90731f2a42444058f64aa330e641ae835f2a323d2479f8ef31b2e14c4a8dc82916d23462a8cc35d050a1644733480b9a322da42e445d3827a0612075c6f10d91030610e880b01d603042e9480b9016218445e5517855223d2a8ac2a711e948c61379230aa27138c8435511827a073a0f6c32503d9543e26886b6a0f741ec496550d894231fc24a550b86ba0d8405d84e908194e762c2939ca97f24a449689210e1252faa84c35f06c6051c0a4950791a62e3448c52b58b5e4ad2a82c1f306a15406495870d12514f8615088f4a6c735cc9f08d68a10f0d841b18ca2a0f722c426b8920a0f322c426c8910a0d3055c2474fcb8c9a4a327ddc2b705911a861af836302ae126424745d58bbe0d7c1b080dd0849105e0fe81f503a50b2e48888b1082e0e6428f850d1f960b2ca8285d50c82127c7dd45d586ba0d7c1b185d50d4237ac83485832a0211841ce9086a0d30d741af907a8d43160c3504fbb86ba0d8c9ff46a186ba0d7c9b186a102f619fa350c35d06c6541c83484651d85175638c858d24c2147c014851b06ba04f4a7b81d72a0608040cc86750cda1a8438185d526aa541c8168fbb080a09f483c550786be0d8c770839b210e118c7664ee1a15a118c77055058732147c286835d06be0d8c25090a7211a41bc230839b216e42d42c1864085973f2c20b835f06c60b2c38c864d092a07f40fa820703a650cc16292610b1a147c014851b0bf21c0c35094f30625174e1af83610ba61092a19c7190b0619ea165c4170732147c286835d06c6190416584a927ff429c8378461216d0b2e28f850d0c820d7c1b18b8d005a087c09e81d303320b0c165507ba12e0e7483d50ef9f96105c930851f0a1a0d7c1b1892111ea24b48778919171a234c9ff864112560bd43139020a7ff0d7c1b18b8d11a623d438594d10c9a223c24a821b05e6051c0fe81f503a60494a1950ef86be0d8c21c908706ea10a44834fcb8c024ffa7b5cf6b20a63ec413c8f329ed73f2c8778f6aaa070d741b190a720de118c76e53ff885210cc1ae8361081a105c38a86cd0d2a1bdc0118029054a037c014851b04e21b3c917858d0732008c1ae801b06c6540c04b93ff0382457c7e5905304f23ec27e5c27505063f2aa81c39906ba0d7c1b193830c764c6a20bd26106ba0d7c1b08363124213bc269892d0e2a16fc206922f0d9a02cc05d84290d2a21fc48388e5018e0cd40c982a911ea087418e80e90ee6478c3a381450daa1fa424a841706ea2462930c19b24c154061ae835f20ee3764a7fc39f20b953f61ae8361081953ee8b18695058a1b2a878c0dd21e153e618c86e70add53de10f813d03a553d615b9126a9e70a9413754f1832a04e40e954ef843e4a4291fc21f247d53b638184c1299553ae31e867ea9d30bbca73c55f0cb24bcaa72c3212569538e38984a10d0153862af864d25e54fbe2e993ee95030d7c1c28a8129b1537e2cb85990e05537679f8f5708c63a3aa6dc61708ad4f5637c86eb0d014f4e9e993d51e8a149c7a146398c6618e429154b99ec6198c7b34e7f8e3652e25f6c71717d939de73b84611cfd5176137826b0b4a0c5a41fc23900d60d7c023945c8c5f20fc31754d98c9a12423d8c7b1058d535e021836aa9ab14d42959024a9a714ac2a68c428cbf14e432f54d182ae193424d8490a36746cc002518f8cb2463a1ecc3a107b20de2a67c01d002a4b0aa66c419218502be05785a704dd532ea1f8456a99314245a654c78a26142c2c354c58a7a2d328e8c6170976115a873c64f23a534ee05a80e8994f087419480b523a131a617b8c68981b1c6c8734b83981a531c5c14c5b88ce2f625c1cc0d1706329ca628d3b068249fc13a8c5aa98f531469d92e304ee316aa62d4c518b631245c182851819531613c8c0ca45b13dc91654498c3a0b0a8d5c60b021246aaa15ca371391077e29c8bd881db0124a2440e781ce077c07646698e1a1ef43df8845106650ac3344771866e051c3b854c383fa0c5aa60c70b031e135c51954bf8b5e290296fc69925bd52f627486cea6a709ac0559352a97718ec33f54b98c9e1a028ffc21523fd52de25e8450a96b38142318e4a9d4b405c75254b38dfe2e32a22c11128892d662bb857d0a450c161828b589c7f388c13a8e3ea96308eca57d491059146fe8df87b8a95b0a1c70954ab8dfe4aec16454898a7214b48014eef8a563bba753cfff2022118c7535093a126416aa0bc5110a12161a9e4c239282d4efe2c18d4ea24f193c1764fbf85720ba26aad23d039d33b604a818499a74efc7df8f4504ee39b25fbcbf719da2fdc05982851aaa4b8c66950a988320ed26a6c0f7127533ae76f907308c642a2665c21b043a24e2323c5cd0c8d305e31d94888ae3153416a8571103a43743cc824700160aca2c6c58d182d2e2e1189126968319d498d458d8b1a2e2c2c88cca8b1b2e2c66583991a9a2d042c68ceb0736096c04c4d4d873213dc27c83a1073a0264a508cea97170ffc5c5828507fa35325e4c53717924f22a54c0fd24a5529e29d85fd0b85424e84984612109529608484650c16112274ed4a51d3e118474e54a588da118c7f2484f89a6213a928c4d524a1201e326848c8fff201c3ff475b8eb605b2a51c3410bba1c0aa50c557071d522e271925e8347068ca45549f90b61aca5d6cca91932) (ReplayFast.packedGroup 6 0x50c82340818a3e14340a28641125602041ae83270c4e0d8c82340818a3e14340a28641031a1a244958707064e189c90a86b510a21ea418388590ed2215c3fd812523ca11c423781bd042a0444040817b04ee3d9a040c03f01360594119835306be09dc6cf8f51073a01743928080828b544c0a244138e1a15ac4244145828a24820eed3e51dfd05160a28303005a008c014851b0b7e10a4219842f03ba4f8447a827301be0cec945881d034e127c25482270fe90776219887f0852241c2df819306060d741b081dd081a13442208b6283bb0d0c21788ff1222100c87780b312561c3c48888b11f261354519414592522484a80833512560d7c1b184ef0d1a064c32189111bbe1ddc40d8747105a200c3db8df7120e1b944698b8d123210e4951847924a212e423d888f08260dd4458814503ba23fc2f2887f1b460f146f846e589de54046ef892b0c86206c4018777105a1b9448890911232377c86884311bc1434643f84351b6a1a8444782190ee117966ef950b086216ac47f856b0bc9424621c91869bef377c2138de1931e23fa6ecc5c50b9a230a466d0e3179d1e7e0cc94f88e6737646f0839b1bed0b7e466807d10e10abe43f8db509de39dc3cf873321220b7c0c982af24f22392069c35f06c2034a848c8b11cee21fc0c78db50e65423604b807e9213230c46a89090c8e2402843c36106c61ddc95c86871bcd421637c8424a10741ec43f94bf11610f463218e771bbe15ac1e8506391ea1c742b7475f9256190c447950906be0d8c219842f10fe23fc253821900fa2e343af82f711a5190e1af83630c861914a83491789e213bc48b4db5818e03146da5059873e416240ec07f00522072807c70b12590cb619694c09f274dd44584f8f843e073c7c6c1fd0305034e06984249da71c2c9534e7786660ce49f088c09ce310c421588ff1c73241c6f4c37523e1379e49091eb11c9377e2e285c71b6b241c2ea88c09b470d741af92590bd9324604a939c96c713a44584b338c4a1ad2597d2412819293e2e38908922b1a1c38586b4921b02d451948cf919e0a0413a8e38919f387413d8f06903b2f9c8eb455184061c0a282c2851e6111260228539089106ae1ae81ab0aa23c847ff8539008a1412117c35d06c608bca81845f08d2419a3cdce771ccd1e1e31688410e771e0c5a14551835615447f98f2100fe00a41408e4f01ee518a2a8c1ab06c60d7403f8ea704b63c841ae8fff06be4e3432f450586ba0d841b18fff2022403c80c90d1089108be1ae836106c63b047698ed51dba12b422d822e88932d8c39d41ab835601fc224855104aa14122a8c449035601fc1af825b0aa21de440e8b431e924b4c7b1455186be0d8c86e879916d25114842444980fe0b5412a844904b63e4a282c3631de63e3c29c9445149e2eaa0d5c07f06ba141416a81aa8a0b0d741b1906706be416c03f94450f361e1c5b481aa8897193c17543dd85aa0f74a22444986ba0d7c7798f89185e3e321eec79b0f0e2da21edc19906250da681a839b20950cde27884ef08950bfe32e82fe85b300443f383dc845f2434843926120f224520d5c2551f1101fe1ae835f06c64f2c686825719ea0f6c03f8ddf2012416c8428f8d006e14e416a8fdf1efe1e043e7836f2126118c1628eca80ff0f6c169835d06be4f2c68683690c0a095c597807f037e08bc6df8da305aa06ac6da422f85a60d741ce8fff1f120b547ed81ab805a146c20094a70e26468c31d86ca80ff0f6c19b82d306ba0d7c9e58d0d06d2181467a822f04ae2cbc32e85670a3e00b41a9836106c614cc2248037073a331483190671ffe3e242c582d50aa20b647ed82c323d626543bc87810efe437428286030e7a1e8c68c860b20ea19ac162928d1d824fd40b3807f02120c040d5812888930d741af93cb1a1a33d429983db045e095c1a9836106c6375c6f48de71b7e368c9cb858b05aa15446da89950ef21e0428287cf0c160dbc6fa916b058a361a1edc3db06be0d749e58d0d06d2181412b8b2f0052146c1b08363089206fc599839d20c6419c6638f8908022da48378789095a1f949788fb904de09c414a94a723d61a5438990c7119d2cce1af93cb06ba0f6c6868cf504ae375c6d193970a722d4c5b4444987b60d741af93cb1a1a33d412b8b331bae368c9cb844896670d7401b839d1f1211265b490dd0ef226521edc35d06be4f2c6868cf504ae377c82d8f8d0a72547484882851ce2100c1af83612106162c1ae905b00720d8c842908d1666116c648836f0f8e4374872927107b613fc0068448aa3b0d7c7c68363210a0d7482d836121061004202908d1ce2116c5ec87c721ba439493884fd1655530e15b82eb05d21bc4a615519835a0de29e5c36911fd4efe32793bea72f00e40228d96a2eb118432f4f918a6220a2655ccab0109202e37886e70cf90da6a8c835f06ba0f2c1cc80290a36161412b880b04de0da47c88fb904ee09e4733840520e53e461cc95190b220da25b4c551272d0da61ae836106c63d5c79f8f531ec2365c8ba8f07095a00e41b480a10b264f2a405c39906ba0d7c1b1828910163e447a48f3f1de6365c8ba8d1900722da41b44f91a7c20a241af835d0732164482d8fff1f12375c0318d19006e1e2439e808505f224aa405c35d06be42348378f6110163e42a8cc35f06ba0e64014851b0806)) (q (ReplayFast.packedGroup 6 0x30bc7ef42fd8052146c138825504b60204119844b03fa07d4104820505fa1bac91a844085fb020432783c50d0107c60f882fd03c60c1c47a82a90b990bf60f8830727c107c604082df0b0a0e640b2865d005a1434014851b06ba006c1af82d30c9e07c447a871b055217942e1856f05fa050c05f87a50f461f3c3bf882127a6359c7bf836b1e763d0c5e78d908bcb020416f85850c9e50b447a45cd91ca21fc460892923fe3014458928b125907c616f808100fe161424b81e30436239448881f110fe22c47c984b9031a049c807892d20f22cba0f8c91904360ccc040836106c613c40a4887f1b6a12e4807892d06421a24a0687c10f761edc0f8882b109e062c49084cf24c21b9c2688b330cf512e638993a485bf0b7c2ea8afc896f2e3425044b5a742344a23dc6f30d9511e61ae835f1a6636aa238c3a11f810b7e1af836305be2e34011801b02ca025c250807e88831c6c38c82ac85bf00a40f1851b04e6008c00d8165012e147c016835d0a2a0d7c1618253060e23d416f847110ea21ec4368261088211e416a8f77073a3de223cc35d06be3e6c1ce8f9888e3078c18388f505be0204011851504a600b428f82c30036059404b802908f222eca18807d112e02fc238447983c60c1c47a82df0102008c28a8253005a147c16180290a3609cc00d8165012e11e403e88dd2862229405f8261016a38b416a8e2688f3020438d80290a3609cc220856f0052006c05f8261113e11c605a8d6b05aa35ba220cda505aa368216fc0230052146c139801b02ca025c46482df10e222e4220889b017e098405a8d6c8883143428d928b11b20aa42e188d504c216bc6d9430785e6234a0f1c1e305e6234c04082b708960924a7a81fd0052146c22042af844202ec8a741e391ea053c040871b0ade078c1b1836123d641ec4558351045221fc15494be8467193c177422f818a1dbc0dd41e3829e02041b1836123d6059432e802d06ba006c1af814308e213ac11788b1024e3b5c7618ecd08c2463433a8ee1185e3a420edc6cb08021b220a7c8f50e2e4f8434a80290a360d440f9826f063102060a78233010224ac48888e51cee5424a89892103b621fc10c8db5055e23d438b830703c60bdc1a888d303e644a2183c2af27c2020447282330052146c91888b0855f076c43f8db5029e086411995131242020447286952a1224ac73b89110e1e0be40f188b1261a234c157927483c713bc18341db8466544c490814f01022394488892b22a622c40f1823327b623d20a7c1db08620204472814f046613a40cc94f7111d11c645884d51241053e119951303b624ac4888e770c8621fc45889211b6a11c40c7821509de11e44699091029e1db223cc23301022394014851b0cc24fb4124826e88e3223c3508918859700e465541db91fe076c165888f116224ac15595011252377c2b585ed046620e43e18bcd172223d2208c4010d950f4634a86cc8597076c119808122a623920edc1db11fe06a411984e9059608cc014851b086a1754918841083b722c411980290a36076c24f83d10b7e53cc40e43d187a211be2ea843487a300a400d80bf0a3609bc19ac8cf27c5076e19a82330052146c1af836106c6055c24a86f907a210d42ea8425082207fc0ed43d187a208cc2df84032a2e0ca415280290a3609bc53f43d1846600a41ae801b06c20f442df80bf08190f461af8363066a055c24a86f906c210d421281ff07a2104604088e487a310d42ea82330052146c0ed43358046006c254908c860f049c3ad4233925a0c1c488892b0c4e1c1c19a84f30a3e1434320808106be0d841b188e51cee190c8f5892109a61ac42378851210e1044119840121490c1e488808106c20d8c18384d31bcd0c1e18389111256189c383833509e602041b0836311ca39dc32191eb12421a1c35a885710a2211484392d50b9a23049f082f505f2234c44782b704924642183c9111256189c383833509e6147c28686410d4a0c1c2388e7711a611e425183d10ebe24a223cc479065623d223cc36306c2020447291eb124224ac3218e770e0e0cd4279891106be0d0c11393e11182173440d8803212224641a886a10dd24c6a238c35f06c62e34488892b0c4e147c286864101020d844728919094647ac49090af09d6066410f84032a2111be84b8401213911061378312866b0204495836106c6241c4728e770c8624b4214842723d61c1c49488ff1242377c2b584ef0d0e43a2183c2831ecd08ce1ae836106c6419484f84612145076e137915081371bc4365408181360204458414583b6434a04dc09b04664984488892109a60512119c91109a213940a241bd9bb2293c45e4145813624ac3138233037a1c1c344851f0a1a0514320833506ba0d7c1b186431242234c2778193060e12d425b83d1125210a448384410822424c830875f08c604f476844418e0e1a2419a877710a248ec83143d18c86189c3838ddf07a2206447f88450d424b5417b888e860f189c3838689100a214419286b4846706f404d892b12222464321892111a642443ff884e837b24441af8363171a245c495809b0e0e1a2428f850d028a190419a83610c4e24643218921109e10e43db90a12116206c2088ddf120e10a4494409b828a24b2040c145125a06a483c8911064e24ac0d4851f0a1a0514320802d06ba006c1b186270102) (ReplayFast.packedGroup 6 0x50022b6c0dd0bbe4f2228fc6010559146e07e80be8a2b0aac05f44d58b0a0972237c23b0a1e147411c82c705523c6c7cf846f04f2170c7fb44b7847608dc17582e90dd20bf223cc7090b5e1aca23ac23b027a0b1a237d28b17225202219c709256902860d280a086c7176414f43618d761b4c35c42b18de21ba4a82831682db19140a3875d0f4221140b691230cce04949504247848e13fc158435f873a14d401c82d518822da21aec47f1ab50d4e18b8313066716942ca431b8cda19cc381430789fa11d20f8d33101f2442403380650fa5078e55d89e709ae2ad20decd5b0357539c8e94133808604ca0a4c64b0ac904ce6fd836c81a7135426c8af08183085c10a8956814308ec11c869f0635020610b821510ed00b63889314805300a46e3839f205d00a61ce839b1b9d006e01680290036178c183402d805a23fc014801b0e220d0c2f180c110fe08749d789bb0bca241a016c02d01021274447808100361c441a180290bc603041ae836304364ebc3de87bf0eba20cc4889509145e0ab480b85d50c76241c94e892c805300b405080810b0a19d408080290a360a8c13782a711ea006c060835d06be0d8c47f81e31b8a03f46ef891108c238dc9cd8132814310c41518081054e23d40a484b90142024c32680d30b9a23fa0a4c01b0bc6030421581bd125a16bc19581328143020432784b880ff14d41b6402d80fe0304040865d06ba0d7c12d84b680470e7c7fc401b86a624a4214843310fe241c0d580a10666006c35180c701820aa423788f4803702840d5808108f20524011801b06c61454016863b118a240c49788d9066610a4485864708662474a68809703e100b623c88ff0a2a06ac0408149005a231449788d90e3210a47de890b0c8e2472016c35f010206ac28a847902920d8438993a71f7a00b448d8909084a034c0fb8351055900b6060835d03560284199802d00460d8c0f882ab265e3a944884515814206ac04080c10cba0d8c28f90150a2a5354812856d22191456040863b0a2915b606088410f062eac791451f8a3e028423c839b054a240228fc0a103560204060865d06be0d8c80590070a56145431d900d0c1618ac41d87270ada0d7c0608363200e11842b98f1e8a2b0a9449740a181420a9449440a18052146c13780c106ba008c1af8ff90356400c0168479003602841a9839f1b7214360bd92c286a711e447f40a188f223fc1ae80c106c63ff475181091f420284011835f1ff206ac801847900360e7c6dc83532586180478e816527a64b621a9c0c106ba3a8c1b18ffd08be4004300840319a50286060808106c20d747fd859301420524011851504a63df41af8ff90356400c2a583631ffa00b423c8353003624041cf8db902024b0c9978f1d29a23a8ca4480411236244c084843b171506ae0408583125100b60a480c10102147c016836106c63f2c0d582c323d61434808858327e906ae040865d035603047e8450d8182020432e835d06be12de7908fff201230bc80d4479885e24a20f8c0c106ba0d7c6dc8dbb073618146e04149829207c449482ab10fe0204327858306be0d8c5c6842f018202044478db511fe538c03e846fa01e4a9a1bacdbb07363702199c0c106be053e1ce83a1201505269f088f5054e05240a742fd83ea0d420a4c1f106be0d8c5c680c10102160c2c288911236230c440890102920864062926f00fa48ca0a7c8f501020a9c9f080290a3609bc38d81f10c9e0d7c1b18b8d06c20aa4448891b1186220427881490672086417e91eb029e15bc491892f116a135c0c7822e85fb006c040871b01821434014851b11ce15bca168261017e170c7088fa483e3020449493bf0102193ca19849d233e439c0aa80c100520d7400d8255055623fc0f182c522d202fc48888b110fe02d4a5a41e381820d741af8363200e3ff41ce8dbc81830bf419981e30102143428d83630182403c0f885c306ea24b4195888f125253446ef85af1232243c278882d105e03f4843882b29fa1b64a87437588de07c615580c103e224b216fc403039d07c643f808106c607c4a6882fd0182403c16f94390f821fb448c8429120e0dd48f882a511810306060887f055612dc49440c1896e24a40f180810b0610a432182a5111e00a428d826f0b7e10a4a8982fd01020b7c1b194d10d0e030423c82fd043a0b7c1af83631b6a24644888921120e03a421c837504fe4222343c2df0e8e1fa448c8e391181190e07082df07320204011801b06c6025ca688255054a439c2e6c9191182234c3238906896f173425b45ed884a10d22f2c5d50559173607085e308df0bf41a182df073211bc15644b785fa0b7c0f1808106c6223c43f8ddf29a2246415188c1096e16ac9cf842b106e241c3f691b0896f078c44782a3118202041b194d112320bf407e94fd1ce22d8c3f787c317990bf617e8081181a23d2183c08111ea1c6c9f0836106c617348f5814f0ade420a17ed51703c6224447a82a710d24f8444382fd111647fc60288852516225217ed51703c6224447a8081054e21a49f08887018a171c38d814f0ade2254902888485bf23fc04081f1093a32420f8c88f03c7078c16f81f100fe05941af8363096d078e0f188d305e6545216fc43103c507c608081e383e2096c16f81e305fa147c01682c3078a020432e835d06be06ac7ed8f151fce))) (q (q (ReplayFast.packedGroup 6 0x6ca424651803619420d1c01b03451b4e00d8d548d73006c91e45bb803616ea324c01b0c911ade00d91568d67006ca0c46b1803647ca353c01b27811a9600d93988d43006c9b3468d80362682010c01b00411a2600d93848d0b006c994464580364d322f2c01b132d172e00d8b028b63006c954458f80364a7a2a8c01b2411148e00d91068a43006c8a4451f8036492228ec01b2325145600d885e89c3006c89644b78036447a259c01b222d11d600d90d888df006c86b44498036436a017c01b005d10fe00d8522886708ec11b9190885b09e41428e2687b714c442a437f9c1e09fc77443459ef609dc7154339807e387a189c2010aa10c2610e834c85bb116c22440d981b24afa16dc53d14b10b6630f94b685171a4c90b42418a6a316a117c5391ddd08b6296880c83bb05647df41bb80360a242b691a080bf13bc02f416d864e1faa0a2c34312ed04361cf84b28103185c61b402b85ee307200cc2390ada06ec130802b003218143008fb314fe10bc21483ff265a3e9c7d4839b11f9006611c802b0ada06ec1308efd046e3dd408680e1003202ec53f842b08620ff4080932d1f4e36a47d4853900b633c2015c1bb0ada09840b680e1003208dc11c80bb1c2207740a2842b08620fc41fe932d1c6600ac14085391c6a04049b1839d26e100ae00c808109d24acc0cd81a90d46148411d802b04723be47818f0909c2115c78241bb847608e4040919711c505b60b6831d045e23ca0b6c23b047202048cb816d045a23a20b6c23b047202048cb816d03762222117c2a9021905b6086823b047202048cb816d0e1e0aa446d416d848208ec11c8081232e21cc086816d045e231a120c019047608e4040919705f24a2c46d422f847608e40409197046e463c47082190e2a00642b788db285e237a0b6c23b047202048cb88730432043417b82a911b605b41a6410d81020064945810c845b020411d863b059106ee23a80188143038405041918b8e35ea00cc019047608e404091970ada0984471410d8ada028614482ac803308ec11c8081232e238c11c80a1064608ec7cb82371eea00ac00c8f9f05aa043446840a1814202040c8831d27b622820c8c23904763e5c11b8f75005600647cf82d5113204361639191028502860138019017e028408688ae828b08e49f58f0c821b08ec11b823906463dd47cb8e31016a21dc25b886f05aa11ba050c019004e02fc11d82390102465c2b682890686191428f8a7e810315b411d8027045a08e400c868d068a0f6c04080a1028a06ec05f8e11045e23cc47184ab0e161b4c13086a10d121ee43dd8f971dfa38c488e87a9105600f491392a506121acc43388a703ca04340c88b3507be0a341208fab0b960b620ddc0810ada238c13082ab07b60d14287851d0472170c7da85af124d0516287851d087e08e41ed856d028a098405083450d1a0a2453f8fb5016602ec35382ad085e10a430283ff265a3ecc7d38fa9073623b45fa8878828b020447140a18102238c05083db0ada08e41308fb1028a10047da414584720f6c2b682611dfa08ec7cb81a9068a14840158e110b62073474c810708122c047d3858f1f59028604083db068a1a342b680270472006405088a1113a098434487951166051428a8e10828b1a2438594e5028a483a050c08107b60d14346856d0376236c130818d014106ee04083450ada2ebc3dc87a9254a238a050d2a50f5e1eb43d487690f2621440dd843310ee23dc216922711dd020611d8239062606640508345010208be117828a810308ec11c831303320b6c0598081068a1c2c0c583db146622ba16dc37f047608e4189819907b6143c013851d003202fc21f8a7e85171ae4456422f89ae247a040c23b04720c4c0c581990d6202841ed83450d1a15b419c8027046e006447888cb114213bc26b828b10ee02fc04080b5045e38a416d8e4485171a3411d8239062606644508345014223c426b84ef0d62232c18a868507b608dc1bf84050d4a0f6c1a2868d04720a2c7da85af055623da145c68d0ada0f6c1a2833904760a2c15588f70e1216bc35b8fd705ba21421bfc3db0a1e147411c837f14fd0f6e1a2868d047608e4195832f0bca0f6c45043458d1a08ec11c88f9068a0c7419488eb07b622da0b6c16d0f790d1611d82390ada1b6413088eb062606641a28883005608dc00c82c7059252c40a180910eae19d412e46d98d1a23e411d823704723dd47cb8f9f05aa235c35d919112620be4449434584760d1446b86bb295d0d162b6868d047223e41a288eb063a098411d8f97046e3dd416a8f9e868b1a3447c821d0ada031407083390476009c11b82390032028418986b1033224940c588d7017e22dc2778329016a38a472282d505b629341a246d38e1650345d7886a85bb0b743bb46bb847608dc22546b989a622a2358c23b046e08e418a83130de24492352cf751dd609e47c346a18ada08dc11c8261064a3dd2346c23b05921a34a4845d5844648e22b6c8bf0ada0a84479456d917e0a9445f82a3124e22fc2b689050b8a175411c887d043a4adc9dc8d7a8bab22fc2ea88e30d420c7447946a1854222fa346d43104763034a4082c68d0f055c8854667878a0972323c70b2871191618e83291139190e10e93ae8bcb23e419288da8bab08ec11c8313062a07fc37993c88b9b081414f4573843a) (ReplayFast.packedGroup 6 0x49402b887116150d6e0648b3d07321bb427b86fb06b61e141e9931b094219ec616917a86b703245a8839901ca13dc594835b24862ce40d6849f0c1619743c3435b8732082427b81fb02fe1282064c62f0732217c06480e5006e10542c686ed09ee1bec24f84a10cba19ec8bd8857248630b443385371efe1dfc41286f50c5618b42768c9b0d560d6a276c39d09d91bd6410860b073a338a317c0e508731644439412f8c1618ba064c0e510da03243918591198d032620a858d08060324097886d024a10e4417805716e904be20a858d041207ec0bf814d07f604ba170c1fb041205fc072883b22e60264030865d021621020a6c4f707321284391412f81ca164407280c9198e2ed441d8167029903966088b15019208240fd812f01ca04940b3817f05c219745fd886f0132215c33a8c0118560e7437a936a81cb04bc32e8b151742039443a809910ae19d46168c0118562fec37a8461073a4f42097c6fb10ee026442b812f1742490c1e1931a90ef082427b81fb10ea05fc2514875962a03240858567082a1634092805716ba10245fd83d9105e198c615487390e221cc20a84010b1921ce20a858d10e60fec5ba4873882a163414283fb19ad21c620a84030b1921be5fd852b0742459c60592fb26d230ac4328bea90bf304420a858d080610045c382851a7d1c8e59e84150b1a1c8c04c83a107f6331a391c86d10bd12be58a8b29041b0114438420389ee13d425740e59816490c5d040cb806e488a064c20d041207ec1018723024a05fc0648399019503260fd82090e4604940bf820d04060324065c755190d03260fd82090e4604940bf820d09ee080c27a8c87076e31f4064883b192a45cc32e80ca8193049404c80c901c91c8e5f78b21006e083410484f703f6080c5d48c8710de127c251839902ca21d463e8873192a053442b8c8326461a0c3bd8b42829b02640a68723261d21d65d484150b1a30b4204805716d521ce9218c85073245d2437cba92486321401b865d10de19d442b8c2d192a320c63e860b073a4f5a437c037082a163404c805702162dac9118409074231f2432c535235d208e2bc843e835b2d4459c84611651032e9b586090c16114464240c983f608240bf80cb02164bec27b80430a56032459c8b3d08c61284251839910dd032602181fb041205fc08584f701920e840d684a30cba452c411873d0f9e0214426816708c632120d6c20d041207ec1018c871a2e06b49a7485f8732217c4328ce690e32ca44318b508f0b13dc27c8785074a141c551486d882a0fec2c647238e4621b2437c65d249a0db2436c037163d21ae2958c3090d30094138486796a2336c1ce8cfa8e8743943f8874290cb2cf41ce8cc690bf13dc27c94a090af13dc27c83b12941213e29b93cc8deb182c3068c0b26d22faa363c52b00860dba21ed103008626f220ac4150d8e213c0a6823f0dea49dc36386f5082a10f427b917b012a18ec24f46f58d8e105421e84f70c76128a20ac6c70dea213c43482090132105410684f703f6080c27c8cc7190e215c42f8089012a0e446088ce70736197a42bc86710ca105437681fb10ad21a6106820903f6080c6638c87105e2cf2433c84f0dda1bec340484f8dea10544278cc725fa3042432c41515b9217e20a89b890af0be41a88a8c8deb10f426886f50dda0ff43664851a58e151410484f703f6437c250805102fd213e21c86c6882b1bd421e86ed09a21054366482f813254640a644158d8e4bec4178851087a1b1c97d882f194a105426886ed03f6080c2348bc306a253ec8cd482f87fa116c64d8bfb050210145ba46c78dda1bd4268843d105e1b1a21ec415109e10f456f484f89ea034c42784d313fd213e27a80d313f120be427886510ae490c42f846b105d217e5ed846910bd219622e845b10bf0ff466d48579a5e119c428c3fd1985213e26886f50dda10f43658ade887b10544f884f50879211606385c523d920be4178bc690830104911483b841207ec33a9173232a0f240bf47878a6a1e1a417c06117b611742338bc3176a0ef41e944778c12182c306916f18d510e633a83c32329105610184d103f6075427a841508720ffc1f98c9b105e328221cc83b082a10e437a832b064a211425684d3108229b423b928e908b1bb427a8844882b20ec26881fb0406074c92181d5194a213c1f98405082a0a0c605484f8dda13d4578832b108b15bc54a48418dda3284195856f151910e627b84f515d62bc421c8ade907713440fd820303aa1bd43769360905f12b422d8ad2905b049402b40c980b6017406448218c161834661936918cd207622b86170d1e1b2a2edc6f90dd6176c2eb88190cf90bf6158894b05da1b9c17e45ff8e360bf489345f58bfe17d22dece8304ee3f3a2dbc5b70b7a10fa40dc5b90b82192240cc63d0c6a10fa402c8cd25b9200e0b391aa8c5f14e402284610c5d1ffe8e582c28ff70a3436d92068fd702542e947d984fe3dca3e1c261276a4a922f3c5af0bcd1ef629d85c28f5f01cc57d457b8af615d421f47ad89ae29022c0c49d0b011e9605a91e28f43147c0e847958d7207423c9c0db005d1dde03b802e8edf10fc42385868edb086403e8865131d1d7e3ec8b688ab7156ca0f475ba1d6346231cc257053d006e00d863881db006c076472580362d62372c01b29390fa600d83e88db3)) (q (ReplayFast.packedGroup 6 0xe841cd8d8491eb360c1cf8ebc8ca7195c329843e91e31b64477c1a3099923b613885190585168e2d181ac91d73d8c79f839b1e9123a66cb8f6307423cfa473c59d087d239679f8e8f08d23d82471d43503f6166445c48e185ee268a46fc32f135120ee0fb8205107605fa46ec5d90a424ce413848db81264c4246cc6ed0b86024c45c48d78156037a46acd53094d234e4f1832314c123467f9904b0cc6413a467c663206523361d08dae919734ac65f8ddb0736378a464c0390a5632ea238cdab119211c46d648c987360e746d846838d063fda463c6490cf523160b9817902dd228601488a12051230e73d93431ccd23064a6832512b522c645886f1097122fe053835304d522f605280be917728ec17b89a8917322742e148b782ce3b7a45ac23f163610dc17286ed087d1a0e34190549167059c9b248b18c761c4c36448af83fe07dc0e948ad8de21b9c33d4895915a22544ee48ad86560ca44f441cb839607140b748ab91560cac19489f491572a4419789de914b029c452925291533bb477a845b1de1229e8b28e1a914b029c1aa81c700e210220b1c16302dd228681c83a11b91227e10f87f4913b1924107489b808e24ec939846f0c5d226636084f6912f1e0c9874895865e2a0a449c487072122462958c42911f3cd41d08d8e91170d242e5488988d22f72443c17502fa05ba442ca0b130a0be450b48839a9e19fc2a08648910338843318e2490ff1ae40b7487d822e00ba077c0fb01de05ba43dc46f222121e6224849490ef02c40174875946e2644a1548738a6e2032438ca7d05ea28fa433c86710e239d413b8fc290e309e41428e34898b131418947438db21332098c31104e500ee08481b300761d0c3a9813090df0a0c436c2811cf921ae0d183e70161219e70c8f4f04fe3c02432c1a1033a00ba431cdcb073a40d242fc1f723e9215e19f815502dd033e06b80cf086921468e586fe908f0d040ab821f0a461fd40bf808d0d7120ee09b813f03750bf615b82fc86bb0e941ae414d89b205321b0c62709b20d82417c5391bf920b60dd829e90430a44057481f87560d7240ac07100da05ba3bdc3a10cbd1a0e75c903b1ba22054341877b045a3cda40ac05d073e059c01a80848ffb0c2c0b747d39aa611523d7c1c102dd1e8651f82f713591e1e3c387a11db6119c75f47a188b611747644787a7623b8a3c2c6950d951dbe056816e8eab193c33d472b84464a4a391c3af078a124a309d3c51b2d11de32087030c26185423b4703a806190202bc0570f5d156e02b855a8df7015c3d046f580ae1dba2fac0570be907c602b81f08637015c18d46ed80ae537a359c05729d918c602b94ca8c5f015ca77461d80ae43da307c05726a5183602b94488bef015ca5140f580ae03d22c6c0572839148e02b86b28a3f015c9ae44f980ae50fa27bc057287513d602b8fb689db015c86344e180ae4412257c05716c111de02b85f68873015c646443780ae187220ac0572521102602b852287d7015c94a43d380ae147a1e7c05724510d6e02b912e86ab015c3e942e180ae211a159c05722d9083e02b84e0841b015c87e420980ae3e8a101c057221107ee02b90f8835f015c40f41ad80ae1c0a0b7c057041d0536383921a821f049c4bf410b843e503a072cc3307da17ba064c6490cf9026678a82d51de5018602b82370d7a1b042dc916d087d017e2ab92f480af017c085885f09f213dc0648057073247ec07286ed0df6018404c8043073612848ca81650cf64bec6718463021226f4435410b90be015c1cc80c909ee05ec250405f80ae0e6406484f90c0a270202bc0e50192042c0a683c700be345c02b8463035a304202bc4150b1a015c2018b8680bf042c064814d078e02641d78ce7160a039403c84f709ea10dc97d924326d235145e38c6f008611b4071810f0c1a1f1c3e887cd26d61e643ac88250cc6017c61e8815028e084c57387fd02dd053608583c50191042e08584f7093e10e4608410f81ca4bec9b48d4510ca31ba085c20902ca197407280c9082a163437686fb021619f40bd810f029a459c2988535080235920a6c0e517b61184305887103f5043e06482090df61bb4085867d02f619ec0b2865d09f213dc8fd80e506aa13d40a6936908a6114408280250c12146412c83eb041a2f6c5d48bb904062e8c5de8871046a0b540318b57021e00fc0d7420d89f213dc06491fb01ca0d54021936b19f6325463b8c511a2221c411a82d500c62e6c15981af813a1caa0a6c0e5082a163427a8d2f178614d4318804308da1a8c0d791b28217082432e80e501921bb437d814d01321a04085852b02f60184021927c829b19d40a6420981921bb437d8755259107ee5ab803f10c506b632f80e4829b10542c6820903f61bec27a8c1709d604f40c140e590da2fec438860e8193032459e80c9035a2ca40a6859101c906b60d680c9082a163427b8409093e45cc58583bd105a45ea0d6c14d019203940d682e10cea04941e78b2305062d2a0d6c20d0cba053406486ed0df62d4433d83bd165206b49219369161e11dc9b541ad81922d440a68b39035a182c257420d89ee128432e814d019203948bd924316720d6c33a8c2d16a22ca40d6860b04190d6e32e814d0192039437686fb013219ec085885124460114594414d819213dc1cc835b10be053424f917b0cea) (q (ReplayFast.packedGroup 6 0x1a9a652c5570849312611c8ca486ab08e402680a7189211bc1aa4d2b83ee44ea68bc71327f1344e2ab892e84d309a414f4d118bbe43c406e94148b47168c0b74cfb895e10fa678c65305dd157e6a9838f163a157c1774ce7a4f60cd2671c2851ccd336e2ef8cda990719341ca4b0399062c0c14182791f5d320e6418f64982742e46098df299b7037414f4cd788520e3a633c26718cd331e0d6855b0cb5330e00e81a7102932fe009946c9977194c1754ca5960220623ecce250fb23c3a650c27d05063bea64dc5af13952c062d085a5041929b63e98c3282270bf412940efa55e4d0408a811301de494a530cb011e4920ce4198a6d14c23c9264ace13192309ec77d4c8d82360b0a643c051284929662d78aba906729b452c94ac8bd31efc41985e8902f205c0639170990b0a549aa4c839e0e09f4798447988f2243a2f4c5af0bd111e636d847894db392478d82851fed08a6114871b06a10c7e4f88a8d063e29b263ec001274531de7608ed508b63b7262dc2811d0130469d9905490df1464608486d90da316c4374c6f808e09544164c6b9d1a4f1a633c1bb06c5316e143850497b73d5c3088f14978f14dc8604a7f9c2229fa4ecc11b0a290cfe36086bd067d246e0fe8bc69233068c267411b82362f6a469c9d911a517462e885648f0f24643c3846b12352eae2a086ed0d7a170a2d1c4c51755167e2cf85a2841f00641074c2f808a30ba629c713118d249e38986ca867f0cfc49348778d7221da628ce7903623b72621c30b26960b0a620c5a5063530f6327858e986f20644d44c2f807a01047044c2b8c761b3a60ec45b21550d36389834c9823142c2e14c0ba1c64b4a109c213024e05b626c816c978f07d40e748c987362322452d33f11492c3e01b8f7e821f084c08740618b8201823d2c3290f4900d6232803483e30f140f840f5814603d2369c0190da5148e10f852293830e7c587492b853624aa46dc2ab11b5222e2f8888a8fff18643ff46398bbe18e2346c6590d191a6634c8bc685831c344e0415982b20b023c2c1551be1188638b87848b6f00642db40d982a60362187c621061d30061dd93ce97f7023c0458bf5803200ba159c23f05652fbe10f942095032a04a1340f5803a03d2486c3291219163e984858e908315344204beb8d7249ca5eed06f20ea11ac760499385da4c2423a491b88be246c83646b1a6121ac2470c2f905ea264a223c44711c128fe4e382f314ad26b651f89ad05e629f25edc11f02dd2f1e15f83148b6300642d84bc38e3219ea5dec30d058d2ee609b8182907b1c2c905883c976b11242484273815a09ca48cd18d123246743c34bab87d618c25d4c0ff01e205ba489c913035919e638a86cc869b192433c86bd0359085e10b834c93631a544d84ba38de61b322ddc5bb11612e8609c8141005d2e6e09f8137005d16ee2dd864b0971173e2e785d1103244aa159cb1b05652e2e00c81d503ae012435c4b87834613225bace1f04f63c225b5c28104ea38ea01dc45f00752da67f98f210502393a5b1c30d24252d2e9718b4a861f0c3c08f82c296c3392478d82771f3d2d767d88e5d04ee3cca5acc5410c812d5e1d9814896a338dc4554b4b97e22db413b8c52967b488411e4b39835e050a0b1c35b02c52cd615b91e8921719544854b339f42392c13b8f1c963f2c7c1418b1f04f23eca582cb051b390e5e0398157072d2c165828db2965f3e7c78d82791fed0d161a28ef6965309e41428e3c964719ec9638680961f14b45874b219642362c13e8d8e964309e41418da8963f4a047854b15835e4aba587c037197529fe53f8e3f04f60a047864b0b850a0a1c795486f9c3a21bc72d43db80ba0f6a4eec5070a261902401c9dd0d4d00d601a8802960b09d46e84b03a7263f22580cfa504ea3fda57ec7d122052bee237802f035e060a551c5a504d92a162d281ac90db41344368f6494c30a047294a5985060a147244a4f9c4209fc785489380ae224c0b74a4da06237441d09054948724744658a41850e22823fec33f0ff928ee6cb82851af11ff60b087fd222528de9f38a3704fe4fda51bce1304f238ba519c1610cb20adc1784a2f8aaa196a342c2250d0a46624d8c7150d91262e51789b113160bd44cf4a318c420b22517ca3105e60be4521447d93462a6423e8a92941b28349138a84942f0144a0d443d88da10f2505c489035927d62d4843e83f307e4103817e93d302b413849e38a7625da4eec04d030927063838af4937b14d429c93bd1ee51a1609f86849377059c09649a98df21bac33e49a18cb21a224cbc6990d3a1c9233cc6490cf126464438c58930b350485c49778dda170a4a6d1a90cf6193c12949458cc63c3a49bc5c10b72194a498c50709e91d5638d8754925f015c1ca492d84420742495d33f03ee483428884f4925314b487f49278ca606b2492c8190cf5247648e8d77074239ca491c51322b124866f99073074242e2444c539111124767328e6b073e35d248dc4690f0d24663c3846d2319245e4aa893705e62512489d22d0caa10fa3d6c7070f5924462548fbd094122ee45d8a9e92170e142b24909a71e35e2470ca3511c22a62483ca7d00fa268a481c529100b198c40248b7916e37ca480c4a10e263ef247fce6f0cc639aa47cc3eb22b123de236846b20dd23d647a8ec51b120e7476748f591ea) (ReplayFast.packedGroup 6 0x16e42e08019055a148c12e8291049a10fc168813f0d3223c45a888810ae6276c8c2893e861f4fe4437871f055a0d0412e8e4b052e0a6432d81ad05a20b2418788c48a4745e4866852290ef32144b243f58a76208a16bc40508020fd400c82d705420b44164811714de21bc43b934119cd21de2b78223244a1ba45998d4485af0ab420283fd08020fd41cc801905a20b2416b853b0af2095c43b9341131a16e421f82bf02960cd24c6c809066921de57082d10592045c00c9423219a20b42ce880919e249b43518c1d151a2b7409782f905ea263216bc2c9055a10141fe842708020fd41cc85ab00320b5c9d4808f04ba392c126829110a2307450e85b90b8210fc34c88810ae50b5e16882c9022e0ab420283fd07e210041fa83990032508c865887704ba2fec058826505ae1a8c8e394ab183a04bc5ae8adc85af0b4400c886f1012351471f8b75183a2a3456e93f10a4a0be416b4c9196a222045974a6f8b7217045374b978bde1a4c92f814a96eb389c2859164965f2cbc4fe4b6b875a01da5aecb5d29712ccea11868902ba02e40ea48ff8b8a2862440c8810b2223fc5994a6fa2b607d438b833b0c4211ec04d8b7487eb29bc16882c9022e0cec1fa839908020edc1e184051c9e2dac2dc85c10c421c5c8ad847b013607d45bac6a10c192dae15093f902262dac6aa8b330b2232525b5cb511bc222045aec59111fd2d465b58b7516b9044e2ce8c97108600740894315a3be0c5452a4ae583fa08145cb4a6f880a29ba570c47b262129be1db83f50732006416882c91c9e4d0464b8c91055a093450e85b90b8210fc15f84472336355250ec2c910a2111c5a88d54903b28745378ae5180a2b823cfd3d91b1d0fd61fa84a300324a2c43782d10542050440e80b924fe1e7c4d08d44903b128c1fa82d10ade1ba409c881c91ff233c14088fe9103220464a8d54903b10041d585d5219a207424a43f5880a0fd40eb81392196508c00c82ad07e221dc72743f589d221bc20583f50946006416882c926760ab40e481391c7e1adc1618db904ca37da40ed17710de1c5c40e41d58d720752732c24d053d393e1e293ba90ef0a4412588769bd7166c3de4c91878a393a5b0d0c9200925165b082811921233e467902e910322044a2827b1bd63ce24a2c9451e15397687882ac9587167498f921292cb21a40d64573951e2b844b28ac313b615ca727c3c31c970974722c24905592dae5b58b5c9c7f09246a94d8b8dd2362a71dc3ad084937ae3318f349b1336246f54e3984ae38de8d38252825f3c8480f8fff025e404271ac25304b938ce0aa86530d4138c612b8d529a6734cc0c34e2d8d4a061a500c25105dd27b689091a5053d02c60cb80b0927f24fc4f28a010ae627b2232cedd216e11948534e27a5ae066c56a436986d240aa55fc46b157d352600b8d488b47120c24085a29c3f416c68c8f889c3b068c6bb4e0f80d60ebc57f4e09a68226945da4dfd88ce4bf26fdc65124c5163635e86c10b1937de0a084491b79379e0ff84249bc7378c4b14b2f965e2bda6f1c97109a625aa6f0cadd13fa136457b4a0b89f2282a139c1d5229e09ca6bfc039008635fa167c4551b760b3a6efc0db04a537766de8cbe95ab459496b85130e852afe2338eac839f07fc0fb81ce92c32afc4b08a8b0ae62b523c9c0d70f25376637693ab035911ee375847a9b8b046c3064dc19b8e4fa4814409b8dd2026a6dfcf5708c23d9a6dec1c9038605ba505d177097a282c6dd4db9838605040b78b97816211225becb7d08c22e5a571c4b30d95259e5488ae3158a15cc4b34db3a3ce13226d1cdb31b4636e26ddc4f922c936d68588db4983b30749ff4db99e7a3d1a6dad06b08ba41fa6d9cf6d287a3d026d8d0bd20ee11848564d89a7ba375422e8ddc983b30742338d88983b307483a4da58dd236926d7c19b099136b64ff84d313f136ae1f885ec9b4b1bc437c89129b47119c22d8f5e9b433cb49858efc9b171bc437c86fd1225362622e906690a321446194d858ab610fa6c1cf331d1206cc70a4c838032320a684cd09213641841cf907e9af327c405a896290d3169418688690c1935de36c84ce9aeb26048b44cab8072016c655487190e22ae26b7c26d015e09ac28c8025240135b66b68a9b065e27826b6c32b065227fa525ca8d14960bd456e4b07977e2c1c21f4d6b98661a7c37f4d6589661b2265ac65323a5320e4c08df0950711bc8b4476f81561dba3bec83b053d06060c0877c9453005c65a4981817a02e4237497982e6237e28f92528b9b17344c089788b9b0ca446f437585ee28a20a7c5cd0465008e011814f06e91d6e6df875b1ffd2916465847104f23d3216fc64b1905074e16f81d293672a0c4d982f314893286385949e947f28fc54d4b0595360c7453b4981865626024cfc9b30656267a52ecb21160928c6057840c939f28c46a2475b873a40221bbc75b06ed26ae9bb8a7c828b05144e7897905ee27924adcaaf13560be453d4023a006008c6dc49538c0a0972184c30923762b62460c8c10656256c18e895291230c941958a5c860f0dac1838890965f135c5774a6194c232845974d559e3616447f848cd9f8e23347dc4d4585924ccc168486390c640aa3bbc0b10d4a1dda6a0d181079e453269fc54b0195157e861855e9a670e5c1e5471d844e1c741a84d2f844e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x227629d889d2869290622d882e947b08e4237827104de06ec3174a139f724bf478349e58cea0f0c23b47d38fa6214206fc06501bd26f61c484928eef1ddc4ed49319cbe09ec785479fa6c61e7c13b82811b5124b6254931d09452476254886c91b321dca2e48d3810645545e748cd84de09ac2d28c7290af1694137478ba19a453c30747778ad6234a3a1c7431c1631423a1ceb31cb606cc82446a58b22363a306ca03153e0cbc4f24561804a0af40a544839236183c48d8414840f0244254410d90ce293c08684b482ff0a2c9fc874281a3120c47c40918ac20244068817f040e45a20bfc0d1017605fa112c551030505fe068813d0c1a089404882a301a20aaca03885f030a055c1e1849f0cee19d4949842b02fd183604880fd01a204f430645b18b6236f2306c0d122fa24b41fd83ef2712089415180d10f164a4c12e93010c19158609e80d086bf36fc79f412f82a22ee2068c12f01a22e0a097c10101fa03440c2835f11e2089488c8757025e0eb45e3412f81a208941518187030a0aac097813f1b5a1dda097c43106be034415382250546061c0aa9119030a0aac09f8019059211543bb853b08020fc460e86a510122d8c3518927025e33d49c88b7125fa2f24833435f81fa03440c28225030e055488c8757054610c42b08b1d06bd1586112893129050d7e21880d1054e0894151818702aa44643ab8d2b0556097427a85130ac223e43bb840127f21a8c60b8061183a3434097c35f025d1dde068886c8e73156c1ca4313919a230a098c0ad0626169409840d18122034237bd4b32225034607e80d08d3f1af43608cc687270804164435f94f628f417a8aae831326f40c443498c76170434242cd84ba01d611b8075005d05fe3c5817f059a05446e28349058508062a2948281a30e4c1e180d1047203cc100859d25c610ac34f87390a760aac1518577111622e2100c39307860344079869f0e7219d407980d107260f0c34f8739093610aca508c2d044a0a8c3bb8201067a1bdc5fb826d1ade146496b933506be2df446c846110ad236661382851ac1215e6928285180d0d7e5fb8b1b15564bf46138cdf17d22c441af8bfc8eef05cc462860f015a0c44642861c8e730aaca0b82a304da09bc19e80ad11891a7e1c983c3044a4edc33a82d087b741646ea439381a2097499f82a301e6089415584310726325c00e80ad10ae1fd427a849f0a264fe40308d1687270aac12e842b18c60e4c218933f044a038434f83db06362a8c188830d118a0b1a1edd33f015e05949db849f02e62924462860f27a6103418587fd0622069461d84eb0a22094c02a87770e724f4c1ed80870b2235a442ac2871b1d0f6e1ed82870506385a1edc3db1b823ca239cc8550b221ce46ed48559b3a21547a247779196290448e469f84ba089499f82d102e62314307830b0591194611f8b1b0f1645f427a460d9b6a05fa18acd5321ce127a0fcca1314ca2ab46028ab081a310c406882a3054e03cc11282ab14fe150400c81f911b604dc09f82c50c1a4fe44c186730cda236418a8b4a8c1b00642a0863b0c6e1b1436086bd232e127c889860d04ba50d4a0b86510aae0c4c1f887768c1b08fc1598b1b28ea094c2d184c7198507e61558541044a07e49db86730cda18ec4bb44cf8d3e133a068c43105560b4453f80d10c1a14ec2bb866f0cee006416488d9266a21bc2008685803212cc493460d85a20344456849b14fe09746ad813f283610042b182ab124e2d4443781e307e2423a068ca7f05a205cc1559283093e183412b9435298e19542ab93f92636034420091770d26497c342460d81e60894168825d047e2c6c0d7817302de29fc24f83fd05564a0c09f82c90726158c306824f171a068ca55460d90a2125437486f90c1a472c200809b03c62d42267d2ab07de133a68bc94d1a2e13d26dac0530d49290636186bf035a121452048ed815a046c18588ec9b63362c24a4dad8032150416283f10d4a2b0c4044b1d88562c722b1cf4d08e209dc48e439380ea158c218842b07252336466827711d136166ad829f19b64df21edc8a120aa40bc6e783db20712eae37886e7175535567a6891d05022282498c93104b933c652784b5073e219a665c5130a16161c71a4bc79a262ca66ad825c94070cac1948a0295230a1c7104a4fa6f6293c594937a951f3dfc4ca8bc693bf332c4ef821912ad2a2e13c8e4093bf332c4d1495584f23e9a1b3c52b06cd1eb65478a9112aa2a2c3d689de992b1bb46c24c918146037a621ca29255d195e32b85f6958f13c42798ac696eb006c32485f696bb0acc129429b8536235a599cdb51b611ec63d882d0910717f44414b0fa092410472d903d00763aca540c5850cfd29be3048450916b1aec45a488184722202422c709108928760568c42931b14dc587493f81724a1a495c70b286d09a606a8268924b07fc495463981ba18e2478c3b9190d21f611d887c91cf08e447348d98556236244dc0191135237610a91d4916b193c492488191ba4d52372c23b116911de29e84768b77125c54045738a821b92291c0190b75036620280d8822736b44f840d987fa100406c82d7044e456c43783510dce025424c839907860fc4847864502250c3e4f8929b15a5044e9fc82a104ba044c64840d988020b5c04a84990732109c1d583c307e20ab406c85ab061e) (ReplayFast.packedGroup 6 0x19dc2bb8ae313c52d869768ca50b0d25364c389c7180a266a380c71912991bf637e8b6120411bf637e901308c2400237ed0c908ba3ff2333c1cd0d9d16b6059866707fe16b2333c2c901fa4b9c5c18b1b047e199c58d823f0e021bf40268b8304ba05ec07b8b8b0032025c0358565094212a468e863d160e4aea5c5c04d028603dc6a445b5820205ec02483bf012e01940338d49028631641d492c50a1e142c96d8c2d18fe12a42508b8b115a21e4a1984150b6a115a5c5cc7f171516d65d28be08b1b15042da858c93c714ec9fc8b7d0b0d17c638086eb0df217c44f14bc784b6061219ec21f027a0cf40c18ba325252ee69c68ea715552e8e00c8980973b0a4412e4b7d8cee19bc4f1462f990e097219ec199067a00643178b7d043e06640e9462f827a087c3178403252518be24e8091086a066410f801903a202e44c0862f10be0a9406f4b7d826a04ec0d04b63852a4f7a5abcb57050a0a0c71441a38346115a5abcf87050238aa1a6d3d5069907b62e385af03d909964b38265056e1be437993168ca72e743294b1d887e14841344a138de62d5c8a04a058e4a22b24fac96101dd26966d2848c92f707dc102818292cf009400a82651059230e29e9348910b06144bd481d8756430a1d4c06b0752025a229cf1918ea259c3c087cf110a3fbc4d28fdd105e17241cc881d1b6e0de41ce8fed1fd23f8430289f503f63f9422d8feb0806230a0fdc55702324b3c23f84530a161a5ca50841f03f527d64b387810f9e3c644d28fdd0b9220746db839d1fc23fa41bc8fed073220bc63a8e9f1d3a11a423f8feb29420b6420f861d093d20764fa8fe312ce1e043e78f19134a3f742e48399105e22147f7877921ca040412d8fed07363fa47f0806b265e207474e846908fe3fac8fd8403081e318472349f59e3222147f783f311870a14723488587fa230c7ee88851f3a09dc78c488592ce1e043e789f51fda3fa44428f190a722f641bc85c908d236dc1cd881d00d63f824fac59d0c023c64a5383f1080220bc2e48feb172e116c23483991fca3a7c8bb861f124e531a4b3cf1912ce391c1428fef07fa27d24b3c9671fb127d65a18fdc92cf3c641418966934b3c641ff8e47050a0ff47f74979809205ec4d2496182f225824b3c4051fdd2586048897891871014723488588023faa40ece9f0f97040499747ad92261ce237dc53d0cea1494a474543896627d229bc0190e2615dc2be8d6481d3277c07440eb8dd203aa292c6c30d7e13dc67d45019b0a43c2125c24b05590c3e15682af852e0972108c7cb06dd06863c988c4822b14dc5028f7e81b7180410882af086a150429d80db080a150c08a81a1055e1804108843507e2045415690f10a82142c2838b6304aa4bcc66d8d53061e0cee04b804905a10c3e0468d4505920af4186851483430ab433f850f04ba092c124829103421d5c0c291c517350686292898b028a24cc05a88c2822b150406d8405054204541689341163904be97e906e822b0a8430082af25a214ec2838227022a0974879833a822b0a8430082af25a208441f885c1086a10042a0853b080a150c287808d01120454113812f0f2610943758350822b089c21a867f0a1e142c28392f30842055c3fa8afb030604540d181a1015a0c3c2858457183a1494a5c8a1325fa09dc733430f88ae307440e42118b82180421383f108021bec2a0853b0cfe036c15785430a1616ac28082d7012a055c33f911b030e061471f82111a8a17bc8bb8c1d115625843d68967061e43d2280c4270a8614ec44280950a020f2a442c6010a8214ec33f82af05ad211e57b920513f91bee30082af055a150429d867f0a0e150c16b809521e638e412e42af88620aba189c2e504a50abe2e0853b0202097415185410cfe0a9c04880db0c0216ac21590c3055e22542928ab713ce22148f08a7c855f14ec2a18d0c83f3456460e40db8c02150c2a0853b01b61bec200884716fa10c421582210a1614241578525170619fc04880f302020a8c12e826d21860c4c4c58b7903f223e460e4b7d908e10040eb84010a82143c2858b7d032e066404d8b8b82821a246a24b7d908e100495880da908f03f406d46fb854e036a19dc75709e9036e2a08601108e101420083f101b60a84912850904da143c12a8b8b084e24fc19d8b7d02150cee91282230676143c6a486fb03fa07fc5d194e9210a0bba5d1c50b1a892e2e111843501162e2a06dc601108e4a2c2028401244a0fc4111833b0a8214ec33f85430a12141c12e82a11086036c21a8d3305ad036e287850b084e24fc5d1856301b62ee40cd84cd1b5e074437386f31b752ee62288c1d03f1036e287850716f2094c00980db210a495a5d1cd5b08420e2c25b8aad8282014a423c6010a82143c283840507e20ab45568ba316c610d487880dd25e6211c04b814105a12e8e30085410a7619fc04a82d6955b0fc42a0853b0cfe150c287850704ba0a4414c824b052e2ab48a3884705ad2ab612e82490496143c55688470a4a0c4c4c54b6381162d8a5bec0890aa12d8e03590f1086916d638a853d0d7a16d42f8889919f51db6a61894b0d3a0944373899711690c4606285c70ed904c630783110262168461d4b1d99ce21b2588c09105564eb243cc64d10f11c0e29e870295633ffc2c88f20955f1bac5d14aad886a1094532d2cb1651)) (q (ReplayFast.packedGroup 6 0x10da1f5c09f07d50f4e04f83d286b7027c1ad42e1813e0b821fbc09f096d083604f820c835f027c0d741ad813e06b20b7c09f02dd072e1499356823f0f7c8784113897a1032065c09f03822e840e3805680e30fdc08980a70b3e2e7412e826b0eda01c42ca851101de03ec08f82c680e3027c08983f70b3e2e74053826b190a0ccc18d85950a2209743b6930507fe094c065801f00e2509c9a88e39124a49eca1888cd03960b145dc84ff1e9a1a0e14181be89ff26cc195899f0d0629ea07dc09f04a613d407d888c8197097432e876d26fe4c1479884ff2096032c6e546e5912229ac18e8a888d0731dc753816722c1168611c826f049a20622cfc3f7014e28ac5ce826e87ef027c11c83f7160219c439284f7052a16521fbd48f0a7a28ac089809f0ece4b7c99c81f303fe2c543d841a789d60fdc48c41138122029c69481a681a7044c94d80d315a5069e0d387b10122029c2cf9273034e28ac137853d1739167e0d38a2b0ece029c05e8a3d057a0b1a0d3c09f014e08e431e81a7043e260419e813d1102060c6208270834f069c04880a722fe49cc0c286730cda027c2cf85a11509167e04f863d0c6a029c11c826f0a422594163458188d2238a15cd2e114610946102934483c7086490141a7981a2afc9df90e704a2027c8cf849b08aa193c55f858121ce356c5c982d10cea1c6400c925b0c7a1474276863b05722cd40aa81650cba22d437286d90b3e16945f58bcf002a00c45f88a5509d6069c4438683163e2c847088527009e217445081e3206d2fc60aa8bef843e46f25e7cd5b02aa006486f8bcf0f0a01a43764beb83ee46f25e7c09f09d62954048840d117a221c4508aab03c631ca5c9c64f157e467c1629432957f439c0488e448343027c10f851f0da504d604f81350276070c0d04a3b947637ca43fc6370c7e10fa376c09f043e21fa040c09f08fe0202369c21f0da5006e04f853b0ce219ac2bb86ed003625da44cce8911323ab42fe8eb907fe2f3a44ccb93157e360444c825b1d6d226674485fd1d72226413c8e989133027c1cd8eaf1d662afc6c0806b073222642fe8eb900322fbc21082851c0e011c053893b17d6221a5f7c09f157e360403588990bfa3ae400c8c4723f614441428e07235a029c49d8bef24e52afe7448abf26263ada55fceb306ca18141e18bf11d6a2afc29e86750b0e155c757839d0b212fc62fe8eb908062f3e1428e0691c7119c5f4489981fa381c2fe8eb9050a3a2234fc09f0bf6238a2fece890bfa0e645f88bcf180236022fecbcf1b024f3c3008ead1d1216447568bcf1b023a242fe8eb707363acc75784011c1e3ad455f92fd013e2eac18d85410032116c4c18eb10b72226423f869e957f3ab47448be9157e4bf25f8c5911d592f3e74483fd0bfa3adc9898eac8bfb0ff412d8ead1b023a245c98399073a17f47578eb30aae50d433a8be925fa10042338eb497271644744476d8032193c3b64a39885628e25c1cb8317263ce4142905697270a041438f729707389474182831cc52db604f8c5096d7172c8954b1b8a0a4132377c089011a21921e3c3c716d5027e377809f16da2c6c11f825d06e24b6c285933a96db2db45c18675179d2db616886ef190e027a5a5c53309611bbe04f83b717050f26044808d005d0c1602483c902f6050a13dc52b24f9027e04f92e3013e16ac13d83048b5b040412e427b81662d2c13d409f813e02cc2d68b4b184116b6143828517e1027e04f86ef0b5a2db41418b92828735240a14bcf8786081c9734305813e2f3c65883049987041c0944cb1979e0a145a5c281169632c2652c617259d2f3e05985ad0ddd255623f9350842f1c4410b47c98cc62f3a393c727050609d474d47279d2609f4742462d92aa4f0a27fd0350a96412a1b6c36d0f921c9c3e688250c5a13fc8a54c979b9637d43558df298c71194235845f215523de5ee88f708d242da469c39f00ba234a241c1cf09052556876828312a92d8e48785af0e1244f242acd6910aa36721a4c34918552c762d78a76896710fc25986ed0d9921ae013886a8d771aec6314a1d804e2c724ecc5a116c525862d68960886710cc719450181ba1402434c6e710d10d56048835483e316b40f840f58b5a03d2204c5ad081126f642b91dc840716b410143a980960ea232ac65513790a6e036829a823f047c50e45d98b3a46b2134c5d904d109ce1558272817f013405f87af838e16b43d7434186822762183c527060d31d6a408e0890d700744354b9789c62e5a46fc5ad11bd21a6379886881df16b4077433f8a820cfa639ceb52086118c1ff902c98c7193c34445cf8b06173a628c76f04dd075600c821f03a9208e2bf88228ac300942b0916302952f8e8e081e284e70a8c2ce826f04e62f8c048934105a1309e6c58649094d09ce15182210b3a49fc200827297c704045f14ac3a5c6226430c829515852f8e2a0859d04722f8ca5392e30d7a1b04257843f0c320a8c5614be397c6150440492e31132018412e4be38a82236a13dca7f1696027c13d8be283db1c240f64931926238822f0c5970bc10efe02583bf012d301e55c870f14f91a7e19f869e97fb2e6c93545a9a2824f542d44be997d23a525fbc39d2a352fa65f48ee705063aea5f4c4051c1a3a541408eba97031e0c5c0493580ba24d496e4be1802a02a470e4b8b8b06) (ReplayFast.packedGroup 6 0x355c25d839d0d3d12ee0fd861f1aae00fc0ef853500fe51c48a18d0b1a4e12ec6a582410f8e001c623869f84b62d2225dc4ef0975187e01f81df0a6a01fc0fd84ef0736318ca38914308ce342c6938d4b097712ec55a407f83f601fc2f983b70bf7165c66a45f383f60f5469e4597850a2fe21eac285181d01fe03f83d489f33144624407f80fe0e640ef853528e200fc0fd84f91a1633cc631846707de352a27cc53528e200fc62487c70f9a001c409837b19ba0fbca308ce887ab01fc01f839903f60f541e183c519de355c5a28c490e62311a1eac39903be14d4a3883d509e6109c560407f8732077c29a9471075601fc0ef83d5a8f60fbc680407f83be14d4a38803f03f601fc3e68d3d1a02204ca2d83ef1a6107ee0ef81fb07fa0f5429a83990b5613cc1f8842f080210c42138b4f28e234142338ac0897b315ca378cbc87ab33140fd81df09e20f0c1d583c5199e32e45938529100a31ea1bec4f9133e45dc24084bd035907ee1fe83d51776077c1f88811080a2dcc2fd8bb308023324a2a87e70fc61f7c3c1872d10261f542f981fb1982117422141fb8c3e07ec65c84f309e2165c1bd837d0fba333c02e861b986a096459345f38472315c13b8bf88b2f07ec65c8cc90be6186c2cb461f8a76333c5fc803d0479165e08c845703f632e421f86d90b2e473434f8979199e0e7c593461b89e613c42a4838300aa01742868b268be713bc28c850b0c3e186c593817b12f206a426f86a30b8617cc21c461b89e613c41cf805d28be333a1eac81103be13cc277853507aa02745ec83d708ce1f9c3c18401196107ee967847f16ca186c2df81fb0972127a658cb4318290f565dd88110bf610140ef8b5507aa119c65843d587aa32c62008b8889fb040458443d589e613bc2788c8d0f8e1f3400390e50fe2204c1eb83d50886136c00484fd16fe1a8c1c18b6516ed32364178b5a977720441fe840503be1004662853528f62f645c2450d80921432408c3f103be10145bd83fd197a17ec5dd881108023412408c4ef0482119c3e387cd000e1fc4409844309ba33f40d4881119ba311c598897919192046408846704821f1c3f8844319fa1a8c6808b65a59e11fc2898cd710dd17ee1fe83f1080a077c2778b650bf632f42368cb08bf7077c20283f107fa17ec2948b65192a33642fd852916ca325465b4c4189de51425b2c4ef16e611b4200910317121f3440984dd036a2dba2fdccdf198e2dcc5bd8b8f0a7617ec200910317121f1c3e690e5102651bc6208b650d462022663ccdf09de331c65e8cb18802440c6828cb10f99337e2368cd988d610046644cc7996e14d45ec4cb789de1004a2a9479199132c60d99476992b11b45ec481189de0904233881097b351548878bd886db14d41b64c8d8a6a00fc1b787c721ca31cea2a8d0098170e6c605837a98c70e6c03f8c518e620dea627c4ef238e2b4a620c4ef09b530a6233846d17952e661cd837a969f1b8c27981e103de1b5c4af90cf1595077e6148c411ac6313c5a783fd19b20fc468784051732515487287c706f235742fd87df0faa311c67c84011aa2318c0ef8a410b0234b40fd8d42989f31046b18c0119b2313c6148c511a1e10042028d511732515487287c703be29042c08d2d28fa350a628cc4107e2358a627cc2919f231046b18c0119b213cc278840507e22e64687945518a21f7c1cd87d51aba09644a18c4e98c730a41cc8c411ac610141fe83f1173233646878c518a7251c2620cc4118513126298836a988f13cc278805d073a0df2620c283196d30868879456848f0b541234c1380fa078c8fe816a97e316942cf4beb903612e25e7c63b013612e25d5ccf71e8d2ea64578b2097272c848be4b8b8ca2254a5bec21d28152ce612d8368966b0a0c13a8d388ddb16a440c4225803204ec0b886ec81af087c00c820500ca035c1124b218032023404486ec90070064210806b0dd917a62f486468b07011c40145238b06148a58ac7252281135604a84d491bb063c46e4b018b4a0c6a57dc0190b192afe609828526f12a3e11e8a8e9513462c25c45dd855a12ce2ee8e6488cb318c2328be908ba3b5204fc09f09652a1604f8c8c94f7027c5be4a6b813e2ce24c8c09f13210d3604f834c93c7027c4f1458d813e163251ec09f171507ee04f81fa93eb027c4fa4131813e04c23b7c09f0edd149604f85248f5b027c3d64a31813e2ea237dc09f0df5269604f89a48f17027c3c54483813e120a44ec09f1139236604f88d893cb027c4f24739813e1ce22d8c09f0b6123b604f88ec81a3027c0684a0b813e325243bc09f10ed259604f89648b47027c2d1499f813e36ea4bbc09f1bb90b3e04f82ce925f027c5054913813e3762434c09f10d123e604f8cc691c7027c68948c5813e312245cc09f1601046e04f811a916b027c4bb489f813e2eaa449c09f11f1083e04f820e9123027c4894163813e058a443c09f1125220604f8afa90bb027c4974815813e23123fac09f110d1db604f889e8deb027c45c46b3813e205223bc09f08ed018604f806080af027c02b455b813e156a318c09f0de917d604f85f48637027c18d461d813e1aca307c09f0c61167e04f861c8a3f027c30744ff813e147a27cc09f09f113de04f84f689eb027c27a44e1813e1fd225bc09f09c112be04f84ae8873027c21c4437813e))) (q (q (ReplayFast.packedGroup 6 0x2e2402f84f125d62dcc23486c70f8e1fc4a278b7f08fe2b42031c06307f62dca031c06300be118c0218b7f170a185c0fd8b8f078614f44f286750d7e1b0c24f84af0032120431841fb80be14ac20083ef172a2deca2b90e50f8e0dac1bc839907362c245bb8e0f08fe0b6418d849e81c70e6c62880e283bf1664106406387f62dcc02183ef16f6100417a8b9480bf018c02f836f03be0fec5c441df80c60dbc2218b5503f62e5402f81df08d6512c1f68b7a88870dbc031844316fe07ec5ca805f03be0fec3f98b888887017c03181fb06de2e540ef84ef16b6110c58483fb07da2e245bd86a928ae2e143f18979102606a426f444380c60dbc02f88f1171e07ec5ca83ed16f6108ea2b88970fcd0dbe1ff805e839313cc278944680bf018c0fd81df00be07245b98cd517f20dbc3bc898c86df43941f98211a8ae32f20e4c21100be07240fd81df08ce1184a3d8d4b1a3630544c68779000e4394623945719d21a7c682421180be07240ef84230a6a00e4108836f0fa21e0c4c6421183f6077c60a82111845108e0ef81fb19aa0724664944b197a018c1f98b7280bf072403181fb03be017c5b98cd51992108ca2583f31979108e02f8b27039233240318b730886077c235845d198a2ecc2268cc080bf110c0e481df0846017c2338461185251ec59f8d1b089b4cbc4bc843d80ce01943d7405f884607240fd805f1a96305402282f50975017e21181fb03be11340218211169234f40fd81df00860844221843d1aae096462580470a6a017c67981c30fb61e0c4068c2280bf00640e484ef2152017c0358b8715a510f602381df0086084400c81fb18c634f467983c500d6025c0b2817502fa13fc0178105087911362218423089a07ec0ef8c23181e2e7c589945b265e4d64407806b17be001c0e18bfe889b07ec0ef804504222f5c5a481f11a79108e0ef81c900c62e242338423008a2d6a221c44301fa018c27e44438392018c221806303be113425e846701fa2e2225ec03903be108c17a821109770fcc68242118a6a0842226c06303f603f45ca444381fa2dca211c1df0a6a018c0fd8b9517120846108945a86fb02a405384bc860b001c62342f597a6515a0e4c40300c62d6c03181fb172a04d61418b6e80ff51cc3ef406383be110c031807f007e14bc1b787cd1026516c5ec8285026a0724682413583be110c031807f026a521c272947f13e210a421587dc826b00fc297836f050a1f34409945b026a07261f78c14826b00fc297836f0f9a204ca2d8bd909de341456984e315bd01fe221807f026a0fb40b5c285180504d603f8cbd00c6521c1ef947e80ff018c0ef844309e631843f1881328b601fc66484f309de2b04569842909c62b6c2d78ade80ff0fec2798c610fc6204ca2d83d480c717cc221872d0b2e01fc0b5806303be110c01f883508da072417a8305026a0e0a182c37d19c22f0418284e909de10ac271896b016a27e2182c37d09de2aec578839d073613942158b37060a348217ac47f0975072627784f115d6138c57341c389e613c44a1413583be11b403f816b00c61cb408c837d09de070c0e48019026a04fc3c98815097e2ad496b84eb22ee11fc24d84291722496ca638aef152a294417a802283930df4250847f03910df627984ef159e138c56441c987de07ec0e48425260607840f581ef1576271c609842b12e1072625481e103d607bc079842306fa1c4c55d89c7182625c20e1c97902f601240e481c306b64b0a031c06307aa110a0b5c72d00c6077c221807f016607ec313816b199230a401f88351a360464664840d0d3e33a4277844d07be106c55a8aef0c1e0e6c33b8d46889b1a7c67484f309de2b1c5528acd120a2b24226839b07ca1c946a3416b83be110c355806300fe13cc27781e703c207ac36b8731100a2a944da8ac909ca27ac09381b90eca1d8c3ae87bb02d601f44af82a706962a1a402c1df0886018c35586e30dba13bc2158429100a13945b18aec900b1f2c3eec5af016a25b23e5c5af13f51cc6398862709de024424d8aef09ca4512398c4ef09e21284573809109ca25a405a89f68e5b018c22183fb07ab0a1460a406383be110c233845d08d60f5403184bb850a3022031c44309a201fc059806309760e0ca41850b259e13761428bfe897707ec65c869f0819018e268859707da018c1c1c285173d018e27984f1190e520c284850b22ee17bc1428c03183631842a587df04fe1f545f283831086018c5ef444380fe07ec0ef84f309de13c425d8cd51a7a110c1fd8d4b08ba11ac6938bd729060fb4643850b1a16355c967809d07ae33cc3ef854b0faa0e0c96e80550f962d22221c1fb1a7a12ec66a807f09ba33cc1f68d0b08860fec6a54443813a07ec0ef84f309de187c1eb8bd70fc6014439690df0886142ca3544dd83f61cc46ab8d3d097633541fd8d4b09ba0fb468544dd83f6077c27984ef09e2027430f83d717ae1f8c3ef872d10261f5422184dd25ba349c0d489791691187e04e84f309de187a398c1fb1a7a12ec66a84f309de30b45eb83fb1a960fb4685809d0c3f513462044bb83f634f40ef853500fe07ec25d8cf30c3e349c23f869f1a162f6464a846717ae45946a592d70a26128425f817910b91a7e23f8419158d187e0fd81df0a6a11845ec84431a161cb41f787cd0482352a25dc1fb0c3e) (ReplayFast.packedGroup 6 0xc9a0f7c1eb013e47ac37186dd09e6134427184e5037227ac4ff89d7085227ec1928b62837307ac27184d1024a018c02f86250dba13cc0f381e10dae07bc0dc876910b21ad4567842b016a25c20f7c1eb09c60c8c1978a7683d707ac27784f3084e2b220f5c4ef070a26fc2798ac9024a07840f581ef156a10ac609896a870b13bc2798ac909e22b9c02f92bb0c4a1b8c37086d729a22bbc1c28499156a10a43328aec870b017c95d809f00c60b146808d1518da515487080e286f30b14a4a4327802e018c64f8bf328aa04d639d87e6813f04d409284f309de0acc1bc8ac115920f9c1f283e9148e027c19389b5088613cc48284ef1592049402f86250dba079c0f086d7103218eca4a838d159e29a45d0816b13d50c9e04f8327299a13bc279837915920f9c4828091086a2e6c0358952864f027c1bc84f309de2b241f389050566018c1c3843112be0c9c2a88466864f13cc1bc809f05660e141f48a4709de2b241f28905024a017c4da88190885027e1bc84f307d2291c2778ac907de0f941f389050566049400b836500be027c21183270c2e0464261844d136a110c326857b24ae01241e5444da4c6362c29e83cb02ee0f4a04fc44d06f213cc1f48a4709de2b241f883e507ce0acc5528461013e12a4048817b12a610d204fc05f09e6027a226c37909e60fa452384ef15920fc41f283e70566017c2268aa508c2123404fc6750d0e26d41798c931902027c64742f389e60bcc54382a7055210d2246c44d07e20fbc159837909e613bc56483e707ca0fa45238aa508c22414254809102f2257c246931b09861acc5cd448d89de13cc56482b300c61bc42408b4708cf02d44f5446189e6241400b805f08c226d49318d8b0a7a34f4672809f1a6d11862798905024a110c3268ce524ae0e740248b3a889b0de427983e9148e13bc56483ef07ca0f9c48282b3024a005c1b2805f08460c9c30b8823234e03b41e5444389e62b3402f862503c21b5c4bf442380be189427981e10dae126424b89b512fe2b321f4c2b3026a444a1bcc2b300be13bc20c837907be4aec5c68a5086f3017c1bc83df25750de620c83ef0566049419383df08320fbc1598125002e13bc0f081eb03de109c215842907c22ad44b58aed06f212540ab8c13137d0de62778ab515a6247c1b2805f0c9a31fc6c58aef02f614f42b5949926bd0c9e02f862509de078436b848d100e123c83486f103fa132c577897f137d0ace27784f1158e0f7c573416b864e479209ac2c500bd027e0318017007e0e6c27c401780c6027c09a816b00be0fb41fe837925d6017c1cc820102220fec00b82b3050a305430f8c028567352c30f8d0a802f017c2a2839921be005c159805f08be0fa4221861722b2113423f8423073e0a14a46444d850a34f2221c2851a4d108e1428cf287d3017c5898c0f18120e7c30b915908fe2ffa1bccd57050a306a0b5c13507da018c0b5837919660a04611437987fa04d20b5c135013e018c02f839904020fec0b5805f09e613bc63082850fc62e7c60a88130366137c35189e5181d04d603185fb198a04d4664806300be15041f88cbd28aa1f8c300881306f2227c1ead3110636260a1bcc4ef0d46137c0db8c9886df150436085b90d7a1eb209ac1350802335209ac59700c5027e1b7842700c6027c09a836f06f213cc2778ac9070713940eb4379976613cc213837913d50dbe2788ab306de04d404f8bb300c6279c1bcc1b119310dbea34813500be13cc277836f156a2a9447e9497033610641c4857308190dbe09a809f1632018c02f84f309de2ad455288fd292e066c91f81d103ee0c142a085fa860b0fa42f285110caa10946d884a909820c6a09ac09f026a0c1426881d6860b0fec1824337934a201c515430580c630541fe82851a9504d603183fd07f604d40fd81b305670f546a541fb89e6279c21389ea826b0ff4088c38317ad027e031805f013e04445fc8281193104461d18200813f027c65c83fd09ba33ca04fc09f026a0acc0fd811119a90ace0e181c90c3507ee04f8596826b027c2fd809f199e0dec088c11107e232f2088c7d70fc2515204fc05f149208041f683b9077601fc3eb87e118e501fe1bd81c91689018e02f806316aa027c5b983fd04022e541f6839907460ee45bd8b77171e01fca2b40e38c22044419b409f970a027c5ca813516b5027e0318b5500be150407181fb0d8a1af43608b890032116c5bf92370c2e4b3c2408b77013e12bc1598b8f16be14ac1cd81c300060fc45bd41fb81c6017c2a0806316aa27945c784011712116c5bf861725d24b3c32e8c0b16ed038e02f854101c607ec0318b5500be48dc23f8b7713ca4ba45c7849707362aaa0fdc0e307e2018c5aa805f246e11fc5bb84ef0d461b146278b8912f2136c5848305101d038e02f806316aa13bc5bf8c8d0f8e1fc44e882c516cd018e092805f00c62e245c280e3171e0f0c29e89e50cea1a8c57d8b9503f62dcc97583ed16b62dec25485330b6602442f1843510be2d820fdc4ef08d2010c298936e81c7018c5c481fb16ee0dbc5b9846901c50dbe02f84f325d62c241fe83ed18ba2e545bd82d98fae1f84a2b41fb970a018c5c4805f075607ec22f846916fe2dcc30b847f226248420fdc1fb16122e141d582d916e60fb41fe8b7b16b6108c5ca42d987422aaa0fdcb8500c6)) (q (ReplayFast.packedGroup 6 0x4b6209ac8970ff103e60ca83ab00be185c23f89550d3e114400f8121236e27741ca404f802e017c02783a52421018e0ef800300be018c59d8b2d1626065459f8b430f021f3c4178a4108d22cdc6528b0c80c7077c0318081981e04d400b83f31a02515c0d8406383ce077c001801700c602040f88bb68103079c00181df00c62ffc00b822d0f021f3c0408469080633a2040c1df0d8e079a031c017078a03e403f8019008e017c0ca806b07e6070c998802f02ca05f4202810500c6020402181eb22ba300c17a8c228103005c00c804717962e7c5e0845b0101018e1e2806283d714ac116877925b243942348d0528ae352a0f3c1df0006005c69b8cef168a306c1d5819500d603e402385391a8e4cc404b801900fe2f440b2802f08d2041496c41df8006005c02f816d03be4b1c65c8bf900d6079c99887e717661e0c1168cce83bf000c00b805f165a077c59341e188c6514c42641df8a8a0e8c28141c998423e420e1c3af00d624ea0cdc53d0aae2c92040c003002e13cc27784f107e620bc3e390e50fe21114006810507ae00bc0358cdc8007066c04080031a6e2e643ed8b81181d06c62028d3c8337000c0b6c1b11989020600181b1198a005c1f9809f000602043eb87e11a7a515c68040818ace000c62381c3010104462e5853d286a077c21f40038222000c12d81c88007000c0b6839d00be04444f286a303c20e64298819b03d6070c3eb87e128ae096c59841eb84b62c5a0cdc05f0cea14f412c85591662161c2f185b282db044404f81b119aa079c3f387df0f061f540e18c3504b22c9c5fc8037132904460018017022210140d8816c822307840d88111197a0b640cd4111800607841cd85311a0e515c3f387df0f061f54088880d183507260d881c9013e33520e4c003073a027c5a4416d82da33520b5c017080a349a001c1b1000605ac59381c90fae1f840f3c017080a0fcc1088cd482d7000c0d88017080a0fcc66a8cbd28ae1f7c3ea81c306f605ac61a407f814602944c8400380fe14ac0018b9880ff01fc3eb80070fc21f1c2e4809f1846515c2e48c0303c30fcc00b407f988e070c03f8591183609645ef407f838601fc12b8b168007005c00380030f8e17241f98c02836f0f143fa84a883630ffc00b419b838630d42798ccf18ba095459341958806005a0b5c259199d049e1628c7082232e640e1811104b6005c5e88c4501f24d62088cc47013e2d2458980451329027e202801681032cec61f82591a6d018e23f91fb0842020200bc4ef002e05ac4fc806309e62b2421580b512d5005e00b84e3080205ac27984f1013e27dc4f581fb13e227fc0cd84290f95027e0b58063013e51fc2158d78813f005c200809f00c6044403184f3024e06c44da8091032906c603181b1002e138c26886e30dba10ac21480b512e22d8c4b64017802e0aac0b5806309e610a44f58195816a257a00bc16b002e0d9402f81952382109c1ef842b081a00642a0889f02fe497c26381ff0296185c2f28425037207842448983116a1c6c52a81b683c31b740f384f114e2209c4b48ae90a02495450f41b98a821b042dc855b087d06560b584f313d651fc0ca809f002e0d945d641b7813e005c1b28063193e17f45d6861f1951065604f8063036206dc5e5416b813e05ac20081d682d705ac2148427002e0d9402f84ef09e2065427284e928d22b9c5768af115a606e40f089e50b5e355ca49839b08fe33ca0f0c5af1a7906e604f85af17ad06560b5842b003210a4213809f002e0d9402f84ef0dae2c64206841d08320f7c15983e1156a2bb44b581950926509c5bc8d8b15de294429e856b1092343459089be832b13bc0b583df08522bb42138ab50566106420e841b013e2c6402f86250dc61b8436b81b9032a07843328aee83c31934339861d092906e6277816b085625ac2138ab5013e1b5c0e8876d044626fc54a92470dee29420cdc09f002e0d9402f8bd72926113c69e895513ca33cc0b6c39b1aad05ae27784f315920e0c04fc09f002e0d940cd840d09a2017c0f581ef0c2e45940b58427003205b421482f103c243c41629495037227fc4eb89fb03da27320f0c1eb00be0de40f581ef013e005c1b2819b081a12fc0b5842100be185c8b2848b02de107c49784d1084e00640b6842905e206e44ff89fb03c20d3c52a41e18dc61b745b1419b80be005c1b2809f03d607bc30b916502d6109c00c816d05e215042008b590bca17bc326819b098a1c6c193419b80be07bc17881eb013e10042f7816b0032185c2a085e5002e0d948b2842702da15cc26683890dce10940fb838482db046430b84e503360e1c20685410ae643348658389060905ae178805f03de185c8b281eb013e049400b83650c4a1b7427981e115822414567816b079617bc20684cd058a29a42d5854116b21a6c8898a4702da27ac86685d5027a16ec54389b505e60c8441e416d83c21b5c0b643cb89e607ac02f84e513d60de40dc416b89e62b0402f86170c4a1b740f381e10dae066c6af89eb02d629a2178c05f03de185c8b281eb013e049400b836509e6471c349828b09c607f420682c50a821b042dc8b9700c200646c5843f05e2224450584af288217944bc8a470846158c552438d8c7e17921c3c76d02761e4a0f7c09f03d647ac0f78ca3098e13246d786e703e60e161a8832794aa) (q (ReplayFast.packedGroup 6 0x1ac1b7833a82b30a4414a86010bb20a8411e80db07e216742e1823904b60d340a5896704e62fec04a808f011606740ac82d70d2a176413981ef1586458c11583408297167406d85c304e608e40a589e9004a0b7404a82d7113e1b040f7833f112208ac0b142dd829600742ce89e904e608e462c84b7265643c41b782d0847b0a44300823d07e216742e185411c9e05fc5ce8273086a43c4035946505a108f61488e4f02fe2e742e0817f0c020a542ec83f10b3a09cc11c932b21e201ac1b78c5304e6167411c8135036e1bbc4f4417f852a09cc2ce8239294e05ac1f890f12655049e34a860104e6167411c830b024e0ab4148829512ce06b41e784010d9615045ba833f07e2224447c856121e228bc5ce8bfb2655049e34a841106a207d41858695060618042ce82390d8a150430c83f111ce05fc0dc84af0dfe36c4162861900c20fc4362840517220d0c1fe86a3054249ec00a801d04ba049c96183990e862c3c19887b50f661f3c3bf82dd185e164411e907085bb239479f83671ec50ae60bd806500ce25da104c3ed084907c65f887248387154c155842b01fa0a8c2f089d914fd03a61528b8a81c713b45ae825c81bf33d402092c0803f0b7415480e303860ffc2018429085e18140f885f9003e052430083f30032037c376842f06f9037e1ff86010386100c214842f0c0a07c42fc801f02920fcc1558c5924e60dec00c86ec803f1c6427b863b0c020aac059825f014e0b3415294f301be0ae419989bd1136082419e831b09da007c326830508b22ee4074915f19d60a0c59c93f081d3277c50d8917018a03a43a3874d223a1efc506922712562b120f8c1f105bb038c4a941f18c0a19fc0f882d080db01b464840e38c0a181c21782ab003209541c2867f01c62444009801d111a0b74541438584aa180430283f3003218ec03883851a9e16a43258818870b180420183f30c76095403882ab00320e1424d82dd22fa35d41558a2926a213241c143858bf2180430381c3080610a41f9842f0cda18ec12a807105520a9415584a106f622341158c910b4636cc1c1c0d31ed50df6155895300fe05d4155927308520aac15280df16410dee2fc80b9017a10a415580190952128463f8439038621e41bd89530d620c141c1437b8556006443c844904aa0dec05f837d070735ac163437d804230f21bdc2ab00da0a5c64843798e1e2df20e1c42f0852430c1558953076a070c8fd849b1a9e53844a943279afa35a41418d72864301942124309942a0c244ae430598b205b49358065017d060629988730d52060217fc03719fd0bd610f93b685e3010417842f388ba117c5f442f190e61e0430187790fe22f24a5284d72201094624a842104a10b9e173816e85bb05cc0bc84ff0032258405f806d0aa10b664198a61059b029c93942b38c724534878425999b628e2108c657143901a631f806883f717e40d6406980d213a40fd4077964237c2034c61900ee1c5431d84e9245e19e41e882c5082e084461991a300d2009443b922f125a2c0a108c4e900ee0b1420b922f05c21a8203bc4e9251601dc0fdc2c503ad01de1ff82c5055a0fcc0fd8291052648bc55780bd0172186411d84170422099c21f82bd00ed08461f981fb017a02e43b38511082e0ab414991c7155e48bc31d86190476191434486ff058624b400f8bb50f8a109421a8399088e2ac20fdc2ad155e186411d82c5115e12cc2a14077805e01dc0358557173901de2b2825b00ed07be0f786bd0d8207b42a088db035907be35e86c103da17d40f7856f055907be35e86c103da06b42a0863703cd07b62028019126e18ec0f685410b72362c251928b088e2da20f6c6c50c8907ae00c851c83cf0a242b6852083cb0a5499e4069827a087c9178417115e50248bc84ff150a011c2c7806905dd07868bc84171751000e001877083bf000c3b941d18c6e0e320e4c87d1325065610f81d1163207fc5c9416d80ce49aa0b5c5b90b7e155c44e413585ae12a2093c4a109460f0c5e740f997ba23dc2c08edc81c70a94380409fa5fe18aa040cabb12ba279c53e870b0f4a079448640639576279c26c8aaa80bf375c6f784691b0d005e29e84f7087d000e02f80170a7a000c2ab806302da19d41d88b4c80c7020400b80030762017c027c53d0aae19d45a6400380062ffc001809f19e60a0c64e40178006005c027806307fe32e2031c003009e33bc03183a10b222ffa027c06300be013c07c81271912303c68a89bb178a0b146368b430fee038a093c0f9009e018c03c83ab032a04d40b58d471a42049c0ef8d06824f018c64789bb17a2017c16e812682d704d40ca83ab01f2013c0318079002e0e840ef816b1a0a07242028d4a82d70e840b5845b0ef5077ea66825c82d733f40e4816a826b06541d580f9009e018c00b84f309de13c460d8c09182a0e840f0845b173e013455088fb154e2aa41c58419170d03e6031807901f2077c60740f980c601e407c81df191103e6027806300be03e44aa93131a6d03e602780630232048c5a185910efe0e843d18d3717a231c440f80f902ce0bfc622404f80c601e40b6804f032a332409a8cc103bf207c12e413582da013c667806317f214b463d81b11766077c08b8c65026a038a0efc16d009e2ecc00b804d199e018c5fc8079261e1de4872837d059906c60b3810908be) (ReplayFast.packedGroup 6 0x1445354439814e4d6a193c32710aa0a141408dd0804b0094053882c885b031456c91e30e8e1b548e14423808e0b3421e814a883b101420186cc87c32fb41629162807f00fc5b88d910066385a19cc3e1084900f619c8e69007a3d0219cc04506710fae389881b035905b60b8816c87c7096c89541a387d603440d1816e82a300640a8843482ff44743d4817e875319b433988b4872b06b48a088c50cf90e4e32786b086b70d340938832869b25147178e1304ea3922112c5a50699082631d85371161080e385885b1229075672f893104ea0a0471e414b803245fc05381c1038e21f401788bf052606ba0a1c3bb25b60b44025941b25b600640a583ff03aa050c0bb817101122ff43b78a7e83ab02449d4414b8032052c0e381c1017602e41ad85510609052e080804b029602241fd81d48297012ca0d80970406052c73042038406141472d4203809635240b683a921be142c96d83c118fe12842548bc3092a22b422b8ba50869052e02590df0a12506c0a583ed207d052e059801d079a040453f8c85064253cc21a40d782f60f1402482b92585033e11380d70296074c0674187982204ec62d8f6e82770a0c54840ed9d8e0a0c74540d78e3a024421a822706a21bac10180ed030e012409d8321019e035c112413b844e03b40c380490e3a024421a8019083a0f8c044888081db1c740488435003204ec23783e301d904ee101813b019d03b60ab82050e3a024421a822706a21bac21281fd11c605c410180ed00320822101c71d012210d411383510dd600641f982031302033a101c227040602440c380f506420e4c514802e864301ac190439381721542101c0150b0504ee09d8f8e81db03b409e8f8e819f089c1a88393011a0224375871d181a2e440488019019e22041ca841b117a080c270885d0a0e1ec220dc86d07d3049c19a40cf8e3a02441c98089003225ec0678bfc872b02440c18880872703b411383510dd61c740488019030a34ac0c3911b02a608249658b9b0307060c21a4209844e446c3758b291a5606140488d0d00a210d4353818387c610920a8c793041103b6211822706a21b9c38e8c0d1722024415080ed030a34ac3ab818721e6054c6658f3102a20c645428591072640aa0a8d17f02a209741d187bd10d9054621c84f481db03b41da8423044e0d4437386e90e3a2e441a1809102ca096c12a80891e620fa48258f81085a052c0c1889902a208b4420877f11a21e8c17d82d51fa61864161841b06320e541668439a7f221b2216c091003205c446f83350ede2ff2076c22706a21ba400c913f02ae44640c1808901da1dbc07a833488472e4420fc9e7065e2aea20dc71d0122081411383510dd60a8437381fd063202bc2f64417830a00647c7804710f510463319098813f14a4331809f0f910eb62ab83ac87eb170400c86c107e20fd431b85e5084a07dc1a843f587e239720b5c3f502d62e4438b8019054216142bc888b05ae16e400b43f582d6456c0fb8b910e2e00642c2857905ae074471d859b002d05ae8ad81f7003210040b5801b0b1905ae00c847b02d636aa19fc2a705420cfc2ae85e0867f170499582570e2e2e4411b83f50b72206c19f88c687eb0b5c27b8060867f1af419f43e9a1e609548e943e783ea08148668a6a87cb0b945ae43d189520ed21e7c0c113c10f2e2bb8348876b0ed480e91151e410ed62028b68876322b434d86970af5047e08f8434875b0ec468143ab808a35fa020c043008233321d1c51129910e76387870b15f10e364e48abd00fa25ca1c3c473246d0e162cf8b4c8243048492542f385e642cc2358ed886fb227c36084f703710dee47f8d7a851f0a3c5074375812a1d5a16ec2ad04ae0d8a0f6c2dd03d90dbe96f921f10450d9e4cb859e867728a487d882c85e310b41a24225844a1b4a072c36f01ca0ffc70940e587f60ffc072833b06de3944726845f05e24bac1b340e586760dbc1dd82550782300496d836706ea0dec3bf882507fe394423586a9109e390c37f84551aa603921bdc041151d0dd660083ff1ca50dbe60080b310650d9e79383ff1caa0ff41429026869b0c3413843418736534a19dc3411c0a3a1c142833b1d510d062028ea91d0e0a0c750433f8d8206b219dc277024e3a5a198c605118500fe01f8039008a35a2176c3b111850b764c482f906e907b64ce8a62831b0cac18e82f914f105760ae818d0b7218ec2e0801918a613a42bb8684831b13a4615815d831a13a49458019284607b40ae86b90b1e4acc05c90cd03ae499417682ef14020b1472285b7297907b691781ed013508f635f86c303590636945844682ff063413087fa8047159c080802282c71b6c6bd4159a26630920a5c1f31f19049e0a582730c020ab42ce826d24fe049c2e1854101b61004912927b015a005413982ad0bb2056438d834f01b204d4270849e82b30d4411393a8824f49ec05682730c020ab42ce826d0e2e049c8b1414b8c0216741398239052208f406d85c3029609740bf858507ea2b0c16b86010b3a08f406d85c304720a440a5825d02fe0fd456183ad0b0a0e641f8840105420ff46768cb51bf61d5c56a8c1d14962ac20a5c23d01b60fc4300859d0b860a4414a82a10bb208e412d834d0296259c0ac8089011a1bbc2b0802e82b30564300859d047a036c2e1829507e208e4139932b21e2))))) (q (q (q (ReplayFast.packedGroup 6 0x96c30281f90eae009c04880cf005d005e12d81f91a561d5c01380910c0a095c381836b002e1bcc2bb82c500320c5c97281e506c6206200bc1f904b6181438185771a56024400c8017118a0b741b5c1f9019d00be8b18435056628e2013c3b9004e0dac0fc802f04b6446c91b83750af20a8400d813d0122006429e917f015e35dc206813d172213aa013c36b03f200bc2c2825b06ea15e400d853d0702446c6959237027a00641c7813f1a5e3dac2758027089d0e065c8802f870218dc1b5813f026e07e412d8d2b01220064411825725ca09a423783c7005d0e0629e836b0b0a07e41ba813d07020e3e268864125d2185426580d287030dac2c2838104ae096c00d839902ca0e3c0fc836b0b0a0dd42bc813d0a7a4ba400c84eb07de35da1c7cdcd1f06414c5a58f32870307e41ba813d0a7a190496f8a5486d707e4676436596061654436433196064b8443643219b220a0c6ed41f9878607e2176c7271131081e78d92fd1fe107e6198855503f218141768b408083010474541f98cea14f4974860505da081c1e192ed06421bfc0fc4321878610d41ef8de7174d081e1e18675040d07e695d82c6823348bc17040f983f2307408c80f8841312fca1889f112c62b6c10491ef15bd082631d8019041203442e084c507d5076e38980190c7603440ed43018afa53aa16dccd103cd09ee25d89d5095a43d211dc47f071d08be432831883d7153413d41a380d61ce2094c53f074e317a088c63b003213a40688926820b344421a40d18d221a3c5024017802e19c4a62404f80c60202021c2271c59003638d84bc800f0d3c0d6400580861d64094800b000a11b46618783024a0d945a1804f001a03442298c6b08da1154239847f045e3dc40038f5081a31e0c5a180d10eb2001423181111eb210047ae84031c360a1c79740d1801a013c3c18b4300861d6409481050016330c9a8895508e6034478b8f130a56001e1cd800681a300343ac8043025204149a884810c2e03440d1823b04aa354c53687d31ad6357c518820b03d61c8c25441eb8476125c18d863d0bca07ac21a420b82fa1dbc1e4400d834609543ac800506ca010c661846d08c604a408287831686068c7b387350f4e0444005804f1eae536c2558f6123a23d4c9a88f630a563c540068ef31aa62b5c3ff8289041615047b2944321ca1f1ca6b88eb107e106a105c61704164c9c974886d09ce0b3607b82cc84170ed432e863b0c9a0c046a7834310120ab407b886c8347013c3c18b4300861d64094800b0e7e068c10580851b2d082e1b288e88347013c3c18b4300861d640948105001600142318cc30e7e0d940d1820b1e9a25546ca83a11eb5082e02180851b363654295935112aa11cc0038d928347118c2368043024a114c0d18ee5041637b20d1c04306ca1154239847f1a1202146ff8de50a56001e2a58381000e1f1ca6b404f8f062d0c021875902520414005800508c611b40888cc30e7e18141b2825704b60c840278f571e2a3d9c6cb935129b602146a987ff19ea155c462819a809f0d9402784531ebe367c31181a317560212027c04f06620b6c28885130a2e1bec7a593471b310c8612d83990afe16140428d9f1b32365497484e329b5044623480048037006c30285790b0a00644c185b910fd006e302801b003204442bb89dc82232ec431a81108037181457d801900350bce1f984248573136405a91ce845b0ae4a3241b3803205d40be808d0112147c43288d70fe9068e23f9459259904b64368767160503fe34b869b162903c63ec82851515025e38d8fbc80cb025c1908434808b02bc9aa832080773dcc02283c1007603dc85d80450076135c860806500960064a32807f12762fa40178165020a3154494403b808a0fb402290bb07f642fc74184d700ca429409690b30076519407880fe807700ec5f440ffa14a011402590bb07f642fc09690b3095a3a0c03280ff09ae4b142878b87034614343ca41a3a17611ac5f482f3036627ba096d0bb00ca011407f804b258a1424285850f025a068a07fc17d01fe0efa096ce8304ee46b47e74045a176135c0c49081045a05940bd817d17d22034096878121661f3c022825b21820e6c84e92f508fe144c8fd842111250116840804503120daa116d0812176019426b810128ca2fa4022818904b6430411687810f9e136c84e839b06d5136e85d84d718624bbc859406585a22e0c0328067003a03dc05f44d7878a42ea267c4970cfd0e4600c8ae2871f0e3c1c8851328b113362ab8bb08137026c20080ea898b100457044c39936272225fc2a1143512f6324868089772ebc69191c8896f320c0e744b3839e078609e81c5843e07840e281d2832b04f40ca41cf827a246c0e78076821704f408544af8172032a000c54d000209ea24dc71b095112562c8862c89271064206448f9636396a232cc1d142e1192235c17b14d504ee09d93b2804f009c235444f802a21aa08ec11d089d009600a8024873b1c441ce42ed8aae0bb20f7c1ef00d10bfe02282fe88c307fc23040d1840a03421c2c3c30709123629d8a3c826307cc098435786ae24d2245c1a5099d122600c865288d700745f044678a7a1492230c1f311d903460fa80d088b70d9c4e7859e85d30adc174445986361902227c48b124650a2226d279055601a44d844458952110e11393b6887b) (ReplayFast.packedGroup 6 0xa8c0c840238862038452c80e1055610ac21880511ada005408080230abe0d7c2d785c513fe2a6c8dc85671141008e17d80e1055610ac21882a300a20244942801506be16bc2e289ff144a271c54d8a57005a03cc0818217028e0ed401187c117aa062c44340e1855610ac151805114422bd44fd8acb152e2ebc3e187b914e64474913825f04fe0cb48e58aec80a3088400a810101220aac070815d054e03f402885ab086209cc2158401229e044c4f182a302422c445108a73156e157c1308470824302441558121032e0baa089c2a302260244070815d0556014406d85c3177e0a9c11080fd0802453c0cd842b0b56048410d819703220d2c5108a73237e2bb2089c22101fa014404880e102ba10048a782a70225083e07e841a83370484385871115e901460cd82a3044201440fe851f062d014600c80f301fa08840b78c4d00a2106a0cdc0fd083603f4110801901e610540289292832f0cac582412185be2a5a089c0910556270c4e389a313360a8c9fe8986821b001457e40e181c203f41a640e185460ed407e82390442120c3c58139028216c4028c43100a103462608112812703442d680930cde15dc2be820e81a3038431d8237012603442cf40e18e2618ec0488431122101460a08091094212a407e80510386005c2cf816107ce273c1f7819b15c901460488c7f095212e42508161090e19740a080fd02020f9c1f7840115ca097400a93d303fa040c07e8101052213d42a48d55020203f400a803f054e038419381871066234c1ec810d20bd00560808091086210ac1ff83fb067200546168051290612a425080f3020610f41f3850f0a1605bc0cb8121068a21e21afcacb0b5e2b3a086c091055626bc2d789b2802b0ce41ff83fd085610c4080809101c2359c16881f9094211cc00a810d068b430c12e401585a20ce421880910952484400a8c85063616945de827086730ffc1fe886c85f7024458885af147d0be655f890885e318ec54442eb85be064410d894c832306441bd42df9536283c6028a5e851f321c00b82d084770a3c5434229a6e61e6c142835e841b0d14178837e84130a9c10441ed81ee108a0e8c53f0ab22d320dad13908b1066e18682c8828b277412940ff85a60bea06fc89f0a820f52064c3a50475028600c81d106fa0fd204cc59d11062022042c6070e3d020e91b84550591017e00b82d1002e017c1e18a8080bf18141148435002e3034a1882c90e360d440fb81f5197e4d0400c82570afa08cc02f866f0942116c43b85d715fe21446d8405f935219f406482df0671009e14a89648037169c1b1401781be0ee400d839904b6009c302819b04ae07e41da801700be02849c380831e7e3d247b28531010a184c16540859de60b1478a809907ba1d7c1c38f568107037c1cc81f904b6006c1dc80170c0a009c12b819b00be028401b9387028a1e0439e808301c203fc972825b03f2006c00b805f010a02866f982831b2d02160fc825701be0e641dc80851de616447c44085804e181412b819b03f24e1c144825b076a037c1cc801b0772028404290dd048a346427d8f4926423b2a042c7370ef205143098f3f00720212050c0270c0a095c0cd81f9270e0a241da80df0732006c1dc82c501421e2486e87cf0ef2051479f8f911ec9051601b8b43132a41ca050c2431a320b547ef405f8806123a00bc1f901be0ee400d839901fe096c01386050336095c00b8dcb1f0241348159035270e14c465680a117ed005e0fc83b501fe005c013825700be530c223405f81be006c0da922f03f20ed400b815d07720e6407f825b004e18140cd8257041a017c16282eb03da0c8c0a2405f876a0b1c536805e841b2a344f982f9137106d60fc801b10da07e400d825b00e22c0a06fc20d03f20ed40138605003614f497683a3003203fc00b825b0336095c23b8467058e037c4c5895b1aa611541b5805f99d6537402f8c770a664e1c99040df804e181429e92ed00320e8c23b846703f20ed400b815d041a006c5a6854901fe096c0cd8257036a0b4c06f836b87fe21b206fc0df258233d40df89950ef243749c188891bae49c47c441b5828a292c3a183ff2582218c02f81b5270241ba106c1f9076a009c302801b0a7a0e8c00c80ff002e096c0cd825704020b1465d898b10c61a0c67a40ff841a03fc15080270a7a190413cc5190c2a186461d40ff8e2e07e4106869501fd083600d82a103f20cc207fc41d083500be349948a804f18142bb867106d600641ba8819004e00bc2b7813902824b940dd82dc805f006c00b8c4314fd009e01381f904b6006c2c2802f116e184c31d837506d6006412b84350bb60964106943101fe13ac06982791f890dd600c88b903f215dc338866b186e0e521b5c57706d6006c18b436b8cd619c40fc81c307290c5e07e8a7e8177100c53f402f83f20ed2013c0171386159c013863b2862271c4d1802f0bd224e2017c5770032206445c801b017629fa013c0171386159c01382a70546268c94289870c76171c2e685e7138d009e00b897d1386159c49c80270c76271a013c0270bd2268a013c2a123de261a00bc6050a7a009c00b855703f22d3412d8d2b0eae024400c831729a2238c113802f10310c5e0fc853d002e009c2ab8b4d04b6061469580910032185c91b8725223600be45c82dc802f07e45e382c5002e)) (q (ReplayFast.packedGroup 6 0x13e21482ab12ba0a9406483430102040c06686a3009e1c2c302860101c23b4c5be80790166247409e821f0f0a097451b92932601033630080cd01a22aec274922e819b0334068c2a5010203241a18c0702060aac4f3895d016a0c22066c2a50c022aec170844d04da02040648343180e040c30082ab061202cc53f404f8556013a040c52305520aac02786050032020431e87190b9e13dc00f8523054a033412e80d1067a04f410f8195030a194427281b481a3020431280c90a460aa415589df01a203a455d8ab50656080a068c6050e320064066825d010218f42e7801f177e19240ec884301a103a655a8aab09a62aea040c6050e3219ec325867f1222148c040817d027a087c074408185520aac04084d10c0a1804178806281930aa453e40b78c0236aa03dc01704b900d614182811cd9004648084a8801f03dc03f927280173cc400583ff1c29002e00580370286363c1fe83ed076e0fec79b8f2d1e66149c2c58011133229242858f390d9e1aa455d839f1e564b3c7978b2b08ba182c3f1800f104a15a4314401187fa3cdc1f68f2d0b1602741ac83fb1e660edc0a18d8f006602cc44c81d71b0603240868f2f0e821d4c0848b2b08be02dc09587e700fa01ec4518010801730b405981431b1e00d4203800a806b0fb40fc8f391e6e14bc61688990a7e0ef40a18d8f006602cc79680c906b202742c58f2f006a2d340e881290a923bac7558231263100d60fc8f390cba00d478d40c99e6e3cb470a810718c203242078037077a000c3028434820f065c70a8f2d013a049401987df0fc21f5409981071e221154239847f1e564b7401b81f905a1065e02d805d1dd60d7479541339e5a0d643948231046a3bac788835d08aa3cac23992dd04ae00da064c58b013a0d64293803318c2510c20784ab01921bfc7958f1100ba152c11a81070e5e0d5c3ba847314dd04362c5809d06b200cc8728b2b18c2510c797840f0956032437f8f2b1e22017411a87208017360c0eb88991e6601e478d8167021a0ff4794800b1109043644c846907fa3ca2005c8991e36059c00581f9021a3ce2005cf1b02ce01e401b888f0a56002c099413b8bde26f4551925c806f00dc09d819c806f100c82880371132065c0cd902e833b415401b8899032e40bc2009051033711a40cd4197832e0ff482a419787fe4eca01bc197080a00dc58f90548017002c165419ba5fa3cd20cbc187024e075201bcf3503da373c01b8003024e45fc0a59055038e070402a86b31f0a3cd42998ff51efe065c3bc8fd521ba1e6416a8243048e0a2418192e0832f04ec00180a7009a21f48bf81c703821acc0a3414b809a052a0c8c019008e43ec117418f878a0ed20bec42f00610336018801f078a180443640698ede475a018c0690c0229fc0188019054a03340ba817d04161dbc28f819d057a5172066c60110da01a61ff8069031e095401886010c0a0aa406681550466040c0d5831511d62cd41b44069831e0aac300806924e601fc58140698062087c0c782ab01ea0b1c168861900d21bc49478a8503fe074a034c01f055603d416882c7031e00c4155860100d2087c023801913ba2144581817500fe127c68e825107ed063e02382ab21f6029c214818e819b00c406682ab01ea18040e282d8819b0334152842900620aac0d983b4831f00c409e82ab003221ec15281b2819b180451b403180620334090c4a90835033615582a90062033462c8255054a006430080471a9a019c22389a105d2129c19840cd87a200c600f82ab0e320a9462c841b00624fbc066885701a3180453f403189420aac3028719054a09546a48c59003219347de8d530242034443c950d006207f446c860504aa18040c78a4e81a31804a6d80d10bf20c6a0c7c6010bc6334c43383410419062e185851e81eb03d41824183803223bc8e6888c81eb04f40b680f524e5051e0f6825c82431c64591411385224c02082c003011a040c156408d811a096c04683a310e204144d5824902aa32bc41d82e90df209c4944410590e2092404682a31c7e040c00e826525960412046c87104920974438824903ba0a242b6811305460a242b6808d18b1044e1e489aa811b21c412481dd020632bc37c82a31c7e02340de83c90376060a081c103054a2852081c113180e21c44d58155020600640628a7d0f4a0484044808d13ce04f40d0849f10f504860898c07018a26ac438815514fa1e946f889e682270aac4ae4103935621c415581030cb2181c2fc81ad0852157c37b8693009d040e6a98161027a2fba080c21d0c8e46ec43040fd8e6642541d094fe81e704f417a40e1818a031c50840cd876606b424281a2813714b459e4093899a0972048c4a3076901466b88da704ee3632016c2c904020b1a011c4030bdd00566a9845524d24562001c00308620244254820e8007000c049863b0136305a001c2a70556000c57a805101224a1454b842b159624ac3dc911d0046097c9138014804701440489285004635b400182ab15ea27ec54b892b0f821edc13d8aed0f721ea48e58a73254a00561518a20800710ac21880511ada008c0489285002a040401689e1153629f454388f313461c242e285eb106e20e43f682a30242283c11d80cd245647c46f4823f079a0dcc5498a33146a31a40018a99031e2a542f7825d0802070c1b381be805b) (q (ReplayFast.packedGroup 6 0xe00c8451016e018430080110182005c2a0864101aa4f540068e7f0a2209746ad8003037d035603080de818302dc1a683fd0306018406a80190182087c074840108c903a60088061003226e40748401025d03a6074827b11d201f497e8dd6818313ac06980c0830702dc03080190c0250c410484eb08c9035629d860127f22d3205bc601016e070a060cc1d025d02de05b860107e206fc0938500816f02dc32e8061003218041cc886f27f20b6c2c284510182095414b82910496035421389ed06ce037c20083f107fa101401f818301a602c417d4183823e16447b48da306da3db208fcf4120ee426482e40d58c0202dc060824b04aa01842c293f906ce037c16840c1816e03047278a8081830184300886f016e0b6c44f831b00c218042a08809080a0cd205bc0610c021c7c06080b710de4fe400b8541113e079c40488b50cb609240ee928904222fec15740c18c0203046ad829705320cb2060c0610c024fe41ba40b780c2180438f886f27f2049c060811f0df2196c14f81dd01aa02da08fc601116a393c06d40c180c218049fc825504ae092c06c8366816f18045fd825d0be21df413f4093817a2ab2030c061084e01840d18601016e0284200847b00220cb46ad8092816f068c2e085b9080218040dc82d90d0a11ec2ab85750659018630080c1016e18dc03081bf012a01ea05bc5c10b7203042198b91080202dc00c8601023e0ff40df8ced25ae307452583b4823f180406c849e818310042dc85c1016e128c04b40b78c760f2c16c402f818202da00cc401003200bc08f83f10c024fe4437908f0dce1bcc1a2827f01b20b3c04a8250823f100400c802f0c024fe4437889f042e423a017c5b9005e18041f8828b172e07cc0ff819f22b6060c5fd835d069209fc06c87568033047c29d8257002e10043008ae10456017c2bb82e90476088434280190b36493c16e422b8a7618041d185c302d60cf208fc4010c02047c1bf886f27f20e04200871b06a207cc115834d0cfd0e06200811f06fe1804437840113060fc484786e70de60d4416781f309910dfe30086930e2e1b2c05082d4823f18040e1801104ba356c08f412f825e3d821a6c4a1181a127a05bc0b7069909463ab80db04a10df611780e2843f04f410f8011276d0dee30086c10e2603621bac011176209721b7c4010c410d9e1fe914685eb18040df41a38c0207dc06e915b038500460088097880a0fa2008c25b05ea004445683e30c020d9c04b871b03460d440fb832c86cf095419e401185ea0044300854107510bd617a84a8867b18040df812704b10bd600880df05e90a8e1ef82a285eb05ec168401184aa18040df812704b22e440938601037e095412c871719b616e42e0825b05ea004435e891306790d8e286817b197d0bc680c93252169037e30080de815b02b417840038c02000c6ef832c820f06ac08391d9036506e630086330d7a06e419e42ff83a205ba001c5df01ba000a005c00b1e5104ee057813a843b185434e81ac816f0874095404187560bfc0204003800602da0a5c0030295064600181908307000c2ee40998006060a00cc0190131028600180a084170064105435f8006519a116c0030459003600c800c80870064021435d803221fa1acc01908b50196001806486af000c21c4151800605421a6c003079d0d1600c83b08677000c19d434180320dba16ec00305b90cf600183f482d7000c0b5411f8006047a19bc003071903d600180f480db000c03641ef800607ba0f8c01903e10cb60018daa82db000c0b6431780320cda03fc00300fd06e600c81b8861f00645f54135800604d20e5c00303950c2600c8a82834f00640d3430580322daa17dc0191741032e00c80ca85f3006441142f58032309a05fc003017d0bc6001899085d7000c93542e980321232170c003061d0b7e00c8b9a85b3006462942d7803236c2125c00304950b56001932a855b000c4ef40d980060362155c01915c90a9e00c8918854700645c3429b80060a6a13fc00305ad09ee0018de284ef00643c942738032362a136c0031451099600188de84c300645834251803235da123c00322890906001888c8477006437a42398006229211bc003117908d600188c08463006440c40c180060302117c003088108ae00c85728443006436c421b8006518a10bc01928e9083e00c86b6841b00643534203800624ca0ecc0190d11075600c83d283a7000c87d41d1803211d20e2c0190891070e00182ac837f000c21a41bd800608aa0dac00312a106ce001894e835b006421f41ab800625020d0c00312bd0676001896e8337000c4ae4197800625b20cac003128d050e00189388267000c4ba412b800624f2092c003129104660018956821b000c4ac4109800625c2083c00312d5040e02693a881ef43142b740f19aa608cc253402980520c9c093879e81a316bc07040299b1e034400c840307fe37346e388890d4a2264014937f095e27d2068cd8f01e203446e340f19b1e005c6e980f11ae62d0c3c087cf04823734200832681e3005c6e98d8f080637f46e640e1809e2ada014cdc907fe00a2068c3ff07fa35cc1428dd0819b1f6407885bc8193100c217860508520ffc06490c300620972064c6010cf20a943028333245e0464367804f0032032412a85d110fd0326302860114890206302860105f1) (ReplayFast.packedGroup 6 0x1814300804f006205ac0088d0d07fe0202008c0310852004414d8952802300c402780c7054a181400881f303fa02dc28f8415058e00b44fa8d5480230a9421480c100a600449ca801906b5007e0ed8a24803302cc064801f06f24db45be40118c0a0a94063804f0062041c00880190086059463f40198c0200640278031073e0c9c027801907360e7c2a5803112a6031c02980c108520a9430286010bc602cc1ff82391e9a0c840209395280a026a021c03112a6097c214804f018e014c06082a50032181430085e3008602cc064801f07fe100c2ca823927a6232c47a8f4d01fa16242848181050610b403a8a190202289203ac3a10362418497483da80870a9430280c7009e00c408384290c0e0a94008803112a604740fa804f018e03042fc80190c0a18046aa83fb027601d408c831b00860074137850929060b4208cc1190cc62e0c27b949a823327146f88a03165e40da083c33315460c340168d54818f031c214842f2186254a063c3af0061014e21481a1054a06ac02980c10552031c645823f02fa254a063c12b065200bc88e87b9175e0d2c084870f03b60672029c0c108520a940638053036606840d5831d068e28b41e68791238e1eac08340c7823210a40d082a5035605f42f180190052031c46489c100150466060832b0211030615480c10231031e8f887ef0f2e04c464540c1826a10bc018804f054a0aa43028601018e283c0608165096605fc093802f0e8e34ea060c2ad018243543a3911d0fd2489c8f8825f06e629141ff84b482ff44743f4922723e2097c1b9816b948a0ffc678413588520aa45434131847e254a093c9a30966278208fc0351c2d008e1f98022823b0a6c35982e716b900662178429023a178c07080190c0a00c44a990c31c420ffc7a6411d8166181430081868033181430081870c02181408f8037023a1804302811f006e0aa400c80c914aa0d5c166868b058e0adc83e8953054a4c14465859080331814300811f20460aa40be80b9017a0a9400c803704ea3f3497088cd003e0adc223411f8c0a0a0c01b411d84ea3f3208ac9f5021702e417d406fa18601bc14f40f980062c0a074c02f0ba60ab2072c2a709d5038e02880e50b6a0ed2028c0e31b861014093805081c73634141802881bf292c43880df1a1a217408e89dd1839037ea63847701f1036e2b5870d01b620e442586df131d036e3a8876103c607a493740d9837e0fb487840d5a2b644d40f9924481a707f409840c1920e046205bc1fd031502c60ba820a808b007402240a1827a105a04cc111093d025e1b78bec8127000c33340758c0219e2031c13d12c100ee01d8e0080c301ac1af40538c021132021c59f01c500fe191817e807b15d45094019827a0c22008c60703f500365808230800718040068097000600fc4f140038086180401f81bf00220034093840507fa0fc420080970032000c06f806301a6158c23f838b098e0a8c373803d1221010e093840508022d4201fc00d0c02025c001849701be036200cc6010032070c2b786e70dd250c4111800d10de000c5ac803f07f2102c05e80b9013253c432281c508ae04d4248403f801a18044378019038650c45ac856f0dd2088c00181cf026a1004a7890cd0baa356200cc4010032000c3008405008600fc2a0853b01b6133c09a403f80060064202803f00871264085403f8032049c029800d0c021014001803f00860cd2029c00d0c024fe4001826110de10148bb81d68087125c09a403f880a0ff41f8860110de037c320831729b20ebc04982aa8033049c300800300320a6414b83f1080a06fc19680b107160bec0eb401999b60bd2006c601007e000c00686950b7217043468273038600644e7403f8b72000c2e082730c0200340e1801900861c4c01f837b04fe44fc8c480b6807f014c00880430e2616e400185c104e602843ce84cd04ba10143758601001a070c14b80030b7217041398713049a030419681ad0c120a4434c825700320b2408b948300221a3420086a3007e018403a893f01aa362459986fd1b4621c41d087772066233c08a40d594960c7c10340618b721704300800d038609340d682910d32520c0088713000609cc00c868d0802050401e84a908ca0182060d0c326364a5a050c5b9000617041398601001a070c00c80a1049a02de93682c88143003419e406194960c7c7f940538b72000c2e082730c0200340e1801905a1010e300800d038616e42e08003080209cc36580198d821af42fb835c801b456c0fb860102d60c3c5c887170b821004001800d072211ec13f832d071206fa006d15b03ea180400185b90b8209cc05082d5067e1c8c03d400380c2180443780b700c200643008451001a010c2519431041213ac00180df07fa1e1a001c00300c2003406f80430946180453d88ad016e50c41828cbf078a18040308a7b016e0a841be404380c2000c00680df0c02127406c403d827e014a006c0610c0202dc01e853b1bd6202412d8405001a061409f8042801b000c300800d007a161413f403d801a000c00c84510cfe018400c840107fa307401e86010fd609fa01ec67f01a60bc456e400d80c2180400193f90032114405b80170a821904a188e7f09d6034c00683af0c024fe473f800d04aa082432e839907fa101401e811f0b2222a40f58f68801b097415083fd1c6d)))) (q (q (ReplayFast.packedGroup 6 0x41ca000cab9000e50c4001800504ba00040b680f5027a08cc4d6883280032ae400394310222001412e81070512022400182d10c7a0dc49e980091dee3dbc0008f448013000c9e98289000a002463e85911f150026001859120f9001e55c80390c762aec0448625083e00241508a15000e0402004c0e1005e0152003cabb01c20024429800702b1015653e8163194100e601c825b15720b441b1867e80732ae4019805f00662ae42be80170006076c1688089112a520c79b8591206100ce002825c803b336c080400981c23014533400789a22f8a002c009000e044c1488107000600741639495059203dc1588279000a1c5c06983e0800b001404b800304ae13ac2068545149219041178680803b001c49282910226000c0028257020e118415f801d058a0f845c1886d102a00cc1cc849b122100ce0028291000620cc12b81870cc6001c9828255064e00e401980551c2a34fc72c405596160a142a583d9001500ce730903b1e6e00cc208403980060014148883304ae061c3318007260a09541938107007201541408f4f0a96240c1ec84731e8a0edc1a640559c4639d469a909880730a1c14186ab1c32027c56f8903087611cc453401d800e21a41488003000a0b4401c86e916ba015400e826f0a120174068886c80bb0014001886d0522041c3748351044e001c0898003000a095c12a8327106611143d88399245e0fec083872b00064f4c02e807702ce050c05a897c80ef22640768591050e3a4a02ec0590b220b2c0b38e0280b3047c72b4039800e0a4408382d108c200e41a7871b0e2e277427a403990d20a445ae801d10ed001e148810700720b1c17182e505fa30e428f8aa3000d00e61488257020e00e43aa82c50bfd00e6001800510da00e4148824f020e12a4251911300b2088c9a0826b058a3eea02cc65902c21dbc28f81c90ffa109c0e540398522093c0838155044e1dbc16f4009800629fc002c009007a0ad4050800900da0b1c30c8255002e0ffc00193d3007a0d0c3168a6105da297400c816710521f443d38005035209b407f82c280130ffc0508017020e095414884050012006652e862d07422c7c01b8fcd04ea347a004c0a107fe09540838291080a028c0b28a5d002e4f4c3168097059620a402e87c70fa243943c1800916863cac0528da08013025c050801704aa041c14883ff080a028c52e816527a618b404382cb001220a43e390e50f1a016402e80c300720a240598591003201dc35180a9183e3d54786859325e24c2c131840f0326207407481de81532c7c36883071832205c259802e80ef041c14880a107fe09542028a5d002e4f4c31680a302ca0b2c02e85910032025c157800910521f1c872878d0512093403b86d118320296207881d01f101de7aa8f0d0b264c2c131840f06060e5c03b8a548147041c1488255024e0ffc52e8a6101462c0c2018115031626e2051c1671606045417640a185a201b4083829104aa095c0988127014227d407c40a185a2071c0d780bd01722fd204bc3f110420fcc53f409187be0402041c5c723ee2c748674071940e013c2098a1480db0134036851b0152028c00181d3046e09040778227172213841a880830dce069c153838280db013401e8223286215bc09e81c102721ba400182a100e20814051827703aa0764065806d00f6351416485190a16188c16b84a3025901c600181c1027a01340b780b9038a128c19840578bbe0374179400f878a003a01ec03d054206642b786e70632165428485110dd650c404b822305fa13d402b8071070a051a02bc03d033215bc3738319014e028415085950a3202bc3748705000603dca188097044602cc05281cd029607b416291cd00ae0ffca55815b183a024456f812f137205fc50d8c9704f616bc2e380c502d2433a052c03d054206642b786e706321654a18809700e328ac168403d807a52a434580a506321b9c1a8822701dd00f607d8c0d03b60b44120863d007a01c48e584eb036500f612a81911a9a00f410e40fb85a2005c1508003028a1b9c34e8351044e06c407d825d299e0f141b240fb85420b440a286e706a207cc07d41b185a20514373835103e60a8400b8be704ba03ee04b82d105fa277407d41458542090400b8191028a06c412e86e907ca0ac20a2c2410322005c04b831903e609741a886e9129605120d9c00305da3dac53088b314b906c6120859504ba14444a58252812f1c5c34a8003226e1b2404b81ad83de49e204bc695012e090400b81910542456c0f9835322a24c1c2ca823d04ba144418941a38686041a0d0d141002e202a0cfc3c504aa235206ad11d0d2a03520cbc9cf0d91004e00982de83170bb431684691ed5060e45d88e114b500ee35786ad0075034614e8b010b4102260688aba8027004c00e808904190606144810681bf1ba40ec40118022037a06cc01101b105fe0088ada82fb00442614065802201920a8c01102a105ae008839c8277004419b4135802220c2098c01105c1049e008824a824b0044a63411d80220b0208cc01110e9041e00881c2820300440df40fd802227ea064c01115d9031e0088a52818300444e140b78022065a04dc011153902060088a9680eb00440924053802229ca027c0111441010e00889d280830044579403180222bd2016c011144d00667958f0104fa3d3a008c42f018e) (ReplayFast.packedGroup 6 0x8420d8047005e4b0c035802700520da2017c021003a106c020804700a900a60108011003a009c023804100aa000c961806b11d60a0c4c2402180220074013802126fe000c0178920804b16bc0c14021803a0ce2008c01d000621b40008027003a0a8412d80f90526005c168865d014e1a2c0a58029043602fc0e381c10126057c01083ff00210076000865d004a007400b82d113ea018c10784a50f5e057c08a4025803a000c53f8293004a0eb400b82c905a2000c53f80010cba0e8c0028035056e354c07889e902f2238a012c01d002e000c53f8293059200d415b8024806b005c16882c90002197423088150951009600e82b3020100760028025003900be14188e8804f0a84000865d011a0ed408080010cba0234013856714fa000407086690c86066a013c00519b600960198027004a03d40bd82a10002197400180051066061c082856b29860462012c293004e0b1c18587f50049009e00d829300021974002914d04e2142428c802f058e009c3fa933711aa0b0a017c00301ea520c116840c804f07cc14980010cba001416384610236354c05884a4804b4be40004019800641cc6718f3e801b04242d780b6800f124c0804001800e000c000801914fe009400d8c85004e01240064027858e0b44112831a801b0004001801914fe009400d8005000e096c013800d072600bc1b182c6805f000c53f8c8504b60014434846106360b442a3817b00c2035c08b81d5029210340de871b1a81006e05580ac801b00040128003003229fc12d8007000a50c408381cf052a4b0c03580670292003400380050006006453f8001004a50c4083829504b6052414981cf004e0b442a382c901ae103400d926d2a19009e02592c705a244ac1648061022e0542012c003003221b2011c00300490066000825b000e011c1f98019004630349ea806480470fcc023825b020e01049ea805500c90066000804701ea001c002800f00fe100c16382d128620e4c30c86730cda041c3228027266e0b6c6374001800e00040028023006a0064083825d005e007200cc3ff0006017c036803d00321d9c0f28b0105a100d60018007004629fc019802f802e017c33b810705920a5421b81f08047000c011886c804b00d402c82871e89008e19c802f000e0014011803b020e01ec4d482c905a2009408b804d0376032c17981008077001c01783392862008e002802300be0972011c1db0806001452a88ab004601ec16486ff183900be001836b000e0004002937f10c6005c02f855713520b44083841b0052336c0374029852601cc3454007800600140038107005e00a401d8057052601ec07582c905a2474c2308355102a0014003802f04ba0494014818500a2041c01d805d0eae000c0808ba715ba45dc1144051800a01ea01dc03b00b601440148007020e021400b83a300060b444fa817914fe0a4c3b7816f04e206949f982c8810b0014017825c807700bc002825d000e041c017800100ba00ec4318017000e041c0178029030a01740428d2b0006001408084190bbe336c1aa840d125e08a456e405d800a097409480d880b700a401780070002016c02e818502ae054c0aa81f503fa299403b801180221d6a03bc0050c5d0176014802f00b6055c0a9803b000229941fd886280b700a4017817323690146014802f01e500ee014802f000e00ec02889db000e041c017802900a20014330883b0006001403d82d126060b2409f877d0676118440a886c80a3174c6f88157013100ee25b860c8053001c00080290076014402d807d021a0cac099405b934e0cac4e54051800200a409d803b00ba001c0838289000600147c3805b00a200dc00b8f3720ae3fdc4c6877921ba090c12282d30a9e080c03e9413134d01460018005000200a409d803b00ba3e1c0178007020e0a242b3839f18f22934826807720761e241f683ff07f6103c3f2903f1cc2414c04e84a707ae11fc2569044807700a40178007000200ec254809b00a2460c03e810d063a06d204dc03b0952021c04bc003006e42e41418f62810f000c1d1812c80a3000c2b3836b26fd00ee1e88007000a021a014c02f000e001401d802900a2021e3308446805300ec003802f0052276c0ae80508077001c01781070202177c06e80290c1a014401d800502fa021c195818d2986060a043c09b0b5e2a7a039c1c70f5e01cc204403b80a200a40838003000a0c9c03d802505a207343d7804d1bf2074401d818280ef067403e89a70f1e26da02ec5af02fa01f40994057800a007202ac1010bbe03741798ba31005010607a82c705a21864023800517ce09b4120833b299e1be437991d30a2900be017800300820784166800f160501060038107005e3534035803980ae0402017c007020e000c53f829310da00142548315036e05ec23082c68017000c0058e57050a40c2003c2a1033a001c0208a230b8e031442380071446010412389fd042a47fc90c8a7501aa1d1a003c0412516001c020928b027a00245118af7180a29d2004c03d0e55001e5118001033a271403e821924ce2bda000cab9000e000400b82d1022250c40838089000604f40048f251eca128495e89ac801315f40a090df2862041c01780052862041c0a08017059200242bb857d0d760aec50e402f80060a5424a40098afa050486f80170222022400183590b22)) (q (ReplayFast.packedGroup 6 0xac4be401180020bdc0088311032900463d080008017197401380008013000c00481650016095c008825b030a010400b8189006a0e6409f85d30026074c51d80191956006a009c0090022002c12d800304ae005c0098181009e014c19a40138016096c01a8181001200442e987570016005452a8341006e4b7c17c400b801200d404a8032801300d402b8003001600d40c080050022002400b801302ba008a009c01f0af215fc012803d00a20b44436803b038e0704026803f05fd0026002800904b9002e01a80090b0a00ca004c009006a063c2238035078a0954001818103ba530c5fd8049025900260c0825504b600d404783c5031e000c54080130c6a0c04010865d01160e6400483bb27a6002c3268c751216014417d400b858a48dc0058097003615c40184009855a18d4a5d81a1000601e40c082c7002a00e409182bd046a2c0c8a680090dca21843a7883700b205fc1b5804680b317144878b04802752ec01086bb089608cc02c94c3014e0b1448d8a5500290026009800880b3053c00440218042002202ac2890661014650e8008809f1df4004404984d20022005c00b17b5011e00594dc808b0a2428f403f841e002201ed2ad001100e628a8008806f099c004403180163c52014c00b1e6d00960128118803f002c7b2401b80163bca00ac00b1e61004e1d790f08017006c00580170591004601380348017002c020801a8017006c00b801f0022009c20d800300260b442c2803b00da15e42bf85d3003e004401382d1022e001400980150052050400582bf18ce013a005c01f0022009c1cc80031a8a30cc28c800b039a1d9c60e8a4b14c100a60018023807621b200ac01f00220e6401382d1000a0aec00a8a1d0016040c02681c70382083c17f400b8006002c114865e803f007c0188029020d002e011800a8063006c12b801f058a004c083806d00be000c0c4803102ca001c19384b116ad00c672784a8805f456c07591f8803f0b440098050803700cc009c01b003e05ec001817102ee04f413280690025007e00f83bb003e022c00d802f021603ba017c01f073216441e28018803f006c175806b01ea096c03c8003003e038c100810101b2011401b401f803603d420d800305d601ac07a816d045a103404894ab2a19006e00f83bb0035007e00d801f00360ebc12a83990b22096c1e2800327a6041c144938b16a6387a00dc02f003600c4067801d001d00c600d802f020e0954023810104b201540e9401b805e000c02e803517220a841688a2b019e29fc00d826e805f4cdca678031008e2f9c6a6806b007200f42b780df005d00e601c810680630174090402b8062001412e81a9007e00ac0138003002e00ee168868b160500c6018802b003f0a8400f40318056009c03c8095031e00ec5408625009206a46b680b501ce1d243a6874f10561efc41b8059179a191c0184059953611e4040403b820e0a24024802b004e0e6405a80050006085401d8447194e354c073874b10022a6c23e8081108a0ddc2d78f9480a7100c3a24049809200ac01380030d9e100c436404f85f20972024c1a9007e005c0158027000a000c12e82cd160500fe001802b004e21b2016c2a1001100ae05a8003042a004401a80010012197401692190e961d1c3ae911d007e2e440248a7f04be44d407080c1005601f4063886d033e0c9a024c035172200140d482411a9a01ea01fc02d006a000c5f6871700221b3c3648aa3017500b6000811d0022002406280b5000a085490c80490e8e1d243a7911d007e20ac41b802d282200c4197804f091605fc0a686db051a097c3e99494809f00c419780b5035204d446e80c88093004400480e101124872016c0c50106014a014c06d0835007e00f8003004e012a00fc003004e0cc2004c0030346013c50780291436002400f8a2514462e445f6870d130e18940d689cd021e0bf450340099436068c5078029009e000c2d7802d065e2734a18800905fa288c09e80f7140e189c4c382c505ee409a016c1a3141e00a40d5804f000616bc01e8e61016a016c4e64029805200b45c88986805b00a4016801d00b2261a016c029130e0014016800109aa288a016ca09005a28940d5804f139a085405a85af0092476a01bc0cd149e198c000402980522894014801f1446013c0d58165141200140308a1500e215ac06d8d5302ba129c4e68323010e00da030ca092516273419181ab016a009c014801f14461c5c1a881f500c21a4420e8e5a80c3001400183b505ee281c24482ee80bb197400040299412013c014805d2862273202ec5af0e12084c50d40298356013c2d78a2300ba27340148a1a80bb2824192804f0b5e000c02dc01d209901663f580ce80af009c1da404b807a21b2016c70d0e0e00b2024c4d9143501061dc828e807704740b58a98806b004408340078732089c1a88b91019e1b9c01a813d00da04fc24f803b00ee11fc1cc800302021064003838b01c900ee1cc80cf006a127c09f813702e601b4001822706a21bac37482a12636054452181f91c620e8c1648b6d10a100d61cc8442805f0b449fd82c680530cbc1b0876b0571009e0028e4e80434a6416d401d8042000c0028a7f1c9e50c40108223003a4bdc2414021817a00142b780210dd6100c1f98e4f0c8a0192010c06d000a01ec1684011803a106c1ff801d0022) (q (ReplayFast.packedGroup 2 0x460048717005e2fb40cb400580120014007c02d000600240258054801700ac00089e7062203f2002c009005a000c0028227003a00cc00781750016011453f400b801205ec00e800f058e29fc15e80b0800b0024016800300160014013801d04ba0004007819f1066004c17b801100ea00ac02140138286) (ReplayFast.packedGroup 1 0x12003c0048003000a005c12b801104b60074013800100060424006812b065e00a2000c009005a00ac00580130012000432e800713cd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32593 : (runProg 6 (evenMask 217) (s32593,get4 s32593 0) p32593).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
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
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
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
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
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
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h48 h82 h84 h86 h88 h90 h92 h94 h102 h104 h106 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32593 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R Z7648 u92 92),(R u1 Z3 1)⟩,⟨(R u79 Z749 79),Z5190,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z6200 u82 82),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6883,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z163,Z4040,Z7768,Z163⟩,⟨(R u22 Z1093 22),Z5715,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2218,(R Z6459 u92 92),Z2218,Z2218⟩,⟨(R Z3122 u92 92),Z7034,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4580,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5922,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 Z2518 49),(R Z6611 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),(R Z7193 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z613,Z4920,Z613,Z613⟩,⟨Z1789,Z6080,Z1789,Z1789⟩,⟨Z2690,(R Z6737 u94 94),Z2690,Z2690⟩,⟨Z3495,(R (R Z7348 u44 44) u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3797,(R Z7684 u92 92),(R u65 Z26 65)⟩,⟨(R u79 Z786 79),(R (R Z5503 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2010 104),(R Z6226 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2956 113),(R Z6914 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4146,Z7807,(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5761 u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6504 u94 94),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3175,(R (R Z7107 u92 92) u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4696 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1504,(R Z5984 u92 92),Z1504,Z1504⟩,⟨(R u113 Z2538 113),Z6663,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,(R (R (R Z7233 u44 44) u82 82) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z658 79),Z5007,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1834,(R Z6104 u82 82),Z1834,Z1834⟩,⟨(R u113 Z2739 113),Z6764,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3575,(R Z7424 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3849,(R (R Z7718 u44 44) u94 94),(R u1 Z43 1)⟩,⟨Z934,Z5614,Z934,Z934⟩,⟨Z2096,(R Z6276 u44 44),Z2096,Z2096⟩,⟨(R Z3012 u106 106),Z6945,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z300,(R (R Z4356 u48 48) u112 112),Z7852,Z300⟩,⟨Z1273,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1273,Z1273⟩,⟨Z2338,Z6547,Z2338,Z2338⟩,⟨Z3214,(R Z7132 u44 44),Z3214,Z3214⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4809 u48 48) u112 112),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6016,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2572 113),(R Z6686 u44 44),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3372,(R Z7253 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z702,Z5050,Z702,Z702⟩,⟨Z1860,Z6147,Z1860,Z1860⟩,⟨(R u102 Z2796 102),(R Z6826 u92 92),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3618,Z7458,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3883,Z7740,(R u1 Z103 1)⟩,⟨(R u22 Z1025 22),Z5660,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2144,Z6342,Z2144,Z2144⟩,⟨Z3082,(R Z6990 u94 94),Z3082,Z3082⟩⟩,⟨⟨Z353,Z4490,Z353,Z353⟩,⟨Z1366,(R Z5850 u106 106),Z1366,Z1366⟩,⟨(R Z2373 u38 38),Z6579,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3242 63),Z7167,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4884 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6040,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),Z6710,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3439,(R (R Z7283 u44 44) u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5144 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1900 102),(R Z6172 u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2855,Z6852,Z2855,Z2855⟩,⟨Z3665,Z7604,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3737,(R (R Z7655 u44 44) u92 92),(R u1 Z8 1)⟩,⟨(R u79 Z753 79),(R (R Z5450 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1968 102),(R Z6211 u82 82),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2912,Z6891,Z2912,Z2912⟩⟩,⟨⟨(R u84 Z175 84),Z4074,Z7785,(R u84 Z175 84)⟩,⟨Z1129,Z5731,Z1129,Z1129⟩,⟨Z2229,(R (R Z6475 u44 44) u92 92),Z2229,Z2229⟩,⟨(R u63 Z3128 63),(R (R Z7042 u82 82) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4640,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1471,Z5955,Z1471,Z1471⟩,⟨(R u113 Z2526 113),Z6620,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),(R Z7198 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z617 u92 92),Z4979,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1808,Z6087,Z1808,Z1808⟩,⟨Z2700,Z6745,Z2700,Z2700⟩,⟨Z3505,(R Z7357 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3813,(R Z7688 u94 94),(R u65 Z30 65)⟩,⟨(R u79 Z792 79),Z5587,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6231 u82 82),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2986,(R Z6921 u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z227 65),(R Z4162 u106 106),(R Z7835 u44 44),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5769 u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z6519 u94 94),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3194,(R Z7116 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4712 u48 48) u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u22 Z1514 22),Z5992,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2543 49),Z6668,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3321,(R (R Z7238 u82 82) u94 94),Z3321,Z3321⟩⟩,⟨⟨Z671,Z5011,Z671,Z671⟩,⟨Z1848,(R Z6124 u92 92),Z1848,Z1848⟩,⟨Z2750,(R Z6782 u94 94),Z2750,Z2750⟩,⟨Z3589,(R Z7435 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R (R Z7723 u44 44) u94 94),(R u65 Z63 65)⟩,⟨(R u84 Z948 84),(R Z5633 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2108,Z6286,Z2108,Z2108⟩,⟨(R u127 Z3045 127),(R (R Z6971 u92 92) u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4424,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u94 94),(R (R Z5828 u48 48) u112 112),(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u94 94),(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u94 94)⟩,⟨Z2343,Z6555,Z2343,Z2343⟩,⟨(R Z3225 u94 94),Z7136,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z519 15),Z4835,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1629,Z6023,Z1629,Z1629⟩,⟨Z2594,Z6692,Z2594,Z2594⟩,⟨Z3393,(R (R Z7260 u44 44) u82 82),Z3393,Z3393⟩⟩,⟨⟨Z710,Z5054,Z710,Z710⟩,⟨Z1864,Z6154,Z1864,Z1864⟩,⟨(R u63 Z2820 63),(R Z6830 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3633,(R Z7481 u44 44),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3976,Z7755,(R u65 Z117 65)⟩,⟨Z1065,(R (R Z5683 u48 48) u112 112),Z1065,Z1065⟩,⟨Z2154,Z6416,Z2154,Z2154⟩,⟨(R Z3096 u44 44),Z6997,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4506,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1388 u92 92),(R (R Z5857 u48 48) u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u102 Z2394 102),Z6587,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3249 127),(R Z7173 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z582,(R (R Z4890 u48 48) u112 112),Z582,Z582⟩,⟨(R Z1734 u38 38),(R Z6054 u92 92),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2655,(R Z6714 u82 82),Z2655,Z2655⟩,⟨Z3456,(R Z7287 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z735 15),Z5156,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1911,(R Z6182 u82 82),Z1911,Z1911⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6869 u44 44),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3680,(R Z7626 u44 44),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3745,(R (R Z7673 u44 44) u92 92),(R u1 Z18 1)⟩,⟨Z758,Z5465,Z758,Z758⟩,⟨Z1989,(R (R Z6216 u44 44) u82 82),Z1989,Z1989⟩,⟨(R u49 Z2932 49),(R Z6902 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u84 Z184 84),Z4112,(R Z7789 u44 44),(R u84 Z184 84)⟩,⟨(R u88 Z1156 88),(R Z5737 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2238,(R Z6484 u92 92),Z2238,Z2238⟩,⟨(R u127 Z3152 127),(R Z7049 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1493,(R Z5962 u82 82),Z1493,Z1493⟩,⟨(R u113 Z2530 113),Z6628,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),(R (R Z7216 u82 82) u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4988,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1813,Z6092,Z1813,Z1813⟩,⟨(R u49 Z2717 49),(R Z6754 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3538,(R Z7388 u44 44),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z35,Z3828,(R Z7695 u94 94),Z35⟩,⟨(R u49 (R u1 Z827 1) 49),Z5598,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z6248 u92 92),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R Z2991 u26 26),(R Z6935 u94 94),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z244,(R (R Z4176 u48 48) u112 112),Z7841,Z244⟩,⟨(R Z1257 u26 26),(R Z5773 u106 106),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2303,(R Z6526 u94 94),Z2303,Z2303⟩,⟨Z3198,(R Z7122 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R Z484 u26 26),Z4730,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1523 u26 26),Z5999,(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨(R u49 Z2547 49),(R Z6675 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3326,(R (R (R Z7243 u44 44) u82 82) u94 94),Z3326,Z3326⟩⟩,⟨⟨Z688,Z5019,Z688,Z688⟩,⟨Z1852,Z6130,Z1852,Z1852⟩,⟨(R u22 Z2771 22),Z6790,(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3596,(R Z7440 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R Z7727 u94 94),(R u65 Z70 65)⟩,⟨(R u84 Z952 84),(R (R Z5643 u48 48) u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2130 u106 106),Z6292,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3056 127),(R Z6978 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4454 u48 48) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u94 94),(R (R (R Z5839 u48 48) u106 106) u112 112),(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u94 94),(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u94 94)⟩,⟨Z2348,Z6560,Z2348,Z2348⟩,⟨(R Z3229 u94 94),Z7144,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z539 79),Z4847,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1655 u92 92) u94 94),Z6028,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u49 Z2610 49),Z6699,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,(R Z7264 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z719,(R Z5120 u106 106),Z719,Z719⟩,⟨Z1886,Z6159,Z1886,Z1886⟩,⟨(R u127 Z2837 127),(R Z6837 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3641,(R (R Z7573 u44 44) u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4000,(R Z7760 u44 44),(R u65 Z128 65)⟩,⟨(R Z1074 u86 86),(R (R Z5694 u48 48) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2162 u44 44),Z6439,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3108,(R Z7004 u44 44),Z3108,Z3108⟩⟩,⟨⟨(R u104 Z386 104),Z4534,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1393,(R (R Z5865 u48 48) u112 112),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6592,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7182 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z593,(R (R Z4900 u48 48) u112 112),Z593,Z593⟩,⟨(R Z1762 u106 106),Z6062,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2671 u20 20),(R Z6719 u92 92),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3463,(R Z7291 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z6190 u82 82) u94 94),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2886,(R Z6875 u44 44),Z2886,Z2886⟩,⟨Z3697,(R (R Z7633 u92 92) u94 94),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R (R Z7678 u44 44) u92 92),(R u65 Z22 65)⟩,⟨(R u15 Z763 15),(R (R Z5484 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2004 104),(R Z6222 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2947 113),(R Z6908 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z194,Z4138,Z7794,Z194⟩,⟨(R u88 Z1162 88),(R (R Z5748 u48 48) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2277,(R Z6495 u94 94),Z2277,Z2277⟩,⟨(R u127 Z3163 127),(R Z7071 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4680 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1497 u94 94),Z5968,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2534 113),Z6658,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),(R Z7226 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4997,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1818,Z6099,Z1818,Z1818⟩,⟨(R u113 Z2731 113),(R Z6760 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3553,Z7413,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,(R Z7702 u94 94),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5606,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2084,Z6260,Z2084,Z2084⟩,⟨Z3002,(R Z6941 u44 44),Z3002,Z3002⟩⟩,⟨⟨(R u102 Z282 102),Z4320,(R Z7846 u44 44),(R u102 Z282 102)⟩,⟨(R u90 Z1264 90),(R (R Z5784 u48 48) u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2321,Z6535,Z2321,Z2321⟩,⟨Z3202,(R Z7126 u94 94),Z3202,Z3202⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4747 u48 48) u112 112),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6008,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6680 u44 44),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3352,(R (R Z7247 u82 82) u94 94),Z3352,Z3352⟩⟩,⟨⟨Z694,(R (R (R Z5038 u48 48) u106 106) u112 112),Z694,Z694⟩,⟨(R u104 Z1856 104),Z6136,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u102 Z2787 102),(R Z6819 u92 92),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3614,(R Z7448 u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3878,Z7735,(R u1 Z90 1)⟩,⟨(R u84 Z1006 84),Z5650,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2135,Z6316,Z2135,Z2135⟩,⟨(R u127 Z3063 127),(R Z6983 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4468,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1349,(R Z5846 u106 106),Z1349,Z1349⟩,⟨Z2367,Z6567,Z2367,Z2367⟩,⟨(R u63 Z3237 63),Z7161,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4857,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6034 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),Z6704,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3420,(R Z7279 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R Z723 u94 94),Z5135,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1894 u38 38),Z6164,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2847 127),Z6844,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3649,(R Z7587 u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z141,Z4010,Z7764,Z141⟩,⟨(R u22 Z1083 22),Z5707,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2210 u44 44),(R Z6454 u92 92),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3118,(R Z7027 u44 44),Z3118,Z3118⟩⟩,⟨⟨(R u104 Z392 104),Z4550,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1413,Z5872,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6599,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7189 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z604,Z4910,Z604,Z604⟩,⟨Z1783,Z6068,Z1783,Z1783⟩,⟨(R u84 Z2683 84),(R Z6726 u44 44),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3488,Z7298,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5183 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1960 102),(R Z6195 u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6879,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3706,(R Z7643 u92 92),Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,(R Z7649 u92 92),(R u1 Z4 1)⟩,⟨(R u79 Z750 79),Z5192,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6203 u82 82),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u88 Z2903 88),(R Z6884 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z164 u20 20),Z4046,(R Z7771 u44 44),(R Z164 u20 20)⟩,⟨(R u22 Z1094 22),Z5716,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2219,(R Z6460 u92 92),Z2219,Z2219⟩,⟨(R Z3123 u92 92),Z7036,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4588,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1447,Z5930,Z1447,Z1447⟩,⟨(R u49 Z2520 49),(R Z6612 u44 44),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3263 127),(R Z7194 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z614 u92 92),Z4955,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1791,(R Z6082 u44 44),Z1791,Z1791⟩,⟨(R u84 Z2691 84),Z6738,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3496,(R Z7349 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3799,(R Z7685 u92 92),(R u65 Z27 65)⟩,⟨(R u79 Z787 79),(R (R Z5504 u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2013 104),(R Z6227 u82 82),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2958 113),(R Z6915 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4149,Z7814,(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5763,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z6510 u94 94),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3177,(R Z7108 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z452 65),Z4700,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u22 Z1508 22),(R Z5988 u94 94),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2540 113),Z6664,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,(R (R Z7235 u82 82) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5008 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 Z1845 104),Z6108,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2743 113),(R Z6774 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3585,(R (R Z7429 u44 44) u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R Z7719 u94 94),(R u1 Z44 1)⟩,⟨(R Z938 u20 20),Z5615,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2104,Z6280,Z2104,Z2104⟩,⟨(R u63 Z3024 63),(R Z6959 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4360,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1287,(R Z5821 u106 106),Z1287,Z1287⟩,⟨Z2339,Z6548,Z2339,Z2339⟩,⟨Z3215,Z7133,Z3215,Z3215⟩⟩,⟨⟨(R Z507 u106 106),Z4827,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1606,Z6018,Z1606,Z1606⟩,⟨(R u113 Z2573 113),(R Z6687 u44 44),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3375,(R Z7254 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z704,(R (R Z5051 u48 48) u112 112),Z704,Z704⟩,⟨(R u104 Z1861 104),Z6148,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2801 u86 86),(R Z6827 u92 92),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3619,Z7459,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R Z7743 u44 44),(R u1 Z104 1)⟩,⟨Z1049,Z5661,Z1049,Z1049⟩,⟨Z2145,Z6344,Z2145,Z2145⟩,⟨Z3086,(R Z6991 u94 94),Z3086,Z3086⟩⟩,⟨⟨Z354,(R (R Z4498 u48 48) u112 112),Z354,Z354⟩,⟨Z1381,(R Z5851 u106 106),Z1381,Z1381⟩,⟨(R u102 Z2382 102),Z6580,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3244 63),Z7169,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z562,(R (R (R Z4885 u48 48) u106 106) u112 112),Z562,Z562⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6042,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),Z6711,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3452,(R (R Z7284 u44 44) u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z731 15),Z5145,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1901 102),(R Z6174 u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2859,Z6854,Z2859,Z2859⟩,⟨Z3666,Z7611,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3739,(R Z7657 u92 92),(R u1 Z9 1)⟩,⟨(R u79 Z754 79),Z5454,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1970 102),(R Z6212 u82 82),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2920 49),(R Z6896 u44 44),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u84 Z177 84),Z4076,Z7786,(R u84 Z177 84)⟩,⟨Z1142,(R Z5733 u106 106),Z1142,Z1142⟩,⟨Z2230,(R (R Z6476 u44 44) u92 92),Z2230,Z2230⟩,⟨(R u63 Z3138 63),(R Z7043 u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4648,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1490,Z5956,Z1490,Z1490⟩,⟨(R u113 Z2527 113),Z6623,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),(R Z7199 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z618,Z4981,Z618,Z618⟩,⟨Z1809,Z6088,Z1809,Z1809⟩,⟨(R u49 Z2706 49),(R Z6749 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3506,Z7360,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R (R Z7692 u44 44) u94 94),(R u65 Z31 65)⟩,⟨(R Z810 u112 112),(R Z5591 u106 106),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6232 u82 82),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z2987 u26 26),Z6930,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4164 u106 106),(R Z7836 u44 44),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R (R Z5770 u48 48) u106 106) u112 112),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2295,(R Z6520 u94 94),Z2295,Z2295⟩,⟨Z3195,(R Z7117 u92 92),Z3195,Z3195⟩⟩,⟨⟨Z481,(R (R Z4716 u48 48) u112 112),Z481,Z481⟩,⟨(R u22 Z1515 22),Z5994,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2544 49),Z6670,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3323,(R (R Z7239 u82 82) u94 94),Z3323,Z3323⟩⟩,⟨⟨Z679,(R Z5014 u106 106),Z679,Z679⟩,⟨(R u104 Z1849 104),(R Z6126 u94 94),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2753,Z6783,Z2753,Z2753⟩,⟨Z3591,(R Z7436 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R (R Z7724 u44 44) u94 94),(R u65 Z65 65)⟩,⟨(R u84 Z949 84),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2109,Z6287,Z2109,Z2109⟩,⟨(R u127 Z3049 127),(R Z6972 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4426,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R Z5832 u48 48) u112 112),(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R (R u90 Z1337 90) u92 92) u94 94)⟩,⟨Z2344,Z6556,Z2344,Z2344⟩,⟨(R Z3226 u94 94),(R Z7140 u44 44),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z524 15),Z4836,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1630 u24 24),Z6024,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2597 49),Z6695,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3394,(R Z7261 u82 82),Z3394,Z3394⟩⟩,⟨⟨Z712,Z5056,Z712,Z712⟩,⟨Z1868,Z6155,Z1868,Z1868⟩,⟨(R u63 Z2821 63),(R (R Z6834 u44 44) u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3635,Z7484,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3978,Z7756,(R u65 Z118 65)⟩,⟨(R Z1070 u86 86),Z5686,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2155,Z6428,Z2155,Z2155⟩,⟨Z3099,Z6998,Z3099,Z3099⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4510,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1389 u92 92),(R (R Z5859 u48 48) u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6588,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3250 127),(R (R Z7177 u82 82) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4894 u48 48) u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1735 u38 38),(R Z6056 u92 92),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2664,Z6715,Z2664,Z2664⟩,⟨Z3458,(R Z7288 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5168 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1923,(R Z6184 u82 82),Z1923,Z1923⟩,⟨(R (R Z2883 u24 24) u40 40),Z6870,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3683,Z7629,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3746,(R Z7674 u92 92),(R u65 Z19 65)⟩,⟨(R u15 Z759 15),(R Z5466 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1990,(R Z6218 u82 82),Z1990,Z1990⟩,⟨(R u113 Z2940 113),(R (R Z6905 u82 82) u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u84 Z186 84),Z4118,(R Z7790 u44 44),(R u84 Z186 84)⟩,⟨(R u88 Z1158 88),(R (R Z5739 u48 48) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2240,(R Z6487 u92 92),Z2240,Z2240⟩,⟨(R u127 Z3153 127),(R Z7051 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4664 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1494 u94 94),(R Z5963 u82 82),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2531 113),(R Z6654 u44 44),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),(R Z7218 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4990,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1814,Z6094,Z1814,Z1814⟩,⟨(R u49 Z2719 49),(R Z6755 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3540,(R Z7389 u44 44),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R Z7696 u94 94),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5601 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6250 u94 94),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2992,Z6936,Z2992,Z2992⟩⟩,⟨⟨Z247,Z4178,Z7842,Z247⟩,⟨(R Z1259 u26 26),(R (R Z5775 u48 48) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2304,(R Z6527 u94 94),Z2304,Z2304⟩,⟨Z3199,(R (R Z7123 u44 44) u94 94),Z3199,Z3199⟩⟩,⟨⟨(R Z485 u26 26),Z4738,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6000,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6676 u44 44),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3327,(R (R Z7244 u82 82) u94 94),Z3327,Z3327⟩⟩,⟨⟨Z689,Z5020,Z689,Z689⟩,⟨Z1853,Z6131,Z1853,Z1853⟩,⟨(R Z2774 u38 38),Z6791,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3602,(R Z7441 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3874,(R Z7728 u94 94),(R Z87 u82 82)⟩,⟨Z969,(R (R Z5647 u48 48) u112 112),Z969,Z969⟩,⟨(R Z2131 u106 106),(R Z6306 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3057 127),(R Z6980 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4456 u48 48) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1341,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1341,Z1341⟩,⟨Z2354,Z6562,Z2354,Z2354⟩,⟨(R u63 Z3232 63),(R Z7147 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4848,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1659,Z6030,Z1659,Z1659⟩,⟨(R u113 Z2621 113),Z6700,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3412,(R (R Z7267 u44 44) u82 82),Z3412,Z3412⟩⟩,⟨⟨(R Z720 u94 94),Z5124,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1887,Z6160,Z1887,Z1887⟩,⟨(R u127 Z2840 127),(R Z6838 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3642,(R (R Z7583 u44 44) u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4002,(R Z7761 u44 44),(R u65 Z129 65)⟩,⟨Z1075,(R (R Z5702 u48 48) u112 112),Z1075,Z1075⟩,⟨Z2189,Z6440,Z2189,Z2189⟩,⟨Z3109,Z7006,Z3109,Z3109⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4538 u48 48) u112 112),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1400,(R (R Z5869 u48 48) u112 112),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6595,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z7183 u44 44) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z595,Z4901,Z595,Z595⟩,⟨Z1765,Z6063,Z1765,Z1765⟩,⟨(R Z2673 u20 20),(R Z6720 u94 94),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3464,(R Z7292 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z742 79),(R Z5176 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z6191 u82 82) u94 94),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u104 Z2888 104),(R Z6876 u44 44),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3701,(R (R (R Z7638 u44 44) u92 92) u94 94),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,(R (R Z7679 u44 44) u92 92),(R u65 Z23 65)⟩,⟨(R u15 Z764 15),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2006 104),(R Z6223 u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2952 113),(R Z6911 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4140,Z7795,(R u1 Z200 1)⟩,⟨Z1167,(R (R Z5749 u48 48) u112 112),Z1167,Z1167⟩,⟨Z2278,(R Z6496 u94 94),Z2278,Z2278⟩,⟨(R u127 Z3164 127),Z7080,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4684,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1499,Z5970,Z1499,Z1499⟩,⟨(R u113 Z2535 113),Z6659,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3297 127),(R (R (R Z7227 u82 82) u92 92) u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4998 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1821,Z6100,Z1821,Z1821⟩,⟨(R u113 Z2732 113),(R Z6761 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3555,Z7414,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3843,(R Z7703 u94 94),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5607,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2086,Z6264,Z2086,Z2086⟩,⟨(R u90 Z3004 90),Z6942,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u102 Z288 102),Z4332,(R Z7848 u44 44),(R u102 Z288 102)⟩,⟨(R u90 Z1265 90),(R (R Z5785 u48 48) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2326,Z6536,Z2326,Z2326⟩,⟨Z3203,(R Z7127 u94 94),Z3203,Z3203⟩⟩,⟨⟨Z496,Z4749,Z496,Z496⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6011 u44 44),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2568 113),(R Z6682 u44 44),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3353,(R Z7248 u82 82),Z3353,Z3353⟩⟩,⟨⟨Z695,(R Z5041 u106 106),Z695,Z695⟩,⟨(R u104 Z1857 104),Z6139,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2790,(R Z6820 u92 92),Z2790,Z2790⟩,⟨Z3615,Z7449,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R Z7736 u44 44),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5652,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2141,(R Z6330 u44 44),Z2141,Z2141⟩,⟨Z3068,(R (R Z6987 u44 44) u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z344 79),Z4470,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1355,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1355,Z1355⟩,⟨(R (R Z2369 u38 38) u48 48),Z6568,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u63 Z3238 63),Z7162,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4858,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6035 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),Z6706,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3432,(R Z7280 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z726 15),Z5136,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1896 u38 38),Z6168,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2849 127),Z6846,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3651,(R Z7592 u44 44),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z146,Z4012,Z7765,Z146⟩,⟨(R u22 Z1084 22),(R Z5710 u106 106),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z2212 u44 44),(R Z6455 u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3119 u92 92),(R Z7028 u44 44),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4562 u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5882,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u49 Z2509 49),Z6600,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3258 127),(R (R Z7190 u82 82) u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z606,(R Z4914 u106 106),Z606,Z606⟩,⟨Z1786,Z6071,Z1786,Z1786⟩,⟨Z2687,Z6728,Z2687,Z2687⟩,⟨Z3489,Z7305,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5187 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6196 u82 82),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u104 Z2897 104),Z6880,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3710,(R Z7644 u92 92),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R Z7651 u92 92),(R u1 Z5 1)⟩,⟨(R u79 Z751 79),Z5432,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z6204 u82 82),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6889 u92 92),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R Z165 u20 20),Z4052,(R Z7782 u44 44),(R Z165 u20 20)⟩,⟨(R u22 Z1095 22),(R Z5725 u106 106),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2223,(R Z6472 u92 92),Z2223,Z2223⟩,⟨Z3124,(R Z7038 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z406,(R (R Z4634 u48 48) u112 112),Z406,Z406⟩,⟨Z1452,(R Z5934 u44 44),Z1452,Z1452⟩,⟨(R u49 Z2524 49),Z6615,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,(R Z7196 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R Z615 u92 92),Z4956,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1799,(R Z6083 u44 44),Z1799,Z1799⟩,⟨(R u84 Z2693 84),Z6739,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3498,(R Z7350 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3808,(R Z7686 u92 92),(R u65 Z28 65)⟩,⟨(R u79 Z789 79),(R (R Z5505 u48 48) u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2029,(R Z6228 u82 82),Z2029,Z2029⟩,⟨Z2965,(R Z6916 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z225 65),Z4152,Z7817,(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5764 u48 48) u112 112),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2292 u106 106),(R Z6512 u94 94),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3186,(R Z7112 u92 92),Z3186,Z3186⟩⟩,⟨⟨Z459,Z4706,Z459,Z459⟩,⟨(R u22 Z1509 22),Z5990,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2541,Z6666,Z2541,Z2541⟩,⟨Z3319,(R (R Z7236 u82 82) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z660 79),Z5009,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1846,Z6112,Z1846,Z1846⟩,⟨(R u113 Z2744 113),Z6780,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3586,(R Z7432 u92 92),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R Z7721 u94 94),(R u1 Z45 1)⟩,⟨(R Z940 u20 20),Z5616,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2105,Z6283,Z2105,Z2105⟩,⟨(R u63 Z3025 63),(R Z6960 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4368,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1324 90),(R Z5822 u106 106),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2340,(R Z6551 u44 44),Z2340,Z2340⟩,⟨Z3220,Z7134,Z3220,Z3220⟩⟩,⟨⟨Z512,(R Z4831 u106 106),Z512,Z512⟩,⟨(R Z1627 u24 24),Z6019,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2575 113),(R Z6688 u44 44),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3380,(R Z7255 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z706,(R (R Z5052 u48 48) u112 112),Z706,Z706⟩,⟨(R u104 Z1862 104),(R Z6151 u44 44),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u63 Z2814 63),(R Z6828 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3620,(R Z7479 u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,Z7744,(R u65 Z115 65)⟩,⟨Z1063,(R Z5665 u106 106),Z1063,Z1063⟩,⟨Z2146,Z6411,Z2146,Z2146⟩,⟨(R Z3092 u44 44),Z6992,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z364,(R (R Z4500 u48 48) u112 112),Z364,Z364⟩,⟨Z1382,(R Z5852 u106 106),Z1382,Z1382⟩,⟨(R u102 Z2383 102),(R Z6583 u44 44),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3247 63),Z7171,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z565,(R Z4887 u106 106),Z565,Z565⟩,⟨Z1712,Z6043,Z1712,Z1712⟩,⟨Z2645,Z6712,Z2645,Z2645⟩,⟨Z3454,(R (R Z7285 u44 44) u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z732 15),Z5146,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1905 102),(R Z6175 u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2880 u40 40),Z6855,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3668,Z7622,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,(R Z7659 u92 92),(R u1 Z12 1)⟩,⟨(R u79 Z755 79),(R Z5457 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1975 102),(R (R Z6214 u44 44) u82 82),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2921 49),Z6900,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4093 u106 106),(R Z7787 u44 44),(R u84 Z181 84)⟩,⟨(R Z1153 u24 24),(R (R (R Z5734 u48 48) u106 106) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2236,(R Z6482 u92 92),Z2236,Z2236⟩,⟨(R u63 Z3140 63),(R Z7047 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4656 u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1491,Z5959,Z1491,Z1491⟩,⟨(R u113 Z2528 113),Z6624,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),(R Z7200 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4984 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1811,Z6090,Z1811,Z1811⟩,⟨(R u49 Z2707 49),(R (R Z6752 u82 82) u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3517,(R Z7365 u44 44),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R Z7693 u94 94),(R u65 Z32 65)⟩,⟨Z811,Z5596,Z811,Z811⟩,⟨(R u104 Z2066 104),Z6234,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2989 u26 26),Z6933,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z237 65),Z4170,Z7837,(R u65 Z237 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5771 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2300,(R Z6522 u94 94),Z2300,Z2300⟩,⟨Z3196,(R Z7118 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4720 u48 48) u112 112),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1516,Z5995,Z1516,Z1516⟩,⟨(R u49 Z2545 49),Z6671,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3324,(R (R Z7240 u82 82) u94 94),Z3324,Z3324⟩⟩,⟨⟨Z680,(R (R Z5017 u48 48) u112 112),Z680,Z680⟩,⟨(R u104 Z1850 104),(R Z6127 u94 94),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2755,Z6784,Z2755,Z2755⟩,⟨Z3594,(R Z7438 u94 94),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R (R Z7725 u44 44) u94 94),(R u65 Z66 65)⟩,⟨(R u84 Z950 84),(R Z5636 u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2121,Z6288,Z2121,Z2121⟩,⟨(R u127 Z3050 127),(R Z6976 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4432,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R Z5833 u48 48) u112 112),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2345,Z6558,Z2345,Z2345⟩,⟨(R Z3227 u94 94),Z7141,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z525 15),Z4838,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1631 u24 24),Z6026,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2598 49),Z6696,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3395,(R Z7262 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z715,(R (R Z5098 u48 48) u112 112),Z715,Z715⟩,⟨Z1871,Z6156,Z1871,Z1871⟩,⟨(R u63 Z2826 63),(R Z6835 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3637,Z7486,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3992,Z7758,(R u65 Z126 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z5689 u48 48) u106 106) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2156,(R Z6431 u44 44),Z2156,Z2156⟩,⟨Z3100,Z6999,Z3100,Z3100⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4514,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1390 u92 92),(R (R Z5863 u48 48) u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2401,Z6590,Z2401,Z2401⟩,⟨(R u127 Z3251 127),(R Z7178 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4898 u48 48) u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1736,(R Z6058 u94 94),Z1736,Z1736⟩,⟨(R Z2669 u20 20),Z6716,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3460,(R Z7289 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z738 15),Z5170,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z6186 u82 82) u92 92),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6873,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3686,Z7631,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R Z7675 u92 92),(R u65 Z20 65)⟩,⟨(R u15 Z760 15),(R (R Z5469 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2001 u40 40),(R Z6219 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2943 113),(R (R Z6906 u82 82) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u84 Z187 84),Z4120,Z7791,(R u84 Z187 84)⟩,⟨(R u88 Z1159 88),(R (R Z5743 u48 48) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2241,(R Z6492 u92 92),Z2241,Z2241⟩,⟨(R u127 Z3154 127),(R Z7052 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4672 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1495 u94 94),(R Z5964 u82 82),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2532 113),(R Z6655 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),(R (R Z7222 u44 44) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4991,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1815,Z6095,Z1815,Z1815⟩,⟨Z2724,(R Z6758 u82 82),Z2724,Z2724⟩,⟨Z3542,(R Z7390 u44 44),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R (R Z7700 u44 44) u94 94),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5604 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u104 Z2081 104) u112 112),Z6255,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u90 Z2995 90),Z6937,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u22 Z261 22),Z4180,(R Z7843 u44 44),(R u22 Z261 22)⟩,⟨(R Z1260 u26 26),(R (R Z5779 u48 48) u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2318,(R Z6528 u94 94),Z2318,Z2318⟩,⟨Z3200,(R Z7124 u94 94),Z3200,Z3200⟩⟩,⟨⟨Z486,Z4740,Z486,Z486⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6006,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6678 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3328,(R (R Z7245 u82 82) u94 94),Z3328,Z3328⟩⟩,⟨⟨Z690,(R (R Z5032 u48 48) u112 112),Z690,Z690⟩,⟨Z1854,Z6132,Z1854,Z1854⟩,⟨Z2781,(R Z6813 u44 44),Z2781,Z2781⟩,⟨Z3603,(R Z7442 u94 94),Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z88,Z3875,(R Z7730 u94 94),Z88⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5648 u48 48) u112 112),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2133 u106 106),Z6310,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3061 127),(R Z6981 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4460,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1343,(R Z5844 u106 106),Z1343,Z1343⟩,⟨Z2355,Z6563,Z2355,Z2355⟩,⟨(R u63 Z3234 63),(R Z7158 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4852 u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6031,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),Z6702,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3417,(R Z7270 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R Z721 u94 94),Z5125,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1892 u38 38),Z6162,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2841 127),Z6842,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3644,(R Z7585 u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4004,(R Z7762 u44 44),(R u65 Z130 65)⟩,⟨(R u22 Z1081 22),(R (R Z5703 u48 48) u112 112),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2203,Z6446,Z2203,Z2203⟩,⟨Z3111,Z7007,Z3111,Z3111⟩⟩,⟨⟨Z390,(R (R Z4540 u48 48) u112 112),Z390,Z390⟩,⟨Z1401,(R (R Z5870 u48 48) u112 112),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6596,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),(R Z7184 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z600,Z4903,Z600,Z600⟩,⟨Z1770,Z6064,Z1770,Z1770⟩,⟨Z2681,Z6721,Z2681,Z2681⟩,⟨Z3465,(R Z7296 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z743 79),(R Z5177 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1958 102),(R (R Z6192 u82 82) u94 94),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u88 Z2889 88),(R Z6877 u44 44),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3703,(R (R Z7640 u92 92) u94 94),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R (R Z7680 u44 44) u92 92),(R u65 Z24 65)⟩,⟨(R u15 Z766 15),(R Z5492 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2007 104),(R Z6224 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2953 113),(R (R Z6912 u44 44) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4142,Z7796,(R u1 Z201 1)⟩,⟨Z1168,Z5750,Z1168,Z1168⟩,⟨Z2288,(R Z6499 u94 94),Z2288,Z2288⟩,⟨(R u127 Z3165 127),Z7101,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4692,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u22 Z1502 22),Z5980,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2536 113),Z6660,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3299 127),(R (R Z7228 u82 82) u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z656 79),Z5000,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1822,(R Z6102 u82 82),Z1822,Z1822⟩,⟨(R u113 Z2733 113),(R Z6762 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3559,Z7422,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3847,(R (R Z7707 u44 44) u94 94),(R u1 Z41 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5610 u106 106),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2087,Z6272,Z2087,Z2087⟩,⟨(R u90 Z3006 90),Z6943,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u102 Z291 102),Z4340,Z7850,(R u102 Z291 102)⟩,⟨(R u90 Z1267 90),Z5786,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2327,Z6539,Z2327,Z2327⟩,⟨Z3208,Z7128,Z3208,Z3208⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4764 u48 48) u112 112),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6012 u44 44),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),(R Z6683 u44 44),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3357,(R Z7251 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z696,(R (R Z5043 u48 48) u112 112),Z696,Z696⟩,⟨Z1858,Z6140,Z1858,Z1858⟩,⟨(R u102 Z2791 102),(R Z6823 u92 92),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3616,Z7450,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,Z7737,(R u1 Z92 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z5655,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z2142,Z6334,Z2142,Z2142⟩,⟨Z3071,(R Z6988 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z346 79),Z4476,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1356,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1356,Z1356⟩,⟨(R (R Z2370 u38 38) u48 48),Z6571,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u63 Z3239 63),(R Z7163 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4864 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6036 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),Z6707,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3434,(R Z7281 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z727 15),Z5138,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1897,(R Z6170 u82 82),Z1897,Z1897⟩,⟨(R u127 Z2850 127),Z6847,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3661,Z7596,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4034 u48 48) u112 112),Z7766,Z159⟩,⟨(R u22 Z1085 22),(R (R Z5713 u48 48) u112 112),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z2214 u44 44),(R Z6456 u92 92),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3120 u92 92),(R Z7029 u44 44),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4574 u48 48) u112 112),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5886 u82 82),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u49 Z2514 49),Z6607,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3259 127),(R (R Z7191 u82 82) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z609,(R (R Z4917 u48 48) u112 112),Z609,Z609⟩,⟨Z1787,Z6078,Z1787,Z1787⟩,⟨(R u84 Z2688 84),Z6729,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3491,(R Z7333 u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5188 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z6198 u82 82),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u88 Z2898 88),Z6881,(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3716,(R Z7646 u92 92),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,(R Z7654 u92 92),(R u1 Z6 1)⟩,⟨(R u79 Z752 79),(R (R Z5439 u48 48) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1967 102),(R Z6210 u82 82),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6890 u94 94),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R Z167 u20 20),Z4064,Z7783,(R Z167 u20 20)⟩,⟨(R u22 Z1096 22),(R (R Z5728 u48 48) u112 112),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2224,(R (R Z6474 u44 44) u92 92),Z2224,Z2224⟩,⟨(R u63 Z3127 63),(R (R Z7041 u82 82) u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4636 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1470,Z5954,Z1470,Z1470⟩,⟨(R u113 Z2525 113),Z6619,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),(R (R Z7197 u44 44) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4962 u48 48) u112 112),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1800,(R Z6084 u44 44),Z1800,Z1800⟩,⟨Z2694,(R Z6743 u44 44),Z2694,Z2694⟩,⟨Z3500,(R Z7351 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3810,(R Z7687 u92 92),(R u65 Z29 65)⟩,⟨(R u79 Z790 79),Z5507,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z6230 u82 82),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2977,Z6917,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z226 65),Z4158,(R Z7833 u44 44),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5768 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2293 u112 112),(R (R Z6514 u44 44) u94 94),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3191,(R (R Z7113 u44 44) u92 92),Z3191,Z3191⟩⟩,⟨⟨Z472,(R (R Z4710 u48 48) u112 112),Z472,Z472⟩,⟨Z1510,Z5991,Z1510,Z1510⟩,⟨(R u49 Z2542 49),Z6667,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,(R (R Z7237 u82 82) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z669,Z5010,Z669,Z669⟩,⟨Z1847,Z6120,Z1847,Z1847⟩,⟨(R u113 Z2745 113),(R Z6781 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3587,(R Z7434 u94 94),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R Z7722 u94 94),(R u65 Z62 65)⟩,⟨(R Z941 u20 20),(R (R Z5628 u48 48) u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2107,Z6284,Z2107,Z2107⟩,⟨(R u63 Z3037 63),Z6970,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4422,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R (R u90 (R Z1335 u82 82) 90) u92 92) u94 94),(R (R Z5824 u48 48) u112 112),(R (R (R u90 (R Z1335 u82 82) 90) u92 92) u94 94),(R (R (R u90 (R Z1335 u82 82) 90) u92 92) u94 94)⟩,⟨Z2342,(R Z6552 u44 44),Z2342,Z2342⟩,⟨Z3224,Z7135,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4834 u48 48) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1628 u24 24),Z6020,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2593 u82 82),Z6691,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3392,(R Z7256 u82 82),Z3392,Z3392⟩⟩,⟨⟨Z708,(R (R Z5053 u48 48) u112 112),Z708,Z708⟩,⟨(R u104 Z1863 104),(R Z6152 u44 44),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2815 63),(R Z6829 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3632,(R Z7480 u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3903,(R Z7754 u44 44),(R u65 Z116 65)⟩,⟨Z1064,(R (R Z5668 u48 48) u112 112),Z1064,Z1064⟩,⟨Z2153,Z6412,Z2153,Z2153⟩,⟨(R Z3094 u44 44),(R Z6996 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4504,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1387,(R (R Z5853 u48 48) u112 112),Z1387,Z1387⟩,⟨Z2384,(R Z6584 u44 44),Z2384,Z2384⟩,⟨(R u127 Z3248 127),Z7172,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z579,(R Z4888 u106 106),Z579,Z579⟩,⟨(R Z1733 u38 38),Z6051,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2647,Z6713,Z2647,Z2647⟩,⟨Z3455,(R (R Z7286 u44 44) u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5153 u48 48) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1906 102),(R Z6176 u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2881 u24 24),(R Z6858 u44 44),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3670,(R Z7624 u44 44),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3742,(R (R Z7662 u44 44) u92 92),(R u1 Z15 1)⟩,⟨(R u79 Z757 79),(R (R Z5460 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1977,(R (R Z6215 u44 44) u82 82),Z1977,Z1977⟩,⟨(R u49 Z2930 49),(R Z6901 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4108 u48 48) u112 112),(R Z7788 u44 44),(R u84 Z183 84)⟩,⟨(R Z1154 u24 24),(R Z5736 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2237,(R Z6483 u92 92),Z2237,Z2237⟩,⟨(R u127 Z3151 127),(R (R Z7048 u44 44) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4657 u48 48) u106 106) u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1492,Z5960,Z1492,Z1492⟩,⟨(R u113 Z2529 113),Z6627,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3271 63),(R Z7201 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4987 u48 48) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1812,Z6091,Z1812,Z1812⟩,⟨(R u49 Z2712 49),(R (R Z6753 u82 82) u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3536,(R Z7383 u44 44),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,(R Z7694 u94 94),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5597,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6244,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R Z2990 u26 26),(R Z6934 u92 92),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4174 u48 48) u112 112),Z7839,(R u65 Z239 65)⟩,⟨Z1235,(R Z5772 u106 106),Z1235,Z1235⟩,⟨Z2302,(R Z6524 u94 94),Z2302,Z2302⟩,⟨Z3197,(R Z7119 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R Z483 u26 26),Z4728,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u22 Z1520 22),Z5996,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2546 49),Z6672,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,(R (R Z7242 u82 82) u94 94),Z3325,Z3325⟩⟩,⟨⟨Z686,Z5018,Z686,Z686⟩,⟨(R u104 Z1851 104),(R Z6128 u94 94),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u22 Z2768 22),(R Z6788 u44 44),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3595,(R (R Z7439 u44 44) u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R (R Z7726 u44 44) u94 94),(R u65 Z68 65)⟩,⟨(R u84 Z951 84),(R Z5637 u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2122,Z6291,Z2122,Z2122⟩,⟨(R u127 Z3051 127),(R (R Z6977 u44 44) u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4452,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R Z5834 u48 48) u112 112),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨Z2347,Z6559,Z2347,Z2347⟩,⟨(R Z3228 u94 94),Z7142,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4845 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u88 Z1652 88),Z6027,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2607 49),Z6698,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3397,(R Z7263 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R Z718 u94 94),Z5116,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1885,Z6158,Z1885,Z1885⟩,⟨(R u127 Z2834 127),(R Z6836 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3639,Z7488,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3998,(R Z7759 u44 44),(R u65 Z127 65)⟩,⟨(R Z1072 u86 86),(R Z5691 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2159 u44 44),(R Z6432 u44 44),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3105,Z7000,Z3105,Z3105⟩⟩,⟨⟨(R u88 Z382 88),Z4522,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1392 u92 92),(R (R Z5864 u48 48) u112 112),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6591,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3252 127),(R Z7179 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4899 u48 48) u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1737 u38 38),(R Z6059 u94 94),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2670 u20 20),Z6718,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3462,(R Z7290 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z739 15),(R Z5173 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z6188 u82 82) u92 92),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6874 u44 44),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3688,Z7632,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R Z7677 u92 92),(R u65 Z21 65)⟩,⟨(R u15 Z761 15),Z5471,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2002 u40 40),(R Z6220 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2946 113),(R Z6907 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z189,Z4132,Z7793,Z189⟩,⟨(R u88 Z1161 88),(R (R Z5747 u48 48) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2276,(R Z6494 u94 94),Z2276,Z2276⟩,⟨(R u127 Z3162 127),(R Z7070 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4676,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1496 u94 94),Z5967,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2533 113),(R Z6656 u44 44),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3294 127),(R Z7224 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4995 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1817,Z6098,Z1817,Z1817⟩,⟨(R u113 Z2727 113),(R (R Z6759 u44 44) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3543,(R Z7412 u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,(R Z7701 u94 94),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5605,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2083,Z6256,Z2083,Z2083⟩,⟨(R u90 Z2998 90),Z6940,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z269 u38 38),Z4186,(R Z7845 u44 44),(R Z269 u38 38)⟩,⟨(R u90 Z1262 90),(R (R Z5783 u48 48) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2319,(R Z6531 u94 94),Z2319,Z2319⟩,⟨Z3201,(R Z7125 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u90 Z488 90),(R Z4744 u106 106),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6007,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),(R Z6679 u44 44),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3351,(R (R Z7246 u82 82) u94 94),Z3351,Z3351⟩⟩,⟨⟨Z691,Z5034,Z691,Z691⟩,⟨(R u104 Z1855 104),Z6135,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u102 Z2782 102),Z6817,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3613,Z7444,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R Z7732 u94 94),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5649 u48 48) u112 112),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2134 u106 106),Z6311,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3062 127),(R Z6982 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4466,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1344,(R Z5845 u106 106),Z1344,Z1344⟩,⟨Z2358,Z6564,Z2358,Z2358⟩,⟨(R u63 Z3235 63),Z7159,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4855 u48 48) u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6032,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),Z6703,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3418,(R (R Z7278 u44 44) u82 82),Z3418,Z3418⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z5134 u48 48) u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1893 u38 38),Z6163,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2846 127),(R Z6843 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3645,(R Z7586 u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z139,Z4006,Z7763,Z139⟩,⟨(R u22 Z1082 22),(R (R Z5704 u48 48) u112 112),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2204,Z6448,Z2204,Z2204⟩,⟨Z3114,(R Z7022 u44 44),Z3114,Z3114⟩⟩,⟨⟨(R u88 Z391 88),Z4542,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1404,(R (R Z5871 u48 48) u112 112),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6598,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7186 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z602,Z4908,Z602,Z602⟩,⟨Z1782,Z6067,Z1782,Z1782⟩,⟨(R u84 Z2682 84),Z6722,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3467,Z7297,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5179 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1959 102),(R Z6194 u82 82),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u88 Z2892 88),Z6878,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3704,(R (R Z7641 u92 92) u94 94),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R (R Z7681 u44 44) u92 92),(R u65 Z25 65)⟩,⟨(R u79 Z785 79),(R (R Z5495 u48 48) u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2009 104),(R Z6225 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2955 113),(R Z6913 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4144,Z7804,(R u1 Z206 1)⟩,⟨Z1181,Z5752,Z1181,Z1181⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6503 u94 94),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3166 127),Z7106,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4694 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1503,(R Z5982 u92 92),Z1503,Z1503⟩,⟨(R u113 Z2537 113),Z6662,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R Z3316 u112 112),(R (R Z7229 u82 82) u92 92),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z657 79),Z5002,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1828,(R Z6103 u82 82),Z1828,Z1828⟩,⟨(R u113 Z2738 113),(R Z6763 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3572,(R (R Z7423 u92 92) u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3848,(R Z7710 u94 94),(R u1 Z42 1)⟩,⟨Z917,(R (R Z5613 u48 48) u112 112),Z917,Z917⟩,⟨Z2095,(R Z6275 u44 44),Z2095,Z2095⟩,⟨(R u90 Z3009 90),Z6944,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4354 u48 48) u112 112),Z7851,(R Z294 u86 86)⟩,⟨(R u90 Z1268 90),(R Z5818 u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2328,Z6540,Z2328,Z2328⟩,⟨Z3209,Z7131,Z3209,Z3209⟩⟩,⟨⟨(R u90 Z499 90),Z4766,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6015,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2570 113),(R Z6684 u44 44),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3359,(R (R Z7252 u44 44) u82 82),Z3359,Z3359⟩⟩,⟨⟨Z697,(R (R Z5047 u48 48) u112 112),Z697,Z697⟩,⟨Z1859,Z6146,Z1859,Z1859⟩,⟨(R u102 Z2793 102),(R (R Z6824 u44 44) u92 92),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3617,Z7451,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,Z7739,(R u1 Z100 1)⟩,⟨Z1023,(R (R Z5659 u48 48) u112 112),Z1023,Z1023⟩,⟨Z2143,Z6338,Z2143,Z2143⟩,⟨Z3073,(R Z6989 u94 94),Z3073,Z3073⟩⟩,⟨⟨Z349,(R Z4486 u106 106),Z349,Z349⟩,⟨Z1364,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1364,Z1364⟩,⟨(R (R Z2372 u38 38) u48 48),Z6572,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u63 Z3241 63),(R Z7165 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4879 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6039,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),Z6708,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3437,(R Z7282 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z728 15),(R Z5141 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1899 102),(R Z6171 u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2852 127),(R Z6851 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3663,(R Z7600 u44 44),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4036 u48 48) u112 112),Z7767,(R Z162 u20 20)⟩,⟨(R u22 Z1086 22),Z5714,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2217,(R Z6458 u92 92),Z2217,Z2217⟩,⟨(R Z3121 u92 92),(R Z7030 u44 44),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4576 u48 48) u112 112),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5918,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2515 49),Z6608,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3260 127),(R Z7192 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z612 u92 92),Z4919,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1788,Z6079,Z1788,Z1788⟩,⟨(R u84 Z2689 84),(R Z6731 u82 82),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3493,(R (R Z7338 u44 44) u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5189 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6199 u82 82),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u88 Z2900 88),Z6882,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3718,(R (R Z7647 u44 44) u92 92),Z3718,Z3718⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32593 ok32593)
