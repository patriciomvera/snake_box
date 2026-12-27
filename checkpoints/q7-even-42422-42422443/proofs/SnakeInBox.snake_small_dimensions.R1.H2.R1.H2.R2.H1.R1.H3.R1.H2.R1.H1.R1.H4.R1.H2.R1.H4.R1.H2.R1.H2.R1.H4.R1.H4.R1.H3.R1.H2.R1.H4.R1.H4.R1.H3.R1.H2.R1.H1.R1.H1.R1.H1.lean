import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s25797 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 57349) (lf 57349)) (node (lf 1564833) (lf 1008905282778824728) (lf 1564833) (lf 1564833)) (node (lf 8634058124478159274122) (lf 136353267253326) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662517) (lf 76971720081420) (lf 16443662517) (lf 16443662517))) (node (node (lf 110511187370117) (lf 138551552344080) (lf 110511187370117) (lf 110511187370117)) (node (lf 1548459) (lf 109961632284700) (lf 1548459) (lf 1548459)) (node (lf 16376283284) (lf 1098959680724262932) (lf 16376283284) (lf 16376283284)) (node (lf 16846119099) (lf 945847186716393510) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013707411) (lf 963877535123947578) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 123158725558368) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843877) (lf 134153237332036) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 8707755016679445807160) (lf 3293443) (lf 3293443))) (node (node (lf 84122774184073) (lf 837755296490422288) (lf 84122774184073) (lf 84122774184073)) (node (lf 11806492703664705568800) (lf 963883575726948416) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712016101) (lf 801715506368626696) (lf 16712016101) (lf 16712016101)) (node (lf 3473719) (lf 8707773038774536716358) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 2214797329) (lf 10201071640) (lf 2214797329) (lf 2214797329)) (node (lf 43435743043599) (lf 127558314950719) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986667575) (lf 8707809035685718540300) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476885643) (lf 1008895936929988632) (lf 11476885643) (lf 11476885643)) (node (lf 1378133375436873746) (lf 1116978477548535836) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 1108007568553853078) (lf 1044957720505810986) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249050869) (lf 846770192997908522) (lf 17249050869) (lf 17249050869))) (node (node (lf 86321931657363) (lf 138551888470140) (lf 86321931657363) (lf 86321931657363)) (node (lf 16711622839) (lf 837769591349788726) (lf 16711622839) (lf 16711622839)) (node (lf 1892515) (lf 122609103208522) (lf 1892515) (lf 1892515)) (node (lf 3408145) (lf 945859281344299068) (lf 3408145) (lf 3408145))) (node (node (lf 6107389979) (lf 102258876825616) (lf 6107389979) (lf 6107389979)) (node (lf 47834057990151) (lf 1638476) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943787) (lf 1098953083654275080) (lf 16040943787) (lf 16040943787)) (lf 3547567))) (node (node (node (lf 565253) (lf 3391869) (lf 565253) (lf 565253)) (node (lf 19596607492) (lf 7896134288639582126104) (lf 19596607492) (lf 19596607492)) (node (lf 1712209) (lf 666609717040283660) (lf 1712209) (lf 1712209)) (node (lf 70926621024345) (lf 846758098370002964) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1171471) (lf 1116999920441557020) (lf 1171471) (lf 1171471)) (node (lf 8929061901273685835922) (lf 1474606) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825607806998102042) (lf 909828286174543928) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105595) (lf 909824986230325298) (lf 2105595) (lf 2105595))) (node (node (lf 1237015) (lf 1117005970372755534) (lf 1237015) (lf 1237015)) (node (lf 7010609527555859234970) (lf 136351656640566) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 958565) (lf 1098993765584617535) (lf 958565) (lf 958565)) (node (lf 3408159) (lf 1062952873400926268) (lf 3408159) (lf 3408159))) (node (node (lf 33537050976269) (lf 136347495530512) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489772093634) (lf 16913072252) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449731119) (lf 747674508521160716) (lf 7449731119) (lf 7449731119)) (lf 3342667))) (node (node (node (lf 11208351879) (lf 12080930832) (lf 11208351879) (lf 11208351879)) (node (lf 15637733513) (lf 10469359644) (lf 15637733513) (lf 15637733513)) (node (lf 50033618214931) (lf 828743701672427540) (lf 50033618214931) (lf 50033618214931)) (node (lf 1121531563521933496) (lf 8707800032884510294036) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 82209907356971112272592904) (lf 117660831875158) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1499191) (lf 1135007173736103990) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 114354578554943) (lf 794719) (lf 794719)) (node (lf 8658067577) (lf 846777889579302968) (lf 8658067577) (lf 8658067577))) (node (node (lf 7896026202252887867526) (lf 1117015863829921888) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685107357) (lf 9150566947541339553850) (lf 12685107357) (lf 12685107357)) (node (lf 15638257831) (lf 6789032397843495747592) (lf 15638257831) (lf 15638257831)) (node (lf 3162411) (lf 1098989367538040900) (lf 3162411) (lf 3162411))) (node (node (lf 103914386137229) (lf 810733705034432536) (lf 103914386137229) (lf 103914386137229)) (node (lf 58829174317131) (lf 1117015860944044108) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577880243) (lf 8560117989505461846028) (lf 16577880243) (lf 16577880243)) (lf 3490135)))) (node (node (node (node (lf 155655) (lf 3195235) (lf 155655) (lf 155655)) (node (lf 1564827) (lf 819738700165857304) (lf 1564827) (lf 1564827)) (node (lf 59928551710789) (lf 9298140915524447191126) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905641205941) (lf 7453376395475658784780) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1138699) (lf 107214464548888) (lf 1138699) (lf 1138699)) (node (lf 1941693) (lf 10469507100) (lf 1941693) (lf 1941693)) (node (lf 48934106587159) (lf 122606687125542) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727732084797) (lf 1098969576328691750) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12013756563) (lf 13087752250) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558553) (lf 1474636) (lf 35737953558553) (lf 35737953558553)) (node (lf 942183) (lf 945864779774967878) (lf 942183) (lf 942183)) (node (lf 3408135) (lf 936849883469054008) (lf 3408135) (lf 3408135))) (node (node (lf 101715631349897) (lf 1134992876326060048) (lf 101715631349897) (lf 101715631349897)) (node (lf 614467) (lf 1008923970718318656) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 828737102790721544) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 8707800062571324244042) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3277173) (lf 1597587) (lf 1597587)) (node (lf 6509830161) (lf 963880281621315608) (lf 6509830161) (lf 6509830161)) (node (lf 114912858300615) (lf 74773166587912) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712130743) (lf 8707908114877520871436) (lf 16712130743) (lf 16712130743))) (node (node (lf 1155085) (lf 1116982327987077144) (lf 1155085) (lf 1155085)) (node (lf 102816619602099) (lf 113260167282716) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526426882073) (lf 97862910771250) (lf 66526426882073) (lf 66526426882073)) (node (lf 139104664527037) (lf 945849385739649066) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10537312403) (lf 123156241842252) (lf 10537312403) (lf 10537312403)) (node (lf 136901614280857) (lf 100060658925622) (lf 136901614280857) (lf 136901614280857)) (node (lf 1990851) (lf 1098989367538212938) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 1098981670956597308) (lf 3178773) (lf 3178773))) (node (node (lf 12550627475) (lf 524304) (lf 12550627475) (lf 12550627475)) (node (lf 12027664488512300269574) (lf 13826064462) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9224444023324234301610) (lf 8707800026287440527368) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260741))) (node (node (node (lf 81373256810629) (lf 3359103) (lf 81373256810629) (lf 81373256810629)) (node (lf 56628003266567) (lf 9150512885654113337368) (lf 56628003266567) (lf 56628003266567)) (node (lf 53331750395921) (lf 122604942295052) (lf 53331750395921) (lf 53331750395921)) (node (lf 113643749955258445950812216) (lf 846758099712180244) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5301723147) (lf 119859854393390) (lf 5301723147) (lf 5301723147)) (node (lf 103915996995733) (lf 524334) (lf 103915996995733) (lf 103915996995733)) (node (lf 14698504347) (lf 1098979471933562936) (lf 14698504347) (lf 14698504347)) (node (lf 2105535) (lf 1044932977064706098) (lf 2105535) (lf 2105535))) (node (node (lf 3691175955) (lf 1008923977362178134) (lf 3691175955) (lf 3691175955)) (node (lf 9224227823600260169882) (lf 1008908577555349562) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443613413) (lf 127558314950744) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 909835981346619460) (lf 3522847) (lf 3522847))) (node (node (lf 10478020867438799962124) (lf 1008919572671741968) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8486466157489704943750) (lf 1008919572671742028) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990771) (lf 9002758782482003574796) (lf 1990771) (lf 1990771)) (lf 3490127))) (node (node (node (lf 13356032135) (lf 113260637044752) (lf 13356032135) (lf 13356032135)) (node (lf 15637880969) (lf 98966516105244) (lf 15637880969) (lf 15637880969)) (node (lf 12470512451469747699730) (lf 891794096455729172) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389615731) (lf 6936777503711955402790) (lf 8389615731) (lf 8389615731))) (node (node (lf 10035389081661512712200) (lf 1474627) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 65424767508519) (lf 1135009372759359546) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843423) (lf 115461539381316) (lf 1843423) (lf 1843423)) (node (lf 8658034753) (lf 846777890921480248) (lf 8658034753) (lf 8658034753))) (node (node (lf 48929945346069) (lf 16912769148) (lf 48929945346069) (lf 48929945346069)) (node (lf 1135011022429913244) (lf 9298276008120105762874) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16577781927) (lf 630578720528236552) (lf 16577781927) (lf 16577781927)) (node (lf 3326251) (lf 1062963868517138500) (lf 3326251) (lf 3326251))) (node (node (lf 6936696433977169445004) (lf 900805697581842456) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 99739700883462732043010058) (lf 1135043453861691468) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224480056519836713138) (lf 7305757406889440149516) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3293529)))) (node (node (node (node (lf 1106053) (lf 3228009) (lf 1106053) (lf 1106053)) (node (lf 1826967) (lf 837753097870065688) (lf 1826967) (lf 1826967)) (node (lf 44535388872717) (lf 123159932829786) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980549813) (lf 7748542315054057996300) (lf 16980549813) (lf 16980549813))) (node (node (lf 2885902347) (lf 107212584779800) (lf 2885902347) (lf 2885902347)) (node (lf 25841409253391) (lf 963880281889751068) (lf 25841409253391) (lf 25841409253391)) (node (lf 103366625961301253300994070) (lf 1044957720237375526) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 14020102025499227619436) (lf 1062940778773020710) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1220629) (lf 1597504) (lf 1220629) (lf 1220629)) (node (lf 1405158271937331224) (lf 1008923976355545174) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1892581) (lf 1044943972181205062) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 945857082723811384) (lf 3326217) (lf 3326217))) (node (node (lf 828746454143238280) (lf 13422149648) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1728707) (lf 1117015860944044096) (lf 1728707) (lf 1728707)) (node (lf 8255266891) (lf 846751501300236296) (lf 8255266891) (lf 8255266891)) (node (lf 3178813) (lf 1044949469739286608) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 1409359877) (lf 1409359877)) (node (lf 15100813465) (lf 1135017067461705752) (lf 15100813465) (lf 15100813465)) (node (lf 114912858267791) (lf 1004413776705437704) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577781943) (lf 8707610881700160389140) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887580933094851559428) (lf 107214464581660) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133603213615283) (lf 8265123215508996046876) (lf 133603213615283) (lf 133603213615283)) (node (lf 12691900407449987498008) (lf 1062972119552196658) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1056887) (lf 6936804531906789441586) (lf 1056887) (lf 1056887))) (node (node (lf 10537345173) (lf 136352529055820) (lf 10537345173) (lf 10537345173)) (node (lf 33539064487979) (lf 12214337590) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 122609505861712) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 7674755365147364638780) (lf 3326229) (lf 3326229))) (node (node (lf 14698373275) (lf 119860189937680) (lf 14698373275) (lf 14698373275)) (node (lf 118211393167559) (lf 1117010368754810966) (lf 118211393167559) (lf 118211393167559)) (node (lf 1639378441399517260) (lf 6789068428839538032652) (lf 1639378441399517260) (lf 1639378441399517260)) (lf 3211591))) (node (node (node (lf 2617368583) (lf 3506559) (lf 2617368583) (lf 2617368583)) (node (lf 15503646887) (lf 8265123213309972791320) (lf 15503646887) (lf 15503646887)) (node (lf 123159329751240) (lf 1044912086343999500) (lf 123159329751240) (lf 123159329751240)) (node (lf 136905775554793) (lf 945837291111743508) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13892706443) (lf 1597486) (lf 13892706443) (lf 13892706443)) (node (lf 134702859493557) (lf 14630469678) (lf 134702859493557) (lf 134702859493557)) (node (lf 15101288605) (lf 891816085010505788) (lf 15101288605) (lf 15101288605)) (node (lf 2056383) (lf 8560181060790966075442) (lf 2056383) (lf 2056383))) (node (node (lf 10268893319) (lf 1117010368419266646) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860061) (lf 1008916280176803898) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 1062977062656868447) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 1044943972181000260) (lf 3260709) (lf 3260709))) (node (node (lf 103914386186389) (lf 1008923970718318608) (lf 103914386186389) (lf 103914386186389)) (node (lf 128107132035209) (lf 1008923970718318668) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986896947) (lf 7305712370893166362636) (lf 7986896947) (lf 7986896947)) (lf 3342673))) (node (node (node (lf 9739988966106397196292) (lf 119859854393360) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831894059) (lf 6863008536317934354460) (lf 58827831894059) (lf 58827831894059)) (node (lf 14430134419) (lf 936830092729516052) (lf 14430134419) (lf 14430134419)) (node (lf 8255135803) (lf 828753595465138214) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570207763) (lf 837769597188259894) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 119858847760448) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843297) (lf 6376063044) (lf 1843297) (lf 1843297)) (node (lf 141304157634784) (lf 891813885987291192) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 31337759285257) (lf 98966247243792) (lf 31337759285257) (lf 31337759285257)) (node (lf 516151) (lf 123158724870208) (lf 516151) (lf 516151)) (node (lf 1621361843598311524) (lf 7674512142180183867400) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3162419) (lf 1062964968028782660) (lf 3162419) (lf 3162419))) (node (node (lf 221207) (lf 9150287705672744402968) (lf 221207) (lf 221207)) (node (lf 129207314800843) (lf 9150548944137946316878) (lf 129207314800843) (lf 129207314800843)) (node (lf 13724936103172250681444) (lf 846753701665669132) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3473755)))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (node (lf 2214830105) (lf 83567984508952) (lf 2214830105) (lf 2214830105)) (node (lf 44535523139655) (lf 136354475212896) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147495) (lf 936825694213242892) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476770955) (lf 927848735823216664) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 1117002669220626460) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804116066455) (lf 105014769516586) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599029) (lf 828755794488393770) (lf 16980599029) (lf 16980599029))) (node (node (lf 1243008891927830546) (lf 123158725681248) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 1405189058732695576) (lf 15033860192) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1876131) (lf 1098987168514957382) (lf 1876131) (lf 1876131)) (node (lf 3260685) (lf 9003074058645175894072) (lf 3260685) (lf 3260685))) (node (node (lf 3959660571) (lf 12080119824) (lf 3959660571) (lf 3959660571)) (node (lf 1459221259480481796) (lf 1135043453861691456) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846266603) (lf 945830694041976840) (lf 16846266603) (lf 16846266603)) (node (lf 3408193) (lf 9003074071839315427408) (lf 3408193) (lf 3408193)))) (node (node (node (lf 106501) (lf 3539321) (lf 106501) (lf 106501)) (node (lf 1466531) (lf 1008889885857775640) (lf 1466531) (lf 1466531)) (node (lf 8191291231262545068174) (lf 1044909887320743944) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 70926621122665) (lf 6936804515414115024916) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 9887797112474236461060) (lf 963877533110681628) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 6863008549520194945170) (lf 136349911810076) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12765696389844703002698) (lf 105015709040696) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1007711) (lf 9002839868166017318962) (lf 1007711) (lf 1007711))) (node (node (lf 10537312389) (lf 1008919577168183374) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550665754) (lf 1116992771199696950) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852630117) (lf 1044950569250971730) (lf 7852630117) (lf 7852630117)) (node (lf 3473693) (lf 9002920938456868274236) (lf 3473693) (lf 3473693))) (node (node (lf 33537051025429) (lf 138551887888400) (lf 33537051025429) (lf 33537051025429)) (node (lf 118210990497927) (lf 1135026966287581274) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980484325) (lf 666609716570521612) (lf 16980484325) (lf 16980484325)) (lf 3342663))) (node (node (node (lf 9597689991) (lf 89620398407696) (lf 9597689991) (lf 9597689991)) (node (lf 1368201) (lf 9150593950447406153752) (lf 1368201) (lf 1368201)) (node (lf 123159329751240) (lf 747678908379611156) (lf 123159329751240) (lf 123159329751240)) (node (lf 136905641238713) (lf 1098959680724041748) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 44531361898509) (lf 102266662314042) (lf 44531361898509) (lf 44531361898509)) (node (lf 1098981675520925874) (lf 100067638247478) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1843357) (lf 122608834625604) (lf 1843357) (lf 1843357)) (node (lf 1958111) (lf 1062947375842787378) (lf 1958111) (lf 1958111))) (node (node (lf 14429642899) (lf 1117012567442522202) (lf 14429642899) (lf 14429642899)) (node (lf 1423205656064114716) (lf 12482871354) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 6912794663) (lf 1099008059235991647) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 945866977925742660) (lf 3211559) (lf 3211559))) (node (node (lf 88521223348365) (lf 15033171984) (lf 88521223348365) (lf 88521223348365)) (node (lf 1044949476249747592) (lf 1008926169741606988) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16846332147) (lf 828739301813977100) (lf 16846332147) (lf 16846332147)) (lf 3277139))) (node (node (node (lf 10268778631) (lf 548880) (lf 10268778631) (lf 10268778631)) (node (lf 12550758539) (lf 900822190524940316) (lf 12550758539) (lf 12550758539)) (node (lf 2007251) (lf 1044916484390510612) (lf 2007251) (lf 2007251)) (node (lf 16846315739) (lf 846767995316830246) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570453523) (lf 1116999922186387510) (lf 5570453523) (lf 5570453523)) (node (lf 135801968418983) (lf 138550545711168) (lf 135801968418983) (lf 135801968418983)) (node (lf 106390194929471083827036192) (lf 127558314950724) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3219847) (lf 101160975892536) (lf 3219847) (lf 3219847))) (node (node (lf 48930482233353) (lf 1008889885857349648) (lf 48930482233353) (lf 48930482233353)) (node (lf 70922862567481) (lf 123151745384512) (lf 70922862567481) (lf 70922862567481)) (node (lf 197920146923622) (lf 765686708007419912) (lf 197920146923622) (lf 197920146923622)) (node (lf 3309875) (lf 134148203937860) (lf 3309875) (lf 3309875))) (node (node (lf 86441664369572614215221262) (lf 98966247571480) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173398212802) (lf 9298140911126400680014) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1675407239156768868) (lf 891789696731480076) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 3375457))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 90117) (lf 90117)) (node (lf 1826977) (lf 12080840728) (lf 1826977) (lf 1826977)) (node (lf 44535388921925) (lf 138552290541646) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980582645) (lf 1044912086343778316) (lf 16980582645) (lf 16980582645))) (node (node (lf 13490004101) (lf 734172511369134104) (lf 13490004101) (lf 13490004101)) (node (lf 1400973) (lf 85767007764508) (lf 1400973) (lf 1400973)) (node (lf 1761367) (lf 1099000914557960212) (lf 1761367) (lf 1761367)) (node (lf 9298289549712696230074) (lf 91265371242534) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161191059) (lf 981891933633462330) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 1638580) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876645) (lf 134148203995204) (lf 876645) (lf 876645)) (node (lf 3318163) (lf 7674755362948341383224) (lf 3318163) (lf 3318163))) (node (node (lf 101715094462601) (lf 85766202163216) (lf 101715094462601) (lf 101715094462601)) (node (lf 1597507) (lf 981897974504865856) (lf 1597507) (lf 1597507)) (node (lf 15638241481) (lf 8707664918298619166728) (lf 15638241481) (lf 15638241481)) (node (lf 3506487) (lf 1062958370959065158) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 4362346521) (lf 1116976278525181976) (lf 4362346521) (lf 4362346521)) (node (lf 100949364644900102929465414) (lf 666607518017028104) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16712130803) (lf 1044912086343942156) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624369291) (lf 1008913529116033048) (lf 13624369291) (lf 13624369291)) (node (lf 1378164162030911539) (lf 7896134290838605381660) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 9076798001593970114710) (lf 1062972119015325738) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719037) (lf 891806189405896746) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 99516071190675) (lf 113262784528460) (lf 99516071190675) (lf 99516071190675)) (node (lf 136901614297241) (lf 9150422830154240180278) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990891) (lf 1044946171204460618) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 103359999148092) (lf 3457297) (lf 3457297))) (node (node (lf 10537361555) (lf 109963645501456) (lf 10537361555) (lf 10537361555)) (node (lf 56630151012359) (lf 136352864600140) (lf 56630151012359) (lf 56630151012359)) (node (lf 16846250187) (lf 891787498916200456) (lf 16846250187) (lf 16846250187)) (lf 3178821))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 19596607492) (lf 8043708241229526974488) (lf 19596607492) (lf 19596607492)) (node (lf 53331750412365) (lf 1004384090159480844) (lf 53331750412365) (lf 53331750412365)) (node (lf 66527500640313) (lf 7305757411287486660628) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3154255887) (lf 13087703086) (lf 3154255887) (lf 3154255887)) (node (lf 103916265447603) (lf 12214255662) (lf 103916265447603) (lf 103916265447603)) (node (lf 14698569931) (lf 1004413779926663224) (lf 14698569931) (lf 14698569931)) (node (lf 2105591) (lf 936846584397201458) (lf 2105591) (lf 2105591))) (node (node (lf 1677910023) (lf 1135020368882270286) (lf 1677910023) (lf 1677910023)) (node (lf 9224227824150620029098) (lf 109963645550650) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 827461) (lf 1098993770618060882) (lf 827461) (lf 827461)) (node (lf 3440927) (lf 1098981670956761148) (lf 3440927) (lf 3440927))) (node (node (lf 85835946946058649289785356) (lf 138546787221520) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 7896134315035445444742) (lf 1135043458961997944) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943823) (lf 7674593209172499939340) (lf 16040943823) (lf 16040943823)) (lf 3359055))) (node (node (node (lf 13355835527) (lf 13087703056) (lf 13355835527) (lf 13355835527)) (node (lf 1515657) (lf 837768497206870044) (lf 1515657) (lf 1515657)) (node (lf 63227757748243) (lf 105013293121556) (lf 63227757748243) (lf 63227757748243)) (node (lf 1153058410315186360) (lf 1062930883168370708) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10035389073414974177288) (lf 119859855130714) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339772796967) (lf 102266661503034) (lf 31339772796967) (lf 31339772796967)) (node (lf 778331) (lf 114355585286212) (lf 778331) (lf 778331)) (node (lf 8658067553) (lf 7453331383668640809016) (lf 8658067553) (lf 8658067553))) (node (node (lf 1253401) (lf 1117015865977405536) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 9298167921729048674362) (lf 16980091067) (lf 16980091067)) (node (lf 16040911047) (lf 630578719186059272) (lf 16040911047) (lf 16040911047)) (node (lf 3244331) (lf 945870276460675140) (lf 3244331) (lf 3244331))) (node (node (lf 10537312397) (lf 6715317487938654404632) (lf 10537312397) (lf 10537312397)) (node (lf 58829979639883) (lf 1135030259721961548) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846315731) (lf 8707691942095406694412) (lf 16846315731) (lf 16846315731)) (lf 3178841)))) (node (node (node (node (lf 155659) (lf 3342691) (lf 155659) (lf 155659)) (node (lf 1826971) (lf 8043600154838469885976) (lf 1826971) (lf 1826971)) (node (lf 42336231399437) (lf 123159664394326) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712114357) (lf 8560181039900245147660) (lf 16712114357) (lf 16712114357))) (node (node (lf 1812045835) (lf 819744752580083736) (lf 1812045835) (lf 1812045835)) (node (lf 1941645) (lf 1116978477548437532) (lf 1941645) (lf 1941645)) (node (lf 65426915254343) (lf 1004418176765280294) (lf 65426915254343) (lf 65426915254343)) (node (lf 70926889558125) (lf 891803991590617126) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14161240211) (lf 1116994973108994106) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023607) (lf 138550545711180) (lf 66524816023607) (lf 66524816023607)) (node (lf 942187) (lf 1004418178912763974) (lf 942187) (lf 942187)) (node (lf 3211529) (lf 8560226100085774745656) (lf 3211529) (lf 3211529))) (node (node (lf 6789122479188201341064) (lf 100059182383120) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 680003) (lf 1117010363385823296) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 7453313342881852227592) (lf 7315742795) (lf 7315742795)) (node (lf 3391803) (lf 8707809069770579001418) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3309941) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6510092321) (lf 1008916277895102488) (lf 6510092321) (lf 6510092321)) (node (lf 131405666967755) (lf 122604673859592) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880279) (lf 9003056020057410568204) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944059559947) (lf 1116999920173121560) (lf 15944059559947) (lf 15944059559947)) (node (lf 100617462112403) (lf 8043744272225569259548) (lf 100617462112403) (lf 100617462112403)) (node (lf 66526963769369) (lf 122607492431922) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980549821) (lf 93464394498090) (lf 16980549821) (lf 16980549821))) (node (node (lf 12147925139) (lf 123158389325900) (lf 12147925139) (lf 12147925139)) (node (lf 16711622809) (lf 963870381587300406) (lf 16711622809) (lf 16711622809)) (node (lf 1990819) (lf 1099000918181838922) (lf 1990819) (lf 1990819)) (node (lf 3227925) (lf 7453376421863937851452) (lf 3227925) (lf 3227925))) (node (node (lf 14698111123) (lf 136347495432208) (lf 14698111123) (lf 14698111123)) (node (lf 12027736546106338197510) (lf 1117005970708299854) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941613) (lf 945830694444744712) (lf 1941613) (lf 1941613)) (lf 3293509))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 1324114368627269638) (lf 9298086838244058185752) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1513262256791076940) (lf 945832893937762316) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 113643491687329514818043960) (lf 891794094777991188) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3154239495) (lf 123158389325870) (lf 3154239495) (lf 3154239495)) (node (lf 134702859460787) (lf 622638) (lf 134702859460787) (lf 134702859460787)) (node (lf 16846119067) (lf 105015977476156) (lf 16846119067) (lf 16846119067)) (node (lf 2056439) (lf 1062947375842623538) (lf 2056439) (lf 2056439))) (node (node (lf 5838659591) (lf 14362632278) (lf 5838659591) (lf 5838659591)) (node (lf 1548349) (lf 12482773050) (lf 1548349) (lf 1548349)) (node (lf 134156258181349) (lf 129749620555839) (lf 134156258181349) (lf 134156258181349)) (node (lf 3178789) (lf 936857579513495620) (lf 3178789) (lf 3178789))) (node (node (lf 10478020865789331144716) (lf 13825064976) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 128107132035271) (lf 13825065036) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852679251) (lf 765688907030675468) (lf 7852679251) (lf 7852679251)) (lf 3539279))) (node (node (node (lf 7305658333200028598407) (lf 113262784528400) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127555698213000) (lf 981883685282988060) (lf 127555698213000) (lf 127555698213000)) (node (lf 12470512453668770955282) (lf 1004411578487455764) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8389615723) (lf 801731997700866086) (lf 8389615723) (lf 8389615723))) (node (node (lf 1204243) (lf 1597620) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 13423247424) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827035) (lf 115455096930372) (lf 1827035) (lf 1827035)) (node (lf 8657838145) (lf 8560136028093227171896) (lf 8657838145) (lf 8657838145))) (node (node (lf 31337759301641) (lf 16913031292) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564735) (lf 13422395456) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 8707493781512778776584) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 1098992666072973380) (lf 3359023) (lf 3359023))) (node (node (lf 270363) (lf 7895909108658213191704) (lf 270363) (lf 270363)) (node (lf 99740291179273090748661770) (lf 8043744299713359953998) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007157) (lf 7453331359479384997900) (lf 2007157) (lf 2007157)) (lf 3342681)))) (node (node (node (node (lf 1138821) (lf 3260777) (lf 1138821) (lf 1138821)) (node (lf 1564815) (lf 900822190256504856) (lf 1564815) (lf 1564815)) (node (lf 59928820162573) (lf 9150593986731289870426) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443547829) (lf 909804096448970764) (lf 16443547829) (lf 16443547829))) (node (node (lf 5033517067) (lf 109964250251288) (lf 5033517067) (lf 5033517067)) (node (lf 61026049810471) (lf 981894680399265820) (lf 61026049810471) (lf 61026049810471)) (node (lf 103367511432038939215052822) (lf 1062940778773078054) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020102025499227619388) (lf 1098969576328855590) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 15944596496403) (lf 136352529055808) (lf 15944596496403) (lf 15944596496403)) (node (lf 1405189058732695606) (lf 14362771542) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1925349) (lf 1044957722384859206) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 1062950674377670712) (lf 3178765) (lf 3178765))) (node (node (lf 828750302635278472) (lf 376848) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1459221259950268482) (lf 1135030259721961536) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 8255266859) (lf 846751502642413576) (lf 8255266859) (lf 8255266859)) (node (lf 3277117) (lf 1062963868517204048) (lf 3277117) (lf 3277117)))) (node (node (node (lf 73733) (lf 3424633) (lf 73733) (lf 73733)) (node (lf 123156108116120) (lf 927825091357147160) (lf 123156108116120) (lf 123156108116120)) (node (lf 131405532717255) (lf 936823495659749384) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577650871) (lf 765693305077186580) (lf 16577650871) (lf 16577650871))) (node (node (lf 9887797105876965343236) (lf 89620667170844) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 133603213631667) (lf 119857237147676) (lf 133603213631667) (lf 133603213631667)) (node (lf 1549304248486510616) (lf 1099000916571226162) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1056863) (lf 828760192534904882) (lf 1056863) (lf 1056863))) (node (node (lf 99516071190661) (lf 138551552344140) (lf 99516071190661) (lf 99516071190661)) (node (lf 33539064422427) (lf 1135007169977516086) (lf 33539064422427) (lf 33539064422427)) (node (lf 7852597349) (lf 1044957723055947856) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 7748542341442337062972) (lf 3424537) (lf 3424537))) (node (node (lf 8043618171440365453450) (lf 123158724870160) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127007486189767) (lf 1008926176720978010) (lf 127007486189767) (lf 127007486189767)) (node (lf 13429788191944845590604) (lf 6936642381429482881036) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3227975))) (node (node (node (lf 2617434119) (lf 3539327) (lf 2617434119) (lf 2617434119)) (node (lf 15503515783) (lf 9150566928849641881624) (lf 15503515783) (lf 15503515783)) (node (lf 123159329751240) (lf 1044957718492545036) (lf 123159329751240) (lf 123159329751240)) (node (lf 136905775554745) (lf 81369766592532) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13892706439) (lf 136352529055790) (lf 13892706439) (lf 13892706439)) (node (lf 134702591025301) (lf 15033172014) (lf 134702591025301) (lf 134702591025301)) (node (lf 2072795) (lf 1044957721713770556) (lf 2072795) (lf 2072795)) (node (lf 2023663) (lf 9002920932959310135346) (lf 2023663) (lf 2023663))) (node (node (lf 12282175639) (lf 1135024766928781398) (lf 12282175639) (lf 12282175639)) (node (lf 68723839311901) (lf 1117002671233892410) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449927751) (lf 1062977070374420584) (lf 7449927751) (lf 7449927751)) (node (lf 3309861) (lf 1062958370958917700) (lf 3309861) (lf 3309861))) (node (node (lf 10537361557) (lf 14362001424) (lf 10537361557) (lf 10537361557)) (node (lf 127557309112518) (lf 14362001484) (lf 127557309112518) (lf 127557309112518)) (node (lf 8255332435) (lf 801717705391882252) (lf 8255332435) (lf 8255332435)) (lf 3162451))) (node (node (node (lf 9739988966106397196292) (lf 123156241842192) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1342104577880973322) (lf 819740898383806492) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 16309248211) (lf 945837291984273428) (lf 16309248211) (lf 16309248211)) (node (lf 16980599027) (lf 8707691956389057855526) (lf 16980599027) (lf 16980599027))) (node (node (lf 3422740499) (lf 107214598045750) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730989123407757334) (lf 123157382692928) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 70925010280529) (lf 14965997636) (lf 70925010280529) (lf 70925010280529)) (node (lf 3162371) (lf 909828284765208632) (lf 3162371) (lf 3162371))) (node (node (lf 48929945329673) (lf 819738698689216528) (lf 48929945329673) (lf 48929945329673)) (node (lf 516143) (lf 1638464) (lf 516143) (lf 516143)) (node (lf 1621361843598311524) (lf 747672309497905160) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3195187) (lf 1098993765584617540) (lf 3195187) (lf 3195187))) (node (node (lf 221199) (lf 9297861658262689251352) (lf 221199) (lf 221199)) (node (lf 120410416439435) (lf 8265123242996786741326) (lf 120410416439435) (lf 120410416439435)) (node (lf 1675407239156768882) (lf 8560136003903971360780) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 3490139)))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 1138823) (lf 1138823)) (node (lf 2214830097) (lf 963853888912883736) (lf 2214830097) (lf 2214830097)) (node (lf 61028331806795) (lf 138555109113976) (lf 61028331806795) (lf 61028331806795)) (node (lf 8121147479) (lf 8560226075896518934540) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624254603) (lf 963859940656201752) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 1135017067730141212) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951430) (lf 93464864260138) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067245757) (lf 7453313361573549899818) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1243006692703223812) (lf 1638563) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12416639157) (lf 16644472952) (lf 12416639157) (lf 12416639157)) (node (lf 1925351) (lf 936859779543466058) (lf 1925351) (lf 1925351)) (node (lf 3293453) (lf 891816085010546748) (lf 3293453) (lf 3293453))) (node (node (lf 6107144219) (lf 1474576) (lf 6107144219) (lf 6107144219)) (node (lf 11953940561512599404548) (lf 117661166649420) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906726091) (lf 74772696825864) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 1062977062656868440) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 2392068) (lf 10201169944) (lf 2392068) (lf 2392068)) (node (lf 8781650092566125297806) (lf 1044957718224109576) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528306077785) (lf 828743699860488212) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537246859) (lf 1008913529384468508) (lf 10537246859) (lf 10537246859)) (node (lf 8929061901273753084066) (lf 138548935098396) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12765570287405265141786) (lf 101161445654584) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1007679) (lf 846774591044419634) (lf 1007679) (lf 1007679))) (node (node (lf 12147990677) (lf 1008919579315667022) (lf 12147990677) (lf 12147990677)) (node (lf 94905178124558541550600218) (lf 8265123229802647207990) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693637) (lf 1044957723190165586) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 8707800054874742849596) (lf 3490077) (lf 3490077))) (node (node (lf 33537051025421) (lf 117653516156944) (lf 33537051025421) (lf 33537051025421)) (node (lf 127007083520135) (lf 15034024032) (lf 127007083520135) (lf 127007083520135)) (node (lf 138554371817700) (lf 8559955859918876213260) (lf 138554371817700) (lf 138554371817700)) (lf 3162443))) (node (node (node (lf 10134560903) (lf 107212584452112) (lf 10134560903) (lf 10134560903)) (node (lf 1908903) (lf 136349643374616) (lf 1908903) (lf 1908903)) (node (lf 15034097864) (lf 1004393986301149204) (lf 15034097864) (lf 15034097864)) (node (lf 1153058410315284712) (lf 8707754996888236507156) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 18143082815497) (lf 107214867431482) (lf 18143082815497) (lf 18143082815497)) (node (lf 1098979476296319124) (lf 109963378065462) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 2072733) (lf 111063492804676) (lf 2072733) (lf 2072733)) (node (lf 1958079) (lf 1098976173398622258) (lf 1958079) (lf 1958079))) (node (node (lf 12282159239) (lf 1135026965952036954) (lf 12282159239) (lf 12282159239)) (node (lf 12685107381) (lf 1116994970222952506) (lf 12685107381) (lf 12685107381)) (node (lf 16040927463) (lf 1099008066416705644) (lf 16040927463) (lf 16040927463)) (node (lf 3260711) (lf 111056580591684) (lf 3260711) (lf 3260711))) (node (node (lf 103914654638229) (lf 1117015860944044048) (lf 103914654638229) (lf 103914654638229)) (node (lf 127557309112456) (lf 14630469708) (lf 127557309112456) (lf 127557309112456)) (node (lf 16443662547) (lf 7453313345080875483148) (lf 16443662547) (lf 16443662547)) (lf 3293523))) (node (node (node (lf 110511187370119) (lf 1597456) (lf 110511187370119) (lf 110511187370119)) (node (lf 15772115115) (lf 8264979100320919928860) (lf 15772115115) (lf 15772115115)) (node (lf 1728661) (lf 1044957719029415956) (lf 1728661) (lf 1728661)) (node (lf 16846315707) (lf 9002857875967457067046) (lf 16846315707) (lf 16846315707))) (node (node (lf 82814444134824463330082835) (lf 102265520652346) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135801968418967) (lf 113263120908366) (lf 135801968418967) (lf 135801968418967)) (node (lf 17248821457) (lf 129755190755396) (lf 17248821457) (lf 17248821457)) (node (lf 3252619) (lf 1044936275599589432) (lf 3252619) (lf 3252619))) (node (node (lf 48932092846089) (lf 10200743952) (lf 48932092846089) (lf 48932092846089)) (node (lf 11806492703664705601592) (lf 622656) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 197920146923620) (lf 6936777487219280986120) (lf 197920146923620) (lf 197920146923620)) (node (lf 3326259) (lf 1062977062656868420) (lf 3326259) (lf 3326259))) (node (node (lf 1319067) (lf 109963243618328) (lf 1319067) (lf 1319067)) (node (lf 981897982089117834) (lf 123159127523406) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712114419) (lf 909804095509397516) (lf 16712114419) (lf 16712114419)) (lf 3408225))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 155653) (lf 155653)) (node (lf 1269911) (lf 1116991673835913240) (lf 1269911) (lf 1269911)) (node (lf 59928820162635) (lf 8265123247394833252438) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104933028021) (lf 1062926485121695756) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13490135177) (lf 878287699444989976) (lf 13490135177) (lf 13490135177)) (node (lf 1941675) (lf 963856087936139292) (lf 1941675) (lf 1941675)) (node (lf 48934106587207) (lf 105014501081126) (lf 48934106587207) (lf 48934106587207)) (node (lf 2072701) (lf 1044926379994939430) (lf 2072701) (lf 2072701))) (node (node (lf 12013723795) (lf 1008913531397734458) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 119858847760460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942181) (lf 134155384815684) (lf 942181) (lf 942181)) (node (lf 3326211) (lf 8560199078488010473528) (lf 3326211) (lf 3326211))) (node (node (lf 88520954912905) (lf 109961631989776) (lf 88520954912905) (lf 88520954912905)) (node (lf 565315) (lf 13825065024) (lf 565315) (lf 565315)) (node (lf 16712016073) (lf 9002812823478508863496) (lf 16712016073) (lf 16712016073)) (node (lf 3211577) (lf 8707908146763358076998) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597579) (lf 3178869) (lf 1597579) (lf 1597579)) (node (lf 6509830169) (lf 1134990677303099416) (lf 6509830169) (lf 6509830169)) (node (lf 100949364644900102929465358) (lf 828737104602660872) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712130791) (lf 1062926485121859596) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624500363) (lf 10939990040) (lf 13624500363) (lf 13624500363)) (node (lf 1378164161762451474) (lf 8043708243428550230044) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 66526963769431) (lf 97861098790962) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249050861) (lf 909820588183814186) (lf 17249050861) (lf 17249050861))) (node (node (lf 10268876947) (lf 117660831105100) (lf 10268876947) (lf 10268876947)) (node (lf 12416622745) (lf 9297996782744185028662) (lf 12416622745) (lf 12416622745)) (node (lf 1925315) (lf 1044957722653294666) (lf 1925315) (lf 1925315)) (node (lf 3490065) (lf 1044938474622844988) (lf 3490065) (lf 3490065))) (node (node (lf 10537361547) (lf 1135009369000722448) (lf 10537361547) (lf 10537361547)) (node (lf 56630687883271) (lf 138551887888460) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846250155) (lf 8707773004689676255240) (lf 16846250155) (lf 16846250155)) (lf 3195205))) (node (node (node (lf 10000343173) (lf 3506557) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 8265069170114444247064) (lf 1368103) (lf 1368103)) (node (lf 44535523155985) (lf 105012756250636) (lf 44535523155985) (lf 44535523155985)) (node (lf 113643749955258445950943320) (lf 7453331363877431509012) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5301739535) (lf 13086851118) (lf 5301739535) (lf 5301739535)) (node (lf 101716973740181) (lf 12482723886) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698569883) (lf 936849883938816056) (lf 14698569883) (lf 14698569883)) (node (lf 2105583) (lf 945853783786160178) (lf 2105583) (lf 2105583))) (node (node (lf 3691192343) (lf 981902379597906006) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029082) (lf 102259682181178) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906709733) (lf 1098993765584724050) (lf 15906709733) (lf 15906709733)) (node (lf 3473695) (lf 8707908141265799938108) (lf 3473695) (lf 3473695))) (node (node (lf 10477894764999764770828) (lf 963883575726948368) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8486430125394151096454) (lf 963883575726948428) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911055) (lf 747674509863337996) (lf 16040911055) (lf 16040911055)) (lf 3408207))) (node (node (node (lf 11208417415) (lf 102265520603152) (lf 11208417415) (lf 11208417415)) (node (lf 1908921) (lf 98966516006940) (lf 1908921) (lf 1908921)) (node (lf 12470512453668972421186) (lf 81370236354580) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1153058410180968632) (lf 8707908119275567382548) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10035389081661512728588) (lf 123158390014048) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 31339772796951) (lf 109963646500922) (lf 31339772796951) (lf 31339772796951)) (node (lf 778327) (lf 122609505796164) (lf 778327) (lf 778327)) (node (lf 8658067521) (lf 7674692312553558081592) (lf 8658067521) (lf 8658067521))) (node (node (lf 13745439023113) (lf 1135030264486920288) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058205) (lf 136351925076026) (lf 12685058205) (lf 12685058205)) (node (lf 16040911015) (lf 7453115184498247565320) (lf 16040911015) (lf 16040911015)) (node (lf 3260715) (lf 114355115524164) (lf 3260715) (lf 3260715))) (node (node (lf 12684861589) (lf 6862891440528599253016) (lf 12684861589) (lf 12684861589)) (node (lf 50033081278475) (lf 16643981388) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846315699) (lf 9002839847275296391180) (lf 16846315699) (lf 16846315699)) (lf 3211609)))) (node (node (node (node (lf 548883) (lf 3178857) (lf 548883) (lf 548883)) (node (lf 1237135) (lf 8264961083723387158552) (lf 1237135) (lf 1237135)) (node (lf 59928551710733) (lf 9298167937122211463254) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980549861) (lf 8707754992490189996044) (lf 16980549861) (lf 16980549861))) (node (node (lf 2885787659) (lf 878301993096364056) (lf 2885787659) (lf 2885787659)) (node (lf 15906349197) (lf 109961632383004) (lf 15906349197) (lf 15906349197)) (node (lf 48934106488855) (lf 122606687289382) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926889558077) (lf 8707755006783841157158) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14161436819) (lf 1116999922454822970) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136281) (lf 963883582035247182) (lf 66524279136281) (lf 66524279136281)) (node (lf 942147) (lf 108858027212870) (lf 942147) (lf 942147)) (node (lf 3260681) (lf 8707800052675719594040) (lf 3260681) (lf 3260681))) (node (node (lf 720660063086346376) (lf 102258474074128) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1630403) (lf 1117012562409111616) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 7674674271766769500168) (lf 7315742763) (lf 7315742763)) (node (lf 3440955) (lf 1062960569982320714) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3342709) (lf 1089541) (lf 1089541)) (node (lf 10805813401) (lf 13423018008) (lf 10805813401) (lf 10805813401)) (node (lf 114912858300559) (lf 891787499385962504) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880247) (lf 9003074034455920082956) (lf 16577880247) (lf 16577880247))) (node (node (lf 42332338626571) (lf 1135014318682636312) (lf 42332338626571) (lf 42332338626571)) (node (lf 133602945179827) (lf 8265105201110486532124) (lf 133602945179827) (lf 133602945179827)) (node (lf 1549304248956297302) (lf 1004418177570586674) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16980484285) (lf 1044928579018194986) (lf 16980484285) (lf 16980484285))) (node (node (lf 86321931657349) (lf 1335372) (lf 86321931657349) (lf 86321931657349)) (node (lf 1116994424628740248) (lf 981884780365217846) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 8929278100447367282850) (lf 945870277333106768) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 7748524327043827548220) (lf 3277077) (lf 3277077))) (node (node (lf 12550627467) (lf 138546787123216) (lf 12550627467) (lf 12550627467)) (node (lf 12027736550504384708614) (lf 1135020369217814606) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1639378441399517284) (lf 6124985642184786214924) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3342661))) (node (node (node (lf 2617319431) (lf 3408255) (lf 2617319431) (lf 2617319431)) (node (lf 1324114369164140550) (lf 8265105198911463276568) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 12396644407632502292496) (lf 76972190007308) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 113643749955258445145505848) (lf 909808493555908628) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5301723143) (lf 1335342) (lf 5301723143) (lf 5301723143)) (node (lf 134702322573461) (lf 13825065006) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956382669815962) (lf 103360468910140) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 1098976173398458418) (lf 2056431) (lf 2056431))) (node (node (lf 5838921751) (lf 14362894422) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026781) (lf 1116994970222854202) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 129749620613208) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 945864778902454340) (lf 3195173) (lf 3195173))) (node (node (lf 10478020867438799912972) (lf 1117005965339246608) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 114912455614601) (lf 1117005965339246668) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852679219) (lf 6936777489418304241676) (lf 7852679219) (lf 7852679219)) (lf 3211601))) (node (node (node (lf 1122313) (lf 117658683621392) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 12080873500) (lf 1400875) (lf 1400875)) (node (lf 14698602707) (lf 909808494965243924) (lf 14698602707) (lf 14698602707)) (node (lf 8389615707) (lf 9002812839971183280166) (lf 8389615707) (lf 8389615707))) (node (node (lf 1812111379) (lf 138550546030716) (lf 1812111379) (lf 1812111379)) (node (lf 65424633258023) (lf 12080218176) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827031) (lf 122609640030276) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 8707709980683172020280) (lf 17249050873) (lf 17249050873))) (node (node (lf 18143619751945) (lf 1135043458626453624) (lf 18143619751945) (lf 18143619751945)) (node (lf 532543) (lf 117661166649408) (lf 532543) (lf 532543)) (node (lf 9076870068535266164902) (lf 6936642379230459625480) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457327) (lf 115454627168324) (lf 3457327) (lf 3457327))) (node (node (lf 270351) (lf 8264843990133075312664) (lf 270351) (lf 270351)) (node (lf 99740291233316286277107722) (lf 8265105228598277226574) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727597867123) (lf 7674692288364302270476) (lf 68727597867123) (lf 68727597867123)) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 8191210140627507527822) (lf 9297996766251510611992) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59928551661581) (lf 9298167939321234718810) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298276040563618513076) (lf 8707773006888699510796) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9597722763) (lf 89620398833688) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810447) (lf 1008916278163537948) (lf 61026049810447) (lf 61026049810447)) (node (lf 135804116164807) (lf 1062972118746890278) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227553852) (lf 801734196724121642) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10182728842672787832836) (lf 117661167542358) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11511308769138242404376) (lf 1008926175378800730) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1990885) (lf 1062958370959122502) (lf 1990885) (lf 1990885)) (node (lf 3195149) (lf 1098979471933505592) (lf 3195149) (lf 3195149))) (node (node (lf 828750302635262088) (lf 136347495284752) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1459208065340948484) (lf 16643981376) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 7181262891) (lf 909801896486141960) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 1098992666073038928) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 1368227) (lf 963853888912982040) (lf 1368227) (lf 1368227)) (node (lf 113813078204559) (lf 945830694914506760) (lf 113813078204559) (lf 113813078204559)) (node (lf 9150697582724241866934) (lf 801722102096216084) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9887797112474236461066) (lf 89620667269148) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 133602945163411) (lf 123155772080156) (lf 133602945163411) (lf 133602945163411)) (node (lf 1794139) (lf 860290895269298232) (lf 1794139) (lf 1794139)) (node (lf 1007735) (lf 7305739413381651562546) (lf 1007735) (lf 1007735))) (node (node (lf 10268876933) (lf 963883583041880142) (lf 10268876933) (lf 10268876933)) (node (lf 32439015923739) (lf 13423263798) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258181) (lf 1062963868517261392) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 909830484728037436) (lf 3375389) (lf 3375389))) (node (node (lf 1286173) (lf 1638416) (lf 1286173) (lf 1286173)) (node (lf 113812943986823) (lf 14631370842) (lf 113812943986823) (lf 113812943986823)) (node (lf 1639378441399468108) (lf 666609715228344332) (lf 1639378441399468108) (lf 1639378441399468108)) (lf 3260743))) (node (node (node (lf 4765048839) (lf 10939367491) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981061849222) (lf 9298140881439586730008) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027440328) (lf 1062926485121916940) (lf 14027440328) (lf 14027440328)) (node (lf 141303956283625) (lf 1044916484390289428) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 113259295359110) (lf 138551552344110) (lf 113259295359110) (lf 113259295359110)) (node (lf 134702859460757) (lf 16643981358) (lf 134702859460757) (lf 134702859460757)) (node (lf 1794205) (lf 108864469516356) (lf 1794205) (lf 1794205)) (node (lf 2023647) (lf 945853784188928050) (lf 2023647) (lf 2023647))) (node (node (lf 14429659287) (lf 1008926176385433690) (lf 14429659287) (lf 14429659287)) (node (lf 1423172670715281436) (lf 1135017069743407162) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7986798663) (lf 1099005860212703327) (lf 7986798663) (lf 7986798663)) (node (lf 3326245) (lf 1098987168514752580) (lf 3326245) (lf 3326245))) (node (node (lf 10537361549) (lf 1008926169741606928) (lf 10537361549) (lf 10537361549)) (node (lf 114362699792520) (lf 1117010363385823308) (lf 114362699792520) (lf 114362699792520)) (node (lf 7718199347) (lf 9002812825677532119052) (lf 7718199347) (lf 7718199347)) (lf 3195219))) (node (node (node (lf 1188959098322862084) (lf 123158389325840) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1342130966160039946) (lf 819740899189112860) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 14698569875) (lf 1004418175557320724) (lf 14698569875) (lf 14698569875)) (node (lf 16980599019) (lf 846767993974652966) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570224147) (lf 12215148598) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957927) (lf 1474624) (lf 101717107957927) (lf 101717107957927)) (node (lf 12987084341976450662432) (lf 127556167467076) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3187075) (lf 936849882932084792) (lf 3187075) (lf 3187075))) (node (node (lf 48932092846101) (lf 83567178874896) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564859) (lf 136352864600128) (lf 1564859) (lf 1564859)) (node (lf 197919140266084) (lf 747672310840082440) (lf 197919140266084) (lf 197919140266084)) (node (lf 3227955) (lf 127550328864836) (lf 3227955) (lf 3227955))) (node (node (lf 778267) (lf 10200924184) (lf 778267) (lf 778267)) (node (lf 129206509461643) (lf 119860592590926) (lf 129206509461643) (lf 129206509461643)) (node (lf 1675405039932162148) (lf 8707709956493916209164) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3539291)))) (node (node (node (node (lf 1204359) (lf 3260781) (lf 1204359) (lf 1204359)) (node (lf 4362346525) (lf 981868287690801176) (lf 4362346525) (lf 4362346525)) (node (lf 61028331806791) (lf 14965833791) (lf 61028331806791) (lf 61028331806791)) (node (lf 8121147447) (lf 8707800028486463782924) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476787339) (lf 963877532842246168) (lf 11476787339) (lf 11476787339)) (node (lf 32439284424723) (lf 1008892084881031196) (lf 32439284424723) (lf 32439284424723)) (node (lf 999917328870719638) (lf 122606955561002) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599021) (lf 8560118005998136262698) (lf 16980599021) (lf 16980599021))) (node (node (lf 1243008891726479364) (lf 1638595) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 101717107974297) (lf 16912908412) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990887) (lf 1004418179181199434) (lf 1990887) (lf 1990887)) (node (lf 3326221) (lf 909830483788464188) (lf 3326221) (lf 3326221))) (node (node (lf 3959644179) (lf 100059853537296) (lf 3959644179) (lf 3959644179)) (node (lf 1630279) (lf 119860189937740) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 1044909887320522760) (lf 15906726059) (lf 15906726059)) (node (lf 3506497) (lf 1099008059235991640) (lf 3506497) (lf 3506497)))) (node (node (node (lf 172037) (lf 3219847) (lf 172037) (lf 172037)) (node (lf 2392164) (lf 1116976278525280280) (lf 2392164) (lf 2392164)) (node (lf 8781650092566125265038) (lf 1062924286098661384) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528306077753) (lf 7674674278363839266836) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537246853) (lf 10940022812) (lf 10537246853) (lf 10537246853)) (node (lf 8929043885775664726162) (lf 9298275991627431346204) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12765696389844703002650) (lf 122607895085112) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 974959) (lf 8560136024794692288562) (lf 974959) (lf 974959))) (node (node (lf 12147925125) (lf 13825761358) (lf 12147925125) (lf 12147925125)) (node (lf 103916399648939) (lf 123157516910646) (lf 103916399648939) (lf 103916399648939)) (node (lf 893029) (lf 1062964968028889170) (lf 893029) (lf 893029)) (node (lf 3522845) (lf 9002956967253887303740) (lf 3522845) (lf 3522845))) (node (node (lf 18143888187405) (lf 123151745384464) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023109831) (lf 1117015866312949856) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960527) (lf 8707529812508821061644) (lf 7449960527) (lf 7449960527)) (lf 3195211))) (node (node (node (lf 11208302727) (lf 89620666875920) (lf 11208302727) (lf 11208302727)) (node (lf 12416508041) (lf 138548666662936) (lf 12416508041) (lf 12416508041)) (node (lf 1728595) (lf 801722103908155412) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812360888) (lf 8707773011286746021908) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 44531361882121) (lf 12080930880) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098981675319574676) (lf 12215287862) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 138553499271324) (lf 111057050353732) (lf 138553499271324) (lf 138553499271324)) (node (lf 9445859000902036996286) (lf 9003056040948131495986) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14429642887) (lf 15033720928) (lf 14429642887) (lf 14429642887)) (node (lf 103916399665309) (lf 8265069188806141919290) (lf 103916399665309) (lf 103916399665309)) (node (lf 16577798375) (lf 5460866824533992112136) (lf 16577798375) (lf 16577798375)) (node (lf 3309863) (lf 1044946171204288580) (lf 3309863) (lf 3309863))) (node (node (lf 10805813389) (lf 16643981328) (lf 10805813389) (lf 10805813389)) (node (lf 1663051) (lf 1117012562409111628) (lf 1663051) (lf 1663051)) (node (lf 16443662515) (lf 7674674273965792755724) (lf 16443662515) (lf 16443662515)) (lf 3342675))) (node (node (node (lf 13490004103) (lf 136350381572112) (lf 13490004103) (lf 13490004103)) (node (lf 15771984011) (lf 102265050841116) (lf 15771984011) (lf 15771984011)) (node (lf 16443400341) (lf 1062930883168428052) (lf 16443400341) (lf 16443400341)) (node (lf 16846250203) (lf 891803990382641190) (lf 16846250203) (lf 16846250203))) (node (node (lf 10134659219) (lf 102265520750650) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 117661167419478) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101206689) (lf 129749620613188) (lf 15101206689) (lf 15101206689)) (node (lf 3260675) (lf 1062950674377506872) (lf 3260675) (lf 3260675))) (node (node (lf 84628054252200188107210772) (lf 1116976278524854288) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 96718788228421268288241696) (lf 136347495530560) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16712016103) (lf 801715505026449416) (lf 16712016103) (lf 16712016103)) (node (lf 3408183) (lf 1099005860212703300) (lf 3408183) (lf 3408183))) (node (node (lf 1319063) (lf 98966247669784) (lf 1319063) (lf 1319063)) (node (lf 1053955576127045770) (lf 9150593980134220103758) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16980549875) (lf 936825693676273676) (lf 16980549875) (lf 16980549875)) (lf 3440993))))) (node (node (node (node (node (lf 90119) (lf 3162467) (lf 90119) (lf 90119)) (node (lf 1269903) (lf 900819991233216536) (lf 1269903) (lf 1269903)) (node (lf 44535388921869) (lf 119861129461846) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712114405) (lf 1098955282677530636) (lf 16712114405) (lf 16712114405))) (node (node (lf 900803497552822404) (lf 107212584632344) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1548429) (lf 1008892084880932892) (lf 1548429) (lf 1548429)) (node (lf 65426915254355) (lf 91265841004582) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727732084845) (lf 1062940778772856870) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14161207443) (lf 12483584058) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 123157382692940) (lf 1515577) (lf 1515577)) (node (lf 876647) (lf 909835982755938374) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 8707773031077955321912) (lf 3350935) (lf 3350935))) (node (node (lf 101715094446217) (lf 1008892084880637968) (lf 101715094446217) (lf 101715094446217)) (node (lf 581699) (lf 981902372551442496) (lf 581699) (lf 581699)) (node (lf 1117020816129425608) (lf 6936804508817045258248) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3277113) (lf 936859779073704010) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335443) (lf 3195253) (lf 1335443) (lf 1335443)) (node (lf 4362346513) (lf 109961363947544) (lf 4362346513) (lf 4362346513)) (node (lf 100949364644900102929432590) (lf 105012487815176) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712130775) (lf 1098955282677694476) (lf 16712130775) (lf 16712130775))) (node (node (lf 7453250302387237781643) (lf 13087473688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1378164162030886930) (lf 8265069172313467502620) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 53332287348761) (lf 105015306387506) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980549869) (lf 936842186350690346) (lf 16980549869) (lf 16980549869))) (node (node (lf 99516339626131) (lf 119859854393420) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711622837) (lf 109963377115190) (lf 16711622837) (lf 16711622837)) (node (lf 1925283) (lf 1062960569982378058) (lf 1925283) (lf 1925283)) (node (lf 3391763) (lf 1062952873400762428) (lf 3391763) (lf 3391763))) (node (node (lf 12550643867) (lf 123151745286160) (lf 12550643867) (lf 12550643867)) (node (lf 12027736550504854511682) (lf 981897981886939214) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15772246187) (lf 936823495189987336) (lf 15772246187) (lf 15772246187)) (lf 3227973))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 30239724199943) (lf 113259898847256) (lf 30239724199943) (lf 30239724199943)) (node (lf 53331750412305) (lf 76972189843468) (lf 53331750412305) (lf 53331750412305)) (node (lf 113643749955258445950943288) (lf 7748479269057321205780) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3154239499) (lf 113262784528430) (lf 3154239499) (lf 3154239499)) (node (lf 134702591025331) (lf 117653516058670) (lf 134702591025331) (lf 134702591025331)) (node (lf 16846119115) (lf 1062950674377728056) (lf 16846119115) (lf 16846119115)) (node (lf 2105567) (lf 97862441009202) (lf 2105567) (lf 2105567))) (node (node (lf 5838675991) (lf 1008923975214694486) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150619963546) (lf 963872580610555962) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443580645) (lf 127550328922200) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 9003056046445689634876) (lf 3490079) (lf 3490079))) (node (node (lf 10478020867438799962132) (lf 981897974504865808) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8486466154191170060422) (lf 981897974504865868) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407344877774) (lf 8707610877302113878028) (lf 131407344877774) (lf 131407344877774)) (lf 3457359))) (node (node (node (lf 13355901063) (lf 13423108112) (lf 13355901063) (lf 13355901063)) (node (lf 1908873) (lf 109963243651100) (lf 1908873) (lf 1908873)) (node (lf 12470404365078690807826) (lf 122605479165972) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2056315) (lf 765703200681836582) (lf 2056315) (lf 2056315))) (node (node (lf 10035389081661512728584) (lf 1474723) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 31339772698647) (lf 12483723322) (lf 31339772698647) (lf 31339772698647)) (node (lf 778319) (lf 115454224400447) (lf 778319) (lf 778319)) (node (lf 8658034785) (lf 7748479288848530505784) (lf 8658034785) (lf 8658034785))) (node (node (lf 31337759301653) (lf 16644595832) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980091061) (lf 138550948364346) (lf 16980091061) (lf 16980091061)) (node (lf 16577781959) (lf 7674476113383164837896) (lf 16577781959) (lf 16577781959)) (node (lf 3309867) (lf 1044949469739221060) (lf 3309867) (lf 3309867))) (node (node (lf 12684861581) (lf 702645109048705048) (lf 12684861581) (lf 12684861581)) (node (lf 99740291233317385855918146) (lf 16912449612) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16309182643) (lf 846753700323491852) (lf 16309182643) (lf 16309182643)) (lf 3277145)))) (node (node (node (node (lf 9518817189505810874372) (lf 3211625) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1564823) (lf 100065759117336) (lf 1564823) (lf 1564823)) (node (lf 59928820162629) (lf 136353804124246) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104664461493) (lf 7674755338759085572108) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5033271307) (lf 89620398735384) (lf 5033271307) (lf 5033271307)) (node (lf 129754989936780) (lf 927851484870721564) (lf 129754989936780) (lf 129754989936780)) (node (lf 103367511432038939215151174) (lf 1044926379995160614) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329366077) (lf 8707800042780114944038) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7748434236364146507923) (lf 1335360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023577) (lf 1008919578309034062) (lf 66524816023577) (lf 66524816023577)) (node (lf 13060808272824844976194) (lf 122608834773062) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3293449) (lf 9002947957855609290808) (lf 3293449) (lf 3293449))) (node (node (lf 828750302635278484) (lf 4295344144) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1663171) (lf 15033172032) (lf 1663171) (lf 1663171)) (node (lf 7449960523) (lf 8707691939896383438856) (lf 7449960523) (lf 7449960523)) (node (lf 3506491) (lf 9003074068540780544074) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 15100813469) (lf 1117002668952191000) (lf 15100813469) (lf 15100813469)) (node (lf 131405666967751) (lf 909801897895477256) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577781975) (lf 747678906567671828) (lf 16577781975) (lf 16577781975))) (node (node (lf 42333143965709) (lf 98966986522652) (lf 42333143965709) (lf 42333143965709)) (node (lf 102816485367955) (lf 9150548916650155622428) (lf 102816485367955) (lf 102816485367955)) (node (lf 1549291054346977304) (lf 1044957721042681906) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 9445872513900345131196) (lf 1098971775351947306) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 99516339658901) (lf 1597516) (lf 99516339658901) (lf 99516339658901)) (node (lf 1531963) (lf 1008906378532094006) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 114355585351760) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 9002902924058358759484) (lf 3293461) (lf 3293461))) (node (node (lf 14698111115) (lf 113263120072720) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821735768159698950) (lf 1008923977697722454) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639370194860933196) (lf 6567707499954620760076) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 3162439))) (node (node (node (lf 4764803079) (lf 3473791) (lf 4764803079) (lf 4764803079)) (node (lf 12282290311) (lf 117657945423896) (lf 12282290311) (lf 12282290311)) (node (lf 123709085573321) (lf 122604942458892) (lf 123709085573321) (lf 123709085573321)) (node (lf 113643749955257345633878072) (lf 936830091722784788) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 5301985295) (lf 548910) (lf 5301985295) (lf 5301985295)) (node (lf 103916265447573) (lf 14362001454) (lf 103916265447573) (lf 103916265447573)) (node (lf 1843419) (lf 122608163520572) (lf 1843419) (lf 1843419)) (node (lf 2056415) (lf 7453376416366379712562) (lf 2056415) (lf 2056415))) (node (node (lf 10268893331) (lf 1117010366271782998) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311931) (lf 109963645648954) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274567) (lf 134148203995224) (lf 7047274567) (lf 7047274567)) (node (lf 3227941) (lf 108857557303364) (lf 3227941) (lf 3227941))) (node (node (lf 86322065875085) (lf 981902372551442448) (lf 86322065875085) (lf 86322065875085)) (node (lf 128106595147913) (lf 981902372551442508) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986896979) (lf 801717704049704972) (lf 7986896979) (lf 7986896979)) (lf 3244369))) (node (node (node (lf 13745036271623) (lf 117660831105040) (lf 13745036271623) (lf 13745036271623)) (node (lf 32438747488267) (lf 1135006072613863452) (lf 32438747488267) (lf 32438747488267)) (node (lf 16309215443) (lf 1004413777510744084) (lf 16309215443) (lf 16309215443)) (node (lf 8389615675) (lf 6936804525309719674918) (lf 8389615675) (lf 8389615675))) (node (node (lf 3422724115) (lf 138551552802940) (lf 3422724115) (lf 3422724115)) (node (lf 65424633258007) (lf 117659824472128) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827023) (lf 12818513988) (lf 1827023) (lf 1827023)) (node (lf 17249018081) (lf 9002857885863061717048) (lf 17249018081) (lf 17249018081))) (node (node (lf 31338296188949) (lf 702645106632753168) (lf 31338296188949) (lf 31338296188949)) (node (lf 516155) (lf 119860189937728) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 666607516205088776) (lf 1908841) (lf 1908841)) (node (lf 3506479) (lf 1044950569250865220) (lf 3506479) (lf 3506479))) (node (node (lf 778273) (lf 85772107743256) (lf 778273) (lf 778273)) (node (lf 99740291233317385788735498) (lf 117661569302606) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13724936103172250681444) (lf 7748479264659274694668) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3391835)))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 1335429) (lf 1335429)) (node (lf 1318945) (lf 109961363849240) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 9298276025712291807322) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 9002920912068589207564) (lf 2023543) (lf 2023543))) (node (node (lf 10403029131) (lf 107212584878104) (lf 10403029131) (lf 10403029131)) (node (lf 11142328850567594852366) (lf 13423050780) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 118211661586583) (lf 1098969576328912934) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245805) (lf 6936804527508742930474) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10182728842672787832836) (lf 123158725419104) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1405189058262908952) (lf 14631207002) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1876163) (lf 1062972120894373958) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 8707908139066776682552) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 138546786975760) (lf 1269787) (lf 1269787)) (node (lf 11953940561512599404548) (lf 16912449600) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040960235) (lf 936823494653018120) (lf 16040960235) (lf 16040960235)) (node (lf 3375425) (lf 8707908152260916215888) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 1409392645) (lf 1409392645)) (node (lf 1400995) (lf 981868287690899480) (lf 1400995) (lf 1400995)) (node (lf 8781650092566125297862) (lf 122604674023432) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2039929) (lf 7305712375291212873748) (lf 2039929) (lf 2039929))) (node (node (lf 9887797112474035109892) (lf 107212853313564) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 133603213598867) (lf 9298167905236374257692) (lf 133603213598867) (lf 133603213598867)) (node (lf 50033349713947) (lf 101159633674296) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007727) (lf 828760193877082162) (lf 1007727) (lf 1007727))) (node (node (lf 12147957909) (lf 981897981551394894) (lf 12147957909) (lf 12147957909)) (node (lf 67623924949035) (lf 1117002670965456950) (lf 67623924949035) (lf 67623924949035)) (node (lf 860261) (lf 115455096979538) (lf 860261) (lf 860261)) (node (lf 3391773) (lf 8707773033276978577468) (lf 3391773) (lf 3391773))) (node (node (lf 15944730714125) (lf 136352864600080) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023060679) (lf 1117012567778066522) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980484331) (lf 7453151215494289850380) (lf 16980484331) (lf 16980484331)) (lf 3293511))) (node (node (node (lf 79187223900077411688054791) (lf 1335363) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1515687) (lf 123155503644696) (lf 1515687) (lf 1515687)) (node (lf 15034097870) (lf 1098955282677751820) (lf 15034097870) (lf 15034097870)) (node (lf 141303956283577) (lf 1062930883168206868) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9346855575561) (lf 100067638272054) (lf 9346855575561) (lf 9346855575561)) (node (lf 846777897163571348) (lf 16912449582) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 2072801) (lf 108858027065412) (lf 2072801) (lf 2072801)) (node (lf 2023615) (lf 8560235103986494619698) (lf 2023615) (lf 2023615))) (node (node (lf 12282159251) (lf 14631329882) (lf 12282159251) (lf 12282159251)) (node (lf 1423205656265465914) (lf 1008908577555447866) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7986798631) (lf 1099005867393450088) (lf 7986798631) (lf 7986798631)) (node (lf 3162407) (lf 936859778536783940) (lf 3162407) (lf 3162407))) (node (node (lf 12684861595) (lf 14630469648) (lf 12684861595) (lf 12684861595)) (node (lf 127556839325832) (lf 1135024762163740748) (lf 127556839325832) (lf 127556839325832)) (node (lf 16577896691) (lf 6936804511016068513804) (lf 16577896691) (lf 16577896691)) (lf 3227987))) (node (node (node (lf 1188963496369373188) (lf 1335312) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1342130966965346314) (lf 9150404801462079504412) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 8929206034056095482002) (lf 81370236518420) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980598971) (lf 7305757421183091310630) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570256915) (lf 13087719478) (lf 5570256915) (lf 5570256915)) (node (lf 100617327796375) (lf 136351522422848) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450596896) (lf 127550328922180) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3195139) (lf 945857082321043512) (lf 3195139) (lf 3195139))) (node (node (lf 31338296188937) (lf 83567984181264) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564855) (lf 138551887888448) (lf 1564855) (lf 1564855)) (node (lf 1621361843598311524) (lf 6936741458422261956616) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3277107) (lf 129749620555844) (lf 3277107) (lf 3277107))) (node (node (lf 778255) (lf 819754098428919832) (lf 778255) (lf 778255)) (node (lf 129207314768011) (lf 9150566958536455831630) (lf 129207314768011) (lf 129207314768011)) (node (lf 1675407238955417700) (lf 9002857861673805905932) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3309933) (lf 1597575) (lf 1597575)) (node (lf 6509830173) (lf 1008889885857677336) (lf 6509830173) (lf 6509830173)) (node (lf 61028197556295) (lf 12818571332) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986798647) (lf 9002947933666353479692) (lf 7986798647) (lf 7986798647))) (node (node (lf 13624270987) (lf 981891931351760920) (lf 13624270987) (lf 13624270987)) (node (lf 63225878437907) (lf 10469605404) (lf 63225878437907) (lf 63225878437907)) (node (lf 1108007568553951382) (lf 936842187357421610) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224719085) (lf 8707691958588081111082) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1243008891927830532) (lf 136352865214584) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 12416639129) (lf 837769590544482358) (lf 12416639129) (lf 12416639129)) (node (lf 1892547) (lf 111057050468426) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 936852081955340348) (lf 3375377) (lf 3375377))) (node (node (lf 3959644171) (lf 1116992771199516688) (lf 3959644171) (lf 3959644171)) (node (lf 56630687948871) (lf 123158724870220) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943819) (lf 1062924286098440200) (lf 16040943819) (lf 16040943819)) (node (lf 3522881) (lf 9003074085033454960744) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (node (lf 19596607492) (lf 1134990677303197720) (lf 19596607492) (lf 19596607492)) (node (lf 8781650092016033906830) (lf 1098953083654496264) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528305946681) (lf 828743701202665492) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85771370446980) (lf 13087506460) (lf 85771370446980) (lf 85771370446980)) (node (lf 8929061900174174208146) (lf 100067638165550) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12765696389844702937114) (lf 891813887665029176) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 115457138689183988937637950) (lf 891810587452407858) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6641530511650192507012) (lf 13826023502) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 102816351084699) (lf 9150593966940080570422) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564549) (lf 1062972121699680338) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 1044938474623008828) (lf 3359007) (lf 3359007))) (node (node (lf 33537319477261) (lf 622608) (lf 33537319477261) (lf 33537319477261)) (node (lf 118211393151111) (lf 16644636792) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449927727) (lf 6789149493632830849036) (lf 7449927727) (lf 7449927727)) (lf 3244363))) (node (node (node (lf 13355786375) (lf 13086605328) (lf 13355786375) (lf 13355786375)) (node (lf 15637880999) (lf 9298275989428408090648) (lf 15637880999) (lf 15637880999)) (node (lf 63228026216531) (lf 1004400583371014164) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153058410315284664) (lf 936830092259754004) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10035172900632860393480) (lf 13087703116) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1098981675520925844) (lf 1116992775226589238) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1826911) (lf 122609103093828) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 9003074055346641010738) (lf 2105473) (lf 2105473))) (node (node (lf 14429905047) (lf 15033983072) (lf 14429905047) (lf 14429905047)) (node (lf 139100906021045) (lf 8265105217603160948794) (lf 139100906021045) (lf 139100906021045)) (node (lf 15638257863) (lf 6567671468958578475016) (lf 15638257863) (lf 15638257863)) (node (lf 3326247) (lf 1062960569982206020) (lf 3326247) (lf 3326247))) (node (node (lf 12684894365) (lf 1135043453861691408) (lf 12684894365) (lf 12684894365)) (node (lf 50033081294923) (lf 15033172044) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577880275) (lf 828739303156154380) (lf 16577880275) (lf 16577880275)) (lf 3424599))) (node (node (node (lf 10268778629) (lf 136352529055760) (lf 10268778629) (lf 10268778629)) (node (lf 1053944578863022218) (lf 9150422815860589019164) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 2007189) (lf 1062972117538930708) (lf 2007189) (lf 2007189)) (node (lf 16846250171) (lf 936839987327434790) (lf 16846250171) (lf 16846250171))) (node (node (lf 10403094675) (lf 107214866579514) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 119860190675034) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564843680) (lf 129757338239044) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3285391) (lf 1098979471933341752) (lf 3285391) (lf 3285391))) (node (node (lf 84628054252200188107210760) (lf 85764994203664) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11806492703664705601568) (lf 138546787221568) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638257865) (lf 7748434226463977652232) (lf 15638257865) (lf 15638257865)) (node (lf 3424567) (lf 1099008059235991620) (lf 3424567) (lf 3424567))) (node (node (lf 1319055) (lf 963869286505037848) (lf 1319055) (lf 1319055)) (node (lf 1053962173196812426) (lf 9298167932724164952142) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104664576181) (lf 945832893065232396) (lf 139104664576181) (lf 139104664576181)) (lf 3473761))))))
set_option maxRecDepth 524288 in
private def p25797 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7e239fc74503f11c9e3a481f88e131d0c0fc47058e7e07e207dc72701f5015e3848056801f1c1400747018e02003a37ec6fd001d1bde37b800e8de71bcc007508b8a72090a19cc36f06710cee1b7833a8983138c26044bd89c612f2247c4e5091d1246272849089271394249442389ce108a213c4e7084d0fa61c483e887db0e241f643e787120f9a235c38b08d513d627084f4a0eb08ac83a507186ea41c2828c4ed20a1417e11b905ea0b30dd482c50138dd6404a824c595209140861c79020a053179c8144da9871e36a2844c53d1fcd40461b790109c3b0e3c70e5009870e40227e4c3751f9110fe277843e88030e3c20043fb871e0fea1fcc38f07f13ede11c8fb6887313bc21c443789de10da21ec4ef08790bfe1bb82fe86070ddc181430586ee0c121a4c37506910d0e1ba834286830dd41a04255846a095215cc23905710af611c82bc88ef0e4423b43c7871a0f1a251c4ed0945128627684a0893f13b424f42fd86ee0bf2180c37706010b0611c82c0857708e415d42bf84720afa13fc23704fd0f261c683c8878b0e341e243c1871a0f021e1c38d07850ff61c783fc87ff0e3c1ff449b89da126a24ec4ed0939133627584cca0f30e3483c5077864641da7ecc4ed1fb1403e11c900e9fc70ddc7f150878a8e1852399c8350e651d063a081f8a10b00fc1cc50838a3a1852840c8250be91f8640187e08eff20d43bf507f87321eac415507d8e5e20aa83dc05d00d20f5a83cc0690ad60f22339c2390cee19cc1604399870a0e6283bc3770c52054c180507589c21bac27a4fab835a3eaa832c15520c941ce10e834d0332071a39ec7a10e7941861159060a0e319dc1a144f989c213e2837c37702a60bf2836c7fd106720d44194e178812105470b506b870a00fc08d9041073141a61c88480a0cf069405d81e8a0cb13b431783b70941418e1eb83db08520f22830c4e10dd613d480a837ea0bf0e3c2d3852c868b0dd41a2505d83f608140c547698b1a02342878275101615a63ca87688acb15a42b286dca0b708b40c550598cee0d1240ac54f009e15dc03b88150e1f1fdc38750578aae1744176850f049a1c1c405434786ea0d1a82ac3750cee0d1a6d8c08d04ed2bde1ed83d7085e0f2256fc4a9094e2ef2502ca0502f605cc6d84a059bbe05c46dc49f98a6a0e624fbc9f713f22b641878ade93f30c241868af693ef28144fb830b13f1414e36586c10cc541460aa849ea09f00ec1cb504d83f608140c6504b86ea17642ee8342a093024c13b47ab8fee1eaa823c1fb040a064a822c0f1007a3f6c821cfcf02351cbe3fb872e84831d4412050418f5a1cc63ca8730a07f146c28e8682a07b1b941be4fa581763e94030802aa0770e1420783978a760e5a81cc539206f00cc1214ffb8a723fea81ac53d0b1a02347f3827520671d843a55031871a13bc27683c8a05f05ec0b98e3aa05b05cc08d502b812609d23b8c83b0ee106562a0853d1efd06460c881fd032940a6086847685e30dc417850278e161e92809c36d2025409601a8396856b00ac7df82b50601408e7b284151c31408604d83fa8ed7212c3b5501f89c213dc0e2901d8ff61cde4218736a03305540c946758cea19cc2964f898b3e171a70ec09b07f9383e7078f6920323d5a707ce0f0816102470e4e0f9f121054707501b833612fa80cc40d081237f26d4c09b07fd359e6cb8da9082a359a80bc4e10456404c27b90158f3a20064018800a02708ac1c050118ce2068419c500f8bce043415e500d81de0472805c537048140262ac80550759401e11f8075200b1d34385c83d0e15199602180be8cc319943618660a007206c3a75001808e078c05f4fff805e104c06e80b29ffb1bd43d14393870a0e4a7fdc68f0b653f9e01c82429fcb162c2d747039fca1d4c38187ab1fcd3f960208fe487370e141cd4ff98b1a16ba7fbc68f0b613fd6116818e9fe70e5c7f8c5b31fdf1e9c40dc82f10353fb634785f69fd33be4020852f1fd208fa7f5c7ab0e061d4c11f4fe98ea61c0c3d58ef91fcf01041c2852f07311bfe37f88290bed3f9629782429fc718cc0af83008f771eec41d87a29fc3105c22a4fdf8f7620ec3a54fdd81e204727edc54104853f66319815f093d3f5e1c585cb01e211aa7eac0e71082210c3904fd384863f4608e8fcf8ea21cb6410872c9f9b090c37dc74f0df6206c2d747138f7620ec3894fcb8ca2195436e44ff89d213fa2dac38f1f9516c62da85030b613f2e2d380a507f93f2633f83429f8f141c2ba40fd81fe03f410a4fb5861615da7d2c1cf03b202ec10a80fd046a02fc01581cf03b23e923afc239059a3ed221dc4ef08751c1e383875e8f6f1fdc3db47af90761eea37ac6f50f5d1d8641d87609d4b16342c58ea48fb31bfc3ec480f8a9e0eaa37cc6f9101d1dde37f87768f631be43d847758f7e20bc3eb4759907a1d623abc83b0ead1d8e3ba882f0ec53f162a885769f871ffc391c8230e453f060ac815d00553efe0ad815700553ef60a8814f00553eee06180e69f731e24425883e86ff0db41bf4fb7858a040415e4fb58202177415e4fb3947a2f842538bd49f6308b40a981929f5f3ebc78384151de53ebe206840b1df93eb620a8f1c9f571b243608279068d3ea65dd844913693e9e0308fa580ca08521cac38507293e8e019803d007235727d0c22b06f9) (q (ReplayFast.packedGroup 6 0x1bac42151a18a6618ec40a519f89ce033c0fc497392e60c2c4ba4fcf81de3f3a8cec5cd22f9466e24283a6a3331c043a9519786ee46562b5806904a9464e01e81711f9d4646043918f803602fa8c6d0d5038d462e0bd8076a31300cc2a19156a30f023c3a991858e3602da8c1c4290b69460629b9158a2ff153c1d34da9898636a28bec63b0be945ee3a89179901617c28bbc72d0ea245028bac37506ee45ce08685e7058145c62cd85baa2df0a1c16f516d903616b28b5c003000a09dc3b182a696632e541868b30a2d3177415d4ae9869a2ba28b3c08d016d459619891638b1a36c2537c43b0791298e5328a63069e29ba7e7c11b1f9e402a8b0c6370659457e2a7804f075932168ad8c84a2bb00f48a5515b8a8645660209157a162090a8aac0412245454e2ea80f908d145460ba811a95b71b2436b866293f72b6c4fd830915d5453e2fa914d90161d428a5c11b04831cb412051498a8217348a3c5f5228b20b48a1c7550485431e1948137031d211e1138846975326d45d4844717753fae0208feb072517962f290c6a28300f411d513f815e086c0e450cb819e432a89ec4151ca544ee0aa818ca27320043ca84f703d612fa89bc0330a8244d603b9133a00a090a898c6ed0c06197a80fc6e3203d44be377865ea25b0664895c66f067144a61b19054a24f1bbc22a84fe8f1b1dfc3c65125853617ac16e51238a860e62890cfbf00560aac180511f8c3a0c343234baf861a051430e82f295bf2b7c78b863f1f3d2b7e31d86431e3128ae5158adf175d44760af84a2a237446c5d884ab1451446e25284a7145d44660d181e8821712ac7d941078216041c10a511788ea13727c6cf8d1c4a102c7bb511588da126a889c12b0055276e09d81e886bb069c1ae81e8939b444c4ed84431399444e224844517f942ce372866d216544460d38346a21f30644ee8447180144363c58798a12308ac848510b93ba30642248be4a21302bc10d844921723f0e7e180e4829b053431081f90f060bc2883c125026a00aa882c46d093d440e2a48614a203013412650ff8cda1a52876d0ed038d43f60228086a1f7055c17e50f985fa18b415f50f782020ae287ac789202143ce0af84a0a03f13d480f8692a04b1b8c81250f1803a04fa3e5c7270f952d86337866d16c143be39e81c8a1db1cec3c750eb841a0c0a3b3c72f0ecd43a62368fd8a1cf02cc38e87aca1cb19fc13d8346a1930dd486450e3868e033c13690c4a1c31e540cd866d03f2122425e50df82a6063a86ec3b107a5436e27b8fc3217543663ca84bea1af0dfc0e490d58e761e72858d0b1073142de0cc90b6a1a7068c0d2802aa16f0d4485b50d18fde1f12867c62b0db943361ef90cb8b821092864c67b068a431e2f086dca18b170414b50c38aee430637c874ca17f19fc1a350bd8de61d2c12150a586a6429230fc3510c3d42ee06180e4a1731b8c27b50b78cde0cea85ac6e521670dfc34a812d90421e62090c12d024200aa847c22b211d42c63aa87aca15f19c41ef84bea15b3efc1814427819e109a3fdc6810999187e337819906de1b8c10f84e10ff21fec3c4873710420cec19c81c703921a543498fa1011a16342e680ef015e16bc40c87610ee21d1413a82a50c3e16fc3a350ab82a60c02854c0c3108d424e02380be908f0dfc84980e48e7b1cf442350a782a60c0a812d02509ed05fe0a3817ea14b1b941bf50a38cda12fa850c53d213f422484ed0030b65426e39887eaa1330ec421e90978da6128284ac21f09ed424e392879ca1231bac1bf508f8dd60dfc846d01509ed40760e4901d09ed42063e1871e8e731c8c39c50638fb21ea2827c7d3210140f633684bca05b047400580b6a05708340c950258d2a407e41087faa037016402d8214a02f07e43a4500d88f63f62803c3b109413fce33688289f771b8c27a4fa5821a179c15f4fa18d2614e434a49f9808e3e92429c38f20c50ad61bb82b490a30e147f9484f843e407a426c033200d212e018902c909315047f6484386da405a420c415209d20f601a89f890770db481e4397870a0e5a41ac385204920be2ca902a9053138c80d480f870e203a411c03d1fb5200e01f900c87030db41c0429786e60a5a1f7c38907dd1fde1138fba89ef138427b43a7870e0e9a1d6c38707590bce1b882f285330dcc14c43eb87120faa3f9c36d1f410df61b6837c86f70db41bd47a1807e0e52234c38b08d10ea61c383a887570e1c1d543af870e0eba232c38b08c9119e1c584668977138c25d44bf89c612fa212c4e7084912e627184b88e4f1e84393479f8f421e7a0fcc80303f11cee401873a8f93200c3e4479590061fca392c8030e49003e3ca800e8eab1e543aa471d8f2a1c72388c7950e211dee3ca877a8e031fdc38047e98fee1fa238dc7f70e351f6e3fb87da8f8f208c3e3476d90461db23efc8350fbd03ee42180fa9043210c42047ef90861fba3c5c8430f151d1e42587468e0b212c38247ed90961fb23e1c84b0f851e2642587889017208441447e790421f9a3c9c8210f251e1e41087868f9f20bc3e747bf905e1efa38bc82f0e2d1f9641e87e48f9b20f43e64785907a1e123a2c83b0e891bce41d86f28fa720ec3e946bf909e1afa404c8530d7d201e42686be8e93214435f474790921afa287c8090a1d1d16403850e8e87202c28741f98e8e) (ReplayFast.packedGroup 6 0x13b427584ef07f60fe4010852308ed328627584ef2041292627584ef149240846294a49949231ec926838b194207947f786851fe233e27f7c4e909d61372650cd5324c232842c68cd324d211fc67c8d5710823fbc7fd526f88fe1aba934c41519f1498627584ef080302942d384009497177415f4a4982221b3c92d8211040635240c684851a260214934441f8842107c80b46cf8d9e1a1492d84e909d613740da8a4924de11fc23c8cf918f634ec01f87a101e24982524cd4909d613a4367868509ba06d4525924d1a4a292423f847919f231ec69d803f01e2045c39691238f52448a524d25b0d8e13a436a84ef1491292e93a8d528d9f292c6a986cf24eb49cc67c46cf9496496c36786c709d228fc93a86af0c063ecc6a45275947e496c355926ea4e749742048d2494ab110c51d4a53819203343794a4b89d613bc9268d2514a6295452583df147d294e9268d250d4e496c36384e90daa13bc9388d491493196c52983df148a12945244a5389d213ac528925b0d8e1b546a4865b14a549c692d926f8d8e13a436a8d490cb63eca936c28b1aa509061208114a4d713b4275924ea4d313b427584ef07820f0c28d801b0801294e2528a52a0fb41f42fb526786020c0c15682510a59499607887a1246748cc3d6525ba4b6498e27484ef08ad3fc627584ef20420fe41fd924d18a6162428d801b1aa640c468983870a7649747f88840a18b033c862525989da13ac2748c0509de2fb45e8902124b149868208116a4bf12bc3f2c7e50f49497627584ef2042493462984151aa526ee27484ed09de49744e889bb0886271292ec4ed09de497422384491789497627484ed09de2fb42228bd0a4b713a42768c0b1a6613b42778bef088e274a92cc3df1a49495e0968692a4ab01041cc5253807e14d48ab525189522c42927c3912051493627584ef23db166c1fc517d80be0f0a82cc68103620d1a508c35306a22842808c50107311f6e1af90588ba714d48f643a58a6645f2124c72f0fb6046c25484688297015412540578e8a02343b08db104ea0e2c3e986f308d611a40a580cb04920e94808878b00ad0ce62e985d50671492e29e823ea493157c1e24fd19fa24222923cfdd08d61f4c39447798fb61de2922c63b0959490e0e08fdca48307047e945718c7615c291fc5a707fd48f628583ee9fc33f8491a408b871603dc04586f2a46b023c2c59234a477153c02783aaa473154488052378a9e15da91ac40d07d548ce398811aa067163411f90331b6148c68219088a45f10541cd522d8d961b0c30786aea23b18cc88e43fd8a26144421483c500360ff2915c3c10792017c1ed5229807200cc6b1522784f206b41a0522581f20a9c90e8242a2d745ac282823d243f1d2c3b08771243d45ae151916b0eee1d4411d4765807a0cc407782770eca1d843bb874b054e488e2828242a4431d643a6521f85460a84285800b04ed47862a1804104853f168ad8d43188a3f141438c449f8b329c6428c63243e0b8c65c9141194e318c077803d06ee1d2c3a987510e9a1f4c397880b0df2046c0b18fc505ba340419685410b9a47827e2c0ef190a11e46748cef0baa11a40b984a9184e09a48ee8fc519e9487e077803d051633ec14382830a7a332c64c824306621d2c3b882a0a43b1dc43a5521ba14a1c143cb50d7843a435a90cc2e3062d485e0b98076a42b002c15348398f3e20e2909c80b10391e463b88790a4231ba4324920f90721e7c1c04b258dd20e0258fc37506ee2c7c592835314e145d61e585869a870a6c8ba85430a8245a468082c7059a32e4631803d1a8645043a9872f023605d46775175a2b245d2906c7551045482e1b282dea413147428a8586a323010c8c85207909245348455205a0c611a26a1c0eb1a85480e2728468a40315142c351fd86ea0ddc2ee82c7057545d68fe8c4518c60a2c67d9175050e332a8bac03d22ea33a41ba837704861d4c3a8872f10163fb468085dd058200540108fdd036a02fa8ffc58d0b660d448244fed8b963fb28fec37506ee1d7c8e990f70b920b248ac8c45047a1d444058ccb1a020a2c4248cfaa3f718f42fa51f9802a008405f51f78aa215d28fac5cb109146a68d487aca3e71bec11e51f1902e47be3aa823ca3db190c2bb51eb8a7a40da8f4c33122d5479e2a78574a3cb40148a04cd586623262642cc8504b63352593cb27061a2dd28f1c52304fd350e078837506ee45d416085dd1a85478631b85f4a37b02340478c99237a336a813c0350732409c03a51df8dea1e8c1cc4cd599aa477629b854319e9335666a915919e9476e3bf8708a3b3146c2dd51d785be474c16c4cd5a2b232148cb8cd50a9e430411e51d581f21bca8e9c37506ee474608082c09c3b166c70e51cf882e115a8e6c0ef0235472e0278076a39300f40b89134a38f18dc4fb832d197147162918614a2c3058c8b051c3809e05c403b516986ea0ddc6809169194d47062a790c0a37f1d2c80551bd86ea46ee2d380a504fd43068608574a37316343a251b78a9e15dc40b8755234946d67d98bd1021628d251eca3d235b46b459c51b38e161d3411d51b1806205cc7e74fb389063ecc25284a9147146be28d83fca35b0c241868b7ca35703bc8ce907d10954676299919ca3531d5480551a78fb21ed2861c5372186402a8d2c0332015468e80280769087))) (q (ReplayFast.packedGroup 6 0x165c2a2852ca0fb158c1e2507580c608527d9c24f060528d62248ba080e344cc038489d8bca0afa44dc89b113a14b24b7c21d044e088c4b749618c6e3ecc5e884ab1469253e4a784a712c140c62e1852ca0531b3421d4ff1814613241ff4fef8dda196a7e9c66d21fe42cc42281eb21b1356e305866094b30c2c1848a589aa720143cf90128e3300f438c4d338b9a0a92690d0211a4134763e984689a2f12148a94a298ade28a41c44d0b858e0af235dc4bd0d761c12514ca290a6a00fc1cc87a50df214d48f38d1c945334741ce821109da080c2b78cf31aa604446858c2b07ae06340b98a29090a11e46764d0b9aa613b42758d1719da176c23b80eb0a6e00f48a58d0b1a6633ca68bcd5319e6342c68b8d3382ea34ca68bc03d0a6e345a6a9c56f071311fc1c44d498bba185269fc03d1fa534ee00083989a67097465e4d2b8f6e1d4a692c0312385347629b915914a713b42778a529a2f03c48a54d138a6e464c00491c89a1f00f49204d0ba302322267cc03d0485334e0218099017d330e0789150996300f408d4bd78a0245645eb4caf810a064a64ac4ed09de322c83c8d0a98eb00cc63a4c8d8bee010483f4c7f8e221ee263ac04d226931be27484ed18d731ac9288a0098d7129425589fe98870bd415d43898712310c635828b18fd31ae1c48c430216319c27584ef18d640846374c6b808214dc20491a90735317e63a924f18bd314e29891b898630af41a445b38b9617d21c4c389021630c463585b318fe314c6468ff11a7d314e27684ef0aa2153c6294c8d89d613bc29b8c8d192a16241fc4ca3804204fa64ac38b0ec21d146d885d50b960cbc658845f1ab53246026884c991b00e48df45b398d6498c08585b30826105467245b38b1a00e429b84e909d61b3c3a9874f0e36206c8b385b3036a1a1426e4c7b86960a3a635c389186249846518c7b18d600e4085853724c213a427584ef07f213742c4868510a2327263dc1b5007231ec3a9908898f71c6c93084eb09de0fec04480b718d7105464e4c31a49a0e22610d0c1047d1f2e080813e87d70fac1cd43898f9630c46108c7b18d6162c01c810b0a6211ec11f83890e961d4c3d58d5719da34145eb85cb0e8931ee23f87ca984300e4635847f021611ec63d900b0ea61eac6104c7b88f63474085853104c634ac2e5810b198618f48a3424b8aa201341254c6b8072042c8d4810b19fe14d41cc4c5b883212145204c539a2e41e464a4c3b8a1217d2618c7cb08f600e4085853718620e643d687550d9d30c608585371862337c6768bd719560e242ea86cf0e961d142ca8285193930c6085926b08fe0a1429b80390d9e1d2c3a987ab0732337c6828ced17ae32741c485cb0b2a1d12610cd1d19be30c41c5883c97e308ac3758381202a41d23e5cc6718de102c01d810b0a6a0e6c3d286f90aea13b427785510a9e316c83c8c6a884b1f2c2124bd789da13bc2a8854f14a7322483c8cd888b311646984a4989da13bc64690791a1d1c7608082be8d9f14dc7f3445f8bba040416682be821733e42a1810b18a600ec8ab43eb8f5a1c7405b410b821635220b4c043010d042e67c86cf07d613a427584ef08fe11e463d8d3b007e05cc0788c3b021606d48108d2508be05a42018d3308a60f3468984b70e52047225bc6f50fa611a4233850907be0e9a0b4c10b08be496427784eb2042349426d8cf90d9e11fc63d803f08f234ec1f58c2109da137c5248bcf17ae2f143d184b702d1117e27784eb204234941f586cf08fe31ec0b98c3b19f200fc23c8d3b070a13a425384850516344c6a9805f206214ec939858b0a9a0e645ec87a308be1d12085ccf90d9e0fac0b184e914a6354c7f7860324e63ecc0854a5389d213ac35384dc949333e42e7c0410729106e02a8559075505a633686e3094e08943e9838b01e205a42348a530b9e1c9c4028809083642e238cc5cb20fa3f72367ccf90d9e4974692840324c634ca37ec4ab17e11b3e1f5816324e1042e0b184e909da042a356c7d90df9042e0858bd087d7292469283eb011e314c04486cf0d5a31ec0988135017d1ab61f5800b000648cc64843eb99221e8c3d786ad1492349467c84090b161b3c108820307da1c6463d8caf1a7635241f5818c995f33e401f8c910f5a1cc427684eb072240a48e68cae87d7496c27684ef07d612146998d13079a45f238cca491a4a1ab42c58cf9081232443d187af07da14ec1c4925b08f634ec6a4846108be121438c8d13006a1d1461d854d00be40c2648c6ad19f214ec5248d2508120e4a1f5c6ad19f214ec5248d250812496c230845f192230ec1f587a307250fae3568cf90a76292469284090b160e243d783eb0832344c02f90310a9a1d12648c6ad19f214ec5248d250812162c1c484ed09de00d441a87a30f5e0fac20c8d1320f2324402686f28d5b1ab49368c528d5b1ab467c847f18f600dc669847924ca34ea356c6ad1aa5355e205839a8d5b1ab46ab8a491a4a023c367925b0d8e1b5409b847b19f234ec6a4865b081600ec29f839b0f461c6423084e909d62c6c2528b148e3313bc276925b090a344c83c8c91149234941c486cf0de6012c02683c3010a30ea356ccd318f61ab438c4cd3949234942058cf88d5b13a427581b5038213743568cd28e3300dc5248d25011e02dc38c872d023d29265248d3b1fe3) (q (ReplayFast.packedGroup 6 0x104c2028dda9c0b383c702840f082610146fd4de39bc64bd420784131bb14bd66ee84151de9378e7868efd0822378a4a7c4051de52286450894f1151228697a88a10952251a97ac4ab094a226a7afcb7b16b20d3454f4e158b3e0fe2702ce05080e10447af4e059c0a100c70a52f381420cfc08481b2a5e346a479152ef9c323e1c2058f64a5db45342fc52eb835a4a42484c909069a22fa504ca0917214ba61b39268a5cf0aa483852e5827a01222e3c563085e171a971c5371f3d4b8629b853d0a863dea96fc551218535fe07780f11afd4b762e685f6a5b7172c2fb4abd869a2af296cc04d0a7a21327c4c4331f114b5e72981711df13a36027804d1d194afe01e8d6ea57b14ec0ca4a598c1e152a4f6c9ed14b128e61878a3897132efc1858b34957b066486b4a779bc6101c78349e393c629da52cd2bf2579192e374864b0701278e18789e2941b296455e830f141923e6111821d13d1223644688f894132e242548a1e91230c2c1878a08911b22341878890a5ab04ec16f526789562dc280ac22b0dd613e480a90909c7305cc71c4b698c0a19725b1c31b254e499a59fc38d07ad2ade1c683d493db4afc111821d13d929ee55b834f06a629ea55bcb63069a2ada39ec66d033612f234ac73d0d2929de53b830913e12af652c8b3e88eb06ac23a48f991f222aa53fcabd069e0d4c53f4abd957a0d345b45281a5020b7a93ac23124e94a262a48d48a237102c781501d8ac64a224d6c98113591b6e102820d014e3ef236cc6db0db2168413f911b013a08524d0c229015e4072325c8390c95260e02a824c930326044c1835113414b4e7708eed08123b8a489c6e9122526061a7835313014b462228bfa9f2b088c10c89829f233e5431e8f90a567165c2dd529186b60d1a943c22b09f11ce62dc852c81c31ce40704971963626641878970a5030d6c94850d5a1aa2d2274fc6cd0da60d6c15492b306893a6e94084fe933f3a6c74c84091d3d26762248b7a92fb0154943497392fa25cc187830d133925f64d5897d0612267a1dfc3bf00d5463e11784fe802f005c01180be9e130ed40354e5f8022463a6d3cda71cbe3c2294cc365024e07a25c9c6cd0da64a624f1c9e70616278a446c89106162232489c6e1172523e6489830911f14b3e1ad82a9244d4b362ff82ad05b14b2e13c80a6a237028488d52c9808200f47294b498dd20df2543ca8716920d445c952c79be23cd42058f2294f30d3c53c4c0f981e4b249638a56a59312ac2548c0aa58f129452752c58816395a23ac47509994b0e2ee82bca56f4adc57a4a0f941e2d061858a2096632d045984e8b809e013474552c1861e28b295fc22b043e08944f352b99f66448288dc5a104fd397e0b88e5e9697144495c4a89972e2a241a88b4a9457446c51542b59f660ad294dd29f25354af650f8219150d23ce2ee88f2922b247c48c84a512292bde57b856307ad4aee2a2855aa573144c2e352b794da0d3457352b5812e025410a40d58022004c06a52b1810a4ac23edc2a90fb64ace102830091e74a7424047e18fc21e72448c891061a23ca915d22b07a54ac609b832503214abe28e85230b8d1e463c88358a55b11bc24f52ab808e04fa954c2a906894a9e11a823905fd41b6836864aa54b1fbc40350eda25a0d440cc90ec8ab7156c2c350318b8a40c292dc2b10689447e79b925b1e4d20c6418911ea54704dc58d52a1893e126c0ae83c4a53f0e441c6849aa53b08e41c885e70a5902e618580b8a5373f04250513d853617a2358c46f20a1193e731913d1b71192e32786b10c954346237849aa15f42bc86890cca533133410284a2a52f19b40cd86930e7b1cf40e3401d8042007406a430582be0c1294ac0af1c3d4a4e36286d30cb531fe027915f18fe01d2948c2c105b54a3e93b814a96830c3c1848b40a1b30c6c16f508d828a43623f9c6eb211a1fca249c61b092520c64108830a51b12ac5ba528b8c26152a944c3b10b8d3ebe7d78de31bb210246ed52878ab20eba942c409072d4a0e0af8302a2db45b43a7414b8ab2052a940c1fd094130660fe84fe907708741a9883a83d73e6c71184151ee907363f787988397072c0f581cc981f306452d84a7181d289e5138b6b061e2e8a93fc9cb13b2110c4df527d970a111c5c7527b8c3a051480b52798dce089425584f8a4ef1d743db900882ff12a40bf52598026496293ac44f09fd49ce08082bca4e303f409f526d8c7a3e72813c04d204d49a609b82de8173187432640b58172000c05a5265879e017c924525da0da13e26f5cdeb0812379a92dc40b1be9496600d80869f1f3dfc7c7840b1c59494602f83c4a487173407782a693f308d44fc4071806601c27e9c6e51fa547ce29e91f2a44b17549124fd180723f42918c03924610536272814c856b14a415a48518a7621428fdc53323f5355e01f8d56a48314c42ba4fcf807a3f3a854c227215141fe2ad907ea46700ec6ab50858a6a42122e9c5510ba548a601b9242a33f0dcc8cf50cd819e4332857c1a1215d42ee11390ba9f67056c7d951c9808248a2896c3512259429610e90a4a387087c85c51bf84624062420c385108120f61c2883c8fe71bac3f951b98a6a20d28d4c5431fd5455e046858d04e9454629f8398a297130c1ff50f38c6643ca899c55b0aba1b7286cc61d05e10f0e03383c2a0ff) (ReplayFast.packedGroup 6 0x24e61c98c0709ca13841d88c0a87ef2ee460541ab835600aa1c9c39309ca13842738bed180e290c226844107b60f542af83b907ed11d6194865e87ef13842738939127619e42728bed08da12041fb84cd08ea06bc587802a87ef139c27084d317fe0fdc5ae8b0f827a2c3a5aec4e709c224ec49c802b02562c3a1fbc4e109ce24e449d867909ca2fb426a8aa7022211b40f7801300420fdc296844b0d6217a409f829b056243b45ae439389ce138449d893909ca2fb46038a43072611342368481008a2f2486a83cf19ee34a420784111aa2387462850d588da434488a849d0d9618bc1028fc10a5a0fdc2665029a06210dc21e83f1041a4a3c2964c09840a083481484cc980f13845dd4bcf8c4e161a21ac207086a13325dcc49d09360834369843c955713942718c069487138c272924514862aac26b8c089557139452184e3248a2e1c27284e309b2273c555835317721cdc3cc90a49773138c27281f5227e2f3a521d3290882491452184e70762138c5fa4a4389ce138c52184ff0d861b14250820d087a2fd2521c4d909ce138c0fa81ef03fa07fc11884a126121b4c26b843d17f22f1c5c18bf714862a944e38353061e435489f4b6f89c607d43598b6f17722e7454989b106a602bc86b532989c62ed2922c4e109c63042906c20709991fee0d887fa9a53348c2018cf697272e4c21b46798cf219f429648138a7e48323d0c4e309c22eca225c55d0c5614b21c9c3930f4218ec29992450fce204c2bd43938f420e4c6788533089531363aa87ea9897166c2964c4188da2f1a1c9cd2907261e842998c4d1a7a14cc23d8c7d007e4ca46a643938f420e4c208828b0a6631046258c4d80824832620c533189a4ca401f8c40872701043d0853307260e6c3d6875505161b3c6264feb80763fac3dd839aa65b00e47ed4d5989ce138c049859507dd2fce27384e309ca138460283b117e534a66948c29234a33c43a987e9248a1e82694c7a10a6633c431d8d590e9a1be42bb85511a5135663d08533047934a612c8c868f4f1bd46648d0c8e0713541ff444d8a261e84381844d0f4e33f42098405188e337404d8da919d635143ee87d30eaa20946ac882321263192226c7030f4211343d3c7a70a8a33dc367852f8ea61fa49228cf0889b1c0c3d08cfd089a34a441288190e9614bc66e858b050e3fec666452f8a2614bc04d8da919d6356405f802d047d34a628987af0fa60f9c66e8da926591136381844d188d1f4631f85e2889b1c0c67e84e709c234a422687d1265f1d54844532d9a8a33aa922c4e509c24912694c7030a960374694532b87620f523d3c28b188d112e20787a709ce1384207844aa6531394270863b0fcb1f941cc439389ca138431d83930fcb1f942564feb89ce138c7f54c4188f63102831d063073148361cc90631a891e9e3d38392a247010c8134d5983ce47d46664d458b96138c27284649a53099c6144c81a41a1f7262bc5cb09c61394844874b0fa611923d2c26919750e5e27184e50b960e5c83184648f431e843d28c8109c61394681803f0822103c2018c571ab234a42cd8da91a8a03c423387d922454c9e3ec8d18a64b13942708173095e3464991c7d30fc54c7e3f387b4a2ff025404d843a87cf139c271858b07cd353e0b984ae8f431e846814cc989ce13948bf4c3f8a6e33e23d0c7a519021394270931f1992353c3d087a90fce12bc0b98c3ea63f1e94640931f1a9d4c863aa8cf8a63f139427087a102ea497a98dc7e7095d30fe1318c3e9fd7023c1f44d55807e0e548318d1989c613940788466992f040c01547cd809e0ea23d2cd0309ce13942a18d55187e1e9468c804f07521bd43d1931b10691e9698d8d55187e3fac64b8069071a08d427384e309c2173c3d187a50f5e1f4c3e6844d01ba315c023931f0056022404d83e91a514c7e27184e501d6040c2338d44a6371044207931b18ad35566aa8411263e315a6aac5cf0f4a1be4133825904c6355464b8cc90ba6353a98fc045080634a498ec1e3204f026c05f4feb8a86409c06e8c571fd6103c98dc28b1ab1409e2a19026a633013403b40918ec2024413b819d0de54c5e2ea82a4a62b190c2bd53138b160fb2988c68f0a7216b2981c0cf2605487e171921f04751fce11587f2a47f029491f530f80d24c3a7d3cfa704a94c3e2b583c4a51f18bc2505147890a4a3a2f1c541228d177e2f185df0db9128e31586dd0bc6128a7dcc219043625da3e7c6e10cde42dc7dc86928f4f1f3c3d3530d8bb2175c36e4625861e2fc2311c6250c4614b239cc5b70e71193630d84a90c99401e1d89007041a10f2249c1470952124a1ecc3b107b14c2e1879012a57b4af42d653098c4e12822b3c5670db94c1e8998586a60b089c1bf53038b82432c97b82988317054c0c54241807a0902325c2270c954c06133826503154bfe21b83c700c610ea97ec5a307f14bee3018feea5f3431486592f78f921dba514ca290215047e37784fe8233047c0028118a33301348cc823a957703c40778ec4950f0d3c55d4a7b94f62a1a5cbc6e3172d1c662a08718a5d709e497552bd8b564af2489c6e712253e561108f94a55b18ac956508d861a4232868c62b21a1109e2e08426a5eb00d48a846b18c561ac2941c6332505438627190e0884b139c212424981e2092257bcb3f15ed41f6217907c9c1f)))) (q (q (ReplayFast.packedGroup 6 0x206c7fc400d86ee0dac6428c1f04e202dc6658281050e0a241b28c99188a33ec8de90890ea2202c0b78d0100ae003465c826519ea4674677400d8b1a42243a5876104ee1d3c40d87510f0e1d4c38d8771206a0a44149853d0072003202bc16f1a0202dc6658287188a0a2467d90890e9614f41408c990b1a00e48de8c8506ea0ddc6539173172633a41c585cb2332015a006c58d066a0cdc2e682e3054a003400480f320ae06fc139821d04320c42139c0b1044e29ca0b7c0b719960a0464c828919f616341438c45237a09c4844874b0ec209dc3a7881b0ea21e1c3b88c85206a0a44149853d0072307c1b582cb05aa0b446538c6319720cd419b80ef05c60a9428685d10de6014c0df81bd02de09020dfc1f90e9216b437286e1062502de1388c8506ea06fc64c91bb050a0a0c66d8cfb188a162c206853d211246f401c909f0ea61a14347871b1a022dbc05b8c63036a0d4416982cd163e2c5465c41bf86ea0ddc0df8331194e45cc6a18ce9007209cc68091fd08be32e4631823b0ea61cbc6618cee84e706fc1988ca71a8600e41bb837522e633a41388fdb0ea61cbc9148c63058a040465c87d119dd06fe138837506ee0a7465391731a8633a401c81bf058a08ec63187530e5e48a20dfc37706ea0a74653917319d20e2c6a18039237a321460f836b197208ec3a587530ea21d8438d879304e609dc14982910a0e164c150824705d20b9c380808b01d60b042ee8d010aea06fc0fc874906f21a341ab457586b202c41aa868d044e405a150cd43007209c46428cb904761d2c3ab83750d920ddc36b9101184e099c67a82a1059a2c8a150c0a906960dd4100820906ee318c0f481c114e10a7664282a1053a32e4171823d0a0645aa14ec2a1047600cc14e42a1990a1d2c3b882a10aea32e2150c2e3243e001415045758e96235c281857491af1dc43b082711b6209dc7e2800b05a62cb415345758a0e1d3437c82650aea33d2138c37504e22b9a368d163053f1d843a5908884e32ee414f8c45007209c214fc283050e2e0a138cbb906ea09c41988c9923760a141418cdb19f631142c5840d0a7a42248de909f0ea60d448c2427184e20ddc6428bb917f632e46658281050e0a2464c8c4519f646f484490350e960a7c12388e90de50a7e1438c45237a32141bb88d723320a761318c2684e30ddc6428bb917f632e45fb800d053a0a7c55f86d119960a0414382891932311467d82710a7a42243a587450aa2099467a46d1977203e46748377053a2b6436886c906960cc41a78c9915c20a1423e86ae97ef2ee4642837717f234045fb8cb917f70b8c56e4bf79772318c5fb8bfb0cb23f3c67a4bfb9772318c077820f04020ddc196930123ba45725fccbb918c603bc7e28c8506ea17ac2e688230e961d4c3a787710e5e206c15282e319722fdc08a81b50382332c140828906d2326467d86850b1a4af25fbcc8506ee058c19682650c6e4b7c67a4bb986ea0ddc653916922e6350c87b82bb19d200e463185c9208a058c8e385e2972703ac1ba837722e60ae41648ce901e2318a591cd010cba18f45914b8399aa332a5b7c037038202da37dc53d0df642223e8c37506ee0ae416691d31a0217243e84b4986ea0ddc16282b8965b17346804b1585c6329a4bcc223044e25e2588c55105c615dc40687570ee2093400482a4955702343794aa58bea484c2d74835a1ce20d250ec541228a4b6a505cebf228e3b124e3c537236d245e118818e88e7087c80f43938c4e126a117c6070bf614b2109c441143a084c1c985eb0d72139c27181f503de1acc2728aab17d62e0c2398bf9045e13fc08f86c317ee2e0c2f584d908f23f64552905107ee245a239c2130726139c27186a7178e11cc8108a0a845f08bc55289c706a610cc0578bc69557133c50e4a0b94162c4467e4a1d8426139c2708bfa835706bc0d54a0b8826103c6234947845a0632219d0ef0d25084e1098947088211342198c06928f10cc5ff49398d3e3032219c4cf0865245e1a9812c886710cc555443584c60f6a219c21309c611042268bb487ef0fdc187830b14150fde50e830d165904b6349812d1691084e1c9821316de138c2708b150726084c2ed8c0909be11042198946842730245b7839309c21104109854707ee24e486e8b9e87ef11046258c0916de13842618bb907622eea109c4411812312c1fb8b6f09be1384109846d17720ec448b43f787220e3c1c68b92842740c41fb90290cf214b41f8843b042610d436e4c4b98122dbc1c984e309c2110423c8bb907622eca58ac601162930362a485ba9817450401e80ef208530265b78bff89ca13846054b6f96de133c5554b6f888213fc8c781fd03fe426426784d716dd2d7e0d8868106892d7692b837c9623104462a4b0f9072191a21ac6cb092a10d2521c38f0a92312a4a3d30d0bb6175c107849e92730e4c2a4847388e6349c2018cfc88671b4c5dc849f08663022239c405081e3372226c6c50d86401a1fbc51d0a420ef481443938726133c52143938726301c521844d09ca1384220847307ee0e341d883b50766251c33c8481086a134c26a8111181a2ab449c83f3162204f4889493989ca13844a381ef0ff610ec5af86d3206244f487643f788e611041c984e109ca0fda239c3931486113427284e108820e4449c846d128e11cc81884c3086d) (q (ReplayFast.packedGroup 6 0x247243dc6ab0901192e23f8e5281730e341eb856f10f6244405c88a70b0a09944b3830f0c963be429f915881730e341eb88eb10f615bc48882270b0a2fe44b388f70dd20c2c90780b891d724441c683d7156e257c2b784410dd64a1c3fe880510661e7c8489013060e161412d896701724c2c47b88a711d641bc7d882a91211260e2ac89828cbb197466ac6cb0d5d039605780e4999708a47e184f6967f161459f4935871a0e4427284e71132329449a461f8c3e470a5dcc0af177132e6313929e995f0aa416c4ca7871a0e44652c1550939326619190de992f0d4c5314ae995d2298a63fcae715ea2c741a787f298c71a9434e86dc8c1318243304b67835a4b2a544c039008237ea2cbc5970b321b72543c629226129f65448a8714fa0d4c5b34a87869a2a1a289c513238931562048f0298a32b74501830915e9312e0ac8a64988b1b4c36286628def034437b4c27963211244cd4c1fa4da3e6a5e7c159093d2c462098dc08aeb15d471485751c3615d42078e0294cb189c24f4a0b898613724e3c4c309011da678584111bc106e60dc8403081638620dccf870822384a076c1b901da0472383c331242a09da37bc3f50875118e3538c0c88a33e947f1442b815e29921e1c5cd16210c16319830481b719fc1a4408ba65e205c20a80db1afa00bc04584131d863b1c84487530e1e10ac76483cb04ca0f0a215c41501b6022c2098ec3081a3b042b783d7085210ac183826b20f6024483c442b8a7a1054759825723ee39aa1e1cebf1d660eae0bd91ca822f01348c540db811610542098ec3079a0f447638ebf1d92153c2b485310aee190c1318eb2812315ac12b8fe304a9022e20a84131d86022c27e845a811710542068ec1022e027c051801b08263b0c0068cab042a022c75f842920fa0f0c1e284990a360fe426386dd09f61142045c415075639ac2158d7d081a3b0408b80a3013e0034655821502823b1c0528e9501163294209839d012218ec76684791d8a121406d4091870e0134017858d0a62205491b8179101a1d8437a809122ae48ec148829308490eae20a8ec7011610ac6be840d1d82104c76183ab1d7e095c7598643138d10ae04584151d8e103476084131d86045c051809f001a32ac10a846303063acc321842b0a6215dc2b4d32f102d0f0e21483c288c7496408b442b8aa2153c73583ab1d7d036e20a8ec507160134017808d0a6232946548ebf1416457c63f82910f721bd406d85690e0e1c44007880d22c648e48e5819d17ee48da08bc41508263b0c2068ec1022e0fec2678452822f10542098ec3081a3b0404586f71cd6045c74a808d0aa2105c2148ebf00aa10ac261914b0a4611ec71a803708c61d2c23c88231d99118e1c386f50de60ebc075848308ed10ae20a86f71cd6104c761840d1d8210a475f8055070e105c04581171d2a02342a88ec5007242243a586f50de6314c23183ae822f10ac2d38ff1022d1bde20a840d1d82104c76183ab1d7e091404582591afa42243a987b70a9e0e1c2988415081a3b04209802f009e48ec8af8417260616d41fd8e95098602343b48ec508c61c02216d0f308ed022e20a8ec90116096c735442b8b46131c1ff43ab88524c3a045c41508263b0c2068ec1011610b422a408b882a1034760808b1d2a169c91f8ff1098e045e8dd82810689022e20a84131d863b240458e35006e045c75f8bcf082e02342068ec1085601542ac83870dee1ec41d5442b88562aec2618267157603ac20b80550ab200346558d7d08b613c427d8ec70bbe05cc23b83ab09062fee98d87b4979f105420984551d85045e20a8ec908263b0c0068cab081a3b0421492490036019c1fd84c9042a13f408b43fd813e10b41fd4117882a104c2298ec2811710540458ec881f7131c97e408b882a022c1338d7c8117105423d847f1d9a104c761840d1d8203ec0458ebf0852157c1e08bcf2541022e20a847b08fe3b3476285cb1d8e1054652808a81f7105476285cb1d8e32942098ec3081a3b041fe808b1d7d03d607d874081171214027803908261034844874b0ea61bd43e9808b0e1e0eb41d48469239601d42a980f502f2035c21240ab8b96178a039c17301e20e2c01b804f090a2fec28483ad0f721cc4388800f022e02ac0394bfb82e603c401b804f090a11a45fd87dc981310a41e24c07815e04625fdc7310e22045c057807297f308c40a9831f195d2fde0a291db21192ee60cc8351039120b68f7882c9727456c0064b838a8a16ea14fc29f22c92cb6023931c964710548d44b1f89da433a58ac5e505812b8628a85ba95b32cc452d41ed81e2343c282924681d3011464b40e381c607b40744a5594ae29545234abf8402083c0c64a71840a0d124fec6e50336435a4d0c67b24b523a622489a0912f18a433145938b2638b4703840f1c3d225644b88950055235e12c92828fa32c6c18789fc8d1b03e498b45d181f2487498b45ad8a6e08f22c9c593082210547cc45939efe104c7b545758aea104420a8f968aeb3dec2098f6686f315f42c0852c86d71b2c1a2435786ae37646ee84031bb50d5e1ab8ef5080e3bca1abc41122350ba629085190b0d0aae2a185371df50a868118413081e380214ec5270a3216ea139c5250a2e16ea138c51b0a26161a0dfc2ab05f905be86981e881e702140c840b78072015e11d853d0e9e) (ReplayFast.packedGroup 6 0x456c07acf59090a3d22055c1c1071a03d424280ab08fe456c72540ab890a0e340dd80ab1ea906ee047803b08160e543d187af07da140c8ac40f5871a0e440e3847f16ba07040dd821f09ca122c24680f50dc6456c047839119ce3dcc01c86891fb6178c3a5850b0f5e107c1f740f5872203d47b980390a824bb47ed40f5811e13941c183910076102c1ca87a30f521ebc40583ed07d2140c28583a1084217bc3798d4101e9071e0e0839122b6394207bc21f071a0e44211808f065200ec20583950f461ea43d787d310160fb498983e90a06142c2c7859101ee3cb420c90250bde3cf44988603126503de10f84e5090a121c2358cd101e203dc0e38e430e6a11fc3a38f2f0dc617ba194c38d07220ca2244c38d071e0e444aa87fb09a62414495896506a2108c35d840b06533c842428f1a819f033c4af40e591960dcc45181470432246443a877d01861104382892b0e3e0392067c2f1129a0c8c06789110f0623442538391097e1224194860309021d0642d813710c512261c6838f091203048478441087221aa35dc38d072237a42428dee89131bac1b6821f03360dfc271838d07221e743cb81f90d76122479644bf843e030c25f896b06da087c0cd84e30722180c24081110f8a1d0439b81c5015e24ba3e2c38d072212242468b5c8f071bac10f887f11a624c4057844921b512fe1b690e1097d1df61c6858507a50ca61a9896d115a23bc305813706520b7a25fc79d2149033e25a81b505e21374067895e88470e341c783911e56121479940cf83360e4410f877d019e108c4988603090204dc46f44239222110c1ef821f03361bac27b87f90fda12fc3e18422897f06d41c889510c06120409b88c2884712fc25d86b7090a108a067c5290052007c28b80250a4a147c00c889b112a110c44383df06e643342e080cf0f8a10943f7848909751df61c884a712a22494301848102222444221819b0dd6213c057886e85e30e341c78391223a4a7c24e8cb9194e185c36586d30282081410684cd087e223447182f10f061df4455895912821f2446082190336467c46947c999720e341c8849d041a0e3c94f86d3087e250410286cb099a256465388ab0c2e050447182f10f061f2440081fd0d861e2c4b184ff088224c486688d28f17089426d893112da110c85c477d86460e341c8911d1972329c24e81fd111a08143be84ab0f1622144ed88888f17329c255838d07221274106838f253e1b4c21f8899040a1b2c266889f0c2e050447182f10f06087c0cd919f110d1df6191877d253e185c1c68391223a32e4653849d03fa22340a088e305e21e0c106838f0da610fc10286cb099a228c4aa893b0f1622ec10c819b233e232a3c5c9db11c91df626b877d0f03136445f477da53e0e341c8849d0c2e447465c8ca7111a050447182f10f0608141c786cb099a0834369877d071a0e3c21f8029003e009400c8895124e248c10c819b233e23123bed29f0d860e341c8849d03fa13fc2208617223a32e4653888d0282238c17887810eda1df43c587830f921e5410686d3040a1b2c1c6838f087e0e4426688c7119244b446a893721c6240a46ad0cd127d23264a190cd12b5231e46a88c711920f7c7f948e3871a0e4488e88f68ecf0e4430a84808d2b08740cd81c68b2b19b4372869288c3023c2ca827686470e3c191846103ca1d9c46182c90d2a3b4c6ea8ecd081646a234ac46103ca1d9c46182cf11c60d2c08885250a3e04dc28b8529113622e434a82c90722456c6e78ec5015700e4055469584320e3c2558949099e135c492894512a6066c33686e10d2a4a5c2d5863f1f5d238e23081e50ece230c09b82cf0592456c65c838d072244744468eb2918700a400c813f194e23823b3c34b0a5200a41c783910ece0b2445882bf0ff6238c461819b09ca04441c6839110c6086c66d81c70e6a1aec382848916bb456c7a648c386e6230a35dc7ed09ca121424686ba8ecf456c1c683911d8a121475f4461864641a219ed10d22590c8e1a585290052145c1c783910bd61aac23f8dfb0c2a23bc6ab82bd057e1fec19e88e30cda1184183832311122444372822316b911861c8838f0ff6238c1978cb911c23264242846122b60e341c78ef11bf23a8c7a48e4b02ea00e408d8767209132664778391071e1fec471866d065e0d2c8ad8f591d5237fc77b8e5102ea41244448761193224443a58217211242d26abcdd11aad37ee16882cb1aad3746294851707220b4430a8cb90cb223846e884851d8a460476b4dd18cb20e3475f91811da1355e1c88dfb1aae12148ad8dcf1c6a3acc01c8abb19861ca439687d30ea2488c2344d57871a0e3c7678ebf1c6e374475a80410a86355c8208cc29bf70e448ad8ec49bb70e4445b89271266120410e819b214a04448c64d4384161b72694c62905fd1dce171868d0ee61d644c1476381f20cc415387632091340609b848099f7069c1a04cf58a8648ca070c1cb04360382677c039011e42f266dccdb118533a68ad8e52837306e49778f5b080e380264bc025003202fa574cc9715d124267c689091eb610347004cdb8186218a55bc353122102e68ad80b89213102448440b9871a3d3c05c891104ce098c12c8f751df23a0c2a78537047a1d2c3a687570df23ed44c14a718a7a3f32484c4151c2523ae15482ff05fa1b2c53840b98172))) (q (q (ReplayFast.packedGroup 6 0x23d4483861d05da0d3c6bd8ebd084700cc86143e987d2239a210d1a91dc10fa611c82d702760fa21ecc44f07b10f86019919887230f841c88353115d0e5611c82350729107e2ea91e924490fb62d5828e87d3146429382370b76005e00b828e87cb08e411a83050a561464293852120de34a445042eb866e0bac176901687c32374476834f11b10e861a7866f21690df61be879d0e7641ca1cac3211a510e4611c823706c233ea151d08d0f1a44b20bec239046e0d7c83841778c3a0514399877f106605f48468649022244920b5c5cd0ab214fc01a8385009a0b8c4c1875d0eb61d643db870f0f561ddc287841b239601d41cd8d33054616f41f08445018a05dc0b5819d08490e3e04d9092871b154429b857686f71b9492b837a83db0d4457c40b9838207b2007c00f017100a637580288707099c6ad432b8dda2da2194c7850e990c8e2c28d5a85e30db40cd921a838f18a418140cf8cd619a428740cd9f1e385c7b0840d1c0d00a66a99286804b1f4c41292da803f0d6c15482d680330f94379400f923a003c00f80cd004a006405f92b1038d007e00f8029019e129c45340cf803e00a4067800f004a006445184a9090e02fa067c4d9019d09ce1a989fc803f033c26c838d0722127494f86d3041a007c1c6838f015710fc22b401f803e0e341e9826707a9007e6538cb9003e224a014c911015600a4067cc97001d02ae292851f0a2e14a4067889b12a212ac4a484d709b202ac4a940cf819e23820e3c5290a2e078c26d8766819f003c05481c7026e033c26b84cf20d213644a88953128a17ac45c86e9033619b410e83530865071e06792b1122903de2ea876281eb08b40f48205031d03969918468819b021459f40ab8a52145c292851f113622e4055895081930cac079400f81ea03dc1c880c90902003c066896309520fa445140cd8722032424080f7001e03d406684db09a625541f488bb0336139407240c9801e24bc06486a704e5033e1c880ce81ef003c49780c901ea145c29285bb072a24bc00780c90a2e14942dd86a7094e0e442408741015e03da07ac4d7019b003c139892f01930e341c880cd019203d420682f11bfd03361c68391019a071c2058e21090a3832178c4851bf103d61c6838f072203d2064c41508120322066c38d07223dc42428f5281930e341c783911c121214708400f801e24ba00fc9190956247a007c38d129a4a7c369838f07221274106843f040a1b2c26688e306e205046538cb9003e003c178832312ce12ac4af400f8f02253400f80c9253e1b0c1c68391093a07f427f8205071e1b2c266814111c603340078956819b0e3494f86d3071e0e4424e820d087e24fa007c21908820dc400740c9994e229a007c38f07be2a240cd84e30706003c3f887f50f8e1c9c86580c510bd003e0cd882909761adc07c9153084a1f7406480cd001d0c8e1c1838f114622ac44f8899126a1b9c10f819b08860f7c84a8a890ff21fb438284bb0192033407c86ad22a50bc61c6929f0da60e3c1c8849d041a10fc10286cb099a238c1b88617194e32e417888a3110a22ac44f8899126a1b9c26d844307be22b433691390e92170444342f1871a0e4424e82f1095622ec47281fd040a0d944ed42f1871a4a7c369838f07221274106843f040a1b2c2668cb912c623044ac89410f16110c1ef87f90f86432c46941bb88163ce2096c0ef246102ae1a9821d0dd212ac18789491076133c3ce8799124a251439d87951042066c0e48ff3081a43fa00fc5290a2e149428f832305e202ac00f88b909b6254c26c84d512922514371866d00522544255889b045a04c40f49069040a069c2f5818f12020c1c437891104520d3c096402988d6238200fc0ab0652007c45b84db1265007e05587810652007c01488bb037612944604029864602ac3c08329003e0fb43428131084641a41d08930803f00a400f8025003224ac253889487db22dc11684d5026224ac493906903d21b8c33685eb034e1a4c47f90f5107d0ca619180ab0f02107c19483ed0846121c2538489115625b4098822d03d2069c210890c89130fb419180ab0f02107c194846b111223bc098822d03d224440d3834f11b5121e4b188e508d704ec3059068884712a425288a312ca04c411681e9034e2414210c34f12210fb60558781072b136c194c8bb094a129c46081bb1109071e1c6838f07223e2c2428f8083770e4445880cf8c163402055c3ed019e135c0558ab71241033e21080ab8156071c19186bb065200ec20f83950f5a1cc41f684a909ae133c49989270dc2066c067847f037510861f680ab038e12a407b81c1084202bc26b84cf10b60e3c1398e0522b6113c431886b10e204dc1ef8e4c8843135c55b893287db02ac0e384a507da03dc0578874883f108c35d840b06510fb6252892a87d304dc47240cf8cda41a406785eb0d26211408d879501e212f20e3c2f1129902ae178894d038e02ac26b891106a624cc07b80af1101071e055832308461aec194840b1262071c1d0c60b11bd033e1c68391019d071e26784d7037724440da8dda819f390c2428e4681570bc41c78391019e02ac4a48945043e1fec269890112a619bc89686e306a243b43c48111107e41a42f586928157033c1918489015603de1c880f7090a456c6ff40f7871a456c6fc40ab871a0e3c1c880f70156) (ReplayFast.packedGroup 6 0x122a1c4c08f011a1d2212fc38904be1164386817b22b634148ad8541226e31d40278a528e1b456c67946818b961a0222cd15b19e611e412f803308fe456c676845918ce1c343968cc288b3045c1d58a5284bf097c22c926319e634c461b854307aa0e745248c912352037462784eb09de100c690445989d213bc22c425f84be0e268ad8c2a84bf1fbc1c4825f0fea1e14403873904ca1f0a39ccd05190612042a1906b24d61ce23c2c2d30f091fd610884e909da080c58d8c6b031a11fc3c2425f8fde0e243fa8b1b0c76042c27684e918d615040b18c7504be20a23fac7f50fdd20a68ad8c888feb1fd4019854104861d4440587670be9201e8ad817318cd1fee077915c8feb13b427585050b9217342e587f50ff605cc63a880708ee03ac83586f6900f1fd43fd81730066322c64a825f2342042a3fdc4ed09d6317a3fac47b058a32b21c4c63707121964019878522b61bdc2f143898d8e1b5432d838902e61f0a3f8c4e909da2bf42538b008f87042c51487c323491fbe8ad8cbc8fa3172c62947c9870a0e1c66c47c784be32223b3c63b0ecd1f1631d838c8f8740143dbc03326311e3600890f08f17011404287ca8f0b456c6824783a2ee32c23c0c2e30d191df627684ef0eef157c1e4476f890a1d8c8d391528edb011409f476b97ae15c220fc331083d1d9e132810a8c4314dc02686208ec71214804475da65e1ee23adc0dd10691d662a092dc8e93337c9308c9c8e8f08f43a8874f1016206c3a0c5f70a163fea22ccba908b11afe35f8a9a8e7303bc65944c1809a14aa245c03d2185107624284190916107495284c08e6b1f44576471f87a2339237ec70f0a551bde2e585cd0db733b49358caa8d7f29e454046bd942227941a789e68d77129c37e46b78b9a14e4347858d0bee20943b087710e0d1a2606880d309191a062a18c8c8cf30b0415e82c320b119ae335801711ce0d9c4b4466b8cd621da33ac755047519ae496801711ce0d941ad88bd121e241c05786e5157918868d280330e961d4c310874c8cd319b41bd46498dde10ec312c1ff09fd188e10d8bb88c431d5c38786f9049a0b842bb916100ed17be05782728b8310cc0c6459580ce41d20d8c1b10d020d6c9544591845a41740f4458f900a1e7c985457b81a600aa1afc35f001e09ec91683e88af3066c81e81cd1075154e33683ad0752154c20c88070fde428a2b3c541105a47ea000c0010012046a2b0c04123464782290c5210ac2157c035802a8aaf49dc4c1452d8af614042bc452b8062485a294c5630acd003e007873881d3003c0744379801e0de2117c00f045d149e00786788897003c22541ab801e06aa0b7c00f02dd149600786228a3f003c8564519801e1b6a28bc00f16c5143e00792b88a07003c81844bf801e41fa25dc00f224104860078120891b003c8834489801e27e2243c00f0ce911ae0078fbe8867003c7de4425801e3f02015c00f00550fa6007852c87cb31ac58d43d9807a45221cac2091a85068e28a81a28723089c1c0433786a61652048c06901210c162058fea833f14ac0cf422b845625e20dfc157037d0bce3758b9685df0d7c97342ed8b861bda173c10116910b961098c70856b084c6714299842630ca14bc21319890a561098c9e84df084c69a42478426346a11cc2131a59087e1098d2e83eb0dc493d41a38a3a23ca0cfc62d056905361b8814c833b068c94c417781a63c220a4cecb0116373a00bc17709b6005a038c4ab0c49005e0bb84d7121e22f411c823702ee41c400b834d120d005e14b88f5033a257410f84e103ea23341b98239046a005c734833500e20a5448790910f3a07e40a282e51cde239c19288a480e308e411a80171cd207d419b8335119a257410f84e106e601c414c83050ede1db40fc82ef0d7d01c60cf88cc802f07d4466826f12ba087c1488391121e0bb4848879d04722334123821f09c20dcc0fc814502920b9c758801705163734132826300723af46bd8537234a01c43a582f310aa1bca00bc237002d0e464668291052613841b98335060a0baa10fc22b043e22ca182c6eb121d0a5e14b895c85db08e411b817720e20bb447e819911690bb611c823702ee41c418282ed0892423a182c8fb033222ca179c4490dd6211c05788bc85db0bb40cc885c85db08e411b817720e2219214bc90f072a08e411a830520c20f9418f8c0e83eb25740ce890f117a23341a6819921221e5c3b5878906761adc14b819f818621da0cec239046e05dc838890682ef25a41f4890f02ee089c1118859064a21820bbc239046e05dc333866f0686241a0bbc3e902ee0c94473417787d205dc17688f482ef243c37283e9060e0e040ce879b0f3a099413188cd033e21640a2919f10d22184193887d02ee219c25484ab10da0f64439419f919a030c1c0879d06e622940a281f9233e1384272893d12ba252c1ec891a833b1e6c3bf890f07d2098c18388cd047208dc0f88197068207d435e890710ae0d3c0ce819f05da23d4179829307c235da176c31b11cd07d611c8237032e0d040fa81f30f2e1dac48786e507d2099413188cd06e60a6414b87470aae0bb44a586210c360e4421983351af644049108424886723c41ca890a87230d3c1c8831b11e11096019823a85db08e411a83050f2e1dac0f988cd05320dcc37281f50e8e155c11b81970682)) (q (ReplayFast.packedGroup 6 0x20fe292865a906b16a43c2416180360582416c019079111462288fd887c7388c31e8e2684bf097c1f1482b82e6363a414c48d03190c7618e90aa904f456c6fe481f821e00aa40cc5990cf60fa2403cb1f0c5e0fa2396c72d17311d6e597875b172108961128974900719fc1f447fd890648123facadf183d1fc65028d5d02ea35a23f7ca051ac11f0e6ef863b1bc1177e2ef87c28f934b1472e47c79b6a36f42048db68f870c3459443c589d60f123c2c6310c5a0fa22d1c5a304051df6224927e8ed7202c8fd46578ca6195c1014161804205823b3d15b1c011d6e1868a1e8e531ca438fc17b0e3d1ce639c875b1e8e18fc79f475b8c7a190c7a14749845a07a239cceef1dd618ec77443c38c7a14cc1e1472b8e563c4a248c5b51c090cae24886cb06551cb6599830d14491cae0bd81711cc51ca66b681751b251c7e0b88e488d6b361c71c8ee8897b0914642839f05f213a41f444918c0a1bb4357448f83ba07540d042b7855e00aa0c4c2b707d1060e0c48183034107c63fe87f90fbe1fb424784910d6a07c425e415794960aec0ab86da8e2f10cc7fa470d814e00aa37bc27b0b5100de01b872f0e3640b2379c0f11986121468e87288dbb2cc45078ad88db7071c181855d0b0d1b5682784688d8f109424e46bba63e12b233ec7e7095919c61cf82bc8cbf0e1c02a8cee8cb306b42fbc1a90055156637c852c8303011c0c081850886156405f81cf06f917962a291708bbf0c241878b388b5f3bd40ba8e4e8b2f0ddc0a981a08b1f163c93c459588964a6a2b2c3f10cfa483421f45598cd6110c0238121017d155621490788aa700d4208875a8a53200c82091508a1f073c0d044f381420682277c31b0a1d13b629e823c803300642ca44eb803214a2274c0190b2d137e00c8c628947006458a44898032128a23ac0191139116600c93068887006495a441d8032177a20cc01926190f8e00c8fa687470064899439f80321792083c019020d0e2600c90c886fb006480d425f8032159210ac0190911084600c8fca81fb006407e420380321b720d0c0190429061e10e834d06f9042e00c81cf24e102d62558b8a8033456c679801904be1b1c27484ed0daa02d40858a2b0cbe09a432d410b80323414085863f0ece32f2085c01904221b1c10186d50216197c951818e8217006405a810b02c613bc276825f22fa336468286f7183a13ac18381870902319c22e86db07122bfc57e8afb03422baa1c4c01904be061c240845d0db6319c18380b50216058c27784ed22fa336468286f7183a084410184eb218e2eac5db8bb116ea06861c486eb01de137c412882b0ee21cbc153811903420d34338841d0fe5042e36384e90daa2ef423a8b00816b097c04280b500321b1c27484ed0daa13bc0858bed148a12a45fe85850cb5042e05a80191a0a1bdc12f86c709d21b5427584ef074633941e883cd0216196c66c85330c760e7c609858907c60fe466f43a38032341437b825f0746336402f877d021614cc31d85f5104e1be43b543a3816a106466f9261249a328464e8cff1892104c27684e90032341437b85390b1a25841cfc3870bea209441587450fd20e7c25640b58032341437b825f0d8e1b5427780b50c6e196c93283d119b233941d184430832337c930924d193a33fc29c858d15490e8e277825f0d8e006436a865b24ca336431b8d050dee0984644841b0f6a202c1c4c5410be902d612f84e909de0e2493283d10f92336467284f3016a26ec25289cd179902d600c8d050dee307427684df09d6110c223841919be49849268ca1193a33fc62485390b1a16bc40c881f103a1d8437a87450e36202c8b1855507460e7c05a85f70332154c4e7438982160064682863b09d213bc887845719c9082e2ac8744803300641c48211040611fc0c740198712058c23c8ced04be061c63380f1007a32c439687510e72097c6798389030e319c0b1847919da03c465887290fa600f41058c491942337c1c584ed09de499466c84851a2e119c65582c7161a1c3400c4389841631246508cdf08f233b412f84e909da13bc679845914560e2493283d10de63364672848508321aec5f6438989da13a41c48cf308fe319c01e847919da03c40858bd70a6e122c121915d18d61d2c25482c70fa6454c6554459871211fc633865908b10e266798cbd09d213b41c48a2b08fe319c0ba86f302162f5c3c246f3841631246508cdf08f233b412f84ed09de49941e88cd918b633921c4c60b041631246508cdf08f233b412f86c709da1b542778c6f1636198c9328cd9090a2c344ff84190e3e1fc2105c47919da097c27684ef08fe33cc63386f30416116430592650cb2336465e848502ea27fa105c6f319e611fc23c8ced04be13bc3a4926519b212141c4820b05a231bc58d420b98ce02a427484ed0406082c0f48ccf038227ac55784ab15590e26679847919da13bc12f874924ca336424284ed09d21bcc51583d119ca11fc6338037071232f40ba8cc3149a29043958443088e1c5c059474999e611fc633810b17ae1d2465e87858c86122a3a4c10b17ae1bcc23c8ced08fe319c0788cf309d213b429b848b1a1e31ac1688cce8de711e4676847f18ce03c401b8389071608441018163031e046c394872d0ea21bcc3868739a016042a386c25f09de499466c80550f8d11660858bd70c6e) (ReplayFast.packedGroup 6 0x4b7a47ac8f511e525e622b870d876a10c4214870c92ef0e141c58f6292db150c2a085371ef9154e046855292d7456c78f4969a3523ca23f0c7e10925221e4438b76900f1b0c403418d87b606341eb48078d961b4c403418d8766115a0a7cfb7057a053c0c649679b66102c72249659eb63aac2308e0092c73a9c7618f5701ee3d8a262d117098a00ac06881a08edf3c8c73a8f1b1d761dbc79049618ca61b6236bc6cb0da61b5c40348af984e2c2218ec2a9063a1b2c1a145918cfe22ba219c4330b21149e29384cc92bf103c2028f1c923318fc3218e2a8dcf1b9c92e86458dce19121c4c389126624620c5c2310315257624386ae813b00640d0809d0055256e3c290a68a43489c1a082070a4110ce05e80bb0866416a279c09d09e524661c4891892b316c480184ec88eb040423a46638c4e198a42ccf0f1bca104477f43c785da2162069c43b1226034c1e343bf82ba0efa4abcf1f1e62102479d481da2f220724aac2291f75215e04a885692a736242048d8a877f034c1df430d93c629cc4f3830d151525464f48a81152a163c54c494f841a21ca04fc09f034125365bc8a3917c1252e58d8af3061e28024a4c129039e00640154945a3523bd24a1cb7d16f212ac50c42b7a5d60adc1a142afa5d60d0c157834700560814103806a928347e4955460d8bfa18341f4493f858245cc5e7493d888602fa49dcde32042228a49bc981138524d613d9290926709ec1f4493185b2474416f4127824e0852446c2811119228e4518efd129e3bd2497c53b0aa5217e53d86bd095623c235ec6bd10be28941a68a1491e329fc478492d881a3c0a495cd8d02e638f2194c3190652090a493c4cf07fd24968ad8ee090df21bc1eb42018402083c0c9492383fe40aa28cc1350a3124868d48efa923f46a477c491d87460fa248dc1711b35246685f83e88cfb1e1417f45f98f5218ec33e45f38bf214142f94915a05e3622427c13d109d1f0e3e18de4910b41e41eb47f1910a1fc2489c503086d145625182c10a2a4aca488c4111e4d23c64788b4d06a22e622fbd2cf0bee0d02487c0ef01e23b52486cf4f08363a0a485cba516d60d4c5464557890a155a483cb5916f60d3c5f3490596f22d5c1a78be2920714dc2a88c20920313a45c148ff80724b7a47ec5411f3d23ee5768a6906a62c2a47bc2c5034520fe2db883e91eb3b1c7b68f5b01ee3aaa479d2c725e1101e78e8f1f080e379a478ca7f151523be60686f109d123b630983e891cf18041f448959436129451141df840a22520ebc1df03ae0682364c6d70d92196a41ac6d3106922662889082912f041444c47c98dde225a2d2c5a5045d1f1e3e387c9081a105472648e59632280c2538b128db313a436c48e38b3e0fe2470ca3b17a612a45f248df88c61a9c28946d98c0630322d1d2af0831167e2cf85a2888f111c5ef46578a263032223c9bf088e2f2a21cc439086e07fc10686d88b4b16942d0865691bb14448ec4489a12e1222465c0411195236e21491af24a102ae1e680aa91b3456c77d88d58c763bfa469d1e1119608ea41fc5b9107d23469278480867f0cfc466d1e30581232e01c803d1b69232636586c10cb5100620091ba918f48fc5af91ba88032d7c20048c586a62d0a41fc6ed107d230e590834d14e9230621d922a917f46a47b248bd8f0a147a45dc46b05f922e65f48b7d06a62a8245bca9f17ce0d4c5bd48b58a462b82459c481099e11da458d15b1ee919e624082dd021a19e423b48af85520d0a44ac1fd03d10bc610e82f082df005c0b74529807e14a20d1c523034519ee33d88948acb170c2b248ad8bba342a455c08300fa19ac01542f189c60bc2453c37117ed02e601e80b88f9f0d443e744bba54e12ea452c8a5088e2f342558a32914b25dc25589c08917154424547698ed23bea150c2a11eee38942088f929147228c2078c5491473c1c2018f0c831306a40c448a1a2b63bd2262c4dd098a120244fc47b0999147e953851e86c70d8c7d2887a913b456c77c475b941a1d6a44dceed1dca103c7704189802e06241a348998212068244ac2b1068506b601081ad1861224e0d4834089970abc1a0439589960e52448cf351e8210247914187952a2ef45b88b510dd2061a0c4c27b03120d12265c4cb09b907b60f68ae2911b46ec4d0905e9113109424f4887869a2d52442d28d142d22064408d65081235aa440c4150816369243fcb4515060d445bf4807900e080a292c52525f520fe292883f0d2e080a051c0a307f521f68d48d9088973cec6f684151e3d04ce365844a824704cc091802a90ef103c2098de690eb45b41214873840a029c2354871868e06a433883428d0706bc0d6868286bb0b741ae82c0863b0aa418e485980360f22244c489251e0fa2317c62f0ad905660ac885890df019c0aa83c8820f03f4083848090db0b2c6a4486b877200aa434c433005603f40c74867809e013473b48659c1e29da431cdeb081a3eb2430c55d0c69217e35e89f290bb21745178a070616285a42ecb2706120c3c59b47f1943e499c5c845df947a177c4488a188bbf177c8d647ef8fe21fba42dc2d106592166238849c9007244c52d469b8a8e1a6c22c4349869219ec4014857813610fa42ac67b0cfe0de2225c5a90895213e095802a8ef31de48a948478cf60d2241ac6cb1069211677a863d1ed5))))) (q (q (q (ReplayFast.packedGroup 6 0x424c23d8205040e127c21d821703da273c45c8357037217a40bd819c842f11bc20388e083db22dc1ab81b912e60c3431f860d252906ee01781bb04d60f5c0f6900d232906ee01782d902020a6c26b88b523ae044407e88dd0cd6160c48084bf0bca196c10b81fb09fa0e2428a8633051606ec55c8b6521da306a0ddc1bb06ae238448f465b89ae179433588b5097e00bc8eb89010b060b6407e88dd09fe0f2c23d813d0cb60b8415484bd0c660bec49e8557037623c434ecab913ba278c2378679815e23822abd15b1df23bc473885571ded06ee0dd86790d13238423746798d7a0c3c43f41bb94fa06ea32dcb830b3222d48eb8931098a4bac36341bb88de18fc0dd4519a44e08060c381938e722c6a07ecbf9010a08c426b88b5005e06444918201208e03f495882bd0cb61b041a28187010a06440c9866b16361ce42c18b8322e2167414585188cb72fe446e8085237e08c40c9820124ea131443746578afe0944135465396362bd41878a028c93407424d4635935a26044d2834d131118be52e89ef06a62882306c44518062aa41a98b848547230c3cd877f211906965948a8316fe0a8c5a240a7834a029a2f8c44f0c9115e622e85788b8f171c25485e993ba111460045c793a611145f745c1893612743618c188b77150463a40e1815e03822bdc0392285052e3b08757105e3a8c0a58e6681a3034421e42b986ea0ae2293c1ab0a4d154e8bd823c8a4b39040b98d908a4307644a444c5916a2184480448d8d2e1a7c22c44899f522e8223ac231105106ee0dd8f2888df456c791444789f613a42dd41ed83da0f6a21ace3522a63942218c63b0be110be05d80bd0055107605d80bd0839049e1228c85024d107611681210b810f965728aeb069a299a0e9c4470efa074a1f0c20703fe07a21cfd289201e12021cac39507b50e7634483b508522d9c2464395873e0f5a017c265005d0d4605789df06a626aa095c6bf110e0d44462402f805e0e54131839d07b604ac26c83a0873b0e54095802f073a1bbc26c83e10c1625841ba818687c304ac1ce8395005e0a2414283270dde196c314929311921b2426c8871030d0e761ce8289050a00bc09583950cae0b1c26c8c0d077b3f2453e439d82560a14131802f072a0a2c26c84cf077a47b41ce8b9515720d4c60d439d873a0cbc53e43bd889e0e821a8c32f06a21afa1cec39d239225b48ad823f1eba3ab4701874b0ec211821d0cb7317820d4c54b439da39225b48ad823f0e961d844b2863b1d5e381c2308f60872b0994095839d0dde0e543298b930db10e76132802f04c60a2400b828b11ba22d41ca9103058e0b4c52182f311e6456c6c88ebb236239021cac26305120a2c179825722b63c8c8e4915b1cea26ec79442f3a2b63c920f6c44f110904ae131812b04ca07b41ed8327160507b6095832708820c1c0d7c9f3163106768ad8d96830f2ba40f68a6282570e7401788dd116a0e5409582630512005c142828b04ae061c60682c705a6290c7e4847912c62f045d08b73035e0d3c1794187877a0f841ce802f072a04ac142828905160c1c45a85ab030e04ec26a819d05ba120410b81ff08ba45cc88886670d9a0e845e08ba917422dcc372843b07020f743ce879509722ecc22489b087432dcc4218bba830f27b426e9059030e0bcc5e083a116e50f8618d839c877b0c941cec12b16050e5622d812b82560d7613189f083e30d04102852083a74b4493f41af93c610447208e751e423a846c880f107160f820b7c53f0aa504ae017826504c60a14144828b08ae05bc18d88b511ba1bc400b83d7076218d409580490cf211e416388ef0412083c087870c825710bc095813d02760e54386416f805e22d41328263050a0a24145910308ae005c18383d7073a10c421483b5076206bc196837703a60124240887308ba0d7426a816f042e0f9431781f115e50d7611984c483a70ec4214842f002e11ec1ae81d3027204a4386435d8de2137482c847507ca23d20d7c017035e012482684810e92445c38641af876a0494098848d026a1c340d784dc833b06741ae40d181a215ea1cfc4e90b8e080a017c2650512005c2db85b90a4a00ba173d14d0be500be353802e831b456c7b2402f89ae099412b85b70b720a2400b8307031a0c94173802f17521a7435289cd14561b5c20e800f0a060ef2017c2e7031a0c9418d802f05120a14145830709b61a74352839f030d107647b846f0bd1061e4a8896b104e07040c3439f8b6e16e400b83750cf641c4894800f058a081427584890cf1061e4e1818710861fc2173c265005e10d20c6c02f04c627c4581402f8b6e098c1448017005e099426b860d031a116a017c4d704c60a2400b828505161a94132845b08ae0f5c0c6842f0852003c01781a305ce0e7a017c68522b6003420e89a313c63c847948d91005e28724d1c9bf239228747628759a3921504121914d0eb1225e44b84a28c5f2fc458c43bd877a18ba27ac6d7093d0bce4d18a3516a107c61798bf109ea2bbc0f88af093e7210c57a41bb837637da4f8c26507b50f8604683e093d7157426f49e596b62a841a88be891eb456c47a49e3a2b6379a4b1c96b22b6258a203d15b080d276e46e91710a4d0dee1a7837a939f288c52f835313e127365b98bf11775270e0c38bf116e526fe7b98f611d9a03dc75749bb8c76) (q (ReplayFast.packedGroup 6 0x11e48ad876e8157311405541c5929e071a055c54922e22374335847908fe149c26e83e103be02ac53288c08193003c3058585188a09ac1eb91950f9218a42b5907b07b62b6c335883f001e0a2c1428457038a41dc064839d08bd07161ed845707ae0ec42a49171116a19ac23c847f0092071429384dd036a080415f80eb08fe239419f436392ce390219fcce91a7e14dc458400f801e08262c286608217082408542538d1e094a050c0a1067d0d7e1e688da86a31bbc33143438cfe24d2175c36f05d5055e2ee815686030d9c1b141338da604ca0fdc6a30d35042e0fd810a84a714e43a3417d82fa0d7a10ac3070fe9083e2bf83e88403206488841398026328a094c139025200aa07ecabf01f907164a78300835712640d041a7933a26a20c4c17502f635c207ed04d07ae44ec4164081a2b63762007c02f001d01ae7a789831d05003e040806b0276003a040c2df00d700bc035407b848a321410a406b801e01ec00784d90ca602040c4800f0cd622bc0358c7f163101ae1428b1b116a237467d81a724e601ac23d8fd918d63fa2040c00f09b22c6c04085450ca603f2040c00f03124acc8b8828b07c223740da86f1163622bc32988a1015622bc33588a108ae04d421f826b0762465425e8c6b1d6e38fc78a85291df101ee335828b026208b421990672232020403d802a833b1b0c36b418d929625c422487348313136c007413588ae04961e5843e81831e141f485030afe09441d9856c80d722d437892b307121c72007c0c1005e01ac145800f0ca62c644578125161200a46ef842b1331049658c8b1b0956280a007c02f010a064400780c1005e021432b828500d619ac58c8b1b208e049409a8fe9035620641a34135894a062446c4125801e0214060802f05160a14035866b163222bc58d818d024a160c2dc87391f220f5c0c3839d08ad0496042802f115e19ac142828b031a411c0ce8125026a07120cec28504b6256c57a85b7217e2ba480a418d810a411c2528125026a07140c4c25b25062c4a007c06b018222bc58c800f13ee27ca007c06b01822c6458d8285005e19ac0428191208e06241a0818d03561294589800f033906ae95b8ee8833b061c492418d80d604f2007d0650d62003a0c4d27321ee415445a413d96362b741858af4813f21147b3406b81820624378828b050a00bc45a91d705be0b64080866b033a4ac4119813d00d601f412c88ab09ba11ec0d589db031a1b2c17d809f09990636181894f098e0fcc5a5820280d70b6415492b1027a22d48eb86f111ba0804941826b0b062e0c48091710b320bec33584dd08f6227c293820700d605dc1e581d3042e217c0c64201827a22d4080866b04b641ec17c81c5109e13a43418394838b19ac1eb897907b506760608189050a00bc45a82df05b20404160905909b9064e12d907b04a906262dc85b7005e0b7c3358285051604f40c48377259a1e1428b800f129e134c26f85c523d90626060802f05be04f414292b10b7216dc16c81010cd619cc36e818922e64a7482a82b7040a081c03e83bb04a601aa0c4c2330d0a19ac3528189181e13d436b8205041a083c3249055112d062678a8ef90d023c420b7c7850a2d03f646c8fe881c70ddc1ed80e30c66111a060c02f01820b7c26b816f031203f412c92830326146487d88aa8327133c46840fd89ae00bc0c4816f11ba09ac12780fd1fc6038a07ec16f031200bc13584d701fa030416f828b05f20ddc1ed84470ca63fa40c9915b1c76376448a81c113c1062613384d7170616742f2816f005e030416f866b0516096c0c482fd0092253a0c4d283170616742c1818920b223420c4c66b116a0afc7d2810913b623420b7c02f01820b7c07e84d713ee05bc1338285073e146458d88ab0e72224c0c3416f805e05bc135919507ad05be01782df116a23742c18b830b32167412d80ff1f92061c35a8e6f1dde16ec6c340ff857a062415d40e387ae0f6c22783c8818303040b7802f01fa135c3c5876d01fe0a141338341040103060b7807d00da044401780fd09ae19ac16c8101109e11ec133828b04b203041548fd914fa1ce434e40e193ba19e455c40c181fa00bc26782d909ae22d446e866b05824bac3658819018203ec22780e112d6278c07185df0841038e20881bb1dc1038607085df123e248445c918111a9038636e876910b23fa48c0863b1bb223fc73840c19f562d9c06081ff041a13fc24f844101c61ce423789dd1572038447040e3916e038c7f4915b1bb23bec77f863b06a1038e4b9830d0376038c10d87210e6e07140cd83f7171a0d4c60b416f81fa06743c6802f09ae22d446e847b02de0f5c1ed844f07923f64939809104d505be07e819d08f61e344a0802f09ae22d446e866b170612fc2f285990b3a101c36184fb07aa05bc7ec83c90876096c875416fa4e627dc1a181871dca3a5c7778d871dc205bc6eb440789ae179433588b5097e03f40ce847b0f1a250401788dd080e0b847ec825b098a13fc1ea81ff14dd13161e586530aad101e5c1859d0b32179423d88b524e627dc1a18187196a3ac47738eef1dc63b846eb84c50b9a03e43fe8cf486a30d4455c41bb92e602bc186419d83761b0c01780fd09ae22d446e866b09f60f6c1ea8b830bca16740ce8fb303da0f24176884e83db096c941419d8d8a1b0c4988fab217e) (ReplayFast.packedGroup 6 0x3dd429e8d9d0066090c3a9872f02e632c41f7c0f1060311e47b740bf865610242c58485096e367405f81e71e4a40e40d1c74f10364c4205fc32b081212142028f67096e39546ce88230e961d8405f808901323ab4215832f0ea61cbc3d785eb001a162c7ba8481109603bc76481a31f4a45cc24b91cf07de12d426e830121b1125e24091f909fa22cc49e849721e512de72a85eb096e172c2e68f6f1d92132c66986651d5a0224411874b0ec210ac19791731f4a0c6c8b744cb821a19ac00681d503ba079c1be9067005512de4118751101621241438f24890b0cac20484051ece003423d8f751ede172c2e9818100ca0f342768f510e96121425b80090995174e23d8f6f0b9636740198287240e3c92039c03d1046457403987528b3b0b8412a44cb8dea1f4c1d483df08c90af66258fd905790cae8ad8f5c821743f48c8813b0215077e302832a822f0e2c8ea410b9726042a082c035022d005600a810483032e4c0c041a9879a1672084c1a90995038e0ef84f101c5028608480a08a1f07645c9850e85d70cd417540d38a06034a290c35b0bed055e2a38156846f011c290409d846e02721bac37510e110c629984308b8b46a46ec432b864e0d9c19541f383e623a22ddc31b003d083e2c1820e8433086410d821d12e916de5bd86e517cd167621492508aef190c0bd88148adb14dc2098fc70df5158e99787c08a8b456c72c448f81ba2132122c5452576161c4f588dc80cb05a48c8805900b6123a030c245190a397c0308065091d056e0ad82fc8aaf3bdc23c8efe89e709444ad448d8a92123220ec66b083906ae0d5820285f706841a382fb0405112e4328f0d125a37720ddc1bb089505860b084f2865710ec19541ff900e126a0c7c1ff041a063a037c00900de09022a9c53d18e914a62a090368a4f154431045198a6e154486091a48a2f46cc3db44f589ea3b7c76680410a7a42c428b44f59d9a13d40178eb889eb13d473685191dba099c6c280410a2e1d4c38781171db5146628b874d0df21d4c3d584f51cda20f46c282631d72174c76d4517a3c23b3227ac25b1dba095c75c82591b0a46943a686f909e9145629b91c123490fce29b804f07e513d612d8edd0a6e4c5476d44e98e363ffa085c78d00b2004408581d906f9137e14185a88877005c376857d0b022572092c1250875133693c84ab20d910e622081d3076210e2264d29b020a21aa263c6c319a91066350869908322472262c6e90c8d037e11380de897b14f443a41c98072461c7f340d983e603640e442fb85f6225a226c38b0fa10f6e1ed844c894b088c254861b061e4842226c44f07621134312843c87b7113c1d886c50da63a6a040c08107b511de347875888e30f2c92444479cfe2c447434433a54e0bfc2ee83e88857163413b44279c0e1a3c6f343eb80760faa19ec33d2149107e2a08552880f2e045638b47215e2e1a1fbc55f079630221f9c03322690f861258d9a8793109c97b90c487871f4c23343bb8d1e28721d9d19d1b410e7e2b18f88873b2a645ba8bb704e62f0a1caca99152212a44f441078902041c26a848f084a11da1c8c909021e05cc3e3424d8aa209321c4cd5f0116360a1bbc27d051d0d8e36286cd0d5d043e440810e86af023c98941958a86065211ac23500d200aa19fcecb1efe3dec74383c31df908967e48224857303bc68742b78992028a157c6c30d9649ba151c863223d08ae2c6841e844b19ec1f442178486492c47e420181de3f42071c22b01c5077e11581df0442269a0efc22b01c6287a0ddc8770375071e2078d6a837724446fa41b99cca10546dd41a59c6210546d6417782ee3c920c9c13b212505de7be8ec91d5a1adc7bd410f9b3e36542068d62820b0084238888881ff49f44d440e384520892055c2b90ce1029e4b789e6801f0a240074083805611e408740818eee0f52007c02f001d01ce387800900ed01ae12d825907b5003e07f800f0c22020c12d800f01fe02ac958854911ba0a14335806b00e6177c4928907040222da039d28311d6241c344406b8516020c133800f015611fc02480ff05ae11e412d8c0d0b324ac42a49171116a2374142866b00d601cc15b8201055e019c0bb83b907960d5c10b8973037618344134073858203ac05386dd06ae02041e5915b1b123bc471d80731ded029e674915b0f06246c77c406b85c24a0c475806b01c6029c1ab83cb0aad029e053836322b605d479080f10f05038e26c8c0e814f23c435e8635061e12a43f780af150901ae67481b922b645041e5922100d5020e0078c0d0b3203fc055854922e222d414582850cd6038c12c807d01060adc05340e18aa20322053d2b108fe11e416b829b01c2029c2ef82c1123e24944908105032613644f286bd126e19040d282a30721064e8da8943120a127442183b11149029e94181bf1156029c53e868881c30b5c95880e1058203ac36e892501020aac8ad8d0f1c7503860c99283037e22ac0538a7d13c60bcc07086431249029e1f080a6832733a4963915b0ece07047b680f1067d038e46e826b03260f5c8cb907b11ba152423f80e305ae0be447741c588fe064207fc00f11be02ae007860b0155032629b91f10aed02ae064808300fa09642c28adb0cd6311441f9053001e1524145828511ba303445a9171038a03fc7e480ab09b20d442f881870792))) (q (q (ReplayFast.packedGroup 6 0x5cc5fd840880b3016c02c850e804b009414a867122b633c40308c6509ca1384411874b0ea61ebc3f481070cca353c614410781360264324406188f619c40f4915b19fa33ac2e58d450fa6209403088491999018614a915b00c231943388ceb1a8a1f5c3df8281193635645968cdc80c319c48ad8ceb1a8a1f4c41287dd0e62172c67881e919fa14e407885b3074a212c31f8cf70f4a30a2012d15b0ce207a467e8539052a138c0f181e718ca3334347806119d600947eb4061a2b619c414a81e7199a078c63281e919fa06d408e8c9b07de32a405e80bb002e07540ee8397020e043466e802b1ab2018400c87bd190e335c3d88304823b1a3c27384e3007a422c38c874b0ea61d4467587af0e5e202c215811d10923374005923c806b00d401f8c22878310a41fb82b708a613f400c4295852a087a1cdc3e70f764a121cbd15b05690a5614a867103d209bc15a803b0a7210541cd87ad0eaa0e5c11c882308f60b921cbc2b500760e5a14ac3eb052a0f0420a8447099e116a223c4e317390f0633883eb052a0f0466e844718ae33ac26184e309c2304426c8ab3015e275a223c44718ae33aa297d32f0fb9111e27184c317390f062238294872f10541cb430589ce13944be429583d233f41f581e90ce214fc01d8d4d052a0c146a88d270a5e34541e088131a7914be0f48671052a354427284e122a21e8c3d486f50fce10242568c3d0c7e09a61348cc68783139c271855f08520f042368ba687d707a41f58cfd00761a0468a8d4d03d219c414a91511aa21e8c1e886f50d110fae338853909ce139429783d107960fac6148cd7009e0ea42bd87b887d714bc1e586710a72138c270867b082a0c141f586791a0d0fae01d85630f461bd43388539060a105433d852f07a2139c27283a9074e10240038507185e0fac42881b50d0a1a0c2278a0a8a5f19c429c84e309c214bc67b867b082a0c14691867989861a0c2278bd88a5f19c4297803b0d02158c14a87a70f4514be33884e509c214bc61483cd19ae19e4678452f8ce214bc8d24689881230f2341c4e709c613946208bc48d0319ec338853f060a07a427384e307961a0c6a886811a451a0e338853f060a00ec0f484e709c60a546a68d1f0d03105421484c3178d19ee338803b102607a469e85630f461bd433d8d09079634e414a8d368cf733242048d3907a230d233cc63b0d763322324cc9b1ab2337214ac4e509c20a522fcc19d2229166e7fe8cc8852b17e48a841e9851607a410fd15b188d07a614481e922b633320f4c6710516003c01c854105120a1499687530f5619ec10f829508b600bc16f81e90c9248cc6608c6d0c7e19e20f4c4fd0b363fc40f4868122b63192340c4e30382133c5354295a65a1d4c3d5872f0e961ebc2718295056a0b946ac92f50172070408c8247053208e40b1859b24b2452a10fc21f0ce2003c99687530f5633c42a092330512138c22d802f18ee347c4e384d905be0704535467ba65a1d2c3e98d4522b611ec675467989ca13840e081750962426c08c4649993633743248fda8ce7114c07d84fb078919c68ad8d028cc7346407886ac8cb7332437a87a322a919267ef8d588ac714ec917440989ce13943e643e788120f9a1d7c54f09ce139402a823f1a560eba223c4e70ac648d220ec00f04f60a3a207c40f088d05467468076825f04bc4a38151209a08b41b2841d03d103f693a83cb079a03f2323c6e9161e0c02320c53d213a08fa10bd00b042d103e2078411082a3a3a207cdc7081e370a083cb93020d060e5c9818285f72e4c17d41ab972606aa0b0cb9302c112365c9848c848b2e4c1224419972610620ffcb9303fd16965c985a48c6b2e4c49e4237972608da312cb93112d02765c9809c83af2e4c0eb459f9726167a310cb9311c5168e5c985a283f72e4c0fd43c597260f1212fcb9304bd00665c9801889d72e4c27544a39726128a22ccb9308b1110e5c9844287472e4c1d1437d97260df2108cb930421080e5c9820283432e4c0d0460d801e0a3a0c4c1891b4d15b68ad8f2680ff2e4c0c8807f10d1118e5c986a70a8e15b423143798bf60de22b6c00f256623742cc8211240115a62b4856c8c0b456c72045f7a2be472c25492368be3182c96a45d39e462c8c7a044dd805a3dea265c63d0a8908662a8844c814f08647ca80a6896f18fc2f9449781de04521f7c68f07dd12062c9918301990fbe19883ee8857130c91f410783ba026c2618da907fa148c08344058a6618e440e85b087df1e4492140938662024c215432b9bfa070478f4301843a2c920f8c68f0a721d02084c10903e108ae3b087710b9a1c1a105c387041502fe405884880cb14f4115402d865610242068e03001a00b4195840900ca3df41438f250a7a090c3a7881b0b164c42032c32b0812003401680471caa010c6ce853d04861d4c39783ef196205cc7ba400d865610242028f67017e3df4006853d0b16120433582831d5a024c1438f25060206d40f181d503ba39541be803d0eca01941218ec902c61d2c3a985dd0ec21cbc2158115065e03ac160802b012a165a180c53d001a199404b809500ca06040c18e551df63dd401e82430ea61cbc661830080cb00340328259079a3dd47428f5109da1d2c37a8763060112161658a4a89030cac20480bf1efa120423f8e5489030cac20480bf1efa) (ReplayFast.packedGroup 6 0x3a601d8059006a03f40b1807a80b3016402d8c2d003200d403d817504c632fa02dc019006a05cc03d403580b2335c15a803b006a30a433580fd00860064088826304ce33dc61f874b0f5e041c38b8664806b009400c932508f233aa00cc03518ca00d401d801903b2016c07b8185020e30a43e080330ce9016e01d81d92125006601a805b007603a433580f90206073c00c8120820700d4074803b212603e601d8025012a025c2cb875f08fa041c675850f195103a601d80e9017603de01d80990136009423e8139059a0b546758cdd193632a407b8ccc81d303a4012847d020633ac16682d3195232ec02d803b008e03e42ea81e90fba1dec15282e323f208d46434103928200ea074c05b0076078400b823680b7016466b4035806a11e4012403580b200ec27184e509c20a541728c7318d200d407e816300b612bc00283c30fc500d614a8c73006a308c0748c7900b605ec1328c6081d30a54611803518e6016c074817b18c103f61e6805f02d103a601284e309ca20f43d187570fa6119c0f480eb18ba22b417082f5035102b62a3855f22e901ee27284e124be455202dc4e509c212bc27184e50fc61f9c3e987a9015a119202cc0fd0206016403d83e70dea1e8c02d8c35107a34e202dc39700f6016401a810307ce1bd43d183990a6a351c63c805b187101ee08180fd004a01ec0748d3908fa31e2074c65b00b101ee02c811d020645543d186f5060a0964647405999e2009407e8ceb03de040c67b8cc90f661efc01d810701fa33ac335866500f6319402c80e880f703f46758cf1020633dc66487b50fce00ec3d987bf020e01ec6438537007a0eba03dc03b09ca138403d8c65095e05d412e8cba8207009408181e70bb607dc137800f00c30184354821f002e12fa030c29d11ba018210fc48d0d2e08420fbc02503ce176c01d821f03ee0a3400b84bf00c2146c2ae88dd12721a5c1014061897e151c900806107d107de0818d4d03ce139427081f7187a098464983050f6a1f9c1cb8c7d095e05d413441f7820635340fb81e6843f079c08183d1001e353461e81f7872e016c63e41e7820603f40f3410384ce03f4012810319d633c40f7cc2908fa016c63241038a7603f40128295006a0e643d186f5081211e461a407b820601ec84941e780760a2c69e40fd83ce1f543d880fd19920fac67b41e781fa346414a8c64835348e462c40fd89ce138c27280fd08ce119400281f681fb139c27287d50fb21ec43d483a70752140469d40ad8a0a0e6201dc0fd015a079c10f81ef0076139c27184e50352119c23281f7801214148ef83a8835307bc05681e7043e00ec27384e50faa1f643d887a920220e9a07ec0ad03ce009411c8479052a07bc6398d3700b6047461a8d3907a20fda056c02504720e1405684fd08f213ec14a81ef043e139c21482b701f6006427583c5035203f400781f718e634dc61a8d3d02e6105451941f7847202b41c2842901f613ec27e82b700320f14007829503de087c0fb8c771a9a10546aa41f7847202b41c2842901f613ec27e82b700320f14007829503de087c1f88c7d082a133c0fb43f1847202b41c2842901f613ec27e82b700320f14275800f035207bc10f8d55264a105461e41e7804a11e414a821f03de00ec6348d0d07e234240f38d1087e307bc14a8c69047202b410f83f7089e0f440078c2d1a2a4c9420a86831a110e1605684cf043e07bc0fb840b082a349c056800f09b2114a0fbc0ad0472087c27384e3178e13642278452815b02b429c846d043d02b601280ad088e11e427284e117a2139c5e483b10aca24a401285f90c262c1a056c21f015a02bc0f784150a720a5411c802509ca138433581f713a2116c00783b109a231f468a83f1023a35442a385f8815b14e42708987043e07bc2708539153a10542738aa709ca2ab414a823900760e14056845b09a2003c1d884c318fa34f468a8663023a013c6a883d1187907de27384e103ed14e629c800f0a7d14e629c853f89aa1e8229cc29503de087c27184e109aa2f645f9841518fa345426d8bf309c2138c2728c05004a17ac35c86b3182a11e47ec8393194a1a4408e8b3b182620c4528450f8eea07a2268c1ef043e102c20a800f1a4d08e6012823908fe0b9211cc02509a211e411c44d1843e07bc0128d190fb21ea4420826f0a921a9c2e7840b22e2091a236c4e309c22f6455880af13a90fbe2a49170842710a402f867283df087c14a83f70a1e07bc10984e309c213546084213843e0a541fb850f03de139c27183db09a22fd20f7cc6509ce138c0f783db0426133c5e3421389ce2aa427380af139507be27384e103de07de5538bc9015e27220f7c0250bd6084c35c84e303de07dc35984e10762335c29c89bd17b22a740e08ccd0d562f8c236869307de3f5229cc4e1156a138405789d88a1f0fdc15a821f09ca13842878539155a2f4405789d08a73139c272844f15462f1405789c48a1f0fdc15a84e709c613945ff844f09a22faa1fbc3f7043e111c229c4e3099e2a4c5ce80af1361111e1fb821f09c22a545cf80af13650fde27184e109b213545d943ef8812016c3da93271a6d0a5e131829687d70c142048c8704c230a21f3ccc9081230e21cbc47d00490a5623f802483d3175407c920283cf14d48318d18823b166c84240618b32084202dc4e509c2)) (q (ReplayFast.packedGroup 6 0x3db46cd82611ee903962788483095e1fac3aa80b7020600f400783b907b611c4970823e813b02dc08183cd022244ec00e80e5013a0cb2072c3cd007a044400783b907b611c497084f109060b44163847908de00148ad852481ab02dc08183cd022244ec00e82eb14760354168915b0a4a4bc206ac01d016e040c1e681112276044451d8287124a1c7c43e40ab816e040c1e6800f07720f6c23884f10156044408d80b702060f3489d82eb003a0354072411b816e040c1e6913b013a177a072c91f124a0b2c8ad8d89030a3aca06ac0b702060f3489d82eb003a17ac26b84cf060e0b4415a915b0a4a3c8a055c11125c2120c1c88909095e4c843f54005800a33a425787e30fce1f4c3d483990869001600284af121e1e0a002c7eb0fce1cc43d480050235007626c809d003a0d2c05b8103079a19ac1dc84d701560cb40c381550d62053c9138474815700741a580b702060f3433583b709ae133c00786130c020b1c16983e9227602ac14183bc81570d2c20e828f0d7a3d7c91f8390803b007404ec4791fb1007626c847f08f20d2c05b8103079a0ee41ed866b076e135c267800f09f602ac36586d30c56007410380a3013a196402480d505060dd206ac61305ae0fa497985a8813b0d2c31280d4803b02dc05584990da61b2c08184fb07b6135c0d0801d0696027425180d585ae061a04ec1a1068e035404e40ab820613ec1a580b7079a40641ed866b076e135c2678621093e00540ac820502821b342ec867f07d2184c05580e505060d020a0c203068a0d1c2ee92c30b4223b2081c66b016e0edc26b84d909fe1b0c360847908fe127c00a8fd9040a0504081835d02b20d142ee92c30c2643941f44159830e18040d482d682070d74081414189fe1b0c23c90511fb20d2c42d810388f213fc36190511fb21b7c26c85eb09ae133c1ed800f0906040c54f85df056a0a645bd829d17cd040e36e893a81cb11e47ec84d9001e0b944fb8fae816f11e433581ad0c2607fc1c98337040a43cc868815909ae02dc43690e5058102de23c866b035a184c0ff849b0da61b2c23f84d907260cdc87984d7099e0f6c00780e5060a055454f8fb90cd607fc24d86d30d96170427d81410bd60f6c0078483016e16a413691a902062aec124825f046a37fc7b88f591e9a08e4740425f9d963afc7608dcf1cd608e629e865e846b2a7c2ea823922a60dc43ee877b054e0cbc12f8be9179a27044f28b61018a08d212fc7cf17cd0926102825e816f2a7c33581ff0b120f6c00784830b6a0fec04491a9020600f405b8dcb1b9e37e46ff8e010eca17546f386f305a2376205bc03d038202dc1248f271ee23b2c7a982d10baa1bcc77e4249807a29c205bcf77016e3aaa072c47908fe133c1ed800f09060c04810824901ca456c70081491eda3ddc29791528493456c081cdb51cae14bc21a40e588fe232c24184f1001e170423f833b02ea03941eb915b0292040c3ee875511a5040e2f582630205039619d817307a20e24077915b11a636643a985d50492039219dc4af0fd61f9c39887110f5200041af92e107a23e8c03b833a86bf32c4002c00507322aea19dcfa3239a0e22180c4790cd606b430981ff09361b4c365847f0b820cdc0ac800f0b520c041e8849b0d96003c36985a90cd609f4212828300910c061eb827d115506b623c849b0d9613641c9833702aa43cc86884d7099e0f6c180851307f20cec4fb800f065a3ebc6698665035a061c1b489248677136419b815505c90cde23c849c860b408426f430188f243441c9908707ad0bae26c82e585ca0c1c39a858506a10b9626b88fb0bd6133c5768b0b0cd22c1215aca19147e19a451b42a593ee0cb40fb429d861e0c043cc88210c6e0d4c152829d066d0a962678bda853b120c26b85b7099e0a642f6830f06021e743ca873b0e7a1a540898c8108d10a660da8b7d17d222e4852879d0f321cec3ca882117ba1a5439e83370cda044c2e58fa10da90a5e81f83a280b3031402c4295a11e295a146c6e90dca306a137c03d23ca01da134c269135e26c44dc898504e60f7c1a984131fa509a62228a8f174e17bc5d6426181e2464a072c0e50959097612385c711c1091e51d8a47088a25ea11cc7790d1908d60cc805b0f1e0cea10fc0c301ce4204865421386a6423a016c0cd005a24220e4c53d039100b631d802d15bd07e68ae875300121bf20fbd15b1c7507d61e6821280c301842fe88b483df19ac288851b09e507a606e853d1fce21343a9800709d1056e127815a83cf215482940738a6601ca0f0c63b007a208c86187510a12202c1d241d9887a083425041cf89522e6a0d4cfd9127d06160b98c0a82d305d4415410b8302042a09cc7510a161bfa090c033257d02f605e8048823b08c42cb41078ba213b2081cef10aae345c77c40b59412225425380b48033006417540f98032405a07bc019114d03a600c81f4810f0064384407b80321cfa02dc01903f1016600c8704807f0064393403b8032202201ac5ff0c1e140a012c457092100668ad8cf1007e00ec02c8019006a009427284e10a86016c14c8c3900f630940ba80ad0c6e33e462684b080f7016c01f803b04ca30e201fc01924a600d201dc059007600fc04d835f003200d403d8175052d00fe02c805f0076010c00c8035007e03a4123839b00f609bc0b1800f010d) (ReplayFast.packedGroup 6 0x3c12d828f006a3524289867d118e27dc09e844b236900d601a8e05111a169c7f84035a36a227401a88be8047099c06981c50abe23741ea8a2b09120a8445f402181a6099c00b801b0a8e008428d855f11324b942ca402184ce034c0e282650a8e161c00783d5076207b414781d30dba12444a2401b8036099c1ea80d300c2135c08184d90036008401180130a8e156c068846304b609c402a81c504ca217433e82a90082133c09581bb144d018606980610de2034c03081030036008c2a3846304b6161c1388055038a099c13280991456217433e82a900820b3414b815709aa04aa0abcd9304be0bac73c409980aa071400d80d321e62172030c0210046151c069920904b609c402a81c504ca184403084590cee0afc0e14061838a015430880d303f6151c12d8271004609944fb867d1f56055a02ac26700360f540e2826700aa061c516405588fa006c04c85c104ca0714133889d01a60f54030807500aa28ea0a0ca2b027f11e40ff40998036099413383d500c2122419b401b81a6071413285470abe161c231801b0762026444e8075236a09942af8463013201d4133809d0046151c00d82ed07d2071444e8021002628ec26c860102e604fc0fb409981a6151c2af801b038a099401182ed04b60fa42ee867d0281025e30e864680eb228c04d8de28037034c2af801b0eee07b412d84630a8e161c13381c504ca17ac2b786dd113a027419b8075221e295407f80e309560af430e8b3c80eb0cdc44e807503ee05cc1234075865a0cdc044875f012e47242e280dd01661c543858075009a39c44978e72812f008c01080130132025c0f18349027e0b5426b8a7d12490cb6196818e866f3bd47868b2323523774196c09b1145050630089f681a711fc305858504ce0cb40c381c5066e27ec32a86510b3e148c3358141088215f412d858504ca151c0f686db01a607f48938ba8866f19ac1bc41418c160502180c17502e20c046ba433386ca0a3a0c3c26501450506196826708fe180c335858504ca151c06a845508b6050426c885506d2061c12f432d8b0a071451641258b8604920e2c26704ca0712182c0330a2d0c066c08dab0ee6368a177cd910aa63c9a175c8670aa6158479342e58c3a0af2160c2cd1a910af6262883916490ad630d8646856715b48ad85251b22154c73a42a7800e02ca0e1c67d13ed06ee11890210375062e6cb81711c9d02ae2a180aa82ff035c0e1407f80da062a027c5810c1100ee39987df106601fc0bf804f0075033e065805a80771b941b6864d0926129430d853323ce153c2f6880d0df21bd43a280cf101e16f401d4131942e0cf450940f5826203d2122c6ed087619720fcc53d02e607e49254133826620d4430422d801e09120c7c00f1bc504be02d878e80ff088c3f08b2480f319ac097813106ca08b403c818f20ce01fa040c01b07ea0202073cb7506a62a6203dc0e70e4601ea152c5ad23c2450472a429d91ae177a13fc523056609fa14cce27082a3de2148c6431dfd098629e92e284bf1ca435a424992620aea11ccbbf061e2dca0e3cd63038e359a11ac66f06f507b613281ec8463255c4af8f3708063c9a08ed047124604720e6d0a5039a3fca0f9c6e303e644220adc35b055216ec967815b008e19641b584ba844b146c1e3421b8c76107a10ad0f9214d084657a834f15cd04f609e889c83df148c430859e83b7174c6f841d195be085444e41cf8b9a082a0e4c1fb020506b633f86f6835710340e441218a7a3fe2020c6ab10d9009e0208120802b009c00a41a7863e07ba0c1c5a307d1060621c848882fb0aa4290414d8a8e106206cc21b01b1052e00b822481fb03f4143828b1e8903f66f982891c5102563ed82ef0c6218b40be409382e607da02ac1cf174500d651d910b061e069c4a6400da246099c14580350cca0264021826325c23c1478b8efb1d3a00348f08a9f0e961d3c3b0881b050e47fc77540358a6e199404c8095012e06ac02a8181010a060c0fb889d19f207843a5876122b63bcc74c8eff20920a1c1978ee107ca04ac16b828b010a19ac0d6845b08aa08c434c86a1006a0bea02ac2590356199492c800f035a03f404c808904c60a1c05381d125a6267c8ad8ef31dfa39c4778855100aa13b43a587610dea1d5c0a5809320920eb44c18291066605320e8d1a908423a6477e8ea51ebe0cbc13b87610e9616b20d6c263114625120d5c665012e02641318441050e0a2c45184211ebe44a445b41a99cfe260c7a541a1861e29fa0c4c26d07d905a6147860d24010566146837e82ab010401c8dfc829f0c9c6ad41418bf6140c108411f9456227208dd15b1b3d040e904908681cb05cc03940db8a8218fc8a7852881ab369c0c4892a816f11fc0fb40ab8a7a3bf2051c89d03ee05cc04ed15b1b11020622b8080803b07440ed81a0800b135c1ed800f09e2120c05b83b9076e007431b84d90c16181c2fd8627023e19ac23c847f07d2127c1e68471057a08141a885a501b64b841b4818708de181401e87e50a4a001200ec4790146027400e80b7001e040c1e68fd908fe44ec30282a505a207dc2ef82870f8d028e08180b7099e0f6c051409d820602dc26783db013a028e97e80a31c2a0ff427d81aa813b02dc1dc83db020611c41e6800f0156035404e811b01ca05cc0ba895302d1046e23c889d22b6)))) (q (q (ReplayFast.packedGroup 6 0x714133854701a6096c132847f09ae012401a809d03ee02ac0b980550c2a144c44c85d7086501564758c750d7a39ba01ac049002a133c26b847f003a113c0118021001e006c00b81c504ce11042a380d304b6099401a88eb22b6015435e81a111e212a42038f5e80ab39d412f82ee8093071406986dd003a11fc010800f04ce096c132809d03ee02ac0b98c7522b639c2020d15b04ce096c132809d1ce2028c182402389b200840e280d3181d0086069825b002a02b4133801d001e099444e80231d1600cc01087530e1e01dc0b8915b0c95008e8ad8d9a804300cc8f0924b1eed007623f82650042034c23185470ab609c400d8017002a099c056825b029a040c00e88eb02ae04ac26c845a803b034c1328021003a2272010c02301a6071442e802109b2034c2a385870aba006c0e2826704b6099494182ff072a0a6c26b8103058223ac095825f006304c451840238042136406984630a8e161c2ae801b038a099c12d8265013a008c17f84d702060b04475818703ee1af401881f91dd9008e0e2826701a617ac2b78041030e008a020c1c501a617ac2b78023177e099400a8267013a05e406980ad04e2006c00b85470bd615bc254804116da11f40ff404185ca2cd2011ca17145e281c47c82e48043034c2a382710036005c0e28015015a050200dc0d3002a02b4220854704b6071413285eb0082006c01182e904e2161c2ad81fb004219f42ae86f10406199c0248a2b0bf20d6c14b4049869622743ad90150e5a11cc1b2830c8047006c0e2826501a6096c0119283002a11042f5856f0092288436e8b95099a2e3a024c01500360994069825b00464a0c0e2826708821b741a5847f01460a52011c01b01a6071460780150036115c06985470082008c00a801b0696071413380ad0882096c132866b01c6015480a894b0eb60b5417f82fd0cfa1b4c106843f010211ac143804880ab006c5c780d30a8e010400a844104b609942f5856f172a1b9c30b861b0c3a0bfc59540238036034c0e28265181e227200dc47f0035008606981c88037006c00a802109fa0012010c66b0a8e034c00d8015015a09c409f401b8cd6006c06980210bb61aac843402181a6005443d851309f6040c00a8547089e15fc0c1401b81a6151c02081c5002a099c056825b04ca0a24143802105c211e400d8a3b0046456c0a48e57020e3942011c05500463a2c13740559afe1e0a011d15b030a0522010c0d3038a1b7400a866b06ce0d6c010844f050e0a240e2826701a609942a3889d013a07dc0b98a3b1f5e13ec07d81ef0746239a010c0d30a8e01040e2826704b609942f582710cfa21740c38a31142608d450b401b81460c048ad8ce9205e35ba00ac267038a099400d889d013a005402a8a3a802b19ac1338547002a1a6406986a108b2006c13283d5113a118c0e285eb0ade228c0c7839f0406185c26b84d31142038c810910b016e0af405a401b838a034c3298611002b099c33580150042034c2a380410036096c0e28265006a0b5414380491176034c00a801d838a1b7200ac021050215bc2f581c501a60074132854704b60184941889d013a008403182d503ee05cc03380230036020c1028601012e0054882835b0365025e10282072132151c069800f056e04ca041c56f0bd60714069801d04ca151c12d80612506227404e802100c60b540fb817300ce008c020801b050e012421284c907aa0ee424a881e80cf220c44788a9012e222a031c0410c2a0a041b492ad040a211a030c265013a227402a80d3038a296c00e81c50bd615bc4f78a4f056a2882011c02101a6040c16a854704ca0ba412d804104e219f400e81c5014e217406981c50bd615bc0c38a2f142e0b94503401d8042034c00e8365020500761338021050e19ac1ea800f0042034c2a380410036008c00e804900c1007600e80670251018633584d90042006c06981c504ca075c26a842508d601842ef8e0507fe1bc40f74061913a378c8da4023840e083403181290092020a010c02304ce096c01080170036034c0e282650a8e018404c80c504e2161c904855f0e06244a062c01707aa0ed411b842f01461b740df8034816f034c2a380b707aa09c42ad819d03b102de2af83b10b0d0266030802309b2034c0e285eb0ade296c52b8a5d12f602646078a4f0c36191441b880112a902660e2932b1459018601184d9004202a406981c500c2295452b8a4712f6200c0628cca80c3008c13384d901a609940308103175204ec06a40618046099c26c8021002e006c13283d5046e074c06a40238046008400b801b01a60714132854708c6099c12d80350c02018410783e90abe217445e815b008e04ac159815680c3071401080610a8e099406980170046096c01a826708c61b742c88a7d003611bc84982b280c30a0c01040359a92144c0e1402380420a0c06980230042099c1ea81030a8e161c0e28265124a04ac5168187008e0b04084402384ca034c2a3855f0b0e0f3c04e800f113a0714011889b08fe07dc0b9862e8047008414180d30abe151c2c383cf038a09942108f5f2096421c0a582c1014628ea010c4630046008413381c504ca28ec01a889d013a01560b980b6806b071451d826701a6099439a85df04b623ac26c847f1ebe097a011c28f00423814267923e8043008400b80d3038a09942a380230b0e) (q (ReplayFast.packedGroup 6 0x380a02ec09120f1016e97f8091086d01562a082608097066402d40498d1e12f2021c5b914b100ae3e48629000a44ba00bc5311f8e12f2005c58d0455001e13f8933057d000e00b800b00063a9c14180071c0a10ac7b1815505023c7c7b4847f07763daa00bc00b00063a9c14180071c0a10ac7b1923f096a0a046fe8f1f0172393a005c0031d4e0a0c00580071ed237f4844874f103616c2005c0031d4e0a040058f57118e48fc00b84d5153d005e0018ea705023c7c0038f690d1e3dac3428283036a0cac72782cd11f5002e0038f6900063a9c1418dfd21121d3c40d87530e360a0478f858b011e3fec5b78f6b08fe393a003c003050a3a9a001c0031ed2001c1448f1e800f000c7b4802f000e3dac0058685002e3d9c04f82e70b59005e0058007002e1a147b582671b2e0b9c294401780063da431b822c8017000c7b4800b051637f2005c0071ed615040018f69005e4cb43a5874d0ec21be40058db10a0e005c7b3809f0ae5005e0038f6b265a1d2c3b0800b20923d5c00185e51ed1002e0038f6b00063da40178ef506623b0c007800b0c6e027c00ac8dd2401002e197932d0ea21e1c405834b005e22d412482e106260d3c2f9400780063da40038dfd00161a9c0028f670b5a1d2c3b0846107de3d5a005c007000a3d9c2d687530e5e0d2c19783311d86117c727832b1c9e000c7b4802f00f5001e001828b1ed1000e00b8007002a3c7c00580031ed600147b385ad0e961d848248b2d1ead000e2c6853d0d1e00ac3b082770006022412187510f260d640da909280571d2c276400b802e14f40054015802e14f4143800b9bfa055481940079c9e00547b3858d0016365c8d287530e1e005c3a5876104ee001c2958f64802b005c2c680151ed6208c3a5874f0ec2206c8b18dfd050e018a005c2631c9e00f400b858d0a7a3bd4121874b0ec2458c13b90491bfa001c00580891eae00ac0028f670096010c0da91228087393c01e82430ea21e4c3a5875704820d540338309049a39fa015c66b0086393c01e82430e961dc43ab8f6b00c2490c7b18ec30bce0434015805f00ba06a41709281201d005e29e832f009237f402a8081002e025c0308f6322de3e92030cf6b1c9e208c3a8880b00c23bd204bc0811ed60154197858d012e43dc1648f1f034613b204bc055020201246fe804701023dac00b8ef5065e025c38e85c9033e02ec3e58153042a159c12d8f66812f3dac276875110160b2478f868f1dea3dac25b8f64811b18fc043c17b062d005e02a80491bfa0cbc0438101058a005c18f90f6810f393c0408f6b00aa012419780871ec63e948b982c321b1021e4118751101637f48fa804a81030154197853d000a117c2ee8f671c9e00f40438ef5058e310c15d8e7f05c208fc3a5875724720202043c055065e117c727803d000a3d9c61f87530e5e11e47b18cc31ec901ee08c85af1ec9019e12c818a80ab01246fe8ec30662012e1438f1e809301247b5847f00ce163404680491ed6012c77a90890e961d8413a87530e361cbc01c832f0a7a393c02a80b1018601ec7618485010703ac69f407b99c20cd424b8083044205c403d405580ce01247b5804b1dea42243a98e4f0d561c3c19781b506d20b2c761808700aa3b0a043c2e105c639fc8ca82591e9634946cb4055820e0152033c0a90311012e02480a90b5609b41478f6b04ae012a02ac4791ec5012e16880051ece39fc293808080930cbc0248e4f00963b0c02a82c521ee0b8417a8e7f04c6365c8f5874b0eae48e41328f6680ab012c76180491c9e00e4197858d0a7a090c3a7881b00aa018e9888f1e80ab3bd408082c903ca0afc87b85c90bc20154853876d1eca036c6cb405584b63bd42b38f6680970124727808d00720cbc2c6853d053e17341218f1f0e961d543b880631dea01544bb8f630e86045c3c0868d0a9a012c2ce8e7e80c7079416783690d0a12f202ac04908f6393a024c53d0b1a00e4046903500aa06dc0de806304da012478f832f00ce021c04b812d1d85025e7d282c31dea18fc7b2408790461d4440585f3036a208c3a88787065e1a141b483d9065e3b0c19e917305860b8418a8ef480cf40d4136808d009201540de81b710461d44405875300723384089808300ce178c8a485f30a1a44ac38080cf0f1d019e2c68039097a40d40418055022606f40db88230e961dc401c8ce10d161a1c03380c3019621e4555408382ce059477a808184c6365a033c08700b61dfc3c7912d1a6603a41498bae80c7208c3a8880b0e961f4c3aa875319c225dc7b185cb208a03c47eb85b30e861c0496d866d0dc218642df8143019603e2030d0450b66062c133809e80ab0cbc411826d00923c7c01c87530e5e3f747b180551f4a0804761405582223f4408c8f6501de16bc1618ec2809302a42d58c7a8083280c07a8a6c806b22740f581d10c7a0a62011cdbf1ce6105473840218a6e30ec211401d826a116a00dd00108b6115c1e58856802f078c955400588f2008c132854701a6008400a801d0036005c05681ff0936127436186cb0da608140fe820d02ba001422b8565024a0fd491f884f05f60b5a011c26501a6096c0109283002a0074007801b015a07144fb90d1210e008c24d82af0081008e01080d304ca071412d928313ee11f40204021804207140698c0f0046008400e800f0036) (ReplayFast.packedGroup 6 0x133c1ed8ad1159a066c02c404b8052024c4fa811915860c2441d879d028a0d4c4c9822701fe264c44e817300962b141ad892482330d4c4c9811915a607cc565411982322b54190802a8233024c4fa830f119e00ec56784cf02be18cc24f857915a1024e0498080822f0464014409595ae2b1404a8993119e2984086861e812b264c04a8ac515920d3c56584490fe60c1c08b802882330c9c2f8411786ca17c203ccac915aa01e42c789f480f301e4086c4491595033e0678095064a4ba2067c611012b01c456b4093a56200a203cc029132a01c44cb807909562644958897a80f3263c26d897f019e262c18d8095131a0d34830407193262b5403c89f500e22b2203cc09300f200a2067c30b17e1024e5308acb0892084c564403180820a6c01f920b06b600c2009c17b012500460678190800f0a3c0088013000e0952070c51523523d5205bc2d90051022616b802880830b6c014403f85be00a657a803f0052135c58e8a6d161202242678b16807f1364014c8af15ea00a458c86eb133608a4847834b007e1ffc40287230f3e0e041838ac1217602a402080af161100fe375899b045213da014cb190dd6266c114816301c22c6c0868b1311ca13e43ff88050e4600a43cf814702c61bac4cd8229060e314456087f7260a00fc036834b032e02040848b1d042243941048657016d04360b18b19021a43a46288842821b038458d816316321bac4cd822901ea2c5c27b87f90fda06bc1838c51150e43cc7ec928308a22c7422e856b0cda096c25c8c450cc20f740d680b681c3163c58c407fa3523dda02ac8271cc22c8c001403d821a00f402a863f0c86456c7be4055916218f48ad8f78807b0434007803d11624b2486192df042e142412c87510ed63a4a01ec03d00fe460412c80e11c5d00f6086800f02ea00f43308b1b05b60b7c02a824322b61d2c3a987af0e5e1fa466184b3090604647bd8f6f249e12d44e382871eba045c7014119807a4b7c0f082591d11043603680ffa2b6003207bc2a10c8615d2078cf5108363a12074c2470bd20c3c5c28445135103560c681bf0db9034e1878a3a815b03a407f40ab81aa4baa025c73b033205fc02540838186088407b407fa2b63952029c0ad0b5202aa028c72f0e1e000403b403987ae0202006c00d04ce0272006c09d023203d477e82ab1df601fc0da800d1bb2020c0fb81c11dc20a0474c858d0072014475990890e961d3c40d805303ea3bc41c3854f0e8a17342ab4051813a046407a8efd00fe06d40068dd9010607dc0e08ee105023a642c6803900a236c41978ef7021a45cc2f380d303ea130c21640d3813a0aac07a8efd00fe06d40068dd921121d3c40d80539de63ebc7f240518ec21d2c41185568073027415580f51dfa01fc0da800d1bb2020c0fb81c1036e06f477d80f107163b841408e990b1a00e465b82591fce39c4368874b0aa21d14555833900a2014c0974083813a01fc0da800d1bb2020c1408e9901a611ec77b40d381ea3bf477d80d305563f9c3a5844d08fe3bfa069c5510245020e15580f51dfa00346ec8ee11fce1d44405847f08f63bfc7f68ef680ff027415581211bb201fc00681f703ba07541be808301a5048604e8121023100d623f803482433bec07a8efd265e205c3dc889d02420f34778854f024a11e477b87630245049644e82ab1df615c477f4121913a00e407a8efd02423b841408e9908aa105c094875d024904a60548efd1de63ebc91a871322cd049622a841703ea3bc420d812384b239c2090c0a901ea3bf477d834b0d9e0a3c3a586f50f5e3f8477981f50b6a10ac77884171dee153c8cd4119813a020412c80031df6003c77e82ab1ce247dc2b48817102237643aa881b05063a640908cf911462cb40fb4117881a0d5a089d2351b2904461b381098212180c01784c708763fba084c60301ea0912071c35b01c501e6192807881b30c6c06c410387960f0207dc68b0809009607a802481f314f48448139214103d6007808081d71f0c48c83e281d3443c1878a5481cf001413540e393420d0c05540df899607da01fc373018600fa06dc0db038e104c6cf40db838e10446b34035806a18ec14840078cd6001a06cc66b02b5035633581e681a719ac21740d18cd6083a067c66b0245030633580c0819719ac33e40c58cd605ba05fc66b109d02e6335817c816f19ac11740b58cd613ba058c66b0a0502b63358486815719ac1f440a3843a0562025c36f0095027e8ad8d90813318ec010409780660374153848e81030204047c45b136a02045dd8a3522b6000a01dc22300762c92040c081176a136454b84d717422f045b98089843a09cc0e68353081a42ca040c4cf010100ee3cd879f007502065b9808109a613541d04081936a2eec51a908e806300c44f4407f83c6003203dc2e12329012684580490ea2142c05f405b8912016c960805b047228ba02dc4d700ce016c58d807b136d016e03384d7136a136454b8b03034e1364220830700fe0d2c095890b11d60c740d882a91d3e48fc02d826880ff089c374830706fe1e7439d872501b201fc057808902220202044c69520e62e740d88b4e8103054c183891680ff072c06f811100fd01ee5d18bc30dca089c26c80e706fe1e7439d8a99015e188c1ce81b116a5019e5c48b7280c7153c2a88e7c80c3478411d85ad0072))) (q (q (ReplayFast.packedGroup 6 0x6c00a8011006a001c3af8021001e0ac4012828504f609e40688067003a249c7d7402589ae05a446e828e801f1d7c01082490a3a48240b4800f23761b747d7801c8037005401a80070ebe003407a8195047a1d2c3b0801b05060094015c32f0dba02748c48e9920920e3c779402581ea065411e87511016008412485c922b61b744928efd10923bfa00dc23301ea0054008825b006a001c3af8021001a0a3c00d82b104f609e406886dd023e02fc1df8025003b065411e874f10361d4440591a91dfa3b840f88efe80371d7c0808021049223348dd920902c243448ad83cb0302000a00ac035000e1d7c008825b002a006c0558192803703d40ca823d0ea2202c3a9870f0042042431b800d049229f42e4809f124a17d473d8f29020a3d0a00ac035000e1d7c07a8195047a1d4440580110afa0084084804f0c6e0a3c050888d01c6092453e85c9054617d44b44011801a09ac02c80078052001c01a8021055a0014657801b09ae00ac008800f00290046006811d09ae004426b8a7c8023065411e87510f0e0b8401d800d013e007405480470022409c448823125a611040bd8311006e25ea00ec28f237600c200dc00524d203d40028caf04b60b84119805b008e007453e8111098e0d8c28f801b1ebe45fc03a915b015a000a00ec0f5032a08f43a88787002218d4813820d0462007422d84570b0602c202dc0f5195e0a3c8dd803114fa131c1b18303041a03d47af801d1c0900c60ca823d0ea21e1c17082a30023003404f91a908424bc40468f28800f001c23f8034800f00341358251006a04040108011023a00c407a92ab0f96152c0034031801a135c13582f705c20084657805b008e0a2c018809b14fa017c04f846f02f6249202dc00d04d603d4127854b051e031413e80be802303d402d802902c6152c006826b05ee093c12882e1004232bc15680c5002209f4147809b00be29f41b1805280bf25b411e87510f0e1ce418b92d30841016e07a854b001a09ac12880350202008402d92ab000e1f2a02dc23301ea152c006826b05ee093c01a8021018a02fc2218376806b008401f8005005200d400680e700b3465401c4035804200fc002861100420aa4006819100b21af48ad803480b3003404f860505e6344c492402180420b24014402180420b2c0144037851a42a201ac03d013a366c0ba8d6e80630be405a4021850e008416180288043456c018800f001a009c14d819504861d4c397870f006a00f43db8077006e096c0104037800238ba010c00d007a065401382430ea61c3c03b875110161cbc01b8001004100c6144915b0061011606d8d66806300340c88029053600d401e8030806b0034013819504861d4c3978191013a358c6b78d9b006a05d4603897a807b40bc96b403186ce00c201bc00d004e3dd47bd81f91ca900d60068027032a090c3a587610ea602746b18d9f1ade36846cd81750c7e03e401b8329067a0a048b18d788043151406f8020803f395c7bd848b1d0d0036014801f026e099c006800f25c2098c03680ff00fa096400f823d0e9a1be402c803d079a00d405f915b0136011404284dd0c86018a01ac26300b6135c036800d01fe016400f813b008a01f405f800f04ce11fc01a860d014a09e4151802d11e100d600f847b08fe098c02d84d700da003407f803b00b200f4220813b008a029c8ad8267001e4b8411e87510f0e09641a582c90dba052419f82e1020e01c401a8f6e808b034c5f2403d80b2099c006800f25c208f43a686f904c601b407f807d00b6135c12c801f008a00f403c8283050e078c813823114fa02e436e403d80b200ec131806d01fe016c26b801f16f628ec069829d13822fa45ea813b0186051c2678a9f05e22f72006c01f21fa017c085825904c6099c03680610e961bd40068455082e03fc8ad80c8801b098c1c1806d22b6003401e800280f303dc2ba838d081d016e131806d011e03fc03e826701ea4b8411e874b0dea096400f80bf06464a2c8ad86dd00b60f3422b84170191016e94183d3000608940e980cb055a030201ec05b16e5007e131808101e6099c15287530f56020400792e100da03fc12c803b003e11041e6803d24aa0a943a686f90e961d5c97080cf010a190c7a88e8500f22d044c140859eea479c7a7403d81a6025200fc08104ce0f4c1c18259010a135c007806d01fe00f494584d90c02456c00186dd003e4a0c0df8a7d1156089406080cb01d2097416592f0819f0a943a887870e961bd403680c900c6137403c83dd12f60c64113821e810b020404280cf08ae105c04083cd04ce0a943a987ab0e961bd400792e100da03fc12c925501930324486864301e1033e0408267070600f412c80ce81a7034c5bd40cf87a6003c03680ff251618048ad800303a61b7406a83b10182089445540c980c603c204acb7b147646a418482a50ea21e1c0318079062d024e7ba838d1d0501e67ba81751ca901c6189828d00e1018e03180c880e30dfc3ce87250fee277202cc267029d012e7438e751cd63a2435b8e6680772b2401d8ad709ae2b4c01480f503be033c03c403b8076298426c8ad300762984342809506c2045c038403b812627d44c9811915860c2401d8ad3021a210a01dc0290096024c4fa811915860c2441d8797028a264c11388cf06da0c9c56a808100b200ec56740599326) (ReplayFast.packedGroup 6 0x2200cc03324961d443c3800b0032006a00ecf791d063d6c2e6820b02063d3a00dc0071d5e399c7558e95002a3a6200cc03300ad005e0038e071b8237646e78e01002b18fc0bd921880271d443c387530e1e378471180eb075605ec705807b062d0026019924b0e9e206c29e8b7b153e028c3cb87891ff2256485b8b58800300cc0058007001a0224020834b01ce08ec3a9872f0e1e064400a801312f6000403b8009002e006408a80af04b603f200cc00700160054006804101ce000412d8e648003002c0068015002600cc003804101ce08ec3a9870f0e5e02241f9807700360a1c00c80011cb61f1c214805c803700cc005823b0ea61c3c00a801300ee1eac39791b90002395a00cc00b001a064400a801312f600cc11d87530e1e1cbc03b80011cc203746de401780160054009800d032228ea009c0130e5500560058015002e004c0b8889c802f00cc11d80510ea5005600a8017000e002c1438088802f005c005800d000e0104073825b0372395200bc00b001a001c02080e704b646a472a40158016001c0448287002a002c0fb853d006608ec3a686f9262a193a00ac00b03ee14f4019823b0e9a1be43a987ab23724c54729400fa5ea164a005d15b005e002c13282571d0e3dec00685191b3d002e8ad8029002a0b3c006800b013e0b4c6d080071afa173434782651b3a086c6cd400ba2b609940148033002a0b4c167802f000e002c0f1838f001e137412b82831206012a007c01500520b4c0f1838f24961d2c167802f04ae0a0c752864108f62dec54f8353001d002e12b800d005e005c00381490052005416782d300160bcc23b8f7c801700bc0038017029200a400a82cf05a6002c7948e070a2a3d54240829f1d5d002e0178017000e0524014803324961d3437c875110161d2c00a82cf0b9a0064005868f086224244638eaa803339d43e281da802f095c0148017002a0b3c019924b0e9a1be43a7881b0e961ebc3ab82d3005e006400d8ff71ef9006e22080070036094c27a8e0701c20a7c8c18eae8037001c00d84f51d12381c28a8f61053e0094125401b8d1e3fec285858b04363d6a00cc2f31cea076c3e28968802f0994014801505a6001c00b803324961d3437c874b0ee21d84167802f04ae0a0c00e8176802f09940148015059e000c019924b0e9a1be4169802f0032104c2ba8427002d0066001803324961d3437c87530e3614f400f80971c0500568ad8015001a009c925874d0df214f41328d9d001a095c8fb8d72802b456c132801b0a7a001c00c8173002a1fec764401580360064006802724961d4c387852b01ca01340148015001a009c925874d0df21d2c3b8876104ae3a24168801c803300a4003801905ba00547918ec705063aac03284791ed9007600392410a32141c2848e751cd60a0c3838e668037099472a800d004e492c3a686f90a7a095c8fb8e2e80330a1c00ac00d0032005404f915b001a14f40038d6f1afa0ae46b14015a2b600540148019001a009c192801b02e625ec12b924b0ea61c3c00e81730a7a14ac2a9806f038239d200ec4c11b81006e00c8265001a009c92587530f561d2c3d78757005e095c00d4015a2b600540068d631ade001c6be80ef0032027c0e08fd0802b001c00c8265001a009c92587530f561d2c3d787570dea00bc12b801b1c023c8c7ba8ec7002a070414f856903563aac0018f5b25f2100491d84291e9d006e00386051c6a36d472a829f006a15a401885151c660f2472592351c9a10a42004019803200a4168826504ae456c006802724961d444058007003636741d98d7c80370034013924b0e9a1be4003801b003a0614764401d801a009c9258751101600aa00dce550a8a1f147174019805e099400c8f7503d646a200cc00d0032366c5918d68803333a412b826500520b44006802724961d4c3d5871b0e961dc43ab8325005e006c01482d119d2095c132800d004e492c3a686f90ea61c3c3a587710eae14f401780071212456c0498e83029200747bc80150c7248e463a8c91248605b406b832f23760064755401b800e00348dc8e831d8e38047bc80152472006c2e6924301f60a0419980211d5500d61258e2f034a46e2018c00d004e015481d85691b6900ae01981f901321512012c3c92469007601482d1059e095c0158029059e0b440128257003a46ac6e2855124810096003802509e900ae2a28e2709823722012c0071b5e03946e94021814e00661498018803f490428391f2803b36b43e28db88037030c06380b2802b3a0c1f08f74800f00a4003826504ae001c017800d058a009c16382170ea61cbc3a58757032a00ec010829b002a456c0068027013e181479181f90ad9005600a804922b600340138e571ef6007c08d8e8701da01cc91c8083192100568ad800d004e085c3a9872f0e961d5c2a28f7d1efe368474480ed25be48e4182808325b1003e179856d1e523a8473a82191e41001e01480070276008401f8005054a1d4c387800d01ce005400d80f5001d006e0068027232a0f5c033809d22b600f48e58ef0802b008401f8005029d003e0068021000e02f401f80e705f2184c17b80b5018a02ec1bb4007805200d4003875f004249a40074011a39631d473e400f806a001c3af800d002a006c00782830516065411e874b0ec200ac26b802122b61b7453e8ee0801f)) (q (ReplayFast.packedGroup 4 0x2c00480170066065412187510f0e001c12d8014802f002c0048033032a090c3a987ab0e9a1be40e8801725ea14b47cf4017801600240e88033032a090c3a686f90a5a3dea009c013000a004c00480330016001c0ca82430ea61c3c3d58017003e096c0a8817b1db2352c7ce8f8302d63a4200fcf5307563dda00bcefd25ea3c62009c00900664b8400982430ea61c3c00b915b1ea615dc7bb401da5c2090c3a587710016003413580071d963dc403d868c8037002c0038287016d006600c825b000a0024003800b0066065412187510f0e46a400acefd1d963a1c7bb80151efd0066004803300164b8412191a900fe1d3477e8f7b0c86156200bcf9b07563e12009c033001608ec3a686f90ea61c3c3a586f500123c5c29b8f171e0217dc44e40098002002c003800908fe02da008c5ff0086014a004c28700520d9c1ad836500020b541a5803324961d443c3800b000e003414080090102004c59181e9081a022c001801104b60f5c83d856b0122465442982e112123ebc0168086802300cc92587510f0e1d4c387874b0a7a002c006826b00360f2c2c68011003a05ec7788eff039e008a009c00100520b54005803324961d3437c801704b603ac2968012802f00a400082d50066492c3a887870016456c00b4009801646a400c825b0cc2) (ReplayFast.packedGroup 3 0x3d4040800b001a0024073806b001e15ac0348005000600040148007050e0a0c12a80910112027c06c855515ee049c0088a7c801f02040048005001a0f5a004c01b0007003400191c90016000404e8007000a456c6be8da11b3618fc8a4400381ea002c006826b0002001c00480610e961d4c3d787ab0006017400684170852043c2e78d9f0226358a001c00d00c21d4c3d58001008a173c6cf8d6300063672004c00d0071000e2b48002800303d4007800522b600cc000800f0012004c23e801c801f002c00380b7050e005c019819504861d4c3d580130032005400783cb08aa10a497a80cc802b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25797 : (runProg 6 (evenMask 217) (s25797,get4 s25797 0) p25797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h56 h82 h84 h86 h88 h98 h102 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s25797 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z745 79),(R Z4975 u26 26),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1923,(R (R Z5835 u56 56) u120 120),Z1923,Z1923⟩,⟨(R u106 Z3001 106),(R (R Z6996 u98 98) u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z182,(R Z4048 u72 72),Z182,Z182⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z5138 u36 36) u96 96),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z6167,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u127 Z3166 127),(R Z7356 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4492,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,(R (R Z5547 u26 26) u36 36),Z1390,Z1390⟩,⟨(R u49 Z2509 49),(R Z6566 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3325,Z7658,Z3325,Z3325⟩⟩,⟨⟨Z593,(R Z4756 u72 72),Z593,Z593⟩,⟨(R Z1631 u24 24),(R Z5726 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u84 Z2688 84),(R Z6813 u108 108),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3577,Z7774,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z763 15),(R (R (R Z5009 u56 56) u96 96) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1990,Z5942,Z1990,Z1990⟩,⟨(R u63 Z3037 63),Z7025,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4106,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1256 u17 17) u26 26),(R Z5163 u102 102),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨(R Z2240 u108 108),Z6340,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u110 Z3215 110),(R Z7434 u98 98),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨Z486,(R Z4588 u36 36),Z486,Z486⟩,⟨(R u84 Z1429 84),(R Z5589 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2533 113),(R Z6612 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3393,(R Z7691 u98 98),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4838 u72 72) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1783,(R (R (R (R Z5758 u36 36) u56 56) u102 102) u120 120),Z1783,Z1783⟩,⟨(R u113 Z2739 113),(R Z6847 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3874,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),Z5030,(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨Z2030,Z6031,Z2030,Z2030⟩,⟨Z3088,(R Z7118 u98 98),Z3088,Z3088⟩⟩,⟨⟨Z300,Z4184,Z300,Z300⟩,⟨Z1287,(R (R (R (R Z5428 u26 26) u56 56) u87 87) u120 120),Z1287,Z1287⟩,⟨Z2321,Z6463,Z2321,Z2321⟩,⟨(R u127 Z3248 127),(R Z7589 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z512,Z4644,Z512,Z512⟩,⟨Z1494,(R (R Z5650 u56 56) u120 120),Z1494,Z1494⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6669,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3462,(R Z7725 u108 108),Z3462,Z3462⟩⟩,⟨⟨Z688,(R (R Z4874 u72 72) u102 102),Z688,Z688⟩,⟨Z1812,(R (R (R Z5787 u36 36) u56 56) u120 120),Z1812,Z1812⟩,⟨(R u63 Z2826 63),(R Z6922 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3994 u26 26) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1006 84),(R (R (R Z5099 u56 56) u87 87) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2096,Z6123,Z2096,Z2096⟩,⟨(R Z3121 u108 108),Z7156,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z375,(R Z4400 u26 26),Z375,Z375⟩,⟨Z1341,(R Z5520 u26 26),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6541 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3265 63),(R Z7633 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z562,Z4714,Z562,Z562⟩,⟨(R u86 Z1534 86),Z5700,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2624 113),Z6719,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3517,(R Z7747 u98 98),Z3517,Z3517⟩⟩,⟨⟨Z714,(R Z4907 u26 26),Z714,Z714⟩,⟨Z1874,(R Z5812 u102 102),Z1874,Z1874⟩,⟨(R u113 Z2953 113),Z6979,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3767,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z749 79),(R Z4982 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1930,Z5856,Z1930,Z1930⟩,⟨Z3006,Z7001,Z3006,Z3006⟩⟩,⟨⟨Z194,(R Z4068 u26 26),Z194,Z194⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R (R Z5145 u56 56) u96 96) u120 120),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2193,(R Z6256 u98 98),Z2193,Z2193⟩,⟨Z3184,(R Z7361 u98 98),Z3184,Z3184⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4504 u56 56) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1400,(R (R (R (R Z5556 u26 26) u56 56) u102 102) u120 120),Z1400,Z1400⟩,⟨(R u49 Z2515 49),Z6579,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3342,(R Z7668 u108 108),Z3342,Z3342⟩⟩,⟨⟨Z608,(R Z4767 u72 72),Z608,Z608⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5739 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,(R Z6819 u98 98),Z2700,Z2700⟩,⟨Z3589,Z7801,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3847,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z767 15),(R Z5015 u36 36),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2004,(R Z5991 u98 98),Z2004,Z2004⟩,⟨(R u127 Z3051 127),Z7034,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z247,Z4114,Z247,Z247⟩,⟨Z1262,(R (R Z5169 u56 56) u120 120),Z1262,Z1262⟩,⟨Z2252,(R Z6411 u98 98),Z2252,Z2252⟩,⟨Z3221,(R Z7447 u98 98),Z3221,Z3221⟩⟩,⟨⟨(R u106 Z492 106),(R Z4606 u102 102),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1436,(R (R Z5599 u96 96) u102 102),Z1436,Z1436⟩,⟨(R u113 Z2537 113),Z6627,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3412,(R Z7696 u98 98),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R (R Z4856 u56 56) u72 72) u96 96) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1787 u36 36),(R (R (R Z5765 u36 36) u56 56) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2750,Z6867,Z2750,Z2750⟩,Z3637⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3880,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z936,Z5034,Z936,Z936⟩,⟨Z2045,(R Z6064 u98 98),Z2045,Z2045⟩,⟨Z3094,(R Z7123 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z315 15),(R Z4352 u87 87),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1320,(R (R (R (R Z5461 u56 56) u87 87) u96 96) u120 120),Z1320,Z1320⟩,⟨(R u110 Z2330 110),Z6491,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3252 127),(R Z7594 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4680,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1499,(R Z5659 u96 96),Z1499,Z1499⟩,⟨(R u113 Z2572 113),(R Z6680 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3467,(R Z7733 u98 98),Z3467,Z3467⟩⟩,⟨⟨(R Z695 u46 46),(R Z4879 u72 72),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1817,(R Z5792 u102 102),Z1817,Z1817⟩,⟨Z2912,Z6931,Z2912,Z2912⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4018 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1016 84),(R (R Z5106 u26 26) u102 102),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z2107 u42 42),Z6135,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3125 63),Z7321,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z379 u24 24),(R (R (R Z4411 u26 26) u56 56) u120 120),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1350,(R Z5531 u26 26),Z1350,Z1350⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6546 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3271 63),(R Z7638 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z569,(R (R Z4726 u56 56) u120 120),Z569,Z569⟩,⟨(R Z1549 u96 96),Z5707,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2635 113),(R Z6726 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3525,(R Z7752 u98 98),Z3525,Z3525⟩⟩,⟨⟨Z718,(R Z4911 u36 36),Z718,Z718⟩,⟨Z1893,(R Z5816 u102 102),Z1893,Z1893⟩,⟨Z2961,Z6983,Z2961,Z2961⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3795,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z753 79),(R Z4991 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1937,(R (R Z5863 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u106 Z3010 106),Z7010,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4080 u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1141,(R Z5151 u36 36),Z1141,Z1141⟩,⟨Z2211,Z6284,Z2211,Z2211⟩,⟨(R Z3198 u46 46),(R Z7390 u108 108),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z459,(R (R (R Z4544 u56 56) u96 96) u120 120),Z459,Z459⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5573 u26 26),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2525 113),Z6591,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3359,(R Z7673 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z615 u108 108),(R (R (R Z4803 u36 36) u72 72) u87 87),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5748 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2717 49),(R Z6829 u98 98),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3598,(R Z7824 u108 108),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z791 79),(R Z5020 u36 36),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2010,Z6000,Z2010,Z2010⟩,⟨(R u127 Z3062 127),Z7066,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4136 u26 26),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1268,Z5183,Z1268,Z1268⟩,⟨(R Z2265 u42 42),Z6444,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u63 Z3233 63),Z7567,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4616 u102 102),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1452,(R (R (R Z5605 u56 56) u96 96) u120 120),Z1452,Z1452⟩,⟨(R u49 Z2542 49),(R Z6636 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,Z7705,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4863 u36 36) u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1796,(R Z5777 u36 36),Z1796,Z1796⟩,⟨(R (R Z2777 u22 22) u56 56),Z6889,(R (R Z2777 u22 22) u56 56),(R (R Z2777 u22 22) u56 56)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z952 84),Z5047,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2077 u102 102) u120 120),Z6091,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨Z3099,(R Z7131 u98 98),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4360 u56 56) u87 87) u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1327,(R (R (R Z5500 u56 56) u87 87) u120 120),Z1327,Z1327⟩,⟨(R u110 Z2378 110),Z6497,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3256 127),Z7602,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4688,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1510,(R Z5668 u36 36),Z1510,Z1510⟩,⟨(R u49 Z2598 49),Z6703,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3493,(R Z7738 u98 98),Z3493,Z3493⟩⟩,⟨⟨Z703,(R Z4890 u72 72),Z703,Z703⟩,⟨Z1863,(R Z5803 u102 102),Z1863,Z1863⟩,⟨(R u49 Z2927 49),Z6962,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3696⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4032 u72 72),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1038,Z5115,Z1038,Z1038⟩,⟨(R u106 Z2113 106),Z6143,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3140 63),(R Z7333 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4422,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1364,(R (R Z5537 u26 26) u96 96),Z1364,Z1364⟩,⟨Z2454,(R (R Z6551 u98 98) u108 108),Z2454,Z2454⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7643 u98 98),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z579,(R (R Z4737 u26 26) u72 72),Z579,Z579⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5713 u36 36) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6741,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3553,(R Z7757 u98 98),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z731 15),Z4919,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1911,Z5826,Z1911,Z1911⟩,⟨(R Z2987 u26 26),(R Z6987 u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z759 15),(R (R Z5003 u96 96) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1978,(R (R Z5869 u56 56) u120 120),Z1978,Z1978⟩,⟨(R u63 Z3023 63),(R Z7017 u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4092,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1154 u24 24),(R Z5155 u36 36),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2235,(R Z6310 u98 98),Z2235,Z2235⟩,⟨(R u110 Z3209 110),(R Z7424 u98 98),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4576 u36 36),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R (R Z5581 u26 26) u56 56) u120 120),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u113 Z2529 113),Z6599,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3376,Z7687,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4815 u26 26) u72 72) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5752 u96 96),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2731 113),(R Z6842 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3615,Z7832,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3864,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5025 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2025,Z6019,Z2025,Z2025⟩,⟨Z3082,Z7107,Z3082,Z3082⟩⟩,⟨⟨(R Z273 u22 22),Z4168,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1282,(R (R Z5190 u56 56) u120 120),Z1282,Z1282⟩,⟨(R Z2316 u46 46),(R Z6454 u98 98),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u63 Z3239 63),Z7577,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4634,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1470,(R Z5623 u102 102),Z1470,Z1470⟩,⟨(R u49 Z2546 49),Z6663,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3455,Z7711,Z3455,Z3455⟩⟩,⟨⟨Z677,(R (R Z4867 u36 36) u72 72),Z677,Z677⟩,⟨Z1800,(R Z5782 u36 36),Z1800,Z1800⟩,⟨(R u86 Z2797 86),(R Z6896 u108 108),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3974 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5052,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R (R Z2081 u72 72) u120 120),Z6107,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨Z3112,(R Z7136 u98 98),Z3112,Z3112⟩⟩,⟨⟨Z357,(R Z4374 u26 26),Z357,Z357⟩,⟨(R Z1336 u82 82),(R (R Z5510 u26 26) u96 96),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z6536 u98 98),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R u127 Z3260 127),(R Z7625 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4704,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R (R Z5677 u56 56) u102 102) u120 120),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2610 49),Z6711,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3500,(R Z7742 u98 98),Z3500,Z3500⟩⟩,⟨⟨Z708,(R (R (R Z4898 u56 56) u72 72) u120 120),Z708,Z708⟩,⟨(R Z1869 u108 108),(R Z5807 u102 102),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2943 113),(R Z6972 u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R (R Z4039 u56 56) u72 72) u120 120),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u86 Z1057 86),(R Z5128 u36 36),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u110 (R u106 Z2168 106) 110),Z6159,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R u127 Z3162 127),(R Z7348 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4464,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1382,(R (R Z5541 u26 26) u96 96),Z1382,Z1382⟩,⟨Z2479,(R Z6560 u98 98),Z2479,Z2479⟩,⟨Z3320,(R (R Z7647 u98 98) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z583,(R Z4747 u72 72),Z583,Z583⟩,⟨Z1619,(R (R Z5721 u96 96) u102 102),Z1619,Z1619⟩,⟨(R (R (R Z2672 u20 20) u36 36) u56 56),(R Z6783 u98 98),(R (R (R Z2672 u20 20) u36 36) u56 56),(R (R (R Z2672 u20 20) u36 36) u56 56)⟩,⟨Z3560,(R (R Z7762 u98 98) u108 108),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4968 u26 26) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1918 u102 102),Z5831,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6992 u98 98),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z746 79),(R (R (R Z4976 u26 26) u56 56) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1925,(R (R Z5836 u56 56) u120 120),Z1925,Z1925⟩,⟨(R u106 Z3003 106),(R Z6998 u98 98),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u84 Z183 84),Z4050,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5139 u96 96) u102 102),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2189,Z6168,Z2189,Z2189⟩,⟨Z3175,(R (R Z7357 u98 98) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z441 65),Z4496,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1392,(R (R (R (R Z5548 u26 26) u36 36) u56 56) u120 120),Z1392,Z1392⟩,⟨(R u49 Z2510 49),(R Z6567 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3326,Z7660,Z3326,Z3326⟩⟩,⟨⟨Z599,(R (R Z4757 u72 72) u96 96),Z599,Z599⟩,⟨Z1659,(R Z5727 u96 96),Z1659,Z1659⟩,⟨(R u84 Z2689 84),Z6816,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3578,(R Z7789 u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z764 15),(R Z5010 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1998,Z5959,Z1998,Z1998⟩,⟨(R u127 Z3045 127),(R Z7028 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4108,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1257 u17 17) u26 26),Z5166,(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨Z2241,Z6344,Z2241,Z2241⟩,⟨Z3216,(R Z7444 u98 98),Z3216,Z3216⟩⟩,⟨⟨Z488,(R Z4592 u102 102),Z488,Z488⟩,⟨Z1430,Z5596,Z1430,Z1430⟩,⟨(R u113 Z2534 113),Z6619,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,(R (R Z7692 u98 98) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4839 u36 36) u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1784,(R (R Z5759 u36 36) u102 102),Z1784,Z1784⟩,⟨(R u113 Z2743 113),(R Z6851 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),Z5031,(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨Z2032,Z6032,Z2032,Z2032⟩,⟨Z3091,Z7119,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4316 u26 26) u87 87),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1315,(R (R (R Z5440 u56 56) u87 87) u120 120),Z1315,Z1315⟩,⟨(R u110 Z2326 110),Z6464,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3249 127),(R Z7590 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4648,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1495,(R (R Z5653 u36 36) u96 96),Z1495,Z1495⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6670,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3463,(R Z7726 u108 108),Z3463,Z3463⟩⟩,⟨⟨Z692,(R (R Z4875 u72 72) u102 102),Z692,Z692⟩,⟨Z1813,(R Z5788 u36 36),Z1813,Z1813⟩,⟨(R u127 Z2846 127),Z6925,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3996 u26 26) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5103 u26 26),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2099,(R Z6130 u98 98),Z2099,Z2099⟩,⟨(R Z3122 u108 108),(R Z7165 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4404 u26 26),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1343,(R (R Z5521 u26 26) u96 96),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6543 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3267 63),Z7635,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z565,Z4716,Z565,Z565⟩,⟨(R u86 Z1535 86),Z5704,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2632 113),(R Z6721 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3521,(R Z7748 u98 98),Z3521,Z3521⟩⟩,⟨⟨(R u110 Z715 110),Z4908,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1885,(R Z5813 u102 102),Z1885,Z1885⟩,⟨(R u113 Z2955 113),Z6980,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3774,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z750 79),Z4986,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1931,(R (R Z5857 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u106 Z3007 106),Z7006,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u1 Z199 1),Z4070,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5146 u96 96),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2197,Z6272,Z2197,Z2197⟩,⟨Z3188,(R Z7365 u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z450 65),Z4506,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1401,(R (R Z5558 u26 26) u102 102),Z1401,Z1401⟩,⟨(R u49 Z2518 49),Z6580,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3352,Z7670,Z3352,Z3352⟩⟩,⟨⟨Z612,(R (R Z4800 u72 72) u87 87),Z612,Z612⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5741 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),Z6821,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3591,Z7806,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3848,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z768 15),(R Z5017 u36 36),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2006,(R Z5992 u98 98),Z2006,Z2006⟩,⟨(R u127 Z3056 127),Z7035,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z249,Z4116,Z249,Z249⟩,⟨Z1264,Z5178,Z1264,Z1264⟩,⟨Z2261,(R Z6412 u98 98),Z2261,Z2261⟩,⟨(R u110 Z3222 110),(R (R Z7448 u98 98) u108 108),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4608 u102 102),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u84 Z1440 84),(R Z5602 u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2538 113),Z6628,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3415,Z7697,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4857 u72 72) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1788 u36 36),(R Z5766 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2753,(R Z6869 u108 108),Z2753,Z2753⟩,Z3639⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨(R (R Z940 u17 17) u20 20),Z5035,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R (R Z2051 u36 36) u56 56),Z6079,(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,⟨Z3095,(R Z7128 u98 98),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z317 15),(R Z4356 u87 87),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1321,(R (R (R (R Z5478 u56 56) u87 87) u102 102) u120 120),Z1321,Z1321⟩,⟨(R u110 Z2331 110),(R Z6494 u98 98),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u127 Z3253 127),(R Z7595 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4682 u56 56) u120 120),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1500,(R (R (R Z5660 u56 56) u96 96) u120 120),Z1500,Z1500⟩,⟨(R (R Z2593 u82 82) u98 98),(R Z6681 u108 108),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3488,(R Z7734 u98 98),Z3488,Z3488⟩⟩,⟨⟨(R Z696 u46 46),(R (R (R Z4880 u56 56) u72 72) u120 120),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1850,(R (R (R Z5793 u56 56) u102 102) u120 120),Z1850,Z1850⟩,⟨(R u49 Z2920 49),(R Z6936 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3688⟩⟩,⟨⟨⟨Z139,(R Z4020 u72 72),Z139,Z139⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z5110 u26 26),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R Z2108 u42 42),Z6136,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3126 63),(R Z7322 u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z406,(R (R (R Z4412 u26 26) u56 56) u120 120),Z406,Z406⟩,⟨Z1355,(R (R (R Z5532 u26 26) u36 36) u96 96),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6547 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3274 63),Z7640,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z573,(R (R Z4728 u56 56) u120 120),Z573,Z573⟩,⟨Z1553,(R (R (R Z5708 u36 36) u96 96) u102 102),Z1553,Z1553⟩,⟨(R u113 Z2636 113),Z6729,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,(R Z7753 u98 98),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z726 15),Z4915,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1894,Z5823,Z1894,Z1894⟩,⟨Z2965,Z6984,Z2965,Z2965⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3797,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z754 79),(R Z4992 u36 36),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1940,Z5864,Z1940,Z1940⟩,⟨(R u106 Z3011 106),(R Z7011 u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4084 u36 36),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1142,(R Z5152 u36 36),Z1142,Z1142⟩,⟨Z2214,Z6287,Z2214,Z2214⟩,⟨(R Z3200 u46 46),(R Z7391 u108 108),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z460,(R Z4548 u96 96),Z460,Z460⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R (R Z5574 u26 26) u56 56) u120 120),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u113 Z2526 113),Z6592,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3372,(R Z7680 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R Z616 u108 108),(R (R (R (R Z4810 u56 56) u72 72) u87 87) u120 120),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5749 u96 96),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u49 Z2718 49),(R Z6834 u108 108),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3602,(R Z7825 u108 108),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3860,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z5021 u102 102),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2015,Z6003,Z2015,Z2015⟩,⟨(R u127 Z3063 127),(R Z7072 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4146 u96 96),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1274,(R (R Z5184 u56 56) u120 120),Z1274,Z1274⟩,⟨(R (R Z2266 u36 36) u42 42),Z6448,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u63 Z3235 63),(R Z7568 u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z499,(R Z4620 u102 102),Z499,Z499⟩,⟨Z1455,(R Z5607 u96 96),Z1455,Z1455⟩,⟨(R u49 Z2543 49),Z6644,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3434,Z7706,Z3434,Z3434⟩⟩,⟨⟨Z669,(R (R Z4864 u36 36) u72 72),Z669,Z669⟩,⟨Z1797,(R Z5779 u36 36),Z1797,Z1797⟩,⟨(R Z2778 u22 22),Z6890,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3886,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z953 84),Z5049,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R (R Z2078 u72 72) u102 102),Z6092,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨Z3101,(R (R Z7132 u98 98) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z344 79),(R Z4364 u87 87),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1330,(R (R (R Z5503 u56 56) u87 87) u120 120),Z1330,Z1330⟩,⟨(R u110 (R u106 Z2380 106) 110),Z6524,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u127 Z3257 127),Z7611,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4692,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1516,(R Z5670 u36 36),Z1516,Z1516⟩,⟨(R u49 Z2606 49),Z6704,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3495,(R Z7739 u98 98),Z3495,Z3495⟩⟩,⟨⟨(R u110 Z704 110),(R (R (R Z4891 u56 56) u72 72) u120 120),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R (R Z5804 u56 56) u102 102) u120 120),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u49 Z2929 49),(R Z6966 u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3697⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4034 u72 72),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1044 u17 17) u22 22),(R Z5116 u96 96),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R u106 Z2115 106),Z6147,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3151 127),Z7341,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4428 u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1366,(R (R Z5538 u26 26) u96 96),Z1366,Z1366⟩,⟨Z2471,(R (R Z6552 u98 98) u108 108),Z2471,Z2471⟩,⟨Z3317,(R Z7644 u98 98),Z3317,Z3317⟩⟩,⟨⟨Z580,(R Z4738 u72 72),Z580,Z580⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R (R Z5714 u36 36) u56 56) u96 96) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2669 u20 20) u56 56),(R Z6769 u98 98),(R (R Z2669 u20 20) u56 56),(R (R Z2669 u20 20) u56 56)⟩,⟨Z3555,(R Z7758 u98 98),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z732 15),Z4920,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1912,Z5828,Z1912,Z1912⟩,⟨(R (R Z2988 u26 26) u42 42),Z6989,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z760 15),(R Z5006 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1980,(R (R Z5872 u56 56) u120 120),Z1980,Z1980⟩,⟨(R u63 Z3024 63),Z7019,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4098,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1235,(R Z5156 u36 36),Z1235,Z1235⟩,⟨(R Z2236 u108 108),(R Z6311 u98 98),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3210,Z7426,Z3210,Z3210⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R (R Z4578 u36 36) u56 56) u120 120),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u84 Z1422 84),(R (R (R Z5584 u26 26) u56 56) u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u113 Z2530 113),Z6603,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3378,(R Z7688 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R (R Z4823 u26 26) u56 56) u72 72) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1737 u42 42),(R (R Z5755 u36 36) u102 102),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2732 113),(R (R Z6843 u98 98) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3616,(R Z7846 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R Z5026 u56 56) u102 102) u120 120),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z2027,Z6020,Z2027,Z2027⟩,⟨Z3085,(R Z7108 u98 98),Z3085,Z3085⟩⟩,⟨⟨(R u86 Z281 86),Z4176,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1283,(R (R Z5191 u56 56) u120 120),Z1283,Z1283⟩,⟨(R Z2317 u46 46),(R Z6455 u98 98),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u63 Z3240 63),(R Z7578 u98 98),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4636,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1471,Z5643,Z1471,Z1471⟩,⟨(R u49 Z2547 49),Z6664,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3456,Z7716,Z3456,Z3456⟩⟩,⟨⟨Z679,(R (R Z4870 u72 72) u102 102),Z679,Z679⟩,⟨Z1801,(R (R (R Z5783 u36 36) u56 56) u120 120),Z1801,Z1801⟩,⟨(R (R Z2800 u102 102) u120 120),Z6898,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3976 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5054 u56 56) u120 120),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),Z6108,(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R Z3118 u108 108),Z7143,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z364,(R Z4376 u26 26),Z364,Z364⟩,⟨(R Z1338 u82 82),(R (R Z5511 u26 26) u36 36),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z6538 u98 98),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u127 Z3261 127),(R Z7626 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4708,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u86 Z1531 86),(R Z5678 u102 102),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u113 Z2621 113),Z6712,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3503,(R (R Z7743 u98 98) u108 108),Z3503,Z3503⟩⟩,⟨⟨Z709,(R Z4899 u72 72),Z709,Z709⟩,⟨(R (R Z1870 u98 98) u108 108),(R (R (R Z5808 u56 56) u102 102) u120 120),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u113 Z2946 113),Z6974,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3704⟩⟩,⟨⟨⟨Z176,(R (R (R Z4040 u56 56) u72 72) u120 120),Z176,Z176⟩,⟨(R u86 Z1058 86),Z5134,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6160,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u127 Z3163 127),Z7352,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z429,(R Z4470 u96 96),Z429,Z429⟩,⟨Z1383,(R (R Z5543 u26 26) u36 36),Z1383,Z1383⟩,⟨(R u110 Z2494 110),(R Z6562 u98 98),(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨Z3322,(R Z7649 u98 98),Z3322,Z3322⟩⟩,⟨⟨Z585,(R (R (R Z4748 u56 56) u72 72) u120 120),Z585,Z585⟩,⟨(R Z1628 u24 24),(R (R (R (R Z5722 u56 56) u96 96) u102 102) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R (R Z2673 u20 20) u36 36) u56 56),Z6807,(R (R (R Z2673 u20 20) u36 36) u56 56),(R (R (R Z2673 u20 20) u36 36) u56 56)⟩,⟨Z3561,(R Z7766 u98 98),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4969 u26 26) u36 36),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1919 u102 102),(R (R Z5832 u56 56) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u106 Z2994 106),(R Z6993 u98 98),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z747 79),(R Z4977 u26 26),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1927,Z5853,Z1927,Z1927⟩,⟨Z3004,(R Z6999 u98 98),Z3004,Z3004⟩⟩,⟨⟨(R u84 Z187 84),Z4052,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5142 u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2191,(R Z6254 u98 98),Z2191,Z2191⟩,⟨Z3177,(R Z7359 u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z446 65),Z4500,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,(R (R Z5554 u26 26) u102 102),Z1393,Z1393⟩,⟨(R u49 Z2511 49),(R Z6568 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3327,Z7664,Z3327,Z3327⟩⟩,⟨⟨Z602,(R (R Z4758 u36 36) u72 72),Z602,Z602⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5729 u56 56) u96 96) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2693 84),Z6817,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3582,Z7794,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3842,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z765 15),(R Z5011 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2001,Z5983,Z2001,Z2001⟩,⟨(R u127 Z3049 127),(R Z7029 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4110 u56 56) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1259 u17 17) u26 26),Z5167,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2248,(R Z6409 u98 98),Z2248,Z2248⟩,⟨(R u110 Z3217 110),(R Z7445 u98 98),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4600 u102 102),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u84 Z1434 84),Z5597,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u113 Z2535 113),Z6620,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3397,(R Z7694 u98 98),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z646 79),(R Z4848 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1785,(R (R Z5760 u36 36) u102 102),Z1785,Z1785⟩,⟨(R u113 Z2744 113),Z6861,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,Z5032,Z917,Z917⟩,⟨Z2034,(R Z6062 u98 98),Z2034,Z2034⟩,⟨Z3092,Z7120,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4336 u87 87) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1317,(R (R (R Z5451 u56 56) u87 87) u120 120),Z1317,Z1317⟩,⟨(R u110 Z2328 110),Z6467,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3250 127),(R Z7591 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4676,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1496,(R (R Z5654 u96 96) u102 102),Z1496,Z1496⟩,⟨(R u113 Z2568 113),Z6671,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3464,Z7730,Z3464,Z3464⟩⟩,⟨⟨(R Z693 u46 46),(R Z4877 u72 72),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1814,(R Z5790 u102 102),Z1814,Z1814⟩,⟨(R u127 Z2849 127),(R Z6927 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4002 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z5104 u26 26) u96 96),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2104 u42 42),(R Z6131 u98 98),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3123 u108 108),Z7170,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4408 u26 26),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1344,(R (R Z5522 u26 26) u36 36),Z1344,Z1344⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6544 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3268 63),Z7636,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z567,Z4720,Z567,Z567⟩,⟨(R u86 Z1543 86),(R (R Z5705 u56 56) u120 120),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u113 Z2633 113),Z6723,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3522,(R (R Z7749 u98 98) u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u110 Z716 110),Z4909,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1886,(R (R (R Z5814 u56 56) u102 102) u120 120),Z1886,Z1886⟩,⟨(R u113 Z2956 113),Z6981,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3793,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u79 Z751 79),Z4987,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1934,Z5859,Z1934,Z1934⟩,⟨(R u106 Z3008 106),Z7007,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z200 1),Z4072,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1122 86),(R (R Z5148 u36 36) u102 102),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2198,(R Z6276 u108 108),Z2198,Z2198⟩,⟨Z3190,Z7368,Z3190,Z3190⟩⟩,⟨⟨(R u65 Z452 65),Z4508,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,(R Z5560 u26 26),Z1404,Z1404⟩,⟨(R u49 Z2521 49),(R Z6583 u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3355,Z7671,Z3355,Z3355⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4801 u72 72) u87 87),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5745 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),Z6822,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3593,(R Z7810 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3849,Z35,Z35⟩,⟨(R u79 Z785 79),(R (R (R Z5018 u36 36) u56 56) u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2007,Z5995,Z2007,Z2007⟩,⟨(R u127 Z3057 127),Z7036,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z251,Z4120,Z251,Z251⟩,⟨Z1265,Z5179,Z1265,Z1265⟩,⟨(R (R Z2263 u36 36) u42 42),Z6428,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u110 Z3223 110),(R Z7450 u98 98),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨Z496,(R (R (R Z4610 u56 56) u102 102) u120 120),Z496,Z496⟩,⟨(R Z1443 u96 96),(R Z5603 u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2540 113),Z6631,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3417,Z7699,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4858 u72 72) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1789 u36 36),(R Z5767 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2775 u22 22) u56 56),Z6885,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z941 u17 17) u20 20),Z5043,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R Z2052 u36 36),(R Z6083 u108 108),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3096,(R Z7129 u98 98),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4358 u56 56) u87 87) u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1324,(R (R (R Z5485 u56 56) u87 87) u120 120),Z1324,Z1324⟩,⟨Z2347,(R Z6495 u98 98),Z2347,Z2347⟩,⟨(R u127 Z3254 127),(R Z7596 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4684 u56 56) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1503,(R Z5661 u96 96),Z1503,Z1503⟩,⟨Z2594,(R Z6683 u108 108),Z2594,Z2594⟩,⟨Z3489,(R Z7735 u98 98),Z3489,Z3489⟩⟩,⟨⟨(R Z697 u46 46),(R Z4881 u72 72),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1851,(R Z5794 u102 102),Z1851,Z1851⟩,⟨(R u49 Z2921 49),Z6960,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3690⟩⟩,⟨⟨⟨Z141,(R Z4026 u72 72),Z141,Z141⟩,⟨Z1023,(R (R (R Z5112 u26 26) u56 56) u120 120),Z1023,Z1023⟩,⟨(R u106 Z2110 106),Z6139,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3127 63),Z7331,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4418 u26 26),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1356,(R (R (R Z5533 u26 26) u96 96) u102 102),Z1356,Z1356⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6548 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),Z7641,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z576,Z4732,Z576,Z576⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5711 u36 36) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2645,Z6737,Z2645,Z2645⟩,⟨Z3540,(R (R Z7754 u98 98) u108 108),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z728 15),Z4917,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1896,Z5824,Z1896,Z1896⟩,⟨Z2966,Z6985,Z2966,Z2966⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z757 79),Z5001,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1943,Z5865,Z1943,Z1943⟩,⟨Z3013,Z7014,Z3013,Z3013⟩⟩,⟨⟨(R u65 Z221 65),(R Z4086 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1145,(R Z5153 u36 36),Z1145,Z1145⟩,⟨Z2229,Z6288,Z2229,Z2229⟩,⟨(R Z3201 u46 46),(R Z7413 u98 98),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4568 u36 36),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1417 u26 26),(R Z5577 u26 26),(R Z1417 u26 26),(R Z1417 u26 26)⟩,⟨(R u113 Z2527 113),Z6595,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3373,(R Z7681 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4811 u72 72) u87 87),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R (R Z1734 u36 36) u42 42),(R (R (R Z5750 u56 56) u96 96) u120 120),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u49 Z2719 49),(R Z6840 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,(R Z7826 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5023 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2016,Z6007,Z2016,Z2016⟩,⟨Z3068,(R Z7097 u98 98),Z3068,Z3068⟩⟩,⟨⟨(R Z271 u22 22),(R Z4154 u102 102),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1277,(R (R Z5187 u56 56) u120 120),Z1277,Z1277⟩,⟨Z2295,Z6450,Z2295,Z2295⟩,⟨(R u63 Z3237 63),Z7569,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u106 Z500 106),Z4628,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1464,(R (R (R Z5614 u36 36) u56 56) u120 120),Z1464,Z1464⟩,⟨(R u49 Z2544 49),Z6647,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3451,(R Z7707 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z671,(R (R (R (R Z4865 u36 36) u56 56) u72 72) u120 120),Z671,Z671⟩,⟨Z1798,(R (R (R Z5780 u36 36) u56 56) u120 120),Z1798,Z1798⟩,⟨(R (R Z2779 u22 22) u56 56),(R Z6891 u98 98),(R (R Z2779 u22 22) u56 56),(R (R Z2779 u22 22) u56 56)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3939 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z969 u87 87),Z5050,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),Z6095,(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,⟨Z3108,(R Z7134 u98 98),Z3108,Z3108⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4368 u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1333,(R (R (R Z5506 u56 56) u87 87) u120 120),Z1333,Z1333⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z6534 u98 98),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u127 Z3258 127),(R Z7618 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4696,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5671 u36 36),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2608 49),Z6707,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3496,(R Z7740 u98 98),Z3496,Z3496⟩⟩,⟨⟨(R u110 Z706 110),(R Z4894 u72 72),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5805 u102 102),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u49 Z2932 49),Z6970,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3699⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4036 u72 72),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z5118 u102 102),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u106 Z2116 106),Z6148,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3152 127),(R Z7343 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4458 u56 56) u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1369,(R (R (R (R Z5539 u26 26) u56 56) u96 96) u120 120),Z1369,Z1369⟩,⟨(R Z2477 u46 46),(R Z6558 u98 98),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3318,(R Z7645 u98 98),Z3318,Z3318⟩⟩,⟨⟨Z581,(R (R Z4740 u72 72) u96 96),Z581,Z581⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5715 u36 36) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R (R Z2670 u20 20) u36 36) u56 56),(R Z6774 u108 108),(R (R (R Z2670 u20 20) u36 36) u56 56),(R (R (R Z2670 u20 20) u36 36) u56 56)⟩,⟨Z3557,(R (R Z7760 u98 98) u108 108),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4963 u56 56) u87 87) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1913,(R (R Z5829 u56 56) u120 120),Z1913,Z1913⟩,⟨(R (R Z2989 u26 26) u42 42),Z6990,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3814,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z761 15),(R Z5007 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1983,(R Z5914 u98 98),Z1983,Z1983⟩,⟨(R u63 Z3025 63),Z7020,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4100,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1247,(R Z5161 u102 102),Z1247,Z1247⟩,⟨(R Z2237 u108 108),(R Z6312 u98 98),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u110 Z3211 110),Z7431,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R (R Z4580 u36 36) u56 56) u120 120),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1423,(R (R (R Z5585 u26 26) u56 56) u120 120),Z1423,Z1423⟩,⟨(R u113 Z2531 113),Z6608,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3380,(R Z7689 u98 98),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4827 u72 72) u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1765,(R (R Z5756 u36 36) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2733 113),(R Z6845 u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3618,(R Z7848 u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3868,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R Z5027 u102 102),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z2028,Z6023,Z2028,Z2028⟩,⟨Z3086,Z7111,Z3086,Z3086⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4178 u56 56) u120 120),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1285,Z5192,Z1285,Z1285⟩,⟨(R Z2318 u46 46),(R Z6456 u98 98),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3241 63),Z7585,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4638 u56 56) u120 120),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1478,(R (R Z5647 u56 56) u120 120),Z1478,Z1478⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6667,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3458,Z7722,Z3458,Z3458⟩⟩,⟨⟨Z682,(R (R Z4872 u72 72) u102 102),Z682,Z682⟩,⟨Z1808,(R Z5784 u36 36),Z1808,Z1808⟩,⟨(R u63 Z2820 63),Z6899,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3978 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1004 84),(R (R Z5055 u56 56) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2083,Z6119,Z2083,Z2083⟩,⟨Z3119,Z7150,Z3119,Z3119⟩⟩,⟨⟨Z366,(R (R Z4378 u26 26) u96 96),Z366,Z366⟩,⟨(R Z1339 u82 82),(R (R (R Z5518 u26 26) u56 56) u120 120),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u110 (R Z2398 u102 102) 110),(R Z6539 u98 98),(R u110 (R Z2398 u102 102) 110),(R u110 (R Z2398 u102 102) 110)⟩,⟨(R u127 Z3263 127),Z7631,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4710 u56 56) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1532,Z5683,Z1532,Z1532⟩,⟨(R u113 Z2622 113),Z6713,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3505,(R Z7745 u98 98),Z3505,Z3505⟩⟩,⟨⟨(R u110 Z712 110),(R (R (R Z4901 u56 56) u72 72) u120 120),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1871,(R Z5809 u102 102),Z1871,Z1871⟩,⟨(R u113 Z2947 113),Z6975,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4042 u72 72),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u86 Z1059 86),(R (R Z5135 u56 56) u120 120),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u106 Z2172 106),Z6163,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3164 127),(R Z7353 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4478 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,(R (R Z5545 u26 26) u36 36),Z1388,Z1388⟩,⟨(R u110 Z2495 110),(R Z6563 u98 98),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3323,(R Z7650 u98 98),Z3323,Z3323⟩⟩,⟨⟨Z588,(R Z4749 u72 72),Z588,Z588⟩,⟨Z1629,(R (R Z5723 u96 96) u102 102),Z1629,Z1629⟩,⟨(R u84 Z2682 84),(R Z6808 u98 98),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3574,(R Z7767 u98 98),Z3574,Z3574⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4970 u26 26) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1920 u102 102),Z5833,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u106 Z2997 106),(R Z6994 u98 98),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3765,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z748 79),(R Z4981 u36 36),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1928,(R (R Z5854 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u106 Z3005 106),(R Z7000 u98 98),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z189 u72 72),(R Z4064 u87 87),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5144 u96 96),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2192,(R Z6255 u98 98),Z2192,Z2192⟩,⟨Z3182,(R Z7360 u98 98),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4502 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R (R Z5555 u26 26) u102 102),Z1394,Z1394⟩,⟨(R u49 Z2514 49),Z6571,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3328,Z7665,Z3328,Z3328⟩⟩,⟨⟨Z605,(R Z4764 u72 72),Z605,Z605⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5738 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2694 u120 120),Z6818,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3585,(R Z7798 u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3843,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z766 15),(R (R Z5012 u36 36) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2002,(R Z5990 u98 98),Z2002,Z2002⟩,⟨(R u127 Z3050 127),(R Z7030 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z244,(R (R Z4112 u56 56) u120 120),Z244,Z244⟩,⟨(R (R Z1260 u17 17) u26 26),Z5168,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2249,(R Z6410 u98 98),Z2249,Z2249⟩,⟨(R u110 Z3220 110),(R Z7446 u98 98),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨Z491,(R Z4604 u102 102),Z491,Z491⟩,⟨(R u84 Z1435 84),(R (R Z5598 u36 36) u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u113 Z2536 113),Z6623,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3403,(R Z7695 u98 98),Z3403,Z3403⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4855 u72 72) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1786 u36 36),(R Z5763 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2745 113),(R Z6864 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z934,(R (R Z5033 u56 56) u120 120),Z934,Z934⟩,⟨Z2039,(R Z6063 u98 98),Z2039,Z2039⟩,⟨Z3093,Z7122,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z314 15),(R Z4340 u87 87),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1318,(R (R Z5458 u87 87) u96 96),Z1318,Z1318⟩,⟨(R u110 Z2329 110),Z6487,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3251 127),(R (R Z7592 u98 98) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4678,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1497,(R Z5657 u96 96),Z1497,Z1497⟩,⟨(R u113 Z2569 113),(R Z6679 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3465,Z7731,Z3465,Z3465⟩⟩,⟨⟨(R Z694 u46 46),(R Z4878 u72 72),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1815,(R Z5791 u102 102),Z1815,Z1815⟩,⟨(R (R Z2855 u87 87) u120 120),Z6930,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4010 u36 36) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5105 u26 26) u36 36),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2105 u42 42),(R Z6132 u98 98),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3124,(R Z7297 u98 98),Z3124,Z3124⟩⟩,⟨⟨(R Z378 u24 24),(R (R (R Z4410 u26 26) u56 56) u120 120),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1349,(R (R (R Z5529 u26 26) u56 56) u120 120),Z1349,Z1349⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6545 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3270 63),Z7637,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z568,(R (R Z4724 u56 56) u120 120),Z568,Z568⟩,⟨(R u86 Z1544 86),(R (R Z5706 u56 56) u120 120),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u113 Z2634 113),Z6724,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3524,(R Z7751 u98 98),Z3524,Z3524⟩⟩,⟨⟨(R u110 Z717 110),(R Z4910 u96 96),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1892,(R (R (R Z5815 u56 56) u102 102) u120 120),Z1892,Z1892⟩,⟨(R u113 Z2958 113),(R Z6982 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3794,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z752 79),(R (R Z4988 u56 56) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1936,(R (R Z5860 u56 56) u120 120),Z1936,Z1936⟩,⟨Z3009,Z7009,Z3009,Z3009⟩⟩,⟨⟨(R u1 Z201 1),(R Z4078 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5149 u36 36),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2210,Z6283,Z2210,Z2210⟩,⟨Z3195,Z7381,Z3195,Z3195⟩⟩,⟨⟨Z455,(R (R (R Z4542 u56 56) u96 96) u120 120),Z455,Z455⟩,⟨Z1413,(R Z5562 u26 26),Z1413,Z1413⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6584 u108 108),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3357,Z7672,Z3357,Z3357⟩⟩,⟨⟨(R Z614 u108 108),(R (R (R Z4802 u72 72) u87 87) u96 96),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5747 u56 56) u96 96) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2712 49),Z6827,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3595,Z7817,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z788 79),(R Z5019 u36 36),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2009,Z5999,Z2009,Z2009⟩,⟨(R u127 Z3061 127),(R Z7058 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z262,(R Z4134 u26 26),Z262,Z262⟩,⟨Z1267,Z5181,Z1267,Z1267⟩,⟨(R (R Z2264 u36 36) u42 42),Z6440,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3225,(R Z7452 u98 98),Z3225,Z3225⟩⟩,⟨⟨Z497,(R (R (R Z4612 u56 56) u102 102) u120 120),Z497,Z497⟩,⟨Z1447,(R Z5604 u96 96),Z1447,Z1447⟩,⟨Z2541,(R Z6635 u108 108),Z2541,Z2541⟩,⟨Z3418,Z7704,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4860 u36 36) u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1791,(R Z5775 u36 36),Z1791,Z1791⟩,⟨(R (R Z2776 u22 22) u56 56),Z6888,(R (R Z2776 u22 22) u56 56),(R (R Z2776 u22 22) u56 56)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3884,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z951 84),(R (R Z5044 u56 56) u120 120),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2061,(R Z6084 u108 108),Z2061,Z2061⟩,⟨Z3097,(R Z7130 u98 98),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4359 u56 56) u87 87) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1326,(R (R (R Z5496 u56 56) u87 87) u120 120),Z1326,Z1326⟩,⟨(R u110 (R u106 Z2375 106) 110),(R Z6496 u98 98),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u127 Z3255 127),Z7597,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4686,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1504,(R (R Z5663 u36 36) u102 102),Z1504,Z1504⟩,⟨(R u49 Z2597 49),(R Z6687 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3491,(R (R Z7736 u98 98) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z702,(R Z4889 u72 72),Z702,Z702⟩,⟨Z1854,(R Z5802 u102 102),Z1854,Z1854⟩,⟨(R u49 Z2926 49),(R Z6961 u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3691⟩⟩,⟨⟨⟨Z146,(R Z4028 u72 72),Z146,Z146⟩,⟨Z1037,(R Z5114 u26 26),Z1037,Z1037⟩,⟨(R u106 Z2112 106),Z6140,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3128 63),Z7332,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4420 u26 26),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1357,(R (R Z5536 u26 26) u96 96),Z1357,Z1357⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6550 u98 98) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3296 127),Z7642,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z577,(R Z4733 u72 72),Z577,Z577⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5712 u36 36) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,(R Z6738 u98 98),Z2647,Z2647⟩,⟨Z3542,(R Z7756 u98 98),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4918 u56 56) u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1897,(R (R Z5825 u56 56) u120 120),Z1897,Z1897⟩,⟨(R Z2986 u42 42),Z6986,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z758,(R (R Z5002 u36 36) u96 96),Z758,Z758⟩,⟨Z1977,Z5868,Z1977,Z1977⟩,⟨Z3018,Z7015,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z225 65),(R Z4088 u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z5154 u36 36) u56 56) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2230,Z6291,Z2230,Z2230⟩,⟨Z3208,Z7423,Z3208,Z3208⟩⟩,⟨⟨(R Z481 u42 42),(R Z4574 u36 36),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R (R Z5578 u26 26) u56 56) u120 120),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2528 113),Z6596,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3375,Z7685,Z3375,Z3375⟩⟩,⟨⟨Z618,(R (R Z4812 u72 72) u87 87),Z618,Z618⟩,⟨(R Z1735 u36 36),(R (R (R Z5751 u56 56) u96 96) u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2727 113),(R Z6841 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3614,Z7830,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5024 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2024,(R Z6012 u108 108),Z2024,Z2024⟩,⟨Z3071,Z7098,Z3071,Z3071⟩⟩,⟨⟨(R Z272 u22 22),(R Z4156 u102 102),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1280,Z5189,Z1280,Z1280⟩,⟨Z2313,(R Z6453 u98 98),Z2313,Z2313⟩,⟨(R u63 Z3238 63),(R Z7573 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u106 Z501 106),Z4632,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1465,(R Z5615 u36 36),Z1465,Z1465⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6655 u108 108),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3452,Z7710,Z3452,Z3452⟩⟩,⟨⟨Z676,(R (R Z4866 u36 36) u72 72),Z676,Z676⟩,⟨Z1799,(R Z5781 u36 36),Z1799,Z1799⟩,⟨(R u86 Z2788 86),Z6893,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3649⟩⟩,⟨⟨⟨Z113,(R (R Z3963 u56 56) u120 120),Z113,Z113⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5051 u56 56) u120 120),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),Z6099,(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,⟨Z3110,(R Z7135 u98 98),Z3110,Z3110⟩⟩,⟨⟨Z354,(R Z4371 u26 26),Z354,Z354⟩,⟨(R Z1335 u82 82),(R (R (R Z5507 u56 56) u87 87) u120 120),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u110 (R u106 Z2386 106) 110),(R Z6535 u98 98),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u127 Z3259 127),Z7620,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4700 u56 56) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5676 u102 102),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2609 49),Z6708,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3498,(R Z7741 u98 98),Z3498,Z3498⟩⟩,⟨⟨(R u110 Z707 110),(R (R (R Z4895 u56 56) u72 72) u120 120),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5806 u102 102),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u113 Z2940 113),Z6971,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3701⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R (R Z4038 u56 56) u72 72) u120 120),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z1048 u17 17) u22 22),Z5125,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2135,(R Z6151 u108 108),Z2135,Z2135⟩,⟨(R u127 Z3154 127),Z7344,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4460 u56 56) u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1381,(R (R Z5540 u26 26) u96 96),Z1381,Z1381⟩,⟨(R Z2478 u46 46),(R Z6559 u98 98),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3319,(R Z7646 u98 98),Z3319,Z3319⟩⟩,⟨⟨Z582,(R (R Z4742 u72 72) u102 102),Z582,Z582⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5716 u36 36) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6782,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3559,(R (R Z7761 u98 98) u108 108),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z739 15),(R Z4966 u26 26),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1917,Z5830,Z1917,Z1917⟩,⟨(R (R Z2990 u26 26) u42 42),Z6991,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3816,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z762 15),(R Z5008 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1989,(R Z5915 u98 98),Z1989,Z1989⟩,⟨(R u63 Z3036 63),Z7021,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4104,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,(R (R (R Z5162 u56 56) u102 102) u120 120),Z1254,Z1254⟩,⟨(R Z2238 u108 108),Z6323,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3214,Z7432,Z3214,Z3214⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4584 u36 36),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u84 Z1428 84),(R Z5587 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2532 113),(R Z6611 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3392,(R Z7690 u98 98),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z632 15),(R Z4836 u72 72),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1782,(R (R Z5757 u36 36) u102 102),Z1782,Z1782⟩,⟨(R u113 Z2738 113),(R Z6846 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3619,Z7852,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R Z5028 u102 102),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z2029,Z6027,Z2029,Z2029⟩,⟨Z3087,(R Z7113 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4180 u56 56) u120 120),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1286,(R (R Z5418 u26 26) u87 87),Z1286,Z1286⟩,⟨(R Z2319 u46 46),Z6459,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3247 63),(R Z7588 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z506,(R (R Z4640 u56 56) u120 120),Z506,Z506⟩,⟨Z1490,Z5648,Z1490,Z1490⟩,⟨(R u49 Z2549 49),Z6668,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3460,(R Z7724 u108 108),Z3460,Z3460⟩⟩,⟨⟨Z685,(R (R (R (R Z4873 u56 56) u72 72) u102 102) u120 120),Z685,Z685⟩,⟨Z1809,(R (R (R Z5786 u36 36) u56 56) u120 120),Z1809,Z1809⟩,⟨(R u63 Z2824 63),Z6920,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3992 u72 72) u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1005 84),Z5056,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2095,Z6120,Z2095,Z2095⟩,⟨(R Z3120 u108 108),(R Z7153 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4388 u26 26) u102 102),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1340 u82 82),(R Z5519 u26 26),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2401,(R Z6540 u98 98),Z2401,Z2401⟩,⟨Z3264,Z7632,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4712 u56 56) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1533,Z5694,Z1533,Z1533⟩,⟨(R u113 Z2623 113),Z6718,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3506,(R Z7746 u98 98),Z3506,Z3506⟩⟩,⟨⟨(R u110 Z713 110),(R Z4903 u72 72),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1873,(R (R (R Z5811 u56 56) u102 102) u120 120),Z1873,Z1873⟩,⟨(R u113 Z2952 113),(R Z6977 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4044 u72 72),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1075 u87 87),Z5136,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u110 (R u106 Z2181 106) 110),Z6164,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u127 Z3165 127),(R Z7355 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4480 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1389,(R (R Z5546 u26 26) u36 36),Z1389,Z1389⟩,⟨(R Z2505 u108 108),(R Z6564 u98 98),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3324,(R Z7651 u98 98),Z3324,Z3324⟩⟩,⟨⟨Z590,(R (R Z4753 u72 72) u87 87),Z590,Z590⟩,⟨(R Z1630 u24 24),(R (R Z5724 u96 96) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u84 Z2683 84),Z6812,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3575,(R Z7768 u98 98),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z744 79),(R Z4973 u26 26),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1922 u102 102),Z5834,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2998,(R Z6995 u98 98),Z2998,Z2998⟩,Z3761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25797 ok25797)
