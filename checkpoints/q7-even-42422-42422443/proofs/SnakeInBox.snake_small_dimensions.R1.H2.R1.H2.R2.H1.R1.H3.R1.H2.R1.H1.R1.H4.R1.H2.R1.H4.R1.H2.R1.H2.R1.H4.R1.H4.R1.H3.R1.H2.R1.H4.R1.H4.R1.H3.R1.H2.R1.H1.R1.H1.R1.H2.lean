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
private def s19306 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12214255662) (lf 57349) (lf 57349)) (node (lf 61026049810471) (lf 97864320016434) (lf 61026049810471) (lf 61026049810471)) (node (lf 1908965) (lf 7785349140) (lf 1908965) (lf 1908965)) (lf 3342675)) (node (node (lf 5033517067) (lf 123158724870208) (lf 5033517067) (lf 5033517067)) (node (lf 67623924949035) (lf 6376063058) (lf 67623924949035) (lf 67623924949035)) (node (lf 16846315699) (lf 97864320172082) (lf 16846315699) (lf 16846315699)) (lf 1335363)) (node (node (lf 14429642899) (lf 119861129461846) (lf 14429642899) (lf 14429642899)) (node (lf 13490512009) (lf 8707664918298619166728) (lf 13490512009) (lf 13490512009)) (node (lf 1056891) (lf 114355115540560) (lf 1056891) (lf 1056891)) (lf 102258474074128)) (node (node (lf 1564823) (lf 1062954524816015372) (lf 1564823) (lf 1564823)) (node (lf 66526963769431) (lf 936825693810589708) (lf 66526963769431) (lf 66526963769431)) (lf 3375389) (lf 102264782405656))) (node (node (node (lf 729663413244969092) (lf 102266661503034) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 8929061901273753084066) (lf 891817742196850748) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1908841) (lf 891803991590617126) (lf 1908841) (lf 1908841)) (lf 3440993)) (node (node (lf 9887797112474035109892) (lf 15033172032) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 68723839311901) (lf 7785406552) (lf 68723839311901) (lf 68723839311901)) (node (lf 16712130743) (lf 8560181064089500958776) (lf 16712130743) (lf 16712130743)) (lf 89620667170844)) (node (node (lf 101715631349897) (lf 860278797419986952) (lf 101715631349897) (lf 101715631349897)) (node (lf 129207314768011) (lf 891787498916200456) (lf 129207314768011) (lf 129207314768011)) (lf 1958079) (lf 117653516058640)) (node (node (lf 10805813401) (lf 114355585286164) (lf 10805813401) (lf 10805813401)) (node (lf 2072795) (lf 1044926379994693652) (lf 2072795) (lf 2072795)) (lf 3162407) (lf 981868287690899480))) (node (node (node (lf 4765048839) (lf 1474636) (lf 4765048839) (lf 4765048839)) (node (lf 65424633258023) (lf 108864469663814) (lf 65424633258023) (lf 65424633258023)) (node (lf 16040960235) (lf 891806190613872682) (lf 16040960235) (lf 16040960235)) (lf 3195245)) (node (node (lf 10035172900632860393480) (lf 15034024032) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11806492703664705601592) (lf 765686706262409224) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 141303956185273) (lf 1044936275599753272) (lf 141303956185273) (lf 141303956185273)) (lf 12483584058)) (node (node (lf 14698127515) (lf 74773166751752) (lf 14698127515) (lf 14698127515)) (node (lf 131405666967751) (lf 1044909887320686600) (lf 131405666967751) (lf 131405666967751)) (lf 3252619) (lf 981897974504865808)) (node (node (lf 1324114368627269638) (lf 1004396186532397094) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12987084341976450662432) (lf 97864319909908) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3350935) (lf 9150566928849641881624))) (node (node (node (lf 1188963496369373188) (lf 113261912113206) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 66524816023577) (lf 111058459811914) (lf 66524816023577) (lf 66524816023577)) (node (lf 16980484325) (lf 7674737345251296985138) (lf 16980484325) (lf 16980484325)) (lf 3187075)) (node (node (lf 1243006692703223812) (lf 1117015860944044108) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12027736550504384708614) (lf 6789167505832317108232) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846315739) (lf 1044938475428446268) (lf 16846315739) (lf 16846315739)) (lf 819738698689216528)) (node (node (lf 846764701413228684) (lf 860280996711710732) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15034097870) (lf 747674509863337996) (lf 15034097870) (lf 15034097870)) (lf 3244301) (lf 8043483061248158040088)) (node (node (lf 32438747488267) (lf 1044957720237375526) (lf 32438747488267) (lf 32438747488267)) (node (lf 1876131) (lf 1062952873400696852) (lf 1876131) (lf 1876131)) (lf 3244363) (lf 1008892084880932892)))) (node (node (node (node (lf 155659) (lf 622638) (lf 155659) (lf 155659)) (node (lf 1466419) (lf 936853738202202168) (lf 1466419) (lf 1466419)) (node (lf 7047274535) (lf 6936777503711955402790) (lf 7047274535) (lf 7047274535)) (lf 3178841)) (node (node (lf 13624254603) (lf 117653516156992) (lf 13624254603) (lf 13624254603)) (node (lf 103916399648923) (lf 127558314950738) (lf 103916399648923) (lf 103916399648923)) (node (lf 1675405039932162148) (lf 8707908135768241799218) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 102265520603152)) (node (node (lf 7896026202252887867526) (lf 136353804124246) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 14027399305) (lf 828737103730245640) (lf 14027399305) (lf 14027399305)) (node (lf 115457138689183988937637950) (lf 114356994637904) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 136347495284752)) (node (node (lf 8191210140627507527822) (lf 122606686879764) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1549304248956297302) (lf 1044912086343942156) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3522845) (lf 927825091357048856))) (node (node (node (lf 73733) (lf 13423247424) (lf 73733) (lf 73733)) (node (lf 103916265447603) (lf 105015977639996) (lf 103916265447603) (lf 103916265447603)) (node (lf 197920146923622) (lf 936839987461750822) (lf 197920146923622) (lf 197920146923622)) (lf 3539297)) (node (node (lf 1171471) (lf 16912449600) (lf 1171471) (lf 1171471)) (node (lf 12685107357) (lf 1062977070374420584) (lf 12685107357) (lf 12685107357)) (node (lf 16577781943) (lf 909828285704781880) (lf 16577781943) (lf 16577781943)) (lf 10469531676)) (node (node (lf 101165338640520) (lf 860288693024784392) (lf 101165338640520) (lf 101165338640520)) (node (lf 128657491845258) (lf 909801897425715208) (lf 128657491845258) (lf 128657491845258)) (lf 8658067553) (lf 136347495432208)) (node (node (lf 1368227) (lf 14965948436) (lf 1368227) (lf 1368227)) (node (lf 2072733) (lf 846770192460890132) (lf 2072733) (lf 2072733)) (lf 3457327) (lf 7896134288639582126104))) (node (node (node (lf 11208302727) (lf 15033860192) (lf 11208302727) (lf 11208302727)) (node (lf 135802102669491) (lf 1044943972181205062) (lf 135802102669491) (lf 135802102669491)) (node (lf 16040943819) (lf 8707800044979138199594) (lf 16040943819) (lf 16040943819)) (lf 3285391)) (node (node (lf 1543675923) (lf 963883575726948428) (lf 1543675923) (lf 1543675923)) (node (lf 581699) (lf 891787497707831304) (lf 581699) (lf 581699)) (node (lf 136905708339384) (lf 1044936276405190712) (lf 136905708339384) (lf 136905708339384)) (lf 1638563)) (node (node (lf 14698111115) (lf 1044957718224109576) (lf 14698111115) (lf 14698111115)) (node (lf 8781650092566125265038) (lf 1044909888126124040) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3350935) (lf 1008923970718318608)) (node (node (lf 1035927981061849222) (lf 860290894061338662) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15101206689) (lf 936849882931986452) (lf 15101206689) (lf 15101206689)) (lf 3473729) (lf 9298275989428408090648))) (node (node (node (lf 13490004103) (lf 102259682181178) (lf 13490004103) (lf 13490004103)) (node (lf 12416639157) (lf 114362027802704) (lf 12416639157) (lf 12416639157)) (node (lf 7449927727) (lf 891810590539431986) (lf 7449927727) (lf 7449927727)) (lf 3416479)) (node (node (lf 1677910035) (lf 1135043453861691468) (lf 1677910035) (lf 1677910035)) (node (lf 113812943986823) (lf 765686708946944008) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846119099) (lf 1062958370959065158) (lf 16846119099) (lf 16846119099)) (lf 963853888912556048)) (node (node (lf 778267) (lf 1004411577950584844) (lf 778267) (lf 778267)) (node (lf 12470512453668972421186) (lf 8560090967907697573900) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 3440913) (lf 83567179055128)) (node (node (lf 15772115115) (lf 105014501474342) (lf 15772115115) (lf 15772115115)) (node (lf 1990891) (lf 111056580591636) (lf 1990891) (lf 1990891)) (lf 3490127) (lf 963856087936237596)))) (node (node (node (node (lf 1138821) (lf 15033172014) (lf 1138821) (lf 1138821)) (node (lf 102816619602099) (lf 101160975851576) (lf 102816619602099) (lf 102816619602099)) (node (lf 16040927463) (lf 828753596807315494) (lf 16040927463) (lf 16040927463)) (lf 3342681)) (node (node (lf 13624500363) (lf 138546787221568) (lf 13624500363) (lf 13624500363)) (node (lf 9224227824150620029098) (lf 14966227026) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8121147479) (lf 7674692312553558081592) (lf 8121147479) (lf 8121147479)) (lf 136350381572112)) (node (node (lf 31337759285257) (lf 138553498501216) (lf 31337759285257) (lf 31337759285257)) (node (lf 50033081294923) (lf 7305757404690416893960) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105567) (lf 127550328864850) (lf 2105567) (lf 2105567)) (lf 1474576)) (node (node (lf 4362346525) (lf 122607894986772) (lf 4362346525) (lf 4362346525)) (node (lf 1549304248956297240) (lf 1044912087149379596) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3490079) (lf 10201071640))) (node (node (node (lf 9463472261) (lf 123157382692928) (lf 9463472261) (lf 9463472261)) (node (lf 12349513906) (lf 105015977869372) (lf 12349513906) (lf 12349513906)) (node (lf 16712016101) (lf 1044926379995103270) (lf 16712016101) (lf 16712016101)) (lf 3342691)) (node (node (lf 3154239495) (lf 136352864600140) (lf 3154239495) (lf 3154239495)) (node (lf 1564735) (lf 129750157590623) (lf 1564735) (lf 1564735)) (node (lf 70926621122665) (lf 936849883469054008) (lf 70926621122665) (lf 70926621122665)) (lf 102266662314042)) (node (node (lf 3959660571) (lf 1004411577682149384) (lf 3959660571) (lf 3959660571)) (node (lf 59928551710733) (lf 936823494787334152) (lf 59928551710733) (lf 59928551710733)) (lf 8657838145) (lf 1638416)) (node (node (lf 2392164) (lf 127556167467028) (lf 2392164) (lf 2392164)) (node (lf 778327) (lf 93466273333268) (lf 778327) (lf 778327)) (lf 3424567) (lf 9150512885654113337368))) (node (node (node (lf 11208417415) (lf 837769590544482358) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651925158) (lf 122608835002438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1941613) (lf 1062942977796276266) (lf 1941613) (lf 1941613)) (lf 3309941)) (node (node (lf 5570224147) (lf 1117005965339246668) (lf 5570224147) (lf 5570224147)) (node (lf 1646725) (lf 74772696432648) (lf 1646725) (lf 1646725)) (node (lf 8389615731) (lf 909830484728037436) (lf 8389615731) (lf 8389615731)) (lf 13825761358)) (node (node (lf 15944730714125) (lf 105012488208392) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535523155985) (lf 828739301008375820) (lf 44535523155985) (lf 44535523155985)) (lf 3424519) (lf 1135026961187029008)) (node (node (lf 12416508041) (lf 936853736994242598) (lf 12416508041) (lf 12416508041)) (node (lf 942181) (lf 1062950674377408532) (lf 942181) (lf 942181)) (lf 3162439) (lf 98966516006940))) (node (node (node (lf 13490135177) (lf 1008908577555447866) (lf 13490135177) (lf 13490135177)) (node (lf 16711622839) (lf 1044957723055947856) (lf 16711622839) (lf 16711622839)) (node (lf 131407344877774) (lf 8560199075189475590194) (lf 131407344877774) (lf 131407344877774)) (lf 3359103)) (node (node (lf 3691175955) (lf 119860592590926) (lf 3691175955) (lf 3691175955)) (node (lf 118211393151111) (lf 6789203534629336137736) (lf 118211393151111) (lf 118211393151111)) (node (lf 70926889558077) (lf 936859780952752202) (lf 70926889558077) (lf 70926889558077)) (lf 1116976278524854288)) (node (node (lf 1319055) (lf 105012756365324) (lf 1319055) (lf 1319055)) (node (lf 1761367) (lf 828739303156154380) (lf 1761367) (lf 1761367)) (lf 3195157) (lf 109963243618328)) (node (node (lf 1941675) (lf 105014769680426) (lf 1941675) (lf 1941675)) (node (lf 1876069) (lf 114354712870932) (lf 1876069) (lf 1876069)) (lf 3260753) (lf 113260167282716)))) (node (node (node (node (lf 1204359) (lf 100067638247478) (lf 1204359) (lf 1204359)) (node (lf 133603213615283) (lf 1044940129259290680) (lf 133603213615283) (lf 133603213615283)) (node (lf 16040911047) (lf 7305757421183091310630) (lf 16040911047) (lf 16040911047)) (lf 3539291)) (node (node (lf 42333143932939) (lf 981902372551442496) (lf 42333143932939) (lf 42333143932939)) (node (lf 1548349) (lf 129755190755416) (lf 1548349) (lf 1548349)) (node (lf 7986667575) (lf 846777892800528440) (lf 7986667575) (lf 7986667575)) (lf 1008895936929988632)) (node (node (lf 48932092846089) (lf 74771018711048) (lf 48932092846089) (lf 48932092846089)) (node (lf 99740291233317385788735498) (lf 846751502642413576) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056383) (lf 1062977062656868440) (lf 2056383) (lf 2056383)) (lf 102258876825616)) (node (node (lf 6509830169) (lf 111063492804628) (lf 6509830169) (lf 6509830169)) (node (lf 14698504347) (lf 891803990382395412) (lf 14698504347) (lf 14698504347)) (lf 3227941) (lf 1008916277895102488))) (node (node (node (lf 1006706695) (lf 123158725558368) (lf 1006706695) (lf 1006706695)) (node (lf 31339772796967) (lf 1004417079401119814) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925227) (lf 801734199945347114) (lf 1925227) (lf 1925227)) (lf 3260777)) (node (node (lf 13892706439) (lf 14362935382) (lf 13892706439) (lf 13892706439)) (node (lf 516143) (lf 630578720125583368) (lf 516143) (lf 516143)) (node (lf 66527500640313) (lf 101160976007224) (lf 66527500640313) (lf 66527500640313)) (lf 837769597188259894)) (node (node (lf 6107389979) (lf 74773166702600) (lf 6107389979) (lf 6107389979)) (node (lf 44535523139655) (lf 74772696940552) (lf 44535523139655) (lf 44535523139655)) (lf 141304157634784) (lf 622608)) (node (node (lf 1368103) (lf 129757338238996) (lf 1368103) (lf 1368103)) (node (lf 1827031) (lf 936846584397053972) (lf 1827031) (lf 1827031)) (lf 3359035) (lf 117657945423896))) (node (node (node (lf 1122313) (lf 109963377213494) (lf 1122313) (lf 1122313)) (node (lf 1515577) (lf 122609103208522) (lf 1515577) (lf 1515577)) (node (lf 1639378441399517260) (lf 7305757427780161077298) (lf 1639378441399517260) (lf 1639378441399517260)) (lf 3424633)) (node (node (lf 12013756563) (lf 1117010363385823308) (lf 12013756563) (lf 12013756563)) (node (lf 56630687883271) (lf 6936723444023752441864) (lf 56630687883271) (lf 56630687883271)) (node (lf 8255135803) (lf 936852084371357756) (lf 8255135803) (lf 8255135803)) (lf 15033720928)) (node (node (lf 10478020867438799962124) (lf 76972189450252) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1513254010252525584) (lf 1044912086343385100) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3227913) (lf 16912449552)) (node (node (lf 1908873) (lf 105014501244966) (lf 1908873) (lf 1908873)) (node (lf 13060808272824844976194) (lf 936852081955274772) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3293511) (lf 100066027552796))) (node (node (node (lf 2885787659) (lf 123157785346106) (lf 2885787659) (lf 2885787659)) (node (lf 16711622809) (lf 114362028032080) (lf 16711622809) (lf 16711622809)) (node (lf 8255332435) (lf 8560226096787239862322) (lf 8255332435) (lf 8255332435)) (lf 3506559)) (node (node (lf 10268893319) (lf 9150593980134220103758) (lf 10268893319) (lf 10268893319)) (node (lf 1035945575462789254) (lf 7674647250169005228040) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16980599021) (lf 111058459754570) (lf 16980599021) (lf 16980599021)) (lf 85767007469584)) (node (node (lf 1269903) (lf 122604942458892) (lf 1269903) (lf 1269903)) (node (lf 135254830145734) (lf 8560136003903971360780) (lf 135254830145734) (lf 135254830145734)) (lf 3375385) (lf 819738700165857304)) (node (node (lf 1941693) (lf 909832140035276850) (lf 1941693) (lf 1941693)) (node (lf 7852630117) (lf 127550328815636) (lf 7852630117) (lf 7852630117)) (lf 3195219) (lf 136349911810076))))) (node (node (node (node (node (lf 155653) (lf 12482723886) (lf 155653) (lf 155653)) (node (lf 61026049810447) (lf 105015306780722) (lf 61026049810447) (lf 61026049810447)) (node (lf 1941733) (lf 1062977062656868372) (lf 1941733) (lf 1941733)) (lf 3359063)) (node (node (lf 9597722763) (lf 1638464) (lf 9597722763) (lf 9597722763)) (node (lf 94905178124558541550665754) (lf 14965997650) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68727597867123) (lf 1044932977064869938) (lf 68727597867123) (lf 68727597867123)) (lf 89620398407696)) (node (node (lf 12282159239) (lf 9150566962934502342742) (lf 12282159239) (lf 12282159239)) (node (lf 128107132035271) (lf 801715508247674888) (lf 128107132035271) (lf 128107132035271)) (node (lf 1056879) (lf 1044949469739237456) (lf 1056879) (lf 1056879)) (lf 4295344144)) (node (node (lf 1826967) (lf 105012756643852) (lf 1826967) (lf 1826967)) (node (lf 53332287348761) (lf 936825694213242892) (lf 53332287348761) (lf 53332287348761)) (lf 3391773) (lf 9150422813661565763608))) (node (node (node (lf 1089541) (lf 1008908583192756282) (lf 1089541) (lf 1089541)) (node (lf 8929043885775664726162) (lf 909830485197799484) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1621361843598311524) (lf 891803993469665318) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3473761)) (node (node (lf 10537246859) (lf 1117015860944044096) (lf 10537246859) (lf 10537246859)) (node (lf 12685107381) (lf 14966227032) (lf 12685107381) (lf 12685107381)) (node (lf 16577880279) (lf 8707755016679445807160) (lf 16577880279) (lf 16577880279)) (lf 85766403784732)) (node (node (lf 828750302635278472) (lf 1004393985495842824) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 128657491869899) (lf 8707754990291166740488) (lf 128657491869899) (lf 128657491869899)) (lf 9445859000902036996286) (lf 119852807749648)) (node (node (lf 15100813469) (lf 122609505796116) (lf 15100813469) (lf 15100813469)) (node (lf 1794205) (lf 1062940778772611092) (lf 1794205) (lf 1794205)) (lf 3211559) (lf 1008889885857775640))) (node (node (node (lf 79187223900077411688054791) (lf 13825900622) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 65424633258007) (lf 108858027212870) (lf 65424633258007) (lf 65424633258007)) (node (lf 16846266603) (lf 909820589123387434) (lf 16846266603) (lf 16846266603)) (lf 3244397)) (node (node (lf 10035389081661512728588) (lf 1117015866312949856) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 96718788228421268288241696) (lf 801715503818244104) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 140754200477928) (lf 1062950674377670712) (lf 140754200477928) (lf 140754200477928)) (lf 1116994973108994106)) (node (node (lf 12550627475) (lf 122604674023432) (lf 12550627475) (lf 12550627475)) (node (lf 114912858267791) (lf 1062924286098604040) (lf 114912858267791) (lf 114912858267791)) (lf 3285391) (lf 13825064976)) (node (node (lf 1324114369164140550) (lf 860285396503117862) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 12987084341976450596896) (lf 846777889042399252) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3375425) (lf 123155503644696))) (node (node (node (lf 1188963496839159814) (lf 117659958689846) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1405158271937331224) (lf 122609103437898) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 138554371817700) (lf 891810588257730610) (lf 138554371817700) (lf 138554371817700)) (lf 3219847)) (node (node (lf 1243008891726479364) (lf 1135030259721961548) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 98531217821735768159698950) (lf 6936741458422261956616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846315707) (lf 108857557401670) (lf 16846315707) (lf 16846315707)) (lf 83567178874896)) (node (node (lf 778273) (lf 860285394758287372) (lf 778273) (lf 778273)) (node (lf 123159329751240) (lf 747674511742386188) (lf 123159329751240) (lf 123159329751240)) (lf 3293453) (lf 8264843990133075312664)) (node (node (lf 1342130966160039946) (lf 1062954526560845862) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1925351) (lf 108857557303316) (lf 1925351) (lf 1925351)) (lf 3342667) (lf 10469507100)))) (node (node (node (node (lf 548883) (lf 13825065006) (lf 548883) (lf 548883)) (node (lf 32439284424723) (lf 105015709155384) (lf 32439284424723) (lf 32439284424723)) (node (lf 7449927751) (lf 801731999043043366) (lf 7449927751) (lf 7449927751)) (lf 3211609)) (node (node (lf 13624270987) (lf 123151745384512) (lf 13624270987) (lf 13624270987)) (node (lf 102816351084699) (lf 129749620613202) (lf 102816351084699) (lf 102816351084699)) (node (lf 1675407238955417700) (lf 1044932977870307378) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 4496818192)) (node (node (lf 1253401) (lf 123159932829786) (lf 1253401) (lf 1253401)) (node (lf 15638012041) (lf 828737104132898824) (lf 15638012041) (lf 15638012041)) (node (lf 2105595) (lf 8707908152260916215888) (lf 2105595) (lf 2105595)) (lf 138546786975760)) (node (node (lf 1318945) (lf 122606955347988) (lf 1318945) (lf 1318945)) (node (lf 1549291054346977304) (lf 1062926485121859596) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3359007) (lf 963853888912883736))) (node (node (node (lf 1409392645) (lf 12080218176) (lf 1409392645) (lf 1409392645)) (node (lf 103366442524850) (lf 103360469073980) (lf 103366442524850) (lf 103366442524850)) (node (lf 197920146923620) (lf 936839987864404006) (lf 197920146923620) (lf 197920146923620)) (lf 3162467)) (node (node (lf 3154255887) (lf 119860189937740) (lf 3154255887) (lf 3154255887)) (node (lf 12685058205) (lf 127556167565416) (lf 12685058205) (lf 12685058205)) (node (lf 16577650871) (lf 8560199078488010473528) (lf 16577650871) (lf 16577650871)) (lf 1134992876326379548)) (node (node (lf 828750302635278472) (lf 1004403881100640264) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1053962173398212746) (lf 8560199052099731406856) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 8658067521) (lf 113263120072720)) (node (node (lf 1400995) (lf 12818513940) (lf 1400995) (lf 1400995)) (node (lf 138553499271324) (lf 936842186350477332) (lf 138553499271324) (lf 138553499271324)) (lf 3506479) (lf 8043708241229526974488))) (node (node (node (lf 13355786375) (lf 1135030263480287328) (lf 13355786375) (lf 13355786375)) (node (lf 100617327796375) (lf 1044957722384859206) (lf 100617327796375) (lf 100617327796375)) (node (lf 16846250187) (lf 936842188766707754) (lf 16846250187) (lf 16846250187)) (lf 3482023)) (node (node (lf 3422724115) (lf 981897974504865868) (lf 3422724115) (lf 3422724115)) (node (lf 614467) (lf 909801896485748744) (lf 614467) (lf 614467)) (node (lf 1153058410315186360) (lf 1062950674914705464) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 136352864952440)) (node (node (lf 14698373275) (lf 1062954524547579912) (lf 14698373275) (lf 14698373275)) (node (lf 8781650092016033906830) (lf 1062924286635638792) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3416479) (lf 14362001424)) (node (node (lf 1515687) (lf 891817740720455718) (lf 1515687) (lf 1515687)) (node (lf 1153045214564843680) (lf 101160573141012) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3506497) (lf 10469359644))) (node (node (node (lf 10268778629) (lf 12482773050) (lf 10268778629) (lf 10268778629)) (node (lf 101717107974297) (lf 114355585351760) (lf 101717107974297) (lf 101717107974297)) (node (lf 7449731119) (lf 7674755359649806499890) (lf 7449731119) (lf 7449731119)) (lf 3441021)) (node (node (lf 1677910023) (lf 8265105228598277226574) (lf 1677910023) (lf 1677910023)) (node (lf 127008023060679) (lf 765686709349597192) (lf 127008023060679) (lf 127008023060679)) (node (lf 9298289549712696230074) (lf 108859436499014) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 981868287690473488)) (node (node (lf 86441664369572614215221262) (lf 909832137485139980) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12470404365078690807826) (lf 801717707270930444) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3457297) (lf 10200924184)) (node (node (lf 1053944578863022218) (lf 122606687518758) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1925283) (lf 1044946171204288532) (lf 1925283) (lf 1925283)) (lf 3539279) (lf 10469605404)))) (node (node (node (node (lf 1204357) (lf 16643981358) (lf 1204357) (lf 1204357)) (node (lf 100617462112403) (lf 105015709204536) (lf 100617462112403) (lf 100617462112403)) (node (lf 16577798375) (lf 8560118003799113007142) (lf 16577798375) (lf 16577798375)) (lf 3359067)) (node (node (lf 7453250302387237781643) (lf 981897974504865856) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9224227824150620029082) (lf 127556167467096) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8121147447) (lf 846777890518827064) (lf 8121147447) (lf 8121147447)) (lf 138546787147792)) (node (node (lf 48929945329673) (lf 138555109113976) (lf 48929945329673) (lf 48929945329673)) (node (lf 50032947060747) (lf 7453331357280361742344) (lf 50032947060747) (lf 50032947060747)) (node (lf 2105535) (lf 7785349202) (lf 2105535) (lf 2105535)) (lf 100059853537296)) (node (node (lf 6509830173) (lf 105015977410580) (lf 6509830173) (lf 6509830173)) (node (lf 1794139) (lf 801731996492808212) (lf 1794139) (lf 1794139)) (lf 3522847) (lf 1116976278525181976))) (node (node (node (lf 1122437) (lf 1474624) (lf 1122437) (lf 1122437)) (node (lf 12617949362) (lf 103361878417468) (lf 12617949362) (lf 12617949362)) (node (lf 15638241481) (lf 1062940778773020710) (lf 15638241481) (lf 15638241481)) (lf 3178857)) (node (node (lf 5301723143) (lf 1008919579651211342) (lf 5301723143) (lf 5301723143)) (node (lf 532543) (lf 630578715964833800) (lf 532543) (lf 532543)) (node (lf 66528306077785) (lf 8560226100085774745656) (lf 66528306077785) (lf 66528306077785)) (lf 12080930880)) (node (node (lf 6107144219) (lf 909832137216704520) (lf 6107144219) (lf 6107144219)) (node (lf 59928820162573) (lf 936823495189987336) (lf 59928820162573) (lf 59928820162573)) (lf 14167680481138641207360) (lf 113254932774928)) (node (node (lf 19596607492) (lf 127550328922132) (lf 19596607492) (lf 19596607492)) (node (lf 778319) (lf 828760191729549332) (lf 778319) (lf 778319)) (lf 3506487) (lf 9298086838244058185752))) (node (node (node (lf 13355901063) (lf 100060658925622) (lf 13355901063) (lf 13355901063)) (node (lf 9076653869361651925142) (lf 1004417079669555274) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68726792478797) (lf 93466273710122) (lf 68726792478797) (lf 68726792478797)) (lf 3342709)) (node (node (lf 5570256915) (lf 981902372551442508) (lf 5570256915) (lf 5570256915)) (node (lf 1876101) (lf 1044909887320129544) (lf 1876101) (lf 1876101)) (node (lf 8389615723) (lf 8560199080687033729084) (lf 8389615723) (lf 8389615723)) (lf 1008923975214694486)) (node (node (lf 18143888187405) (lf 74774576095240) (lf 18143888187405) (lf 18143888187405)) (node (lf 53331750412305) (lf 846753699786293260) (lf 53331750412305) (lf 53331750412305)) (lf 3457287) (lf 15033171984)) (node (node (lf 15637880999) (lf 105014501195814) (lf 15637880999) (lf 15637880999)) (node (lf 876647) (lf 101162854842388) (lf 876647) (lf 876647)) (lf 3211591) (lf 12080873500))) (node (node (node (lf 900803497552822404) (lf 12482871354) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12416622745) (lf 1062963874087403600) (lf 12416622745) (lf 12416622745)) (node (lf 1990771) (lf 909824989048946738) (lf 1990771) (lf 1990771)) (lf 3383707)) (node (node (lf 5838659591) (lf 9150566958536455831630) (lf 5838659591) (lf 5838659591)) (node (lf 1035945575865450695) (lf 6936777487219280986120) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 68727329366077) (lf 1044946171204354122) (lf 68727329366077) (lf 68727329366077)) (lf 1134990677302771728)) (node (node (lf 1564833) (lf 76972189958156) (lf 1564833) (lf 1564833)) (node (lf 48934106587207) (lf 8560117989505461846028) (lf 48934106587207) (lf 48934106587207)) (lf 3277077) (lf 98966247669784)) (node (node (lf 15906349227) (lf 122606955724842) (lf 15906349227) (lf 15906349227)) (node (lf 7315726437) (lf 114355115524116) (lf 7315726437) (lf 7315726437)) (lf 3293521) (lf 8043744272225569259548)))) (node (node (node (node (lf 1335431) (lf 109963378065462) (lf 1335431) (lf 1335431)) (node (lf 102816619585683) (lf 1044936275599810616) (lf 102816619585683) (lf 102816619585683)) (node (lf 16577781959) (lf 7674692302657953431590) (lf 16577781959) (lf 16577781959)) (lf 3318163)) (node (node (lf 42333143965709) (lf 1008923970718318656) (lf 42333143965709) (lf 42333143965709)) (node (lf 35738222026781) (lf 129749620613208) (lf 35738222026781) (lf 35738222026781)) (node (lf 16712130803) (lf 7453376419664914595896) (lf 16712130803) (lf 16712130803)) (lf 10939990040)) (node (node (lf 84628054252200188107210772) (lf 105012487421960) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 129207314800843) (lf 8560136001704948105224) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023663) (lf 127551134302296) (lf 2023663) (lf 2023663)) (lf 981886979388424208)) (node (node (lf 4362346513) (lf 111057050353684) (lf 4362346513) (lf 4362346513)) (node (lf 1126021967331803290) (lf 909818389160312852) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3260709) (lf 13423018008))) (node (node (node (lf 2617319431) (lf 1638580) (lf 2617319431) (lf 2617319431)) (node (lf 31339772796951) (lf 108864469614662) (lf 31339772796951) (lf 31339772796951)) (node (lf 7315742795) (lf 828755795830571050) (lf 7315742795) (lf 7315742795)) (lf 3309929)) (node (node (lf 113259295359110) (lf 1117010368754810966) (lf 113259295359110) (lf 113259295359110)) (node (lf 1564859) (lf 630578720528236552) (lf 1564859) (lf 1564859)) (node (lf 113643749955258445950812216) (lf 1044936275599704120) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 12215148598)) (node (node (lf 10537361555) (lf 122604673974280) (lf 10537361555) (lf 10537361555)) (node (lf 100949364644900102929465358) (lf 1044909887320637448) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3162371) (lf 136347495530512)) (node (node (lf 30239724199943) (lf 12818743316) (lf 30239724199943) (lf 30239724199943)) (node (lf 1827023) (lf 97862038208532) (lf 1827023) (lf 1827023)) (lf 3391803) (lf 9150548914451132366872))) (node (node (node (lf 9739988966106397196292) (lf 963870381587398710) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 35737953558553) (lf 1044946171204460618) (lf 35737953558553) (lf 35737953558553)) (node (lf 13429788191944845590604) (lf 7674692309255023198258) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3449251)) (node (node (lf 97866870866067) (lf 1135024762163740748) (lf 97866870866067) (lf 97866870866067)) (node (lf 12027736550504854511682) (lf 747672310840082440) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16980599027) (lf 1044938474622959676) (lf 16980599027) (lf 16980599027)) (lf 1117015863829921888)) (node (node (lf 10537361549) (lf 122604941901836) (lf 10537361549) (lf 10537361549)) (node (lf 123709085573321) (lf 76973598736396) (lf 123709085573321) (lf 123709085573321)) (lf 3260681) (lf 6715317487938654404632)) (node (node (lf 15637880969) (lf 122606687289382) (lf 15637880969) (lf 15637880969)) (node (lf 1892581) (lf 103359596429332) (lf 1892581) (lf 1892581)) (lf 3342663) (lf 9150404801462079504412))) (node (node (node (lf 5033271307) (lf 138550948364346) (lf 5033271307) (lf 5033271307)) (node (lf 1116994424628740248) (lf 114356994695248) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 8255332403) (lf 936846586813218866) (lf 8255332403) (lf 8255332403)) (lf 3539327)) (node (node (lf 12282175639) (lf 136353267253326) (lf 12282175639) (lf 12282175639)) (node (lf 1035945575865442438) (lf 801715505965973512) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 17249050861) (lf 8707908148962381332554) (lf 17249050861) (lf 17249050861)) (lf 1008892084880637968)) (node (node (lf 1564827) (lf 1044940126306500620) (lf 1564827) (lf 1564827)) (node (lf 122060220711062) (lf 846753703544717324) (lf 122060220711062) (lf 122060220711062)) (lf 3408153) (lf 100065759117336)) (node (node (lf 1941645) (lf 97862440968242) (lf 1941645) (lf 1941645)) (node (lf 893029) (lf 7785299988) (lf 893029) (lf 893029)) (lf 3227987) (lf 138548935098396))))) (node (node (node (node (node (lf 90119) (lf 524334) (lf 90119) (lf 90119)) (node (lf 11142328850567594852366) (lf 860290895269298232) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1892455) (lf 127551134302228) (lf 1892455) (lf 1892455)) (lf 3424599)) (node (node (lf 10403029131) (lf 136352864600128) (lf 10403029131) (lf 10403029131)) (node (lf 94905178124558541550600218) (lf 127556167467090) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13724936103172250681444) (lf 1062947375842787378) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 89620666875920)) (node (node (lf 14429642887) (lf 9298140915524447191126) (lf 14429642887) (lf 14429642887)) (node (lf 114912455614601) (lf 6936804508817045258248) (lf 114912455614601) (lf 114912455614601)) (node (lf 1007727) (lf 1044949469739286608) (lf 1007727) (lf 1007727)) (lf 13422149648)) (node (node (lf 1564815) (lf 76973599350796) (lf 1564815) (lf 1564815)) (node (lf 66526426882073) (lf 936825696092291084) (lf 66526426882073) (lf 66526426882073)) (lf 3473693) (lf 109961363849240))) (node (node (node (lf 872488965) (lf 12483723322) (lf 872488965) (lf 872488965)) (node (lf 8929061900174174208146) (lf 105015977590844) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 197919140266084) (lf 909818390100131878) (lf 197919140266084) (lf 197919140266084)) (lf 3490145)) (node (node (lf 10537246853) (lf 1135030259721961536) (lf 10537246853) (lf 10537246853)) (node (lf 103916399665309) (lf 1062977068226936936) (lf 103916399665309) (lf 103916399665309)) (node (lf 16577880247) (lf 891813889074315320) (lf 16577880247) (lf 16577880247)) (lf 89620667269148)) (node (node (lf 87971199107208) (lf 860280996443275272) (lf 87971199107208) (lf 87971199107208)) (node (lf 119860593516682) (lf 891787500795248648) (lf 119860593516682) (lf 119860593516682)) (lf 2105473) (lf 123151745286160)) (node (node (lf 15100813465) (lf 12818464788) (lf 15100813465) (lf 15100813465)) (node (lf 2072801) (lf 91267250044948) (lf 2072801) (lf 2072801)) (lf 3162411) (lf 10201169944))) (node (node (node (lf 9597689991) (lf 14362771542) (lf 9597689991) (lf 9597689991)) (node (lf 93696104730989123407855638) (lf 122608834773062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15906726091) (lf 936842186485006378) (lf 15906726091) (lf 15906726091)) (lf 3260781)) (node (node (lf 10035389081661512728584) (lf 16644636792) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11806492703664705601568) (lf 828737101985120264) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1153058410315186360) (lf 101162855104568) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 1335360)) (node (node (lf 14698111123) (lf 1044940126038065160) (lf 14698111123) (lf 14698111123)) (node (lf 8781650092566125297862) (lf 74774576037896) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3293443) (lf 1117005965339246608)) (node (node (lf 12282290311) (lf 860288695038050342) (lf 12282290311) (lf 12282290311)) (node (lf 106390194929471083827036192) (lf 891813885987192852) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3408193) (lf 136349643374616))) (node (node (node (lf 1188963496839159812) (lf 123157516910646) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1405189058732695606) (lf 114355585302608) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1957999) (lf 891810588660383794) (lf 1957999) (lf 1957999)) (lf 3375485)) (node (node (lf 1243008891927830532) (lf 16643981388) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 118211393167559) (lf 7305676339897124077576) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250203) (lf 1044943972181098566) (lf 16846250203) (lf 16846250203)) (lf 109961363521552)) (node (node (lf 221207) (lf 860288693293219852) (lf 221207) (lf 221207)) (node (lf 15034097864) (lf 6936777489418304241676) (lf 15034097864) (lf 15034097864)) (lf 3326221) (lf 85772107743256)) (node (node (lf 1342130966965346314) (lf 1062940778773078054) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1990887) (lf 1044943972181000212) (lf 1990887) (lf 1990887)) (lf 3457357) (lf 1116978477548437532)))) (node (node (node (node (lf 9518817189505810874372) (lf 14362001454) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1378164161762451474) (lf 101161445769272) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 7986798631) (lf 801732000922091558) (lf 7986798631) (lf 7986798631)) (lf 3277145)) (node (node (lf 11476885643) (lf 622656) (lf 11476885643) (lf 11476885643)) (node (lf 138001260109995) (lf 12818743378) (lf 138001260109995) (lf 138001260109995)) (node (lf 1675407239156768868) (lf 1062947376379822130) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 1335312)) (node (node (lf 13745439023113) (lf 9150593986731289870426) (lf 13745439023113) (lf 13745439023113)) (node (lf 1044949476249747592) (lf 8707691939896383438856) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2105591) (lf 1044949470544724048) (lf 2105591) (lf 2105591)) (lf 12080119824)) (node (node (lf 2214830105) (lf 97860763140116) (lf 2214830105) (lf 2214830105)) (node (lf 12691900407449987498008) (lf 76973599293452) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3440927) (lf 981868287690801176))) (node (node (node (lf 106501) (lf 113261777895488) (lf 106501) (lf 106501)) (node (lf 103366442524850) (lf 1044940129527726140) (lf 103366442524850) (lf 103366442524850)) (node (lf 16712016103) (lf 8707800042780114944038) (lf 16712016103) (lf 16712016103)) (lf 3195235)) (node (node (lf 5301739535) (lf 123158724870220) (lf 5301739535) (lf 5301739535)) (node (lf 16980091061) (lf 127551134302303) (lf 16980091061) (lf 16980091061)) (node (lf 9150697582724241866934) (lf 909828287583830072) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1335342)) (node (node (lf 101165808427144) (lf 860290892048072712) (lf 101165808427144) (lf 101165808427144)) (node (lf 59928820162635) (lf 8707773004689676255240) (lf 59928820162635) (lf 59928820162635)) (lf 8658034785) (lf 117661166649360)) (node (node (lf 1466531) (lf 6376062996) (lf 1466531) (lf 1466531)) (node (lf 794719) (lf 93464394285076) (lf 794719) (lf 794719)) (lf 3162419) (lf 8265069170114444247064))) (node (node (node (lf 11208351879) (lf 16644472952) (lf 11208351879) (lf 11208351879)) (node (lf 135801968418983) (lf 108864469893190) (lf 135801968418983) (lf 135801968418983)) (node (lf 15772246187) (lf 93464394612778) (lf 15772246187) (lf 15772246187)) (lf 3178869)) (node (node (lf 5570207763) (lf 1008919572671742028) (lf 5570207763) (lf 5570207763)) (node (lf 680003) (lf 936823494652624904) (lf 680003) (lf 680003)) (node (lf 140754200363192) (lf 7453376421863937851452) (lf 140754200363192) (lf 140754200363192)) (lf 1335372)) (node (node (lf 8043618171440365453450) (lf 1062924286098661384) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1712209) (lf 747674506507747340) (lf 1712209) (lf 1712209)) (lf 3383707) (lf 1117010363385823248)) (node (node (lf 1368201) (lf 1004411579695415334) (lf 1368201) (lf 1368201)) (node (lf 843877) (lf 101160975794196) (lf 843877) (lf 843877)) (lf 3522881) (lf 819754098697355292))) (node (node (node (lf 110511187370117) (lf 1116994970222854202) (lf 110511187370117) (lf 110511187370117)) (node (lf 136901614297269) (lf 122609505861712) (lf 136901614297269) (lf 136901614297269)) (node (lf 16040943823) (lf 909824986767245362) (lf 16040943823) (lf 16040943823)) (lf 3506557)) (node (node (lf 3691192343) (lf 117661569302606) (lf 3691192343) (lf 3691192343)) (node (lf 118210990497927) (lf 8707628889501600137224) (lf 118210990497927) (lf 118210990497927)) (node (lf 2072701) (lf 1044943972986585158) (lf 2072701) (lf 2072701)) (lf 1008889885857349648)) (node (node (lf 1319067) (lf 936853735249412108) (lf 1319067) (lf 1319067)) (node (lf 12470512451469747699730) (lf 7305739392490930634764) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 3490065) (lf 819754098428919832)) (node (node (lf 1548459) (lf 909832139498405930) (lf 1548459) (lf 1548459)) (node (lf 1990819) (lf 1062960569982205972) (lf 1990819) (lf 1990819)) (lf 3178833) (lf 1116978477548535836)))) (node (node (node (node (lf 1335429) (lf 16912449582) (lf 1335429) (lf 1335429)) (node (lf 133602945179827) (lf 101161445818424) (lf 133602945179827) (lf 133602945179827)) (node (lf 15638257863) (lf 8707691956389057855526) (lf 15638257863) (lf 15638257863)) (lf 3391835)) (node (node (lf 1155085) (lf 13825065024) (lf 1155085) (lf 1155085)) (node (lf 9224227824150619963546) (lf 127550328922200) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7986798679) (lf 846777890921480248) (lf 7986798679) (lf 7986798679)) (lf 109962102767640)) (node (node (lf 48932092846101) (lf 12818571352) (lf 48932092846101) (lf 48932092846101)) (node (lf 99740291233317385855918146) (lf 7674692286165279014920) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 2056439) (lf 127551134302290) (lf 2056439) (lf 2056439)) (lf 1116992771199516688)) (node (node (lf 2214797329) (lf 108864469516308) (lf 2214797329) (lf 2214797329)) (node (lf 12765696389844702937114) (lf 828753594659684372) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3178789) (lf 109961363947544))) (node (node (node (lf 1155205) (lf 136351522422848) (lf 1155205) (lf 1155205)) (node (lf 12617973941) (lf 909835989198389318) (lf 12617973941) (lf 12617973941)) (node (lf 16712016073) (lf 91267250454566) (lf 16712016073) (lf 16712016073)) (lf 3211625)) (node (node (lf 5301985295) (lf 13826064462) (lf 5301985295) (lf 5301985295)) (node (lf 516155) (lf 6567671468958578475016) (lf 516155) (lf 516155)) (node (lf 66528306077753) (lf 8707800052675719594040) (lf 66528306077753) (lf 66528306077753)) (lf 1474723)) (node (node (lf 3959644179) (lf 936853734980976648) (lf 3959644179) (lf 3959644179)) (node (lf 1495239061920104460) (lf 8560226073697495678984) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 17249050873) (lf 117653516156944)) (node (node (lf 19596607492) (lf 127558314950676) (lf 19596607492) (lf 19596607492)) (node (lf 1843423) (lf 891810587452260372) (lf 1843423) (lf 1843423)) (lf 3211577) (lf 8043744270026546003992))) (node (node (node (lf 13356032135) (lf 1008906378532094006) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651826838) (lf 111057050419274) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1639378441399517284) (lf 6936804531906789441586) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3252619)) (node (node (lf 5570453523) (lf 1008923970718318668) (lf 5570453523) (lf 5570453523)) (node (lf 15302459524) (lf 1062924286098046984) (lf 15302459524) (lf 15302459524)) (node (lf 8389615707) (lf 936852082492309564) (lf 8389615707) (lf 8389615707)) (lf 14362632278)) (node (node (lf 33537050976269) (lf 122604674252808) (lf 33537050976269) (lf 33537050976269)) (node (lf 53331750395921) (lf 936825693675880460) (lf 53331750395921) (lf 53331750395921)) (lf 3178761) (lf 1117015860944044048)) (node (node (lf 1515657) (lf 91265841119270) (lf 1515657) (lf 1515657)) (node (lf 942183) (lf 891816085010481172) (lf 942183) (lf 942183)) (lf 3227975) (lf 1135006072613863452))) (node (node (node (lf 1138699) (lf 113262180548666) (lf 1138699) (lf 1138699)) (node (lf 16711622837) (lf 1062963868517261392) (lf 16711622837) (lf 16711622837)) (node (lf 7852679251) (lf 936846584531517490) (lf 7852679251) (lf 7852679251)) (lf 3408255)) (node (node (lf 5838921751) (lf 9298140911126400680014) (lf 5838921751) (lf 5838921751)) (node (lf 963883583378350214) (lf 7305712368694143107080) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 14020102025499227619388) (lf 1044946171204403274) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 85764994203664)) (node (node (lf 1826977) (lf 105012756414476) (lf 1826977) (lf 1826977)) (node (lf 103367511432038939215052822) (lf 828739305035202572) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3293461) (lf 12080840728)) (node (node (lf 15906201741) (lf 93466273767466) (lf 15906201741) (lf 15906201741)) (node (lf 7852597349) (lf 1044949469739221012) (lf 7852597349) (lf 7852597349)) (lf 3342673) (lf 9150548916650155622428)))) (node (node (node (node (lf 1204363) (lf 12215287862) (lf 1204363) (lf 1204363)) (node (lf 133603213598867) (lf 1062954527768805432) (lf 133603213598867) (lf 133603213598867)) (node (lf 15503777959) (lf 846767995316830246) (lf 15503777959) (lf 15503777959)) (lf 3375457)) (node (node (lf 9887580933094851559428) (lf 1117010363385823296) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 68723839311931) (lf 129757338239064) (lf 68723839311931) (lf 68723839311931)) (node (lf 16712130791) (lf 891813886792613944) (lf 16712130791) (lf 16712130791)) (lf 1116982327987077144)) (node (node (lf 84628054252200188107210760) (lf 74773166194696) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 120410416439435) (lf 846751504521461768) (lf 120410416439435) (lf 120410416439435)) (node (lf 2023647) (lf 129750157590616) (lf 2023647) (lf 2023647)) (lf 1008908577555300368)) (node (node (lf 6509830161) (lf 122609103093780) (lf 6509830161) (lf 6509830161)) (node (lf 1843419) (lf 936839987327189012) (lf 1843419) (lf 1843419)) (lf 3309861) (lf 1117002668952191000))) (node (node (node (lf 4764803079) (lf 117659824472140) (lf 4764803079) (lf 4764803079)) (node (lf 31339772698647) (lf 108858027163718) (lf 31339772698647) (lf 31339772698647)) (node (lf 7315742763) (lf 8560118005998136262698) (lf 7315742763) (lf 7315742763)) (lf 3342697)) (node (node (lf 9346855575561) (lf 1008926176720978010) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564855) (lf 630578722407284744) (lf 1564855) (lf 1564855)) (node (lf 113643749955258445145505848) (lf 1062950674377621560) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 102265520652346)) (node (node (lf 10537361547) (lf 74772696784904) (lf 10537361547) (lf 10537361547)) (node (lf 114912858300615) (lf 1062924286098554888) (lf 114912858300615) (lf 114912858300615)) (lf 3187075) (lf 138546787221520)) (node (node (lf 56628540203047) (lf 7785406484) (lf 56628540203047) (lf 56628540203047)) (node (lf 1843297) (lf 97862440861716) (lf 1843297) (lf 1843297)) (lf 3440955) (lf 8265123213309972791320))) (node (node (node (lf 9739988966106397196292) (lf 1116992771199696950) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 66524816023607) (lf 1044957722653294666) (lf 66524816023607) (lf 66524816023607)) (node (lf 1639378441399468108) (lf 846774592386596914) (lf 1639378441399468108) (lf 1639378441399468108)) (lf 3506553)) (node (node (lf 10182728842672787832836) (lf 14630469708) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12027664488512300269574) (lf 8560036922513145774088) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16980599019) (lf 1044938474623008828) (lf 16980599019) (lf 16980599019)) (lf 16912769148)) (node (node (lf 10805813389) (lf 860278797688422412) (lf 10805813389) (lf 10805813389)) (node (lf 123159329751240) (lf 7305658327697637818380) (lf 123159329751240) (lf 123159329751240)) (lf 3293449) (lf 702645109048705048)) (node (node (lf 127555698213000) (lf 1044940128051331110) (lf 127555698213000) (lf 127555698213000)) (node (lf 1925349) (lf 103359999082516) (lf 1925349) (lf 1925349)) (lf 3162443) (lf 102265050841116))) (node (node (node (lf 5033287691) (lf 13422395456) (lf 5033287691) (lf 5033287691)) (node (lf 1531963) (lf 122609506091088) (lf 1531963) (lf 1531963)) (node (lf 7718199347) (lf 97862441123890) (lf 7718199347) (lf 7718199347)) (lf 3244417)) (node (node (lf 14429659287) (lf 138552290541646) (lf 14429659287) (lf 14429659287)) (node (lf 14027399367) (lf 801715506368626696) (lf 14027399367) (lf 14027399367)) (node (lf 16980484285) (lf 1044946172009840714) (lf 16980484285) (lf 16980484285)) (lf 1134992876326060048)) (node (node (lf 1826971) (lf 1044912086343999500) (lf 1826971) (lf 1826971)) (node (lf 135254830145686) (lf 891789697939456012) (lf 135254830145686) (lf 135254830145686)) (lf 3424537) (lf 837753097870065688)) (node (node (lf 129754989936780) (lf 105015306551346) (lf 129754989936780) (lf 129754989936780)) (node (lf 958565) (lf 127550328864788) (lf 958565) (lf 958565)) (lf 3277139) (lf 12080119854))))) (node (node (node (node (node (lf 155655) (lf 136347495432238) (lf 155655) (lf 155655)) (node (lf 11142328850567594819598) (lf 1004411580903374904) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7047274567) (lf 129750157590548) (lf 7047274567) (lf 7047274567)) (lf 3490135)) (node (node (lf 11476770955) (lf 113254932774976) (lf 11476770955) (lf 11476770955)) (node (lf 103916399648939) (lf 127550328922194) (lf 103916399648939) (lf 103916399648939)) (node (lf 1675407239156768882) (lf 97864320221234) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 12080930832)) (node (node (lf 14429905047) (lf 123159664394326) (lf 14429905047) (lf 14429905047)) (node (lf 15638077641) (lf 7674674271766769500168) (lf 15638077641) (lf 15638077641)) (node (lf 974959) (lf 1062963868517204048) (lf 974959) (lf 974959)) (lf 376848)) (node (node (lf 1826959) (lf 105014500835348) (lf 1826959) (lf 1826959)) (node (lf 66526963769369) (lf 1044912086343893004) (lf 66526963769369) (lf 66526963769369)) (lf 3490077) (lf 83567984508952))) (node (node (node (lf 1409359877) (lf 1135009372759359546) (lf 1409359877) (lf 1409359877)) (node (lf 8929061901273685835922) (lf 103360469024828) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1621361843598311524) (lf 909818391979180070) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3514795)) (node (node (lf 85771370446980) (lf 16643981376) (lf 85771370446980) (lf 85771370446980)) (node (lf 139100906021045) (lf 1062977062656868447) (lf 139100906021045) (lf 139100906021045)) (node (lf 16577781975) (lf 7674755362948341383224) (lf 16577781975) (lf 16577781975)) (lf 10940022812)) (node (node (lf 101165808427158) (lf 860285394489851912) (lf 101165808427158) (lf 101165808427158)) (node (lf 128656686538890) (lf 909801897023062024) (lf 128656686538890) (lf 128656686538890)) (lf 8658067577) (lf 524304)) (node (node (lf 123156108116120) (lf 6376013844) (lf 123156108116120) (lf 123156108116120)) (node (lf 1843357) (lf 828755793682972692) (lf 1843357) (lf 1843357)) (lf 3359023) (lf 1116976278525280280))) (node (node (node (lf 10134560903) (lf 14631207002) (lf 10134560903) (lf 10134560903)) (node (lf 93696104730989123407757334) (lf 1044943978019749958) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15906726059) (lf 936842186887659562) (lf 15906726059) (lf 15906726059)) (lf 3342701)) (node (node (lf 1204243) (lf 16913072252) (lf 1204243) (lf 1204243)) (node (lf 11806492703664705568800) (lf 846751500763037704) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 140754200477880) (lf 8707908139066776682552) (lf 140754200477880) (lf 140754200477880)) (lf 123158725419104)) (node (node (lf 12550627467) (lf 1044909887320743944) (lf 12550627467) (lf 12550627467)) (node (lf 8781650092566125297806) (lf 8707908112678497615880) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3326211) (lf 981902372551442448)) (node (node (lf 15503646887) (lf 1004403883113906214) (lf 15503646887) (lf 15503646887)) (node (lf 17248821457) (lf 909828284765110292) (lf 17248821457) (lf 17248821457)) (lf 3440961) (lf 138548666662936))) (node (node (node (lf 110511187370119) (lf 136351656640566) (lf 110511187370119) (lf 110511187370119)) (node (lf 1405189058732695576) (lf 122609505812560) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 7449960527) (lf 8560181060790966075442) (lf 7449960527) (lf 7449960527)) (lf 3391869)) (node (node (lf 1237015) (lf 16912449612) (lf 1237015) (lf 1237015)) (node (lf 127007486189767) (lf 7453250292487068925960) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846250171) (lf 1044943972181147718) (lf 16846250171) (lf 16846250171)) (lf 83567984181264)) (node (node (lf 221199) (lf 891817738975625228) (lf 221199) (lf 221199)) (node (lf 63228026183699) (lf 801717705391882252) (lf 63228026183699) (lf 63228026183699)) (lf 3375377) (lf 9150287705672744402968)) (node (node (lf 12550758539) (lf 1062972118746890278) (lf 12550758539) (lf 12550758539)) (node (lf 1892515) (lf 108859436351508) (lf 1892515) (lf 1892515)) (lf 3408207) (lf 13423050780)))) (node (node (node (node (lf 1106053) (lf 14630469678) (lf 1106053) (lf 1106053)) (node (lf 1378164162030886930) (lf 122607895199800) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 6912794663) (lf 6936804525309719674918) (lf 6912794663) (lf 6912794663)) (lf 3293529)) (node (node (lf 13624369291) (lf 136347495530560) (lf 13624369291) (lf 13624369291)) (node (lf 7010609527555859234970) (lf 7785406546) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8121147495) (lf 7305757431078695960632) (lf 8121147495) (lf 8121147495)) (lf 548880)) (node (node (lf 48929945346069) (lf 136354475212896) (lf 48929945346069) (lf 48929945346069)) (node (lf 1663051) (lf 828737106011947016) (lf 1663051) (lf 1663051)) (node (lf 2105583) (lf 1062963869054238800) (lf 2105583) (lf 2105583)) (lf 13423247376)) (node (node (lf 2214830097) (lf 105015708942356) (lf 2214830097) (lf 2214830097)) (node (lf 1549304248486510616) (lf 8707908114877520871436) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 3473695) (lf 1008889885857677336))) (node (node (node (lf 172037) (lf 119858847760448) (lf 172037) (lf 172037)) (node (lf 103366442524850) (lf 1044938474623066172) (lf 103366442524850) (lf 103366442524850)) (node (lf 15638257865) (lf 936839989743452198) (lf 15638257865) (lf 15638257865)) (lf 3260771)) (node (node (lf 3154239499) (lf 1638476) (lf 3154239499) (lf 3154239499)) (node (lf 1135011022429913244) (lf 127558315049064) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 2039929) (lf 936849883066400824) (lf 2039929) (lf 2039929)) (lf 548910)) (node (node (lf 1269787) (lf 891817738707189768) (lf 1269787) (lf 1269787)) (node (lf 44535388921869) (lf 909801899304763400) (lf 44535388921869) (lf 44535388921869)) (lf 8658034753) (lf 123158724870160)) (node (node (lf 2392068) (lf 14965997588) (lf 2392068) (lf 2392068)) (node (lf 778331) (lf 1044928579017981972) (lf 778331) (lf 778331)) (lf 3359031) (lf 113259898847256))) (node (node (node (lf 13355835527) (lf 16912908412) (lf 13355835527) (lf 13355835527)) (node (lf 7010591510958326464662) (lf 108859436556358) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224444023324234301610) (lf 1044928579018358826) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277173)) (node (node (lf 3422740499) (lf 13825065036) (lf 3422740499) (lf 3422740499)) (node (lf 1876169) (lf 74772293779464) (lf 1876169) (lf 1876169)) (node (lf 2056315) (lf 891816086218522684) (lf 2056315) (lf 2056315)) (lf 1008919577168183374)) (node (node (lf 1286173) (lf 74774575833096) (lf 1286173) (lf 1286173)) (node (lf 53331750412365) (lf 801717702841499660) (lf 53331750412365) (lf 53331750412365)) (lf 3408135) (lf 1135024762163740688)) (node (node (lf 1908903) (lf 1004413778718703654) (lf 1908903) (lf 1908903)) (node (lf 876645) (lf 1044936275599491092) (lf 876645) (lf 876645)) (lf 3547567) (lf 837768497206870044))) (node (node (node (lf 13490004101) (lf 109963645648954) (lf 13490004101) (lf 13490004101)) (node (lf 12416639129) (lf 1044949475577888848) (lf 12416639129) (lf 12416639129)) (node (lf 16040911055) (lf 909824987169898546) (lf 16040911055) (lf 16040911055)) (lf 3539325)) (node (node (lf 5838675991) (lf 9150548944137946316878) (lf 5838675991) (lf 5838675991)) (node (lf 127007083520135) (lf 765686711228645384) (lf 127007083520135) (lf 127007083520135)) (node (lf 70926889558125) (lf 936859779073704010) (lf 70926889558125) (lf 70926889558125)) (lf 10200743952)) (node (node (lf 1319063) (lf 1004417075508805644) (lf 1319063) (lf 1319063)) (node (lf 12470512453668770955282) (lf 7453313345080875483148) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 3178773) (lf 98966247571480)) (node (node (lf 1400973) (lf 909820589593149482) (lf 1400973) (lf 1400973)) (node (lf 1089999768121016482) (lf 111058459639828) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3211601) (lf 8043708243428550230044)))) (node (node (node (node (lf 1138823) (lf 837769598329110582) (lf 1138823) (lf 1138823)) (node (lf 102816485367955) (lf 122607895248952) (lf 102816485367955) (lf 102816485367955)) (node (lf 15638257831) (lf 828753598686363686) (lf 15638257831) (lf 15638257831)) (lf 3490139)) (node (node (lf 15944059559947) (lf 1117005965339246656) (lf 15944059559947) (lf 15944059559947)) (node (lf 9224227823600260169882) (lf 127558314950744) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986798647) (lf 8560136028093227171896) (lf 7986798647) (lf 7986798647)) (lf 963859940656201752)) (node (node (lf 48930482233353) (lf 860264503768612872) (lf 48930482233353) (lf 48930482233353)) (node (lf 99740291179273090748661770) (lf 846751502239760392) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056431) (lf 129750157590610) (lf 2056431) (lf 2056431)) (lf 1135007169977434128)) (node (node (lf 4362346521) (lf 122608834625556) (lf 4362346521) (lf 4362346521)) (node (lf 16846119115) (lf 846767993437601812) (lf 16846119115) (lf 16846119115)) (lf 3195173) (lf 963880281621315608))) (node (node (node (lf 1105927) (lf 138550545711168) (lf 1105927) (lf 1105927)) (node (lf 1499191) (lf 1004413780866187334) (lf 1499191) (lf 1499191)) (node (lf 1117020816129425608) (lf 1062940779310055462) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3228009)) (node (node (lf 13892706443) (lf 1008923977697722454) (lf 13892706443) (lf 13892706443)) (node (lf 516151) (lf 6789032397843495747592) (lf 516151) (lf 516151)) (node (lf 66528305946681) (lf 936849885348102200) (lf 66528305946681) (lf 66528305946681)) (lf 138550546030716)) (node (node (lf 3959644171) (lf 105012487929864) (lf 3959644171) (lf 3959644171)) (node (lf 1695823) (lf 936823497069035528) (lf 1695823) (lf 1695823)) (lf 17249018081) (lf 123151745384464)) (node (node (lf 19596607492) (lf 129749620613140) (lf 19596607492) (lf 19596607492)) (node (lf 1827035) (lf 909824986230177812) (lf 1827035) (lf 1827035)) (lf 3277113) (lf 8265105198911463276568))) (node (node (node (lf 7305658333200028598407) (lf 12214337590) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076653868811560468630) (lf 111057050468426) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1639370194860933196) (lf 828760195756130354) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 3375481)) (node (node (lf 12013723795) (lf 14362001484) (lf 12013723795) (lf 12013723795)) (node (lf 1630279) (lf 74774575480840) (lf 1630279) (lf 1630279)) (node (lf 8389615675) (lf 8560226102284798001212) (lf 8389615675) (lf 8389615675)) (lf 1117010366271782998)) (node (node (lf 10478020867438799962132) (lf 105012755857420) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1513262256791076940) (lf 76971719688204) (lf 1513262256791076940) (lf 1513262256791076940)) (lf 3211529) (lf 16643981328)) (node (node (lf 1908921) (lf 122606687240230) (lf 1908921) (lf 1908921)) (node (lf 942187) (lf 909830483788398612) (lf 942187) (lf 942187)) (lf 3260743) (lf 819740898383806492))) (node (node (node (lf 1812045835) (lf 9150566947541339553850) (lf 1812045835) (lf 1812045835)) (node (lf 136901614280857) (lf 1062972121565462608) (lf 136901614280857) (lf 136901614280857)) (node (lf 7852679219) (lf 936846584934170674) (lf 7852679219) (lf 7852679219)) (lf 3473791)) (node (node (lf 10268893331) (lf 123159127523406) (lf 10268893331) (lf 10268893331)) (node (lf 1035941177416278150) (lf 7453286321284087955464) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 14020102025499227553852) (lf 1062960569982320714) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 85766202163216)) (node (node (lf 1269911) (lf 76972190007308) (lf 1269911) (lf 1269911)) (node (lf 135804116066455) (lf 846753701665669132) (lf 135804116066455) (lf 135804116066455)) (lf 3326229) (lf 1116991673835913240)) (node (node (lf 1548429) (lf 891817741525762098) (lf 1548429) (lf 1548429)) (node (lf 860261) (lf 114356994572308) (lf 860261) (lf 860261)) (lf 3162451) (lf 123155772080156)))) (node (node (node (node (lf 1335435) (lf 1116992775226589238) (lf 1335435) (lf 1335435)) (node (lf 6863008549520194945170) (lf 105015709433912) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076870068535266164902) (lf 846767997195878438) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408225)) (node (node (lf 9887797105876965343236) (lf 1117012562409111616) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 68723570860061) (lf 12818743384) (lf 68723570860061) (lf 68723570860061)) (node (lf 16712130775) (lf 891813887195267128) (lf 16712130775) (lf 16712130775)) (lf 98966986522652)) (node (node (lf 101715094462601) (lf 122604673466376) (lf 101715094462601) (lf 101715094462601)) (node (lf 129206509461643) (lf 7453376393276635529224) (lf 129206509461643) (lf 129206509461643)) (node (lf 2023615) (lf 1062977063193772136) (lf 2023615) (lf 2023615)) (lf 5100797968)) (node (node (lf 6510092321) (lf 114362027737108) (lf 6510092321) (lf 6510092321)) (node (lf 15101288605) (lf 91265370996756) (lf 15101288605) (lf 15101288605)) (lf 3326245) (lf 963853888912982040))) (node (node (node (lf 4764852231) (lf 123157382692940) (lf 4764852231) (lf 4764852231)) (node (lf 30239992635415) (lf 122608834723910) (lf 30239992635415) (lf 30239992635415)) (node (lf 7181262891) (lf 846770194340085802) (lf 7181262891) (lf 7181262891)) (lf 3178861)) (node (node (lf 44531361882121) (lf 14631370842) (lf 44531361882121) (lf 44531361882121)) (node (lf 11806208975238779568160) (lf 747672307484491784) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136905775456441) (lf 101162855055416) (lf 136905775456441) (lf 136905775456441)) (lf 102265520750650)) (node (node (lf 12550643867) (lf 105012487979016) (lf 12550643867) (lf 12550643867)) (node (lf 114912858300559) (lf 74774575988744) (lf 114912858300559) (lf 114912858300559)) (lf 3219847) (lf 963883575726948368)) (node (node (lf 56628003266567) (lf 14966226964) (lf 56628003266567) (lf 56628003266567)) (node (lf 12986944728738332016672) (lf 1044932977064558612) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3506491) (lf 119856968712216))) (node (node (node (lf 1188959098322862084) (lf 1135007169977614390) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 66524279136281) (lf 1062960575552520266) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980484331) (lf 8560136024794692288562) (lf 16980484331) (lf 16980484331)) (lf 3539321)) (node (node (lf 1243008891927830546) (lf 15033172044) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 12027736546106338197510) (lf 747672312719130632) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16980598971) (lf 103361878360124) (lf 16980598971) (lf 16980598971)) (lf 702645106632753168)) (node (node (lf 12684861581) (lf 1004393985764278284) (lf 12684861581) (lf 12684861581)) (node (lf 14027440328) (lf 7674593209172499939340) (lf 14027440328) (lf 14027440328)) (lf 3326217) (lf 7600761203478323494936)) (node (node (lf 1400875) (lf 1044926379995160614) (lf 1400875) (lf 1400875)) (node (lf 1990885) (lf 1044938474622779412) (lf 1990885) (lf 1990885)) (lf 3195211) (lf 85767007764508))) (node (node (node (lf 2885902347) (lf 117661166649408) (lf 2885902347) (lf 2885902347)) (node (lf 32439015923739) (lf 12818514002) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577880243) (lf 1044932977064820786) (lf 16577880243) (lf 16577880243)) (lf 10939367491)) (node (node (lf 12282159251) (lf 8265123247394833252438) (lf 12282159251) (lf 12282159251)) (node (lf 15638012103) (lf 8560090965708674318344) (lf 15638012103) (lf 15638012103)) (node (lf 1153060609606910140) (lf 1062960570519355466) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 100059182383120)) (node (node (lf 1237135) (lf 1044957718492545036) (lf 1237135) (lf 1237135)) (node (lf 1108007568553853078) (lf 909804096448970764) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3490073) (lf 7600896311467144855576)) (node (node (lf 25841409253391) (lf 1044940128856637490) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906709733) (lf 129749620555796) (lf 15906709733) (lf 15906709733)) (lf 3293523) (lf 1474606))))))
set_option maxRecDepth 524288 in
private def p19306 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1582305c6630c1517be33185ee8b6b198c2da45918cc2164229dc6610a7517de33085f68a6719f429945098cee1422318c67b0a1118be33a85088c5b19e4284462b8ce214221ecc62f07b1164e31683d88b2318ac1ec458f8c620f620b5c59102d516362c7816a8b17164c0b545538b1a05aa2a7c58b02d5010e2a780428aa3154402145478aa6010a006c547001915162a2800c8a7714ec0064d9b87f206da141c2b505050a1615a828486eb0ec41ba431585960c521b7c2cd06dd0efe1d683be8783067c1e044df8576137a6c1c3b91b05362e0d58d8a9b0f0aec6c345578a62155a6b9c43f1ae536661fd8d7c8a970ad42a545438592150a6a3c2bb1a8d0d2e1dd834a868b0eec1a2434987760d22128c2bd04a1095615e825484af0af412b429785760a5a148c2bb05210a3e15d828e839306a40e4421f835a087a111c1ad04450dfe1dc837e86fb0ee41be424f857a093a129c2bd04a5089e0d68226844306b41104225835a08920f5c1ab03d50de61dc837886f70ee41bd439b876e0e6a6b1c3b91ac5365e01a8d2e8afb196c2be46078c4e181a2d8c65b0b6136562ba86509b27015420e82fa87830eb429883c09a4f051c6934d9183220a6c09881568b13173c2c44d8d833e363226fc4df05210f161d683c4973f2e7c60e815516c103ee15e80fb049d196632d86589b1f04f405181609b1b0eb429883c10ae60b126c5c44d07dd0a4e15d8292824705b40bb81229b1306840914d8789be0a4a6c2c407007a109c030863b0abb186c2ae4ae18156081a14ac2bb0529230e15d84df052920d603c81e4903f0e141c188c28eef1ddc08c811316a11dde5b8811116ad1dbe5708ba7022630ea3b6c76d0ede2064130881e8edf096c12f88348edb1ddc3b6825d0edd360e07e837c9aff05b40bb81249ae702040f24d69819a00bc6b28d5f9aaa03822bac61b0ae906d62cd81b48aef17042bb44eb87c60f942754d5b87ba0f7c2754d518a560b0a50ac3f9142300a40db464387f235fa260c3fb087a01e46be81e31a7a165225fc4bf0982148a31ac11301c116b604081e2825b19842d64129825205bc0964245856e09122abc2b30aad189604483248283050409e83248b4f19cc2d345838c3e1376334858289b7137426d83ee8c0704cc1ca45fd81120ca22e8c3ad033e155c1e185738b96189c3124557833e0b1a2a5c4d902720a0a2a4c3f70369150e207804105c115060d9853f80be14f62cb84cd8cc6155a01cc039080233021acc031014d00e62fe8b0b00520fc40d9859b0a8615cc01c814f179a359c65c40398bfa2c2c01483591952100c66183f1036616642a08643087600e422d833116e200d42a580a6807317f4585802907e2100c66181b30b36150c2b985950a7a17dc29d8359195233142798c95007207dc5b8403980f610ec1658a11142a13cc65c8bcd08ea03346ad8d51007204cc1b744c9899a143426443599ad235cc2fe8b0b07e20f742018cc3064e0d645b880350366167c2a4860107ba35cc194839307e20f842cb853f0c6a10941ea84070812327c60880550042031c3014359866e06cc2ca85970a7a14fc2e885ef1abe32c419983589b0335d42cc460386de32e22bcc6030ce615e21acc0bf06b135ce2fe8b0b01122dc40128091187601d400b8cc507e20f6c2018cc3087a06cc2ca85990a7a150431585611ade32c465c82cd08ea0f642038c9f05fa16926b7c025066602fc04f45fd998a35bc2fe8d729aff13cc22d45fd8bfa152c6548d7f039a30426bfc5fd01122dc40168091187610f41f884090366165429e862b07b235a61668cb88bfb33141f883dd0806330c5e6802f1ade073460884091ad216542cd853d0a8618ac2fe82cb08760f622fecca90bfa0ca26bec02d036d35ee21d84569af310f422b4d778342049a6bac6550c8535ce2018cc29ae313cc2454d6f88ea32e26b6c59d0365357e19b833d193e101c01e82de8bfb17f46af4d6b8a86193c2454d6987e206da2d2c33d05ed15ee0ec8b0a8a972f342018cc308760b2c66283f100ea284450a802f0a962dc40438c3b1aca16542cd853d0a8614ec2d285730c9e07946ad8cb9026211d4066848b09e600e22a6c33706bd152e2018cc30876354201cc0e301c200340c680eb02b216042c1854d0a96162c2bd816b007204726b3c0cd01c535961fe81b69ac712ac083837c9ac3064c0b583c10b1619cc30e4d5f872632e46aec2cd08ea03341b74d5b997203346acc1b71aaf038c6aac59b1aa719242b94d5187f600b41988d4f836e35362cc85410c86115a6a5c03505a9195e0778491023a12f422ec57f0c4e197222cc2b701da124c12384bd0b5e19cc32b43cb876a0f2a1e7c45d079e11626a4c44d01220c9a6a3c4e7052135161e984249a870bf419e82d507ba0c9a1a3c3bb068d176630d85d88bbb19842ee4d418a7a174269fc5d10cc218ca2f2c64b0bc934f633085a49a77174c2ef4d3981fa062269bc5430bf934d620382de9a67109c698c53f0c6934be2008d2e8ba714fc2e945a38cc6168a697c30705a9168633085a09a5b188c2b5c64b0ad503fe0808105004103e608180ff004103de07c80f70041031605580c4858b0acc1624d2b8f4e23841c188d89a5304f40a083289a4f144c28581e70529349646083550e61348e014802f005a2aca690c19f0585) (ReplayFast.packedGroup 6 0xd340c2852113920d24289817305ce0b441e5872b11660d4439742e785ce0b524e4c2bd0e8b107402a81c885cf0d3417381810a3e0df46c981cf069a144c0b983cb05ce147c261830d03a21d144e2c9c513922a7c25a8a92939312e425b8aaa938b284c50c84b3143d0ba601781111aa90b9e2908185057a0d2417382e90391270e0398987802e029a0edc1db130d257608c806089e316742b180a088b3101c16d421f80960be20edc4f11bd21654096859b0c9200bc2ce857501c6038422c89e903b6064410f8e1709161224150852b04c2272416189c50b8e08a42d889c3116e08320edc1db13d12486259848883b7385c0ed89dd07ee261c01781b70b36192424484b313b11216324848490a3354c2cd8de883b7076c22cc3fd13d1076e4f48e17130e00bc0db859b0c9216742ba84590916261c27882bd03b6214a278c0cd13a5076e244802f01c2076c12f89c488b3261c01781b70b3619242ce85750b2a04b44ae84f11386032c23b820d0916076e017842109120384293845903b6044c49044f1843e261c01781b70b3619242ce85750b2a17dc21082bb057a08a470b89c913a6359c6b480cd091612241b684f1053e0e1422c885092bb261c4e289d31ad2044449089d11c3625724e8c9d113c60ffc70f4e21888a118a70fc30b1c39274619989d108020c1c70ec03305a9386e10f8e1983ee08d270bc47513a538566ba84549c2706bc703809e9c23229c12f88569c1f36540704e0d81c2365424448278536209a705c0790141382621e88349c0f15842cc481b868e0bea10fc81b03ae087a4e5c12504f5087e41d89dd07ee206c15e8987043e00bc2a4859d0b2e15d469880e1021609ec257842713b2101c08989cb060224823eac16102aa1f3e3e887cf053a1f52702c4b3109935560708d550a913806203803d05c1206e700881a9c0700bc0da4e01830205cc0934dff882a0be26fec47d01aa0db240dc9c5057a1db46fe8435103537f615e89c50eda37ee289851f0995206e15e881b0ee2096c4144df98a26147c2634df7891237d6324859a836b03846a981b4843f0aec15e80c70196087c4e14df387fa11dc6f8c4891bdf194c6f6c59f036d37ae15a84d70c5536d62d785c28cdf066c33748b58e6222d41a988c0890312046da4de9805e06ba0acc09b031e05626dbc0b51b6d0f6669b83d89bcf00a41fe8de580c2378e29e81b69bc314d42634ddf8a6e131a33dc67b058d377609884d7050516f62d885bc9bb7167c2c74dd9841208ca2c4c29f0b11084e07c80210426094a45bc25f01da124c123481f903e331c25b8d1e903f12cc25c8cca8f331e6440f88b68f2f376445d83870f2d37661c083830f39375e09d81609bab0e1c6954dd381da03bc42d48f9827e0a940b0474591f21d541a7874491f30d541a888f89b4314ac26a8da09ba304fc14a4dcf921e1d5c1a988fa9b8f03d46e34dcd8b76171233cc19f0cf11cae1a783550e55372e3ab890f06aa2392696c09b031e0d546d28d2d018516ce07a849902d616cc122458d8b1a030a6e4c03b0385371626a84f682af37140ab4dc789320912035c12900d603dc09345eb8b1617aa6e2c5870b7d162609884d70b1205626e1c285072a17042df4dc19a62164a30fc6150c3d36fe16281591b7b161c2e5460389b2180a23fc47f095904f609d813d004116362b5858c8bcf18542f345658aca191a6ddc4a30a4536e61888db788d60cea6dac47f0a4536ce23582049b63109c6d7cd310b2d36b627382949b5714ec6d4c595036d35461508d50892f0a7c24b4da78156030a6d2c529078534e61dc8d389b4714ac6d0c2c509ee367e32785c48cef067c33b4d9d9a621902330c4d906220e5230ec5950361125e26b8131056a14a40c983ad0c3a187c2dc84dd0c9e0a14141815702b213dc27a866100f210f423b80cb0136115c31f8d3d025a16440f1820d092e11a43154d81815619be162867b0185162627b85890cdd3586077811c9aa314ac1624d35883a0be2690c3fb15c3366433ecd8108b519ee2b685ca8cf314c416246778a620b1433ac5730785160e0ac8583078515fe2bf85ca8ce711ac1034671808a011c0c4466982d618b2333c2e506fd198e26a86028cc313d41fc84f68cb70eb46b045418052150232bc3850cad18d6013863488b3097c22c465587fa35c22e8c2b30ba1192e15c8ae08c4f0acc6a845ad887e16b2301c3af0c05186e1648d348c2f00bc6b242c785660b1a102c2b904090c661658318818b066c06243c3875a0f0a16dc2c905b50b8616482e0848f0adc12342078572081a18bc2cb062d173e1598d2085870acc16142c185660b0215fc2b3057d0db6166836c85bb0b2416e42df85920b7a171c2c905c50da6166836886d70b341b54395875e0e5219dc3b30675162e2e7858a8b9b173c2e6416b8c4e05aa2c3c6270b0d17a631385e88b83189c30b456d8c4e15b22bfc6270afd00362e0800c8b3f17042cf45658b8215922afc5c10abd151630d85448c1f186c30745f38c3617ca2b1c61b0ac517fe30d85fe8a8f192c2a345a98c9616a22a8c65b0aa1181632d86048c9f19a433346158cd218522ddc6690b7518ae339862a8a9f19cc2a746138ce6184a2dcc6730b7116be33985ae8c931924327460d8c9218322dbc6490b6d14ce32a85328bc319542f045618caa)) (q (ReplayFast.packedGroup 6 0x3562726c4b30845392e22683289b5f0fcc69d8daf0365115e19984568a9b153418b4077859a034c03b853a9c930f4c22b41db8876076a18bc07b08760c5a723c407007a0b7a6b8cd7102aa19442ba8d669c8b10246e44e43880e109a720c2f9164938ee71d82da9c7f019404d80dc9c7b186c71dca8d06d50c5e19883169c7318042bb80e09c6f357c6cc4e358a2a143427f4e3387ba0f6c19e82f7002e0c9a718c1e7028e0a3a717c59b035d168e2d185969c5b35442a785c29b7f06446df4e2b81aa11f41b74e298226018232fc5cd0cbd206629784bb0cbe173416348178a5e0b1a3e6c2bb057a205c40c829b0f99389e2d081c09c4b167c30b4e23855608d21f2c3e507be10da4e1c031138519761ff843680fb11d406682cd00920ac42ca859d0b3617dc2ba864906da0dbc6b380e10912122c1c2849101de1354099818d0a4e12f432b865d007617040b5853b00fa0e526b8c4751ae1386e25a84889c2f004c00c80729beb004c00e80a69bdb10242124dd588ea19526e0cd4d036136c631e8d858b3e06c2323cded0c8d34ee20384249a5734ec18b453d8a7a37a252fc02f0052246a526c0cd01c1291e08c8de694830fa40f54a35813214ea4fbc3e308c527b606a853a93d300f403049c9805e04446f2492788a6164245dc079013d1876203899e8b5f34c421242e7889a02440f5404985ce0b3c02441db865a115a024c1db13920b9c1f8840108060af41ed81c900920aec1ee801703d60f7c00c82270c3a00dc2d78a9314820aec0f589f100522a7c20382c9117615242ca8d410b22186c21f843d066e0c9c52f48bb88ee27f230ec951129624bc4a28925124e10f4164840708ee164430e45af857607ac4e485af12a2252c4978945124a249c21e82c9080e12cc23b8dc1084d16be4e4851f03020dfc2d78db11175267e6d784249177144c28f84c311760dcc4cf8a8493b310f42c8499f880e109c494c63d0f4f167c50c45af948e27dc526802908ee12cc2448df50a910b9e0ed89c90302147c2d787a706fe267c17382d5006624bc4ec891a85cf0b9c03889f885cf076c4cf851f139206043d3837f0b5e0b9c2898173125212bc4f4830907961e7e46d88d51baa1e7a494c51f139206041bf851302e624a40e8830909960f2c6954929839624a24f4c5af0f4e267c4a284b312a124a64a28513057a147c2658929097226924cfc1cf03b522ce00782d48f4f16bc3d381da8fd310fc18b47a7839a24fa2d7c2e703b6144c15e851f00b216bc3f488b3060e27e44cf89ab0396132c50981110f0e1de412e87a6934b1e9c42dc85b10b9267e02c87e911660c1c4fc89c90052267c08989a50226144c28f8a470986293425987a6934b00f41b98061150a13342cb8548933f26941b9899492d701844b0c4cd0b2e06ba459c05913920aec15e8d4b05aa003c0088013004607241f183e5082e07ac11388b312c225ac523899513ee044c4cf496b82e601640c0812506e61e5408989a492c32a4c52089ab13e227f4164803d07ee01e40658daa8fd301644e48181057614840c2851302e60af428f8349079625ac6a582d5024a003c0088013004607241f183e5082e07ac1938227116625840e584cb11b629043f48a6892d701644f448db86e234ac1c083850f4522261f1832690b7096c12f888e8fd302fc19c87328b5f0b9c28f81db139206041bf82bd10b6222402c89f90f3e16bc12d81cb142516be02c89f905ce147c0ed89c903020dfc3cf81170226046428f81db139206041bf898f0f3e16bc46c8275107916be15e851f03b627240c0837f10b6222429788b7070e16bc46a85c3074a0e9c16188db05421fa24b1c0cb133224de6ca863485cf076c173896305aa07344f48307146a25ac48d8945127e24dc4a849e3870e23fa49bc40707ea12cc21386330bee24dc1b980cd08ea0db24ccc3f5133125ae173896305aa07344f48307007a25ac4d889ab1376101c1fa84b3084e278c319496b807a009c6c2811300c213342cb896b004e044c4f64d8595262a7c2038d8507ea18f42138db1839627126c2c0270b3e15226aac2e107aa0db2546cd370bad28ee1fb8db10a9128d60ed89c9125e076c4e48a41132a044c5268d6914752866014854893ff0e0c48649f9830205cc09249ed807a01842aa8d41080e27741708373151927a64e481cf0619174629885d08eab0e141c387488e9b1d3437883830ea9278e6a082e106e626924eec3f5096636124ecc9d9022a072c49449d9928a24fc0b98181024a144c28f8951098624dc25983730f75274e1d980b502d52746370825d0dc5267e0658d5492c7272415d82bd001e00440098023006600d416881c907c60f942028417044e22cc4b18a47125e26544fb83f7019606cc2ce857501c2044c520496392c626c44cf891b07ee00f40d985951a82153416f496385760af41138963128a249c1fb81af0b3619244a8893f133311dc490496385920aec15e8227007a06040b9812512c6144c28f84c313fe27f4501811309661e724b1c0cb12c615244b5c1b712cf0ff455549638b2a167429d85750132038a459c2bb03d625ec4b38917116600f41938549066e16546a0861a92c3266451a89ed126627e41648079007a032c3958de8916725ec4ab896712c625ac48b89610592032c01e80810a921cae2a2859c85cf) (ReplayFast.packedGroup 6 0x14ec1b385908e9b109c25989ae8e93265c26a81830a220ed41dc81750a3a0edc4d78603024a26fc26184b3121a240c1c187c08e7f0ee41dd8409080e26246c989968bd70ee41dd8409080e273c6c98a36867717ac19d436386c629b2336c3b90776276c6c98a448cd70ee41dd89eb1b26294232ec3b9076e0eec32bc90311de0c4446c461987ee35f22dfc03100e5154e020840f05bd13de23a85531acd13561da83bb09aa29c432b894906120d7226ac4f709aa25fc197833314ba11a455444d589ee16fc28883b90a3a0edc1dd862514ba195c54b84c30c322a244a483110c06292c1b984d5070e23ba27bc5bf021613da32bc5bf152e044c4da462f876a0eec1ae46198b7e14441da83b90a3a0edc54b84c30c3227fc4814619876a0ee41db838513c5180e1dc83bb00960c0417a45ff861238722e0c3b7077618922d6c3b707760244226832a8b1f0ed41db85ad0622163a2d6c3b5077616b22dfc9b5155e35a454445bb869e1e922d6c7ad07021ec227bc4f70a220ed428e8a970986236a2c7c7bd07021f022c5c0e10aa7365424541c784a6095410a81c707dd13de27b8551876a0eec1b0454b816a36ca26ac3b9076e0ed447f83bb11d6235431284d48a8f0ed41dc83bb0a8e1d2439a834f0e7d151e1dc83bb0a8e0d4c1aa88c88a8f0ed41dc83bb11d60d4446a44f7876a0ee44838a7107720eec47683530e9513561888a5c892b367c27a448f9bc6019223cc9691b26257a234c3b70776111622283228507012c17a40f389d2052c14a40eb80aa34d206ac2a71b0d02c63aa874c81330fd44904043808603ac04c80b101e60ff423a8033004600446cc85950b3a166c2fb864906de12241c980d30652035459440f38046026407583fd0162393c23a8033059a185c6b485950b3a166c2fb85750c920dbc1b68d67091612241d780ef02a6054429384d501a6124427b866b0cda18142e08375072a01ec2a2803f127a05aa069c5750bfe03841c2836c816701040e040b1813203ac1fe847505a200cc011800f036e16542cd85f70c920db4244837115a20dcc2598ac91bfe2b4a04cc0eb08ea0ff40118033019a06dc2cd86490912026456284b715a10266066803308ea0ff401181b70b3619242448ad10966075c569404381d611d416882d30066008c00782cd08720f8c0698043019a246c48f8acb07fa35942ca859b0bba16443248ad10916122427684b3096e2b4c56281d3157e103c56482f7066e0c5c25f8ad4808703ac069847505a200cc011800f00862b2c1fe807b1b520f8c21c82cd0bee164429d836d06e20b64729404381d60ff4021843908ea008c16686171ad216542ce859b025a17dc2c885750c9208341b68d670916122412f809902a6149c2038656808738941fe80330086034c21c847505a2008c16686010ca6163c1b68489095e026420382d90c2e0f8c2ca853b00f62cb432e8b2a81330b4400783e306e20be40198b21070a35a2021c3f9087211d416680b10b22010c01183f91ae2034c1f1847505a200cc00782cd0bee0dbc1b6837105f202cc04c853b05b22c445728b1f15ea0a1c198886e81ab0cc41fc8e590c2d026603d8af716262b9c6ab8287013221ba059c3af0bba0ad42a584d9027216fc2e080b30a7601ec1ca40b381e60b6458f8d57062e054c059816a8087008c1fc8d71087211d416680b100861642058c5950c2d010e03c8d3d106a078c16685f70a760dbc1b680f3016206fc16c854b0b76010a069c0d50412008c019844d088a10e423a82cd07fa11e40db80cd01a616542cd891d12322b545608d3d0b22192432a84c1106a122c244846909ae149c247862f0b760a0a06ac03308f203540668ac288f30ff4007802300660b4423a8445089a06dc2cd86490912122c2938439059a16542c885f707c60dbc1b683af06e2135417c8479092a2b941b98aea892b125403c84c10a760ae423480f3016206fc16c85470a1111e65768b2300f20b6429d40eb8066008c2a88b4b07f636a42fb8d3d0066008c56b80cd0aa22d2c1fd8e4f163a03ac597894f12a60b4400882cd1aae38dc0a98151168a043c08a8b0f0aa60ca42268aef00f23824260853b016205ac2c585bf0c3211e4301836e8aa70e4c1ce8e2b06d62c0c1c182291071154601980eb165e2b5c066894f12a60b4c011801500220b3422283290726154469e85f706de0dac1eb83d108e6393c1f78b1d03e62bbc03c883503c614ec0588e5b01e62d242a4859d0aea038c0a9815102d616fc23c4551806603ac5978ad7019a0b4c011856f088a038c0aa8b1d09fa118a075c03315ae03344a8895505a20b4c011800f1cbe2d2c0758b45169215442b780e301c2055408a8b1d161e13f425f455180f6033416685f70a76396c2a883d11c811546066895112aa393c0db8b1d0b3a13f42ba80e1022a12fc58740eb819a0fdc7278b1d00f6253c4a982cd03e6152457785950b3a10fc69e853b0aea20d42d680e301c202c40a9815101d605ac2a985bf08f2164472b84070aa111e623c847d050512fe23183e30886110425f865c9c830db41b883731c81397e01183fb1cba0cc472c4e5d87f606ca72dc417082a2b7c0208b249adb158c6b64e598876353272bc43f1a7a14ec2c881bf0b59355e6ab8d989cab359c1b785f70add394e17c8ac89ca312cc1c44e4f82aa))) (q (q (ReplayFast.packedGroup 6 0x128c1bc469d8956281a19dc3b30675034e06680d2897f0ffc25f4699868223fa34bc6970dae1a7234bc6970d320e143694697870e0e0434b457f911a21cc14d87ea823b04742bf82be9ae3051c5884bdb88ea2f6a440c881114535b6156823496ff0ccc1968b7e90cf219c3e147e981021fa26b0c3f71a3d35662048a3a9aaf11d423b8afa9aa311dc2454b5d88ea122a44dc29b113529c601e803b16b91d8e03c8e1284271d8c10947a384c21e8a44dc1311b7d1d6e3ad8d508427084c538475b84c21d6a440c89b070a1e3a3bcc25d04c21de23fac387110119960898bc2838f09a433281c68fb71f6c6e387f48ec7084c0cb81910ec535463ed825b0ecd34d60cb81910ecd33e61138232966705141cd49d393a608d2238c41908e1160e0ce8582914b2e341988cf88b07026c2c145898a5e2292293c5270b112cae1a888f69653065c0c686f6964732cc2598cb6964332c458fcd09096a3412589c44108c52c461518294878b067c1e2446188c20fba4e9c2a313a50b0e6de82c293cf279c1e549d186aa2232171c04105c51c5638a89d104c2097c38947158e521bc412d871495db0bc402b4ae783460f2a058c10b0161007e00a801f014d261e007898691532ccc4548cb095cb0aac0b0475b8eba09743ad48a58a4e2292363c3870d8d0b0e29782c293b327645738ae50f852b9e1c38385120d2b961c087b894bb29744194abf8a5a14bc4504aaf8ef609743c846758cea384232fc52f0cbd14fe014853f035d2aa601e803b1841084e0cf819303321d72081c10304252a5e1cd83aa915304445f9401b8036005c00781c501f2015a3ccc8a90fc60a7c43547978f2e1e62544c409184129c63c7818d0fc110461ff841090ef04cc098887694bb1f4c14d88249497021404181888cb701c45254253870203d432d40d5842203540bb82528cb704cc32d46078c0e172a525c273025119960d481ad04a113d66f584d7053e199427a415792460a7c09881568823104421b446f805214fc50c439988de0e6249ec2190525117622e811a8cc302ec0c445e78cc2179c49e4257819a1972083c10704ad28fe287851b0985274e113823090cf274c460467584c2096c43345798af20472122c0ed0489173e29886750b9d0dd62488374910b0e1c442448f8052123a238c2e508e10b8e20782e2946f00a450c803d0a7d281e083825493ff389c2ca49eb9c2a1662059c40f0165279e0b7837e93c7064415086268c2b18542e249e1805a35b445d4287850e08c24edc0cb0c69276648787c50706242245bc14b052d1d4e2978197116d1d0e3a18753069e1ce232fc1970586197c25e49d3870e23124e7c52d03320e1c1e249cd870a358245bc8b71b6a0b0a4e4c4b51a39271e02582f6938311dc065820e9373032c459405b8052016a4dac3fb1b81268e0168d56933b00b471b498b865a39622d9c3b10b6526261fa8e1a92ff00b46d7496987e610924afc3f91ae1115e1f9845692b7066c6c049038822240a4a7c3f31a75076e1f981da92930ae44e9493d816a36e2330c1390cc1236e0cd8da68207040c46d4923853e3772490c1911aa124760c98da48b9f14c42e742f585ea27820f1c079087a078a48cc4011c3d24362008d4a848b124c122490388820ffc1f748ff88320bda477c04f0311236e0e2825491b30d54457405b9bc6016a08dc19702351a5e34b83ee8db706440cd81970dbd1b5e36b83830db50e6623683ee811f023c1cc832891ab18a42e6855691930cb419c88ce89ef00bc27b48b388ee0832195c43908760cac52c48358bee0db23e0c3731bf91cfe0668e028cbb00bc6ac42f593b60bd44e781b50a22147421084c30e7e1f0432e42f5836a0b2423c84210b5a27042e0895f05ea11a44f383f3087a27ac4eb80cd06e611d41ecc3d906d91f061b989d68e7f27ac25989da8bb317642ce41b588421cfc33688350f8200a41fb811310de03340da42e987ee0ba400389c8906b180c41a4651805e393a2c7c02f036d11e620384090cda108439f8479080e102433584b3079a0f5424486510aea21bc06685ea88f311e4210873e88f3101c20484790226163c3e045eb805e03822c7c60303a2273223cc4210e7e10242038479019a21ba23cc18302ea049c20384090cda1ef408a851d0842144426584b9076a0ee43dd83b7079a0f541dd88db0b1e17ac31284790cd600ac707892090df0ee41dd89d71b2628fa41ac1cd13991f061dc83bb1262364c49147bd87720eec5038d93138d11e61dc83bb08f11d56014803b1bc91d362018d4a8e7f0bd44ad873f03f626e239fc2f512b60edc1dd87c109aa0fdc3aa873f137e1ef416585931a621d32195c3b7077602241954755887610f43aa899c8f8318944ce47bd88ea26a23a4c3f313b1191e23a848885eb1d244dc82f509aa191c2a889a28f6300ec2a04647887a00b41fb86468f5b053c27683aa8c8f191c22b42f585ea1d562d6898a8e9311a417a45738672154a0e0c409007607021e0c3d509110d9e0cf8531058e15cc1e042f5933a0bd426a85110a3a26fc4d784c3096619741b989a885eb267426a8183076a05d44cb87490c06247c1b389b908060bd417e89af024a268c05f832f0dce151c1c1873685eb0ee41dd88b305e90d9e1dd83b91b262624301891f007600944d4807b05961cfc1f9843b1b52) (ReplayFast.packedGroup 6 0x35e20dec4f50a561a2a0a9c3fb0d1d033e21e83fb0fb2033c570809b0e2d033e067809b0e260644313852b0929033e016809d835e0fec2cc8d751af1002e01681af0b2a34f40f181ff050209fc21e83fb0b3a11dc0058591037e06f42068545019e032c3ec802d035e16646ba809d09de37ac316858102d636440c78712813b0fec22a400b805a06bc2cc8d750b2a34f40f181ff050209fc21e83fb0b3a158c096800b1166090411f8153013a116c347cae101361a4a22dc4ef1bd618b42c0816b1b22063c345409d8d56027435184ef1bd6066c2e1862682a7054c354809b0d1d054e22d8e0b09de054c33448999c1234f42ca8d98912700ac0aa80a08fe70fec6a68d988fdf0cf419347ab832e066c376445b887a116a3a3c0790a750bce1dc83bb05fe0bca3a0c4d50d9f0dcc700466787fa37bc5ae436f88ea0dba0a2c4031c41036e0a280da8bdb27fc0d9458d8156163226ec49f06f10bce20a82f2894700c46e042c39bd200bc0658d5e83470ec41d689068297052c274829282bf143c286866680cb057c1ce806482bf0ec41d6834d02be0b0c0d185ed0946137417f8163120d128e1d883ad06020c2c54a8a49150e378c2fc85d30c16150c1c489df096e074450d43218a1e0d120afc4a307660eb436783b111d60b0c03281a302be0b4419082ff09bb2a544a38a87142e26ca251c2c300ca057c1d983ad0d9e0ec4475830100660c86251837906f61454253817701fe0fbc190839a85870eb4460416386f60de40bf851b069101961d783b111ee01940b183a51209058e1d88065075e23dc44c83b1075e0e9c3a387f30542058c26e85c51241058e1d783b102d20564469406592120d3447b806507660b941d788f080cb0ecc1d7806507961434287837f02fe0d244784065874e0ecc1d7816902c605bc0b881a506fe019428d83a5069223d4465889311e61eac3f7874105420984161815892130ebc45f48f7875a0ebc48548c582f20e6a45ec98b1b31138627084e507dd22ae54682dc8f4f0ebc1d688bc83471e9c0af85ed1c3a0c0445586091c1e290c0d18a80915735042fb84591bc628f231dc4590c76383a2f8c5f11bc51e9e2f688ab0c2318447078a191c2a2a02308c7a70c2122ae4a08e0f0c1236d449c481b805a35922fac3b3075e020421f8318834711642eb8d371bc5057e2f688ab02be068a2efc089062b00d4053415f943225f418a85f5006a0fc42ca85990b2e17dc6ba8d310856109425983d314ae0224053815f08d6378c513431587660eb4196831506ae17bc2ef41a38bda22ac4f288ab0bda12cc2fa840107b60ecc1d883ad069a27bc0d188c1120e2ca447b41a3806a0ec4462830d121228fc072853702e2068c26180a7130e127c044881a92130ecc1d888fb16522422462c8b9118a14dc6c049ef915617b4259840107660ec41a689ef115e235c46788e5147e35c24f7c5ed07e20f7445585f512fa0f841968a1103ee288c27981ef13de266c21e89eb0c2d28462fe8089006a28441cf80a694230ec41d688c1120e0c0470949e592fa279422c8d410c66253a4f2c3af075a2504521830111820e7445f46398c1a18e24bec40307e22a6c2598e0f0c2218342cf8639142225340e68427081227922fac5f512fa17dc6f1897292fb0ec41d686091ca225da2fac3f11afa17d420188ad8b2a17dc6f18a8a8beb0ecc1d683330bea0d5a455c401145e25f42008403154e0ccc1d783ad059e22b41ce88aa945f10042018aa70bda296c0a7815f150e26cc51784f309ed296e01a840108062a9c2f683b3075e029c03a808914b610ec19683190bba18fc32181f7145d38566da85949c2703fc1bd45f58bea38462cf8d989c1f0ec41d68e509be300c46d94de388ea0ebc1d883689bbb36e46e3ce250c0136d623a83af076236d26e0c089004136f623a83af076236642ca8db58bee0da22f6c9bd0bda24646da45ed937a17b46dac95315422a3c50bc3b1075a044c1c58db90be317dc30445ed955a26f42f68e1d0be22a3a2f6c0330bda0f742018ab106660cb44c28a61011217f41d180a68be30c045278459151a36e22f6c5f10bda2ab22f8c5f11b6917b62f885ed12a518ee30685d68be326f46de85f10c1a18ea18ac3b3075e10ec18a463b87620eb45508113071517b66de85ed1a8217cc31d85ef0c8200cc22c8a4f0602285c55883f3084a00cc1808a1715620fcc724445987660ec422c4dbd875a0ecc1ab4db9875e0ec4066836a9b6f07ec4c24db583b2254a6d9c089014d36be01d806080ff34f403f81e5026a14ea6d3c4b908553696012805e883b0cf417e841c9b3f1e9c2ed446b89e60fe422a40b5816a11aa2e7c19f0b9d365615e84a10a45364e0488e4a883b015420e82f69b0f0ff46f84a1788060b52339c0b50ce5284e50b8a130311127613083668937127424d83ee88c3117c23044bd89220e1425e4d81893e130a6b8c49f0ccf0b94333817f06910dd6077838506e92ca6172830c8aaf09842ab49c5938a2132032c49f06fd018e032800100c50a961528dd0940f106c29145e983360b12235c46b1b6e17a4103467b8cf6030a2f4c5e90b55039629b83ca81bf039400180de8e5700ec39581ae92bf100c23147fb853a1fea27bc3fd09ed23fe015895e8daf079c6b845898a5a1622369c1951651091612f82448947)) (q (ReplayFast.packedGroup 6 0x8d2205c2a10f9d0fc641387ce87b32094419884f053a173a1cbc4fb09f2148a1b7c4410886148a19eca4b0cc10c7e3cc831f0fba0a8443d431f85361fea17bc81d0eea096c41940db816e036a170c84906aa1c42158c9c91a31078e080837c822f127c1be410796660eaa077c07b013d03766f68c1c81b70c7c1a340d1870a03bc2bc8374817b026c3e840b58956041a050c11913d1025e01d895c811f384431e408b88960e5c1944077889a364c047839705ce07b4149404381160cfc192400d801a025c0508043131a2ef45e08bbb08ea01da050cbbf12322b0a04bc043001a0fcc5e08bbd00ba2eea03bc373007a00b419983311b3216542ce8d410bee01dc2ae82e105ba0db44f4805f0816034408b80bd067501761b984070966017400382e11a8218cc2114043801a0ccc1988043012e0bf45da4097866600345dc4043976e2ed45dc802b9c660cf416a800f0022222417b400d86660cc40218011001a00ac04b82d50802319c63c8e3318e1025e04b8c7905fe318204bc30705fa319a015c00d0056025c18482fd15ea0ac4632409780561084199800d18c20c042608af880570cc419980430022003404b802b05aa028405a8e3318f6194c63b40b598d2194c63240a180561a4c6374097812e0b546318c751c6631b204bcc6305fa31d202ec475080e0fe41b984b306da34cc2fc400d801a0b2402180110666185c2ca859b0b2e17dc3248d31012e028406684750d52017416c836c814331d46978c7e812f0fe4164840700ba393463e405d87f211d44938b5c801b010c199833118f631cc6438c8101220dcc0068c39160624642ff8c8b07e234ec2038333066218cc69e8d4103c6150c05a82da808702841f1833101b60174636804318c60bf41b78d428087010c06d805d18fa044c640803d1bcd0176021848f00ba00f43548c8680bb0284198848f00ba1074021405d87ba0f8c63482fd05aa003c17b833d18dd003608980cd059a00ac01e837307b20f5417085db0aee157c00680dd012e0172247c043022603344ce43d982260334015803d06e60db4247860086df003c2d240db80860ccc63a80cd0fb1010e05083dd08720ccc0218af918ee31d463d89191c3a0c0416680cd07f211d463c80db18c1010e05083dd08720cc42ff8afb15ee2c0c57e82cd019a010c1fc847505aa350c1838af515fe036e1b9840707b1028619980db014231d42ff8afb014231f4198833318ea31b4194839d056231fc193c30706c9028606680db06660cc43ea86ab06de17fc18382fd16062bf457b8aff15ea11d4193840706e60cdc050836c86df2be46358c7718f624641808329064e31e46308393066e101c1b980a106dd1aae066802b06660cc43558c6b18ee31ec194811307260dbc30085770abe38fa3eac0cd01b60ccc16a80430faa1f6663b811313391f5606d82d500861aae3558331083a31cc3f78c68883b0cc43548d690076044c6058c6f083a3192355c0cd066200f4354803d18e6321c194832706e60e4c19b88ab06d5036e199833107c2100416982cf01b6008401b86ab18e631ec6458329064e38cc6408393066e31a464380cd06e638f2355c2d307c2036c010803706660cc43558c750c2e16546a082cf080231b463f83271c660cdc30d8c628d570b4c1f080db004200dc354c0cd059a00ac30b89a3146a165206dc2cf08020fc41ed802b0662036c6378c6d18e21a4e639865388ea12cc6c340db8032031c19483270726036c19b810105f2194c6408c87191631a420383731c75028605085f88ca7185c2ca85970bee34c41b78c7f18fa318c27ec4b31c8513061998c7718f20ac608982b0891f15dc2af80dd01360172158c3f3005628642ce848f0aea157404d8061000e0372050c5d305b5002e1588a2909fa194c54c84c1001606040c2817302f60af428f802d0d2627c403c86a90b3a158c050833314d21aac0eb83071426049c1b28ddf0ed91aae00581810a2605cc15e851f098627140ea89ca8d53194c6cc8a988d270ac40f68a288ca70ac434944fd83ee25d2260c14f098225d400582bb056228a41578a9f09fa2a641fc84ed005a06dc2cd864916ba29fa260c2b103ee28a2158c9ab153e00bc1fe81b70b3619241588a991baa29fa158c2b103f61302158c9ab153e13b41588a7e898326ac14c800b057605cc0bd87d512e901f66c286528017002c4fe8a7f030206140b9817b153e11d403e8a29045226ac50983fd005e03340db8e030b360444324893f1312076454942b188ea0ac203ec29914fe2a7c48a8049135608d41fe802f1aca09642cb807d1a6237b2158c3fd005e37bc245400b9bb207e454c81ed13e207dc4ba8d990b2a34f415582ad0532082448a804905620af403c84c11c120804005825904611a8e1ff84628d2707e4514468f877236ea345c481044d18b61ef84628c4f11d40668e0c85130a24113461f8cea1f122ddc0cd0ca20f4472a45838f8616ec3d745458a5604cc6df452d86220f0c30f839484a714b412944f589c624f222ec3550b05116e1fd88bc88ab0fdc0d8420b84162dfc67783311705082e6838b8b065e33da0dfc3db05f106f61f183dd086d054e29780ef08ba12f2067c0710251002e01681af0b3a165469e81e30502002c067820b048206ec2a286a9087a0fec01681af0b3235d40a981bd0136) (q (ReplayFast.packedGroup 6 0x9de4aa83fd123e24ec0178475019a09dc1b6837312620bcc2674277876a0edc30085f70aee19346b387ad16b9061e0c3817d092615bc13b8557077203842d587ba81c32a444df80cd06e600a408980e08adf061c0be84930ade0e1454889bf019a0dcc01480e181c219ac2b884cd0b0515be2ab83b5077215bc3db85ab822626fa2b7c2770aae0ed41dc83b707760e1c3da87a915221e7c4df80cd06220d3c01480e114c629f42b7802b060e35043a08a508aaf060c0ba81248927124c0be44cf89aa11e42598a3a8927124c01483fd036e166c32485570911124e1e884751352044c3aa89a9022600a44eb886f03a6277426a427784ea12bc13b830705e6133c53e8493137d133e1fe8029030605d409284cf1352044c3ba44cf899e044c31344cf8772265c1b9884484ef144428e84c2830f144428e82770986061a13bc17d030e133c2d583b504ee09d441c427787721744414827710fe0e0c3c245ab876a0ee405f872f0e5a1c3c1c182770dc9133e1da83bb116a2434317896e830f060c1da83b902ea04943cb417d932224ac2d584cf02fa061c0c18175142516ae01485ab0ab6354c5268a0e8b5700a42c189e90f790abe08c82ae8b5311d43a445578966155a2d1c4b30fb1160e0148dae8af31bb437483810de1159e42885ea89bf0dcc2848a8d1bf90abe0c3818302ea05f426f4297852e0aba2abc1d709a914261b985428a0f00b46c3450587fa3542281c1b10b3616643248d7509160f5c3214363916a0d8a26fca13128604444d744cf82260454495449d8076090a24cc02f1475124e0c183b502ea0eec08981250b0506d601d803d036910ae01e838b86e6044c066838b0c1235042fb8d548853089c111822901e5106620c801f0d6a0ab436e44198d1a1b3400f86b505560a8c35386c50d82026c295889a881b05c41e543e1813615121e6c05311dd048e0d0812302c10bd631485cd0aad0a9e05c802085130a9c2308e34850b029405180fe8503100401a82ff05a901f61fe807d13110006000800701c109be21583cd0851090e0138e28847b1064503423b805e37ca08ec197023908ae02482f50311081e0bd863c8407066c16341e181b20a220cfc19f0f55036e23680da80570bf401541ab80ca26820c9c06514e905a60328a6482cb019453d413f80ca29aa09dc02d0ec504de130865e826b0adc2d940fb82762b92078c25b0ea502d60cd85670ad6169c2e4864b0a060b1a00fc1350752007a02dc3870939007e09a83a50d8a1a9c0d681ab026a137c00f829b0d81007e05a86bb026e1b640c983ad02ca1ab415c81ad0352007c604827f00b6080c36286790b9605ac076823b181e1ad4139869a80b706b40d4801f18120594140827f0d5a1b640c983ad0572016c103822b0b5616a40b582430a11016e09f86ac803f059435681e10db2064c0ff826f0d8a03ec33c85cb035a1ab40dd8193075a0ae40b580ed01e208f462a801f03f62d940eb81d5005a317c57983f71432016c2ca81690cfe14ea00fc1ab003d09be35681ff04020eb415c827f045608fa0c9c19f03261a82115c5310d8902d605a86d881f706b40d5813509be03ec35f81310d4903ee0d681ab026a137c11580fb048f0d5433b422b8d7a04c4350416986aa14c4337809b0d4d03ee07d81310d0903ee0d681ab026a137c34440b58d8a0f840d681a9016a363407d826f13b1059636c81370d8a1a9c356829b026219e42e185a70b720a142828205027f02ac3464137835a06ac09a84df0d8104d636e822b0d8a04d40cd81970d0609cc3434135835a06ac09a84cf09ae0a443604135845604d413986b4826b08ac09a81690d7504d6362852b0456096416381350b8e075c0ea81370d061a1c13a87dd0d2104de35680ab058e172c15c869b01da05ac4a483ad07621b4436c86d507d61b2209ac5c70b621b1411581d504b21ab40d681ab02ca04bc147813f0a0e1b04340829d026a04dc0b486bb048e08041f38ae282d309a435a413f835a06ac097828f02d2059c2e185a70d8a14ac11581d703aa1ab415c8207040a18ac20684930daa1264248813f0cd209fc5798dc90b4615e2334c6b907c21b0a09fc29d027e09a435c4579805206ba249c1ad035202d42e185a702ce1ab410382b90a5605a4315840d035604bc14786bb0d82124c120829d15e6317c1f6c029147508ae35a81ad04550fae1ad8b2887cf00a4395413f8d6204fc150869e87c306b40d487fa803f007c0fe40fb835a06a405a83ed07c20fac1f380fb0af21a5a11fc281047e090433446b18d661adc14e86b08ff709c42bc413f835a06ac154813e8b7b09142de89228fdf06b40d582a709bd1f762d88dd904891f6620483f7084d1256295849505810a5e0f6829688fb355c581847d167d0a7e14f88368b7705542dd47d58db60afa1e2c5310789131629a84c48b6b16d42cb4593886a1322269c2b3026638b2268c4d309a2164a25dc49304ba12ea3e8c51b06fd1e661a785e68a5b0d3c09c852c8d5734fc72143c591aa0f122a2c2a10a891aa61a583608d2706840b08177024d198632680031069194e6e689228c7b05f429145798942094209fc13f051d157e016807b1b55102e1fd843b1bb606da1f8c40b07e1130601484ab87f6353a24bc5150a16131a247c19d0185110624b891c883b03f41bd4287850e) (ReplayFast.packedGroup 6 0xa5638887d3109e20940c7829488c308f423042e18a2a146c28f85aa851b0b84420421181220a340f5412389ce0842052c0a502451386270839a890f13a400b8019090d136e25b84b91721124e26d84fe890b1c7c39e82a10df1029605280a301ee36221cfc6db1b450a5604d8526820b0e7c31240db81b6182205cc1050171097e2428644817302e4576417f8eb61f5c3ae825f0fc9024e0bf80928523222c3d188e082ef1b5c249829080af1b5c1488217052a00840bb817900ad078e0f1822685e70bcc05340f18f2a216443e80f111611a861998acc8d3f07a45884135815604d234dccab096632b22dacb0702262f22133c2670b6a06da246c7470b2906260c4823d0959013600b814d0099121e0a6800087a312341e884868ae315c45ba463d85a200822adc55b0c1a0e3a2e0c63d0b811a5e195822707be2c4a34ac2c7157e243a348c823053a212a275c29d10f113a627582f8829713a40f6814a8d1f21cc446829d11cd1a36438829d11c51a2e0168d588bcf225c403889f0bce21b2344c3fd1a3d1a1e6a085528c4f189c5bc468596a60cbc5eb46038ee620f441f83830c0513ae275823c8d071e2c1c087928c9705dc325465781ae195a20fc41f09b51a06424877507062112191c44b06450ca622583288cff1e9446b838511c9112e224844a86a7237c39c8353119d19e63888351108519d61ed89f689ef3404684867509ee2fca2dcc5b90b550a2e145850b9482089a261c5150a16130a33acbf31706055466a467391d2223c15087ec8ce31fac47382a1111918b61f4862c84230844148464b82de0582271c3f31af1134e0c884d2897714bc25d415384c2054a236c4e30c950e5e23683968cdf0c2410e406980de01a42ddc4190041157e165855e89a70ebc26942b7805e16ea129c2b704a5054e1c281528933102424c466d99622dc41978ca88243050c09041e18462078411a466b914a3472334c78d0efa1e3c3b487990f1119963fe8821105e20c43cc882c8cbf1b2c36386948243007c09082948caf03640c3464b84320a42147c143051d0a4e66e8b19146e333a090c1e902420a4a14fc29f104118fe07f837c8c7b22143c245ab8b560622317c5a70ce50b0629782c08c5727ac0db440b8596102a049c177012603e20fac295028607d41484627865e334a30fc23311f2089a08ec0ed0239182600b82fa820304041bd441f894e107a21fc43f01020ce469585728c0720fc1b3882a8bd7127c08445c18f1e1fd445143b7934a0edc3bc8786876f0edc42d4579822a046456045778af215da1bbc377031116e628f818106fd16ce24d84c289d313a445b45ad971212d45c645ab8d1e129c1f7441f85d6107a0ccc1990dc513c62788ad5022a2d0a158c81f056115e63bb8ab3022a2aea2bbc777156d15c65b884b316e50ede1db825f10a515be25484a507dd02c605885788897112c0c4455186aa1d0a2a3c1330269133e267854719c212dc66e4547896a12e466f452383420582267cc99192e12cc64a44c5899e1454262451d95b22e5c0898c1c8a230b241658ccc89e304640888bfe89cb2c143328c9489ab2bac0888bac899f14d427f44bf82ba056c0c34493842e008210ec4031c39048610e83ee823f048408f8186890303dc6bb447989e206ba234c675155e187a22bc3fb07fa301a077c02d01dd111623a8df683eb07d411143cd828e050c01043bb9a6209ba1dcc3ff1c410ede12d826110b90bd617a89ce876b2c7405f8cd8872f0c6c27288c5069501460d280fd024d0136028804d030d05060bc81411a5211b41a4436f84f204a2081c2690205000600083cc847b000411e433d80020cf21b1c00106dd0d3e00083968657000434542f38002292a157c0011b2909de00084be83eb000424041b5800219c20c4c0010a45061e00081888307126c263417d870e2272000c0010a220ee428e83b70776180c2a8817d088a246426a84c3030629f451c8a5314da299c25983730cad060e0c1818703f605f20c3c00102fa24643018a4507760edc2228a590672135455185110a3a130c1da89790926233446884b506ce221a0bec5510002180c48c84d502fa061c53e8a3914ee299c02ec3f500b9061e0be818380022464288851d0986135430183b50776373c2598a510a8e0dcc548417d8002246426a84790aa2180c1db83bb154629145418a9d14da0b2423a88c914b216b42e0832313e625e421c87490c7e115a0bac40f0b21038625c84988003000413b8942800314740be82590a22131c0c1817502560ed41dc83bb000204643cb879f030e03844df87b70f520ba41a784d5060e29f20c3c3fd1bce001c0da803d1c0613541798996800305f4014825915460ff40db859d0aea0abc4d780011bcd05f60be81870aa229b44a18029076e0eec26781f512f202fc1958a5908d20c9454e8075013e381c6cc432b817e133c1dd873315460ce41fe87b10cd907d62a88a6d128600a42e0854714b22a8c54182cb135e0ff423a80cd03ea2a741958363148a0bcc0db84d50b2a11e42c8436386c6154416b855783ae0c320fac3fd059600a40fa44cf8052151c5518a8307fa0b3423a849312f2170452c832d135e2a7406681f583ea27cc21f80811aca16541f385910a760b643364493876e0eec199832f153a111452c4363876a0eec1b14187830e))))) (q (q (q (ReplayFast.packedGroup 6 0x9640e58065073a0fac119820903c6089c28680c70796062c18f839f0a3a03d4129811711ba239c6d080bb111d045e361835110c223f443a85bd0fe103d63ac81170e4d02a605482c50e4d02a62e385c50c0a193c05488dd1b8a1cf2054c6c306ea1b02032c4030c5a0b5c33a8b13069a0514228839d0466082411380c700320bec1a380a9063e03d4369851d026a094c03288a7017702ec31384b307ea201442b8b7719a206ec2af406580ca0acc3ea85c70b9616c42c382070fb621dc0ac8dd302d5081e2e385b10c0a0dd41228862826b1b4c2a381170e521c6437b85bd0e25045e6d08da309ae1c6a07ac0f5040e045a07ac6e90dc21bcc37186eb0dbe03d426940bb90a61f7c44885bd10d10106139804080af004c67c404180820754083841903e20b442018463088607e40e580bb02ee0bb402b40bb863e04d40d382fd020101062018107018607c40fc81fb008209d405d42078db6063c3ae414b8de61b8c15086de8177118c6a382091b5a04bc3168123057619d412c81d7039607542568d230c3e069c05d86ad01ae03ec1098113019a2cc206bcd01019a081a05dcb9d17ea052c6ac404184ea07e4119810703ae072c0ea82690c5a19d406183bd03f2100c11384ad003a006406b80d9063e069c17e835b0792187c05d822b0016264c512892d144201041c541a797b2335458a8113034d084e0a5820702261ac459a420797061adc682414b97e62fdc2598bf4826b08cc3168269044d03ee3c886db01f5045e07d87bf02721e02083c3a5018503ee3dc877b0ed604d437740c3818603ec0fc81f11076100c1d4823305aa118c316801308863744113826d0a72084a07dc0c31076030c2d5827501f607e411981f10a7205144af83ab0c5a110c1098b33085103ee13a81fb03f2030c1b284ed09ee096413985c10ba2219a061c1f103f207ec20180c3028a03ec103814b1626118c22181071ba2058432583a3068e045c0b8825904f2180c12c88490ba21992083c0c305a2052c10380fb095e07c40fc840308c6110c31681450bb2041c1d580f3053e08945ec8c5b047633620a5c0fb018605140fc81fb08060c1c17e83611626130c0a5834a840f09d407dc0c3028a07e40fd840312be2c4c221814b0d520d1c0b880fa829705e40b08a9681f7030c0eb895f088618b42018b13028a07c40fc81fb04b203ec168814b02c237441d186a9068e213455f86c70a4e174441b882b0e1a2084417882d033a135c296414b8a720eac10386c90296092614f86c7109903ee06181d712be110c3168403162614e40a281f103f207ec12c823304f6081c0a78161054a1aa435f8347042603ec11383a30342031c0e586bd04921b1c66b8d5918350926347856909d62282109c2bd04920d8a103c3ab04260e6c124820684f708cc4af84430c5a100c589814500160d8c1248213029e058415286a90d2e2fcc6848d05018e0fd432e4213820e1542061c1d708be106420184fb0b66030a0d3cb1519b21aec60d40c383e207e40fd80c3034e0a341094253876a2dea109c1d703aa213436382131afe230c2918a5c842709ec6b18252834f07540eb80c3061a072c22f81f903f6096413482730466069c238825313b20ea41498dcb04260cac34a88a0865718842e342938bce1822129c4ed13b213da0d3c4fb08be106420181a7083e060435241a788360d3c4ec800a81871a4417e8361069a075c0e581d503e207e40fd8419080609641348273046608240d3851b073211b41bc83a913b2172412988110186181c149425386a6094c061c0ab0185094e1e28804834f082417e834d09f213ec22f8419080609642dc82d107520e8423081a713b2002c19583bf018e02a402182530a2230745bb8b1907ce30fa2a3c6fd0e2e1d442a3874e8bb3106408385d902e11b2608386688d8f335466b84b319b11aa635483648bb302dc1cc83468ae717642b946c58d820e14361c75706a223ea360c74b06a223b21cfc7c70f021e4426b839e809b00640dc8049073a0f2402646bf805e00b45aa46bd8d7a038c6a98e2e8d7b2fdc3338bf08cf319e4420466988320bf433483608d770ff43aa46a985fa1aa235cc84d107a0e143b9469992220d543ac447f816e0d22182c04b060a1a6207dc2ab01f5106e20d847e8d6f0fdc32846b5817e27820a9c71f0e76054c39a46b3986a39145a245ab9a4a22ba20fc41f0b55187e1e3836308c5154621483aa81d703ac6b1874486a70f14393417186a6154430f416182f205c40b046b189662cda356c8a70ff20a8448946a79106231c15087e68d230d3412c83f18d22212214fc3f1053e1f3a334c0b7069518863e187dd10c9187e59587428c130d9c4e8871e8bcf0d541b387268b9322341e288de8ad317442f383870cd103ee07d861e854f16242948912816f02dc1534461803e0aec236846100ad123e1cc835e877f195c195425384a615fc061c21301860f141df86210c4616c42b5848f01361f943eb82450eb9030e10985690186026c30487e08ad315a42b585b10b921a5442a88a3048a1e3a129c607078a1c4c39487210e46094c37b46078e4a181c37d46a585c20df2348c5d110650f9e03c83e68c8b104c1a7441f8a2e107a304c3670fed181e1b3829b0e391636303837489d3143427445278d2220c2274c5150a3616aa15cc2b90b19) (ReplayFast.packedGroup 6 0x10240fd8c07065724a44b4430383ae2f4a17dc04100b204a45e9811903f208d43b84097805206cc2ce855d012e01045e942eb8a6e0d92170c0bf0a810b5e1988be881f71a84559404787fe104421b86450ce901162df89c3008a011c25f40a98eda0edc71180fa803b007428a851b089e02a211ccc9518aa303c64984df191d08b65188077009208b450f82390f9904e609c8dc2845f08bc42642b1805a22ea153c3cd1185093e28d85150a1a003c009824e84a7094c2624297812a077c0fe428589d20de213dc3fb0ea90326013866680ef0a14606807718f60324645827b160600ec14b8b6b054b02fc23742978192322c1428c0d081209ec58181fb143232342cb8d3112d10a561fb8409133e286213dc27b005e2f02149c04b060201ca13dc1d518ae0a1460680c91916102451d84b9190d03be07785630b3a37a2064cbc1005e0a1460681d703b2315c5818111010325842c14077819231a40158c730526165469e807716d600d40f78c391ae609f4040827b191a10ec17e8d4b0bba280c1b2835f066e0d0418c8393074e0e941e483c71ab60bcc1bb848681930a4c2ca8d41019101de13d8c8d052616542ee8d4100ee2c0c184854d18e600ac63480c9850a30346438509190101de14a827b191a0a4c2ca85dd0a9a31cc06480771871032650082930b2a177414a802d0b3a158c13d8c8d07f61534639802b18d22f042d08285181a02cc164803b001a34f41a68e091c1627843a381ff04020a5c098818f01920cea13dc2930b2a0a14606866f160600ec01481f1187207ec5b5829506be0cdc5e0829718d200ac63982cb04f61d1a14bc2850d0e303214ac2fd060e31a41478c8a85270a4c5b5802d035d0a4e22a8d9719150a160e78c8b0396315c0e68b031432165c6988284851f0fdc30e8a1885170fdc30e858e85130fdc01e8220850b073c64583f71b4e321a141c5631add09ee0668c8084db0fcc2128d9d1af109ae2d583651965095600f82850c95094e00f8535085a10c4249425187f618aa11fc2cd0b51057e11f815e849f0abc2f541c5838a1072124c197070a1244130881882bf0d6c172815f081a0d2211fc35b05ca143c28d89e683cb10f40f2423d84620a5a115c6531241089620a83030b4908860148de48427084c5448ce68437100416a41bf837e0b52109c407081e30c2108cab5001a2c02103c50f0a2e13fa0e4c23d05f106a671c8d5c80ab06a402a8020838b0a0c4e384a71b05067e0db8e5d0d11062e0cf818a8377067c0dd81950e4906ee0cf818b0f1d06660ca82b8803b007431f418b833a06620bfc6db0eb905e60fc801882ef01bc426416f8ba21a32032c06519a905b65ef8ba9158e2d4c1fb86b48033010400c40078aba001c03040198b2600620a5c4b90812051e1fb8db1084d03d627980f4809b013458f408d811a0a2a0a1c33309c5015e2538056826b11341084123877a0a9a090c4e70d3d047615a823e81eb0fe428140e58fde0a2206bc25b0239030e12c82b0817b10bc1f740bb805a11e2052c9d10e4d024e08a8119159901b602c80678372077200cc041046a010400c806700320e9c201801903f605840f8809308c6388458984431ba21aa41a3817101ae32441ec852680cf10640fd81a1014a363c6eb806d00ce0082054c50d05c1024e1d4801880df2c84591804d896e12e468640198032030c02681fb00de035c424828d012621041e28b71017a1c32049c849109a0e1c3ba406f8032030c067404d8032030c11a401b8ade071a00cc041046a0e9420c8019003607c40fd804d00de07342018309028a257c1808b1301260d1412a850d079605b46d680ba809b0e940208235003607c4026884d099e257c6a3829e809b006400d804103ba071422883a501ca08d415e8419049a257c1b180d7009a0a7c64a8d630151013610d8d270c79006e0ec83a50032010411a81cf00360944127850d02de0c1c1e5401b8d46111c20c804d043636b40bc814705a20bfc00d8020809b0ee420c862d12060a7c18382ff034e0d1433c4019808208d407283a50eda00640ec81f1009a03d44268069099e0a3c14f404d8c5a088c11081431b5a257a00cc041046a18b433a812103ba07c43a281c9061a00644af82231a8e0132090c041046a18b433a84330d46110c22381cf022e351c14f84e5181e326435d8b04822f088c0908220820f1a6c65440fb8e2a026c0bf40f59c620a7c267884c81cb01c4020812881af213441982610ee9015e17583788083030c1d38057008220ea02bc04108060b5470e80c303f20e94231862d0886035c1358d7f00ad035e0618041074a0e7422886a7118e1e6c36988831b4222fa068c7c70eca0a843c840578d3e015a05dc6790491010608380410186213c42087d3073a211c38883e1106502a642682950d71019606b8bf2808309cc020834d020e051406181f103f207ec20c840308a2096458984630886019407981231b5a351c36b812f02da05e410480e507960d1c0ea81d70a4a143418682d105ae05dc31f803701a202a405d867f163202fc5bb40bb86a203ec47e889511e21b4c6d040a981a202ec37386d3015102ee37786d301750346068867106a223f43f882a1112903460a586d3090a02ee36186c10a7e0342032c27504d2041c0eb8041069a0754186862d028a030c0fc81fb08a2)) (q (ReplayFast.packedGroup 6 0xccc255406783ae04941fd80670152255c2c789830016034c4b840a9824a02a44c78a1f0016014c505412583ae049450e8067130202a60ec818102e604ac28982bd0a3e131c054412583ae017c289851f03f2007c4af84c70379019e2008d4b00bf05cc02f830b030204940c6800b0a3e0bfc1bf843513b1017e024806714be06bc2cb8d3100be10241fb84248283090c005405f80be019c0248aa51362251413d81130015019e0a080490a420614180800b069207541818a09029629ba02fc1fb02f2017c13680491302019c4bd84090655019e02f826d0092002c0eb8965023209ea02fc26d009200ec012817900ce075c15280bf00be13342cb83051b322a92182c049007611ba152c14100ce075c0248a6f0d16002c2598a7880cf09b40a08179009200ec0c68521030a019c17f8349001605c45398a0907f60a92033c26d00b2019a136c14104da24d44b68141061629bc005804903aa282425c868a84db012415d830505fe0c044a28917081205e44a5833307e610941368637124a35d417381db12650c160c2852102820d24181c171031b0bec0a0c17905fa0c1c184800b009206345528945028226c20c6ca5f009210242a48a3b0b2a16746a0855d031a0e142a1892f093a26520c6ca5f0092102451d84b307ee1d544a8417f831a1b4c0bf42fb8a2605cc1e542f989661a2a033c067009101ee198807a85b70cc46bd427f8226009c13f425f87ea12c412f83ce80f710ec03d86430aca224a0d4c0cd03510b666788d0f06622e12166c68517b105d6164817485970ab40fe401f8596011c00f845f07fe075c24d8de08597087428f8181074a0df44fc800b0f2e01046fc422f896a08ba153c6490ca90a4e110825306660b2c149833304a60b3402982a6859b340c0158ce4859734340158cec854f34140158ce685272fd40158be484a7094c198804f04430fec5ac8b891722185c0698b86809f094c196804f1a0a094c196804f1a1a0fec5fa82251a05001e01786171c06001c2ce404f87f60884027807f1a2a0a4c5a481130e7d0a4e5558309008a018c68a810b0e7d013e1298221009e014c30b85991aea10ec23581f719b5029e08980de80a70fec112404f93620a4c17e8d4b07be2fe41538ad3009e0dc46b18a1508ea16542cd85f70c9237f41b68655177e031c5ef82270546088a027c2fd1a960f6c4d8803505f2005c0278053097e029a153c2fd1a960f6c07e821e85270fec110825308760b2c5f2829315a62fe423a8373054e16542cd85910c92103c5d081d1179e12dc24442a788ea07dc5ef8d9b0cc21952149c22117ca094c014803d17f211d41b982790b2a366a110cbfd1a3634441298221062611d4066802f0596185c2058595080a17dc29d836d006e0dc416c8ce705fa0be213fc0cb08ee162a13ccd410bee0b741888368838b033449b8dd481fb0c24022841d038a0c1407e83430d51094e5f583fb19e633d467e822581a6185a110cdc71ab9034e2cd86490b3a00bc23a80d30c8d04e626c813883eb007c15341bb859a27b20c5c033052503660dd83bd0315023606c808c823b09fc08e41d3857607d20dac275055a094a0b3c16708b9066613c84c8831f13cc5ff40bd886602f20c6c18d031e06443714141822609ea09ec1f904690416446852b11cd01fe03f81d700fe076456b806305fe2f9c01e8c0117a6046408284570441041619d807f00c60bfc5f381d915ae00f41838bf7017e14fa031c063021601fc0ec8ad7180204a40e982fb174a115c3aa4063820a01fc0ec8ad7121a2d6c09e840105aa003c0a0803d00762f9c5d2841505f2074c21b837117a612bc60081190ab6018a0a0c07f03b22b5c4868b5b0a7e04f605f836517ed04166008105180e01fc4868b5b1b3216546a0840105aa004400781d915ae05045f7813d00fe076456b833317ee08941ce8be717f60c9401e8373066e0b720a0c105180e01fc4868b5b03b22b5c198813d8f2a0464181410580fe076456b82fb180101fe4dd807f15ae06645ad8105008a26ec03f8ad703322d6c082814106ca0d7c07e8be71802107445c837317f503f620c8033009606fc149834301fa069469c813d05e505065fb819916b604143a68c0702822fbc19688ae828306645ad810500fe2b5c6a583dd0bfa0e8c6f8410583322d6c602807f15ae0fdc4dd830106122f9c5fb8c01083205e4603834117de177c0a081ef176204140ae81b509460e9c6008be702022fec1b9874b06aa241a082c3f706822fbc6bc864105b60cdc082817086830ce419681db05b619020ccc19917ee01fc56b8019180e0ccc4578c0500fe2b5c00c8c07060225fc5f3419980fe2b5c3378309180e36642ca8d410bba0d045f3835f066e154c0cc407f980a30041fb8a1900fe165c6988da703962f4a19dc1fb16b503de0448419006237c402280f7097d0b6e20385d31a6217bc16d842307020d5a152c119044100660fc80190439070e1fb83331a8a1fca0ccc1cd1749025e70885e280ff2e94152834d0676025c5ad82fd00561d345f78c07059610ec5ad8409007600a42a485950b42070c2ce855d07ee17b44de805f0eaa03b40cc81ef00fe2ec204bc33b005215242ca85dd054a025c603834185fa00ac2a68bee86770a3c5f34097974a0fdc04b8c00854b2fdc5d2803b06760a945ad433b974a) (ReplayFast.packedGroup 6 0x331465f8113019a159c001402d995a00ac6524003808e000c5e881f9179a064c03f4003808e000c5a881a900fd000e5e78003179200b45628a19028a16542ee805d00fd011e0018bc91b2e0c1c5a881cf179601fc5e68b9508ea0ff46be85951a8217740238bd10a9a2f1c01585091789011e02384af0a0d007e0fc801e828b000c5e4830705fa2f3c1478bc48007068c19b814516a206ac0018bc705022f14486830b158a00f45e68035069a2f2c03f837308ea0b742eb8d370f820da41b68bb30726031c0d685fd089211fa0d1c14516a2000c5e38089064a0e8c2ef4003800606ac0a28b51121a246417f8bcd17962b145e2803d06720dcc16e85d50bc21fa40d14003835605145a880351232086c5e58ac5179a0bfc5e2807f007a0ce41b9847505ba09e42eb85951a6e0db40018d6483572f3c0a28b51035601fa0a2c145158a00645e8833303922f3c1f98d990fe6165c1e985ae839305140ec8ac4828b05140be8bd0828b07445e780bf039e2e5401d8da50ab215840e4814503f205e400f41c9817e2f1c19782b10391074605f808f17a205e439841c983e22e9a016cbcf00fe00b418485490b2a177402ec54d178e01745e641a383de2e9a02ec05d08421324259802b11620c245628bc509660fd40d18bca80bb0cc41998bc7179200ac5e5805d178906ae21081a9979a07dc0c9c2350325068e35586ce83272f3c2648e0482fb02fc1fd8d7d0a821674002828282a3054404b400787ea001a0b5c4b3005e185c51d859b07aa192404c41698a2a127c0e44165822203346618c3b091a366209fcd6303c5047608982c281ef166c1eb8d6a81d72204341838302f9002600482b8814f002408e4097801205aa013c0090a9d002e3188009814e002c4b980a7001625646ee80088017025c6cb8009075e002c07589b3152a2a1c0138113035103ae30880088017025c6cb800901ee2a1c54089390c760c242ff8a3d01d60f6c005821e81ef025c6cb80091bc617e42fb860b0c9a03dc18480450216059409f8d69136505966b489ac827f0ec41d684b3071903de0048475012e365c4a38099128103ae6f880f7074e0cfc1ae40a7814e025e0048097032605a409f80530355029e0f98009014e29546f186010b3e185c4cd40a781d6029c004802b044a07441ce835d063a068c1ae839709ba10740b28ddd135a197c11e82d31c25059626e8a3d02ca27541528a870802105c21b42a58c762a020e8c3af0762240401581d1075e00ac3d3841d0f421bac1d3809b0ec107466de8a3d02ca269c54089d50226045449c81d1141908962ed85d70b3e34dc6f18617134d07ce15280ea82cb0ecc1d882e281d7025c54d8097001203ac4a685ff08022a9c456861881d7025c5458097142e26da053c00905fa0c1c18480eb07660ec40b285d703e6029c52441f387620eb42598459071217c451e416587620eb469b860d1bc60e242598a8681d7290c54a89411b3e1162053c2dd007a251a04bc17903f600240fc84031c3a0b54011809707fa029c0758a2b044a289a053c81b0b2a16742fb85751bc6269c540893902aa029a04bc95912ee25cc6b2806387fa034a004c009156236dc0318a6102ca00ac527807f012e254c1d68a8f08562a82031c00915620ebc03f8a8f1b720adc2fd8a330bc207cc031409780122ac4337816480c717d44fa400980c600a41fd8097130a36a40b28d97155a0ecc1d783b11a8217742fb8e47149e00ac530843b063200241b58a8e812f018c1d983b1012e293c01e8d990b2a350416e409782ca0ecc015809714c1018e0318952854b0ecc04bc097062d018e0b2830900c600bc1fd81b70b2a17dc6dc8a8e850b08d414f407b964e2cfc59e8acf157201ec58b427784a6342a136c19b0cf5067e1fd867d036503f62a4819e8017002c07e411f8016047a07bc00b01ed01160058044808f002c023423d80160a120e4c00b039108be00584be8313002c0c4422d80160ca20e1c00b0cad0696005844a831b002c1914001801600020c3c00b0679061600583628303002c13b417b8016061a0b9c01313a5024e04988a882db0e9c1b04141834a01aa033c1790e99012e025806717bd04ae2ca84c11a820d442a9408f811e070a025c04b158e00a45ee807f0966050451d8b9707aa072c03e8bc2809700cc5ee812b00960c040c581bf02160dc403f84b304de18e41c7412b81d62f845ea894f080e0b240758be10c6604ac5d4874917b601fa095c0eb17c225fc0f78b52824f38044f483851c8503ae033801903e207ec0bc80eb17b205b416685ab074a0512075cbdf158e28642ca8d4106be0cdc7238bd5008203ac0ee406783b22b1c0e78b97007601fc5ee8a4703ae2f0a02fc01f02890126005803505e5002e033812b009206e40ee812b00ce017c0c082bb0a2605cc15e851f09960df400581270f2e0bec1d285ff1c2e0f7c11381850256019c28c82bb02f608c411e829f045a28b41178a04830b04ac0338dfb0256017c0c081730a3e0e9c1be800b024e1e5a0a5c4b500fd05060148d58825704ac0a081d512a105060338aab143216742ae80490076050403f412b8296019c0c281d5128a00a40d9814b00ce26c4095800a830b07540248409030a002c25983ec830b012448d84990966002a0a5c06707ee259a095c0d3150904961fe82248153))) (q (q (ReplayFast.packedGroup 6 0x336a0b3c113009505666cd81590b360f5c153416596aa2e1430b8b8300c62e0209ec179027a20ea098c3a70b55009e1fe802681ab0ff406a40978262025a0acc4f304a104f6020813c82ab12846ef414d8582171c32c84ba828b1dd434987d282830fdc1e083ec825f306c5af8c2d173a30a447f8c2e80c329c4030412b9a6a1e4a08fc577002a0ccc27841118af21352077c0ab040609b407785c2810300a40404005800a027a005c57d0c0a196408889cd007a14ac15984bd06ea092424883f51a76101c24186331a6235042c884d10c36119c005411783aa155a088c1970b1a205a07fc133013605646df85810a02184c1ca406b88320aac0d08d8f00d503be2d382970409039620484071845036e68e81d901aa07546658d1700fe033401140d587f63582064c221171d030e49086150cc502de29481671a5902b61f180da814b207c0618008803b19a41b2401380260072043c0d50952129407240738226000a018c34d006216ac0b8830100e201cc00487a51b960984052829080e7058c3cf4067994212cc652405186422b9a027c3e3034a1382018c593115d007e6f8801f06b202140418087130e24640338073006207540e68cb31956331c6508c3d1826013c21f40319232261c0188301037e062c05b805104d5007e00f80c906b2261c0418085015a01ce0188072815b075421080ad0005032606483010e9a02dc0048ccb01c705ac00140c9803e07540338ca307ee073460a8045000632d42b9858e816f0d640c58083010a047a00fc421003e0c040d183590316020c042811f00a206640228ca7020e372a039c309008a047c039401f83aa007c64d40ad815a132470c8176815b10ec017832d0955024e0fb803880fb066c0ca879080db0284162402181fe008405b82f10fa20d2a01cc1d503b200e202fc6c311c901561dd8640807308d426784c91099009e2228616804b01f41ea81468047045470140078226001a00ac8a9012616d2004c009161600e470e800916160c0464f80151982007e1458002802b15ec004c009002a3304486801f198600240f78c3b087a005466083fb00520c1c17f81cf1962327c55481b30a8204ac608401f83f600260118179004607e400a8cc10012017c00f4009802a0024660402396e200546608cc3001205f4658401f96e232c405f8ca90cda03bc0014015803e005417e828f193d007e0128cc31962108402c8015061a008c6088029011e28645b8859d0b3200d42ba8d7503b632a404485df00aa053c06380e3000500560128cc300720054658808f1a962dc200ac8af004a330c21080590072352c5b883311952331400a801e804b00e41fb81791a962dc400181f9192a055412b8cb880471084036401f998a000c0648cb8802b3304585802b193e00f41648451004a13cc64a81ed000632e40b28288801f02b4013400980120c9c29b83070802075c16a801503060fa400f81cf001d007e183840105aa0054247400f860e0024216835f00120c9c29b830708020b5400781d7098e05a470e8129049e125c157801503060fa41d3801300220d341e4839d003e0d2c0bd830f1b1604bc0a681e103a60a6438888410fa6056404d85850bca0cd200fc30708020c9c16a80150012075c29b818307d20e941d38e1d0252003c2638169092e0abc00f833f089e07b40f48173022e0a7c17b823880130c1c1b280090046075c1838401037a0b54008828703d500260eb8307080210dc011801f1b2e07f416582d5002a00440a083a708260f940de834d05460a6416a80130011039e3d2809b0ec9002611889d30412071c0738009022220543e5822b10050446159817f0e6202ac05085e912b6172c04b87e70262026c43940a18a5e14ac489400982fe201443e87310fc621ac04d81310011008e38881d7060e100470e8d9705aa00441b283a7002a05043e98841013615dc3ba401f83ae0c1c00f8111060e1004001818100fe0b540a28023002638744af81bd06ca12bc6ef84a102e6088c6f981af176a2ef4561859d0aba02820c0c30708020b5400a8145001e10546ff843707de127c1758184822306b4088830708020b540a280131c3a257c0c081bd095e0dbc1b28ddf094205cc1118771035608ec0168115168906ae578811515f90446183801f0222100418381f105aa00540a289030046003c4af81810cea06f422181f906ca12bc6f98235074e377c29b84a102d2074c08b828518b231740d58c5482230c1c20082d5002a00440d68181005a07e41b28111046a05043ba41ad860e007a0a2c307028a18b2030c02f0a7a01820d5c02f0a7a02820d4c3330441068e70e83db043d064e60f8b1d052a3382069c05d0d8a19fa02ec7a50f5e0d443774047854219da022c5ff07b60c24023802d07f207640018039008a087c0c5805106c9011e0ec866f000632f4663802d07ea17fc30b80d30071011601781b70b2e034c6988c9d09fa32ea016c003005a0c1c18482fd19922c3c6628ca5007a090c2aa8d410d9e32fa016c003008e33241fb805d1996064c5878cbf019a00b45ba80450216380a016c5ff007236642ca8d410bba068c2a6802c834714240e68c168327331402c8003022604a43cd4145874a0d9202ec04719920fdc001821d0e9a2c3c5ba8cbf0252132466280cd022619443ce81f9099d011e0018919161e) (ReplayFast.packedGroup 6 0xaac26481290006006c2344003804604a400a84c904120064001800902261bbc0348181017e01bc01684b300c632ea00dc1f7009e002c0b982ab055a0a8c00a8229004607741268215027e092c11b812902fe132406a81b10b3616dc32481b90532082416782d1003601341ce805d069a0d6c1e38043031a00fc023806900b6098a023c119022a00ba01fc023025213240ca866b008e12d401f405d815a0c32027c173002a08a426482ad0a72008c0ee82ab0496093416782d1003601341d58149009d016e03682610b8618bc0bd4059811a0484285404d849a040a023c2e900fe052c0a0404380862392011c1d503b2008c0b940438086223201fc17f04ca028416285cb0ada03143ab401781720b442dd400f869a0c344ec82e502e1002e402800b102a0e944088045027a06d402c80468017002c3e583a71022002c3e584ed00ba0aa400b803e801701343b5870700c2200412d800b1022016c2e8400b808a017c026876b00c2200412d89e30b8603b4383819b0d5e0acc13a881302e6003c005880c801f1c1c1ce815f101e202c099800e80bf01343b580611002096c00c805f00110186150870700c2204405b880880c30184409827102a90186026876b04c21abc0058d63101901360268172802f005c022405d902a200c02e87070d5e1f2c02d844080bb1c1c4018805053a20241aa85cf04b2388c022401784ea08d2008c011002e079c0fa4047900a204c02382f50ed5011e023805b86aa202202cc05904e635b202cc03f1029013632d8044808f0114384803f0e16011c1c387050cb61bba023c70307521bd402386ff04d2021c380829b1b1900fe3838813007e1dac02d8804807f00fc0358044808f09741b3403f8f9620241aa8047100900560b981d7019e05cc02681f703ae0c1c0ec8045055600fc00a816501ce1bba029cc2f166e09ec687403f808a075c0ec8173060e0bfc026843503da07dc0e782ab0462082415682a3053210840298469007e085405e817900a6018421c805900ce1e9402e820b06360c3c3c887bf01fe1d92033c11f136a13c2030c6ef022215dc08f813a80b3014c0bc80590dde045408f815280b3014c691817f00c2019c03884b700d20454088811f09e2226403c8059033d01c605480da80d31e4c3b387c904561e0a033c577157a12dc3e2406180be02fc538896a80a70024029800300be1bbc05f8060809b075c026405f823201ca02ac5890142048c451405184620112026c235008b20cc0268045074a213c3e9884101860e74423404d874e0112024c1e70b7501161468833008a21242988711033a19dc14c80490c4618a42b585cd058e09643ff88db012a051404d8840809314c4388819d07850116424810b008a21340248681078a09642c981728093042c1f88d6305ed011617a88488073261c6fa8109009100be5598acb06622b52013c17702d202040134025902e2392011c05102f200940528045005e0c2402680230602015468d8159007207dc0d4809d03da313a02ac4b5051633aa011c051004a12e40bc84b7008a035401180cd1a290096012830100aa2ff468d802f1b0e11d46884055839a084c0a3402580aa01fc02880250612015403f84c9109a08c4104823502f2300c5fa8071109a07dc0f682ab03522d645d7812b01ee01e444c805982ae02ea02ac051022a00bc0bc80d509920c241808055036e16742cd85750c1e192406f8391077a372c6868267008e0f4202ac0e102d60734072405180b20062022c00300fe052c25b8bfc808709843d2403f84d21a72019c089011636cc6e883a302ba010c2fe81c3045e0fa407c82268063044c0be81251571009e1448c18803f2d5c16b8bfe8033014c0198019008a0024013803f095e007c0188df1011206140c58131033201a408089d8806305cc0388301001207640c080670666366404787a50b2a07341c28d410a86304a00fc1d9003e060422d8106803f07640288031074e007a028c32d020d00fe0298019008a01540ec803f1956023c0b98b6f03b21324180801f00be01446e5403f8032024c02981d902e60c0403884c90eae2394453835100fa204c0d4826f011e18cc5b68d410aa6186c05a803f0181024e02981d9033213246e54055865a076402a845b16e6332407a809280ab01540ed402783b232dc6598009096632bc01380028033014c00c81d9198e002407180da808b0114029c003161e04f45868b0900a60022088c1110edd0486151812082571b4c095406b84e601aa0d2c04103f9068e34c88e681b7036c5a541a189de097a0ccc3a70bbd013e1ee804e81ef0fec6cc80f71a4106062b884db0b59048627a81210301052e0a58002832b094c68c404f8832013a010c419004102f620c80bc80271064009401b8832006a0c8c4191c25061620c848082071064081418388320e6207cc41901f1060620c83ee82fb2af40898b8c82f71d7c3d9822b0efd025e15a809682c70b940b14177963a2c64025861700c62c5a014c4b30281001601480bf000a0b820b9c88302e622bc39888c1048e20ec2d585d104b20a6411a400b832e002c40b417382e622fc1d387e7074a22bc4638883018706442a280c305420cc46d04173873a05ca005c5c70b9a002a0b9c88302e60e841d186a682e71cc446088d90ced05a60258cdd00722c6c0898ce11ad2)) (q (ReplayFast.packedGroup 6 0x166c324859d0aba16546a0859901aa072c1398275000200241998331001a002c03f8011186a30bc61381270056308a008c03b048607b46898c5300f206ea005c001001a0cc41998477051e002c0088017000e30ac0158c24802f2e740158b9a80230264610400b86620ccc09685a10812168c72281c103da0aac156817f00162704008801705fa00ac1b28c43077a08040ff80a7014213bc2588532802f311c11f8d0080230074620400b97e6007c0158be28013072c014800b039600244b18b61081225a2005c001002201da002c0150082008c69180fd0b3a15d400080050016004e68c8c8913b6300a005c005008a005402080231a4603f42cb8d310b3a158c2ae8595025a16840e582730016003e61b807f093a3472005c0231a460004001800718662e2c6428e450382270400b81ed05560ab4628817f020a004a002c0150002002c00280771a36047403f40058016001402280150082008c69180fd0b3a15d42ca812d01aa0a640e5827304ea0064010800f019626e431a8c31048222343d2813711c9003e2cc8d750b2a350400a8bfd17ea2e8400782db17d5003e00a802b001e2fe200cc0150002320c5df81130f49002e02280150082008c69180fd0b2a168414c81cb04e60964005807f111a1e940898c350d6605346ac400b808a072c00a80410046348c07e8595025a16742ae85971a62001400d80270ac60a6413982590032270444687a5032e0afc08685cb0016009600b8097004900660228015008203f42cb8d310b3a15742ca812d1a82035414c81cb04d209cc13a8259111a1e940cb82bf0b8e15f400c81270b462e645ce82fd01e1009e013802980fe2e3424e8b62804f011423b81a100122704446889b004b0aac3f5401b808a005402080231a4603f42cb8d310b3a158c2ca85a10532072c1398259000201dc008801b000e302c4fd81c1002e22343d28197057e043415585cb02a21faa00dcbbd0b462e4a008c001169e001c5b34005802a01040118d2301fa165c698859d0ac60354008801b000a00865c4811d16b1006e000800516d1006603f811b08ee03b4074820c80270804053401192d20f4c4da400f8a122f92004cb4d0b462d5a001cba30b462ffa000c045001e000c0048041039609d4139826903de05cc00880a307520b3c01a801501aa06c42cb8d310b2a056c0ae83a3074e14e400d800113b20954009819100420bb40c34001829e35040e58041002a008c00082fd02da084c19b8019188233ac6748ce7003b08fc6714001808203540e58117005a00a400081a30b76031c32e818f00fd006e0198625045a045c0b1841a8023005406a81b10b36192401a85df062a37d40418011059e006a008c01501aa008c27683a5040e004400e8347044e05c4239848b00fe34240298113166d006e18a8085010601d42ef801501aa06c42cd86490b2a34f4011803104fa03cc36b8121003600941d585150a2e015c0138039068e034c0d38c4518962eac0e28c488063005406a8037006100e617e83c906f200e2018c1b10b2e34c400a831f005b03740b4402997e6095c680402780462bbc560806315d1009601181e51ae62fb467f8b2d000e33ea00dc01b18a631346288dd5187d006e0f28d7319ed00662a982df007a2b6a00bc0ab015e027a007c009039609d413982690082005406a81b10b2a350400181a5002e09640058173004e0ea40b0864b074e0154007802d069a0bf4354804b06f6119405880ef01d5003e0048275004e0ea400183a700aa05840e5827304d206940b982cf05a2010400a80d5036216546a0801704b2002c446800f069a1aa42e8846501de1cda007c00b000600240d281df04e6036412c82750f4a223401285c30b4e152c134808d0082005406a81b10b3a17cc011811700360064007816f008d009e00481cb04ea09cc1348003034a05cc16782d10082005406a81b10b2a350400b8027074a38d4014802d05fa0de44ec804a805b008c105800f007d00a60048041000638d41d2827302fe06940ef801501aa06c42ca8d4104ea072c12c800b0fd6223401285c30b4e152c01482fd06f21e7c02140298016000c00481a503be09cc0bf825904ea1e9444680250b86169c2a58269011a010400a80d5036216742f98023022e006c00c857f008d009e0048273039609d41348003034a05cc020801501aa06c42ca8d41002e077c2cd864904b2002c104802d05fa0124025802701a20354018811300fe00a41298c028063008c03d802f019a19440184027802a008c0238026809703540d885971a62084c2128194809305fc01187eb0f4a223408282c70b8e170c2d885a70a96010c02386730542091442f404782ce05da021cb9f0aa633ac67480f5199d00b600481cb04ea09cc1348003034a05cc16782d10082005406a81b10b2a35042ce8017011a077c2f982590016045c016820b003200da01fc165025e0b6417c8276806f0054011831f02ee05a402580070325006600c82ef024100b60bf8023111a041416385c30b4e152c00d802d0ce2069a016c00f077a0d5a00dc06506ce0d5a00cc2170091005e1738217043204d404880030046364c6a48393073a0e8419b853902e60b4416780170b7601640c18189006e101416f89d916fa2f8c66782b719c5002611a800383f20054114802301aa06c40fb82a3055a) (q (ReplayFast.packedGroup 4 0x5406a8299039600040118d2301fa16542cd85970c9234c40018007000a08440048add16920a4c23b817508a61412004c0010046084400a800701aa0024199833100162b7c5a28b37165e00ac59f84df1649002e2fb812d001626644e08adb08122ce46ae823f0271002e01780fb15a200ac2598e431591001e000802301b62d1c58089991685001600180150082008c69180fd000a2b4c5a08b4900c62cea002c003008a005402080231a4603f42cc8d750b3619242ce85630b2a04b42d08299039609cc12c80010012001c03b8adf00fe2d1400280cb08122cdc44687a5032e0afc08785cb00160f5c23d84951a41002e0008077008a008c107840b004a2cbc059802b1649001e02280150082008c69180fd0b3619240018595025a0a64139800b001a266400389b8801b00040118afd08fa0262005c00100462b0c56884b31be500260008023157a2ad44cc8aba800f223406b87a4800b050c0f68aee8007005402080231a4603f42cb8d310b3a15742ba8001000a004c0e58041001e000c00382951865001600280150082008c69180fd0b3a157406a81cb000200240648293001a00f40058d1b048601fa005c59d0aea16540058ba113b630c2005c47702ea10f422981ed175e09fc6274009800a011400a80410046348c07e85971a62) (ReplayFast.packedGroup 0 0x1800100a1000e0228003000208ca001c1f70082))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19306 : (runProg 6 (evenMask 217) (s19306,get4 s19306 0) p19306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6429 := (m.poolC false [24, 43] [30] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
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
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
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
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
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
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u106 (R u98 Z2167 98) 106) 110)
  have u122 := (R u110 (R u106 (R u98 Z2179 98) 106) 110)
  have u74 := (R u110 (R u106 (R u98 Z2180 98) 106) 110)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s19306 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5440 u56 56) u87 87) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1142,(R Z6445 u122 122),Z1142,Z1142⟩,⟨(R u113 (R u98 Z2570 98) 113),(R (R (R Z7166 u74 74) u108 108) u122 122),(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,Z3706⟩,⟨⟨(R u1 Z213 1),(R (R Z5713 u36 36) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1465,(R (R Z6655 u105 105) u108 108),Z1465,Z1465⟩,⟨(R u113 Z2956 113),(R (R Z7622 u105 105) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z3963 u56 56) u120 120)⟩,⟨⟨(R u79 Z551 79),(R (R Z5854 u56 56) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u98 Z1848 98),Z6816,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u63 Z3232 63),(R (R Z7818 u105 105) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R (R Z4801 u72 72) u87 87)⟩,⟨⟨(R u79 Z752 79),Z6094,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2248,(R Z7016 u105 105),Z2248,Z2248⟩,Z3451,(R (R Z4999 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z5521 u26 26) u96 96),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1283,Z6498,Z1283,Z1283⟩,⟨Z2647,(R Z7365 u108 108),Z2647,Z2647⟩,Z3760⟩,⟨⟨(R Z272 u22 22),(R (R (R Z5747 u56 56) u96 96) u120 120),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1516,(R (R Z6687 u108 108) u122 122),Z1516,Z1516⟩,⟨(R u127 Z3051 127),Z7657,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4146 u96 96)⟩,⟨⟨Z608,Z5966,Z608,Z608⟩,⟨Z1917,(R Z6851 u108 108),Z1917,Z1917⟩,(R u127 Z3261 127),(R (R Z4853 u72 72) u96 96)⟩,⟨⟨(R u79 Z785 79),(R Z6143 u74 74),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u110 (R u106 Z2380 106) 110),(R Z7065 u74 74),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,Z3498,(R Z5024 u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z5556 u26 26) u56 56) u102 102) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1356,(R Z6582 u108 108),Z1356,Z1356⟩,⟨(R u113 Z2727 113),(R Z7456 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3811⟩,⟨⟨(R Z374 u24 24),(R (R (R Z5783 u36 36) u56 56) u120 120),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1628 u24 24),(R Z6733 u74 74),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z3115,(R Z7679 u108 108),Z3115,Z3115⟩,(R (R Z4502 u56 56) u120 120)⟩,⟨⟨(R u79 Z648 79),(R Z6011 u108 108),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2009,(R Z6875 u108 108),Z2009,Z2009⟩,Z3322,(R Z4878 u72 72)⟩,⟨⟨(R (R Z940 u17 17) u20 20),Z6236,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R Z2477 u46 46),(R (R Z7106 u74 74) u122 122),(R Z2477 u46 46),(R Z2477 u46 46)⟩,Z3613,Z5049⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z5629 u56 56) u120 120),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1413,(R Z6627 u122 122),Z1413,Z1413⟩,⟨(R u86 Z2797 86),Z7598,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3866⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z5812 u102 102),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R Z1789 u36 36),Z6781,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z3162 127),(R Z7731 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4738 u72 72)⟩,⟨⟨(R Z718 u74 74),Z6042,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),(R Z6927 u108 108),(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,Z3375,Z4916⟩,⟨⟨Z1037,Z6284,Z1037,Z1037⟩,⟨(R u113 Z2529 113),(R Z7126 u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3665,(R Z5144 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R (R Z5478 u56 56) u87 87) u102 102) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1235,Z6466,Z1235,Z1235⟩,⟨(R u49 Z2598 49),Z7321,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3725⟩,⟨⟨(R u65 Z227 65),(R (R Z5719 u96 96) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1479,(R Z6664 u105 105),Z1479,Z1479⟩,⟨(R (R Z2989 u26 26) u42 42),Z7630,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,(R Z4002 u72 72)⟩,⟨⟨Z562,(R (R Z5860 u56 56) u120 120),Z562,Z562⟩,⟨(R u98 Z1857 98),(R Z6823 u105 105),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u63 Z3247 63),(R (R Z7826 u108 108) u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R (R Z4811 u72 72) u87 87)⟩,⟨⟨(R u79 Z757 79),(R Z6108 u74 74),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z7028 u108 108),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,Z3458,(R Z5004 u96 96)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R (R Z5532 u26 26) u36 36) u96 96),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1315,(R Z6514 u108 108),Z1315,Z1315⟩,⟨(R (R (R Z2672 u20 20) u36 36) u56 56),(R Z7377 u105 105),(R (R (R Z2672 u20 20) u36 36) u56 56),(R (R (R Z2672 u20 20) u36 36) u56 56)⟩,Z3764⟩,⟨⟨Z300,(R (R (R Z5751 u56 56) u96 96) u120 120),Z300,Z300⟩,⟨(R u86 Z1534 86),Z6704,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u127 Z3062 127),(R Z7662 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4179 u56 56) u120 120)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5982,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6858 u108 108),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,(R u63 Z3267 63),(R (R Z4857 u72 72) u96 96)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6148 u74 74) u105 105),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z7071 u74 74),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,Z3540,Z5030⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5581 u26 26) u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1371,Z6591,Z1371,Z1371⟩,⟨(R u113 Z2738 113),Z7472,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3823⟩,⟨⟨(R u1 Z408 1),(R Z5790 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6739 u74 74),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7686 u122 122),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩,(R (R (R Z4578 u36 36) u56 56) u120 120)⟩,⟨⟨(R u79 Z659 79),Z6020,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2028,(R Z6882 u122 122),Z2028,Z2028⟩,Z3328,(R Z4890 u72 72)⟩,⟨⟨(R Z969 u87 87),Z6250,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u110 Z2495 110),(R Z7111 u74 74),(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3617,Z5056⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z5654 u96 96) u102 102),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1422 84),(R Z6634 u108 108),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u63 Z2824 63),(R Z7604 u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3875⟩,⟨⟨(R u15 Z513 15),(R Z5816 u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1798,(R Z6787 u105 105),Z1798,Z1798⟩,⟨(R u127 Z3166 127),(R Z7789 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4745 u72 72)⟩,⟨⟨(R u15 Z734 15),Z6068,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z2104 u42 42),Z6968,(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3394,(R (R Z4955 u87 87) u96 96)⟩,⟨⟨(R u86 Z1058 86),(R Z6290 u122 122),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u113 Z2534 113),(R (R Z7147 u74 74) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3686,(R Z5159 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5503 u56 56) u87 87) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1262,(R Z6473 u108 108),Z1262,Z1262⟩,⟨(R u113 Z2621 113),(R Z7338 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3732⟩,⟨⟨(R u65 Z239 65),(R (R Z5724 u96 96) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1495,(R (R Z6672 u105 105) u122 122),Z1495,Z1495⟩,⟨(R u63 Z3024 63),Z7636,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4042 u72 72)⟩,⟨⟨Z579,(R (R Z5870 u56 56) u120 120),Z579,Z579⟩,⟨Z1873,Z6830,Z1873,Z1873⟩,⟨(R u127 Z3251 127),(R (R Z7834 u105 105) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R (R (R (R Z4823 u26 26) u56 56) u72 72) u120 120)⟩,⟨⟨(R u15 Z761 15),(R Z6124 u74 74),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z7035 u122 122),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,Z3465,(R (R (R Z5009 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5538 u26 26) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1338 u74 74) u82 82) u122 122),(R Z6530 u122 122),(R (R (R Z1338 u74 74) u82 82) u122 122),(R (R (R Z1338 u74 74) u82 82) u122 122)⟩,⟨(R u84 Z2688 84),(R Z7389 u108 108),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3774⟩,⟨⟨(R u15 Z317 15),(R (R Z5759 u36 36) u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1553,(R Z6711 u122 122),Z1553,Z1553⟩,⟨Z3082,(R Z7668 u108 108),Z3082,Z3082⟩,(R Z4374 u26 26)⟩,⟨⟨(R u15 Z621 15),Z5996,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1934,(R Z6863 u105 105),Z1934,Z1934⟩,(R u63 Z3274 63),(R (R (R (R Z4865 u36 36) u56 56) u72 72) u120 120)⟩,⟨⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R Z6158 u74 74),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7081 u74 74) u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3575,Z5034⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5587 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1389,(R Z6600 u122 122),Z1389,Z1389⟩,⟨Z2753,(R Z7481 u108 108),Z2753,Z2753⟩,Z3848⟩,⟨⟨(R u1 Z421 1),(R Z5794 u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u106 (R u98 Z1753 98) 106),(R (R Z6743 u74 74) u108 108),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u63 Z3125 63),(R Z7707 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R Z4638 u56 56) u120 120)⟩,⟨⟨Z676,(R Z6026 u122 122),Z676,Z676⟩,⟨Z2034,(R Z6889 u74 74),Z2034,Z2034⟩,Z3343,(R Z4897 u72 72)⟩,⟨⟨(R u84 Z1004 84),Z6266,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u49 Z2511 49),(R Z7116 u74 74),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3642,(R (R Z5104 u26 26) u96 96)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5676 u102 102),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1429 84),Z6644,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2855 u87 87) u120 120),Z7609,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3880⟩,⟨⟨(R u15 Z524 15),(R (R Z5829 u56 56) u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1809,Z6806,Z1809,Z1809⟩,⟨Z3190,(R Z7802 u122 122),Z3190,Z3190⟩,(R Z4749 u72 72)⟩,⟨⟨(R u79 Z744 79),(R Z6078 u105 105),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2189,(R Z6977 u108 108),Z2189,Z2189⟩,Z3413,(R (R Z4969 u26 26) u36 36)⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R Z6330 u108 108),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2541,(R (R Z7152 u74 74) u105 105),Z2541,Z2541⟩,Z3692,(R (R Z5169 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5510 u26 26) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1268,Z6482,Z1268,Z1268⟩,⟨(R u113 Z2632 113),Z7344,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3741⟩,⟨⟨Z256,(R Z5738 u96 96),Z256,Z256⟩,⟨Z1500,(R Z6682 u108 108),Z1500,Z1500⟩,⟨(R u63 Z3037 63),(R Z7642 u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4106⟩,⟨⟨Z585,(R Z5957 u74 74),Z585,Z585⟩,⟨Z1897,(R Z6834 u108 108),Z1897,Z1897⟩,⟨(R u127 Z3256 127),(R Z7846 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R (R Z4838 u72 72) u96 96)⟩,⟨⟨(R u15 Z765 15),(R Z6138 u74 74),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u110 Z2330 110),(R Z7059 u74 74),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3491,(R Z5017 u36 36)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5547 u26 26) u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1343,Z6576,Z1343,Z1343⟩,⟨Z2700,(R Z7422 u122 122),Z2700,Z2700⟩,Z3797⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5776 u36 36) u56 56) u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6725 u105 105),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z3091,(R (R Z7673 u105 105) u108 108),Z3091,Z3091⟩,Z4422⟩,⟨⟨(R u15 Z634 15),(R Z6007 u105 105),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1978,(R (R Z6869 u105 105) u108 108),Z1978,Z1978⟩,(R (R Z3316 u96 96) u120 120),(R (R (R (R Z4873 u56 56) u72 72) u102 102) u120 120)⟩,⟨⟨Z917,(R Z6164 u74 74),Z917,Z917⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7100 u74 74),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3589,(R (R Z5044 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z5608 u36 36) u102 102),Z141,Z141⟩,⟨Z1394,(R Z6612 u108 108),Z1394,Z1394⟩,⟨(R (R Z2777 u22 22) u56 56),Z7579,(R (R Z2777 u22 22) u56 56),(R (R Z2777 u22 22) u56 56)⟩,Z3860⟩,⟨⟨(R u65 Z449 65),(R Z5805 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1785,Z6768,Z1785,Z1785⟩,⟨(R u63 Z3140 63),(R Z7717 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4710 u56 56) u120 120)⟩,⟨⟨(R Z695 u46 46),(R Z6031 u74 74),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z6898 u74 74),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,Z3353,(R (R (R Z4902 u56 56) u72 72) u120 120)⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),(R Z6274 u108 108),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z7121 u74 74),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3649,(R (R Z5124 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5702 u56 56) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z1440 84),(R Z6650 u122 122),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2929 49),Z7615,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3885⟩,⟨⟨(R u79 Z543 79),Z5833,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1815 u97 97),Z6811,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u110 Z3211 110),(R (R Z7811 u108 108) u122 122),(R u110 Z3211 110),(R u110 Z3211 110)⟩,(R (R Z4759 u72 72) u102 102)⟩,⟨⟨(R u79 Z748 79),(R Z6084 u108 108),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2236 u105 105) u108 108),Z6989,(R (R Z2236 u105 105) u108 108),(R (R Z2236 u105 105) u108 108)⟩,Z3432,(R Z4982 u102 102)⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),Z6418,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u49 Z2546 49),(R (R Z7160 u74 74) u105 105),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3699,(R (R Z5190 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5451 u56 56) u87 87) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1145,(R Z6446 u122 122),Z1145,Z1145⟩,⟨(R u113 (R u98 Z2573 98) 113),(R Z7170 u74 74),(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,Z3716⟩,⟨⟨(R u65 Z221 65),(R (R (R (R Z5714 u36 36) u56 56) u96 96) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1470,(R (R Z6656 u105 105) u108 108),Z1470,Z1470⟩,⟨Z2966,(R Z7624 u108 108),Z2966,Z2966⟩,(R Z3974 u72 72)⟩,⟨⟨(R u79 Z555 79),Z5855,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1850,(R Z6817 u122 122),Z1850,Z1850⟩,⟨(R u63 Z3234 63),(R Z7820 u105 105),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R (R (R Z4802 u72 72) u87 87) u96 96)⟩,⟨⟨(R u79 Z753 79),(R Z6098 u122 122),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2249,(R Z7017 u108 108),Z2249,Z2249⟩,Z3452,Z5000⟩⟩,⟨⟨⟨Z35,(R Z5528 u26 26),Z35,Z35⟩,⟨Z1285,Z6503,Z1285,Z1285⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z7369 u122 122),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3761⟩,⟨⟨(R u86 Z281 86),(R Z5748 u96 96),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u86 Z1531 86),(R (R Z6688 u108 108) u122 122),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u127 Z3056 127),Z7658,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4147 u96 96)⟩,⟨⟨(R Z612 u74 74),Z5968,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6854,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,(R u127 Z3263 127),(R (R Z4854 u72 72) u96 96)⟩,⟨⟨(R u79 Z788 79),(R Z6144 u74 74),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z7066 u74 74),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,Z3500,(R Z5025 u102 102)⟩⟩,⟨⟨⟨Z113,(R (R (R Z5563 u26 26) u56 56) u120 120),Z113,Z113⟩,⟨Z1357,(R Z6583 u108 108),Z1357,Z1357⟩,⟨(R u113 Z2731 113),(R Z7463 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3813⟩,⟨⟨(R Z377 u24 24),(R Z5784 u36 36),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1629,(R Z6735 u74 74),Z1629,Z1629⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7680 u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩,Z4506⟩,⟨⟨(R u79 Z656 79),(R Z6012 u108 108),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2010,(R Z6876 u108 108),Z2010,Z2010⟩,Z3324,(R (R (R Z4880 u56 56) u72 72) u120 120)⟩,⟨⟨(R (R Z941 u17 17) u20 20),Z6242,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R Z2478 u46 46),(R Z7107 u74 74),(R Z2478 u46 46),(R Z2478 u46 46)⟩,Z3614,(R (R Z5051 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z5640 u56 56) u120 120),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z6628 u122 122),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7599 u105 105),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3868⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z5813 u102 102),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1791,Z6782,Z1791,Z1791⟩,⟨(R u127 Z3163 127),(R (R Z7782 u105 105) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4740 u72 72) u96 96)⟩,⟨⟨(R u15 Z730 15),Z6050,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z2081 u72 72) u120 120),(R Z6931 u122 122),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,Z3378,Z4917⟩,⟨⟨(R (R Z1046 u17 17) u22 22),Z6286,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u113 Z2530 113),(R (R Z7140 u74 74) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3670,(R (R (R Z5145 u56 56) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5485 u56 56) u87 87) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1247,(R Z6470 u105 105),Z1247,Z1247⟩,⟨(R u49 Z2606 49),(R Z7327 u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3726⟩,⟨⟨(R u65 Z233 65),(R (R Z5721 u96 96) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1490,(R Z6667 u105 105),Z1490,Z1490⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7631 u122 122),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,(R (R Z4007 u72 72) u96 96)⟩,⟨⟨Z565,(R (R Z5863 u56 56) u120 120),Z565,Z565⟩,⟨(R u98 Z1860 98),(R Z6824 u108 108),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u127 Z3248 127),Z7830,(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R Z4812 u72 72) u87 87)⟩,⟨⟨Z758,(R Z6112 u74 74),Z758,Z758⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z7029 u108 108),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,Z3460,(R Z5006 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5533 u26 26) u96 96) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1335 u74 74) u82 82),(R Z6515 u108 108),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨(R (R (R Z2673 u20 20) u36 36) u56 56),(R Z7378 u108 108),(R (R (R Z2673 u20 20) u36 36) u56 56),(R (R (R Z2673 u20 20) u36 36) u56 56)⟩,Z3765⟩,⟨⟨(R u15 Z308 15),(R (R Z5756 u36 36) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u86 Z1543 86),(R Z6706 u122 122),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u127 Z3063 127),Z7664,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4187⟩,⟨⟨(R Z616 u108 108),Z5984,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1923 u97 97),Z6860,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u63 Z3268 63),(R (R Z4860 u36 36) u72 72)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6150 u74 74) u108 108),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u110 (R Z2398 u102 102) 110),(R Z7075 u74 74),(R u110 (R Z2398 u102 102) 110),(R u110 (R Z2398 u102 102) 110)⟩,Z3542,Z5031⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5583 u26 26),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1381,Z6592,Z1381,Z1381⟩,⟨(R u113 Z2743 113),(R Z7473 u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3830⟩,⟨⟨(R u1 Z414 1),(R Z5791 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6740 u74 74),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z3122 u108 108),(R Z7687 u122 122),(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R Z4582 u36 36)⟩,⟨⟨(R u79 Z660 79),Z6022,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2029,(R Z6883 u122 122),Z2029,Z2029⟩,Z3331,(R (R (R Z4891 u56 56) u72 72) u120 120)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),Z6258,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2505 u108 108),(R (R Z7112 u74 74) u105 105),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3618,(R (R (R Z5099 u56 56) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R (R Z5660 u56 56) u96 96) u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1423,(R Z6635 u108 108),Z1423,Z1423⟩,⟨(R u63 Z2826 63),Z7605,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3876⟩,⟨⟨(R u15 Z517 15),Z5824,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1799,(R Z6788 u108 108),Z1799,Z1799⟩,⟨Z3175,(R (R Z7790 u108 108) u122 122),Z3175,Z3175⟩,(R Z4746 u72 72)⟩,⟨⟨(R u15 Z741 15),Z6070,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2105 u42 42),(R Z6970 u122 122),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3395,(R (R (R Z4963 u56 56) u87 87) u120 120)⟩,⟨⟨(R Z1075 u87 87),(R Z6292 u122 122),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u113 Z2536 113),(R Z7149 u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3688,(R (R (R Z5162 u56 56) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5506 u56 56) u87 87) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1264,(R Z6474 u108 108),Z1264,Z1264⟩,⟨(R u113 Z2622 113),Z7340,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3733⟩,⟨⟨Z244,(R Z5727 u96 96),Z244,Z244⟩,⟨Z1496,(R Z6678 u108 108),Z1496,Z1496⟩,⟨(R u63 Z3025 63),(R Z7637 u105 105),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4047 u72 72)⟩,⟨⟨Z580,(R (R Z5872 u56 56) u120 120),Z580,Z580⟩,⟨Z1880,Z6831,Z1880,Z1880⟩,⟨(R u127 Z3252 127),(R (R (R Z7836 u105 105) u108 108) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R (R Z4827 u72 72) u96 96)⟩,⟨⟨(R u15 Z762 15),(R Z6126 u74 74),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2295,(R Z7055 u74 74),Z2295,Z2295⟩,Z3467,(R Z5010 u96 96)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R (R (R Z5539 u26 26) u56 56) u96 96) u120 120),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u122 122),(R Z6531 u122 122),(R (R (R Z1339 u74 74) u82 82) u122 122),(R (R (R Z1339 u74 74) u82 82) u122 122)⟩,⟨(R u84 Z2689 84),(R Z7390 u108 108),(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3793⟩,⟨⟨(R u15 Z318 15),(R Z5764 u36 36),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6713 u74 74),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z3085,Z7670,Z3085,Z3085⟩,(R (R Z4378 u26 26) u96 96)⟩,⟨⟨(R u15 Z622 15),Z5998,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1940,(R Z6864 u108 108),Z1940,Z1940⟩,(R Z3290 u56 56),(R (R Z4868 u72 72) u102 102)⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R Z6159 u74 74),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7095 u74 74),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3578,Z5035⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5599 u96 96) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1390,Z6604,Z1390,Z1390⟩,⟨Z2761,(R (R Z7482 u108 108) u122 122),Z2761,Z2761⟩,Z3849⟩,⟨⟨(R u1 Z424 1),(R Z5802 u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u106 (R u98 Z1758 98) 106),(R Z6745 u74 74),(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨(R u63 Z3126 63),Z7709,(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4678⟩,⟨⟨Z682,(R Z6027 u122 122),Z682,Z682⟩,⟨Z2039,(R Z6890 u74 74),Z2039,Z2039⟩,Z3345,(R (R (R Z4898 u56 56) u72 72) u120 120)⟩,⟨⟨(R u84 Z1005 84),(R Z6270 u105 105),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u49 Z2514 49),(R (R Z7117 u74 74) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3644,(R (R (R Z5112 u26 26) u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R Z5677 u56 56) u102 102) u120 120),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u84 Z1434 84),Z6646,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2912,(R Z7611 u122 122),Z2912,Z2912⟩,Z3881⟩,⟨⟨(R u15 Z530 15),Z5830,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1812 u97 97),Z6807,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z3195,(R Z7805 u105 105),Z3195,Z3195⟩,(R Z4750 u72 72)⟩,⟨⟨(R u79 Z745 79),(R Z6079 u105 105),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2191,Z6979,Z2191,Z2191⟩,Z3417,(R (R Z4970 u26 26) u102 102)⟩,⟨⟨(R u86 Z1111 86),(R Z6332 u108 108),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u49 Z2542 49),(R (R Z7153 u74 74) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3694,Z5178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5511 u26 26) u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1273,Z6483,Z1273,Z1273⟩,⟨(R u113 Z2634 113),Z7346,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3756⟩,⟨⟨Z262,(R Z5739 u96 96),Z262,Z262⟩,⟨Z1503,(R Z6683 u108 108),Z1503,Z1503⟩,⟨(R u127 Z3045 127),Z7652,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4110 u56 56) u120 120)⟩,⟨⟨Z588,(R Z5958 u74 74),Z588,Z588⟩,⟨Z1911,Z6836,Z1911,Z1911⟩,⟨(R u127 Z3257 127),(R (R Z7847 u108 108) u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4844 u72 72)⟩,⟨⟨(R u15 Z766 15),(R Z6139 u74 74),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2347 u105 105),(R Z7060 u74 74),(R Z2347 u105 105),(R Z2347 u105 105)⟩,Z3493,(R (R (R Z5018 u36 36) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R (R Z5548 u26 26) u36 36) u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1344,(R Z6578 u105 105),Z1344,Z1344⟩,⟨(R u49 Z2706 49),(R Z7429 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3799⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5777 u36 36),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6726 u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z3094,(R Z7675 u105 105),Z3094,Z3094⟩,(R (R Z4458 u56 56) u120 120)⟩,⟨⟨(R u79 Z645 79),(R Z6008 u105 105),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2001,(R Z6871 u105 105),Z2001,Z2001⟩,Z3317,(R (R Z4874 u72 72) u102 102)⟩,⟨⟨Z934,(R (R Z6166 u74 74) u122 122),Z934,Z934⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7101 u74 74) u105 105),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3591,Z5045⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5619 u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1400,Z6619,Z1400,Z1400⟩,⟨(R Z2778 u22 22),Z7581,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3861⟩,⟨⟨(R (R Z455 u74 74) u105 105),(R Z5806 u102 102),(R (R Z455 u74 74) u105 105),(R (R Z455 u74 74) u105 105)⟩,⟨(R Z1786 u36 36),(R Z6774 u108 108),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z3151 127),(R Z7720 u105 105),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4714⟩,⟨⟨(R u110 Z706 110),(R Z6032 u74 74),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z2061,(R (R Z6900 u74 74) u122 122),Z2061,Z2061⟩,Z3355,Z4908⟩,⟨⟨(R u84 Z1016 84),(R Z6276 u108 108),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 Z2525 113),(R (R Z7122 u74 74) u105 105),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3651,Z5125⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5706 u56 56) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1443 u96 96),(R Z6651 u122 122),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2930 49),(R Z7617 u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3886⟩,⟨⟨(R u79 Z544 79),(R (R Z5835 u56 56) u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1817 u97 97),(R Z6812 u105 105),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u110 Z3217 110),Z7815,(R u110 Z3217 110),(R u110 Z3217 110)⟩,(R Z4764 u72 72)⟩,⟨⟨(R u79 Z749 79),Z6090,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z2237 u105 105) u108 108),(R Z6991 u122 122),(R (R Z2237 u105 105) u108 108),(R (R Z2237 u105 105) u108 108)⟩,Z3433,(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R Z6429 u108 108),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R (R Z7162 u74 74) u105 105) u122 122),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3701,(R (R Z5191 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R (R Z5461 u56 56) u87 87) u96 96) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1153 u24 24),Z6450,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2594,(R (R Z7171 u74 74) u122 122),Z2594,Z2594⟩,Z3719⟩,⟨⟨(R u65 Z225 65),(R (R Z5715 u36 36) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1471,(R Z6662 u105 105),Z1471,Z1471⟩,⟨(R Z2987 u26 26),(R Z7625 u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R Z3978 u72 72)⟩,⟨⟨(R u79 Z556 79),Z5856,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1851,Z6818,Z1851,Z1851⟩,⟨(R u63 Z3238 63),(R Z7824 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R (R (R Z4803 u36 36) u72 72) u87 87)⟩,⟨⟨(R u79 Z754 79),(R Z6099 u122 122),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2252,(R Z7021 u122 122),Z2252,Z2252⟩,Z3455,(R (R Z5002 u36 36) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5529 u26 26) u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1286,(R Z6510 u105 105),Z1286,Z1286⟩,⟨(R (R (R Z2670 u20 20) u36 36) u56 56),(R Z7372 u108 108),(R (R (R Z2670 u20 20) u36 36) u56 56),(R (R (R Z2670 u20 20) u36 36) u56 56)⟩,Z3762⟩,⟨⟨(R u86 Z290 86),(R Z5749 u96 96),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1532,Z6702,Z1532,Z1532⟩,⟨(R u127 Z3057 127),(R Z7659 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4154 u102 102)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5970,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6855 u122 122),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,Z3264,(R (R Z4855 u72 72) u96 96)⟩,⟨⟨(R u79 Z791 79),(R (R Z6146 u74 74) u105 105),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u110 (R u106 Z2386 106) 110),(R (R Z7067 u74 74) u122 122),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,Z3517,(R (R (R Z5026 u56 56) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5574 u26 26) u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1364,(R Z6584 u108 108),Z1364,Z1364⟩,⟨(R u113 Z2732 113),(R Z7468 u105 105),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3814⟩,⟨⟨(R Z378 u24 24),(R (R (R Z5786 u36 36) u56 56) u120 120),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1630 u24 24),(R Z6736 u74 74),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z3119 u122 122),(R (R Z7681 u108 108) u122 122),(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R (R (R Z4542 u56 56) u96 96) u120 120)⟩,⟨⟨(R u79 Z657 79),Z6018,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2024,(R (R Z6877 u108 108) u122 122),Z2024,Z2024⟩,Z3325,(R Z4881 u72 72)⟩,⟨⟨(R u84 Z951 84),Z6246,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2479,(R Z7109 u74 74),Z2479,Z2479⟩,Z3615,(R (R Z5054 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z5647 u56 56) u120 120),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z6631 u105 105),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2806,(R Z7600 u108 108),Z2806,Z2806⟩,Z3873⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R (R Z5814 u56 56) u102 102) u120 120),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1796,Z6784,Z1796,Z1796⟩,⟨(R u127 Z3164 127),(R Z7784 u105 105),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4741 u36 36) u72 72)⟩,⟨⟨(R u15 Z731 15),Z6054,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),Z6960,(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,Z3380,(R (R Z4918 u56 56) u120 120)⟩,⟨⟨(R (R Z1048 u17 17) u22 22),Z6287,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u113 Z2531 113),(R Z7142 u74 74),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3675,(R Z5146 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R (R Z5496 u56 56) u87 87) u120 120),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z6471 u105 105),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u49 Z2609 49),(R Z7331 u122 122),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3729⟩,⟨⟨(R u65 Z237 65),(R (R (R (R Z5722 u56 56) u96 96) u102 102) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1491,(R (R Z6670 u105 105) u122 122),Z1491,Z1491⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z7632 u122 122),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,(R (R (R Z4038 u56 56) u72 72) u120 120)⟩,⟨⟨Z567,Z5864,Z567,Z567⟩,⟨(R Z1869 u108 108),Z6827,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u127 Z3249 127),(R Z7831 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R (R (R Z4815 u26 26) u72 72) u96 96)⟩,⟨⟨(R u15 Z759 15),(R Z6117 u74 74),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2265 u42 42),(R (R Z7030 u108 108) u122 122),(R Z2265 u42 42),(R Z2265 u42 42)⟩,Z3463,(R Z5007 u96 96)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z5534 u26 26) u96 96),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z1336 u82 82) u122 122),Z6522,(R (R Z1336 u82 82) u122 122),(R (R Z1336 u82 82) u122 122)⟩,⟨(R u84 Z2682 84),Z7381,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3767⟩,⟨⟨(R u15 Z309 15),(R (R Z5757 u36 36) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u86 Z1544 86),(R Z6707 u122 122),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z3068,(R Z7666 u122 122),Z3068,Z3068⟩,(R (R (R Z4358 u56 56) u87 87) u120 120)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5986,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1927,Z6861,Z1927,Z1927⟩,(R u63 Z3270 63),(R (R Z4862 u36 36) u72 72)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z6151 u74 74) u108 108),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7077 u74 74) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3553,Z5032⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5584 u26 26) u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1382,(R Z6598 u122 122),Z1382,Z1382⟩,⟨(R u113 Z2745 113),(R (R Z7474 u105 105) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3842⟩,⟨⟨(R u1 Z415 1),(R Z5792 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6741 u74 74),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z3123 u108 108) u122 122),Z7697,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩,(R (R (R Z4610 u56 56) u102 102) u120 120)⟩,⟨⟨Z669,Z6023,Z669,Z669⟩,⟨Z2030,(R Z6885 u74 74),Z2030,Z2030⟩,Z3341,(R Z4892 u72 72)⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),Z6260,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u49 Z2509 49),(R (R Z7113 u74 74) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3619,(R Z5102 u26 26)⟩⟩,⟨⟨⟨Z182,(R Z5661 u96 96),Z182,Z182⟩,⟨Z1424,(R Z6636 u108 108),Z1424,Z1424⟩,⟨(R u127 Z2846 127),(R Z7606 u105 105),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3878⟩,⟨⟨(R u15 Z518 15),(R (R Z5825 u56 56) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1800,Z6791,Z1800,Z1800⟩,⟨Z3177,(R Z7795 u122 122),Z3177,Z3177⟩,(R Z4747 u72 72)⟩,⟨⟨(R u79 Z742 79),Z6074,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2107 u42 42),Z6973,(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3397,(R Z4966 u26 26)⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),Z6318,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u113 Z2538 113),(R Z7150 u74 74),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3689,(R Z5163 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5507 u56 56) u87 87) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1265,(R Z6475 u108 108),Z1265,Z1265⟩,⟨(R u113 Z2623 113),Z7341,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3735⟩,⟨⟨Z247,(R (R (R Z5729 u56 56) u96 96) u120 120),Z247,Z247⟩,⟨Z1497,(R Z6679 u108 108),Z1497,Z1497⟩,⟨(R u63 Z3035 63),(R Z7638 u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R Z4082 u36 36)⟩,⟨⟨Z581,(R Z5935 u108 108),Z581,Z581⟩,⟨Z1892,Z6832,Z1892,Z1892⟩,⟨(R u127 Z3253 127),(R (R Z7841 u105 105) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4836 u72 72)⟩,⟨⟨(R u15 Z763 15),(R Z6134 u74 74),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2319 u46 46),(R Z7056 u74 74),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3488,(R (R Z5012 u36 36) u102 102)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z5540 u26 26) u96 96),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u122 122),Z6570,(R (R (R Z1340 u74 74) u82 82) u122 122),(R (R (R Z1340 u74 74) u82 82) u122 122)⟩,⟨(R u84 Z2693 84),(R (R Z7391 u108 108) u122 122),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3794⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5765 u36 36) u56 56) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6718,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z3086,Z7671,Z3086,Z3086⟩,(R (R (R Z4410 u26 26) u56 56) u120 120)⟩,⟨⟨(R u15 Z630 15),Z6002,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1946 u34 34) u46 46),Z6866,(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,(R u127 Z3291 127),(R (R Z4870 u72 72) u102 102)⟩,⟨⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R Z6160 u74 74),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7098 u74 74),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3582,Z5042⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5604 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1392,(R Z6607 u105 105),Z1392,Z1392⟩,⟨(R (R Z2775 u22 22) u56 56),Z7567,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,Z3854⟩,⟨⟨(R u1 Z426 1),(R Z5803 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z6746 u74 74),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u63 Z3127 63),(R Z7713 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4682 u56 56) u120 120)⟩,⟨⟨Z688,(R Z6028 u122 122),Z688,Z688⟩,⟨Z2045,(R Z6894 u74 74),Z2045,Z2045⟩,Z3351,(R Z4899 u72 72)⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),(R Z6271 u105 105),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u49 Z2515 49),(R Z7119 u74 74),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3645,(R Z5114 u26 26)⟩⟩,⟨⟨⟨Z194,(R (R Z5684 u56 56) u120 120),Z194,Z194⟩,⟨(R u84 Z1435 84),Z6647,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u49 Z2920 49),(R Z7612 u105 105),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3882⟩,⟨⟨(R u15 Z531 15),Z5831,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1813 u97 97),Z6809,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R Z3200 u46 46),(R Z7809 u108 108),(R Z3200 u46 46),(R Z3200 u46 46)⟩,(R (R Z4753 u72 72) u87 87)⟩,⟨⟨(R u79 Z746 79),(R Z6082 u108 108),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2214,(R Z6981 u122 122),Z2214,Z2214⟩,Z3418,(R (R (R Z4976 u26 26) u56 56) u120 120)⟩,⟨⟨(R u86 Z1112 86),(R Z6347 u122 122),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u49 Z2543 49),(R Z7155 u74 74),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3696,Z5181⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5518 u26 26) u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1280,Z6486,Z1280,Z1280⟩,⟨(R u113 Z2636 113),(R Z7348 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3758⟩,⟨⟨(R Z268 u22 22),(R Z5741 u96 96),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1504,(R Z6684 u108 108),Z1504,Z1504⟩,⟨(R u127 Z3049 127),(R Z7654 u105 105),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4114⟩,⟨⟨Z590,(R Z5959 u74 74),Z590,Z590⟩,⟨Z1912,(R Z6838 u122 122),Z1912,Z1912⟩,⟨(R u127 Z3258 127),(R (R Z7848 u108 108) u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4845 u72 72)⟩,⟨⟨(R u15 Z767 15),(R Z6140 u74 74),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u110 (R u106 Z2375 106) 110),(R Z7061 u74 74),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,Z3495,(R Z5019 u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5553 u26 26) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1349,(R Z6579 u105 105),Z1349,Z1349⟩,⟨(R u49 Z2707 49),Z7431,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3800⟩,⟨⟨Z354,(R Z5779 u36 36),Z354,Z354⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6730 u122 122),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z3096,(R Z7676 u105 105),Z3096,Z3096⟩,(R Z4470 u96 96)⟩,⟨⟨(R u79 Z646 79),(R Z6009 u108 108),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2004,(R Z6872 u105 105),Z2004,Z2004⟩,Z3318,(R (R Z4875 u72 72) u102 102)⟩,⟨⟨Z935,(R (R Z6167 u74 74) u122 122),Z935,Z935⟩,⟨Z2454,(R (R Z7102 u74 74) u108 108),Z2454,Z2454⟩,Z3593,Z5047⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5623 u102 102),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1401,Z6620,Z1401,Z1401⟩,⟨(R (R Z2779 u22 22) u56 56),(R Z7583 u108 108),(R (R Z2779 u22 22) u56 56),(R (R Z2779 u22 22) u56 56)⟩,Z3863⟩,⟨⟨(R Z481 u42 42),(R (R (R Z5808 u56 56) u102 102) u120 120),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1787 u36 36),Z6776,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z3152 127),(R Z7724 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4726 u56 56) u120 120)⟩,⟨⟨(R u110 Z712 110),Z6038,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R (R Z2078 u72 72) u102 102),Z6923,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,Z3357,(R Z4910 u96 96)⟩,⟨⟨(R u84 (R Z1020 u82 82) 84),Z6282,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u113 Z2526 113),(R (R Z7123 u74 74) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3661,(R (R Z5135 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z5708 u36 36) u96 96) u102 102),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1447,(R Z6652 u122 122),Z1447,Z1447⟩,⟨(R u49 Z2932 49),(R (R Z7618 u105 105) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3889⟩,⟨⟨(R u79 Z545 79),(R (R Z5836 u56 56) u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u98 Z1845 98),(R Z6813 u108 108),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u110 Z3223 110),(R Z7816 u122 122),(R u110 Z3223 110),(R u110 Z3223 110)⟩,(R Z4767 u72 72)⟩,⟨⟨(R u79 Z750 79),Z6091,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z2238 u105 105) u108 108),(R Z7004 u108 108),(R (R Z2238 u105 105) u108 108),(R (R Z2238 u105 105) u108 108)⟩,Z3434,(R Z4991 u96 96)⟩,⟨⟨(R u86 (R Z1127 u82 82) 86),(R Z6430 u108 108),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z7164 u74 74) u108 108),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3703,(R (R (R Z5420 u26 26) u87 87) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5462 u87 87) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1154 u24 24),Z6460,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u49 Z2597 49),(R (R Z7172 u74 74) u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3722⟩,⟨⟨(R u65 Z226 65),(R (R Z5717 u96 96) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1478,(R Z6663 u105 105),Z1478,Z1478⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z7626 u108 108) u122 122),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,(R (R Z3994 u26 26) u72 72)⟩,⟨⟨(R u79 Z557 79),(R (R Z5857 u56 56) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u98 Z1856 98),Z6822,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u63 Z3241 63),(R Z7825 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R (R (R (R Z4810 u56 56) u72 72) u87 87) u120 120)⟩,⟨⟨(R u79 Z755 79),(R Z6106 u74 74),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2261,(R Z7024 u105 105),Z2261,Z2261⟩,Z3456,(R (R Z5003 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5531 u26 26),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1287,(R Z6511 u105 105),Z1287,Z1287⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z7376 u122 122),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3763⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R (R Z5750 u56 56) u96 96) u120 120),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1533,Z6703,Z1533,Z1533⟩,⟨(R u127 Z3061 127),Z7660,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4178 u56 56) u120 120)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5978,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6857 u105 105),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,(R u63 Z3265 63),(R (R (R (R Z4856 u56 56) u72 72) u96 96) u120 120)⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R (R Z6147 u74 74) u105 105),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z7070 u74 74),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,Z3536,(R Z5027 u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5578 u26 26) u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1366,Z6590,Z1366,Z1366⟩,⟨(R u113 Z2733 113),(R Z7469 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3817⟩,⟨⟨Z406,(R (R (R Z5787 u36 36) u56 56) u120 120),Z406,Z406⟩,⟨(R Z1631 u24 24),(R Z6737 u74 74),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z3120 u108 108) u122 122),Z7685,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩,(R Z4574 u36 36)⟩,⟨⟨(R u79 Z658 79),Z6019,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2027,Z6881,Z2027,Z2027⟩,Z3327,(R Z4889 u72 72)⟩,⟨⟨(R u84 Z952 84),Z6248,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u110 Z2494 110),(R Z7110 u74 74),(R u110 Z2494 110),(R u110 Z2494 110)⟩,Z3616,(R (R Z5055 u56 56) u120 120)⟩⟩,⟨⟨⟨Z176,(R (R Z5650 u56 56) u120 120),Z176,Z176⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z6632 u105 105),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u63 Z2820 63),Z7602,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3874⟩,⟨⟨Z512,(R (R (R Z5815 u56 56) u102 102) u120 120),Z512,Z512⟩,⟨Z1797,Z6785,Z1797,Z1797⟩,⟨(R u127 Z3165 127),(R Z7788 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4742 u72 72) u102 102)⟩,⟨⟨(R u15 Z732 15),Z6066,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2102,(R Z6966 u108 108),Z2102,Z2102⟩,Z3392,Z4919⟩,⟨⟨(R u86 Z1057 86),Z6288,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u113 Z2533 113),(R (R Z7144 u74 74) u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3682,(R (R (R Z5154 u36 36) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5500 u56 56) u87 87) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z6472 u105 105),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u49 Z2610 49),Z7332,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3730⟩,⟨⟨(R u65 Z238 65),(R (R Z5723 u96 96) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1494,(R (R Z6671 u105 105) u122 122),Z1494,Z1494⟩,⟨(R u63 Z3023 63),Z7634,(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R (R (R Z4039 u56 56) u72 72) u120 120)⟩,⟨⟨Z569,(R (R Z5869 u56 56) u120 120),Z569,Z569⟩,⟨Z1871,(R Z6828 u122 122),Z1871,Z1871⟩,⟨(R u127 Z3250 127),(R Z7832 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R (R (R Z4816 u26 26) u36 36) u72 72)⟩,⟨⟨(R u15 Z760 15),(R Z6122 u74 74),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2266 u36 36) u42 42),Z7034,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,Z3464,(R Z5008 u96 96)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z5537 u26 26) u96 96),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R Z1337 u74 74) u122 122),Z6523,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R u84 Z2683 84),(R Z7382 u122 122),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3771⟩,⟨⟨(R u15 Z314 15),(R (R (R (R Z5758 u36 36) u56 56) u102 102) u120 120),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1549 u96 96),(R Z6708 u122 122),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨Z3071,(R Z7667 u105 105),Z3071,Z3071⟩,(R (R (R Z4359 u56 56) u87 87) u120 120)⟩,⟨⟨Z618,Z5994,Z618,Z618⟩,⟨Z1928,(R Z6862 u122 122),Z1928,Z1928⟩,(R u63 Z3271 63),(R (R Z4864 u36 36) u72 72)⟩,⟨⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R Z6152 u74 74) u108 108),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7079 u74 74),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3572,(R (R Z5033 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5585 u26 26) u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1388,(R Z6599 u122 122),Z1388,Z1388⟩,⟨Z2750,(R Z7480 u108 108),Z2750,Z2750⟩,Z3847⟩,⟨⟨(R u1 Z420 1),(R (R (R Z5793 u56 56) u102 102) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u106 (R u98 Z1752 98) 106),(R (R Z6742 u74 74) u105 105),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨Z3124,(R Z7700 u108 108),Z3124,Z3124⟩,Z4634⟩,⟨⟨Z671,(R Z6025 u122 122),Z671,Z671⟩,⟨Z2032,(R Z6888 u74 74),Z2032,Z2032⟩,Z3342,(R Z4893 u72 72)⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),Z6264,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u49 Z2510 49),(R Z7115 u74 74),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3620,(R Z5103 u26 26)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5663 u36 36) u102 102),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1428 84),Z6642,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u127 Z2849 127),(R Z7607 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3879⟩,⟨⟨(R u15 Z519 15),Z5826,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1801,(R Z6792 u122 122),Z1801,Z1801⟩,⟨Z3188,(R Z7798 u108 108),Z3188,Z3188⟩,(R (R (R Z4748 u56 56) u72 72) u120 120)⟩,⟨⟨(R u79 Z743 79),Z6076,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2108 u42 42),Z6974,(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3412,(R (R Z4968 u26 26) u96 96)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z6319,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u113 (R Z2540 u97 97) 113),(R (R Z7151 u74 74) u122 122),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,Z3690,Z5167⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5509 u26 26),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1267,(R Z6476 u108 108),Z1267,Z1267⟩,⟨(R u113 Z2624 113),(R Z7342 u122 122),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3739⟩,⟨⟨Z249,(R Z5730 u96 96),Z249,Z249⟩,⟨Z1499,(R Z6680 u108 108),Z1499,Z1499⟩,⟨(R u63 Z3036 63),Z7640,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4098⟩,⟨⟨Z583,Z5954,Z583,Z583⟩,⟨Z1894,(R Z6833 u105 105),Z1894,Z1894⟩,⟨(R u127 Z3254 127),(R (R Z7842 u105 105) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4837 u72 72)⟩,⟨⟨(R u15 Z764 15),(R Z6136 u74 74),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u110 Z2329 110),(R Z7057 u74 74),(R u110 Z2329 110),(R u110 Z2329 110)⟩,Z3489,(R Z5015 u36 36)⟩⟩,⟨⟨⟨Z88,(R (R Z5541 u26 26) u96 96),Z88,Z88⟩,⟨Z1341,Z6572,Z1341,Z1341⟩,⟨(R Z2694 u120 120),(R Z7397 u122 122),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3795⟩,⟨⟨(R u79 Z341 79),(R Z5775 u36 36),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6719,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z3087,(R Z7672 u122 122),Z3087,Z3087⟩,(R Z4418 u26 26)⟩,⟨⟨(R u15 Z632 15),(R Z6006 u105 105),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1977,(R Z6868 u122 122),Z1977,Z1977⟩,(R u127 Z3296 127),(R (R Z4872 u72 72) u102 102)⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R Z6163 u74 74),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7099 u74 74),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3585,Z5043⟩⟩,⟨⟨⟨Z139,(R (R (R Z5605 u56 56) u96 96) u120 120),Z139,Z139⟩,⟨Z1393,(R Z6611 u108 108),Z1393,Z1393⟩,⟨(R (R Z2776 u22 22) u56 56),(R Z7577 u122 122),(R (R Z2776 u22 22) u56 56),(R (R Z2776 u22 22) u56 56)⟩,Z3858⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5804 u56 56) u102 102) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1765,(R (R Z6747 u74 74) u122 122),Z1765,Z1765⟩,⟨(R u63 Z3128 63),Z7715,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4686⟩,⟨⟨(R Z694 u46 46),(R Z6030 u74 74),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R (R Z2051 u36 36) u56 56),(R (R Z6896 u74 74) u108 108),(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,Z3352,(R (R (R Z4901 u56 56) u72 72) u120 120)⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R Z6272 u105 105),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u49 Z2518 49),(R Z7120 u74 74),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3647,(R Z5116 u96 96)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5700,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1436,Z6648,Z1436,Z1436⟩,⟨(R u49 Z2921 49),(R Z7613 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3884⟩,⟨⟨(R u79 Z539 79),(R (R Z5832 u56 56) u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1814 u97 97),Z6810,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R Z3201 u46 46),(R Z7810 u108 108),(R Z3201 u46 46),(R Z3201 u46 46)⟩,(R (R Z4757 u72 72) u96 96)⟩,⟨⟨(R u79 Z747 79),(R Z6083 u108 108),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2235,(R Z6987 u108 108),Z2235,Z2235⟩,Z3420,(R Z4977 u26 26)⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),Z6414,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z7157 u74 74) u122 122),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3697,(R (R Z5187 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5519 u26 26),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1282,(R Z6490 u122 122),Z1282,Z1282⟩,⟨Z2645,(R Z7352 u122 122),Z2645,Z2645⟩,Z3759⟩,⟨⟨(R Z270 u22 22),(R Z5745 u96 96),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1510,(R (R Z6686 u108 108) u122 122),Z1510,Z1510⟩,⟨(R u127 Z3050 127),(R Z7655 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4134 u26 26)⟩,⟨⟨Z599,(R Z5960 u74 74),Z599,Z599⟩,⟨Z1913,Z6848,Z1913,Z1913⟩,⟨(R u127 Z3259 127),(R Z7852 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R (R (R Z4850 u72 72) u96 96) u102 102)⟩,⟨⟨(R u15 Z768 15),(R Z6142 u74 74),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u110 Z2378 110),(R (R Z7063 u74 74) u108 108),(R u110 Z2378 110),(R u110 Z2378 110)⟩,Z3496,(R Z5023 u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5555 u26 26) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1355,(R Z6580 u105 105),Z1355,Z1355⟩,⟨(R u49 Z2719 49),(R Z7439 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3810⟩,⟨⟨Z366,(R (R (R Z5780 u36 36) u56 56) u120 120),Z366,Z366⟩,⟨(R Z1627 u24 24),(R Z6732 u74 74),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z3106,(R (R Z7677 u105 105) u122 122),Z3106,Z3106⟩,(R Z4478 u102 102)⟩,⟨⟨(R u79 Z647 79),(R Z6010 u108 108),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2007,(R (R Z6873 u105 105) u122 122),Z2007,Z2007⟩,Z3320,(R Z4877 u72 72)⟩,⟨⟨Z936,(R (R Z6168 u74 74) u122 122),Z936,Z936⟩,⟨(R Z2476 u46 46),(R Z7104 u74 74),(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3595,(R (R Z5048 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5624 u102 102),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1404,Z6622,Z1404,Z1404⟩,⟨(R u86 Z2788 86),Z7585,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3864⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R (R Z5811 u56 56) u102 102) u120 120),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R Z1788 u36 36),(R Z6778 u122 122),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z3154 127),(R (R Z7726 u108 108) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4733 u72 72)⟩,⟨⟨(R u110 Z717 110),Z6040,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),Z6925,(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,Z3359,Z4913⟩,⟨⟨Z1023,Z6283,Z1023,Z1023⟩,⟨(R u113 Z2527 113),(R Z7125 u74 74),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3663,(R (R Z5139 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5711 u36 36) u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1464,(R (R Z6654 u105 105) u108 108),Z1464,Z1464⟩,⟨(R u113 Z2953 113),(R Z7620 u105 105),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z3939 u102 102)⟩,⟨⟨(R u79 Z550 79),Z5853,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u98 Z1847 98),Z6815,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z3225 u122 122),(R Z7817 u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩,(R (R Z4800 u72 72) u87 87)⟩,⟨⟨(R u79 Z751 79),Z6092,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2240 u108 108),(R Z7011 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3437,Z4994⟩,⟨⟨Z1141,Z6438,Z1141,Z1141⟩,⟨(R u113 Z2568 113),(R (R Z7165 u74 74) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3704,(R (R (R (R Z5428 u26 26) u56 56) u87 87) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19306 ok19306)
