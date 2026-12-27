import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s26264 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113259361976336) (lf 57349) (lf 57349)) (node (lf 57727649128487) (lf 1004406080123928584) (lf 57727649128487) (lf 57727649128487)) (node (lf 50033618231379) (lf 115455701016658) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130775) (lf 990893079265738800) (lf 16712130775) (lf 16712130775))) (node (node (lf 5033271307) (lf 1753174) (lf 5033271307) (lf 5033271307)) (node (lf 7717969971) (lf 891817739512496148) (lf 7717969971) (lf 7717969971)) (node (lf 104576584825608357357895706) (lf 6789140486433576091660) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023663) (lf 103361072988220) (lf 2023663) (lf 2023663))) (node (node (lf 12013756563) (lf 8855364982673246896156) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393259) (lf 122606955397162) (lf 138001394393259) (lf 138001394393259)) (node (lf 876647) (lf 882786895388868628) (lf 876647) (lf 876647)) (lf 3211559)) (node (node (lf 270351) (lf 138554572243056) (lf 270351) (lf 270351)) (node (lf 1035945575865442438) (lf 122607895380024) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 138554371817700) (lf 7453367401470543560740) (lf 138554371817700) (lf 138554371817700)) (lf 3162467))) (node (node (node (lf 1409359877) (lf 8265006115321614434320) (lf 1409359877) (lf 1409359877)) (node (lf 101716168319113) (lf 1062954524547579912) (lf 101716168319113) (lf 101716168319113)) (node (lf 133605092909203) (lf 8707493781512778776584) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615707) (lf 1062958370958917680) (lf 8389615707) (lf 8389615707))) (node (node (lf 86321394720901) (lf 105565599039546) (lf 86321394720901) (lf 86321394720901)) (node (lf 4094107685) (lf 860280998322323492) (lf 4094107685) (lf 4094107685)) (node (lf 8389369947) (lf 828739301008605196) (lf 8389369947) (lf 8389369947)) (node (lf 8657838145) (lf 1062957271447568452) (lf 8657838145) (lf 8657838145))) (node (node (lf 3691175955) (lf 8264925063722461151272) (lf 3691175955) (lf 3691175955)) (node (lf 8389140541) (lf 122608163455024) (lf 8389140541) (lf 8389140541)) (node (lf 7315693605) (lf 7453331363877431509012) (lf 7315693605) (lf 7315693605)) (lf 3408183)) (node (node (lf 1237135) (lf 9298167921729048674362) (lf 1237135) (lf 1237135)) (node (lf 119860593516682) (lf 1004413780731969604) (lf 119860593516682) (lf 119860593516682)) (node (lf 1974385) (lf 828753594659766310) (lf 1974385) (lf 1974385)) (lf 3539313))) (node (node (node (lf 11074183301) (lf 8855446040869469945872) (lf 11074183301) (lf 11074183301)) (node (lf 128655344124075) (lf 1004406080392364044) (lf 128655344124075) (lf 128655344124075)) (node (lf 14832804051) (lf 765686710423339016) (lf 14832804051) (lf 14832804051)) (node (lf 114852675792889672121417788) (lf 846774591849726002) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13892706443) (lf 138552290541646) (lf 13892706443) (lf 13892706443)) (node (lf 100617327796375) (lf 90166329475108) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733455517) (lf 828739304229896204) (lf 121510733455517) (lf 121510733455517)) (node (lf 3293443) (lf 8707854110164899299410) (lf 3293443) (lf 3293443))) (node (node (lf 12550643867) (lf 131953073193006) (lf 12550643867) (lf 12550643867)) (node (lf 1581247) (lf 129757338239024) (lf 1581247) (lf 1581247)) (node (lf 16577781927) (lf 8117513229723985657876) (lf 16577781927) (lf 16577781927)) (lf 3195205)) (node (node (lf 15100813457) (lf 8855401042256591503444) (lf 15100813457) (lf 15100813457)) (node (lf 5436383245) (lf 945864786217418822) (lf 5436383245) (lf 5436383245)) (node (lf 17181843694) (lf 909818391173873702) (lf 17181843694) (lf 17181843694)) (lf 3383707))) (node (node (node (lf 13355901063) (lf 100066832859176) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 860277698713649172) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553951430) (lf 882780300735184904) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445872513899808129212) (lf 8117477220718175928376) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 720655664502898824) (lf 92369446043676) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 136902151184567) (lf 1004400584578973734) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843423) (lf 76972793921548) (lf 1843423) (lf 1843423)) (lf 3326229)) (node (node (lf 86322065875085) (lf 123158187999296) (lf 86322065875085) (lf 86322065875085)) (node (lf 1459221260487139332) (lf 97863514972210) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 16040943819) (lf 828752495148138532) (lf 16040943819) (lf 16040943819)) (lf 3162451)) (node (node (lf 127005338443943) (lf 860264503768612872) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405532684431) (lf 122609103339594) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980533461) (lf 909820588586516522) (lf 16980533461) (lf 16980533461)) (lf 6420169578360718196752)))) (node (node (node (node (lf 155655) (lf 136349106503696) (lf 155655) (lf 155655)) (node (lf 26940786647049) (lf 1004411577682149384) (lf 26940786647049) (lf 26940786647049)) (node (lf 12470512453668972429395) (lf 122610311299164) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16577781975) (lf 103359462211632) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476770955) (lf 2031736) (lf 11476770955) (lf 11476770955)) (node (lf 133602945163411) (lf 81370236452884) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003407855819) (lf 738667310071709708) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958079) (lf 1062952873401057340) (lf 1958079) (lf 1958079))) (node (node (lf 1220629) (lf 8855446047466539712540) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 882810541734133802) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892581) (lf 81370840170516) (lf 1892581) (lf 1892581)) (lf 3195179)) (node (node (lf 778267) (lf 7822284274044454305838) (lf 778267) (lf 778267)) (node (lf 13289160840) (lf 1004410481660166204) (lf 13289160840) (lf 13289160840)) (node (lf 7584210991) (lf 8707745998485074772004) (lf 7584210991) (lf 7584210991)) (lf 3342691))) (node (node (node (lf 2483134469) (lf 8855364976076177129488) (lf 2483134469) (lf 2483134469)) (node (lf 828755251310133384) (lf 860277698176778252) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1089990970819895442) (lf 666607518621007880) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16980599019) (lf 111057654333488) (lf 16980599019) (lf 16980599019))) (node (node (lf 85771571798154) (lf 116561118134336) (lf 85771571798154) (lf 85771571798154)) (node (lf 1387141674337452068) (lf 1004400584444756004) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 68725987057749) (lf 76971183046668) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050817) (lf 111057654382666) (lf 17249050817) (lf 17249050817))) (node (node (lf 12282159239) (lf 8265069178910537269288) (lf 12282159239) (lf 12282159239)) (node (lf 139101174472891) (lf 122608834625584) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906676901) (lf 7453367392674450538516) (lf 15906676901) (lf 15906676901)) (lf 3359035)) (node (node (lf 1826959) (lf 8043744292016778559552) (lf 1826959) (lf 1826959)) (node (lf 5436432453) (lf 990899676537126980) (lf 5436432453) (lf 5436432453)) (node (lf 62129722695729) (lf 91264834207782) (lf 62129722695729) (lf 62129722695729)) (lf 3424633))) (node (node (node (lf 1105927) (lf 92369446043676) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 1004411577950584844) (lf 1433647) (lf 1433647)) (node (lf 14295916693) (lf 74772159791112) (lf 14295916693) (lf 14295916693)) (node (lf 16980598973) (lf 97863514849330) (lf 16980598973) (lf 16980598973))) (node (node (lf 7600842263877932630150) (lf 136353669906516) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653868811560468630) (lf 1004418176631062564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218653) (lf 8707709956493916209164) (lf 139103322218653) (lf 139103322218653)) (lf 3211529)) (node (node (lf 12550627467) (lf 116560447045686) (lf 12550627467) (lf 12550627467)) (node (lf 1581121) (lf 1004406082942500914) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860044900) (lf 747687701318516772) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3162439)) (node (node (lf 1315106069458231300) (lf 8855419057754612645974) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 7315628101) (lf 1004423676470984774) (lf 7315628101) (lf 7315628101)) (node (lf 13651140118578511626290) (lf 91266445082662) (lf 13651140118578511626290) (lf 13651140118578511626290)) (lf 85771570872336))) (node (node (node (lf 1188972292462395396) (lf 116559507521576) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 35737416622097) (lf 860280997248581652) (lf 35737416622097) (lf 35737416622097)) (node (lf 9076798001593970114710) (lf 1062924286098735112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974943) (lf 1062950674377605176) (lf 974943) (lf 974943))) (node (node (lf 87970662170760) (lf 123155772080156) (lf 87970662170760) (lf 87970662170760)) (node (lf 1116998273120780456) (lf 1004406082137194534) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1843297) (lf 8707854071681992327180) (lf 1843297) (lf 1843297)) (lf 3522845)) (node (node (lf 103914386137229) (lf 116562057658446) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630279) (lf 860290895269298232) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 990882084149395492) (lf 15772246187) (lf 15772246187)) (lf 3211609)) (node (node (lf 819750800968704134) (lf 860277697908342792) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1071978770998018190) (lf 115455096930384) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980418773) (lf 828760191729549360) (lf 16980418773) (lf 16980418773)) (lf 8264843985735028801552)))) (node (node (node (node (lf 1138821) (lf 7822203192758487072784) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 122604673957896) (lf 57727112224777) (lf 57727112224777)) (node (lf 12470512453668972421138) (lf 129757338239080) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 2039929) (lf 909834881834975280) (lf 2039929) (lf 2039929))) (node (node (lf 11476885643) (lf 117659421818926) (lf 11476885643) (lf 11476885643)) (node (lf 133053390676114) (lf 990896931314827284) (lf 133053390676114) (lf 133053390676114)) (node (lf 9224371956933029675162) (lf 7231871351402665394188) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067569) (lf 909834883848290372) (lf 8658067569) (lf 8658067569))) (node (node (lf 117108525670533) (lf 105564391079976) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548349) (lf 122606955659306) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 7231952420594004721684) (lf 1990887) (lf 1990887)) (lf 3359023)) (node (node (lf 1319063) (lf 8855364992568851546158) (lf 1319063) (lf 1319063)) (node (lf 6107553867) (lf 1004418178241675324) (lf 6107553867) (lf 6107553867)) (node (lf 16175194319) (lf 8707773020082839044132) (lf 16175194319) (lf 16175194319)) (lf 3309929))) (node (node (node (lf 4630814725) (lf 9298113855443775946768) (lf 4630814725) (lf 4630814725)) (node (lf 32438747488267) (lf 860280996711710732) (lf 32438747488267) (lf 32438747488267)) (node (lf 5704933445) (lf 738665111048454152) (lf 5704933445) (lf 5704933445)) (node (lf 16846315707) (lf 6979977264) (lf 16846315707) (lf 16846315707))) (node (node (lf 3154255887) (lf 131954281152576) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855654) (lf 1004406082002976804) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057693) (lf 6936777489418304241676) (lf 68725987057693) (lf 68725987057693)) (node (lf 17248952545) (lf 8707854105766852788298) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269787) (lf 8265105207707556298792) (lf 1269787) (lf 1269787)) (node (lf 138551351550138) (lf 6375997488) (lf 138551351550138) (lf 138551351550138)) (node (lf 1892455) (lf 8707745989688981749780) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 6509830173) (lf 8855446067257749012544) (lf 6509830173) (lf 6509830173)) (node (lf 6241738821) (lf 122608700686404) (lf 6241738821) (lf 6241738821)) (node (lf 111225898279995991999184976) (lf 828753596270444582) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3375485))) (node (node (node (lf 79187223900077411688054791) (lf 113260167282716) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 96218744414351) (lf 122604942393356) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295802005) (lf 801715507442368520) (lf 14295802005) (lf 14295802005)) (node (lf 17249050845) (lf 7453367412465659838520) (lf 17249050845) (lf 17249050845))) (node (node (lf 44531361882121) (lf 136353804124246) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953558569) (lf 90166933577764) (lf 35737953558569) (lf 35737953558569)) (node (lf 9298167940976811344028) (lf 882782499758440460) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3178765)) (node (node (lf 18143888187405) (lf 116560715481146) (lf 18143888187405) (lf 18143888187405)) (node (lf 96718788228421268019740704) (lf 1004411580500721714) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1925227) (lf 747687703466000420) (lf 1925227) (lf 1925227)) (lf 3342663)) (node (node (lf 15302172804) (lf 9298167937122211463254) (lf 15302172804) (lf 15302172804)) (node (lf 12249124504285802479628) (lf 1062972120894373958) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1990835) (lf 990883184466690086) (lf 1990835) (lf 1990835)) (lf 116557896908816))) (node (node (node (lf 11342520455) (lf 131952670539816) (lf 11342520455) (lf 11342520455)) (node (lf 62126769446953) (lf 1004400583371014164) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120967253) (lf 6936642381429482881036) (lf 8120967253) (lf 8120967253)) (node (lf 2105591) (lf 1062950674377801784) (lf 2105591) (lf 2105591))) (node (node (lf 5570207763) (lf 7084333436405832597532) (lf 5570207763) (lf 5570207763)) (node (lf 136352328261800) (lf 1004413778718703654) (lf 136352328261800) (lf 136352328261800)) (node (lf 140752589668572) (lf 6936714443421567451156) (lf 140752589668572) (lf 140752589668572)) (lf 3490079)) (node (node (lf 6936696433977169445004) (lf 131955623329876) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1468229558850871302) (lf 891817741928415288) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 8389533805) (lf 7231952429390097743908) (lf 8389533805) (lf 8389533805)) (lf 3318163)) (node (node (lf 1035927981531652230) (lf 860280996443275272) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465169) (lf 12818645072) (lf 5436465169) (lf 5436465169)) (node (lf 136355684057300) (lf 97861903990832) (lf 136355684057300) (lf 136355684057300)) (lf 6420223621556246741008)))) (node (node (node (node (lf 1204363) (lf 7084387473004291375120) (lf 1204363) (lf 1204363)) (node (lf 57728185999369) (lf 990896930509520904) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605361361107) (lf 630578717843881992) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130745) (lf 107759119401008) (lf 16712130745) (lf 16712130745))) (node (node (lf 1155085) (lf 105565330604086) (lf 1155085) (lf 1155085)) (node (lf 3825623061) (lf 1062954525352886292) (lf 3825623061) (lf 3825623061)) (node (lf 53332555817045) (lf 7231889365801174908940) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658034785) (lf 1062957271447371844) (lf 8658034785) (lf 8658034785))) (node (node (lf 116558232961156) (lf 131952670539816) (lf 116558232961156) (lf 116558232961156)) (node (lf 4094124061) (lf 105015306240048) (lf 4094124061) (lf 4094124061)) (node (lf 7315726437) (lf 8117396136133673811988) (lf 7315726437) (lf 7315726437)) (lf 3244337)) (node (node (lf 1269911) (lf 7822257256844736544822) (lf 1269911) (lf 1269911)) (node (lf 129207314800843) (lf 891820491177246788) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 945846088681275428) (lf 16040911055) (lf 16040911055)) (lf 3441009))) (node (node (node (lf 13221568645) (lf 9298122862643030704144) (lf 13221568645) (lf 13221568645)) (node (lf 102816082649227) (lf 1004400582834143244) (lf 102816082649227) (lf 102816082649227)) (node (lf 6241820741) (lf 747672308155727880) (lf 6241820741) (lf 6241820741)) (node (lf 2072701) (lf 120953259130928) (lf 2072701) (lf 2072701))) (node (node (lf 9731956871) (lf 119860592590926) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957911) (lf 1004411579561197604) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709890978005) (lf 7453313345080875483148) (lf 123709890978005) (lf 123709890978005)) (node (lf 3187075) (lf 120953259130960) (lf 3187075) (lf 3187075))) (node (node (lf 3959644171) (lf 102266258800686) (lf 3959644171) (lf 3959644171)) (node (lf 532543) (lf 120959097602096) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 8707773011286746021908) (lf 6912794663) (lf 6912794663)) (lf 3506497)) (node (node (lf 10805813393) (lf 8265105228598277226574) (lf 10805813393) (lf 10805813393)) (node (lf 6241738765) (lf 909835989198389318) (lf 6241738765) (lf 6241738765)) (node (lf 140753663541484) (lf 882796791798988838) (lf 140753663541484) (lf 140753663541484)) (lf 3473789))) (node (node (node (lf 13355786375) (lf 123155772080156) (lf 13355786375) (lf 13355786375)) (node (lf 855780147877691534) (lf 122604942589964) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5839151127) (lf 828737105206640648) (lf 5839151127) (lf 5839151127)) (node (lf 16980484317) (lf 882806689014251576) (lf 16980484317) (lf 16980484317))) (node (node (lf 82209907429036952849072140) (lf 131956428636256) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120705081) (lf 1004396186532397094) (lf 8120705081) (lf 8120705081)) (node (lf 794719) (lf 909804097522712588) (lf 794719) (lf 794719)) (lf 3522833)) (node (node (lf 51131384569869) (lf 113262583201856) (lf 51131384569869) (lf 51131384569869)) (node (lf 9445602264933595545760) (lf 1004418177570586674) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040960235) (lf 8707610890496253411364) (lf 16040960235) (lf 16040960235)) (lf 3408207)) (node (node (lf 10847144907794660253702) (lf 9298240000213807661152) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 100949364644900102929432590) (lf 1004418179181199434) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315699) (lf 7453367404769078444074) (lf 16846315699) (lf 16846315699)) (lf 131951059927056))) (node (node (node (lf 11342585993) (lf 1523770) (lf 11342585993) (lf 11342585993)) (node (lf 11216124835161333678120) (lf 1004406080929234964) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1794139) (lf 666609717644263436) (lf 1794139) (lf 1794139)) (node (lf 2056439) (lf 8117459208518689669180) (lf 2056439) (lf 2056439))) (node (node (lf 12013707411) (lf 8043645193033766928412) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 1004423674323501094) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140752589668512) (lf 765693305882492948) (lf 140752589668512) (lf 140752589668512)) (lf 3227941)) (node (node (lf 8117414155484147122316) (lf 131956025983066) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13893165191) (lf 945860937456959544) (lf 13893165191) (lf 13893165191)) (node (lf 1135039063399416036) (lf 828752498369429540) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3473761)) (node (node (lf 22542605918217) (lf 1004400582565707784) (lf 22542605918217) (lf 22542605918217)) (node (lf 7584096337) (lf 129757338239056) (lf 7584096337) (lf 7584096337)) (node (lf 7986896951) (lf 882806686598234160) (lf 7986896951) (lf 7986896951)) (lf 8855193839290336739344))))) (node (node (node (node (node (lf 90117) (lf 116557896908816) (lf 90117) (lf 90117)) (node (lf 57728185999399) (lf 882810539452432392) (lf 57728185999399) (lf 57728185999399)) (node (lf 63228026200147) (lf 122609640210514) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712130743) (lf 101162049536048) (lf 16712130743) (lf 16712130743))) (node (node (lf 5033517067) (lf 1785946) (lf 5033517067) (lf 5033517067)) (node (lf 7718002739) (lf 1004411578487455764) (lf 7718002739) (lf 7718002739)) (node (lf 121510733439179) (lf 6936714439023520940044) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023647) (lf 1062952873400860732) (lf 2023647) (lf 2023647))) (node (node (lf 14161240211) (lf 8043744272225569259548) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 860285396771553322) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 891794094777827348) (lf 942183) (lf 942183)) (lf 3227943)) (node (node (lf 778273) (lf 7084387489496965791790) (lf 778273) (lf 778273)) (node (lf 13356277897) (lf 1062954527768805432) (lf 13356277897) (lf 13356277897)) (node (lf 138554573168868) (lf 882795692287361060) (lf 138554573168868) (lf 138554573168868)) (lf 3195235))) (node (node (node (lf 2483101701) (lf 8855301925681393827856) (lf 2483101701) (lf 2483101701)) (node (lf 828755251310133384) (lf 1062972116733624328) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1089990970954121427) (lf 6051198663690790535176) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 8389615675) (lf 111056043720752) (lf 8389615675) (lf 8389615675))) (node (node (lf 702640716170477700) (lf 116560715481146) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4094107669) (lf 105014366699556) (lf 4094107669) (lf 4094107669)) (node (lf 6241869853) (lf 846753699786522636) (lf 6241869853) (lf 6241869853)) (node (lf 17249050873) (lf 108858631127110) (lf 17249050873) (lf 17249050873))) (node (node (lf 5838921751) (lf 8855220874082240544808) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311901) (lf 107764957872176) (lf 68723839311901) (lf 68723839311901)) (node (lf 6778560549) (lf 846758099175309332) (lf 6778560549) (lf 6778560549)) (lf 3424567)) (node (node (lf 1564823) (lf 8265069192104676802624) (lf 1564823) (lf 1564823)) (node (lf 128656686538890) (lf 107758515519556) (lf 128656686538890) (lf 128656686538890)) (node (lf 62129856946281) (lf 846767993437683750) (lf 62129856946281) (lf 62129856946281)) (lf 3539315))) (node (node (node (lf 13221666949) (lf 9150593946049359642640) (lf 13221666949) (lf 13221666949)) (node (lf 128654538793098) (lf 882810539720867852) (lf 128654538793098) (lf 128654538793098)) (node (lf 121510330785941) (lf 828737101985349640) (lf 121510330785941) (lf 121510330785941)) (node (lf 14020102025498287898684) (lf 8117414167024857743410) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 11745222791) (lf 117661971955796) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418983) (lf 122606553006116) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766813) (lf 8707691942095406694412) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326211) (lf 1062964968028962898) (lf 3326211) (lf 3326211))) (node (node (lf 14698127515) (lf 136351119769646) (lf 14698127515) (lf 14698127515)) (node (lf 1564859) (lf 860288695843356722) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 8707809040083765051412) (lf 15503777959) (lf 15503777959)) (lf 3260741)) (node (node (lf 15101075617) (lf 8265123246295321624660) (lf 15101075617) (lf 15101075617)) (node (lf 7315628113) (lf 1004418178912763974) (lf 7315628113) (lf 7315628113)) (node (lf 17181843692) (lf 8707773021182350671910) (lf 17181843692) (lf 17181843692)) (lf 3408255))) (node (node (node (lf 13356032135) (lf 102265856147496) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622121) (lf 1004392886789505044) (lf 35737416622121) (lf 35737416622121)) (node (lf 999917328870719638) (lf 74773770665992) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1056863) (lf 8707773031077955321912) (lf 1056863) (lf 1056863))) (node (node (lf 720655664502898824) (lf 95667980976156) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 136901614297257) (lf 860288695038050342) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827035) (lf 1062926485121794060) (lf 1827035) (lf 1827035)) (lf 3375389)) (node (node (lf 103914386186381) (lf 131954281152576) (lf 103914386186381) (lf 103914386186381)) (node (lf 15369674949) (lf 122607492726834) (lf 15369674949) (lf 15369674949)) (node (lf 16040943787) (lf 846766893926055972) (lf 16040943787) (lf 16040943787)) (lf 3195219)) (node (node (lf 127005875314855) (lf 1004379691844468744) (lf 127005875314855) (lf 127005875314855)) (node (lf 1071978770998051014) (lf 1062960575552520266) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980582629) (lf 8707773023381373927466) (lf 16980582629) (lf 16980582629)) (lf 7084252365015470014480)))) (node (node (node (node (lf 155659) (lf 138548129792016) (lf 155659) (lf 155659)) (node (lf 57727649128485) (lf 909832137216704520) (lf 57727649128485) (lf 57727649128485)) (node (lf 12470404365078758055954) (lf 1062970465587028060) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16577781943) (lf 990895278289027120) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624254603) (lf 2064508) (lf 13624254603) (lf 13624254603)) (node (lf 102266796662930) (lf 122605479264276) (lf 102266796662930) (lf 102266796662930)) (node (lf 120410684874907) (lf 738667311682322444) (lf 120410684874907) (lf 120410684874907)) (node (lf 1827007) (lf 891820483728162884) (lf 1827007) (lf 1827007))) (node (node (lf 5704491029) (lf 95668786282536) (lf 5704491029) (lf 5704491029)) (node (lf 9224227824150620029082) (lf 1004410480452206634) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925349) (lf 1062930883168043028) (lf 1925349) (lf 1925349)) (lf 3244331)) (node (node (lf 778263) (lf 7896071250339426730030) (lf 778263) (lf 778263)) (node (lf 1622152) (lf 1004411581171810364) (lf 1622152) (lf 1622152)) (node (lf 7449731119) (lf 909817290051633188) (lf 7449731119) (lf 7449731119)) (lf 3178857))) (node (node (node (lf 4630618117) (lf 9150512881256066826256) (lf 4630618117) (lf 4630618117)) (node (lf 101166412513416) (lf 1004392886252634124) (lf 101166412513416) (lf 101166412513416)) (node (lf 1089990970954113170) (lf 6125057697579801018376) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16980599003) (lf 1062960569982206000) (lf 16980599003) (lf 16980599003))) (node (node (lf 85771370446980) (lf 117660629778496) (lf 85771370446980) (lf 85771370446980)) (node (lf 1387141674337452052) (lf 860288694903832612) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 53332555767837) (lf 990868890009862156) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249018097) (lf 1062960569982255178) (lf 17249018097) (lf 17249018097))) (node (node (lf 14429642887) (lf 8855364989270316662824) (lf 14429642887) (lf 14429642887)) (node (lf 139100906021021) (lf 111063492804656) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876165) (lf 882786896194338836) (lf 1876165) (lf 1876165)) (lf 3391803)) (node (node (lf 8191210140627507527822) (lf 8265105220901695832128) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6241787979) (lf 1004423676336767044) (lf 6241787979) (lf 6241787979)) (node (lf 62129722499121) (lf 91266444820518) (lf 62129722499121) (lf 62129722499121)) (lf 3449251))) (node (node (node (lf 2617319431) (lf 1277980) (lf 2617319431) (lf 2617319431)) (node (lf 26941189349415) (lf 909832137485139980) (lf 26941189349415) (lf 26941189349415)) (node (lf 14832804037) (lf 990866690986606600) (lf 14832804037) (lf 14832804037)) (node (lf 139105067180253) (lf 1062947375842721842) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1187857) (lf 119861129461846) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 990896932388569124) (lf 1515577) (lf 1515577)) (node (lf 139103053717661) (lf 7453367388276404027404) (lf 139103053717661) (lf 139103053717661)) (lf 3260681)) (node (node (lf 14698111115) (lf 123157516910646) (lf 14698111115) (lf 14698111115)) (node (lf 35738222010417) (lf 882810542271004722) (lf 35738222010417) (lf 35738222010417)) (node (lf 13282160193960349040680) (lf 6789149506826970382372) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3211591)) (node (node (lf 11275640964) (lf 9298140915524447191126) (lf 11275640964) (lf 11275640964)) (node (lf 6241689613) (lf 108864469794886) (lf 6241689613) (lf 6241689613)) (node (lf 2023667) (lf 1062940778772955174) (lf 2023667) (lf 2023667)) (lf 1179664))) (node (node (node (lf 1188972292932182020) (lf 117659019165736) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 62126769446959) (lf 105013292957716) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510272597) (lf 6051198665889813790732) (lf 6510272597) (lf 6510272597)) (node (lf 909407) (lf 8117513249515194957880) (lf 909407) (lf 909407))) (node (node (lf 87970662154376) (lf 131951865233436) (lf 87970662154376) (lf 87970662154376)) (node (lf 136352328261814) (lf 882810541465698342) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321745) (lf 1062926485121990668) (lf 6510321745) (lf 6510321745)) (lf 3359007)) (node (node (lf 121506572181645) (lf 123159127523406) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834057990151) (lf 1004406083345154104) (lf 47834057990151) (lf 47834057990151)) (node (lf 9224444023324234301610) (lf 90166933192740) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277145)) (node (node (lf 1035927981531660455) (lf 1004392885984198664) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8781650092016033906830) (lf 122609640030288) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135043461781422292) (lf 846774590507466800) (lf 1135043461781422292) (lf 1135043461781422292)) (lf 8855139796094808195088)))) (node (node (node (node (lf 1204357) (lf 7895990169053459496976) (lf 1204357) (lf 1204357)) (node (lf 31339370061833) (lf 945860934235734024) (lf 31339370061833) (lf 31339370061833)) (node (lf 120410953392339) (lf 5460866824533992112136) (lf 120410953392339) (lf 120410953392339)) (node (lf 8658034793) (lf 107757508788272) (lf 8658034793) (lf 8658034793))) (node (node (lf 13624369291) (lf 123156980039726) (lf 13624369291) (lf 13624369291)) (node (lf 1089973376620322962) (lf 1004423673115541524) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9224371956933029609626) (lf 747674509326467084) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067553) (lf 8707773037675025088580) (lf 8658067553) (lf 8658067553))) (node (node (lf 85771907383428) (lf 113260972589096) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362575931) (lf 1004423674591936554) (lf 4362575931) (lf 4362575931)) (node (lf 1990891) (lf 7305739396888977145876) (lf 1990891) (lf 1990891)) (lf 3457327)) (node (node (lf 1319055) (lf 8855392014166615818286) (lf 1319055) (lf 1319055)) (node (lf 58829979639883) (lf 990896933999181884) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194287) (lf 990882084149657636) (lf 16175194287) (lf 16175194287)) (lf 3342697))) (node (node (node (lf 9463472261) (lf 8043744265628499492880) (lf 9463472261) (lf 9463472261)) (node (lf 1342104577880973322) (lf 105012756086796) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 5704933397) (lf 8117306057544056471560) (lf 5704933397) (lf 5704933397)) (node (lf 16846250203) (lf 129749620490288) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301739535) (lf 136352327729216) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 882810541331480612) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369941) (lf 801717706465624076) (lf 8389369941) (lf 8389369941)) (node (lf 17248952513) (lf 1062960569982451786) (lf 17248952513) (lf 17248952513))) (node (node (lf 3959660571) (lf 8855419032465845207080) (lf 3959660571) (lf 3959660571)) (node (lf 1135012671898730652) (lf 14965932080) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7449944167) (lf 909808493958610964) (lf 7449944167) (lf 7449944167)) (lf 3375425)) (node (node (lf 4362346513) (lf 9298239982621621616704) (lf 4362346513) (lf 4362346513)) (node (lf 7315480645) (lf 1062957277017636932) (lf 7315480645) (lf 7315480645)) (node (lf 111225898279995991999184944) (lf 8117396146029278461990) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3391869))) (node (node (node (lf 9597689991) (lf 116558702215196) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 1004418175020449804) (lf 131403384971431) (lf 131403384971431)) (node (lf 990909030104334484) (lf 7231952413996934955016) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17249050813) (lf 882806687403638840) (lf 17249050813) (lf 17249050813))) (node (node (lf 44533509398541) (lf 123159932829786) (lf 44533509398541) (lf 44533509398541)) (node (lf 66524816023607) (lf 122606553202724) (lf 66524816023607) (lf 66524816023607)) (node (lf 1135030266232520860) (lf 8707745985290935238668) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3293453)) (node (node (lf 33537050976269) (lf 123157785346106) (lf 33537050976269) (lf 33537050976269)) (node (lf 141300197728441) (lf 909832140035276850) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315742795) (lf 7748380198661611896868) (lf 7315742795) (lf 7315742795)) (lf 3162443)) (node (node (lf 1368103) (lf 9298239994716249522262) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 111057050402890) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 8707854085975643488294) (lf 16577880275) (lf 16577880275)) (lf 117657408552976))) (node (node (node (lf 92918464454789) (lf 136350717116456) (lf 92918464454789) (lf 92918464454789)) (node (lf 62125695639569) (lf 860288693830090772) (lf 62125695639569) (lf 62125695639569)) (node (lf 1549304248956272724) (lf 7231790286609372577804) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2105583) (lf 7453367414664683094076) (lf 2105583) (lf 2105583))) (node (node (lf 5570453523) (lf 8855220867485170778140) (lf 5570453523) (lf 5570453523)) (node (lf 1531963) (lf 122606687223846) (lf 1531963) (lf 1531963)) (node (lf 123709958095008) (lf 738671708118220820) (lf 123709958095008) (lf 123709958095008)) (lf 3522847)) (node (node (lf 8117288054694580748428) (lf 123159664394326) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1468229559387742214) (lf 1004411580903374904) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 13429788193594314408036) (lf 7453313358275015016484) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375457)) (node (node (lf 1384489) (lf 105012487651336) (lf 1384489) (lf 1384489)) (node (lf 62128917192783) (lf 6980100176) (lf 62128917192783) (lf 62128917192783)) (node (lf 138554707312852) (lf 97863514603568) (lf 138554707312852) (lf 138554707312852)) (lf 7084306408210998558736)))) (node (node (node (node (lf 80273610948740) (lf 8855274904083629555728) (lf 80273610948740) (lf 80273610948740)) (node (lf 101716168335525) (lf 1004423672310235144) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410819158163) (lf 6789032397843495747592) (lf 120410819158163) (lf 120410819158163)) (node (lf 17249018041) (lf 1062957271447273520) (lf 17249018041) (lf 17249018041))) (node (node (lf 1946296333) (lf 131953610063926) (lf 1946296333) (lf 1946296333)) (node (lf 4094058533) (lf 1062972117538930708) (lf 4094058533) (lf 4094058533)) (node (lf 6510321755) (lf 765688907835981836) (lf 6510321755) (lf 6510321755)) (node (lf 8658034753) (lf 8117513256112264724548) (lf 8658034753) (lf 8658034753))) (node (node (lf 954848892909928580) (lf 136350717116456) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8389107771) (lf 122607492284464) (lf 8389107771) (lf 8389107771)) (node (lf 7047258181) (lf 828743702276407316) (lf 7047258181) (lf 7047258181)) (lf 3375413)) (node (node (lf 1269903) (lf 7822284278442500816950) (lf 1269903) (lf 1269903)) (node (lf 129206509461643) (lf 1004411581708681284) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911023) (lf 990882084955062308) (lf 16040911023) (lf 16040911023)) (lf 3457393))) (node (node (node (lf 10000375941) (lf 8265123208911926280208) (lf 10000375941) (lf 10000375941)) (node (lf 129205167055019) (lf 860288693293219852) (lf 129205167055019) (lf 129205167055019)) (node (lf 6241820693) (lf 7231871349203642138632) (lf 6241820693) (lf 6241820693)) (node (lf 14020102025499227553884) (lf 1062970465587003440) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 11745239183) (lf 123159127523406) (lf 11745239183) (lf 11745239183)) (node (lf 135802102669491) (lf 909832139095752740) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218715) (lf 828739302619283468) (lf 139103322218715) (lf 139103322218715)) (node (lf 3195139) (lf 1062970465587003472) (lf 3195139) (lf 3195139))) (node (node (lf 6107389979) (lf 105564793733166) (lf 6107389979) (lf 6107389979)) (node (lf 516155) (lf 122610311200816) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 990873288056635412) (lf 16040911047) (lf 16040911047)) (lf 3522881)) (node (node (lf 12953329821) (lf 8855401038958056620110) (lf 12953329821) (lf 12953329821)) (node (lf 7315480589) (lf 909835982755938374) (lf 7315480589) (lf 7315480589)) (node (lf 140753663541484) (lf 882796793409601574) (lf 140753663541484) (lf 140753663541484)) (lf 3506557))) (node (node (node (lf 11208351879) (lf 131951865233436) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 1062954524816015372) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116164807) (lf 8707691939896383438856) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980484285) (lf 8707746009480191049784) (lf 16980484285) (lf 16980484285))) (node (node (lf 82209907429036952849072136) (lf 136354475212896) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639529) (lf 105014500917286) (lf 8120639529) (lf 8120639529)) (node (lf 778331) (lf 8707773006888699510796) (lf 778331) (lf 778331)) (lf 3178773)) (node (node (lf 85837127537679366701088780) (lf 116561118134336) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1153027620231151776) (lf 990896933328093234) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16846266603) (lf 765702101975515172) (lf 16846266603) (lf 16846266603)) (lf 3457359)) (node (node (lf 10847144912192706764806) (lf 122604673818632) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 131405532717255) (lf 1004423676739420234) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 882798990822244394) (lf 16309182643) (lf 16309182643)) (lf 136349106503696))) (node (node (node (lf 756683911430455428) (lf 1572928) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11216124826914795094032) (lf 882810540257738772) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51133398278219) (lf 8707529812508821061644) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056431) (lf 909830484191166524) (lf 2056431) (lf 2056431))) (node (node (lf 14161191059) (lf 8855301932278463594524) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648939) (lf 105014501376038) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 801722100888240148) (lf 843877) (lf 843877)) (lf 3309861)) (node (node (lf 8117414157133615890572) (lf 131956428636256) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15503909063) (lf 1004418177973239864) (lf 15503909063) (lf 15503909063)) (node (lf 1135039063399416036) (lf 8707691955289546227748) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490145)) (node (node (lf 57727112241189) (lf 860288693024784392) (lf 57727112241189) (lf 57727112241189)) (node (lf 6510223377) (lf 990907379560972370) (lf 6510223377) (lf 6510223377)) (node (lf 7986667575) (lf 891813885987192880) (lf 7986667575) (lf 7986667575)) (lf 95667175669776))))) (node (node (node (node (node (lf 155653) (lf 123154966773776) (lf 155653) (lf 155653)) (node (lf 57727112241161) (lf 1004410478170505224) (lf 57727112241161) (lf 57727112241161)) (node (lf 63228026216531) (lf 1062972121699680338) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880279) (lf 1062950674377408560) (lf 16577880279) (lf 16577880279))) (node (node (lf 9597722763) (lf 1835104) (lf 9597722763) (lf 9597722763)) (node (lf 102816619585683) (lf 909832138022010900) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139083) (lf 7231862344203410636812) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023615) (lf 990895279094595644) (lf 2023615) (lf 2023615))) (node (node (lf 14161436819) (lf 8265105201110486532124) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109979) (lf 860288695306485802) (lf 138001260109979) (lf 138001260109979)) (node (lf 942187) (lf 81369229557780) (lf 942187) (lf 942187)) (lf 3309863)) (node (node (lf 221207) (lf 8855274920576303972398) (lf 221207) (lf 221207)) (node (lf 1622212) (lf 1062972119954849848) (lf 1622212) (lf 1622212)) (node (lf 1957999) (lf 8117450188125295378468) (lf 1957999) (lf 1957999)) (lf 3228003))) (node (node (node (lf 4630585349) (lf 7896134284241535614992) (lf 4630585349) (lf 4630585349)) (node (lf 101166412513444) (lf 860268902083624972) (lf 101166412513444) (lf 101166412513444)) (node (lf 981902380739747986) (lf 666607514862911496) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8255135803) (lf 945866977925742640) (lf 8255135803) (lf 8255135803))) (node (node (lf 702640716170477700) (lf 117660227125306) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3825508373) (lf 122606552743972) (lf 3825508373) (lf 3825508373)) (node (lf 68725718605853) (lf 882782497342357516) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050865) (lf 1062958370958999622) (lf 17249050865) (lf 17249050865))) (node (node (lf 12282159251) (lf 8265006128515753967656) (lf 12282159251) (lf 12282159251)) (node (lf 8389107741) (lf 122608700391472) (lf 8389107741) (lf 8389107741)) (node (lf 1941733) (lf 8117414150532183326740) (lf 1941733) (lf 1941733)) (lf 3473719)) (node (node (lf 1826967) (lf 8855365002464456196160) (lf 1826967) (lf 1826967)) (node (lf 128657491845258) (lf 122608700489796) (lf 128657491845258) (lf 128657491845258)) (node (lf 62129856913457) (lf 882796790993518630) (lf 62129856913457) (lf 62129856913457)) (lf 3252619))) (node (node (node (lf 13221798021) (lf 9298167898639304491024) (lf 13221798021) (lf 13221798021)) (node (lf 128655344099466) (lf 882782499154460684) (lf 128655344099466) (lf 128655344099466)) (node (lf 14295916741) (lf 846751500763267080) (lf 14295916741) (lf 14295916741)) (node (lf 16980599021) (lf 882803388868755506) (lf 16980599021) (lf 16980599021))) (node (node (lf 13892706439) (lf 123159530176596) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925142) (lf 945860936114782244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218709) (lf 846753701128798220) (lf 139103322218709) (lf 139103322218709)) (node (lf 3457287) (lf 1062970465587101788) (lf 3457287) (lf 3457287))) (node (node (lf 12550627475) (lf 138550143057966) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 1004403883919212594) (lf 1564855) (lf 1564855)) (node (lf 1108016365720617126) (lf 8707854076080038838292) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3293509)) (node (node (lf 1008911880453062800) (lf 8855446078252865290324) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 6241787917) (lf 990900782491205702) (lf 6241787917) (lf 6241787917)) (node (lf 1990771) (lf 945847186716491814) (lf 1990771) (lf 1990771)) (lf 3473791))) (node (node (node (lf 1122313) (lf 105564391079976) (lf 1122313) (lf 1122313)) (node (lf 26941189333009) (lf 860278798225293332) (lf 26941189333009) (lf 26941189333009)) (node (lf 1108007568553951382) (lf 1062924286098538504) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007727) (lf 990893079265935416) (lf 1007727) (lf 1007727))) (node (node (lf 79724123619464) (lf 102265050841116) (lf 79724123619464) (lf 79724123619464)) (node (lf 136902151184553) (lf 1004403883113906214) (lf 136902151184553) (lf 136902151184553)) (node (lf 1827031) (lf 8707809035685718540300) (lf 1827031) (lf 1827031)) (lf 3391773)) (node (node (lf 88521223348365) (lf 136352327729216) (lf 88521223348365) (lf 88521223348365)) (node (lf 14295801989) (lf 1062954527366152242) (lf 14295801989) (lf 14295801989)) (node (lf 16846250187) (lf 882795691481890852) (lf 16846250187) (lf 16846250187)) (lf 3277139)) (node (node (lf 100617059360903) (lf 860268901815189512) (lf 100617059360903) (lf 100617059360903)) (node (lf 999912930287337614) (lf 1062960569982378058) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980582613) (lf 93465468338218) (lf 16980582613) (lf 16980582613)) (lf 7600761199080276983824)))) (node (node (node (node (lf 1161938600137375748) (lf 6862972500923845558288) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 31338833158153) (lf 1004413776705437704) (lf 31338833158153) (lf 31338833158153)) (node (lf 12470512451469814947858) (lf 1062972122370768988) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16577650871) (lf 103361072824368) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476787339) (lf 100067235512366) (lf 11476787339) (lf 11476787339)) (node (lf 133053390700723) (lf 945860935041040404) (lf 133053390700723) (lf 133053390700723)) (node (lf 9224371956933029675210) (lf 8707601870102859120652) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445859000902036996286) (lf 909834882237677636) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10182981046450943836164) (lf 100066832859176) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150619963546) (lf 891817740988891178) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990885) (lf 801722102901522452) (lf 1990885) (lf 1990885)) (lf 3309867)) (node (node (lf 86441664369572614215221262) (lf 8265006131814288850990) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1605768) (lf 1004413780195098684) (lf 1605768) (lf 1605768)) (node (lf 16175194347) (lf 8117477209723059650596) (lf 16175194347) (lf 16175194347)) (lf 3211625))) (node (node (node (lf 2483200005) (lf 7896161305839299887120) (lf 2483200005) (lf 2483200005)) (node (lf 101166412497032) (lf 860278797688422412) (lf 101166412497032) (lf 101166412497032)) (node (lf 1744981) (lf 738665108900970504) (lf 1744981) (lf 1744981)) (node (lf 16980598971) (lf 115454224498736) (lf 16980598971) (lf 16980598971))) (node (node (lf 85771571798148) (lf 119859653066816) (lf 85771571798148) (lf 85771571798148)) (node (lf 1499191) (lf 1004403882979688484) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 76972793659404) (lf 8389402717) (lf 8389402717)) (node (lf 17249018081) (lf 8707809069770579001418) (lf 17249018081) (lf 17249018081))) (node (node (lf 14429905047) (lf 8855392010868080934952) (lf 14429905047) (lf 14429905047)) (node (lf 139101174472861) (lf 122609103093808) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876133) (lf 7748515297854340235284) (lf 1876133) (lf 1876133)) (lf 3440955)) (node (node (lf 2214830097) (lf 8855401031261475225664) (lf 2214830097) (lf 2214830097)) (node (lf 7315529803) (lf 107764958167108) (lf 7315529803) (lf 7315529803)) (node (lf 70926084153393) (lf 1062940778772693030) (lf 70926084153393) (lf 70926084153393)) (lf 3187075))) (node (node (node (lf 4764803079) (lf 95667980976156) (lf 4764803079) (lf 4764803079)) (node (lf 91277957943850287122169870) (lf 1004413776973873164) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510330671253) (lf 74773770403848) (lf 121510330671253) (lf 121510330671253)) (node (lf 139105067180221) (lf 1062947375842918450) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 26939175854093) (lf 123159664394326) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362543159) (lf 1004423674189283364) (lf 4362543159) (lf 4362543159)) (node (lf 1135030266232520916) (lf 882782498147827724) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3293449)) (node (node (lf 14698373275) (lf 131953610063926) (lf 14698373275) (lf 14698373275)) (node (lf 96718788228421268288241696) (lf 1004410480989077554) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196222757368004648) (lf 7231871364596804927524) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3260743)) (node (node (lf 15302197413) (lf 8855446079352376918102) (lf 15302197413) (lf 15302197413)) (node (lf 7315431437) (lf 122608834904134) (lf 7315431437) (lf 7315431437)) (node (lf 2056435) (lf 945847188192903206) (lf 2056435) (lf 2056435)) (lf 105562780467216))) (node (node (node (lf 92918464454791) (lf 119858042454056) (lf 92918464454791) (lf 92918464454791)) (node (lf 62125695688721) (lf 122605479002132) (lf 62125695688721) (lf 62125695688721)) (node (lf 8120885333) (lf 666609713886167052) (lf 8120885333) (lf 8120885333)) (node (lf 115457138689183988937637950) (lf 8707809059874974351416) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1204243) (lf 138548935098396) (lf 1204243) (lf 1204243)) (node (lf 136351858475176) (lf 1004410480183771174) (lf 136351858475176) (lf 136351858475176)) (node (lf 106390194929471084095471648) (lf 6125057704176870785044) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3408159)) (node (node (lf 121508719730837) (lf 131955220676686) (lf 121508719730837) (lf 121508719730837)) (node (lf 1468229559387799623) (lf 882810542673657912) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1941613) (lf 1062939679261065252) (lf 1941613) (lf 1941613)) (lf 3359067)) (node (node (lf 1035923583082487942) (lf 860278797419986952) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6510223439) (lf 120952655151184) (lf 6510223439) (lf 6510223439)) (node (lf 138555110080740) (lf 882803388063301680) (lf 138555110080740) (lf 138555110080740)) (lf 9297861653864642740240)))) (node (node (node (node (lf 1138823) (lf 8264925050528321617936) (lf 1138823) (lf 1138823)) (node (lf 57728186064937) (lf 945830694914506760) (lf 57728186064937) (lf 57728186064937)) (node (lf 133605092925651) (lf 6051162634893771505672) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121032761) (lf 945863679390810160) (lf 8121032761) (lf 8121032761))) (node (node (lf 13624500363) (lf 131953073193006) (lf 13624500363) (lf 13624500363)) (node (lf 4094107699) (lf 105013293416468) (lf 4094107699) (lf 4094107699)) (node (lf 9224371956382669815962) (lf 747674510937079820) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067521) (lf 990899676335702084) (lf 8658067521) (lf 8658067521))) (node (node (lf 954848892909928580) (lf 116559507521576) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738222026781) (lf 105014769811498) (lf 35738222026781) (lf 35738222026781)) (node (lf 133056612319460) (lf 7453313349478921994260) (lf 133056612319460) (lf 133056612319460)) (lf 3506479)) (node (node (lf 1564833) (lf 8855401021365870575662) (lf 1564833) (lf 1564833)) (node (lf 50033081278475) (lf 105015977771068) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943823) (lf 90166933454884) (lf 16040943823) (lf 16040943823)) (lf 3244397))) (node (node (node (lf 10000343173) (lf 8265105194513416765456) (lf 10000343173) (lf 10000343173)) (node (lf 1342130966160039946) (lf 122604942131212) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 51132995625029) (lf 738665112659066888) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846250171) (lf 990907372917112880) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301985295) (lf 138551351017536) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 1004410480049553444) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241820701) (lf 8707664920497642422284) (lf 6241820701) (lf 6241820701)) (node (lf 17248821441) (lf 115455700910160) (lf 17248821441) (lf 17248821441))) (node (node (lf 6107144219) (lf 8855446054063609479208) (lf 6107144219) (lf 6107144219)) (node (lf 138551150198940) (lf 115461539381296) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047274567) (lf 7748542319452104507412) (lf 7047274567) (lf 7047274567)) (lf 3408193)) (node (node (lf 6509830161) (lf 8265096221399022469198) (lf 6509830161) (lf 6509830161)) (node (lf 5033730061) (lf 1062957271447494724) (lf 5033730061) (lf 5033730061)) (node (lf 111225898279995991998988336) (lf 828753597881057318) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3416479))) (node (node (node (lf 10134560903) (lf 117658213859356) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971407) (lf 1004423672578670604) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 7453313342881852227592) (lf 1761367) (lf 1761367)) (node (lf 141304224653533) (lf 7748515317645549535288) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 44533509398537) (lf 136354072559706) (lf 44533509398537) (lf 44533509398537)) (node (lf 66524279136297) (lf 1062954526426628132) (lf 66524279136297) (lf 66524279136297)) (node (lf 1135030266232471708) (lf 909804095912099852) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3457297)) (node (node (lf 51129237020685) (lf 131953878499386) (lf 51129237020685) (lf 51129237020685)) (node (lf 869299194305118368) (lf 97862910869554) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315742763) (lf 8117315080136474017828) (lf 7315742763) (lf 7315742763)) (lf 3391821)) (node (node (lf 30239724216359) (lf 9150593986731289870426) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535523139655) (lf 122609103142986) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880243) (lf 1062940778773151782) (lf 16577880243) (lf 16577880243)) (lf 119856431841296))) (node (node (node (lf 9731907717) (lf 1425454) (lf 9731907717) (lf 9731907717)) (node (lf 62126769446929) (lf 1004403881905946644) (lf 62126769446929) (lf 62126769446929)) (node (lf 189122443133012) (lf 7453151215494289850380) (lf 189122443133012) (lf 189122443133012)) (node (lf 2105567) (lf 882808886426894396) (lf 2105567) (lf 2105567))) (node (node (lf 10134659219) (lf 7084387479601361141788) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487979) (lf 1004418176765280294) (lf 33539064487979) (lf 33539064487979)) (node (lf 1153045214564941984) (lf 747678905225494548) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178789)) (node (node (lf 8117414157133615939732) (lf 131955757547606) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14430101703) (lf 1004413779926663224) (lf 14430101703) (lf 14430101703)) (node (lf 139104396091627) (lf 828752496758816804) (lf 139104396091627) (lf 139104396091627)) (lf 3408225)) (node (node (lf 26940786663461) (lf 122604673695752) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750412305) (lf 14966128720) (lf 53331750412305) (lf 53331750412305)) (node (lf 138555109966036) (lf 1062947375842476080) (lf 138555109966036) (lf 138555109966036)) (lf 7600815242275805528080)))) (node (node (node (node (lf 1089541) (lf 7822284257551779889168) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 105012488110088) (lf 92919941079177) (lf 92919941079177)) (node (lf 133605361377491) (lf 6936606350433440595976) (lf 133605361377491) (lf 133605361377491)) (node (lf 140754200477880) (lf 909835981346619440) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 9887580933094851559428) (lf 136351656640566) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4094058517) (lf 860278799299035172) (lf 4094058517) (lf 4094058517)) (node (lf 68725987057755) (lf 765688909446594572) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657969249) (lf 8707809066472044118084) (lf 8657969249) (lf 8657969249))) (node (node (lf 116558702747780) (lf 138549740404776) (lf 116558702747780) (lf 116558702747780)) (node (lf 68723570860061) (lf 105015708942384) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258149) (lf 8707691946493453205524) (lf 7047258149) (lf 7047258149)) (lf 3424565)) (node (node (lf 1564827) (lf 9298023804341949300790) (lf 1564827) (lf 1564827)) (node (lf 129207314768011) (lf 909834889686761540) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040714415) (lf 8707854084876131860516) (lf 16040714415) (lf 16040714415)) (lf 3482023))) (node (node (node (lf 11074117765) (lf 8855419019271705673744) (lf 11074117765) (lf 11074117765)) (node (lf 129204361715851) (lf 1004403881369075724) (lf 129204361715851) (lf 129204361715851)) (node (lf 5704818709) (lf 747672311913824264) (lf 5704818709) (lf 5704818709)) (node (lf 14020102025499227553852) (lf 129749620686896) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 13892722831) (lf 131955220676686) (lf 13892722831) (lf 13892722831)) (node (lf 101717107859607) (lf 1004413778584485924) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890977949) (lf 7748461250260765179916) (lf 123709890977949) (lf 123709890977949)) (node (lf 3219847) (lf 129749620686928) (lf 3219847) (lf 3219847))) (node (node (lf 10537361555) (lf 116559910174766) (lf 10537361555) (lf 10537361555)) (node (lf 516151) (lf 12818645040) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 81370840432660) (lf 16040911015) (lf 16040911015)) (lf 3547567)) (node (node (lf 15100813469) (lf 9150593980134220103758) (lf 15100813469) (lf 15100813469)) (node (lf 6241787973) (lf 1004413780866187334) (lf 6241787973) (lf 6241787973)) (node (lf 16175186156) (lf 8707745999584586399782) (lf 16175186156) (lf 16175186156)) (lf 3539325))) (node (node (node (lf 13355835527) (lf 136349911810076) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260750) (lf 1062926485121916940) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 118211661586583) (lf 846751502105542664) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980353213) (lf 891813886658396216) (lf 16980353213) (lf 16980353213))) (node (node (lf 79724190736521) (lf 138553498501216) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524816023593) (lf 122606686961702) (lf 66524816023593) (lf 66524816023593)) (node (lf 778327) (lf 945832893065330700) (lf 778327) (lf 778327)) (lf 3195157)) (node (node (lf 85837127663781805736280076) (lf 117660629778496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231119008) (lf 1004423675128807474) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906726091) (lf 765702103586127908) (lf 15906726091) (lf 15906726091)) (lf 3490127)) (node (node (lf 100617059377319) (lf 107764958093380) (lf 100617059377319) (lf 100617059377319)) (node (lf 113813078204559) (lf 111063493050442) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980582643) (lf 882798992432857130) (lf 16980582643) (lf 16980582643)) (lf 138548129792016))) (node (node (node (lf 1138699) (lf 1687630) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 882786897200971796) (lf 1466419) (lf 1466419)) (node (lf 67626206978075) (lf 6125057699778824273932) (lf 67626206978075) (lf 67626206978075)) (node (lf 2056415) (lf 945859281344397372) (lf 2056415) (lf 2056415))) (node (node (lf 12013723795) (lf 8043708243428550230044) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648923) (lf 1062954526560845862) (lf 103916399648923) (lf 103916399648923)) (node (lf 876645) (lf 828743699055116308) (lf 876645) (lf 876645)) (lf 3326245)) (node (node (lf 270363) (lf 136354475212896) (lf 270363) (lf 270363)) (node (lf 14430036103) (lf 990896933730746424) (lf 14430036103) (lf 14430036103)) (node (lf 131957302051044) (lf 846766895268331556) (lf 131957302051044) (lf 131957302051044)) (lf 3514795)) (node (node (lf 31339370061863) (lf 1004403881100640264) (lf 31339370061863) (lf 31339370061863)) (node (lf 7583965201) (lf 1004423677276291154) (lf 7583965201) (lf 7583965201)) (node (lf 16712130803) (lf 909828284765110320) (lf 16712130803) (lf 16712130803)) (lf 102264245534736))))) (node (node (node (node (node (lf 90119) (lf 131951059927056) (lf 90119) (lf 90119)) (node (lf 31339370061861) (lf 891817738707189768) (lf 31339370061861) (lf 31339370061861)) (node (lf 50033618214931) (lf 120959097700444) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880247) (lf 891816085010481200) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403029131) (lf 1966192) (lf 10403029131) (lf 10403029131)) (node (lf 133603213631667) (lf 1004413777510744084) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733373595) (lf 7453223273088327909388) (lf 121510733373595) (lf 121510733373595)) (node (lf 1958111) (lf 8707854098070271393852) (lf 1958111) (lf 1958111))) (node (node (lf 7748434236364146507923) (lf 8855419025868775440412) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010609527555859234970) (lf 860290894329774122) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1594336947366314084) (lf 990873288056373268) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3162411)) (node (node (lf 221199) (lf 7600923345159537033262) (lf 221199) (lf 221199)) (node (lf 13289160840) (lf 882810542942093372) (lf 13289160840) (lf 13289160840)) (node (lf 7584211023) (lf 882795693897973796) (lf 7584211023) (lf 7584211023)) (lf 3309923))) (node (node (node (lf 1409392645) (lf 8265069165716397735952) (lf 1409392645) (lf 1409392645)) (node (lf 92919873962120) (lf 1004384090159480844) (lf 92919873962120) (lf 92919873962120)) (node (lf 1089988771796639890) (lf 6789068426640514777096) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16980599027) (lf 990902974870536240) (lf 16980599027) (lf 16980599027))) (node (node (lf 79174300680324) (lf 113262583201856) (lf 79174300680324) (lf 79174300680324)) (node (lf 4093943829) (lf 860285396368900132) (lf 4093943829) (lf 4093943829)) (node (lf 6510321749) (lf 909804095509233676) (lf 6510321749) (lf 6510321749)) (node (lf 17249050849) (lf 990902974870585418) (lf 17249050849) (lf 17249050849))) (node (node (lf 14429642899) (lf 8855301938875533361192) (lf 14429642899) (lf 14429642899)) (node (lf 106115557187741) (lf 108864469516336) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906676933) (lf 8707709960891962720276) (lf 15906676933) (lf 15906676933)) (lf 3522871)) (node (node (lf 1564815) (lf 8855392024062220468288) (lf 1564815) (lf 1564815)) (node (lf 1053962173398212746) (lf 1004418178778546244) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 62129722695761) (lf 909818389160394790) (lf 62129722695761) (lf 62129722695761)) (lf 3375481))) (node (node (node (lf 7231862348606289805445) (lf 9298239956233342550032) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1053944579064422538) (lf 1004410478438940684) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 117112149942421) (lf 882780298319101960) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980599005) (lf 990889780731052082) (lf 16980599005) (lf 16980599005))) (node (node (lf 13892968591) (lf 131955623329876) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651826838) (lf 945846088077295652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890928797) (lf 8117414146134136815628) (lf 123709890928797) (lf 123709890928797)) (lf 3178761)) (node (node (lf 14698111123) (lf 105565330604086) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 860290894866645042) (lf 1564847) (lf 1564847)) (node (lf 66528037642281) (lf 1062930883168501780) (lf 66528037642281) (lf 66528037642281)) (lf 3342661)) (node (node (lf 1351717) (lf 8265123247394833252438) (lf 1351717) (lf 1351717)) (node (lf 7315529741) (lf 990900776048754758) (lf 7315529741) (lf 7315529741)) (node (lf 7718199347) (lf 990883183661285414) (lf 7718199347) (lf 7718199347)) (lf 3539327))) (node (node (node (lf 9740061023700435124228) (lf 113260972589096) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62125695688745) (lf 1004393986301149204) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553853078) (lf 990866691792273416) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007711) (lf 101162049732664) (lf 1007711) (lf 1007711))) (node (node (lf 87970662170764) (lf 105563585773596) (lf 87970662170764) (lf 87970662170764)) (node (lf 105565532897448) (lf 860290894061338662) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827023) (lf 990868890815528972) (lf 1827023) (lf 1827023)) (lf 3490077)) (node (node (lf 103914654638221) (lf 138551351017536) (lf 103914654638221) (lf 103914654638221)) (node (lf 125358554259588) (lf 1062972119552196658) (lf 125358554259588) (lf 125358554259588)) (node (lf 16846250155) (lf 90165322580004) (lf 16846250155) (lf 16846250155)) (lf 3178841)) (node (node (lf 127005875364007) (lf 1004384089891045384) (lf 127005875364007) (lf 127005875364007)) (node (lf 1071978770998050958) (lf 1062972121162809418) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16711983317) (lf 1062942977796210730) (lf 16711983317) (lf 16711983317)) (lf 8043483056850111528976)))) (node (node (node (node (lf 1106053) (lf 7084333429808762830864) (lf 1106053) (lf 1106053)) (node (lf 57728185999397) (lf 74773166686216) (lf 57728185999397) (lf 57728185999397)) (node (lf 12470512453668838203410) (lf 129755190755432) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 9150697582724241866934) (lf 1062952873400696880) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13624270987) (lf 105564793733166) (lf 13624270987) (lf 13624270987)) (node (lf 133053122240658) (lf 945837291984273428) (lf 133053122240658) (lf 133053122240658)) (node (lf 8191345281055680184474) (lf 747674507178983436) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067577) (lf 8117477227315245695044) (lf 8658067577) (lf 8658067577))) (node (node (lf 117108525670547) (lf 102265856147496) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227823600260169882) (lf 1004411579963850794) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 8117369114535909539860) (lf 1925351) (lf 1925351)) (lf 3326251)) (node (node (lf 1319067) (lf 8855301942174068244526) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 945860937725395004) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 909817291662245924) (lf 16175194343) (lf 16175194343)) (lf 3260777))) (node (node (node (lf 4630683653) (lf 8855391997673941401616) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 1004393985764278284) (lf 1400875) (lf 1400875)) (node (lf 6241820755) (lf 6789140484234552836104) (lf 6241820755) (lf 6241820755)) (node (lf 16846315739) (lf 120952453726256) (lf 16846315739) (lf 16846315739))) (node (node (lf 1171471) (lf 123158187999296) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 860290893927120932) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321693) (lf 1062926485121531916) (lf 6510321693) (lf 6510321693)) (node (lf 17249018049) (lf 990902975675990090) (lf 17249018049) (lf 17249018049))) (node (node (lf 963870385950048390) (lf 8043744278822639026216) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105565801365660) (lf 12818448432) (lf 105565801365660) (lf 105565801365660)) (node (lf 15369543845) (lf 8117450179329202356244) (lf 15369543845) (lf 15369543845)) (lf 3522875)) (node (node (lf 4362346525) (lf 8855419045659984740416) (lf 4362346525) (lf 4362346525)) (node (lf 5436432397) (lf 107759119622212) (lf 5436432397) (lf 5436432397)) (node (lf 62129454063665) (lf 801732000116785190) (lf 62129454063665) (lf 62129454063665)) (lf 3219847))) (node (node (node (lf 4765048839) (lf 105563585773596) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943850287122137102) (lf 76972189941772) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832803989) (lf 1062924286098276360) (lf 14832803989) (lf 14832803989)) (node (lf 17249050861) (lf 846777890384609336) (lf 17249050861) (lf 17249050861))) (node (node (lf 26939175837705) (lf 131955757547606) (lf 26939175837705) (lf 26939175837705)) (node (lf 8120639543) (lf 105014367158308) (lf 8120639543) (lf 8120639543)) (node (lf 1008927827197329564) (lf 8117450174931155845132) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3326217)) (node (node (lf 1286173) (lf 105565599039546) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288176160) (lf 891817741525762098) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 13282196226605860028456) (lf 7453232293481722200100) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3293511)) (node (node (lf 125355601207428) (lf 9150593984532266614870) (lf 125355601207428) (lf 125355601207428)) (node (lf 7315628045) (lf 1062958376529264710) (lf 7315628045) (lf 7315628045)) (node (lf 1990867) (lf 8707809049979369701414) (lf 1990867) (lf 1990867)) (lf 113259361976336))) (node (node (node (lf 9731907719) (lf 123156577386536) (lf 9731907719) (lf 9731907719)) (node (lf 35737416572945) (lf 860285395295158292) (lf 35737416572945) (lf 35737416572945)) (node (lf 8120967255) (lf 6789068428839538032652) (lf 8120967255) (lf 8120967255)) (node (lf 2105595) (lf 8707854095871248138296) (lf 2105595) (lf 2105595))) (node (node (lf 3422724115) (lf 6862972507520915324956) (lf 3422724115) (lf 3422724115)) (node (lf 1116998273120780456) (lf 1004411579695415334) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 141302345474209) (lf 738671705970737172) (lf 141302345474209) (lf 141302345474209)) (lf 3473695)) (node (node (lf 121508719730829) (lf 123159530176596) (lf 121508719730829) (lf 121508719730829)) (node (lf 1468220762757849094) (lf 1004410481391730744) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 7584194667) (lf 801730898994544676) (lf 7584194667) (lf 7584194667)) (lf 3391835)) (node (node (lf 1035927981128999046) (lf 1004393985495842824) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7583965263) (lf 122610311200848) (lf 7583965263) (lf 7583965263)) (node (lf 138555110080724) (lf 909824986230177840) (lf 138555110080724) (lf 138555110080724)) (lf 92368640737296)))) (node (node (node (node (lf 1204359) (lf 8855220860888101011472) (lf 1204359) (lf 1204359)) (node (lf 57727649128457) (lf 1004418174752014344) (lf 57727649128457) (lf 57727649128457)) (node (lf 118211795902611) (lf 6124949611188743929864) (lf 118211795902611) (lf 118211795902611)) (node (lf 13872528070710259417144) (lf 990899676335603760) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 7453250302387237781643) (lf 136351119769646) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825623077) (lf 122605479460884) (lf 3825623077) (lf 3825623077)) (node (lf 1810525) (lf 8707610877302113878028) (lf 1810525) (lf 1810525)) (node (lf 8658034801) (lf 107759119499332) (lf 8658034801) (lf 8658034801))) (node (node (lf 116558702747794) (lf 123156577386536) (lf 116558702747794) (lf 116558702747794)) (node (lf 68723839311931) (lf 1062954526829281322) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 828743700665794580) (lf 1876069) (lf 1876069)) (lf 3211569)) (node (node (lf 1826977) (lf 8855446057362144362542) (lf 1826977) (lf 1826977)) (node (lf 12175328519692063694858) (lf 122608163815484) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16040943791) (lf 1062939679261327396) (lf 16040943791) (lf 16040943791)) (lf 3285391))) (node (node (node (lf 11074084997) (lf 8855401004873196158992) (lf 11074084997) (lf 11074084997)) (node (lf 1342130966965346314) (lf 860285394758287372) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 46734814781461) (lf 8707601867903835865096) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846119099) (lf 1062964968028782640) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956875) (lf 117661569302606) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957927) (lf 891817740586237988) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369885) (lf 7231952416195958210572) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 1062964968028782672) (lf 3162371) (lf 3162371))) (node (node (lf 3959644179) (lf 100067235512366) (lf 3959644179) (lf 3959644179)) (node (lf 138551351550108) (lf 122609640030256) (lf 138551351550108) (lf 138551351550108)) (node (lf 7047274535) (lf 8117477200926966628372) (lf 7047274535) (lf 7047274535)) (lf 3440961)) (node (node (lf 6510092321) (lf 8043744299713359953998) (lf 6510092321) (lf 6510092321)) (node (lf 7315628107) (lf 1062972120760156228) (lf 7315628107) (lf 7315628107)) (node (lf 111225898279995991730552880) (lf 7453367402570055188518) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3441021))) (node (node (node (lf 11208302727) (lf 119857237147676) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 105012756545548) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839151175) (lf 828737103596027912) (lf 5839151175) (lf 5839151175)) (node (lf 141304224653501) (lf 8117450199120411656248) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 82209907356971112272592904) (lf 138553095848026) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4362543145) (lf 1062972118612672548) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 8117477196528920117260) (lf 1826911) (lf 1826911)) (lf 3490065)) (node (node (lf 51131384569877) (lf 138550948364346) (lf 51131384569877) (lf 51131384569877)) (node (lf 1153027620231151800) (lf 945860937054306354) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7181262891) (lf 747687705076613156) (lf 7181262891) (lf 7181262891)) (lf 3359055)) (node (node (lf 10847144912193109426215) (lf 9150666047623862812768) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 100949364644900102929465358) (lf 945866985240674378) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315731) (lf 828755795293700138) (lf 16846315731) (lf 16846315731)) (lf 123154966773776))) (node (node (node (lf 11342520453) (lf 1490998) (lf 11342520453) (lf 11342520453)) (node (lf 11215908654132681310224) (lf 860290892853379092) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 189124053745748) (lf 666609716033650700) (lf 189124053745748) (lf 189124053745748)) (node (lf 2105535) (lf 891816085681651772) (lf 2105535) (lf 2105535))) (node (node (lf 10403094675) (lf 8855274910680699322396) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665770) (lf 990896932522786854) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1153045214564941984) (lf 747678907372978196) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3195173)) (node (node (lf 8117414157133615939724) (lf 123159932829786) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15503843527) (lf 105015709139000) (lf 15503843527) (lf 15503843527)) (node (lf 139104396091621) (lf 8117396144929766834212) (lf 139104396091621) (lf 139104396091621)) (lf 3440993)) (node (node (lf 31338833174565) (lf 860285394489851912) (lf 31338833174565) (lf 31338833174565)) (node (lf 62127843434513) (lf 129749620613200) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147447) (lf 846777889042399280) (lf 8121147447) (lf 8121147447)) (lf 8264898028930557345808)))) (node (node (node (node (lf 872488965) (lf 7896071233846752313360) (lf 872488965) (lf 872488965)) (node (lf 101716168335497) (lf 74773770788872) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410953375891) (lf 630578721601978376) (lf 120410953375891) (lf 120410953375891)) (node (lf 2056315) (lf 108857020432432) (lf 2056315) (lf 2056315))) (node (node (lf 86321394720907) (lf 138550679928886) (lf 86321394720907) (lf 86321394720907)) (node (lf 3422855189) (lf 1004393987374891044) (lf 3422855189) (lf 3422855189)) (node (lf 51133398294557) (lf 8707628891700623392780) (lf 51133398294557) (lf 51133398294557)) (node (lf 8657969217) (lf 8707854102468317904964) (lf 8657969217) (lf 8657969217))) (node (node (lf 1237015) (lf 7084333443002902364200) (lf 1237015) (lf 1237015)) (node (lf 4362575901) (lf 105015977410608) (lf 4362575901) (lf 4362575901)) (node (lf 7315693637) (lf 7231970434992514236436) (lf 7315693637) (lf 7315693637)) (lf 3359031)) (node (node (lf 1826971) (lf 8855301948771138011194) (lf 1826971) (lf 1826971)) (node (lf 128657491869899) (lf 909834883244310596) (lf 128657491869899) (lf 128657491869899)) (node (lf 8855513644349823500462) (lf 1062939679261524004) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3506545))) (node (node (node (lf 13221601413) (lf 9298140877041540218896) (lf 13221601413) (lf 13221601413)) (node (lf 102266259726474) (lf 860290892316508172) (lf 102266259726474) (lf 102266259726474)) (node (lf 121510330785989) (lf 8707610875103090622472) (lf 121510330785989) (lf 121510330785989)) (node (lf 14020102025499227422780) (lf 828760193340211250) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 11745222795) (lf 136353267253326) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669479) (lf 105014366961700) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766869) (lf 8117396131735627300876) (lf 139103053766869) (lf 139103053766869)) (node (lf 3285391) (lf 990907373722501202) (lf 3285391) (lf 3285391))) (node (node (lf 10537361547) (lf 123156980039726) (lf 10537361547) (lf 10537361547)) (node (lf 516143) (lf 129755190755376) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 1062930883168305172) (lf 16577781959) (lf 16577781959)) (lf 3178821)) (node (node (lf 12953329809) (lf 8265105231896812109908) (lf 12953329809) (lf 12953329809)) (node (lf 7315529797) (lf 122608834707526) (lf 7315529797) (lf 7315529797)) (node (lf 140753663541484) (lf 909818389563260966) (lf 140753663541484) (lf 140753663541484)) (lf 3359103))) (node (node (node (lf 11208417415) (lf 1376296) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 1062972117002059788) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116066455) (lf 882780299124572168) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104127525053) (lf 909828285167910968) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88520417976457) (lf 136355548954736) (lf 88520417976457) (lf 88520417976457)) (node (lf 106115288719529) (lf 860285396503117862) (lf 106115288719529) (lf 106115288719529)) (node (lf 778319) (lf 990868890010124300) (lf 778319) (lf 778319)) (lf 3277077)) (node (node (lf 85837127663781805736230924) (lf 119859653066816) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 105015306682418) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 801730896981262372) (lf 15906726059) (lf 15906726059)) (lf 3539279)) (node (node (lf 96218610196615) (lf 129755190755423) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405532717199) (lf 111057654505546) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712098005) (lf 8707746001783609655338) (lf 16712098005) (lf 16712098005)) (lf 85771570872336))) (node (node (node (lf 2885787659) (lf 1736788) (lf 2885787659) (lf 2885787659)) (node (lf 3959873587) (lf 1004410478975811604) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961242) (lf 738667307924226060) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056383) (lf 990895278289190972) (lf 2056383) (lf 2056383))) (node (node (lf 14161207443) (lf 8265069172313467502620) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393267) (lf 1062972118746890278) (lf 138001394393267) (lf 138001394393267)) (node (lf 942181) (lf 846758097833033748) (lf 942181) (lf 942181)) (lf 3162407)) (node (node (lf 270359) (lf 136355548954736) (lf 270359) (lf 270359)) (node (lf 127008023109831) (lf 105015709335608) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554573168874) (lf 8117414159328276348964) (lf 138554573168874) (lf 138554573168874)) (lf 3539297)) (node (node (lf 26940786663433) (lf 860290892048072712) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192721) (lf 115461539561554) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130791) (lf 101160438923312) (lf 16712130791) (lf 16712130791)) (lf 105562780467216))))))
set_option maxRecDepth 524288 in
private def p26264 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b7e1a18ede88c31394230446389ca118a1abc34106ad0d661a0835886ab0d041aa449589c61252248c4e30921123e271848e8927138c24944f389c213ca278c4e109e113de27084f69fe714a47b64f7d8a5a3df27c6c1bb1f193c2e2728f0a9e1f0d147874eef80863bba7f8c5930b813fbe074805b03d93fb6019807a84bb07a40f7853d04b93fae07d811a9fd3096406180bb00f51bb6376818c9fcf14442f647238f561c8a7f2c05b03553f8e0a081709fc306ec1ad4fdf80b63f640f64fdd8a4e0d9a12bc68d04ae06aa7edc0630a860e027ecc0c3017e006a27ac4c509e9382e6838e0b02a632aa7ebc8990b713f561a380bb1e091ba639e86e8919b18b4184446d88e211b446648998b1e163428a47a9827a006a16ac7ab0f510b4e16a886505a6218216ac2d505ba22624d7c9a7135a10044d74fd380ae3f4601a807a8e1714bc3854fcb8bb63f2a7e7c4e50c120dec2334fcd89ca1b547df860908cd3f2e08284269f9315a428a430b86860c2a387c55500fe141c11a87890e621c3a7e3c04506cd227644e887305a222ca7e2c0fb08513f0e2a08fbe9f83005c03d4fbf80ae07ba7dec4e309ca108a2a0c5410a7a1a327ddc0fb084d3ee6316830a9f6f14d4026854d00d23ed63c886cd8ee21b327d9c0b1049d0c361a1830c9f630d0c316830c9f5f15a404a824484bf0d1c12f4fad8a5a07427d5c51b0a9908ce03f82329f53096c7d1c59b0b2e145223bc45708ed08de03f823689f31ac427c435d8d6a0d727d0cfa11f46333c1d98ce89f473e847d183b119a53e9e28d83609f4b086c16281f09f470edc7d0ccdb19ae0f246654f9f878a0f041d78e8e9f3b19e4337861c9f37085c0ff8c94987f30fc627820118d13e666d282051c313a7e1dc83b51d3d3e5e04182368e8b1dc43a24f958a5a17b27c8c03d03953b8601e81d08f0b149432d85ec8e231d1c370c7310dc11c2e02281ce8dab150c77045f98d5219822dbc3ff036a1a7426c8589067e02c417987730ef21f043ce86eb0e221efc36a879b1f22093c06c80db0b6a16dc1178537009601fc00f85550a3208dc386870b0ee21e9436087850e06003428381db024217e40c6866d0262187c1864f938d6a070c1ad4f918b120cfc13680b104993e3e05d80e69f1b0cb47c5c6a906b53e2634a834c9f0f136434e83ff09d93e160df835a9f071c1c37a4f819ebe1a8c3464f7f89ce13941c04f5983823d627bdc6b51ef503ae041823481cb03ac0c980e49efb01040e7480f84ce09c44074f7b89c2070c27c4f798a2a17742bc4f77820a10aa159c33d05653dd636487409e6f0ce479b4f7380ba031c1c04f71856e3b827b7c01b02520a241624f6d807a073a7b5c08b07413da60a1813f07413d9e2728583003604f40d54f658f821c427b1c4d909da056c7b0c7750dcb1ed43724f5f8c523d7631385149eb706fc7acc0bb01d102b62b0859e815302a400880ac9eaf022c1d14f559c660ecc7114f5386821abc170835c9ea33d4474c8f471d193d467a883b50766338a7a8ceab079a33527a7c565073e18bc28a4f4d86820d727a5c62b098619827a4c13509013d1e1dd83b319993d162c482670b6d3bee27380c71df53d0e04583a487cf097c1f3806307011066317841909213d067a08e990796338a7a0c3c9079e333279fcdcb079a324a79eccdf1d760f3474a4f3b8e721dee3be877a9e7306fc0744f37836e0d4279ac03b1dfe006a799c62502760be2798c3430c6a16343464f2f8bb60414147417b817606fc070417982f2063c0bd4f2d8a72013c1b94f2b83f23ca60e48f2780ce3c9637b86c98f5e1b22791c5930b7d3c8601d81129e3f03e478ec03b1e3705a40894f198422072278bc6b90e7d3c5610581c88f2b1e943ca4f1382ce037c0514f1182c606aa787c60d025a0b1208ac16b02293c362ec863705213c2e306812d08c91b7e3cb86de9e1316442df4f078326064412f8681058d3c162c9825e823b18ac2484117823a004c08b4f0389c213e22e1ceff022516f62de86730b853c062b4809507453bfe07b80f503553bf610d81ca9df716741f34ef9868e167412f4ef7868e09721f5c4e70b3a0faa77ac06100351d4e27383e68e9f1dc43a747498f5a1d4a35cc6b90e913bce000878d8a6e0762383c7ad0e0d000e00187658aaa08d22a9c5550aa6376235fc6bf0ec90dc629a83708d7b1af43c6474b8d7a1d2a778c52f03a11c063d787009ddf14ac228836684b30d1c12c4eed8e021ebc38446ff8f5a1bfa775c7a50e153ba629b854c9dcf1de4772c79d0da9160e093812b003515fe2c1850b0afd04a6094812500350d6e1a0835a9dc718ac0a184909dc3018c0f74edf864e06ec1ad434f86720d3a2fac0f9051d01ce0368073003517be2fa850d0bdd3b7676e8edf059e226276fc8b31dbb0b64166889c9db711c423588d09cab10bc21c8e549db316bc2d58e709daf03e476ac5d1051d3b4e0c8819902ed3b467688e57076a3982768c3b907963942767c193033605da766c2b705d53b2e33b866f02820c2a406c26b04ea2032744ce890b56169c7064e899c1e16bc7444e4d9d9637d42d78e4c9d9716ac2d38df29d93016c02f81aa9a8300fc1b34c238076046a60ac43108723502609cc151826007c0118c6a982730546118029182530560108027005a3052763c1b70699) (q (ReplayFast.packedGroup 6 0xfcc43e50dd9c7a31a41048d9e841b08346b550db8a460d8262cc6af1e99310e6218215040e367a621cd6d041e38f2617cc2f188635e41048e029887085c1088d60985f310c62c820b185d43662c184669e6b022479a50d7811202aa86ac12d0355434e7d087af1d1e0f3475840ff820603fc0d550d188de2152867c571123943364458571110d432e00780150155210e0de84c709e520ae865884307da20aa865c3fb07e226f20a0c343028206aa838c0c50b2241c2864c66f0b81431e2ce80c707d143161c18226a12f048c84b50c3811243062af8242a0bf0cac82f50bf82823ee285ec4510be142ee2e885f0a17300cc05150b788261192853d0a7028e0a2a85ac2b7044d42ce29285eca163012c0ed50998b3a4262853cf2f214e0a32857c567048942b60d883f90f5542ae3108640a15322743ba50a78bb21242852c75b0ef13cce13f8f32a13f048c84f50a381f20a2a850c12d08cd427e26e833b0bf609fc15987270f0d3e263498f88a13b097c0ef81e505d9426e7ec825ea133031c12f50978bf60aca84acefb1f5e3eca849c2910589424635a84f6a11f19bc339908d8926422e0cd8752a1070b7c7a686710ce6420a0afc10b02bd1ba6374815ca1131ba431f447f826a11fa843c19b0925421635e8506a107077412f81a1058d3ece0638fb2a1031af43a0507f807e3f727a4c0351e92006a83ecf4900f541ee0cd80e8a0f30de41f2500d836e40327acc0791eb13d567aa8e12a0ef142c28985f0a0eb14b40e65073806e14a40e8507186f20fa2837c375070941b60ae86e70e7141ae2c990698d4a1702833d03706c141960c98f02a0c70794142801a8bab175430750618d663e12264c6a709913d9e0508f66827f04f409f801a9f1706fc7c547598ede1d6282fc1411f61417609e810f02e9416e33886790cc141661da8e1aa0af181434650558722414e2c583d6a0a31754346504f83761acc1ad504d8b160932825c04103a141262a690478d7a1bda7a3c567048d3d162b880b10b123d1a772c5cb0be10d3e1918695069d1eae258869309d9036e3bc87971dca1dcc7b28273016216247a287ab040a036a2dbc26d0b6d41162af8240a0831a5482050438d661702820c34f0c821e2439a503f8d4a3c5281ec6b5037a13dc0b78f8ea07701e4074503984b2097c2cb8244a06f1bf43a344818c4a0e4424050358d4e3ffa819c129058d40c605a83d8a05f18dc24a502d80f2408a815c0791eb540a624a849308261352813c0b901d11ef61d18f508dd31ba43de502580f20392811c0bd01d1203e407815ca043015c0f64f899f1213b280fc6b11ffd407629481cc81c7066c071501b829a18dc249501986ea0f9280bc37507d2405634084669dc713942098ee2a02702ec77b44c989923ff2808c037039d403e05d8ff8a01b1a841a78f3b9e7613b2805c05300f5402670b83c11955401e0199005811602aa801c3bf19493d860ae8f6109d91e8639d87a0a003070427b4fff83823c0a7fec1bd09ed3fee276877b0f3d3fe62c98ef69f67167477b4fa98b16093a7d2c3b51b053e2632087890ee93de61028d6a86bb0d041ae4f6f837a3c0a7b1ce051bf20f346504f4980a601540d54f4781b216d436c87a09e8316441f44f3d802a01ea795c37508cd3c562c885c09e2700dc0e54f078b26096a763c72905f13a7e08285db052122763c48642901f026407245b7868616da1f3c34707cd095e1a382568f8f3e940f647c5868a3dba3e1c5251ef11f061a38fa88f7f06c47b147b580463caa3d9cf411e7913d627084f48f5f0eec74f47ad804a3e9a3d5c33f1f650b4e169889c8f4b09cc40747a386723e22075c55701d51e7626d8f488f370654783477d875a3d1a3b8c0331e251d7628e8f1486a30ce41a8424d867e0932276c4d909d90ad619e82b4849f0cfc12742b1867a0ac217bc33b05ed1cf619c8ec6869b0ce41a6448189b612021ebc4df07ad1b1639e86c48e771cf439d472f8e7a1cba393c73d0e4d1b6639e86d8831b1df40c646e78efa1b9a398c77d0eb91b5e3be86d6801b1cc400646fd8e621bf2367c7310d9d1b063b886c08da71dc436940518f3a01423cbc79d0f351d6e3ce875a8e271e74389471d8f561c723c4c7b50f651dbe3da876e8eab1ed43aa472b8f6a1caa3c0c7c10f011b0e3e086c28edb1f043b647578f821d5a394c7c10e511c7e3e0871e8ed71e5c3b547198f4a1c623b4c7af0ed11c5e3d787168de71eb437946b78f5a1ada3b0c7ad0ec119b63e2866c8f0f1f1c33647838f8619b23c0c7bf0cd917263d185c88a0f1e0c28346f38f02141a378c7890a0d1bbe3c38506831b1bc40c646eb8dde0632362c6f303191b0e375818c80a31b14028400d8d860032360c6c100191aee35d800c8d6f1adc0064ff7808611341b342f986760be223fc4db08fd0f6626f83d8982b10f460a48cd8686233208ec4e3023913e627084f886bb070c1ae4fb986863ee27b8c5431ee13e1e0da8f869e6f1a8479b4f978aae3e5a7c7c1bf1f1d3fd62ed8f769e670cec799441989c61062782c3471e093b8e2618ee284b70d1c12d4261868e0982246c4e309190f9627383e487c7139c1f143e989ce0fa2163c345058d0b261a282c8861f0d0c187430986860c22183c343060d11a6272846888cf1394233446589ca1192162c3450589) (ReplayFast.packedGroup 6 0x44a41a2834703d207ac8818049002a143c5038a0b07460f4c1b84abba2520d141a385310a6a07c402b8a068d9b140c8948345068e2acc4f48ab715aa440c02b853503e62a8c0f885a90a22152c3c586cd07662aea366c9e5154215545bc86f28a0744a41a18345068e140c0f9821103d207ac5598ab715aa012400a850f0a2214c41238aa10aaa0ecc55d83a307a60dc43a58b790a0d140e894850317322adc5e780312252072437d86f70d9a1af45dc85a9164d2ee61a283470a9614c40f886ef809201a2281ca9515662b541d98abb0a6a279455085550a061bbc2e28b798b8e2b141a2834707920f345658a2908822cae241808b08520e9400b850f03e1140e012804d0a052a560268a8d80462f02540c023143b1d1c37e81c88aaf0724026855693cb0d0c1a388d18ad2025412348a583921bdc59586bd105716a42a545578df6140e3668068801b14ac0064379a10a1532118d0470a9500364f6912903460d0c33b83450d0a0d1c1a0855706f2119c28181e903d6442c0248015002e143c28885310c3a091c14982d3160a2d0c5b889fb088a2de489c85c7085a0dcc3a8874d0d7e0034539844722362de2006c343068e0084077800d114a08c4448450393da155c1bc86852252068c233842d1dde20ac2818a1d088a112c5dc8a1313ca03c422b8a190a6a441c4fb85c7081a1d8c3a5836d07a64424505847b1195140e2ab8eef150207cc2168677032a11142258bb909ee2344010804d00d21b1c35c8761151a2ffc22b80f106e6140c2064a8d8a6a0dc41b983d308ae44245fd8bd716ee0e4423788d291a31a1489481a308ce0d141a08a95151a115c468861505d629ca540c04d03e610b41a18677068a1a1430885df0c3a1114146821b15022a545468a6f0a6a115c07985c706e610345e2c6bf0e992a06010804d00d21b2c3b5847716ae0a7c562482b93da44a433b81950d0a2f2c540844b09ee2f142ef861d1056086c55b4bc5a252112c5e28bb9068a0d045bb861505d62dc25bbc8d50936236a1bcc3790cee0d1434283412206087c5ee8b76a2732dc422b8b78a26f072437b86bd226744942a64bdd8c3a3b725e0c06916a71b24586c6f703912a161738b7e94d31bec0e4482b86860d1414f828d169d155e89483430d12069c1a283471f8e0d9c0078011002600740218039007e07a40f881f30a1e144429882470aae0fa41d1455786860d1414981a30d0a20ac542808114d22f745a98bcb161a2adc5a7851d0aae072423386f5084e1bcc2e38bc097bb0d0c1a2829303461a144f489f1143a27dc2ab851d08ce072421386f517ba284a534c343068a0a4c0d18685152a29845348a6f0a3a155c23381c9084e1bd45468bdd8b8e1bca5a9c04d06860d141498b53154e03bc35b86c700d12d4e0268343068a0a4c5a986b90d6e0dcc07880ef08aa109c5ab4b538dea072414f851d16bd0de689483430d12069c1a2834707d20de47e38367001e00440098043007e07c4287851107460a4c41583af150b2a1455d829f16a520ae5128a37053e28a21bcc379105644245dcc67f033a11142258490905719dc0ca844b09ee20ac1d5912917722f740d186890cee1a1423384eb088a2f5c2e08b2b08ae16bc4e65129868a0d1c5bec54300c607c2415c34510561b54881838a9057069c0ca903b180e19dc0ca84f706f21a148948a19043e18745be8615105544a6603819d0cfe124c33b819509ee1a242e08b3901aa16bc414884121ce20f2884c345068e0e7c1d0850f002a07c21bcc689034e0d141a383e906ee0de40f84afd8aba3d0a57dc01501492bae29a836c95cf120c7a145738b5215ca571c52b0896350256fc55d0af12b6e1a18347224d2a761a18347208929960b4832e93db44cc5758a9d13da28b62968ee093db2b6c5738afd14ca2bac54e91090d12069c33b8195145a2b7c571822113da038457d85bb019e16a44034adf86860d1414c8ade95cf0d0c1a09129066229945738343068a44da894ca6515d62a741a1834522522b9c89bc29d15bf441456f5129a26a0d0c0ca819d0682197c89451358a523b82899caeb153a44560208faca21b113c0b5811695ef006408c4aeba20e2b7c14f829b14ca2b9c88a8aeb06860d04886811695d705b40b48af7145a0f2c7778aeaa22b44541a2913186820baa897c16b184544b632c85eea257173c32c85f2a25305cc1975127811208fa892c61105d5448e29a804d06e5448633b86850c39447e29a8faaa23b171c88dc0f30819446601a8449222f03ec08c5115838e089488451138a56444601c8366a21f196c1984fc58b9e3f12885c34506820b9a884d10922162a72884d10715be0d141a08297221144362f28332a217441c56f834506823df4532829922130b9c571510786860d14882c5d10519440e1a283472203015c0f450ff86421e8a2fdc317024617ec13f82cd05661e8c38f8732a1fb1aac2dd50518bb2414287dc6230c8143e604d81ad02b943de2f085e91f4543d63398f02a1e7157c2bc50f183321252829c0b520a53bd60d580ff1de943be0a6863709213ff605b80b90035131e26386ad1ff943b6099862305f142460e19090a1d7182c16450e98d26127427650e789360e441f68ea6856b17ec09182b4a1cb06fc62cc2e518b1438e12f90390ce63b7a870c31d12a91e0e3958782a1bf))) (q (q (ReplayFast.packedGroup 6 0x302427084e316a62214441849910fd3cce7ed8c0308ae2f325a9c32d06562e040d286830bca17a42f08edd16a60b14087829096a7065c0cf8a9702e63b845a94bf1816a41325a9c2a515a51c46388810c904b11d43b487408f07138427284e70f0620d41f688248f070fec27084e509ce0fc44dc46258c4a1e0c799406b89ca220200fc01f019e2d4c0354a2f94b2146c5178f77210a2fc430a8a3d21460d843a386fd20ce072451550a38062009451589e317f708847be4bf1945e42147bb8a590a3619d43418bfb0f221d141b087ad0062278c5158ee922122fc41108a550c3a196422785eea10b10b4218842514a53dde52c81f31efa4212517ca2714b210f45178611005e146c1b087410d7a428c5fd4a2f944e00bc28d843d06c21d0435e835f145e2fec0f98f7714821e1480e85d114560a7c51c4a2f944e00bc28d843d06c21d0435e87470d9e1cfc37f835f0c2a28f45138f7714821e142e88a39053e28ac80e81f3145d3dde513911f144e139427182a7053a28ac51c85d11f2a19647bb8452a23f14942f885d1053a28e288dc6590999109627284e308493ef62e78fbca21f05c4267442581f61092884c5292021428e0f9901d210b28ac1058a34945f14a40e68221043628d44f18a2f0a6e012c281c54b0a06019a524ca491fb628ba833c52920953ba627184e717ff15741cf4bfb8a361394273911f14923f6c7748a2e97e30ec41e58a4c97af18dc0a6830c979f1aac30e4bcba102152a5e0c51b17731854101854c975b085c41540e3831e038a5ccc04f03b11cae39582f896b7157c2c04b478abe15f256ac55d07452b2e2b483a4958b14645958ab3a08e0722557c2fb05212a9e785828e95430adc0f74a998a6e42c2548c5350a9929ee38086ba94df2f142054a65856e0a3a51bc38100b20e32514c019015528960fa81c8934300c486d499b8502441c4d08a250536266a512ca6f054e2d1a4d0c281220e268451b829f144926861408a7b220e29dc4d08a6514522a441e48a9894f70a048838b4b053e29ea52dc3b314b529de1a18341221d299654c829f16c929861578b82933b03cc4ce4a29853e0f245ad49a186860d045cc499d8b8e103a4cdc29f14ed266632c85250be525462ae85808a0709b40ec42838a4a44aa140d107154e2b541408a61053a2aba140d107156628a45328ad5155e2aac553867f0cee0d141a0828305020c6c17a827f06262a844cd899d0a06113c330428195660a0c1408677032a2544224844f158a2b2c27b80f3156600341a1834506820b9c17581f30c22179456785371f561e2c3b0840f0942126c4d0495186862542141c03b085a10c421c8ac5159603ec08a428180760d0c1a285c705020a0c562844901f6266408d843902d62b2a4abc32312ad2b56559834306820cc432e865b15960f2456a4b9982de0cba5c9c50b0a2617aa532caa714522e4c530834306820a545328aae97270a645534b8f8dfe07625bcc0130032029a5b6c015014d2d5e009801901492d3e1a1834521452ce60fa81f71639140e1a183470abe140a595c5350b4e152a55dc6150a992ade2d7854a884f173c2134a8588a20462540c5cf0a2928860b480aa9433144c12349ed8062229683381c886e300941b08f7500cd003600689ed114a0dc2509c6cf00d1282e3088faa940f143c2c048a5914a08748814371801a0dc4503851d0a362aca503cbad0a462b3a1b8c00d06e227b24fbc90b04d224424f4c5250bd6144c2bc498984ea09b44c443d38aba3d5a1b8c3d306e1229689483888de318742f646cd8af2155e28985ec87a70d0c1a088a507a62acc5a5829b221e2e1a1e9c3d3114a2a9c3788aab06860d043668a61053a155a366c52522522adc36689e9009a0094567853503461a1423389f70cb22b2c21c83610e7e1ae41b98457158a173c501c0fb0892109a4fbd129156e1b344f4804d004a2b3c29a8a0313ee1cfc22486b9158a278622b83728de30d0c1a082950aaf443c55743d386860d041e9829b052e155c29286f106622782501c9f7085a0d824fbc345068e17cc28881f113e3003c00b811893c300c45b486cd13fe2a041b0842d086217cc2e78b8e8de300c432d865916d22e4c21c8361150227fc366c21f2205155e0f9910303e60d141a08a85041608444f943d3914a44a43668b5f07a607cc108910313ed0f4e01881c90a4a1bec37b87450d7a0d8488f842d0c2217c42f785cf0cb22d5c21a8b5a86e30dc41e99129068a0d1c36686f1114a2a9c5b280310aae07a40f981c903e614d437b86bd0a9616a458c45578062015c4fb82110aad22961a18345068e0a341458511002e07c2366c343068a1b32378c343068a44145a546cda20a2d3a1e9c343068a44145af437186e20f4c5d645038112091a1e9cc0f077e2fc21b8c5030d9a0dc45019103043e0a5c5b6437186e22884881821f052e2e0a1b8c3b30de227941b8855513e2440c10f829716090dc61d986f106e217142e383d28de300c455d8a0b220607cc45243d3868a0d1c1e981f303d207ac88180150a1e284c1d28483079228621e9c031068a0d1c1e98a1303921bec3a2836107920f342168a19165627821e9c03115760d141a3805703e2143c0e486f70d7a152c2d48b3507920f3459c8ae714650dc61d980311576141c378874b0dfa0dc40f981c886e3) (ReplayFast.packedGroup 6 0xa6c5a64a8b8a1e149434386750cb62f32543c03b0cfa067c07c910f0036022478d830c94db2ff41d88bd8945f11242124a27945e291a1b9ceef06970abc11b806b144e298c1b9834b1535299e15b828c869714741a58a7f0062299c3a386fd0eba29b2533c4e315fa2a1c1b083b1085a2ec4549434b89c62bf4571834b151515ce28e820b156d113627184e701160e9a1b9c237144e113453f8ae3152630441b9444d89c6139c22642af86d60abc2b99135153515ce1b58a670ae629fa533c2af0a5f14bc770457386d6139c15784e3089b3dac1d98a8686d70dac157816b09c2138c267836b055e05ac01e844d1dc202ac28480151efd11362268384855f08dc88a8a2683af14dc12582af03ad0dae88a836a8a0f0a3c187436b86d608dc27184e7144e2a6c5498f6b06e70edc543436b846e419c89a8a2686972a4c1d58a86846f0d2c774823706d60d2c1b985730896141a387c1f30e1515ce5018507879a29fa266c4411f790dce1e78a92846f0dac11b834b06e613341e78acc899b299c1e68ab486e701ac1b585190696296427184e7099a15cc8a28b4118122c2c89d8ba70aaa141c387874b04920e841cf80150a1e3dfc5cd845706e63cb40268aed140a08740f64c09879a0daa5a0ca59079a451433e819f174e171c5a688d7061a443a3cad0811f5515ce2b984cd88a2280a1b5c34b153608dc56b84e309ce0e7c285904a846f0d2c03584cd0f2a0dac54d86d1046e2a5c60246d189ca139c29b8535229108de368851d09c6139c11b8551073d1b4603f80290a3a138c27386d10dea072478c81f303f6288c57f80351fa6032c04e814f07422c0600c8112846f1c1c37982370b8e0bcc8878b6686d70dac5808a6c8f6b012c3da4b0186960dac27184e7073e142c1e783cd16763fdc5924a67889a280a3cac34b14b20dac58044cd9dd20d2a118c23103910dae1a58ee900d63f1c37b86bd041614741a5836b14ce20ac54d436b8d0e19d42dd806b099a0dac5018573181a0f2c5db4573879a0f3c5d5436b9f8e1bd401484e509c6139c54b83a1073e01f400a850f1efe15cc2d4897512f225b41e78bfd06d62f222b9cc0d079611445db44cd80d6133422684e309ce0e841cf80150a1e3dfc1c244cd9f8e1be43ca86fb0da600a428e84e109c6139c1d084cf099a0e7c03e814f0c72154404e80d30ae62fe21a5c06b223644f41a5851d00522e5c5a08fc7229e454c5f391571812436a8abc4e109c6455a8a9c3bb22a5453e37d8745085a11341b08ba107762eda5a0d11b227a2e5c59683bb1681412607c81129f8f00a43ae4b81a09207224d7c52f1f8d0d2e89e834b135e2f9c56b804103a214bc86d49afa23644f45c089af07820ed45ea49afa0ce2ad21a5d13d223601ac34386750ada16ec22783bb228a02640d4867509ca065c2718bd9157a2cb42d488d71efa0d6c5c689af06962dd411080e1141a033c8a7515782da133a8aac3831571454e46b844f079a30245d051518a6e012c10281d8a29f20bc41e8401106d3c6628e8f18a29b14740e4514b89ca139c026804b22932f447ed8afe91af05b427084e3089e235a8a3c55f048945162218424a28714dc29a9141953e3f6c55c513f8ba2113c4cc4c0389c2138c2258c03181144f654383af1515299e27284e70a6e14d45338fdb1505101e27284e70a6e14d45788fdb17790dae203836b0d6d44ee27284e70a6e14d489ccaed1fb62e6a895c4e509ce14dc29a911f95f23f6c5e4511ba2563bbc88d911f0772446e88d8bdaa2572a4c1dc8a86a23f0ed45d5511b87962e82887c5d101f20a4286dc3b5176d428e15b8ed6a10b0884808504d8a5a3dda557c5d1155d3dde01b81d09823138c2738f6a98132b8c2708197033e138c777910e980719742664bf580b23dfa5f0c4451f792f362e08578940f14245034bb189c2138c88d4b978cb21384271844f09992e062938ff696c7111c2124ad3808a074254bc4e509c6139c1d0839f0032144c2154a5989c6139c04a8569074d235e32e84d0893b1744148406b89c601ac270849d0c72134c0a784cd085a235c7748be10896113c2208bb1152e300c1da802f01e2296408686df0e8644d486d8ad2893b127446bc8d717e9280e27184e707420e7c008850b06cd235e343867509c216e446b83ed07de236246bc4e109ce22ec46ac3f91179127627184e71dd22f8424e88d70722230224ec65900d713842718c0900d6235460484e109c6220c24e888491ab235c24d88dc90af13942718ff480d701ac32d8c1118120f0c5fa449985f60cba035cc0900d619f433a84e109ca065c0cf84e3172e198442b849902ee00ec89a8afd15a62f8414d8b630ba203e450181191806179423d88d308de235224cc8570cea1264604806b034a13940cb868309ce045c2f2844908a2300c5d88457179a3f6c5c080f905923cce1ad82ea9703044c01d83cb14b1215e5cb8c0909c2065c0cf84e3152e05d40ab88590936215a24ccc0909c2138c24c8b53910a220c24e888a8de3174437848539e9a3b7224ccb81181201ac0d284e50d06139c5a9849915a60a9414b8a9716c6045c76b84491e660b1a24ccb810cea13840cb84e30a5a3b8452c9115152e055442c88570932214c2f2885d05b23d344274b53970219f433a8197033e2d4c5cb81770cc20a8489a8ad296a7)) (q (ReplayFast.packedGroup 6 0xf145f5455187262f8400f8c1115c615443c28bd907562faa3c2cbe115c63bbc2a88c1109c213940cb819f09c6115c3c28bd508f6271c25783b7095a240c5fc89cb0cb605d23c2c6870cea138427284e709d626e41f785c1139915466088bfd17b6115c343867509c213942738bef07aa26e41fc85c1137514c63ca83608857173c21544358ba22992212c5d10bd9101e2038aa9054e2d22203c29f053a2ac2202c00106c10e4e00f836907090dce7de843d174d078e3a786fa803f078c28d84250a2e007c569837283c7007c1b981e305e7011477841e3803e0dcc20284e709ca3f6c212839303c60bca1c9d1351dd229241da8af083c7139c27284051fb610941c9842d03c627bc3d687410d7a020c5d68adc880b078c1c44393803e0dcc0f18393008a0e321c9c01f06e614b40f1836707190dce27284e722810bce27284e72291007e1c981e313de008c00f834b06e60bcc22884250f5a1d1c37e8f18872713942738b291fb62b72179c01f03c627bc108834b06e628dc0e384e509ce0bcc7ed8eef07110bce34386750b76089c57f85a91259007e0f189ef04220a945728785141214740e3808309c2139427184e7053e2b8415385d105e63f6c56e8227003e21b4433886f10d6292423784050a9a1e2c3798551072610d2179c53103c627bc01182110a3a2bbc5948407056e007c287828d1492113417982fb177a2c3c3ae8f831f2d1e1627284e31fea2b84517829f069510d62268af0884b13942739138823703e408d4373846e29241a584e109ca138c273842d084a28243c28fdb06e62e6c21a8bb117911e161a5842d084a282411b8a4909c2138c3688aed086a2ec457c46d1885a1a2e2958d408a6313942738bc283c71b445df86d103c62e2c57786ef157214c4153834a8a630a6c1508ae121462b920f1c6d1165216bc33a86870b822bbc298850f09c61bbc55c820b0d1608dc1a58a49145e235c2268a0917922ef423d893303c6087c76b8ae5052e2b82345c6d115de1bbc55c80570a62144434581a9053e0a945708ae5056e087c14682fb04b91b4627284e71fb62bcc36885af15b91b4627384e51fb61e1454f838315da1b441a5843d0a3600bc1b087410d7a14c428480830a9607cc808478589ce13947ed838315da1b441a5843d0a3600bc1b087410d7a2bcc041857315b91b4627384e51fb62bcc1c18aed021228dc1df8afe8a632fd457786d10a622b845348ae517ea2bbc46482a106962e2c2e88a2111ae1e145cd8bc907922f42510c6750d0614ac228861d217514c65fa8aef00ae0694341827d0a622b9416281ef043a0a5c55c453197ea2bbc10f90210a621b463778ab88a630a7c34381a91dee2efc51b8a5917a20eb45de40838a6214dc29a808313de2fd45108237055e0d2c5248ab70da22b8414d8b8b02d2045c22883848da314c429b8535010627bc5fa8a21055e2adc1a58a6915ca2a1c1508451089e2e2c2e8913b22561e141e486d094d32fd47d54a218a6e14d404189ef0a622bbc46486ef156d232614f82a515c23c6c57246ef843a3c4a041c5350a62020c0f98211042e2adc3778f7f16511bbe00781ca810714d429b853101062b843778aef1efe003c464829f1f5a2ada464c5310a6e14d43778aef01062b8411b82af0696292455b829b14411bbe29b853501062b843778ae509ca139c7ed88c9156e0a7c14d834b146e2e2c36888d722563bbc1e4913a9193139c2728fdb00ca086c38583888ddf0a5c14c8fd281072bd403285350a6e14c433a84e109ca1a0c27184e701062b9430e8615119217443778fdb0712112c5bb912a8ddf06943418aef058e3dfc00b828e810729a429b853510ae28240788af50a62174404182a7156e28b418880210212065c0cf8a4902e2054c424810d04361b7457786c90ddd020e29b853510ae282453480f1004214c427284e7080e3f6c7bf86ef01062ba402480170d8e292435b829100fe0bec56c44078d0e06a45778b8b056e0a3c146801705f63bdc0f840838a6e14d442b8a0901e2008429884e509ce3f6c7bf86ef15d2012400b86c70d6e0a4417d8ad9010630442034a698a6a14dc27d8237055e0d2c5248ab701f200ec0118a6915ea1d143d68a8522752b8627284e715c12a1e29a8537046e0abc1a58a49156e0a5c1508b51150e2e2a7fbc21b0e153f4e1578ab69f572bbc78dc21f00ae2a82604c5e5066d2f3636486dc97872e2c7ed8ae8976305ac2674af58a6a14dc2168fbd15ea2824218913a95eb10b429a85371f7a2824219842f046e44ac5718a4895c32d447ed8ae0941313942738af51fb62f0a377c6ef1efd27be27284e714123f6c4f74a21807613942738fdb1efe2ba400a8a2095cb13942738b731fb62b92524c4e509ce29225cbc21f1f7d2d0637f86c6961707ec10889ee957b144c2868580956f139427391429517092c0754a3786960abc11b84e3146e28ac57e8eef172e2af455a83b1159929b604482428f0b19d43418784946f0d2c0358a3714d91e1630e878494db3bbc5cb8bab006228bc5fe851d08620d843a386fd0eba2cea51bc06b0a3a0d2c11b84e306e6289c57e8a6d146e2e84018843506c21d1c37e84e315fa1d745964a6d89c62bf424b8a2f14da2e9a543c0f902d2308a51bc23706e6289c1a584e509ce0e141c68a3700b22a1c54583b11712) (ReplayFast.packedGroup 6 0x16c405d85090d121a1c0dc809f0142058c0b781ab027a46042568db282bf09c44b08271225616744ac83f30d3a07d410582070b0a1cec4b3815f0302239a0f2d14f207205740f2877912f61dfe2f485e312e211c44bf477984e2258439dc5e90bc6256c23890a483cb45840ae81f5040e453c0f2896312f6260413181b70d4225042ce896d09560c441a687390ef643d42d8c8eb07da1eaa255c263128216744b686a1036e260425588eb064612c41a687390ef60fb427644ab84c625042ce896d01761a840db89810d0e19cc0dc809f014204f44a683ed095a13b43bb877f0e461cec15a873d12ea25542c1814083cb07d4105820704e225844b3815f11ce1614895859d12b20fcc34e81818f561de43cb81e482bf44ac2ce895907e61a7405d85850d0206e404f80a1027a24342b884ad0b621e643cf87230ef61cc415a84ed12ba06042c1919282bb453c48c867302ba43248a4415d82be05747bd891682bb453c04c815f22c2246440588e10ce606fc1ad83110d3a06c448e8329121e04cc255815d0dca1dd41fc84ec923b238433981bf06b60c4448c8a8712393b1e01681c8901719cc0df835b06223b7c7c6816f02d2243c48e91910c8715c4348862307f212b47c490fb1a8a05f43d8829f1d8d057e1658919229e19cc488912b0d3e1674489815f062243d419b88e1035e0d3439c877b0c86245c0e0865d09ed190e1f984ed095712ac8af415f9232244434f912b059602648a7867b0ce643d447081af063e0d3439c87350dce1e24321880b0cc217a424b815f1229190e2b884b70c8543d605d81b9013e028409e82e6a073070487a41e58ae216c209ec6890d0e04a40a081ab207204f40f2801aa327464c1ec4c51853e31428cbc5af19c5465648d847112292a1e2588a86a3270da4233514fa29e221a12bc67b0d0e19cc340916304ad46468488916a0971fbc1fb891284e709cc48c880704ca25025e1d04b12322f0c403518f9fb63dcc12c518d828a01ca0fec21503fa355a8c5c8df059e226a8c4c7f90fea461e1f987f6a30b3b6473485a91ccd460e49583ed1269460602f81eea1db142c2848f8f21da039a8bfc04f0f19242e043890aa2fb022c053517b9d3e0b228bcc2211e25367620b801a934b26c41f689a49b0b36146c88d890762367261ac06303d930ae61582011869458e02f9162a2ef00fc0555141817e45028bac2fd052145ce2d48e98a2e345c42d785ab1a8d45c669f85a91a7945be33986810c392bee0078afaa2c34584443516d911222148b5c46f110145a606a916787de2002485c163014509ce485826704e61fea8b2c87504ce217a4a9c27f12a54276285850921393bb677681d88e9f1c143a78f2ca2c70af40f7490b8fde09b448551618a5a3c6a8afc5e9122945761dd83d6a2b7021c0b180aa9e373c6c2d5915a9e373c6c6cf515b8b5236528acc7cb04da21d28abc12d1101454e43d826b10e9453e3e5827310bd452642f827110f524364a382711219451603e83a2a28705b408b51418112096289ec87b227709d43e5513986520a42895d12b04d609c4485512b9222099c49d511b8a6e152a84ecf5b213943b605e859ea1c33ed403350db9eae3aaa864c1bf1e9942964b282711235428667180cf18c94276811859e9f0b3e14136826b0ffd3e1649d82750ff530fe10b8c3e9b1b04b40ee82c69b0b36346c283b71b0136361d983c91b19202e48e880b04e23e144b3505587ea25b2825d04b0ffe09c43f7504b84e609d4488480b923a09cc405503d817609627e9c7790f2e16c27e2c5a9110d3f0e13489409f7b02ec0dc80e89f570efc1e38c849f2f360c1e68c889f0702240534f1b8b5e365a78cc0fd051d2d06012804b22a22d040334ef18066029a76dc1b901c1304648e88e1064624425e1c26f12c525564c0895517860c5c7f089628a07012c39f87470e821bfc36786bd0a052f66136854a978723ac87089809543143428482b71542005c14943e79ee60f9a5e0c67b2191030e061909c977b15841d241d78402075a5d6c02915892e2e28c8bac96ef440c7e1493388da24ca5a4c02903912ce629b8bc0965714645954481816a415209dc13b09012ca681e8f92850711041414b0f8d663d321b9c42d06e52bfe0118f189533081454c4af5863a43b21a7c1af069d1eae0d887aa89eb1a9c27a473d8d421cf21b5c10906d52bce2248fc495e302f47a04aef831e066c0734aed807e4012574cc2f040e085461a476580fe1d92572c43d06c12b8624183a495bb18348504a9f89822a7a56cc5f705652b4e04480851ded2ade27690a507b12a7e2098142950f1a742b890a92159050e0a1849094d306f42794a65833206440b94a498ac20e9a10cc05d035508361098219041928be0dc80b90355288659c800c9413414414849ef89ce02f40d549cf835e06cc3e449bb89b213744e748a9909e042c45449339db6236a155c27f055524b689a85bc9193165428a486d8cf61d4a3c2c0b307ee161c1ec4783811209122a8c49b1f0d0dce219837282bb06c40ae439387262f843c2855118062ff22a8c785003e15441c98457180606a40cb8bef01ce1e0a3c2c01f0aa20e4c27084e5032e067c27184970f0a115c777817310ce12bc25189c690cf138427284e31206126c48247858aa20e4c5f0878514a51e5632d83368f0b)))) (q (q (ReplayFast.packedGroup 6 0x42c13f8de72176343a6eec181083a350c2f74d8d830245926a1d0e522c92e3e0cc830e93ef15642bd48e38ac629b2464c26b11c520062ac857c8f370b7c864475b86ea37922d8c599119110768ac81818b26060444344199a8610c46984325864a239a0c0c41903023d6489e8f7b083104c633d8585030e04c409a83d711060e3c20e8494883322142d8869d0832165c2cd81331ec2145443d81b70eb61ce43bd85df0bba13b443f84a911151d6e8b782cb0bba43fc44545b18b6210640c085970b3604cc89e80bb0a2a1a0403c88891bba1054232819101d11b162ef85148cdb064480a44198ce6060434089f7110a222420c916a88fb0b7c84181dd0f3510660c08b8f111216740c084190cda25ac1fb847c8cdb0fcc1ff902b1001106620c888488fb40ac40244199e2204cc0c08fa30d0236342ce902b09b21a5c2c286811bba1054232811f033221f443b87cb067a17dc0da80b30f0a2adc3af875b092e1b14336841908fa220a788c36902663e8c3408de51bbb3c4443f4d8d85be36320c0c593110e06048a44933926621fa0c0cddd0ce63ffc0c08ddd0ce6432409988851f46177c09982ed111245ac78584151f45060679d8ddd037e02ec2cd8180965321fc085884a83033e3c594818101d13cee6ee885f0b26221c442887f0ce6432479382e1026607347b0846b110204cc2cd85971e753d862ce90de9e77145434085cf08c21b546184f2790fe2224788c47111093b9e2e785f09bcf19742f74de5882a11826eec593229d2ba620a8f0a84272ba41098c2e9287202413489428e7b06dc18f873c927f119c49f84608eb30234121413b82761d642404dc9801e00540dc80aa987b082c0fa8c3c98a30b6443d4c31986231426d9c85f193b098c43a4c519b2a07d46e44c41a0423fba618c20b04023542614c21703fe08246ab4c2190ea09a443d4b9990020fb44024b8f8ce61a044fbc2e50c391fee4fb8b8f0ffe098c3fd4b8f8fde27de4fb826f04ca24ea586c12d059104ce09985250b792aee3e5826510e92a8625887ab064a42a2312c33d0c49260682a880692eb01641f24959837227ba099c525026525561758224929b1314278493f824e10a248ec91d042e082c61846c98d921aea48ecd950412318a39ec4af0e792436350873d9e761cf244ec22703ba0bac11647bd9f0a1e7e4038fc312c51e660af912b12c6098c4a0477f8a4e0e32129c87b10ea09ac443413384a604cc03c877e8efb04a41628779820206aa39dc89d0e691c660a6814508511be60118aff009a3c9a2b7c3fb12f5145e1f8896c84a74584099873b04a6221a12bc12d058d094e129859d22b1094e0f9850b0a2e14242cf82490ef215bc2d585a904ae094c6708b490dea1c1c3b28de484af145c6708b490dea1c1c37f87651b92379412b8f011d463aa41c1877c8adf1de428585090b3e09242b7834903e6071c28b8799044a094c4aa802903921bd437c86f70e0e1c6435e827701a63af48c28de700fe08d42808aba8f3309241a481f30a2e087c4aa802903921be438c827701a6145c0e486f50dfe092475e8dcb22fe3a941c1879f017e09647808f508ef3142c284859f049215bc1a481f3038e145c11382530f3216a449f86f50df21c1c38c8779193a155448e47998a1614242cf82490692145c486879903921be438c90a104ed1e7e28587bc8ef3092412982770eca033c620456f8a563e142ce824903e6145c2b7802903921bd438387790b521d941dd83cd1d223c046ee47798a2e07cc2b7802903921bec3a28f850b3a1de428583ef0f3e0d842188f510f663adc241839e8adf3e142ce824903e6142c28b89550b52253466886f50e0e15bc1d9891d19b23c0464e4955a32e33aa4a6c1c9169200c46684945971e1bd249fc1c91692008c60f491d8eca03ac11a914519b12436011802918411de64ac827510011cee443813322c21ea43bc80710e761de403880330a161424486859f0ce61a2434380a9014e06ec00c808501163d340d583e505be0dd4097490d8ce600cc05480a70376450410f8f4c8ef307cc0e38509045a089c16f890d0ef207c2486c6890d0e19cc007801500b6017c0518fe103763c42405c67b0ce60cac33047a9a27a221a3cfce990b5e3a823bfc52b07191de6124859d04a61dfc3cc87791bcd1e662d7916918d11dfe28585170b5616a46318de50046072437a870701d63d5c75447798a16319475e80230eba1bd438380eb21b51cee01980870f5242e2321cee701ad095e29c8b988267453c0998257037e43b22d8d16b111112ae0809174865b1c5c5864257a292221a0f2c1c101cd057e895891882bb0fcc48b413d826a1ba48554133827a3dec4438673027a453c0df835b062245840ae820904160264133815f065a0ca40f288e3127e24e434e81b107f212bc0998f6083cb142c33981bf06b60ca43c1832d219214240c0903d04ae2a848ad803b18a230a20afc15d04ce04f48b0820b229e14242c2815f03ca238c4a2893f0d2215c485683f91fa507960df8509213a060633981bf06b6432401980ab22b6022412b8fe882bf19cc0df835b06223b7c04f816302de05a40af8939128a190c49f415f837e19cc86480bb04ae438a09ed14f207207948b0815d229e057c4bd877f12c6098c4a0859d12da07d4103898109560c4439e87390ef6) (q (ReplayFast.packedGroup 6 0x248c3fc8269124d1c8640e881083ef1c840fb820f0406352248fc53f0d191fce110870a8fe31fcc13a826b0fe11fce48f826d0fe51ebe00d8fd900ae097a38ac1f5040e36d2215c42b08a5093e2c590530e2a093a39bc80312b609d44b847219c0643ec6b0417f8ab615ea0bec17f02fa1c82159c7370e661c8c39487af056545160968add1e1630d48bd513d9d1238225f8cbf120a61c563988714a2570e4c03550ff8d5a3c0a4c6c6ab0b81261e0aa815919fd099e1338986924326344904ae580422b927f2c5231fc9110e0b58442882b181420a50158d2e40526f2c6051bc92d262908b48a17f1ab47ff42578c1a095a61ac54318693d1619590be9b570ff47a241f79b5607dc6b550fb83f636827a8c3c7075a32e266dcf5119b60efc1e383ad199543d687a90fb077e0f1c65b50fb99760f3472950f59cd2396c1e08cc2a1db0ef41d58e10a1c707ec6d650df88d62202749c561073d336e66d83af07823a4a66dccd30752336a7fdcc311ff5436e02b8f78a1a719ec340846903321242856c3b119a9321e64483a9190d42ae65681fb191d368e6d18e0ca15314a40e750a5878a0f2c709415d82ba460a7fdcd671c6207ec6d44da39ac607ec6d1499184c626424cbc53d03d516ce2d9869e931b26341318271132d30a634e8ffb0b6926c661489b0924324844924fef90e611bc43548c391861a7a61ed0dd0f43313c1088d6c82bb057448945b38f4216ca461c7a1118530ae29388009683092c5a04c29985230f46154fe58a3e146c6cf4fa18a3a14842918ea09ef314f40f64c2d9b2e0ecc6c54b41840a2d02221c03b08863faa4d8cf79189a26c46164f799f423de46a44fa1842207e46d54c39989a083c6164a29802628a24d8c21103f630e24c6c9b104ce2632490c93504d6248241bc3db0159176e2ed88369cc70eb41df8e109577330c1d78e628d3f1a7c1a848c38d3e16d22d9c69f0b6511b623688c3118926b64668abb1f711cae0a38fee869b0c84395834c934f14942124787876a397a397c4ad09d91c863908ad886770cec2fb82cf04fe1e1c393872f132b2b643d7c18505f11cee7d090d30f5e0f3c1e58e928e5712dc39d41db809e076a390c72b0e411b863708792932708b415e822693131314330481d9312269c134899290232074417826b10211e263c4863a8e7b1a243438fe91fca07c2350c6a10e79190e32184ec931709ac3f0484186ea2b7241bc1050851207e13688f0902720dc40f8812902b210440a4837906e09b413489ac908342a413a90a4906f262c13a8994902b2054420481f903e09ac41b50a9936209a44cb50a584da2632410c89311b209b43eb4815902a09ac410475b8d021d6c2d850a19d3e443c229509f85720c3a84ecf4d03220b1a841c6890d0e1a0416481ab210645d22bcc5250af1420e344868701fa1de27e1c14923191efe46f87bf11b126968418fc30f7e2692841cfc3134a11bc455826b112141ee29d8380a0db3a0c2d48e80a0730ed46984fef9fde1252631cc630b5e16a46324c6398c616ac6345031817a0f9247bc8f7133e0c6447d50158d321a6c4d848ff87de23fa7f7c49308361352794c0231e513fa602f8db2936723dc4d94fd3882e1192123c563048d3f0e7e188de936726cc47d831d133d3f0e459826b112d269646c88af04d6224a4b2c19112c9268e4d283f907de268a7c4c1af063e41b41a648ef863e0c4c47748f7863e0c4c47b4db38d1219ec34386731b653e162b083a29ec317447ca4f3b810e02140d547f587f60fb43fa4f1181761e626eec091035536ce2a081f09b1b058405548c388de230a6a1c18f20f52a7e2c68580928706444a1498787e6261a3dfc46f119d107625787be823f10742c7811f0b7a16340998a878a2a17742c044b58e621ce220ec41d110d0d360d7831f0699060632c8580823f1074443811f030212d480f879a8b3f1444289859e896b3dec08fc41d030204cc340811f153e221c444888510f622646d98f27096a06445434d0f83221192610c5e11e4d2e3e7b681cf006e0392472c31f0626239255dc14904852a7e4428133083a221c44c811f153e3c9c4448673219206fc34082ed150f2a1c25a4a9f883a221c0998899110a22243408f2708de455c25a4a8780f225960d080e89287068407342878cf61a041438b8f0591047e0c0811f0f3730843e546259286259208fc889110a3c9c08f86731e9a064420e81330d02221c44c84b588de220420ac41508c9047e793811f0ce63f841888edf1f1a0b2c34c84d9030219ec2c284b5111621e416f862310ee427c2fb88810c4a1b0e54f8882823f047c7934131831e0d6a08fc69909b210740c08133110e1f2c43a884b0b2206d4058889910fa0fd48b58415023e1dcc25784ec823f0cfc2c286810eae40c409883690d86047c23444b59576217a20ec18122a610743398fff096a060420e86732192350c0df835b06220b2c33d8585150e3e3476f8d8d0f36221443b8889111621e426c869d0bee188c312909f11062a7c4404a87896a060420e86731a8606fc1ad83110b0a1a046c6879b110a21dc425888909b21a742fb8a8711160ca443c8625110612fc2378881082642dc0cc811c896b060420e8d43096a3e342f744b5830210743398d43037e0d6c0998ddd065236343cd887710fe212c08b8879096a) (ReplayFast.packedGroup 6 0x3c0c27990ff0ca212e42f5466989be136416e896a88d311a439a8bb48297052c4db463b8066468a31cc5130be511a61e384688c6f22644c644938cb61602245c62f2082124a244c6b906d911a61df8a44869f1ba431f42dd85ba272c1a743e18d561a942f5434f92e60f8416e86a70d6219bc1a784b9211e13cc1cc818f0af212442228b9e869f0b74353834e87c30b744e5883886ab06fc1aa43df838213ca1a7c6ad0bdd0b7616e83df0b9e0d3c1ba91c087bf0b741f0852b20dd0d3e1a783df10aa0b721f0c2dd069e135c2d889c9125e18bc28a83990ea6069c244868c869f0f7c16e834f07c2136c26c88cb13850f7e16e837505ba0f7c2e784ee87bf136c1a784d907be0b741f089c3235216c41f481a108d213bc857844520822e7a234c2dd17ca11a48e08d0f07c511a61ba82dc87bf0b741ef8375210d0f7e16e84d70916069c1ef83dd22d211a4304916a89170b74245867b2059122e16e893f09ae18e41ba83e921a6122c8ab86368c73173c2488199033a46e48b442dd869e0f8426d84dd09b2271c4df82dd0c7227442f0862b0bd216c484683990a2a18ec1bb83e88c77136426e834f07c226fc31c89d10bd2178426d89c705ba18ac2d8908d03360f742488445070918e61a784dd09b23c544e6863905ba0f844df84db138e0ff441a80bd0c76422c222866a8c770d3c1f084d909ba26fc16e8f150cd227342b8863b0c72136c4e384d707320f6c2bc8b9f13be14ac8b485148cd3136426e89cd07fa20d405e85710c72136c4e3903107d20e6433d8579173e302c22284b70286241231dc4d909ba16641fe883506ee46f231bc62f0a2a0e6424942dd9e2a0d3c26e84d907c226fc26d89c70982241425f89d10896125c3338663139a15c41fe863b106a1edc3dd80bd05aa1b9c33583990c6e24c416e89bb0bbe179c8ad85b115be277216ec6690cc6137426c85470c2e0b7416590c9135518de0c4818309ba13648c6807913560c8c407434f89e2274c31b84b9129a0d3a31bc9d307c2137431b89c107fa3ffc41646378b22135c4ea863722d127562c88a5d09f2064c78491110ea60ddc82049d39e0606440c99016919711048784855890643c241cc4db09ba232a31bc1951e0516ce0a6902f1f9616ca2dcc14d0b6718dc18543e18b660f844b945b387c2136c26e8f031ef613c47b78fff03260654465849707c2199c0c4866309ba12ec2d9885511561f4c191908921f116ce26b84dd10720ff44e985911e8245a43a98377208216e21f0c5b3032606841f08ee51e06136c26c89d50c023caa772c5b3034210b4308837523523b947955111870a44441c54a5d8a4a16e239ac3c114b90f862d983e108d21cd424483e3090618240d384d722d245aa8d4c52b070945ae8ab892e8e6b0f842d9846909de122633c845b0e6911a60d381a109ae1a341ba846909120f8a1f0c5b303421a041f08466a2af41042958b9fa2ae2e7a5d4c7f707fa24d24eec4d722ae27743468485173f46a45d449dd93ba0efc4ef466b8ea62e7c5f2859113ee19aa8abc3bd07862ed249fc59906fe0fa22d9c5b3205a24fc2e790f186ea13ba49fc681085a0dd449f50418a4a46d22d9c5b3205b0dd41f441a3a2d2173c2e581a308c916ce2d9852b17ca0f6c1c245b38b66343e2e785b097cb1494295886d973e19ae5f283a9176916ce34084ef08ca0f6c43642dd8cd6060c16e85b2973f0eb41df8b9e960312e485b819109e5272e339867122ad2726288837f125d26de0a3801a8b6709c42d949a980222c02497c5b107c60fa41cc81a1215e1452436c199034221b424a4833a1e2119239ac19b07ba1252277c46308c2068434083e8869f137426d89cb069e1ac44e48f7b13520ff44198843038245ac27784f28dcb43fc3008d0e89df137426d884312060c8c35889c909be26dc333818309de0ff42b88833208209c4816892e869f3dec26e84db1352199c33184f11ffe3dbc24b883312060c8c8e186e50dce1cd43dd834f0c8209d42b685bd1391470e0c490f8929b1a9c4a651c187c60f9434081a108d1421e1f183e50cf6421a845c48d091e19ec845502f829a40ba317c62f0c6614528dfc5910ea546f605e83e8a377024c1d251b98d020f6c23445bf8d4a16fa8dbc19908c946d62ae8514a3671604352811f0b8125ce26e84d912e546c681a857ea35f143c2be51ad8d4e13c28d5c59121f91e3e3b5878e897b12f45344af186ea2bc28d4c3bf1815469e02c8384a34b037c4f751a38116006a8d0c0890035467e26e84d9086611d48cd87610ecd4676042808b0ea52bae26f84dd15d5466e26d84dd01e2102a8ccc0fb0035465e35884f0a32701341b75191807605ac8024a258d520d5a119c2f5049608ca127c523144902d605a824e921b06dc486518d837e40b28c1c5dd0bc616c28c0c3450c061a328bfc59313192b2e04a8aca9d933b240f850af8c12119a180c301215d0cb6196825aa2f7414414651759a8a34c41d88d38a2d712dc2508902865b02fc1224279865a09e28b4c5cd0b961a328b0c52d0be5457e7a186350ad20c327d4c0b51f51456e2ff85fd0a29455e1ba8f2b03420fa28a9c2750d3d43ee35885c0a0a70dd41c54db58d5e43226a4c62b0c4e19e42f285e3127e0dec7af49718cbe05ca493c44506cd2076300846690231ab427847f18fe2))) (q (q (ReplayFast.packedGroup 6 0x355c6aa851b15ce354c00d80ed127e33b401783610e7e1d8420785c5208124fe0198eff01be01ea49bcc31070624c41d488230aba1e947a183d307ba3be4861808b00660ef41008d5d1b36092c49e84c1015524c64988d4d0402361a498c20b03ea36ea1e9cc3107820ea441183d30f4a082c0fa8c949047208c10581f51b81208e6c782011a9d1e9661883c118fa09be1008c8a84c71e94131826e84cb064c12f426384ca098c411426f902e09bc4c7492f95a6029a496c3f11251249605e80b7074510861bd812708ca108428a49058e2a352c1008d7891ab46cc2de471584161c52465cad3015523062e79040917308f477b486d8ce21a042e0485784960bd449c4241a28e0904046825e87370e6c3a9485595a61eba41ec6590af120e62c8907a906b180430e48338176097a416c0bd237d20a63008464902b157c3c1480f8c1a2c323e7c4830bb51ec61ba91bc8f4f14dc5dc433b86763f6a384c4410e5909ee384871704f51e8e7da854c890b159424283a48f0f2b2c7d983a08ef3004c33547358a5617ca396c5cf094b120c214447f83ba097a200c4010cca11fa09ec4a502791ca676085a71d7d18e628586388df3084437c47278896379a392c24b0ec91bce22589ae8dd33bbc15543798a6e0de2372c48315e51b8627290568dbb14942be46db8ae230a2362c44b0cd714ac1b3445f88be0e02334c1b902e9199e01a91988cc7198c46c83ef1175198e1f688d48c7b181c317c2f1058d188e31685f88bd724b407245cd80ae09722e4c9970b81168e2c990428637142428885f280a30c6c028423f847e02346ee458585c2180c30e45338a663e946c54533875e0f046c045018a020f041e68ebc8a033a841e38e9689fb15741d2418584c60612258c4b1196e32ec1d48cb8896312c472983af1ca112c61e08786893f0efc118444d8742336a20cc45d03550e5612f879886773c2c36a4313868a04943bc82f98c060b120ecca7b03b10ac61a2834704fe24da155c2b117660aac56d8a4306863ebc1dd8b9c85572c8c1558345068e24dc1a18939220e09fc5a542b196460d0c1a3834105622a7415582f792760c4c49c42b3868606540ce834120ce0cc4197913512e10ac653b8b86855700341258b0884630d7c3d983c1077a33a20c5c419087a10cc74e418983661f5a0c2c2d103aa368209cc98718da055c651406780ce286c0358bef030a2b3434381a90cea13840cb84e7167617042d78139043a088403c825f1e9a260440a4139831204e46068bef030a2b347b6850b089a0eb45ed418997de01ac59d85af0d0e19d42e08185159a019c50d8037035242a410e8af904be06248618b13049625020c4c1970cea06a43438bef00d62cec2d785c114aa039c0698806827330345f783c714a9019e0c28acd055e00840c48065027201ac0418bef0d0e06a433a819709c6139c59d85c101d216bc10b80d51052019c41e86c70d9e1adc3c98395171608c45ed418580d614740c2818b17de16bc59d418b83162eac041854b0f161e4c35c86fd03922bfc000802d14362a4c1c18b63179227845fe418b8316138c2738f6b17de0ea45ed418b830a062c50d8a5505562eac1c18bc905622f6c7748c0d16921bdc35e806b16562fba158c2b10a3a01aa158ca550102062c50d82ab175600a40e486fb07062f2411b81390d82013c89542ab94aa0ed45ed83cd04633ba4606418b94aa2cec10480cf03162f2437c806a831708240c4802909ca139c7ed8af903162f6c52c8b13049604820c5c3af17dd062627284e70096013488f413981e203bc09c418580d6082c59d413996ba215c5fe41378a4e2b7a090c07f024213f427d8eed046904860e481210dea14043838234824325140e44051859e09fc2fb86230d1e127c38d87a70f620aac15486170c7e18f4016843b0a3204843968af505f20bdc0c38185031204dc09c855515b20cec39287270b4614cc0be821103f6043436d86dd0ed212b423a86f30d6e172422b805082fb00b411841218c461a3c13f82cf093e1ec431e856d0c7e125c2fb87a70c2e146438d82ab055200b4159817d0f460ab4308872305622b640fd85370316048419d85850b4612c42e685eb115e135c46c45eb83a6071c84889548b9b17348488864896310ec258810d0dc2152a2e6c935124a135e35985ba82fb0b3c13f817c893f1c7c394899488ff127c23f44bd86523ee224ac60108c1122e2f386c488d30d1c2cd868c869f22642e04323837e40ea0c1c669069e122c0c182dd8dce14ac27984f1031e1ab437485cf088a17aa0c1c2dd09be137445b834f0a5619a424584b906ce004416e81831e0619ac338866f0a26173c1d18832830719a42458497097a1b9c7bd82dd0cce137c0c481830cc6070442887cf114e0c8c460434f88d2122a191c32301360d3a245c4df05ba136c45c44698916149428582dd17ca3d5c234448b8cd2122c288866b03223f3c16e84df09ba22da245c2dd09be137424588b70b9619a458085cb0b9e173428986690dce0b7437284650332064427c84951eae27a4234448b8cd219ac0c786e70c5e145426b84b909162e7a373c6a7097613c226bc4dd09be0b7433486e70cd6065426b85eb0d5a13c4241886d0ab21a3430088b68dcf19ac0c786e70dd212e42f586e5116d1ba6248866f09e11b9e25d811c8cd7) (ReplayFast.packedGroup 6 0x113220cc225083203047ed4147844a074c89581c522de3e742de88a5117216142a1912900360c4c07f8b7d1dee1e1c2b48147092217f426a48b9914a08940e9912b038a45bc7ed8f0108323bdc00d831316f92296112916f0ea63f6c20c80a519b510660e28225114a10622c2c0951f661ef220cc2250a8617f426a81d3225644a47ce837522de161466d839f0126023c20c8490914b074c89581c50b7a229430e86730d4613541cd8fdb0b0a14043d985af0ade201a1cdc0c1073522962a186810c0618045be8f7311711e967d08fe51b1214646c345fd8bba178c28a4585a2522b4c79d849f825a2df208acefb0f7901f6826838300b23dec03e811500ee08942a18f7f114a3164357819303760d5c2c2861d16fa1a0430085fd07ce3bdc04a85691f92006c24585e30f4a045c2de80a509aa43d4280849f0b5e1f640698c73054a32123d2c1bb022e02540c8818f0ee20cd417d81070846120c3d94231902e08c42d487a51d72110c75a42319d6e3af475d80fb1fd605ac1184817902e16bc8b948a5a09a04540f98f7b07061f3c78d91851f42222430a881700623c9c21688a4902f3a5c2d58ea08f9f16f444347918d5e161208ac5bd00fa0454443877d806a413478d8791230901f67bd834100ea01e40df90c90ce219cc33a86af0f9e30d436a80bb1f1e404c569877d00f91f3e03c904d0b7a0f4c00180071e36461412c812708ca03ec3c8c2a522e11d7616688b08e5b3c0466d472581fe1c1e03e80e68ae73a2483642599fde21ba0ebc01300f5045602c807a800f01e443840038006001c1df800703ae000c02c8115078232341d4863b1b2104564b980070006146c1e98031022a0d841d483bd085a10c412c8537156615ca12ccdc31ba61cb46e741158e8e1bf43ae400783ae25cc001851b07a6001c6cb8031143a146c1188361006610b421e84391a7e045475d40078a360f4c1c185a904b2354429b854b0f161c1c37f80071ab601f47cb42598b52146c01881c907660f2437d86f70e8a1af41b0854b085a10c429b8dc51b7e1cb46e341d783ae000c1df82588aa714fc300838084b325cc2a982590c2a45e46d842598aa625cc0eb85a900b200dc00d80030a360f4c29b854b0f16096438386ff000e185421e872519f22fec6eb4725870601f44ca455392e6075c2d483d30006146c2a78259070610c45168cdb079a1ecc3848cdc84b31e443a2878b0dfe075c02c8037003625cc001851b07a60f341b083b304b23cfc66a8ef3012a092c64d425980b200dc00d863b011236fc6f0824b1de5075e4b980030a360f4c0eb8dcb0a6e154c39282590a991c9630a91792309154e4b981d71b9614dc001851b07a6152c12cc7910e8a28b4118c51b19c600ac1da83611d5608c421684310e5a3ada0ebc0590006075c1e08c970c760ea46e141d792e616bc02c80370036000c2de83d307060f040eb863b011216bc28d85370a961e443a2878b0dfe0ea41de8de31d62092c7798361086210f475684431a71075e28d85370a961e443a2878b0dfe336c1188095011e327c12c824b12463bcc1108361198610b421881d719ca1f3c65a400392e60e0c02c80031b7a3a6429b87251bbe01f466988170aa6362240bc573208e3f1a392c9730706000c6de85371d320f4c12587251b123e842b9878b0f261bfc37e8ef303911c961c180031b7a092c4b98e990b5e16f41e980370e4a334c0698945124601e440b472580b200dc00d85bd228222522a9c037132a006a03ec05900664682001c003070601f46c18553046b0eb46c04007849615543c680070469154e1c18d8300b218ec7d5407d92e60f4c2d48519128214dc2a5878b0e0e0e0c02c8037003601f4392863b0112154c4c083ad131e261a4c0ce8d1516376a392c5a90a3214dc2a5878b0e0e26046668725132a376a4c0c07d1302265604a8cda930316a428c85370a961e2c3838981078e32644c7c24b046926062aa83c7193125061c180591b720eb46db863b1301000e4b985a90a320f4c1c180591282000c0e486f70d7a152c29b89951b71000e02c838307a625cc4a080330b5214644c78db90a6e152c00d878b01121c1c6ed824b0005263e02c838307a625cc4a0898f132b18ec1d68db6931f0e0c29b85730f161bfc77983ad0496261e01980590c76006c0448dd8928314644c38fc703923244666801d0a6e15cc3c586ff1de60eb41258ccb128232624c3c5a90a321bdc35e854b0a6e36e44c0c3c7192125ce1c1850107060164019801b011625cc4b88e9692e725cc39583a91d6525ce75e83b31d5125c63958ea0928b3f6408f825e8a03140467587a58a021e94670472b877e1caa3d2c501077e33421e9c38307a61e946188931077e24da4a0c095003524de49b82010416356249bcd9f03ea37523d2c1f31e251cae1d68e9087a70e0c1e9872b126210c421c87a5040207d46cc82831b351e963d2820b1b9a0a0c6e847a59aa60a0c6aa472b83e644221e9c1f322120f4a2e2c72b09a5121e22791428483157c12043d3870624c461881f300b20f041de83a907a6208c2ae85c50a4600c410581f506c237440068c950e7e2b9c019808b1e861d846e68479090e26746d7801b01fa469403d45c598620e0c49883a9104615741e983dd06ee139c1de83c103e601643d282810066022c7a18479126e)) (q (ReplayFast.packedGroup 6 0x47c32786450d1a181c292851482fb1a8c30e4007986a01f405d86d50a86149428a857b0c0e173c7fc87c5067602544164003800201e461a80bb00b2150c7bf91291ee2458c0018019023e404c8a38145035606fc0dc800707ce05f4460810682fb30d4178917f022e04ce2f2857e800f01e461a80030002001c03ec5590abe404a003c6d5057e1494210400380f230d403a80590036047c5698f8f00f230d48a4888722fe0bc2000c7cf000601f400080bb00f201d41a38059000e10b408b8119027e06e407d80f513de0cec0994007800601641c1904d0f4a001c03e800100f23c6c40b80bb068e27b41e9820b1ee201ac0eb8e4d053615cc0be850083af413478d8383102e1e944f6820b000201e400383d31ee2000c7248ebd053615cc24383c91d7105f60b4893f1e41000e1c1904d1e36000403c800707b245c41e9820b1ee20a7c7268e48800301f4003904d070600040be85af03ae07cc03b821f08aa0f6400185010032095a22ac21f21320f761fc83fd07de209a0bec5bd0002001c0be807d00b200d403d821f21320e5628b880684af029411ac16b14d10716403905512f505f60be81f3000216f45e188071ef615ba0bec0070b7a05f410f891882fb000403e8383209a1e94001801902fa08c40e28d89075236420e2c3bf046905f600c823119b62d5c0e2817d077e0eb41e18d291d1e05bc1538e7282fb05f41d489ed087a34e20becdbd02fa34c20e2c1c512e108c684c8f85072907161df89ed087a351a000c07d0492001c1c1904d0f4a075c0f98077043e000c1188001038a0f7474b82571a790f761ee8db91a5605f629b817c87bb00c44f681c90dee1af42a5843d0a6e33da0e2ccf31aa2360c6ca843d005e14dc5e58360800300641c180590cce1e940008d831b2e3e5c5ab816b0792364a000c1c50f161e4c37f86fd039200040188db90f1a3a5a0e2c1c51b72446c74b41c593da10c40e2911b1b8908c63d28f1b102e0f644f68031085a10e421881c9206e08c20ebc05903ae01641ee807b0022000c0038543172e0afc8b185bd07062f0c7bd82e122da0dd466d8f27216e0e82226c50b0aad0d4e18083530d190f7602c8fec87b31e9478d881722e2095e21e89ec82db425419d413380fa0164001909904be1a0483d85970266108206bc92b07ea24d203ed04d01ae3c6c1c188170062001c03e80030032004c1e987a500b227b40e4842d086210f421c86fb22e21d1433382310b5e071206bc5bd000e01f41e98871000e16f41c1836900ca01e40b688cf112a1ef43ec837501623dec17288bd1042237c2c583f5036a1a641ec8ab70ebe125c36c80d701321eca10ac7eb04d223ca0b6c079000e16f40b682e50f3d05b622a80790b7a1ef47bd87be8127203c0828f0a80fb087c61a40078b7a01f400380790f7a001c826822503ba024c03e8edd02da001c03c838316f243d20b6c007209a08940ee8077012601f41c180590036047c5698edd21e9001e0b68375000e0cec36a8f0f020a30d403e85bd1d3e2f0c02c8075003608e408f9012800f05b4049807d00b20f4c0018257002601ec2de82d3230a001a0b6c09300fa41342de805902da0f4c00182250026006410a90330a7e0e0484c8798872b3c0412d42158b7a0b4c8c2887082db3f6c10a8efb02da30d210acfdb072a30d47d98095070641341ee8215089a35ec6b8849f877e35d2226c20b1cb2399c1df8e70842b41341c18c43042a081c6c383bf1b290f7636a8059012641342de88711e3646143be801b02520a948b880f9058a096403d86711ffd0e562de816d03ba0e541cdd185110d0e56049807d1db905b603c807d02bf16f43de409382be0e0c826809303e601dc03c816d22de01f42de892f0f3d057e1c190f5012601dc1c1904d03e601e40b6815f00fa16f417c81dd0f3d0be63ae889a838b3b0c1df8eb482db1e9478d9185102e0a948b889ed085a10e421882a1052e045c08c857302da03ec07c87291c8d024e03e85bd038a057c36a8c3503a644ac8b7805900f602ec809809303720c4c383409382be30d48b7805900f602ec0e9912b1f3a1b548c086ad0125057e826822522de01f42de83950006004c826822507a601f402c85bd00f602ec0af4147882e1062049cf9d22de024c0a3839b05f245bc049807d0b7a0f7220cc12710510be68b7807d0b7a30d436a8ef70ad22f0c122807520c604a417c439b9f3a45bc049814700fa10641cd441f8c3a1a8c2f944198b7a150c1eec3d304be057a1cdd16f00fa16f41cd8ef70f310e6e02c916f0ea60e04300861d0cee3dfc03e85bd07060e6c1e9800304be049c3f884650e4a037c66d439b80b20e0436a833b1e1e041400d81c580ea2f0a0a3c0110032000c0e98543186a1b548958fdf1dee08e48c08095012208f484a86a307ce40a4245833b022b173c2144093a2de3e7403e904d00f208940e281d32252150c8958147091604541cd8fdb07ba106477b856b16fa024c86a4419a252024411e849f03550f76046808f0ad5045682682250a86051c245807d00f201dc1c18059003617940e9912b225207148b78f9d022a3bfc18980ff16fa114c77b85690b8904560d081151fb618047e941158b7a04520a3d04d044a01e403b807d070616f402c81470342106400d80a5083e04561ee8114883f3f6c3008465083e) (ReplayFast.packedGroup 6 0x2dcc21989e081df214c5168a3d004e14b41c98853003e019c2668b7b0cba19d4272868309ce187421985ed0e4e14445b78bf50702146c1b089fd00921d1c1028a12819b28dc14f80ef003e019c27084e300d60334266865d22562b2421989e102a227ac3818021009616b436586cf0dbe1d1c08687ad029e2ad422584d082a32ae400f8067099a2b24219865d010645545fa8ab50a121444017851b06c217b43a086110d7a15340f98001154903368bc852d039a065c0d48a2d01c228dc084912b003e019c32e84cd00d6020c07784e103e629145018a4d0d6e28144ed8a1713c60dcc28d85c706c21cfc3a087610d7a26ec207854d0a9e152c22c846f0b5e16a42d2871111ba1f5c0a880cc8d6f138c273804b0fa6146c28c8a47176e16b45ff86c70d6e2e823e9c04b010613842728a4f148e033c2d687d70fa61b3c23787930a99293e041850315c9293603589f5164a012c28d8ae51eea16b2522c01f1806019a13dc24b0b5209ea521c7d70fa611bc3ed44d3803e019c32e84e109c605bc2694a37943a28861a5801f11ae019a50eca79003e019c22784e109c608dc5d88a4090a744ac1658683034a074c1638675032e18744294a1b84760c32508c0352091283e5168a389407280c017802513cd280e53f8021140927b64f68a0314ea0a8453c4a03854a0a9c5b549ed955a298c1518ab093c3115c4e48bc52239277e287902093bb01a45e6810c93a72a0c14f8b5090cf219c2a649c988ae3cb2477c4e509c62d9c7fa8c048d6f020435b4867840207ec552470383a62c2c10289ea84d7144c286857c81d709ac477401f90ce274c1d583b1174a219c4e983b9075601ac4e4801f14a22efc01f838300d628440d48197166603a47c18b11049645443818eeb01d527264e4886713a60ee41d58a5120fe10b48958a3717c22fac23d80f108ae29bc79649c99392219e27184e71dd2219c1cf49d393a62e841de8bd493a7274c4e48bd5078a293483f84e109ca15fc2f2916c93ab149c2be49d38d0e19d42e049d18096013400f49cd801e2db24e4c9c907860edc5ea49c997ce0eac5fc48678a1e138c2738a971ed60e844e4801514063dfc4e48497032e067c2288173139a2a6c6028a5f17a2115c0aa8866939b0f0c1e78a50939327245db83cf148d27261e483cb14bd25165108944938f004479e49c3806641f24e0cc411b9207b21a6c2d90ae20d324dfd19510dd22fe61a8adc916f22fc23788b6937703c421b840c8c0b18140938462936f0f3c70d49ab95fe1bd437b86ff0d7a2a641569132933b112c1c6499590fe437c442498f8836043c229421980c208624c3c13f02e5260604a8569048525ce57e83a50aca19824b8c0c500351c6632e85cf0e323ee21fbc3f7230d18162308add0c0a0a3a3b2cf570a1635047b58633011600fc57680a71ed21304334844702851d46293855d0b0240fc2be427b84f61d92207c0f1081d1d3e0438d8c8cab12b432a41db8e9e076a309c0252246013450987508b5b0084034454f8b5a184c2a7491f8a76247a42ac07510aa039a4a2c00d159e080c55549418c022f3a392c19d0e49225634888948e2b00d438a41a389ca068a127c031049d117e29f845e88ff164c23f4189836e062249fc1b322a50c0604483008307060c544493583062cc2497c183174524ae0c18a0e9247060c5f9490583062fb2460c18316a922f60c18ac09173060c52748a583062fda44dc18317a51a560c18be8869b1a541a64643836a190a44ac26d1b5520b63498aa08e7b14f439e48279f66463a410c0bd0ea50da603283690715205e6b78d75053233ca3f8c4c705e11f3e0e084f48f8b038c050813e860f0c2c183856714d91eee2258fdc8f7314dc28e81fb0a991ece291851b1ad51e7e2ff85448e2300bc078871106c11e5e3cb90ed1c4e0ea470b47979c4638bc1d88e12827304e4705478d998a39fc0aa8d22836306c425783fb0136190a131c2630fe11e266538e11079a38aa3bec3fd22cd19067688cbe8b6b1aa4864418d817611fa066c1350c42136c09e86410f761ee40c68797019a16d23afc7890ee91d7660a8d2f08663a6a3a2c42f1a591ca63578fe082b7026c0ad4725833e1a3238ac44f0231104626e84db0821036e2db83ff01b5048601481208a733c5c1b041db8a72076a0fbc1fd03ed1b6619386d88e0f06ec62c46fb9d763a5436dc3b31d4d04c6354832902623ee21f5c59107c5031e06383ea8db33b2c7f04667893a3a7c080811c8baf14242888fd68847175c211465587f21b6a325c6d52131162e31585e50851161632a864b0d1915be17690c88ab3303c1e68a568aaf0f341da8be28a2f1ab430e41fd8e2a07f4482426f8a2e07d41374517992a082c63e445586f62a0441443d38ab2156c346433b86761e62000c00107a6217a132c26506b50f9e29189ec86772f0c001c11f106500060018c35067641ac5e1833b00b200042a18f7f0daa44a4354865b0c8a289415f811f0d190cee02c80010a863dfc22a8517186a164c2e086ab186a150c12b8efb07ce0cec22e84152165145e61a84550b26170435586b11e4d11562bf80008843173c2f943d99f4614542af8ef684af157429290410bc216020ebc10b10b5001e09f81b90356039c04f81288007000c0008079186a1b5403a80590a863dfc894800700fa))))) (q (q (q (ReplayFast.packedGroup 6 0x25d2210c52b088a1082269c7d102161f22268ce251c3a369c4f08dee899b0a946b3449182961242236c195034e039a235c1cd051d11a623482a5052e3432234cd17053e38fa22cc4591bee0a9c67e445985420a5c6f5440f8292051400d41cf839e432a203cca51c260ebc70843ff9eaa398c71583a91c3505060dc814087a7149c1ec405f80be016c06643a78a56249a1c9c44f225d0dce232812702310dc601a814c86d70244066421987460e842b284908127183409691450126006c7fe81490199007e00f821886c3007c4e14353803e247a1a5c01f22f50c4e00f83d2855f007c2c242a9803e0d4a003c01f000d08fe00f823e84ff007c234427d803e0c4a11bc01f1411084e00f8f3a841b007c8b441e3803e3b220ecc01f2301073e00f8a2e839b007c8284141803e05020d5c01f1e6903fe00f80fe8353007c7a441a5803e15020cbc01f16ed062e00f8f8082a3007c798414d803e170a086c01f1dfd03be00f868c819b007c0d54083859608341098c388103022c3a88ad480d721a4435846b10dd019e00f8faf130215a404a803f1e862bb47c18f01124a43bc0a681b91dea431a013c3ff1251007e013801f00ce133432e80ef01022914066806b2256020c0868ac9156a10dc017851b06c21cfc3a387410d721b3c35e89c9157205445fa850904f9054638189eb13a216b2086c151004e007c033865d019a01ac041912b0ba2291407788d7099a45e45168f6122c2280c308842d021a28144fa851b040214c2086c197035203840358205149a1adc3e980f10a362e9a066c0cd10a6009c188808105521c743db801f00ce19740a881a909c2065c2718aa9141e45e451689f91636038406787dd0faa1f5c31086930c7d020604081cf225601ac0fd851d004e007c033865d11ae0334225852b0be617440e689f88103073c895806b021a03bc0168027003e019c46b84cd019a138c273818b17fe289c0d28a05174e2e844e880f101021b24034418b83f614740ec818b13c62b947ba8068831707ec28e83cd11de288c0c5914b06e2026c38841d9940a291c5db8b491e4a01a20e7d12b00d607ec086801f00ce13340d281cf148e2e9c0ec85090a4a2fd45db8b9b1692078c4e441d9834a03340e78b4d021a291c013801f00ce01ac89581fb0a3a020c32e84250c2215343c986fd1f8e2c920e7c027003e019c035912b03f61474041865d11ae13340668727089614ac1c186110be615342e8878b16b2274c35c89c8834b0d7c895806b03f603bc1b983e6821b134c01340ef9442009e066801f00ce069401380ef054e0d2c11b844f0e2a03e408b816b147103be895806b004e07ec0868b91143a10cc52283e71711009e0d2806b010644ac013810d019a007c0338aa9159203bc21981cf08962ad4017851b06c21cfc3a086b90d7a272455c8bf50a12076456b865904fb1094308886683b3009c00f8067039e112c55a83bf1585073e01381a5019a2aa42e880ef021a44ac035801f00ce26645228ad70a322b242198083156a073c017836117ea1d0428486bd21762b0c30885a70a91073e5648ab915ae2ad44e4851f005e14e20d2c027019a007c03381a5140227ac4fc82a713ce113c07c912f046e278a0d2c06b2256081401380cd003e019c0d281cf155203bc2e881091332073428c8ad6839f0694035912b040a020c28e81cf0a9a1e4c37e8afe839f1384272846c839b01ac4e8808309c213941a585ad08da1e8a0d2c06b225608144e88027003e019c216844f08960d2c2d686cf0e8e1eb455a82a71711067e21883e680d3008c02581f900d1043600f84cd00cd009e00f8067099a0544066801f00ce009c5ac917913f201ac895810d18062d32086c20501060dac0668a710042146c21b87ad0a062c6a013c15122f219f40cf8027061a0bcc1578151003e019c34381a90cea138427285d10a5a44ac24e8a67051a004c13081cf03e60b7c1718f950cb209f4526402783b205441b58197033e06940b8806b055e020c8bc852d225607340f98027146a278c5298021148a291c28d84370a061eb2013c1a902a2065c8bc81a501c207cc52c8027141a007c03383b518062812013d12b00d6020c1578a5913a204340138b2c821b0abc0a980cf0fbd009e04080270ba22cdc07886bb0e0242c4156810c83b30dac5c88a7901e209fc0d28a4114b22e34040815106d629e48bc8a010042033442981c705521c6c38f85d10d0e06a433a84e5032e01ac895808313a208140ec86c104921c1485882ad212e0a3c00c90c10b762c841ad80e1102509fe29685d102a2007c03386870cfa06a433a84e109ca067c186849d14ce0a340098261039e0b7c1718b211f2a196413ec5bb1349069601e81510d0e06a40e88f910a16086c12f8a6c82a3214c0668b45003e019c0d2868309c6139c2e8912b03a60b1c76b828f003205444f6865d04fa142c2958525074e2dbc5c283b316e909f633a86830de1054642980cd168a174434181a52256074c163810d851e004c7d640cd819a0a7414d80ef803e019c27084e3055e0d2c11b844f176228aa066c27d10a6007c033867d033e28dc0668b6b080e0c2c266917917222804010806b2256020c102804b086601a436386cf0dfe1d1c85887ad04fe2e2422588a2819b28dc066806b10a6007c03384cd16f60a7c556839301de) (q (ReplayFast.packedGroup 6 0xdd449942078962101c299820712361fbc48b891311c21a6438a48e385b612c245dc25914863fec434c3f107f622ea370c6e11bfd101e4ba84071c460ed465447b781920332347c03316da01ea16dc2db10bd19f6347867c8f6334046b2829f1bd91e8e1e48e2e8ebf0c2c7538cdf076a3a52185c8ef06151c7e38f8caf200632a238fc71f1c260f34719471f878e0f0470d468f8d1e0ef41e18e5a8dc337f41d78ca08d1f39a472983c91cc90df612c89bf21b211941be8d9c8cfb39bc72b83bf1cc918be08080cc8a0f2cfc1e68a32829300640a485068c2f37e41e08ca086670b9419945eb8d1e185a2c1c58308c9175e35285d70b7616342fe40ff88a603fc21545c98412366a247c6930ebe13b2185c30b1f3e21a220ac60102f906966288888814f069405385bd00f219f41164321957a0d3a143c22520e608aa0e7c6e101dd069614381d3001a073c35981bf034a087c10d87b71fe2350c5e087a2834b06fc35982871fe206920e7c287203e0c842e4821f0b7a073c4b289bb091e105479341a583a600346208bc103490c8616585c9039e0c842c887b1091d073e1438bc1043e25946a180e503a60034355917f05c6073a2e4c28705e21aac8bf85c10b1e436c4e080e4862f0c5c43d4287850e029c2f58226864b23b419289668b870d1407380070fb90c8643d888b110a0c8448643d38bba26ea144c05110f10a1e03c80a7814e217a11cd15b0c8a03ba0eac2ff051906164a4895b030a24f2053c1f3014e07cc11c859321b607541e981f30b7a284c178865b20c108e683481d584720a1c0ea859301ca163c0f989d31f2226c20eac2390b260a1c07289650b1e0f4c0ea81f313821a040f9862e850f01bc11c859303e6436c33d86730d0207542e19061219206fc14480dd11c6282419a82872106066484f42898b8608e433990c922f2075403a806f0b2607cc86d8591023e163c2c686811286152416480b700360a2428a85bd1ff62b5429389748b8708e42c981f321b617222b7c09f0142006a11cc1f30472029e2de80e51fe626c41c5838d014e30d211cc5bd140e410c5e085bd03aa07cc03a856f2042403c03e89c30e3e08e440a81f32042403c2de81d5178201d403e89c304720f4c2e1850d128621b42de914700320bc4849471f80ea01bc1a290210176001c82183368adf07cc1e990430add17261e981f30adf0bc45094141866e050419841d587a607540f9856e83ab075443d43d38d5616f42e0858d0b1e149454341d583aa07cc1a4871f05de1a940f9906b0b92284a0ead01f110a1c7c50681f322da3c9c57883d3193a07521e9cfd50daa379405d85bd070a281c1e94a1383e616f40fb8529171d1c7e1a4871e941b0b4443b490d8e662834486471f83e61aac38f85c0863b0c744a74957862a255a507c67b0cc128361f6887c8e6712b444541d59e6e1ccc7b281d510e90c5e445831710f123b6190831f11d9075643e81d510ed024e1a2809283d7074c0f588bf801a06923e2c8bf101d123e80f916c86173a547cf8cce84730c2c11c90628297052c24741758f8a05d2504c09f01422822235c30d028a11ac1844a09868a04a400d80cd02020b22501c14b237514ce2998a031909281655e860891df0f141d583bd19951826292863683ab07547d44083810630ba2b7c6b30add0b6e16b82db1165049e09388ee8a8b18242a24a038a66321a500cdf91bfa0ec470049fd8cbe1e5a4fcd0ab18fd27d66b38d0513db0a946ff49eb868603324f3c3ab1bf9278e2f2836693b70eb466c49d3837e31024e8cf51157521ce43282d910e5270e0488245048605142c987ae839f073c28149bb8d4a15dc1a74975880e0f041d48ca6918f1a947eb477181be231a1b0c0331e7a1dc41b0478385f60a342898782925308ec17d891f8c0e0b22485c1bb161d23be20b846285530d0404488e30551235e0379026918f0374086807291470bec79782190ad521ae189857c90a719e442948698752335a433c09f1ecd214e2b58606902712fc08e47df86520baa1b0c03312160d82366c5250d991f7610980aa8fab051406680fd061d04be2c6848a802b005409740e1832a069c07047d383ae231a38ec71d01551f461428ffc8f6f0b7c11647a3834a078a3c9c2190e7519362ba86a50aee19343a8c60701dd016e1a3825b1dee016c38247418daa0e2a33ac0150ce91c9e0d0862e8e3f0b9c8b7471d807e0e3238dc6a303b11c5605981b08e2300041c24705834a07ba381c2bf01dd18167978604820f041c00d46318a4a156c31885148ceb003c33a46e18dc2182428a47018a2609122a2c37b0a891bc67de83368dbf40e469c46cf98e631ec1d98c748c0f182c30385148b37166c2cb848a8d971a8c30c827f0bf915962b280ee8d93186430d80ee8d8f090412d46c18abe1452097c019025d195e326865701dd1aee5838b4117291ade7e1830c8d1b3d742c04687a2de43f22c2ccc501a6033c62e457b8b0a15ea341c2f3071919f689a80e48ceb005c3d7463f8336064c0ba40a7807e164c56980a71f7a02aa31ec54f00fa27522e1c57d20d616020c0c525030116b629385808b0b456c0c5454f807e029a2a5c63d05dd15260df80e68a830adc5be453197820c3228fc6ab22de1702281c1a503e1139e10980a689cb2f3c292915a89c714942c044e180a6) (ReplayFast.packedGroup 6 0x81e0dd80d7006e01d43858383007204dc107846d1e0205744d1820703fa09c405d90130b9a1a043398add0c3a1efa107c9c700f6015c0fe8231080e0d74131413780ea00dc0dd8137041e07941fb87050cc50fde1c183f70cc5083e01c8ca1078a0f1c70087bb1c0904de03a803907061c2c01b80d70376271c03d805703ee101c1ae820f117e04dc37384fc87ef46f48b782da84e715744ea420f80ea1c2c01b8383007201ec02b81f700a606ec16d88ed22de0fa482541e586ba42fc16d40758e2201d401b80d70376185c38f8913221215742b08925041e07942a4861705b6057438f916f237a15e41fb4075837601d43258001218e09ca325c03701ae06ec30b871f122644242ae8561041e101c1ae82db10221f0c33a85111331158663f83c11ac9140632d8a2489c307dc0ae43f38ac215a427043db9ac233f414f8de881270fec4e2407581ae06ec4e38ad50e3e14042d78394806f035c049807506823dec01b83db15de250c0df854913de02dc1d043db80720e0c06b81bb00f60714029871a806f024c03a82e11ef60d0406b81bb006e2bbc4a18f8f037e152488089ef016e24940ae8ad50a161c7c80888ee806f024c03a82e11ef606ec01b8407038a192c8808385000227e41e083f280eb024c06b83db00ea1ab41c187f9017a1c6e1f4871b0cd51fe685f81bb0cc51ab6173809303761c4443943db81260b9c301834501ae271c3fc86ad09e2243424281d907b60e1401c891a8ff30b9c04981bb038a1fe445b911310e522de00090c704c521ce38f8603068a24c23fcc0d710e60e0c01c871b0ff121ce06b81bb0cea2f0c38f46758aba15e62f285788127035c17882ed1ef619d403780751f1e06fc2a489250a1e4084049916c8ceb0bc47bd82ed037607144398675108224ca439c38315ba0f7233ac1bb01ae3dec0e286750e3e0f740008adc8acb15842b247f9a0160fa238dc5610b32122a382c0bd0a9119d62ae85790a4a1aa42f086450b621d4231cc11f09c3404c3cc44cd80721b12231cccd07723a32203cba907f60fe43fc426f8f7214745594141899a3412073c6390af1035e23180d703ca3dec05d80e703761e62073c9170376035c8d8846281af118c06b84070e161c14137870508c6035c236814101cd079e38d82e682831a8c0dd811f0f3219d480988330dc23e742b382e703ce17f2073c4e10e0a118c4a181bb0f3202ec073814103720c942b9888684df3e3c3c8910104dd1c1627089168dc3076438244e1880e035c0dd85270072278c2bf44078e22101a233c5e30315035e270846701ae1c2c137c85f1862208c1d7826e89c3035c2318943000245b456e8fcc88cf1c4406bcf1309c2118c20383832062250c0dd80d715ba119c17686710dc2432416944e1880e118c0dd891700fb149c03e857c88c7138401b8463007206ec29989c70f5d12c635786030961138601b871108c500de01b870b116d118e203803900f6015c231891b1ef60bc437081f710e5118e48b81bb080e0e0c01c807b00ae138402a852708c6184433183671c6232a470f8d671c4636a41dc87b91c5e1e2c21f86b9139238b2231c52701ae0d9c222846292b7159c2b186c892931964366493d868a180c18949318b1e15fa0bec57f02fa0b9c1a2858e92371ab436284f0922f246c4988917195d24c61e383ad194d246e6548e23077638ca48bc3af1c550f7652183fd0f7d01f6287807d204107161ee81c481af09643df80d71ff5151e6548e23077238ba06bc91701ae0fbc2a389bc922f32b41d78e28916b3b4465b4751868a1d4244fce7f19be054c69d42d1988615c445a82d1113d244e70c8cad078238c2477c93712620f3413746338c6641646574633876623ba1d0cf8507460e8431986c88c97192c8634207924205744d1820707da2642486cf85090a03ba477c3bb19490a4e1818a19052522ee45d885e91db015c0fb887091c73c440f2486b9c0a37fc701886b1bed22fe7028ca11bfe380c6fd8bad1ac11ebe08f87af04e522ee506887a916f469c03d486b8b4e26ca413d0e31ad91c667fe85488e2b00b456242398d4608e22c5cda91c3e37c44f08e2c8aa71d4c2a943f786ea01aa1f9c58b1c31035e1f988b6804f462406b918907ee009a313c5b107d117667d1825e8b1f1494327886a8b1736940fd8d648a9714248d7425da206015c88080bb04b914ce0098fc08a1b30d42a18826898334246b5829f1be509e628e820b04f10fd64b7880307ea25a2258c2e12139019e4f280668907189c2c5412f8b1e04ba22fc4410e311156260898e83ab17640ea406180c2117a1e9c483087e142c1d280190a1a10a21bec07700e2006a133c1d3117d095e22a881c840f09c413341bb814e271c778886d0b7a442405389c70376081c1c180390a4e0d9c03d90d900aa41c402b825706fa1ac47bd854b069d0df605388ba84af177c3044207814e271c10390430b223e1408f8406840f081c2de83d3040e28142de420785e206ee43685bd2212029c4e381bb0072147c03d805500a641c402b82c715aa3c140fb820706ba0df2103c2d30ff61b820ddc86d0b7a442405389c700ca095c1a086b306ba3d348218313037616442c78f85040e17f45024257814e271c12b85910b263e143fd840684af16f405389c721f6170435286ab070a238c5038ad504ae))) (q (q (ReplayFast.packedGroup 6 0x1252037c0370c6601f400386af01560d8c21683831b6a3e440378341021a015c25880dd014e027c7c68edf0afe177c222828d0c4e0e8442f8ffb098213441d68826815700dc319807d000e36d406f806f0682043402b84b1217e0374053803301ea0e8c07f8103015503fe01b80dd0682037c433899481eb0e14357835b1b6a12c41a0859b0c32177c2f282a901ea02ac03d833506f6122c31a814881eb219c2b7816f08aa03fa003c63300ae001c001c0a700061e62003c07d0c6642fc0378037014e015c07a8383000e45bc89091bd0e1607dc0ae8dff021a0502003c0370c6601bc00382e7068a0432003c0f500fa18cc01b80dd00de00cc17383450e16001c29583671812179410340f58c6601bc01b8099024a03d4086910716322c7478982970501043606e80df021903d607a8057024a00dc7c881f700fa18cc85f80a7006645bc4fa80ab233a057207ac057024a00dc03e863301ba037c03780331f2207dc85f80a7070a27d40ae837500d6027c7c880991336029c07a85e50afe006c16883da824b01f4319803701ba037c037805700660b9c30180a714120b9c30180ab02fa040e04583fe81eb180c504407b815600543ee406782ce058c066405780fa00dc019805700f6037c03386af1ea60d6c0cb830104b9019e01b803300ae01ec06f80dd014e019c3cc811f10aa2b4c000807d070a18f4081827d11760e6a033c07d006e00cc02b807b217e029c88180f5070a040c8b78f9d15c614ac37086a3024a097403390f30e16029c0a282d11bfd051605383f713ce3802092c07d00ae040c8b791031f3a1b843518037006601ec06e80df014e001c13e864b003621540438213066e0b04183820f10d5040e01b803300ae01ec06e80df0c720b9a07ac0dd01be015c88180330daa30d407a82bd024a45bc42a40f5986a084c066801b028a040c0b6407d81ea06ac03e870b03ee217a03ec2ed01ea0e0c56e807d1ef645b20d5c0f500fa3dec31981ab0b6a07942998fbe83cb0e0c2bc41ab80fa0d0401b863301ba037c037803305da001c15e835480fb18cc053807d067601f401b863301ba037c03780a701ea00cc3cc811f05b62b4c31e839b0c720bba03ec0370c66037403780f5070600cc178807d014e1c2c0fb81ab05a6380c6ff825903ca381212cc5a710e1079683f80810afe0f944a6815c83572b7438581f704c6029c0d581e5010e022404f8259014e3ffc33786a7066e0c3416d886a83cb001c05541aba0fe15fc4a6825880fb0bc413180370c66037406f806f01ea00cc385807d05a6440412e81ab01120f6c00d407d81ea0e0c56e916d01ea18cc03e803700de00cc06e82f104c6001c055808901be170c1608199014e3ffc353866f061e0cdc0f2886a80fb029c03e4355868a1f720fec68110a503d601b863306c201bc07a837105da432433983551f2200cc42f81fd220209747df8ad30f06143c12286d911950dc617690c90ce619bc01b83550b6a0d0406e80df06e2116419a844d0a663efc41983f314da1f52299c5091fcd1166053918b05da00dc1aa8f910b6a0d0406e80df02d215fc1f980fd028213042d38e4d0532342a1b8c2ed006e3e442da834101ba037c22c837107e60f6e07e83da88b316d41aa80a702de15fc33e40f58e220b6c01b863306c20bb46ff80dd01be01bc0198f911ac214cc3178b1d027e15bc06680f501fa1162299c0370066190419b80ab011614cc1ff4641806e0b6c1b082ed1bfe37e40b783bd1c0108de148859f046d0d863888361006e0d14019863300de037433a85b50c96001c51486408ceb00dc16d8dff01ba0d1401980070c5f18bc8028dfc8c5f0ea46fc4533806e00cc80289fc86c319d401b834505e20d8406e806f0066001c514803701ba037c053811f10aa18ba1b0c0370066271c29983612172413c3d7410d821a15bc1b84675806e0bc431980dd00de0d1401980070cea3e2c3258a290c8200da33ac63300de00dc01980dd068a001c514863300de00dc053863b07fe27f42bf43f3806e029c31d857f07fd06ae06e80df068e06ac1f9462fa2ca221a07ec0fd0c5d192e053857e8c8318ec1ff4639857a170a319c68f006d185e08681188b37166c41942d185f20b4443082cd10c917367688641116a0ec465c457995ba45b22b0c6cf0dbe0eec1e68d288a9314745c044e184160f9a252c565073d11b6570851309490fce12e903c87471864173834112610d76885894485af3b542e88271820203f44f5828c84c70b6c58e41bb854e06ea118c231194a26dc70b423184620f241e58cae846338ec1e68caa841f217c16b887a840f0b9c42f83251b4633fc6b182b703770a7c6f541378c661e2206bc6590afd01d621c843d1a0d00de0dd80d700ea00e409b8207006e006404a87190c7100de1078075040e035c7c7870b0e0a04dc01b83a30a1e4084618885e841f06ec06b8075026e081c1f983830746047c8de420780ea06ec09b8533138e00e43d74137826e00dc7198075195200e41e786c51c5d04de03a80d7037609ca03ac711006e32a406b81bb0e3e42942ae883d1c5d00de06b81bb006e01d43858039026e083c103835d1f1e1524382892513be1382103c1bb01ae00dc03a870b007204dc10788e30376035c01b80750e160e0c01c8137041e081c86391bd1242436c1fc81fd10e1) (ReplayFast.packedGroup 6 0x5de0bb88e0812302441818701028913e647f890888d338f463481ff1ba91166234881687ef253c18c88e687eb113c82d43e1833a066c07e8ed4874315e42e4437b8dbe25da149c0cd01fa0a4a03ec07d1ade0fdc6be418983121eec4574307877a386a0d1cce31a7e054c741413387920ecc69b40e78c160e3410f830704ae068c292813306f6180430d838506ea039c2ee86591a9220442ea833a86f7149436690bb0be2196c32783a08267095c09981a304ae0c1c4a486cd0bc20e141bd90410f2d068e12b83070c160e3410f811f0a8a068c17286010c361b5431887c283471494305838d043e0c1c08f854504ae2524366864f03464104360825b0fda1ef212bc3070c160e34110807710da0f8422c86270a4a095c27c8525217644b42f887b10b9e305212bc60b03e60e3410f822107c21164183838506ea095c2d083f50ea513e6355834f0bba2af212bc525232e13e487d912d0322163412b4459860e182c1c6821f0d6604bc29282eb025a2ba438c84588d67182c183886d070a0dec1a082e50d660c4c13185ec8f67006420b85828ea738c46d48e131ace14dc3d98bcb13410f8608f85c10d4a0f8408f85c10d4a0c1c821898d05d62ba4859460595ba1812183c3070ea61fd44ca80d710211fd63058753071a01c43d783848ea70c1c3a987f513d213c6353865909e11fd618389328ea70e341c283070c1601c43a943e18a4a2af41f04307860e1794183894d22d90c1e305838d00e20c1c1c2857f0f5f1aac3d743078c160e34038916d070a0c1c2bf43a18a26173c40783a103223cca3f6cf8d0152015a3f4c29b19f51f560ee90988f87047c3de834701dd1eee0da87cc8f6f2de43ae41bb99fe06ec6b1430f815200ec187433b86260cea097c12f131917b62928abd0bd91ebe41c85c08c17001c1c6427f8c1609fa3cfcc19040a323a3c6c9cf109d1e26709843d1a091e0e26c84dd09be26e22e4c5c918cd12b63f484ad0fd91d7e2fe915b04fd1d7601d81188eb308b4112807103e3099c0f8441d9ace38241538d04830f06c40c3841c89432164868885c8937126c41d84a11089126e256849b107d1d4e41c90fb1265189e1cd91170b05023e0478626866b1d4c19a8155053e32c23a9cd7f053e390a392c51d0e490a4e04882928e8b029c2be40c5818a41e20d5c0bf0355158e2278de684ab158c12a42fd85fa228a392c2051355036e34e80da82eb06e40ba46098c1216f238dc08b12e51c664dd85bc8e23097c363819b1f7105de18c890e827f04fc0bb47058ce23f82087c111021e006a2cdc59b113d1b7e25188e88db3026c40146d5823e1b1c3de46cf8abe26b482246ad900a25ec13a896082030a3c14681011f61095612a87588d1f001c178820e8cfb19f41fc83fb100d19f6402867587fa25ea337cfd90cdb3e8c77b464184da20620e7c671039d18f61c2838d00b23f4231dc28d0c730d1415d83128c6709d440f44b19df630d4258462f818216c43a945d5838a2cba2cdc59b0f19170e0068b2713922cd217fc2bb05fe03ba1edc3db07f20fec42345b981820fa22dac53f0ba9034e0698a4304da1efa1f2c0c10c760f9203cc079000d167e10f80068a671a9c80042a982ca0aa2069c8930a66225a068c0d301a1166e0ab815918ed161615583e7050101f603e82a7053634322bcc217041630ca299c46f112113f63368f0289a33bec0e244c1844e0b8c5be429d853a06ec6af44b187ca0f8c0628f78892b017c15e87b688d70774113446588ca40247174465a14a32941de8ca888c707c417181ec88b3269c226891f05d5078e11382e303c511562178e1488a7089c1784447923a359c71882111891108e6b48e390422312a164c08f15a904a61cd8119025203e4164430585720aec182872501990fde14e8cf287e73b5c797845286ff0dfc56e43db908a0ff44ec40c1818225c21d1c3e9018213f21d0c1cf08c90c36407830d1e150e6e0088af6860b0334182814486e304a4164436b8c56108a1b0cf0d02850d567858932861b176c5eb8e9e83cb0794146859f06950796186846b0336167c0f24351805632220e7c6790d021a140e7427184e20a3a19dc3530a290cd66bf8cf102aa320a187c16509cd08a6114820e8617201404d88e881a7161406980d5183903466518e0901a23112046c08d06d50c1e41c90fa8193005c06480fc860339d473d83b31d050b3e43b82cf11110b462c8919c84c3098416883cb079a39ba168ccc3079232fa160c8e701361ffa154c10f02c2007c00d427d8456083a131c5e10bd21452130ce5b1cae0f3c65b425d888e118212cc7f5125a1fda107c38d0e16020c42f4207a19e24620fbc3bb1cbd079607e828e835708f41304197841a42f20becc35071505b62d8882082bb02ec3ac414581fa0a42092c28f1e5e1062086d0ef1e5e16e2081c5b107c503fe34f8351202a275a07acc150eba10ec3a240ab9c920a7c6ca407d9c820a7c691405786161d7c02b846280f731c41d78d2080df193c322875080af0f2c8564037915611bc459400780de0004055807b00ae01f400384b1006e18cc037811f0682029c00091bd0f3e02ac6da8f9106c60e8c3648f4f10be3fec49b83ad104502ae388806f815601bc889407b8a564442037c0ab0706015c03e800709620d0401b863301be00cc037807b088a)) (q (ReplayFast.packedGroup 6 0x2c741018aa3229a1bdc35e8b3880ff000400682410a6e0aac28d8345068201fc8bc8aa3006207ec89b407f800200341208537068227cc03f809d0e4a2a8a04ec001055606540ce8a2d1466141c04d9067056605c4425407f800227cc03f8241001a081415581d3068a0d042a6861105d2089c51680e70a0d01fe120800d040a0aac1a28341019644942a6400180020264027c1f5145a266a000c3470686000446882ab153a155a000c07f0556000414083c1157d0006000834506820bac00682410a6e0aac12786f70d7a08045054001813a01fc120800d0402074c11281a7160a28ec55580010496013a04ec07f05960272027c121009e2dc204ec00d03a61fd40d3407f8442029c0708241001a0d141a0807f05f216a4883809d056603ac1258b07052a2c0a075c3470682223c1a28347059a223204ec00d068a0d1c58b87f90496223203fc221014e032c0708241001a08041558b05147600ac03f82b304f62e0a03fca3b00fe00341258343068e0d045b480eb169e2d0c11982f50e1a260c369831f013903ae5b48a3b068606540ce8347068229cc0b8815311ee03ac47842218f660cc20d3c00d03a609f2070c2ab22f203840d38a31079a039c58b41a7801a092c15882ab001a074c1a38341034e000c51f822113fe033c35d42b186860d1c1a082f684830ac45ca83430d1200340e9855904820d1c2dd4559801a0d0c1a38559224e16ee8838b3d162a215c5af45598ab20aaa198c67f0cee1a141a087c285630ac404c82ab06860d041e58559180e197c19841a78cfe0d0c34481a70cee1a141a0917905660cbc76d85bb0f850ac659e800d06860d1c8838a5716be2b6c58a824b056224e22a6c04b004a146c29b854c82af055c42547f9801a29845b247ef823e135a39ac5d10e6905662228ee682af055c6938c7b02b235123dcc02113b91e760e5801309391db601e90d682af1db40ab815319d11db666481551d0d1aee35d800c80f701ec691472b95c60e32236c55d030110d621a82f319150f4e1e9843f06ce0044009846c886b3bbc63c8ce10786339c29086c5002600e460f82a519821fe464a829f086a32ca145c663014e1bfa0ccc76d0e560ecc0cc83ad1d2d0666571872b076e0eb475c40fd833206440d080fd05723ec4145477188322a9a395cea90e561dc43b6477f814e43323b8c3c315c63aba3b6c76d078e276a3b6c7b919c11b8e0fa87708db7010c5424665877e1b6a187c1f5061d18ee17180068c470ca431143e1831e0f8231ac0a70efd07be1af83fe83d307bc28885090cda07a217ec63505f9078e0f1822c81b706d406d4495868a125207fcf3701fd0f9601983e4855300ec15444c1898208b20cbc52b032d16360dc886687af144c31d429d86220a72037c52500dd056e05981350722056c37187570eda0f5c332879c8487023412144f98d4a17847eb42578b1a095a1cfc84b01361fba047c3a5011e0e7a1f6c4f907f20fb448047cf814e09ac2bf907f106e1f3c33141af835a06bc3e6446b85d611ac178477f80f21dfc5a3483d8176176241dc6a30ebd20de293827302d9028e2938950803b00740518c12904f084454a48238aba235240fc1f3000d1ff6019917c8f730eec75447b38cee1eca18ac2c101360c543fe47b38d12170209cc17902710d3e2bb86a50bc20d3a374c59b10950dee1bd884a8cf31ecc33c86810ad6073a22ac43908a9160e47d86330fc50d760f9835c83eb44540fa42d38cee0d14342834117b901a63dc8fb500d107d640f82d30b06442c5bf8aab001a27ec58e81f50dd10b4e2c1910b22420b4a40fc583000d161683f80e68b0707cc33b81950d0a00ec04c910d0b0a13dc1cd91170b0626522c2c42d08a2161240cc6051f951ec605d87b08f6b00fc8be473588961cd237fc869173109c6354827086b301e41c64271837e0d620e6c1cd04e10ce619e8339128d1a3601481fb04dd07de4e88e6903ee32ea0d5c5151f4606aa1d1c3a317fd156e2ad868c8d9b14843fc420984123ca20bfc52502fe27dc36486cc83eb14dc12786f70d7a1bd437f852303ea45445ec87b48007000c3fd45ad823e410a12bc0a70b5a095a40bc0c12031091e7d18246901f0d5417548039ae60ecc6bd47f9809607e454647f78026005c5bc8986826745d40998d2f076e34a2130c1a504c11fd61128006860b1a04344858f0da904e609c884a829b0d04380814c84e30c141384731845a083a27ecf2f21de429a1f4c4fd07d11b5e08f90fd0f79119e0e9800d08cd0fa61ba89cb20ca0fa206cc8c30e721b5c398915d01b113f61ba867309f91fb6003820e891f1954332848e8dbb157436e47bb80da001a3a9d0250ea51ec600380e88ea7001c07247198a0603ba381cfff22d91c0601d803501c90b4e1a0834505a5155e2ab8a5b14951b6e1e486da8dbf395472b84311cd51b563398a0e8d6701e4811410d864e04321a5c0ef05760d2a0adc1ad02b51a6684c859d0e0518c601f88ca88d330fc23445678d3218c2281c56704850afe07782bf0a0518c634e897e8a77406c29d88368c4f0adc138409185720244066437b895e0dea2a2c54511cd0fde47283f6863b0c744b345d3814e094a29fc45b0a7e174c30745d5823e04da2a6d0e10a9915ce2b9913c830b061448a45c9901e43ac1c04579985a360a2a2c8c911d5) (ReplayFast.packedGroup 6 0x2f1c1d88bba80bb06f47f5400b8056112407d805d00160594611405d805603ec579803b000a0214060801b06a6017421c835c801700ac22485cf1f76002c01d80ed010e058405240ed805611242e78fbb000a1364066845d08862f1c21c896e801703ec01d8feb02c205942b78ffd02560332004c183022a0024015803b09be136c26e8c01086244344d0874f0e7e1d243b0840b08120ecc00580ed0a0a2d8478e8f21072e443c1b0915f17bd0456004911515a1002600491151179002634a843109c224d2002c4dd000a00240ca81f9142a300408a8613151e07cc1088f7d158d07e60ca83430d721cfc004802b124624ac08a87ad030610e407d83931209065608a80050d2a44640c141158012137c26e84d9087a11d41dc834a8013002449740f3804607e40e44009805600fc00283a70d2900160028115085a10bc2198009032a0ecc0794115822a1d8c3a58aeb124506563b1874b000a3bbc5758bae822b001426d84dd2336102c076811503061144497411580561d74004c02b0d1629f2002c4df09b613742188115081610240028008822b137c26e87630d7e1d2c3a1836d06de13ec20240f3805623040ca89048013002427f853906dd00ae45c8115076a00ac0c18347089e44b426e82dd0d2a136c1e5802b03060d1c89f88c101e6102c3b1876909b2184423943cb886204521a3c11506be0d1a015c8b9022a00ac1dac3cd114900ae015869505bb04541af8347022a22e416e83b511350b762ae8ae100321c22015c8b9022a00ac21b919b0d7e1d0c7d38922822b0f0445c892f03060f2c08a88b9120a055426f84db07a60fa416e88fc87d322e4482815509b613741f482dd12050f4e0aa84d910b1045622581830d8a004c8cf869507a6045444d84110dce1082208c4d50cb210421e5c18311720f2c482919f0d2a0f4c141889b08230eec45243cb892e29a40c1843b09b2467c34a844511890f06777892e86872bac1a18a1e877313ec24487668767171c079841086bb110c5e3434b89be137426c84750ece1dac35c874306950d4e26f84d90f06104c4da434b880a0dba1a3c8b9120a0f2c49743458a32069c415434389be13748c9434198b6315c1e38c1a867735c41e68d7a86670e2c61a81a6866335041c442f585ea3b6a196c11f1dee1ef2119c1e104650c7668c8c6f0772345207ec2b703a9000600080fc862f000430b408d80020232189c001069502460008090839b00040e6430180021a6215fc001057d0bfe00082fe85f3000419d429380020a4a17bc0010c990aa600082a883cb00040f241e38002078a0cbc001032d0516000814485eb00042c642e98002256a033c00100cd0b4e0008564859b000425242b380021b82158c00112610abe00086568473000411c42ab80021f7214ac0010d910a06000857a80bf000402f401f8002007a13dc00106a509560008312847f000411f42138002084a106c0010419093e00089ee835300040d4423780021f1a0c5c001031503be00080ee819b000406640c9800208dc00c80c8849733bc6818d09184a013c4134243863201ea120c101119908ce19685d8844300042c7411b806a046a0d9cc351ef246f206cc1b304ea161c05980d9127d08164ab831c84073e8c80942018dc6001a0ffc6a5069e3c8a023c365008d07ee133822a82ff00040bf41f58b7a07120d7c00109cd069e0f980071362069c0d781cb03e640741e684688397069c4d881f30396085c0ff870b1b75072e0d389b103e6072c100870b1875072e4d881f30e1631820d7c1af034e26c40f981cb04023e4460b41cb835e26c40f98f91183d06be0d389b103e63e447cd41a7936207cc0d781a71f2232b20d3c1af034e07cc4d8870b1f3240741e68e3c835f069c0f989b1040a06bc7c88c8e835f069c0f989b10e163e6410283cd203a36b20d3c1f3136231343858c47034e00f43cf81af079a313a0d7c9b103e640720d3c1f3039626c20cecb7d1e163f6a0c0c3010af2336c15381811d323a3469583b7032a3a520c0c181032a34cc1d98d3e832b03e41c941818cca3aac1d88eba80f701ec6938d2303020f1c63841819a46065469081811a3e05cc3da419580f60eb4693418180f6349c1df8d2282e701e4000807b1a4e348c07289651a860eb41df8d211a3e2bb44ac876480f701ec67f811f1a4605cc69083a91a3e41fc3e780a90a9e210c8ce828a82e701ec2ae80811a3e0ef40c08d2480f7000467f811f18e2348c03d83c1078a347c6928273014621b4157417180f20e0c073415380864122090c001048503ae36c884a81c320c42b8882e80ff0374341404f8a42147471e400d8002095438c400382162122000c001009e00340e986890cee0d1c1a080030b8201fa001c04f001a074c1a38341000502760d7878c80ff089c03c87bc80030bcc000404f809e2c741a18345068201fc58f809d2262179418b407f80fe0004379807f145a00040278b1d0e160d0c0ca819d068a0274228913102e61794199409d80fe26bc000407f80fe29ac5519107053e2c6203fcaa306ba07d403f8a3300522cf48a686f50d72013c58e8001001a074c1a283410a56056417490c50b8501fe0068b3d03ea28cc308868c809f0b2c1694001800201fc0278a3280ff027488a800100fe2c748838b19053229aa04ec2ab00560904006800100fe)))) (q (q (q (ReplayFast.packedGroup 6 0x14ac04b81850ef20a3a0c2c0792002029c2e885f103b23e8c0828f0b030a083c15b81cb00d506162f8860305c6107a082c1051d3e206429d842882eb174417d8aaf0032091a093c3a50639029607a8184812f174404b828d014a03b4329864906260b0c060c2f30181029632e818b0a56174404b82910b62199c00c8a4902e9025e04b85d10a56231a04bc097002619ac05280ed0ba212ac32e8097020a047414280190a56062c01385e5129a065409381cf06ea0bf20cac5b50c1e143c1d283e3038a0dec75d8ea70776337a052c5d1012e0064295818b023e065204bc5d1051e14ac32985d11fae009c0c582fb0a5602942e887c1012e0ca4255865d0ca619243de819503b21d4483b8159023a253433e8196832b16c47c2891682a3055468240a58316194c32485d104ce0b0c28a80ed05a605d204bc2fb0a56062c2e884ab0cba194c324819504ce0b0c28a80ed02a20b4c08f85b1012e064c27b80a4832b174432486530a5606540088329095619740138fd70f7a19ac4a684450cfa04740cbc37b1c5d065613f81aa8317009c054406f84ce07b2019c2c3044900ae0d3806a804f00cc0158f8d000e083c17880dd0bae2f0c03780271c6231246b3821110bd009e7c68033000e083c17886a301ba00ac2f185e50c320b9c264819501de062c013837f1329009e2eb8027071635247ed81a6832b3e340198007041e0bc406e802b0992460c0fa40dd8066001c10780330a4a193c7c682e705e224f4004857c80df41d4019c0330cb2196c037911501b901be019802b1f1a01bc0ca81bb032e3bbc0b2803b062e039c11441978376065c03781950066196c0158f8d099206f40fc81a51e4e0d3c1968cfd1bee0a9c6b041f98c8a193c00487590c0608820dec1bb00de065482f803300563e3426481f90a4a06f4004834f0be106f6292865b0c9e0cb40ae83d70af906ee03780330cb6196401581ba832f01bc019865b0cb200ac0cb81bb83420c3c31f419780de0654019865b0cb23fe477b81bb21ee059401d831680df00cc32d86591d9e01bc0de86811dee00ac01986590cb605e476781bd00de3e342e586810a4a19143278197045217c44f8822503b207c2114c659069e1794228832d034a1b7450041978d02193c30c819701cd06f626481bd03f3177461041bd8066191432780ef04aa196c32c817900de417c8878ed30a4a3e3426485150a7a089411390eb05d644642f28829132901be019865b0cb23b4c0bc85250056157c0de85d11dae03e4360806f0c0e1b6c29e80e7058d06f6019855f0cb619143278f450d9e09140de80ef21ee0e6a0dec55f0a4a1a042e582330d8106ee292863f10023bda0cac0330a4a19143278f8d218620542af875f1e8a174436081e104fe255201bc037115d06266fa8d6d053e342a002c0050dd9060e00286ea81ff00143c040ed8ca6192407740339f1a21ec264803301da17944438f8d034a060c01580ff100a06240e280d912d50626264916d1f1a06941ba88410c0a0bac4a58f4512a637a207fc0ed0bca13247c681a50066060c015916d1dc6221c0c480ff0e721dec3e585511105060e019802b110e44ec7c6887a806700cc2df40ed81da00cc2648f27052a35244ca40ed89923c9c064c6a3106a265205cc11f046100ce05c803281831fd411440b98b321654131918309923c9a019c0c1145a02e4264822d030602e411680c1006600ac08f80ec818302e408f84c9018208b40648231030719cc340852b0c3a0e0c0ac818188c245b2064c4cd0301030605c80c9018226bc0c040c18a5a445408f867b0ce61a047c6880b14ca41347d682f303f608ac0078013093a0b1411b859710760302064c52d222a19ec3398681099643dc4058a651eee07440fd822b001e004c24e82368173060c01581950bd213e4064811f017106560c180c9023e08c4264802b03ea060c064811f0cd600447c2854683070324339868109860b340ba418189861a0433982cd0ba905d608f89168193047c33986810192130c57182cd07fd032633d86811f1a13244058a2d0192165c87b86cb05d622740ee803322820dc474f835481931b540b38163145a00ac064822702ea1cf2064c5bd10161b540b38673005603247c684c9043e00cc0c082eb0bca00ac08f80330ffa19ac1ff4181823e1a041b8808b038a38cc71183b71c5d05d61138993042612520aec1bb053a1fa4677412b825638cc1838e3a825704ac70983c31c2d04ae1df87a2822b41dc7a140fb9d8e3612076c3ff22fa1c7a06ec5291dc205e2060cedd1ec502e626480a5838a38cc71783cf195102865a3852701cd021e02f822680bb096c84c872c80571d4c052802b010e037405c819b014201747fe809f0d8a3bbc295866b088a05d42f282190cb6194c33c8702814b021c06e838c8057021c05d819b014200ac02e8ffd0c6a05748938f010a163d1419580f90cd207442658d410301021e0dc807901d101760dc86b2805706e435984c90515006e10e8d66801733842d48ce28013147c00486ab0c32095429285dd113208e2004c6ab0c320954271400592460014004843d005e137426c88251f4d00264978005005614ac01f919f124e1a52002c183078200ac004818300761124005805d000a00ac01d844901f627c400d4005805611242e78fbb000a022c109845d0886) (ReplayFast.packedGroup 6 0x107200dc1e505e6072c20e8d670036079429581cb1a0a00cc031c29f1be100ce2e880330be5006e031801b1892072c68281e5088a38b4078844b1c5e10b40f98da9044e012c3dc8a2d02a1018e00d838b039634140f2852b0a86018c7fb8d67053e37c420e85d10a820adc25581d50a2a3e8c14a817680c7006c1c5806303ca0d940e58d05089638bc2228dff045a07040de8f9d0bca20442488b528037072c68281e503e60e0c0ed801b043e27b20edc1e5088a38b470f845703963414078844b1c5e10b4718852b1b52162c4e481db0ba21d3435c82ad0d7e1e2c206840b09fe11e423d8a911c461844565808f07c2113488280171f6107961c681cb1a0a384c01787891c62146c0f2852d210a37fc0d586ef1b5107960e589f51ace384c3c4838d0b3e069c1f341cba22a3bbc0e781cb1ace0f9c70941cf83e607360038446839707347098439086238bc71681cb039a384c2188e2d08720a0c71741cd885a010c33541cb8dca07ba0e0c2991be1060e0c18713049906f67b08017054638220ddceef0b3506ae3d390811f4d06963258eef01cd0676317866f0339065e04d884a832b045c4548080830b1bfc168867c82ef10948828f5f002e286a0bac4d3115209d43e9415182a232a20b9c1010271055e1e3843482a709cc61583e281c30664762409387b603842b8809282931ac47844145804e045a0a1c1a50b9904fe32782be824f079c1784121804e15fa060c52509e20304278857e823b3f6c22d819c8237424417541118efa0e52082c3fd07de1f9206ac22d0201020668b8cfd010203541df8d1c81ab0ea41de8d1508da3462040cd111a2e020461380d51a3a0f0c2668d1881ab02046138079070600e468b8d1b0b5e149c1b3811f01aa09cc1a780a281ab344c68b8d1507c60f5437f90fb12d902060408d1d1a2e0f0c1e38d1915c631ba040cd1b0a4e345c06a80650b5e020463780e5075e201c4118d148103345c0408d1507562b8c68c4101820a16848a78101037e1ec48b28105910e16b4080c101000e03940808007014e1e6408f8fbd0c62182a080cbc3023e263434740e98c3203b42ee85e31f45038e882815c81bf07cc0038741034d030635883210b7902e605c82cb1216069205cc0b90c12144c16584e481730b2c34340b7837241742b78179022204fa056c635202501560f481a680a72bec02a8052814b0e242958330812f01d421d8d00811b200c6b8406782f2055a02dc49b028612b425784b71089014e0298066806f176c22f400d8c66262a000c0171f1600042f1852d00f2016a000c017011a17443168a67107a0a4400c8f47051a00040e08f8b001a030402d80df0ea5003604685d10c5a0a3474f800d0002070400b8f8b004e029c3ce82e3006d02360469085012328b407240379e161efc01b8573063e1282046c079002e3e2c04686a300b5023600680170cc201e439580e480b73b34229400d8002005c2e8864f0c8a18d408082bb05f21d4c06f838a8003005c05385d1011a000432786450c6a02940f286390e8900062e8801700020b5c0a282b90c5a033418180e90d6e001a000c19b0002009c00b85d1001a04047d882b7221e024402d85e505c62ca40d3817700f5016e74f80bd016e066c02d8792812317440cd8017001a3ec41488013004e0684155400d817a02dc0d080010ba2023400b8f8b004e2604090823f0a060ba417585f10576025c006865120360a2c1bd86fa80031744000808d907a02ec3134001802e3e2c2e8800101223c641758293011a1a8c30c800c81230004056803f057208fc3e88090815b000415c808d0576009c0a980171f16029c048800d0d4602b2000c0170002009c05c803f055503062f2830d132902e601380170ba2040415b81531f16029c05685e50c760b8c59481a701c605cc4888fb111c902b600b85d10be2056422581391e1613d44d240a58b6202f40e640978d4e262202dc5d10be219442208104802f00cc2f285e90ba21974329865b0c92016c882828f07e60bec1948017012e080c0f882eb0181016e013805b0066197432d85d1014a0ca489c90a10032025c8bb80e4814b016c052820f0066179417840a5804e016c01985e50bd2174432e86530c92126405c8a2d03160294053820301da16c408f90b503f602b43cb8445020b3c2c38140b980b6196c05c80e5012d02e6013832f0066179432e86530cb6098405c82fe814b0aec161822280b700cc2f285e90cba196c03c80270316025c1f990a105f60ca414280a5020a181c15d860d03fa046c1be8a1100b5046e3fd82db1ec5041632d80790316197404b80b901d9029632e80330cb601e404b90a105f60fcc2f485d11f461f0416180ec80b70e7421540338cba196c0c28033023e016c03c818b0461016e0c2838c8067174402d85f10a5a194c32480ed00661cc415d87df062500ce00380ed0ba2016c2f8852d014a0aec01940a580f2062c013811b0ba2016c32e9077220a0a3c27e83290032069459482eb024d016e0c2865d0ca6196c32485d10bc604140ec80ed052a3b5c882828f1e5e13f48ad82fb0652004c00c80170ad63eb402d87870eb1016e0ec805b05660292082c185071a1744255865d0cb6194c2f18649030a3f5c7d18105023a45bc0ba80790c76062c8828149177a1cea0c2c5d10cba194c32d864906be)) (q (ReplayFast.packedGroup 6 0x45040d2815e8113007c036801502d205940b580a520ba0584175808b011206a2045c015014a0bac00f806d01160226097808501120442045c0a5222a05840b28087810e043a00fc16902ca05ac0528161016e1eec00f406d814a027c052806d02ca05a40b5905d0db618f2036c16902ca05ac052905d046a0584036808b030a06a2045c16502d605a4052905d011501b605b806d003f007c1c5409f82d205ac0b288d7016d00560b4816502d6029482e80cd002a022e36d838c802b02ec16f8165014a05a41548213002a022c04f904f02d6417411a803b0b3e205c8a081c50062072a066c0bb05be05a40b2816b014a41740b0838b03520d6c10980150ce209741c240bb82ca05840b482350176033439482ed025a45b205dc0a508a2001c04282a9070d029608680a502d21ca2052c1650176001c086803b004e0c6c30c9117062e27c417383730252118c128850d014902ee086810702d6059401d9117062e0e6c08c91150832009c18d80bb0b0a3bbc1c28f730f7a04aa05dc16102ca080405d81e2821b00ec88b810c82230cb4019410d846a203c11a893302d200ec3828372820f029c3db40ff863e212a04dc3fb013503ee07b87a8806f110401b40d987de0362061c3f10185014e3dd805281f3005c21240f78036174a070c14f0629034e08483348137026c0c340c38946056a057c19710110286349872e812b0e0c10740738962069a034c26b006620dc060866280cf0f9c031c43d0101010e28d81aa803b115471a84311c2d00662bf801d004e044c01381010f7a010c0ee80a904d617d400c80f71f72451c1968fb30592045c080804303ba3bbc32c85e505d6050a021c11f003a426c07c8710806b16dc7c3401d806a00ec0728043006a0104080822d003a11ac3cd401d8086018c8bf801c80c7047c4c687bc8087010c01a804101a9010e021870100c6039c3f7406382020b9403180111f26158c03190910021018e3808031a2b2221a014c063006200a4666406386a2360a02ec5090a2217fc20f40518aba124a023c42d0cd50046080801d05be0b941658011008e017444488771116221c00d88850f9606d423785f7067a1a4402888791102018c3bb877305aa17ac2d485a5105a03fc425861f0c421b0a031c4ed21d21eac24b8883021a212a02ec01b0cf9011e080801d05ca3c9a00ec01b0f51004600d811f0022007412d804720d61cdc013884b0216028408b9171110d011e0ff811f003a096c00882cb003602840c5801b0d5a42640e2811f04be02bc013805d05e6212c35089630ffe0b0434e81b1192632243668ce2803b0044080811f03ba0784175861908cd00463548101023e0834008865b0a4a0d6c132819303c20f62008c11f02020b9406186a905be006c03182650b3e086c3e5811f0d520d6c0c98ef7020209940f08027003602a40cb801d002208f404a89a904c62ca43358560803b040408f86a904ca07841ad8191031e0d24013801b0492011c1318b29022e31e463d8c6b003a16a413c40478d52142c314907702ee03bc2fc83f50882011c08340638cba047c07683290c92009c00d810105ca0b7c08f84d70f9602a40cb80631f5e3bdc7d9825b033602fc10c859f0a7e0e2a031c73b0a560564246837b01c23f14674401b849204040f9811f019602b40c688330176404c00d802700ce018c2cf821b00020bac1a481bf1f1605ec0a6813104ee19747d787170c621bdc09987a501f5019e00d8101023e20cc0f0901300f2019c341822c80cf0ba42fe401b820240ac00d8101023e0634175806380f203947de811f0202404c3b6822c8037047c809801b011201e405d8edb00c5006e034810121ca21ec0338885036e222c00d80731102034c2fd887881a7040408f883303c201a4809823b091501ce080811f1066077c05d814700e60bd403140698202019c08f883303be02ec056887f132a01e4445877f110a12a4053888707f20bd426a8eba80cf3d640804063823e0394569871c8037047c080818d10ed0026889844b08a2018c0bc801b0fe600240b981f31096019c0a8838307860442031c0790f6a444c225844501a6002401c89cd015216f42b9814b108625b44bd90e712f1006e88980d300c6112c0048811003601e434381c480370e0c889806308a201ec74084451cfa0024741852b0c2210b40348e7720221bbc29a847700361e3c1a241119d0e3a146bf8e7f1cf22eb4663406381a6002403c814900c616f40884149801216f42b988de81a70bcc0698009235615cc44340d3837601ec1c190c700f200240698f7b02921ef400380331c1a383c6b18e0703e61c52069c0090b7a00e4889838306c60704863807901a60f7401941c189de1d6c20b85b8837711448894181820200ca004c1bb001206020dec1790dd106068898445070606ec060886d030105062c88140837701e4060838302a6071409080a91096054626681ba828341c41f585b9014615741d18a030836204a034cd7d054a393a031ce4f0c2a3a02019c1e500361c2c00d81cd03ca14ac03181cb083a005c212861100661114716842d1c62359c28e806918920e0c70f84770f1e2a42034c1e50a56018c0e5841d002e109430881411bfe38c46b3851d1a0a00b400d8fb71c3e3dc40348da88067018c0f2852b0065018e6b381cb00c63412019c1cb0066) (ReplayFast.packedGroup 6 0x153a056c00122f902ae0008f828153000405440a780021f62052c0010f95026600087e0812f00043f3408b80021f5a044c0010fb501fe00087e280fb00043f5407980021f22030c0010f99006e3f28001811600040dc807c80031d4c04b80a50116029c000866300c223648c688af00f20e2c1bb88590036236c04c808900fe05b428a84a30732234a044c0a5011601e403080a70002198c46c838b06ee006c46d918d115e21642f4808881331784044c34d11b901fe04580a5014e0004331807900c21d4c1c5918d115e0ddc42c809902da14541cc88d3026a022200dc07f0035029603c801b0002029c05280ab07f20e2c1bb80ad119e11bc46f807f8916186430d85e70bbe01fa056c07920a502963a980978d160d62030c01b00c20bc404b801b00c204043a98031015602b419280a4815b006c3519183024e20848ce862b090a1c6a04bc01b00c20b9c3a98097065e0cdc31686a3219602ac18081b3034d01f6000807900f9018603080ab81160a2c00040978002029c48c83f910de022e81a808b07bd02462d38156811742fc03c899d0bdd01fe169816c80fb25946a1824f0515006e03c87ed003608b2030c0bd00f23ce2006c00d0e4201f408582428073018401c40519cb601446fc404d9db2221a000c00100fe00c404b808b003701e40484001800214843a981c700fe00c404b8079014e032c05680b70066006c6318fc5041201347518541015502de0e380790066089c080400180fe00c400080b91b95000603f80310ea602b469f82a71d060a7c72580011d7a01e463280cb016e1be475240b980fe00c475e851d00f23194065804b041200ca05bc07f00f215047ad86f0815b0d64228807f002a045a03fc03300f2040407b80e5064601fc03c80d50065025e05388868073016401c40578a5603e2005c0a3012e0d7c005857f0dba196402b400b8016221a051c0590b79025e66682f31912028c63b809700620a9465d409799c6025c67040a39dde333204fc0590afd025619f818280b30164056809480b301642c883eb0b821a940518384812b00c428f85250bda15d446a803280b30254018809f140e02dc7ed8059070102de04a809f20e21ebc2f6409fa0d20254018859110723f6c02cc05904f902560608375012a15dc2ba88d5051600ca04ac031128217b201cc57f018200e404f85e507b900e60608527006207141b389af02a600e41168094815702ac69e40a58efe383a036c06d21b9025e04b80328017002c019409b8dee1af454883831cb9022e78d80328053006438781ce8033029474c80610066040405b8019043a317c0528e990a521f2c0678ee11999006600c80bb021200cc08080a51d3200c411680650172212c7298e97016e047c03c80c10c2a25f401490431dba077431240299012159c04d4019817600cc08080a51d3200c411680b91ca602dc0f9811f131a00a42a180790a4a0a042ae808b0f2a0062014c6111b063a5c74585350a920a8414b80291cea3c7c72240bb814a3a640188e531b060a9469540b9814a3a640188e530172009c052857f1d3102de0198101014a3a640188286814b15b40198e97012f16f47e24087810e0f1c1e28e6e810f330c1e18cbe80fb01f44c1864100fa267a038c33b190101a601384ce80a316ac443403180d2149c0388027157a00c4053889921f6410c4c6858100a21e6c019828b010e0dd48b6405180d2025c29380310b2601c40138051014e0294175847f03ba064c0d080bf0d8e3c1c0d2854f12523f8a052c5a30061025e8bf803080e300c405b807104ae410a038c069016e0bcc018852700a2025c113807100ee2d6c19b884b001208142078530812f02dc01880a70152014410f80bb014a025c19280d10f9502960188051017643ec10f8069016e06945e080a3014e02a42938b5b157a031406680d3071602945be40d3866e06f2066c3650b8a10fc0ce838a818b02dc03485270b0200c405d898d172502ee03480b70062149c54f40b780621a9478a85c1023e00cc056c0c1051500c60608061015a00c401940ad80d2018417982730a4e030402881c50afe152c615855b02a6031477d8171027e089a04fc1c506ea054a028c0c100a20602039c3a10845014604f807300a201a403082590b2221b4013898d2086028c8df84b10e4e0bba04fc09f000e0cca039c12100a301a42938061015a014405b81c500e6101a05bc0ad016e21b482182af066d02b603080690a4e19f405b80ad02e200e48888141051502de2c8828a815b0184054867d015a040482185c1034e1a941cf8c11194502b60be809f813e01a483580a3014b3bec145409f80c201a413984d0812f0bdc19b4031802200c2045c6af000e3d340388193070a18748b7855280eb01d404b8e1681131a6c16c8f88810f142c289855d020500362c1800d042901f6406898504d2206a034c0e700c30d64053857f0cb6018413880fb00d1018603c838d05e6029c139838b010e1964299865b060a208432d8f8b014e0ac40308659060a02b408e8645052a18d40008309004e3bbc17583f70b9201ec865807d01a60fb2043c0a702fd01560f9805480db1e8410b820b186d007e84887f0802b01b40c09115014a05840b28015010e0054044911502ca264c1094015803e01b400a816902ca05ac052905d02c2167c0d481cb004e))) (q (q (ReplayFast.packedGroup 6 0x56777800c802700347778012801b003400d8013189d0036179801d1a16006c62780211ada38f4027806d054e062470785d1002e015c29585f3084218442168e370ee23edc0788e21001a1ee4024804b1b5a0adc07e8fdb002a0a52006cd6d1a160a9c7078189002e1cd471d801d02aa0034657401d8036313c0098d0b1c0a00744d782a51ad9007605180331c0a38f430a8d0b054a35b400e808907fa237a00ec0a3006600047ce86f3088a38ec40884eb0cea00fa00dcd0b0036007470282a505e635b200ed1790312006c1c18d0b000e07cc71e8e2122f218146b6802d0a6a00cc00e86110a910076051852b217610944a680d28037342c70d843d1a1600bc003801b1c0a0a946b6821d1b5a010c71e401b800e07cc8bc83e71ad9004e70d80131ada148c00d8d0b15ca1d1c37e8d6d0a4600940328c3d0391006e00d83ff007602b200dce1b002635b429181370462006c4d087470dfa121c707829b01e60a846fa8dad21463812009d1150025006e21886e51c6d004e0518d0b1c3610f4019871f03de00f4802801310fe029c42183f90115004e051805f0065003e03180098012007c0518051003100261798005001e002400d80e50025006e00f81f707860eb45718e608027007c26680868013002472f83bb00162b8c1db8e648013399c28c8d7500523bbc00d80090025006e5a480e50015004e04d8e66801302042958d750c22116415380f90011003e00f8e691c0a028c026400598ae0014629803918b60eb41a080e518a90016002801f18b500161df8c568007028c44340018036003c3988001000a007c3118791010a003c172810101c60004172810100361e44042800f00aa009c35186110c9203a40f580df000630946778d0919ea008c1374001810a001402a80130c92000408081730da201d2000c5e300263d7c3168649003602140078059000a01542f28027044e078400080371a8204e2009c0130036003c2f2801d005608b411384c105c60a547f4881d132900ae00e80050036007c3518661002e004c042800f00aa1794080802b003e0b9c3e2806b00e6069c61a843b049500ae00d800f0bca1054041806a803b001400d801f0d46198400780e90e61004e00291ac801f178c0e8800500aa1794009804500820074300800e803b00740208045000a0154076811f00e9007602080450026001402a86a3003e00ac330401b803645bc002801b0bba178c44c8fa300aa17940138117003a00d401bc25300e900d62f29112803b0b94003401b8bca444c00d8295004e179408b801c8057120c07a401d800a01542f28d4906d603d200dc00500aa17742f2841500360404889801d1f7601d200dc027015201642ee85e30bca017400f800500aa009c3518077022e006c84884f7032619ac03a873b1f9219b4129401b8bca0322007c42701e900162ee85e30c6e001432c865d00aa1794013811700f615cc0eb40058bba178c00285b100aa00ac007831f0216006c25d88a700c2030c456401b801e0c6418f8027005602742ee85e3000a22647d185b10cba125c4d188b1115e018444788a10d3a016a007c02b004e179408b85dd0bc6001444c8fa30b62191c32e849700aa1a8c2a2800f00360fb442d884f00f22164426803500a5006e01380550bc6177400285b1113200ac35185e50cba196432381171f46151400788490c2212ec749801b11ee241c48088f300fa1f4c01b839107e234d469c8bf1016a100c0cc85190aaa0de200dc027097617742f180051f4622642a2809d0b621a04070809300de026404b801b00fe120425a869e80df178c2ee80050b62009c0708fa311321514037885081270b2c28b406f804e12ec32e84970bba179406c819511f223c4171839102762fc447a822f0481003e7d181f30d02107c0d382e7056e01bc0ae800f1df900ae2ee85e3000a1a042f28027083e0b9401588490bba178c00287911f461a042f2841f05ca265c0d3402b8cba3e4c18c80050f2217742f18fa30d02179420f82e5132e00ac0928093034e218a049c45f236e12f2015c0050f2217742f18fa30d02179420f82e5132e00aa002c65d0c8e0a5400286a306ad02162f28144800b009c07f85e30c8e1a8c077915b0c02076432c865d00aa17742f2802707ee09041178569047616cc073884b12760ce4030809d128e25744af80b1024604d400280950ede100202fc3fd110d016e06d84ec80b317742f1863680ab179443f4053804e2394253900c808f03747a5403f892e016a00fc01f013e00c402c850101f5007e019803900b215fc01380a901ae119200ac59d1b650036297800d014602a40b3816f09e600cc00a838300a6198c06083e4801b1a2c00680a902ce00fc05d899302de007c263811a803f00340548167007e02ec4c980ab044e00c41c58b7d00663ecc066400d8146003400f8047017200ca023c0a902c6059c0d3805f034e00fc05b80ab0176021415e8054803f02a40b7801e801b02a40b78a69014602a401f8047004e00c401980b9012601b2000c0010019039e00086d6815f000405740e580021ed2070c00102090356000817481270004049405b8002016a069c00107b90346000832c819b00040fa40cb800203aa04ec0010139031600080e0818300043fb40bf800219f205ec001061502ee00081ae8173000420340b78002) (ReplayFast.packedGroup 4 0x1e141b486428017009c003c0a507fa065c054800a800b001c002400983861ad47a682e5020200c40008015001900060008017129a132408b8f7b0042007c8b8800280030e3426480a9235a13348d6801f0002336a003c00f000e0194004881f00cd003e0328009003e413424f8d7a800f001c0328009001e07cc1f3806500120074826801f06be01c404683c9232235da00ec00f00ca0024826801f1af6001c0f983e6801f01940078009086210b41af801f223239b436f911900ca002408b816b079a32f200dc027111500662b8800c8003194432e8019008e000457190070719000600c84bf0002194432e80470036007400580cb015e11c405e40198002009483b84cb0896113c00d865d0cb202a4425801d001600641e681a2804b006c01285e900d1009600d86470ca201a42f0826304f6023a00dc4bb098a000408a84bb0ca2197432c801a8047028c07d401181460042010c0a301a9007605180be80372b2c2648f7b1e06063c0c98fb101462b2c06880a31096221c00680330ae6169c0628cac802f004c051801715c6221c0488032802f005c01983c3075a03947134017802e32ac1e18032802f0f1c019401581460b8417280df040d004e00f800d801a005470d400d802e35b40098c4f001a001c88c81f3033e38da00bd1150019)) (q (ReplayFast.packedGroup 3 0x21ec44290910016000434b80a5000e065c25c8f931096222c4418311035a04f2005c001111621fc000809f0c2202940038197015212cc6748de71f25001e00288850002027c4458571001a000444580a504da008c0808f930e0e21d423e832711120a2443b4005814a13a4003800f002a002c067802300220404383847d059e0012005c01f001600644454015814a001c0da88750b1209b432a801a801f001c05281b507fa002c44587330ae2028444a87770eea21d4391875507a20e3c00780c706ea22042478023020242643ea870703a621dc16782b4801f02941fe81b50016222c05087730eae1ccc34e887d0166) (ReplayFast.packedGroup 1 0x18005000e0004442887b00122222000c00100160292003c001014a001c005c275002500060028571110a00044454007800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26264 : (runProg 6 (evenMask 217) (s26264,get4 s26264 0) p26264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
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
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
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
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h12 h22 h38 h44 h76 h86 h88 h90 h100 h102 h104 h108 h116 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4057 u12 12) u22 22) u76 76) u86 86)
  have u81 := (R (R (R (R Z4058 u12 12) u22 22) u76 76) u86 86)
  have u33 := (R (R (R (R Z4059 u12 12) u22 22) u76 76) u86 86)
  have u97 := (R (R (R (R Z4060 u12 12) u22 22) u76 76) u86 86)
  have u26 := (R (R (R (R (R Z4938 u12 12) u22 22) u76 76) u86 86) u90 90)
  have good : Claims4 f s26264 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4791 u22 22) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z977,Z5988,Z977,Z977⟩,⟨Z2084,(R Z6663 u116 116),Z2084,Z2084⟩,⟨(R u127 Z3050 127),(R Z7508 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R (R Z4946 u12 12) u22 22) u76 76) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1239 26),Z6134,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2319,Z6905,Z2319,Z2319⟩,⟨(R u127 Z3257 127),(R (R Z7715 u104 104) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z449 65),Z5169,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1482,(R Z6296 u88 88),Z1482,Z1482⟩,⟨(R u49 Z2514 49),(R Z7085 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3500⟩,⟨⟨(R u15 Z728 15),(R (R Z5416 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1817 u97 97),(R Z6484 u116 116),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7249,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4855,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1010,Z6022,Z1010,Z1010⟩,⟨Z2125,Z6729,Z2125,Z2125⟩,⟨(R u63 Z3127 63),(R Z7537 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z284,(R (R Z4991 u12 12) u76 76),Z284,Z284⟩,⟨(R u26 Z1299 26),Z6174,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u38 Z2356 38),(R Z6947 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3274 63),(R Z7766 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z524 15),Z5218,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1513 26),(R Z6360 u88 88),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2548 49),Z7120,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3574⟩,⟨⟨(R u79 Z751 79),Z5704,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6540,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨Z2859,(R Z7308 u88 88),Z2859,Z2859⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4898,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z6060,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u122 Z2168 122),(R Z6790 u116 116),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3201,(R Z7581 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5035 u12 12) u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1381,(R Z6207 u104 104),Z1381,Z1381⟩,⟨Z2381,(R Z6979 u116 116),Z2381,Z2381⟩,⟨Z3325,Z7838,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5324 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6396 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2635 113),Z7159,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3633⟩,⟨⟨(R u79 Z793 79),Z5840,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1937 38),Z6578,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z7374 u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4924 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1181,Z6102,Z1181,Z1181⟩,⟨(R Z2236 u108 108),(R Z6845 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3227,Z7663,Z3227,Z3227⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z5057 u22 22) u86 86),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1427,Z6244,Z1427,Z1427⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7019 u104 104) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3420⟩,⟨⟨Z702,(R (R Z5369 u22 22) u86 86),Z702,Z702⟩,⟨(R (R Z1736 u33 33) u36 36),(R Z6439 u116 116),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u113 Z2738 113),(R Z7203 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3697⟩,⟨⟨Z950,Z5954,Z950,Z950⟩,⟨Z2022,(R Z6620 u116 116),Z2022,Z2022⟩,⟨(R u122 Z2997 122),(R Z7461 u104 104),(R u122 Z2997 122),(R u122 Z2997 122)⟩,Z4753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4797 u22 22) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z982,Z5996,Z982,Z982⟩,⟨(R Z2104 u33 33),(R Z6692 u116 116),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u127 Z3061 127),(R (R Z7515 u88 88) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z4950 u12 12) u22 22) u76 76) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1277,(R Z6143 u104 104),Z1277,Z1277⟩,⟨Z2338,(R Z6910 u104 104),Z2338,Z2338⟩,⟨(R u127 Z3261 127),(R Z7730 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z459,Z5187,Z459,Z459⟩,⟨Z1495,Z6310,Z1495,Z1495⟩,⟨(R u113 Z2525 113),(R (R Z7092 u88 88) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3519⟩,⟨⟨(R u15 Z734 15),Z5457,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z6496,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u63 Z2815 63),Z7255,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1020 u116 116),Z6034,(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨(R Z2134 u97 97),(R Z6745 u116 116),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u127 Z3152 127),(R (R Z7543 u88 88) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5005 u12 12) u76 76),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R u26 Z1310 26) u58 58),Z6184,(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨Z2360,(R (R Z6952 u88 88) u104 104),Z2360,Z2360⟩,⟨(R u127 Z3294 127),(R (R Z7800 u104 104) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z555 79),Z5288,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1530,(R Z6368 u88 88),Z1530,Z1530⟩,⟨(R u113 Z2574 113),Z7129,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3589⟩,⟨⟨(R u79 Z755 79),Z5738,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1925 38),Z6555,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2872,(R (R Z7313 u88 88) u104 104),Z2872,Z2872⟩,Z3860⟩⟩,⟨⟨⟨Z88,(R (R Z4904 u12 12) u76 76),Z88,Z88⟩,⟨Z1129,Z6068,Z1129,Z1129⟩,⟨(R u122 Z2172 122),(R (R Z6799 u88 88) u104 104),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u122 Z3210 122),(R (R Z7615 u104 104) u116 116),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨Z349,(R (R Z5040 u12 12) u76 76),Z349,Z349⟩,⟨Z1393,Z6212,Z1393,Z1393⟩,⟨Z2390,Z6990,Z2390,Z2390⟩,Z3352⟩,⟨⟨(R u79 Z658 79),(R (R Z5345 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1606,Z6408,Z1606,Z1606⟩,⟨(R Z2668 u36 36),(R Z7174 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3642⟩,⟨⟨(R (R Z887 u17 17) u22 22),Z5854,(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,⟨(R u38 Z1941 38),Z6588,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2935 u58 58),(R (R Z7380 u104 104) u116 116),(R Z2935 u58 58),(R Z2935 u58 58)⟩,(R (R Z4733 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4930 u12 12) u76 76),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1190,Z6110,Z1190,Z1190⟩,⟨Z2241,(R Z6881 u116 116),Z2241,Z2241⟩,⟨(R u63 Z3242 63),(R Z7671 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z5084 u22 22) u86 86),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1442 u90 90),Z6252,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2454,Z7032,Z2454,Z2454⟩,Z3458⟩,⟨⟨Z714,(R (R Z5390 u22 22) u86 86),Z714,Z714⟩,⟨Z1765,Z6450,Z1765,Z1765⟩,⟨(R u113 Z2745 113),(R Z7211 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3726⟩,⟨⟨(R Z964 u81 81),Z5962,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z2028 u104 104),(R Z6631 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u122 Z3008 122),(R Z7489 u88 88),(R u122 Z3008 122),(R u122 Z3008 122)⟩,Z4764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4806,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z986,(R Z6004 u104 104),Z986,Z986⟩,⟨(R Z2109 u33 33),(R Z6704 u116 116),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z3071,(R Z7523 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4960 u12 12) u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6154,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2344,Z6922,Z2344,Z2344⟩,⟨(R u63 Z3266 63),(R Z7745 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z503,(R (R Z5197 u22 22) u86 86),Z503,Z503⟩,⟨Z1500,(R Z6324 u104 104),Z1500,Z1500⟩,⟨(R u113 Z2531 113),Z7108,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3536⟩,⟨⟨(R u79 Z743 79),Z5485,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1873 38),Z6512,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2840 127),Z7270,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4888,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1037,Z6042,Z1037,Z1037⟩,⟨(R u44 Z2138 44),(R Z6757 u104 104),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3163 127),(R (R (R Z7549 u88 88) u104 104) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z5009 u12 12) u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1363,Z6192,Z1363,Z1363⟩,⟨Z2364,Z6960,Z2364,Z2364⟩,⟨(R u127 Z3298 127),Z7813,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z618,Z5299,Z618,Z618⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z6375 u88 88) u104 104),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2594,Z7135,Z2594,Z2594⟩,Z3613⟩,⟨⟨(R u15 Z762 15),Z5747,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1929 38),(R Z6560 u116 116),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2880,(R Z7336 u104 104),Z2880,Z2880⟩,Z3873⟩⟩,⟨⟨⟨Z113,(R (R Z4913 u12 12) u76 76),Z113,Z113⟩,⟨Z1167,(R Z6076 u104 104),Z1167,Z1167⟩,⟨(R u122 Z2182 122),(R Z6815 u116 116),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u122 Z3215 122),Z7644,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨Z366,(R (R Z5045 u12 12) u76 76),Z366,Z366⟩,⟨Z1399,(R Z6223 u116 116),Z1399,Z1399⟩,⟨Z2397,(R Z6998 u116 116),Z2397,Z2397⟩,Z3372⟩,⟨⟨Z682,(R (R Z5356 u22 22) u86 86),Z682,Z682⟩,⟨Z1631,Z6416,Z1631,Z1631⟩,⟨Z2700,(R Z7181 u104 104),Z2700,Z2700⟩,Z3651⟩,⟨⟨(R (R (R Z915 u81 81) u86 86) u90 90),Z5859,(R (R (R Z915 u81 81) u86 86) u90 90),(R (R (R Z915 u81 81) u86 86) u90 90)⟩,⟨(R u38 Z1948 38),Z6596,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z7392 u116 116),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,(R (R Z4744 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z4934 u12 12) u76 76),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1200,Z6120,Z1200,Z1200⟩,⟨(R u44 Z2254 44),Z6890,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3249 127),(R Z7685 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z415 1),Z5091,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1446 u76 76) u90 90),Z6264,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R (R Z2501 u104 104) u108 108),Z7042,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3465⟩,⟨⟨Z718,(R (R Z5400 u22 22) u86 86),Z718,Z718⟩,⟨(R (R Z1788 u33 33) u36 36),Z6458,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u38 Z2767 38),Z7228,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3756⟩,⟨⟨(R Z969 u81 81),Z5970,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u38 Z2034 38),(R (R Z6642 u104 104) u116 116),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u122 (R Z3015 u90 90) 122),(R (R Z7494 u88 88) u104 104),(R u122 (R Z3015 u90 90) 122),(R u122 (R Z3015 u90 90) 122)⟩,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4838,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z990,Z6014,Z990,Z990⟩,⟨Z2115,(R Z6717 u88 88),Z2115,Z2115⟩,⟨(R u122 Z3101 122),(R (R Z7528 u88 88) u116 116),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨Z247,(R (R Z4980 u12 12) u76 76),Z247,Z247⟩,⟨(R u26 Z1291 26),Z6162,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2349,Z6936,Z2349,Z2349⟩,⟨(R u63 Z3270 63),(R Z7752 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5205 u22 22) u86 86),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1506 26),(R Z6350 u88 88),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2542 49),Z7114,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3547⟩,⟨⟨(R u79 Z747 79),Z5591,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1911,Z6534,Z1911,Z1911⟩,⟨(R u127 Z2849 127),(R Z7280 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4893,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1063,Z6052,Z1063,Z1063⟩,⟨(R u44 Z2147 44),(R Z6765 u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3177,(R (R Z7561 u88 88) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5031 u12 12) u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1370,Z6200,Z1370,Z1370⟩,⟨Z2375,Z6974,Z2375,Z2375⟩,⟨Z3318,(R (R Z7827 u104 104) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z5315 u22 22) u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6386 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),Z7150,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3618⟩,⟨⟨(R u79 Z786 79),Z5824,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1933 38),Z6570,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7355 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4917 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1176 u88 88),(R Z6092 u116 116),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2193 44),(R Z6826 u116 116),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u122 Z3220 122),(R Z7649 u116 116),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨Z377,(R (R Z5051 u12 12) u76 76),Z377,Z377⟩,⟨(R u26 Z1407 26),Z6236,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7013 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3399⟩,⟨⟨Z691,(R (R Z5365 u22 22) u86 86),Z691,Z691⟩,⟨Z1655,Z6428,Z1655,Z1655⟩,⟨(R u113 Z2727 113),Z7186,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3682⟩,⟨⟨(R Z940 u17 17),Z5870,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2002,Z6608,Z2002,Z2002⟩,⟨(R u113 Z2956 113),Z7445,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4748 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R (R (R Z4940 u12 12) u22 22) u76 76) u86 86),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1204 u22 22),Z6128,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2295,(R Z6898 u116 116),Z2295,Z2295⟩,⟨(R u127 Z3253 127),Z7701,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z440 65),Z5143,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1470,Z6280,Z1470,Z1470⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z7075 u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3491⟩,⟨⟨Z722,(R (R Z5409 u22 22) u86 86),Z722,Z722⟩,⟨(R u100 Z1798 100),Z6470,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2800 u102 102),(R Z7235 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3761⟩,⟨⟨Z973,Z5980,Z973,Z973⟩,⟨(R u38 Z2044 38),(R Z6648 u104 104),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z3031 63),(R Z7502 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4781⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4792 u22 22) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z979,Z5990,Z979,Z979⟩,⟨Z2089,(R Z6664 u116 116),Z2089,Z2089⟩,⟨(R u127 Z3051 127),(R (R Z7509 u88 88) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R (R Z4947 u12 12) u22 22) u76 76) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1242 26),Z6136,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2326,Z6906,Z2326,Z2326⟩,⟨(R u127 Z3258 127),(R Z7716 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z450 65),Z5178,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1490,Z6298,Z1490,Z1490⟩,⟨(R u49 Z2515 49),(R Z7086 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3501⟩,⟨⟨(R u15 Z730 15),Z5443,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1848 100),Z6486,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7250 u104 104),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4856,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1017 u88 88),Z6024,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R Z2130 u97 97),Z6731,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u63 Z3128 63),(R (R Z7539 u88 88) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4995 u12 12) u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u26 Z1300 26),(R Z6178 u88 88),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u38 Z2357 38),(R Z6948 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3291 127),(R (R Z7779 u104 104) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z531 15),Z5219,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1516,(R Z6362 u88 88),Z1516,Z1516⟩,⟨(R u49 Z2551 49),(R Z7121 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3575⟩,⟨⟨(R u79 Z752 79),Z5728,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6543 u104 104),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨Z2860,(R Z7309 u88 88),Z2860,Z2860⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4899,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z6062,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2169,(R Z6794 u88 88),Z2169,Z2169⟩,⟨(R Z3203 u58 58),Z7584,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5036 u12 12) u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1382,(R Z6208 u104 104),Z1382,Z1382⟩,⟨Z2384,Z6980,Z2384,Z2384⟩,⟨Z3327,(R Z7840 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5325 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6402,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),Z7161,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3637⟩,⟨⟨(R u79 Z794 79),Z5843,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1938 38),Z6580,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z7375,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4925 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1187,Z6104,Z1187,Z1187⟩,⟨(R Z2237 u108 108),(R (R Z6866 u104 104) u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3235 63),Z7665,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z5073 u22 22) u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1429,Z6246,Z1429,Z1429⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7020 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3451⟩,⟨⟨Z705,(R (R Z5370 u22 22) u86 86),Z705,Z705⟩,⟨(R u100 Z1752 100),(R Z6440 u116 116),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2739 113),(R Z7204 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3699⟩,⟨⟨Z952,Z5956,Z952,Z952⟩,⟨(R Z2024 u104 104),Z6622,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u122 Z3002 122),Z7466,(R u122 Z3002 122),(R u122 Z3002 122)⟩,Z4757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4798 u22 22) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z983,Z5998,Z983,Z983⟩,⟨(R Z2105 u33 33),Z6695,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u127 Z3062 127),(R Z7518 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z4951 u12 12) u22 22) u76 76) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z6144 u104 104),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2339,(R Z6914 u116 116),Z2339,Z2339⟩,⟨(R u127 Z3262 127),(R Z7734 u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z5193 u22 22) u86 86),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1496,Z6312,Z1496,Z1496⟩,⟨(R u113 Z2526 113),(R Z7093 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3521⟩,⟨⟨(R u15 Z737 15),Z5458,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),Z6500,(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R u63 Z2826 63),(R Z7265 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1021 u88 88) u116 116),Z6036,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R Z2135 u97 97),Z6748,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3153 127),(R Z7544 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z5006 u12 12) u76 76),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R u26 Z1311 26) u58 58),Z6186,(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2361,(R Z6955 u88 88),Z2361,Z2361⟩,⟨(R u127 Z3295 127),(R Z7801 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z556 79),Z5289,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1536,(R Z6370 u88 88),Z1536,Z1536⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z7130 u104 104),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3591⟩,⟨⟨(R u79 Z757 79),Z5739,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1926 38),Z6556,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2875,(R (R Z7317 u88 88) u116 116),Z2875,Z2875⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R (R Z4905 u12 12) u22 22) u76 76) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1130,Z6070,Z1130,Z1130⟩,⟨(R u122 Z2179 122),(R Z6802 u88 88),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3211,(R Z7616 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z353,(R (R Z5042 u12 12) u76 76),Z353,Z353⟩,⟨Z1394,Z6218,Z1394,Z1394⟩,⟨Z2393,Z6993,Z2393,Z2393⟩,Z3355⟩,⟨⟨(R u79 Z659 79),(R (R Z5348 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1617,Z6410,Z1617,Z1617⟩,⟨(R Z2670 u36 36),Z7176,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3644⟩,⟨⟨(R (R (R Z911 u81 81) u86 86) u90 90),Z5856,(R (R (R Z911 u81 81) u86 86) u90 90),(R (R (R Z911 u81 81) u86 86) u90 90)⟩,⟨(R u38 Z1942 38),(R Z6590 u116 116),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z7381 u104 104),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,(R (R (R (R Z4735 u12 12) u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R (R Z4931 u12 12) u76 76),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1191,(R Z6114 u88 88),Z1191,Z1191⟩,⟨(R u44 Z2243 44),Z6884,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3244 63),Z7674,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z5085 u22 22) u86 86),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6254,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u44 Z2465 44),(R Z7034 u116 116),(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3460⟩,⟨⟨Z715,(R (R Z5393 u22 22) u86 86),Z715,Z715⟩,⟨Z1783,Z6452,Z1783,Z1783⟩,⟨Z2750,(R (R Z7212 u88 88) u116 116),Z2750,Z2750⟩,Z3729⟩,⟨⟨(R Z965 u81 81),Z5964,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2029,(R Z6632 u104 104),Z2029,Z2029⟩,⟨(R u122 Z3012 122),(R Z7490 u88 88),(R u122 Z3012 122),(R u122 Z3012 122)⟩,Z4765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4807,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z987,Z6006,Z987,Z987⟩,⟨Z2110,Z6713,Z2110,Z2110⟩,⟨(R u44 Z3088 44),(R (R Z7524 u88 88) u104 104),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4962 u12 12) u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1287 u81 81),Z6156,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2345,(R Z6925 u104 104),Z2345,Z2345⟩,⟨(R u63 Z3267 63),Z7746,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5200 u22 22) u86 86),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1501 26),Z6336,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2534 113),Z7109,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3540⟩,⟨⟨(R u79 Z744 79),Z5491,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1885,Z6518,Z1885,Z1885⟩,⟨(R u127 Z2841 127),(R Z7274 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4889,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1044 u17 17) u22 22),(R Z6046 u88 88),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R u44 Z2140 44),Z6760,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3164 127),(R (R Z7550 u88 88) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z5010 u12 12) u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1364,Z6194,Z1364,Z1364⟩,⟨(R u38 Z2365 38),(R Z6968 u116 116),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3299 127),(R Z7815 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z621 15),Z5304,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1549 u90 90),(R (R Z6376 u88 88) u104 104),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2595 49),(R Z7145 u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3614⟩,⟨⟨(R u15 Z766 15),Z5751,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1930 38),Z6562,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2881,Z7339,Z2881,Z2881⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4914 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1168,Z6080,Z1168,Z1168⟩,⟨(R Z2184 u108 108),Z6819,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u122 Z3216 122),(R Z7645 u104 104),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨Z369,(R (R Z5047 u12 12) u76 76),Z369,Z369⟩,⟨Z1401,(R Z6224 u116 116),Z1401,Z1401⟩,⟨(R Z2398 u102 102),Z6999,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3378⟩,⟨⟨Z688,(R (R Z5359 u22 22) u86 86),Z688,Z688⟩,⟨Z1645,Z6418,Z1645,Z1645⟩,⟨(R u49 Z2706 49),Z7182,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3661⟩,⟨⟨Z917,Z5861,Z917,Z917⟩,⟨Z1977,(R Z6603 u104 104),Z1977,Z1977⟩,⟨(R u113 Z2952 113),Z7393,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨Z179,(R (R Z4935 u12 12) u76 76),Z179,Z179⟩,⟨Z1201,Z6122,Z1201,Z1201⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6891,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3250 127),Z7689,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z426 1),Z5099,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1447,(R Z6268 u104 104),Z1447,Z1447⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z7046 u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3467⟩,⟨⟨Z719,(R (R Z5404 u22 22) u86 86),Z719,Z719⟩,⟨(R (R Z1789 u33 33) u36 36),Z6460,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R Z2775 u22 22),Z7230,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3758⟩,⟨⟨Z970,(R Z5974 u88 88),Z970,Z970⟩,⟨Z2038,(R (R Z6643 u104 104) u116 116),Z2038,Z2038⟩,⟨(R u122 (R Z3016 u90 90) 122),(R (R Z7498 u88 88) u116 116),(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩,Z4773⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4846,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z998,Z6016,Z998,Z998⟩,⟨Z2116,Z6719,Z2116,Z2116⟩,⟨(R u122 Z3110 122),(R Z7529 u88 88),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4988 u12 12) u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u26 Z1293 26),Z6164,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u38 Z2350 38),(R Z6939 u104 104),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3271 63),Z7755,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z5206 u22 22) u86 86),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1507 26),(R Z6352 u88 88),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2544 49),(R Z7115 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3563⟩,⟨⟨(R u79 Z748 79),Z5601,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1913,Z6536,Z1913,Z1913⟩,⟨(R u127 Z2850 127),(R Z7287 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4894,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1064,Z6054,Z1064,Z1064⟩,⟨(R u44 Z2149 44),Z6769,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z3198 u58 58),(R Z7562 u88 88),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5032 u12 12) u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1371,Z6202,Z1371,Z1371⟩,⟨Z2377,(R Z6975 u104 104),Z2377,Z2377⟩,⟨Z3319,(R Z7828 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5316 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6388 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),(R Z7154 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3619⟩,⟨⟨(R u79 Z787 79),Z5825,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1934 38),Z6571,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7359 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4918 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1177 u88 88),Z6094,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2229,Z6827,Z2229,Z2229⟩,⟨(R u122 Z3221 122),Z7650,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨Z378,(R (R Z5052 u12 12) u76 76),Z378,Z378⟩,⟨(R u26 Z1409 26),(R Z6238 u88 88),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7014,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3412⟩,⟨⟨Z693,(R (R Z5366 u22 22) u86 86),Z693,Z693⟩,⟨(R Z1656 u88 88),Z6434,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2731 113),(R Z7195 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3684⟩,⟨⟨(R Z941 u17 17),Z5874,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2015,Z6616,Z2015,Z2015⟩,⟨(R u113 Z2958 113),(R Z7446 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R (R Z4941 u12 12) u22 22) u76 76) u86 86),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1205 u22 22),Z6130,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2300,Z6899,Z2300,Z2300⟩,⟨(R u127 Z3254 127),(R Z7705 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z441 65),Z5145,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1478,(R Z6282 u116 116),Z1478,Z1478⟩,⟨(R u49 Z2509 49),(R Z7082 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3495⟩,⟨⟨Z723,(R (R Z5412 u22 22) u86 86),Z723,Z723⟩,⟨(R u100 Z1799 100),Z6472,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2801 u86 86),Z7236,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3762⟩,⟨⟨Z974,Z5982,Z974,Z974⟩,⟨(R u38 Z2045 38),Z6658,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z3037 63),(R Z7503 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4784 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4795 u22 22) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z980,Z5992,Z980,Z980⟩,⟨Z2095,Z6668,Z2095,Z2095⟩,⟨(R u127 Z3056 127),(R Z7510 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R (R Z4948 u12 12) u22 22) u76 76) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1273,Z6138,Z1273,Z1273⟩,⟨Z2329,Z6907,Z2329,Z2329⟩,⟨(R u127 Z3259 127),(R Z7727 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z452 65),Z5179,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1492,Z6302,Z1492,Z1492⟩,⟨(R u49 Z2518 49),(R (R Z7088 u88 88) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3505⟩,⟨⟨(R u15 Z731 15),Z5451,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),Z6488,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨Z2806,Z7253,Z2806,Z2806⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4877,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1018 u88 88) u116 116),Z6030,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R Z2131 u97 97),(R Z6734 u88 88),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u63 Z3140 63),(R Z7540 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4996 u12 12) u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u26 Z1302 26),(R Z6180 u88 88),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2358,(R Z6949 u88 88),Z2358,Z2358⟩,⟨(R u127 Z3292 127),(R Z7780 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z550 79),Z5264,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1519 26),(R Z6364 u88 88),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z7124,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3577⟩,⟨⟨(R u79 Z753 79),Z5729,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6544 u104 104),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z2866,(R Z7310 u88 88),Z2866,Z2866⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4900,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z6063,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u122 Z2170 122),(R Z6795 u88 88),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u122 Z3208 122),(R Z7590 u104 104),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5038 u12 12) u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1390,Z6210,Z1390,Z1390⟩,⟨Z2386,(R Z6985 u104 104),Z2386,Z2386⟩,⟨Z3345,(R Z7849 u116 116),Z3345,Z3345⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5326 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6404,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2645 u116 116),Z7168,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3639⟩,⟨⟨(R Z810 u76 76),Z5847,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u38 Z1939 38),Z6586,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2912,(R Z7377 u104 104),Z2912,Z2912⟩,Z3884⟩⟩,⟨⟨⟨Z141,(R (R Z4926 u12 12) u76 76),Z141,Z141⟩,⟨Z1188,Z6106,Z1188,Z1188⟩,⟨(R Z2238 u108 108),(R Z6867 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3238 63),(R Z7669 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5076 u22 22) u86 86),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1438,Z6248,Z1438,Z1438⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7025,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3452⟩,⟨⟨Z708,(R (R Z5371 u22 22) u86 86),Z708,Z708⟩,⟨(R u100 Z1753 100),Z6442,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2743 113),(R Z7205 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3703⟩,⟨⟨Z960,Z5958,Z960,Z960⟩,⟨(R Z2025 u104 104),Z6623,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u122 Z3003 122),(R (R Z7471 u104 104) u116 116),(R u122 Z3003 122),(R u122 Z3003 122)⟩,Z4760⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4801,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z984,Z6000,Z984,Z984⟩,⟨(R Z2107 u33 33),Z6696,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u127 Z3063 127),(R (R Z7519 u88 88) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4953 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6146,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2342,Z6915,Z2342,Z2342⟩,⟨(R u127 Z3263 127),(R Z7741 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z5195 u22 22) u86 86),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1497,Z6314,Z1497,Z1497⟩,⟨(R u113 Z2527 113),(R Z7100 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3524⟩,⟨⟨(R u15 Z741 15),Z5460,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),Z6504,(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2834 127),Z7268,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1022 u88 88) u116 116),Z6038,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2136,(R Z6750 u88 88),Z2136,Z2136⟩,⟨(R u127 Z3154 127),(R (R Z7546 u88 88) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z5007 u12 12) u76 76),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1341,Z6188,Z1341,Z1341⟩,⟨(R u38 Z2362 38),(R (R Z6956 u88 88) u116 116),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3296 127),Z7806,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z557 79),Z5295,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1542,(R Z6372 u88 88),Z1542,Z1542⟩,⟨(R u122 (R u113 Z2576 113) 122),Z7131,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,Z3593⟩,⟨⟨(R u15 Z760 15),Z5740,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1927 38),(R Z6558 u116 116),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2877,(R Z7318 u88 88),Z2877,Z2877⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4906 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1153,Z6072,Z1153,Z1153⟩,⟨Z2180,(R (R Z6803 u88 88) u116 116),Z2180,Z2180⟩,⟨Z3212,(R Z7630 u116 116),Z3212,Z3212⟩⟩,⟨⟨Z356,(R (R Z5043 u12 12) u76 76),Z356,Z356⟩,⟨(R u26 Z1395 26),Z6220,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2395 u102 102),(R Z6994 u104 104),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3357⟩,⟨⟨(R u79 Z660 79),(R (R Z5349 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1629,Z6412,Z1629,Z1629⟩,⟨(R Z2671 u36 36),Z7178,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3647⟩,⟨⟨(R (R (R Z912 u81 81) u86 86) u90 90),Z5857,(R (R (R Z912 u81 81) u86 86) u90 90),(R (R (R Z912 u81 81) u86 86) u90 90)⟩,⟨(R u38 Z1943 38),(R Z6592 u116 116),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z7385 u116 116),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,(R (R Z4740 u12 12) u76 76)⟩⟩,⟨⟨⟨Z173,(R (R Z4932 u12 12) u76 76),Z173,Z173⟩,⟨Z1192,(R Z6116 u88 88),Z1192,Z1192⟩,⟨(R u44 Z2245 44),(R Z6887 u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3247 63),Z7676,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z406,(R (R Z5087 u22 22) u86 86),Z406,Z406⟩,⟨(R (R Z1444 u76 76) u90 90),Z6256,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2478,Z7037,Z2478,Z2478⟩,Z3462⟩,⟨⟨Z716,(R (R Z5394 u22 22) u86 86),Z716,Z716⟩,⟨(R (R Z1786 u33 33) u36 36),Z6454,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2753,(R Z7213 u88 88),Z2753,Z2753⟩,Z3733⟩,⟨⟨(R Z966 u81 81),Z5966,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u38 Z2032 38),(R Z6639 u104 104),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u122 (R Z3013 u90 90) 122),(R Z7491 u88 88),(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩,Z4767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4809,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z988,Z6007,Z988,Z988⟩,⟨Z2112,Z6714,Z2112,Z2112⟩,⟨(R u44 Z3091 44),(R Z7525 u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4963 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1289 26),(R Z6158 u116 116),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2347,(R Z6929 u116 116),Z2347,Z2347⟩,⟨(R u63 Z3268 63),(R Z7750 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z5201 u22 22) u86 86),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1503,(R Z6338 u116 116),Z1503,Z1503⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7110,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3542⟩,⟨⟨(R u79 Z745 79),Z5496,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1886,(R Z6522 u116 116),Z1886,Z1886⟩,⟨(R u127 Z2846 127),(R (R Z7275 u104 104) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4890,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z6048 u88 88),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2141,(R Z6761 u116 116),Z2141,Z2141⟩,⟨(R u127 Z3165 127),(R Z7553 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5011 u12 12) u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,Z6196,Z1366,Z1366⟩,⟨(R u38 Z2366 38),Z6969,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3300 127),(R (R Z7820 u104 104) u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z622 15),Z5307,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6378 u88 88),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2597 49),Z7146,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3615⟩,⟨⟨(R u15 Z767 15),Z5819,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1931 38),Z6563,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2883,(R Z7340 u116 116),Z2883,Z2883⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4915 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1171,Z6088,Z1171,Z1171⟩,⟨Z2189,Z6821,Z2189,Z2189⟩,⟨Z3217,Z7646,Z3217,Z3217⟩⟩,⟨⟨Z372,(R (R Z5049 u12 12) u76 76),Z372,Z372⟩,⟨Z1403,Z6226,Z1403,Z1403⟩,⟨(R Z2400 u102 102),(R Z7009 u104 104),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3395⟩,⟨⟨Z689,(R (R Z5360 u22 22) u86 86),Z689,Z689⟩,⟨(R Z1653 u88 88),(R Z6423 u104 104),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2707 49),Z7184,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3672⟩,⟨⟨Z922,Z5864,Z922,Z922⟩,⟨Z1978,(R Z6604 u104 104),Z1978,Z1978⟩,⟨(R u113 Z2953 113),(R Z7395 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R (R (R Z4937 u12 12) u22 22) u76 76) u86 86),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1202,Z6124,Z1202,Z1202⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),Z6893,(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨(R u127 Z3251 127),(R Z7690 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z434 65),Z5127,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1452,Z6272,Z1452,Z1452⟩,⟨(R Z2503 u108 108),(R Z7054 u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3488⟩,⟨⟨Z720,(R (R Z5405 u22 22) u86 86),Z720,Z720⟩,⟨(R u100 Z1796 100),Z6464,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2781,(R Z7231 u104 104),Z2781,Z2781⟩,Z3759⟩,⟨⟨Z971,(R Z5976 u88 88),Z971,Z971⟩,⟨Z2039,(R (R Z6644 u104 104) u116 116),Z2039,Z2039⟩,⟨(R u122 (R Z3017 u90 90) 122),(R Z7499 u88 88),(R u122 (R Z3017 u90 90) 122),(R u122 (R Z3017 u90 90) 122)⟩,Z4776⟩⟩⟩,⟨⟨⟨⟨Z35,Z4852,Z35,Z35⟩,⟨Z999,(R Z6018 u116 116),Z999,Z999⟩,⟨Z2121,Z6720,Z2121,Z2121⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7531 u88 88),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4989 u12 12) u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u26 Z1294 26),Z6170,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2351,(R Z6943 u116 116),Z2351,Z2351⟩,⟨(R u63 Z3272 63),Z7757,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5207 u22 22) u86 86),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1510,(R Z6354 u88 88),Z1510,Z1510⟩,⟨(R u49 Z2545 49),Z7116,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3566⟩,⟨⟨(R u79 Z749 79),Z5607,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1917,Z6538,Z1917,Z1917⟩,⟨(R u127 Z2852 127),Z7288,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4895,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1065,Z6056,Z1065,Z1065⟩,⟨(R u44 Z2151 44),(R Z6776 u116 116),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3199 u58 58),(R (R Z7564 u88 88) u116 116),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z5033 u12 12) u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1375,Z6204,Z1375,Z1375⟩,⟨Z2378,Z6976,Z2378,Z2378⟩,⟨Z3320,(R (R Z7830 u104 104) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5320 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6390 u88 88) u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),(R (R Z7155 u104 104) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3620⟩,⟨⟨(R u79 Z788 79),Z5833,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1935 38),Z6572,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z7360,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4919 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1179 u88 88),Z6095,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2230,(R Z6832 u104 104),Z2230,Z2230⟩,⟨(R u122 Z3222 122),(R Z7653 u104 104),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨Z380,(R (R Z5053 u12 12) u76 76),Z380,Z380⟩,⟨Z1412,(R Z6240 u88 88),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7016 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3413⟩,⟨⟨Z695,(R (R Z5367 u22 22) u86 86),Z695,Z695⟩,⟨(R Z1657 u88 88),Z6436,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2732 113),(R Z7199 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3686⟩,⟨⟨Z948,Z5915,Z948,Z948⟩,⟨Z2016,(R Z6618 u116 116),Z2016,Z2016⟩,⟨(R u122 Z2992 122),(R Z7450 u116 116),(R u122 Z2992 122),(R u122 Z2992 122)⟩,(R (R Z4750 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,(R (R (R (R Z4944 u12 12) u22 22) u76 76) u86 86),Z194,Z194⟩,⟨Z1235,Z6131,Z1235,Z1235⟩,⟨Z2305,Z6901,Z2305,Z2305⟩,⟨(R u127 Z3255 127),(R Z7712 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z446 65),Z5167,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1479,Z6286,Z1479,Z1479⟩,⟨(R u49 Z2510 49),(R Z7083 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3496⟩,⟨⟨(R u15 Z726 15),(R (R Z5413 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1800 100),Z6478,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7241 u104 104),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3763⟩,⟨⟨Z975,Z5984,Z975,Z975⟩,⟨(R u38 Z2046 38),Z6660,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3045 127),(R Z7504 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4787 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4796 u22 22) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z981,Z5994,Z981,Z981⟩,⟨Z2096,(R Z6690 u116 116),Z2096,Z2096⟩,⟨(R u127 Z3057 127),(R Z7513 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R (R Z4949 u12 12) u22 22) u76 76) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1274,Z6140,Z1274,Z1274⟩,⟨Z2330,Z6909,Z2330,Z2330⟩,⟨(R u127 Z3260 127),Z7728,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z455,Z5184,Z455,Z455⟩,⟨Z1494,Z6306,Z1494,Z1494⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7091 u88 88),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3517⟩,⟨⟨(R u15 Z732 15),Z5456,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z6494,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u63 Z2814 63),(R Z7254 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4879,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1019 u88 88) u116 116),Z6032,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R Z2133 u97 97),Z6736,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u127 Z3151 127),(R Z7542 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5004 u12 12) u76 76),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u26 Z1305 26),Z6182,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u38 Z2359 38),(R Z6951 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3293 127),(R Z7799 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z551 79),Z5265,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1529,(R Z6366 u88 88),Z1529,Z1529⟩,⟨(R u113 Z2573 113),Z7126,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3579⟩,⟨⟨(R u79 Z754 79),Z5735,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1923 u97 97),Z6548,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2871,(R Z7312 u88 88),Z2871,Z2871⟩,Z3858⟩⟩,⟨⟨⟨Z87,Z4902,Z87,Z87⟩,⟨(R Z1075 u81 81),Z6064,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2171,(R Z6796 u88 88),Z2171,Z2171⟩,⟨(R u122 Z3209 122),(R Z7614 u104 104),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5039 u12 12) u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1392,Z6211,Z1392,Z1392⟩,⟨Z2387,Z6988,Z2387,Z2387⟩,Z3351⟩,⟨⟨(R u79 Z657 79),(R (R Z5341 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6406,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2665,(R Z7170 u116 116),Z2665,Z2665⟩,Z3641⟩,⟨⟨Z864,Z5853,Z864,Z864⟩,⟨(R u38 Z1940 38),Z6587,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u49 Z2932 49),(R Z7379 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3886⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4929 u12 12) u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1189,Z6108,Z1189,Z1189⟩,⟨(R Z2240 u108 108),(R Z6878 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3239 63),(R (R Z7670 u104 104) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5077 u22 22) u86 86),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6250,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7031 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3456⟩,⟨⟨Z711,(R (R Z5372 u22 22) u86 86),Z711,Z711⟩,⟨(R (R Z1763 u97 97) u102 102),Z6444,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u113 Z2744 113),(R (R Z7208 u88 88) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3725⟩,⟨⟨Z961,Z5960,Z961,Z961⟩,⟨(R Z2027 u104 104),Z6624,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u122 Z3005 122),(R Z7472 u104 104),(R u122 Z3005 122),(R u122 Z3005 122)⟩,Z4763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4802,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,(R Z6003 u104 104),Z985,Z985⟩,⟨(R Z2108 u33 33),(R Z6702 u116 116),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z3068,(R Z7520 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4955 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6147,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2343,(R Z6918 u88 88),Z2343,Z2343⟩,⟨(R u63 Z3265 63),Z7744,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z492,(R (R Z5196 u22 22) u86 86),Z492,Z492⟩,⟨Z1499,Z6316,Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z7103,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3525⟩,⟨⟨(R u79 Z742 79),Z5461,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,Z6510,Z1871,Z1871⟩,⟨(R u127 Z2837 127),(R Z7269 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4886,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z6040,Z1023,Z1023⟩,⟨(R u44 Z2137 44),Z6752,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3162 127),(R (R Z7548 u88 88) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z300,(R (R Z5008 u12 12) u76 76),Z300,Z300⟩,⟨Z1343,Z6190,Z1343,Z1343⟩,⟨(R u38 Z2363 38),(R Z6957 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3297 127),(R Z7812 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z562 u76 76),Z5298,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z6374 u88 88) u104 104),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2577 113),Z7133,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3596⟩,⟨⟨(R u15 Z761 15),Z5744,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1928 38),(R Z6559 u116 116),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2878,(R Z7329 u116 116),Z2878,Z2878⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4910 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1154,(R Z6075 u104 104),Z1154,Z1154⟩,⟨(R u122 Z2181 122),(R Z6804 u88 88),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u122 Z3214 122),(R Z7636 u104 104),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨Z365,(R (R Z5044 u12 12) u76 76),Z365,Z365⟩,⟨(R u26 Z1398 26),(R Z6222 u116 116),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2396 u102 102),Z6997,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3359⟩,⟨⟨Z671,(R (R Z5352 u22 22) u86 86),Z671,Z671⟩,⟨Z1630,Z6414,Z1630,Z1630⟩,⟨(R Z2673 u36 36),Z7180,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3649⟩,⟨⟨(R (R Z914 u81 81) u90 90),Z5858,(R (R Z914 u81 81) u90 90),(R (R Z914 u81 81) u90 90)⟩,⟨(R u38 Z1944 38),Z6594,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z7386,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,(R (R Z4743 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4933 u12 12) u76 76),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1199,Z6118,Z1199,Z1199⟩,⟨(R u44 Z2248 44),Z6889,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3248 127),Z7683,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z414 1),Z5090,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1445 u76 76),Z6260,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2496,(R Z7039 u88 88),Z2496,Z2496⟩,Z3464⟩,⟨⟨Z717,(R (R Z5399 u22 22) u86 86),Z717,Z717⟩,⟨(R (R Z1787 u33 33) u36 36),Z6456,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u38 Z2756 38),(R Z7220 u104 104),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3735⟩,⟨⟨(R Z967 u81 81),Z5968,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u38 Z2033 38),(R Z6640 u104 104),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u122 (R Z3014 u90 90) 122),(R Z7493 u88 88),(R u122 (R Z3014 u90 90) 122),(R u122 (R Z3014 u90 90) 122)⟩,(R (R Z4768 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4810,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,Z6008,Z989,Z989⟩,⟨Z2113,Z6715,Z2113,Z2113⟩,⟨(R Z3093 u58 58),(R Z7527 u88 88),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z244,(R (R Z4964 u12 12) u76 76),Z244,Z244⟩,⟨(R u26 Z1290 26),(R Z6160 u116 116),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2348,Z6930,Z2348,Z2348⟩,⟨(R u63 Z3269 63),(R (R Z7751 u104 104) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5204 u22 22) u86 86),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1504,Z6342,Z1504,Z1504⟩,⟨Z2541,(R Z7111 u104 104),Z2541,Z2541⟩,Z3546⟩,⟨⟨(R u79 Z746 79),Z5503,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1897 u33 33),(R Z6524 u116 116),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u127 Z2847 127),(R Z7276 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4891,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1048 u17 17) u22 22),Z6050,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2145,Z6762,Z2145,Z2145⟩,⟨(R u127 Z3166 127),(R Z7555 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5030 u12 12) u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1369,Z6198,Z1369,Z1369⟩,⟨(R u38 Z2368 38),Z6972,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3317,(R Z7821 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5314 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z6380 u88 88),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2598 49),Z7148,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3616⟩,⟨⟨(R u15 Z768 15),Z5823,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1932 38),Z6564,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2884,Z7354,Z2884,Z2884⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4916 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1174,(R Z6090 u116 116),Z1174,Z1174⟩,⟨(R u44 Z2191 44),(R Z6822 u104 104),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3218,Z7648,Z3218,Z3218⟩⟩,⟨⟨Z375,(R (R Z5050 u12 12) u76 76),Z375,Z375⟩,⟨(R u26 Z1405 26),Z6228,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2401,Z7012,Z2401,Z2401⟩,Z3397⟩,⟨⟨Z690,(R (R Z5362 u22 22) u86 86),Z690,Z690⟩,⟨(R Z1654 u88 88),Z6426,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2719 49),(R Z7185 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3680⟩,⟨⟨(R Z939 u17 17),Z5869,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z2001,Z6606,Z2001,Z2001⟩,⟨(R u113 Z2955 113),(R Z7427 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4747 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R (R (R Z4939 u12 12) u22 22) u76 76) u86 86),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1203 u22 22),Z6126,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),(R Z6894 u104 104),(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,⟨(R u127 Z3252 127),(R Z7698 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z437 65),Z5135,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1469,Z6278,Z1469,Z1469⟩,⟨(R Z2504 u104 104),(R Z7061 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3489⟩,⟨⟨Z721,(R (R Z5408 u22 22) u86 86),Z721,Z721⟩,⟨(R u100 Z1797 100),(R Z6466 u104 104),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2790,Z7234,Z2790,Z2790⟩,Z3760⟩,⟨⟨Z972,Z5978,Z972,Z972⟩,⟨Z2040,(R Z6647 u104 104),Z2040,Z2040⟩,⟨(R u63 Z3025 63),(R Z7501 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4853,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1004,(R Z6019 u116 116),Z1004,Z1004⟩,⟨Z2122,(R Z6728 u116 116),Z2122,Z2122⟩,⟨Z3124,(R (R Z7532 u88 88) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z275,(R (R Z4990 u12 12) u76 76),Z275,Z275⟩,⟨(R u26 Z1296 26),Z6172,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2355,Z6944,Z2355,Z2355⟩,⟨(R u63 Z3273 63),Z7764,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z512,Z5211,Z512,Z512⟩,⟨(R u26 Z1512 26),(R Z6358 u88 88),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2547 49),Z7118,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3572⟩,⟨⟨(R u79 Z750 79),Z5660,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6539,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨Z2855,(R Z7290 u116 116),Z2855,Z2855⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4897,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z6058,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2167,Z6777,Z2167,Z2167⟩,⟨(R Z3200 u58 58),(R Z7571 u104 104),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5034 u12 12) u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1376,(R Z6206 u104 104),Z1376,Z1376⟩,⟨Z2380,Z6978,Z2380,Z2380⟩,⟨Z3324,(R Z7837 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5323 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6394 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),(R Z7156 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3632⟩,⟨⟨(R u79 Z792 79),Z5839,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1936 38),(R Z6576 u104 104),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7370 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z4921 u12 12) u22 22) u76 76) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1180 u88 88),Z6096,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2235,(R Z6841 u104 104),Z2235,Z2235⟩,⟨Z3223,(R Z7660 u104 104),Z3223,Z3223⟩⟩,⟨⟨Z390,(R (R Z5054 u12 12) u76 76),Z390,Z390⟩,⟨Z1425,Z6242,Z1425,Z1425⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7018 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3417⟩,⟨⟨Z697,(R (R Z5368 u22 22) u86 86),Z697,Z697⟩,⟨Z1712,(R Z6438 u116 116),Z1712,Z1712⟩,⟨(R u113 Z2733 113),(R Z7202 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3688⟩,⟨⟨Z949,Z5947,Z949,Z949⟩,⟨Z2019,(R Z6619 u116 116),Z2019,Z2019⟩,⟨(R u122 Z2994 122),Z7451,(R u122 Z2994 122),(R u122 Z2994 122)⟩,(R (R Z4752 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R (R Z4945 u12 12) u22 22) u76 76) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1236 26),Z6132,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2318,(R Z6903 u88 88),Z2318,Z2318⟩,⟨(R u127 Z3256 127),(R Z7714 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z447 65),Z5168,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1480,Z6288,Z1480,Z1480⟩,⟨(R u49 Z2511 49),(R Z7084 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3498⟩,⟨⟨(R u15 Z727 15),(R (R Z5415 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1808,(R Z6482 u116 116),Z1808,Z1808⟩,⟨(R (R Z2803 u86 86) u102 102),Z7244,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3764⟩,⟨⟨Z976,Z5986,Z976,Z976⟩,⟨Z2050,(R Z6662 u116 116),Z2050,Z2050⟩,⟨(R u127 Z3049 127),(R (R Z7505 u88 88) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4788 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26264 ok26264)
