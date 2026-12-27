import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s28346 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 57349) (lf 57349)) (node (lf 2214797329) (lf 837755300651417628) (lf 2214797329) (lf 2214797329)) (node (lf 1728595) (lf 81370236092436) (lf 1728595) (lf 1728595)) (node (lf 7449731119) (lf 6174670860) (lf 7449731119) (lf 7449731119))) (node (node (lf 756688309476966532) (lf 734172510832263184) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 96218878664843) (lf 95669054717996) (lf 96218878664843) (lf 96218878664843)) (node (lf 135804250415303) (lf 12819185706) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880247) (lf 11140825126) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161207443) (lf 13825761358) (lf 14161207443) (lf 14161207443)) (node (lf 12282388647) (lf 116560715481146) (lf 12282388647) (lf 12282388647)) (node (lf 1843423) (lf 127550328922172) (lf 1843423) (lf 1843423)) (node (lf 2023663) (lf 127557442535506) (lf 2023663) (lf 2023663))) (node (node (lf 14563942553) (lf 85772107743256) (lf 14563942553) (lf 14563942553)) (node (lf 1459212463387459588) (lf 8265123247394833252438) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040911047) (lf 1099008066416705644) (lf 16040911047) (lf 16040911047)) (lf 3490079))) (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 8265006124671490523280) (lf 138548935098396) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8929206032956583854226) (lf 1004418175557320724) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13577380161132323242064) (lf 127553281785876) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 24740957921293) (lf 1008895936929988632) (lf 24740957921293) (lf 24740957921293)) (node (lf 59927477723179) (lf 8265006130714777223212) (lf 59927477723179) (lf 59927477723179)) (node (lf 66526426865689) (lf 1826876) (lf 66526426865689) (lf 66526426865689)) (node (lf 8389615675) (lf 129753781469226) (lf 8389615675) (lf 8389615675))) (node (node (lf 117108525670547) (lf 1080980466318344227) (lf 117108525670547) (lf 117108525670547)) (node (lf 1531963) (lf 8855446067257749012544) (lf 1531963) (lf 1531963)) (node (lf 876645) (lf 1099000917779185732) (lf 876645) (lf 876645)) (node (lf 8657969217) (lf 1098986069003108412) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698373275) (lf 8855211858086892765208) (lf 14698373275) (lf 14698373275)) (node (lf 127007486173319) (lf 105012487356424) (lf 127007486173319) (lf 127007486173319)) (node (lf 132506789388457) (lf 882780298319003656) (lf 132506789388457) (lf 132506789388457)) (lf 3309875))) (node (node (node (lf 13221666949) (lf 3260781) (lf 13221666949) (lf 13221666949)) (node (lf 56628540203047) (lf 7084324435803647606824) (lf 56628540203047) (lf 56628540203047)) (node (lf 64327403610181) (lf 107758515421220) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 491556) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956871) (lf 11275624488) (lf 9731956871) (lf 9731956871)) (node (lf 11142328850567594852390) (lf 8855401020266358947884) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51133398278219) (lf 14966997074) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329235005) (lf 14093533244) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3691175955) (lf 8264843985735028801552) (lf 3691175955) (lf 3691175955)) (node (lf 33539064438813) (lf 119861129461846) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990891) (lf 972888576562495562) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 7969939303522319876164) (lf 3326211) (lf 3326211))) (node (node (lf 10738704538) (lf 138548666662936) (lf 10738704538) (lf 10738704538)) (node (lf 15772377291) (lf 972852292678778888) (lf 15772377291) (lf 15772377291)) (node (lf 15906726059) (lf 127552476479496) (lf 15906726059) (lf 15906726059)) (lf 3506497))) (node (node (node (lf 13356032135) (lf 3375481) (lf 13356032135) (lf 13356032135)) (node (lf 22542605918217) (lf 117659019165736) (lf 22542605918217) (lf 22542605918217)) (node (lf 134704470204565) (lf 129757338239012) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724918087124272316500) (lf 1098986069003108388) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9731948680) (lf 12215148598) (lf 9731948680) (lf 9731948680)) (node (lf 12550824083) (lf 11677925422) (lf 12550824083) (lf 12550824083)) (node (lf 68725718605909) (lf 122607492366386) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056863) (lf 13288308806) (lf 1056863) (lf 1056863))) (node (node (lf 48929945329673) (lf 119856431841296) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 8855392031758801862734) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 1004421478253002834) (lf 15906709733) (lf 15906709733)) (node (lf 3522833) (lf 9002984000946279481426) (lf 3522833) (lf 3522833))) (node (node (lf 1826977) (lf 7895981168451274506268) (lf 1826977) (lf 1826977)) (node (lf 131405532717255) (lf 107764957872140) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980484331) (lf 93462515236876) (lf 16980484331) (lf 16980484331)) (lf 3244363)))) (node (node (node (node (lf 155655) (lf 3539287) (lf 155655) (lf 155655)) (node (lf 6509830161) (lf 7822284264148849655836) (lf 6509830161) (lf 6509830161)) (node (lf 102158438002440724053245970) (lf 12819005460) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194287) (lf 81369229459476) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885787659) (lf 864780748316999696) (lf 2885787659) (lf 2885787659)) (node (lf 129204227498123) (lf 7084387488397454164012) (lf 129204227498123) (lf 129204227498123)) (node (lf 9076798002144061571222) (lf 1004411579963850794) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1112522164304265398) (lf 972868784883204134) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7748434236364146507923) (lf 14362894422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 1135009369001230394) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 1004411581708681284) (lf 1843297) (lf 1843297)) (node (lf 1958079) (lf 127557845188696) (lf 1958079) (lf 1958079))) (node (node (lf 3959660571) (lf 92369177608216) (lf 3959660571) (lf 3959660571)) (node (lf 15369674949) (lf 1080987063925211232) (lf 15369674949) (lf 15369674949)) (node (lf 15503777959) (lf 74770817318920) (lf 15503777959) (lf 15503777959)) (lf 3227941))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 8265096193911231774748) (lf 417827) (lf 417827)) (node (lf 48933972369477) (lf 122605479362580) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303419347177) (lf 972858889278554132) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9887652997286160605194) (lf 774708756574732316) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 59926403915789) (lf 113261241024556) (lf 59926403915789) (lf 59926403915789)) (node (lf 12691900407449987481624) (lf 13289119814) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 16980599003) (lf 1062942977796210730) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268876933) (lf 1080987066810892384) (lf 10268876933) (lf 10268876933)) (node (lf 67623924949035) (lf 117661569302606) (lf 67623924949035) (lf 67623924949035)) (node (lf 942187) (lf 1004418178912763974) (lf 942187) (lf 942187)) (node (lf 17249050817) (lf 115454224498748) (lf 17249050817) (lf 17249050817))) (node (node (lf 51129237069845) (lf 100065759117336) (lf 51129237069845) (lf 51129237069845)) (node (lf 1035945575395639430) (lf 1004393985495842824) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108541542568) (lf 6272640657369000624136) (lf 128108541542568) (lf 128108541542568)) (lf 3506487))) (node (node (node (lf 4764803079) (lf 3375473) (lf 4764803079) (lf 4764803079)) (node (lf 96218610196615) (lf 8264916056523206393896) (lf 96218610196615) (lf 96218610196615)) (node (lf 51132995510293) (lf 111057050353700) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880275) (lf 655396) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706443) (lf 864785697394393132) (lf 13892706443) (lf 13892706443)) (node (lf 131403384971431) (lf 9298140892434703007788) (lf 131403384971431) (lf 131403384971431)) (node (lf 104576584825608357357895706) (lf 14967046232) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658288700) (lf 15838576700) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268893319) (lf 6862963493724590800912) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311917) (lf 138552827412566) (lf 68723839311917) (lf 68723839311917)) (node (lf 8929278100447367282850) (lf 1044946171204460618) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 9002983993249698086980) (lf 3293449) (lf 3293449))) (node (node (lf 778273) (lf 1008889887468552216) (lf 778273) (lf 778273)) (node (lf 15906463941) (lf 1044909887320743944) (lf 15906463941) (lf 15906463941)) (node (lf 16846250155) (lf 8707809033486695284744) (lf 16846250155) (lf 16846250155)) (lf 3195205))) (node (node (node (lf 9739988966106397196292) (lf 3539321) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1333122667058085896) (lf 11275272232) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 9002984002601856041108) (lf 1004400584578973734) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980549875) (lf 115454895603748) (lf 16980549875) (lf 16980549875))) (node (node (lf 1204243) (lf 1008906383028650038) (lf 1204243) (lf 1204243)) (node (lf 133603213598867) (lf 116560447045686) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332555767837) (lf 122607492530226) (lf 53332555767837) (lf 53332555767837)) (node (lf 974943) (lf 118760812511306) (lf 974943) (lf 974943))) (node (node (lf 10330573015638421438472) (lf 138548129792016) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1441222253865320480) (lf 963883578008715342) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15906676933) (lf 1062964968028889170) (lf 15906676933) (lf 15906676933)) (lf 3293461)) (node (node (lf 1826971) (lf 774704905868115996) (lf 1826971) (lf 1826971)) (node (lf 1071978770998051014) (lf 14965932044) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 132507057823917) (lf 13153894412) (lf 132507057823917) (lf 132507057823917)) (lf 3490127)))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 1138821) (lf 1138821)) (node (lf 12953329821) (lf 9298023790048298139676) (lf 12953329821) (lf 12953329821)) (node (lf 118211795902611) (lf 882786897200971796) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040911023) (lf 9932603412) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 734172511369134104) (lf 11476787339) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 8264979109117012951084) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53332287348821) (lf 93464864456746) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955258445950943320) (lf 11408998442) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 83418980732527781374738436) (lf 16107462768) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953510057) (lf 119859653066816) (lf 12953510057) (lf 12953510057)) (node (lf 106390194929471084095471648) (lf 1004418178778546244) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067577) (lf 15838576732) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361555) (lf 756688308335345688) (lf 10537361555) (lf 10537361555)) (node (lf 1630279) (lf 122605479125012) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 1062924286097981448) (lf 66527500754985) (lf 66527500754985)) (lf 3162407))) (node (node (node (lf 1409392645) (lf 3342691) (lf 1409392645) (lf 1409392645)) (node (lf 10773096719422698307588) (lf 8043744272225569259548) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 64327672045651) (lf 1099000914557960212) (lf 64327672045651) (lf 64327672045651)) (node (lf 140753663541484) (lf 81370035126292) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1140973579) (lf 10940022812) (lf 1140973579) (lf 1140973579)) (node (lf 15839109290) (lf 131952938975276) (lf 15839109290) (lf 15839109290)) (node (lf 123709622493337) (lf 13556768842) (lf 123709622493337) (lf 123709622493337)) (node (lf 16846250203) (lf 115460666966066) (lf 16846250203) (lf 16846250203))) (node (node (lf 117108525670533) (lf 7084234350616960499728) (lf 117108525670533) (lf 117108525670533)) (node (lf 855786745484361882) (lf 13825409102) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925349) (lf 1044943972181205062) (lf 1925349) (lf 1925349)) (node (lf 1157563658807279808) (lf 972892974139195452) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 51129237020685) (lf 864774699392434200) (lf 51129237020685) (lf 51129237020685)) (node (lf 50033081278475) (lf 14966390792) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742795) (lf 93467615510536) (lf 7315742795) (lf 7315742795)) (lf 3277117))) (node (node (node (lf 9597689991) (lf 3506545) (lf 9597689991) (lf 9597689991)) (node (lf 127005875364007) (lf 7896026211044618059816) (lf 127005875364007) (lf 127005875364007)) (node (lf 134704738771155) (lf 115455096930340) (lf 134704738771155) (lf 134704738771155)) (node (lf 16309182643) (lf 15570108452) (lf 16309182643) (lf 16309182643))) (node (node (lf 7600842263877932630150) (lf 981879287706239020) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1071961176664260750) (lf 100067235512366) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1126021967331868874) (lf 15570821224) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1153060609606975724) (lf 115461874925636) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12282159239) (lf 8264916043329066860560) (lf 12282159239) (lf 12282159239)) (node (lf 532543) (lf 138553095848026) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 115461539381328) (lf 7047258181) (lf 7047258181)) (node (lf 3260685) (lf 7969939304621831503942) (lf 3260685) (lf 3260685))) (node (node (lf 188431) (lf 92369446043676) (lf 188431) (lf 188431)) (node (lf 1933514) (lf 14965571596) (lf 1933514) (lf 1933514)) (node (lf 68727060930605) (lf 9932275724) (lf 68727060930605) (lf 68727060930605)) (lf 3342661))) (node (node (node (lf 92918464454791) (lf 3391869) (lf 92918464454791) (lf 92918464454791)) (node (lf 15637749897) (lf 9298113868637915480104) (lf 15637749897) (lf 15637749897)) (node (lf 48934106587207) (lf 122606687223846) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443547861) (lf 93469628776486) (lf 16443547861) (lf 16443547861))) (node (node (lf 5570207763) (lf 927843788759089210) (lf 5570207763) (lf 5570207763)) (node (lf 16443138197) (lf 138550679928886) (lf 16443138197) (lf 16443138197)) (node (lf 12839366271999406669852) (lf 107758515421244) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105591) (lf 14093533264) (lf 2105591) (lf 2105591))) (node (node (lf 14563877015) (lf 8855391997673941401616) (lf 14563877015) (lf 14563877015)) (node (lf 614467) (lf 963886876543598676) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 122610042765400) (lf 7986815079) (lf 7986815079)) (lf 3522841)) (node (node (lf 1564815) (lf 100066027552796) (lf 1564815) (lf 1564815)) (node (lf 8781650092016033906830) (lf 122610042732556) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484325) (lf 14496235532) (lf 16980484325) (lf 16980484325)) (lf 3260753)))) (node (node (node (node (lf 1138823) (lf 3244381) (lf 1138823) (lf 1138823)) (node (lf 15100813465) (lf 119857237147676) (lf 15100813465) (lf 15100813465)) (node (lf 133605092909203) (lf 1004413777510744084) (lf 133605092909203) (lf 133605092909203)) (node (lf 62129722695761) (lf 9932767252) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624500363) (lf 10939990040) (lf 13624500363) (lf 13624500363)) (node (lf 33538124898341) (lf 105564659515436) (lf 33538124898341) (lf 33538124898341)) (node (lf 53332287348761) (lf 12819251250) (lf 53332287348761) (lf 53332287348761)) (node (lf 13872528070710259417176) (lf 115460130095146) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 10182981046451145187332) (lf 981897979403911246) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1581209) (lf 138551351017536) (lf 1581209) (lf 1581209)) (node (lf 123709958062240) (lf 122608700588100) (lf 123709958062240) (lf 123709958062240)) (node (lf 8658034801) (lf 134156257230956) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627475) (lf 94568200896536) (lf 12550627475) (lf 12550627475)) (node (lf 12027736546106338197510) (lf 122609640030271) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196222757368004648) (lf 666607517010395144) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3457325))) (node (node (node (lf 4630683653) (lf 3342697) (lf 4630683653) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 9298140883638609985564) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 64327135158293) (lf 778276) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255348851) (lf 11408850980) (lf 8255348851) (lf 8255348851))) (node (node (lf 5301723147) (lf 89620667629596) (lf 5301723147) (lf 5301723147)) (node (lf 1433647) (lf 8265096202707324796972) (lf 1433647) (lf 1433647)) (node (lf 119311374647448) (lf 778320) (lf 119311374647448) (lf 119311374647448)) (node (lf 2072701) (lf 13153894460) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 85771570872336) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 123159530176596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 111063492853834) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 1098997064119550012) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736280076) (lf 119856968712216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12175328519691862294538) (lf 1004411577682149384) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7181262891) (lf 9127460872) (lf 7181262891) (lf 7181262891)) (lf 3375425))) (node (node (node (lf 11208351879) (lf 3277173) (lf 11208351879) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 105564391079976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 134704470319253) (lf 6376095780) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867093) (lf 118753161871396) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10035172900632860393480) (lf 107213927415852) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11289920813158002606098) (lf 9298023799943902789678) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956382669815962) (lf 15838576735) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105000128748) (lf 129755526299716) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1253401) (lf 100065222246416) (lf 1253401) (lf 1253401)) (node (lf 1581247) (lf 16107110512) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 12818546768) (lf 7315693605) (lf 7315693605)) (node (lf 3408145) (lf 118753430536272) (lf 3408145) (lf 3408145))) (node (node (lf 1319067) (lf 9297915703657241051164) (lf 1319067) (lf 1319067)) (node (lf 44535523139655) (lf 1564684) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429788191944845590572) (lf 107756703219724) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3293511))) (node (node (node (lf 92919001391241) (lf 3383707) (lf 92919001391241) (lf 92919001391241)) (node (lf 25841543503883) (lf 8265123222106065813544) (lf 25841543503883) (lf 25841543503883)) (node (lf 103367511432038939215151126) (lf 1044926379995160614) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147479) (lf 111061815083046) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 12886237248) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 8265006138411358617658) (lf 30239992635415) (lf 30239992635415)) (node (lf 794719) (lf 122609103093820) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 15838576720) (lf 2056439) (lf 2056439))) (node (node (lf 119307280490633) (lf 9298140877041540218896) (lf 119307280490633) (lf 119307280490633)) (node (lf 1663171) (lf 8855446078252865290324) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 1099000919121363032) (lf 16040927463) (lf 16040927463)) (lf 3359007)) (node (node (lf 2214830105) (lf 7600896313666168111132) (lf 2214830105) (lf 2214830105)) (node (lf 62128917192721) (lf 129755190755340) (lf 62128917192721) (lf 62128917192721)) (node (lf 1957999) (lf 16375513100) (lf 1957999) (lf 1957999)) (lf 3195219))))) (node (node (node (node (node (lf 90117) (lf 3424599) (lf 90117) (lf 90117)) (node (lf 4362346521) (lf 9297996768450533867548) (lf 4362346521) (lf 4362346521)) (node (lf 63228026216531) (lf 122605478903828) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194347) (lf 129749620490252) (lf 16175194347) (lf 16175194347))) (node (node (lf 756688309946753158) (lf 756694357259911184) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 129204361732267) (lf 100067101294636) (lf 129204361732267) (lf 129204361732267)) (node (lf 119311441649815) (lf 14966669354) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 127554489745446) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 14227767331) (lf 12013756563) (lf 12013756563)) (node (lf 12282388631) (lf 123157785346106) (lf 12282388631) (lf 12282388631)) (node (lf 1827035) (lf 129749620613180) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 129756465823826) (lf 2023647) (lf 2023647))) (node (node (lf 14563877001) (lf 8264843990133075312664) (lf 14563877001) (lf 14563877001)) (node (lf 1459221259480481796) (lf 9298140915524447191126) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911015) (lf 666607512983797768) (lf 16040911015) (lf 16040911015)) (lf 3522847))) (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 303139) (lf 7896134290838605381660) (lf 303139) (lf 303139)) (node (lf 8929206034056095482002) (lf 972858889748545556) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161132323209296) (lf 129752305074196) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 80999653353768227677749252) (lf 1080953530968047640) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403964941) (lf 8855301941074556616748) (lf 59926403964941) (lf 59926403964941)) (node (lf 66526963769369) (lf 13154902084) (lf 66526963769369) (lf 66526963769369)) (node (lf 8255135803) (lf 134151828045866) (lf 8255135803) (lf 8255135803))) (node (node (lf 14295408787) (lf 1008923975214694486) (lf 14295408787) (lf 14295408787)) (node (lf 33539064487979) (lf 9298167925027583557696) (lf 33539064487979) (lf 33539064487979)) (node (lf 942181) (lf 909835982755938374) (lf 942181) (lf 942181)) (node (lf 8657838145) (lf 972886377069330492) (lf 8657838145) (lf 8657838145))) (node (node (lf 8043618171440365453450) (lf 774702706844860440) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035945575865442498) (lf 666607518017028104) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 131957033582820) (lf 74772159692808) (lf 131957033582820) (lf 131957033582820)) (lf 3359031))) (node (node (node (lf 107762072748165) (lf 3309933) (lf 107762072748165) (lf 107762072748165)) (node (lf 88859811084653856798556166) (lf 94569274638376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933972254741) (lf 122608700391460) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846332147) (lf 13153894436) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745239183) (lf 1008898686447255592) (lf 11745239183) (lf 11745239183)) (node (lf 11142328850567594852366) (lf 963864886311043116) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 67626206978123) (lf 14496235583) (lf 67626206978123) (lf 67626206978123)) (node (lf 68726792364093) (lf 14496235580) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838659603) (lf 9297861653864642740240) (lf 5838659603) (lf 5838659603)) (node (lf 68723570860077) (lf 123159664394326) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925315) (lf 1004421477716131914) (lf 1925315) (lf 1925315)) (node (lf 3178761) (lf 945863680062013508) (lf 3178761) (lf 3178761))) (node (node (lf 10537353364) (lf 954846691940007960) (lf 10537353364) (lf 10537353364)) (node (lf 14698504331) (lf 1004421473286946824) (lf 14698504331) (lf 14698504331)) (node (lf 16040943819) (lf 129751499767816) (lf 16040943819) (lf 16040943819)) (lf 3522881))) (node (node (node (lf 7305658333200028598407) (lf 3424633) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 119858042454056) (lf 57727112241189) (lf 57727112241189)) (node (lf 1098997070630109380) (lf 134155384815652) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13724936101522781798484) (lf 118753162035236) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10738606222) (lf 12214362166) (lf 10738606222) (lf 10738606222)) (node (lf 16308986035) (lf 138550143057966) (lf 16308986035) (lf 16308986035)) (node (lf 51133398294557) (lf 1004410480989077554) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007735) (lf 127556637229126) (lf 1007735) (lf 1007735))) (node (node (lf 10330573015638421454868) (lf 123154966773776) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1441187619047702560) (lf 954876378753957966) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 16443580645) (lf 115455097012306) (lf 16443580645) (lf 16443580645)) (node (lf 3178773) (lf 1098993765584699474) (lf 3178773) (lf 3178773))) (node (node (lf 1269911) (lf 8043555121041219354652) (lf 1269911) (lf 1269911)) (node (lf 113813078204559) (lf 108858027065356) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906726061) (lf 1062942977795899404) (lf 15906726061) (lf 15906726061)) (lf 3260747)))) (node (node (node (node (lf 155659) (lf 3178841) (lf 155659) (lf 155659)) (node (lf 6510092321) (lf 8265006121918684200988) (lf 6510092321) (lf 6510092321)) (node (lf 102158438020455122562727954) (lf 9932890132) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943823) (lf 91269397528596) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033271307) (lf 927831143100301328) (lf 5033271307) (lf 5033271307)) (node (lf 102816082649227) (lf 102266124582956) (lf 102816082649227) (lf 102816082649227)) (node (lf 9076798002144061472918) (lf 105014769614890) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440393833) (lf 91265639612454) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1220629) (lf 14631067738) (lf 1220629) (lf 1220629)) (node (lf 1581239) (lf 113262583201856) (lf 1581239) (lf 1581239)) (node (lf 53332555800657) (lf 909834883244310596) (lf 53332555800657) (lf 53332555800657)) (node (lf 1827007) (lf 129756868477016) (lf 1827007) (lf 1827007))) (node (node (lf 6107144219) (lf 7822176175558769311768) (lf 6107144219) (lf 6107144219)) (node (lf 14295801989) (lf 9298240000213807661152) (lf 14295801989) (lf 14295801989)) (node (lf 9076870068535266164902) (lf 882780298318807048) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260709))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 1368227) (lf 8855392004271011168284) (lf 1368227) (lf 1368227)) (node (lf 64327403610195) (lf 1044916484390510612) (lf 64327403610195) (lf 64327403610195)) (node (lf 1153054011731837160) (lf 7748515297854340235284) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9887652997285959254020) (lf 819744752848519196) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59927477723149) (lf 116559775957036) (lf 59927477723149) (lf 59927477723149)) (node (lf 123709622509781) (lf 13288333382) (lf 123709622509781) (lf 123709622509781)) (node (lf 16980598971) (lf 11945869362) (lf 16980598971) (lf 16980598971))) (node (node (lf 117108257235077) (lf 123156242038880) (lf 117108257235077) (lf 117108257235077)) (node (lf 94905178124558541550600218) (lf 119860592590926) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876579) (lf 1004421477447696454) (lf 876579) (lf 876579)) (node (lf 17248952545) (lf 118753162035260) (lf 17248952545) (lf 17248952545))) (node (node (lf 51129505521685) (lf 837753101628162072) (lf 51129505521685) (lf 51129505521685)) (node (lf 8486466157489704943750) (lf 860280996443275272) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131957033582760) (lf 91268592222216) (lf 131957033582760) (lf 131957033582760)) (lf 3522871))) (node (node (node (lf 2617434119) (lf 3408241) (lf 2617434119) (lf 2617434119)) (node (lf 127005338443943) (lf 774711502937882664) (lf 127005338443943) (lf 127005338443943)) (node (lf 64327672045589) (lf 122609103093796) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880243) (lf 14093533220) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 11544059948) (lf 11745222791) (lf 11745222791)) (node (lf 131403384971407) (lf 1008900882584829996) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003407855819) (lf 1564764) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672121417788) (lf 16375513148) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429659287) (lf 7084324422609508073488) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311901) (lf 123159932829786) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 1062960569982378058) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 1098986069003305028) (lf 3326217) (lf 3326217))) (node (node (lf 221207) (lf 6346436651858344083484) (lf 221207) (lf 221207)) (node (lf 15839346884) (lf 1062924286098661384) (lf 15839346884) (lf 15839346884)) (node (lf 15772246187) (lf 8560262102494514708488) (lf 15772246187) (lf 15772246187)) (lf 3227973))) (node (node (node (lf 9740061023700435124228) (lf 3187075) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11342766217) (lf 138549740404776) (lf 11342766217) (lf 11342766217)) (node (lf 1098995421161226388) (lf 1004410480183771174) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662549) (lf 118753430536228) (lf 16443662549) (lf 16443662549))) (node (node (lf 1543675923) (lf 1135007172595253302) (lf 1543675923) (lf 1543675923)) (node (lf 8929061901273685835922) (lf 123157516910646) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057693) (lf 1004418177570586674) (lf 68725987057693) (lf 68725987057693)) (node (lf 909407) (lf 13556744266) (lf 909407) (lf 909407))) (node (node (lf 84122774184073) (lf 7822347307946563190800) (lf 84122774184073) (lf 84122774184073)) (node (lf 140750441922720) (lf 9298122896727891165262) (lf 140750441922720) (lf 140750441922720)) (node (lf 16443547845) (lf 1062972121699680338) (lf 16443547845) (lf 16443547845)) (lf 3326229)) (node (node (lf 1237135) (lf 9297933718055750565916) (lf 1237135) (lf 1237135)) (node (lf 999912930287337614) (lf 115455096930316) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980517101) (lf 13556596748) (lf 16980517101) (lf 16980517101)) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 15100813469) (lf 113260167282716) (lf 15100813469) (lf 15100813469)) (node (lf 133605361361107) (lf 1004410478975811604) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040714415) (lf 107762072190996) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624270987) (lf 702645109250031640) (lf 13624270987) (lf 13624270987)) (node (lf 8633913990596238000266) (lf 8855274919476792344620) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 66526426882133) (lf 1062942977796333610) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872528070710259515496) (lf 107763548586026) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10182981046451145187346) (lf 1335416) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12953510041) (lf 123158187999296) (lf 12953510041) (lf 12953510041)) (node (lf 106390194929471083827036192) (lf 972885278027612228) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658067569) (lf 16375513180) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361547) (lf 9297915701458217795608) (lf 10537361547) (lf 10537361547)) (node (lf 47834057990151) (lf 122606687084582) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642281) (lf 666607514057605128) (lf 66528037642281) (lf 66528037642281)) (lf 3309863))) (node (node (node (lf 2483134469) (lf 3178857) (lf 2483134469) (lf 2483134469)) (node (lf 10773348923201055662114) (lf 9298122869240100470812) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 51132995624981) (lf 122606686879780) (lf 51132995624981) (lf 51132995624981)) (node (lf 140753663541480) (lf 7969939277134040809492) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3154255887) (lf 927831143905607708) (lf 3154255887) (lf 3154255887)) (node (lf 15839109290) (lf 11543707692) (lf 15839109290) (lf 15839109290)) (node (lf 123159866687700) (lf 14966931530) (lf 123159866687700) (lf 123159866687700)) (node (lf 16846250171) (lf 118759201898546) (lf 16846250171) (lf 16846250171))) (node (node (lf 14295474325) (lf 83572547584016) (lf 14295474325) (lf 14295474325)) (node (lf 1126004372998078634) (lf 138552290541646) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990885) (lf 1062958370959122502) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 118753430536252) (lf 3162371) (lf 3162371))) (node (node (lf 51131384569877) (lf 113259898847256) (lf 51131384569877) (lf 51131384569877)) (node (lf 12175328519692063694914) (lf 122604673794056) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7315742763) (lf 9127297032) (lf 7315742763) (lf 7315742763)) (lf 3309885))) (node (node (node (lf 10134560903) (lf 3539313) (lf 10134560903) (lf 10134560903)) (node (lf 127005875298439) (lf 7084387486198430908456) (lf 127005875298439) (lf 127005875298439)) (node (lf 119311307530389) (lf 122609640030244) (lf 119311307530389) (lf 119311307530389)) (node (lf 9224480056519836713138) (lf 15838576676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 1008900885470511148) (lf 1187857) (lf 1187857)) (node (lf 1071961176664227982) (lf 105564793733166) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 999919527894007962) (lf 15570108511) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1153060609606975724) (lf 118760409858116) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14429642887) (lf 774698308798349328) (lf 14429642887) (lf 14429642887)) (node (lf 516155) (lf 131956428636256) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 122609640030288) (lf 7047258149) (lf 7047258149)) (node (lf 3293453) (lf 972886377337913414) (lf 3293453) (lf 3293453))) (node (node (lf 778263) (lf 7822176177757792567324) (lf 778263) (lf 778263)) (node (lf 15839346884) (lf 122606686879756) (lf 15839346884) (lf 15839346884)) (node (lf 13429788193594314408036) (lf 81369229328396) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162439))) (node (node (node (lf 92919001325703) (lf 3416479) (lf 92919001325703) (lf 92919001325703)) (node (lf 127554691580040) (lf 8265105207707556298792) (lf 127554691580040) (lf 127554691580040)) (node (lf 48934106488855) (lf 1004418176765280294) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041812513980628) (lf 11140562982) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3422773267) (lf 981886984287633466) (lf 3422773267) (lf 3422773267)) (node (lf 2007189) (lf 105565599039546) (lf 2007189) (lf 2007189)) (node (lf 12839492374438441861148) (lf 122608700391484) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105583) (lf 14496235600) (lf 2105583) (lf 2105583))) (node (node (lf 88520954912905) (lf 954842293893496848) (lf 88520954912905) (lf 88520954912905)) (node (lf 680003) (lf 8265123246295321624660) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 1044953867785855064) (lf 7047274567) (lf 7047274567)) (lf 3391773)) (node (node (lf 1826959) (lf 7822239228152575868956) (lf 1826959) (lf 1826959)) (node (lf 62128917192783) (lf 6376095756) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906676909) (lf 753676) (lf 15906676909) (lf 15906676909)) (lf 3293521)))) (node (node (node (node (lf 1204359) (lf 3277149) (lf 1204359) (lf 1204359)) (node (lf 12953329809) (lf 123155772080156) (lf 12953329809) (lf 12953329809)) (node (lf 8929206034056162730178) (lf 105013293219860) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 111225898279995991999184976) (lf 115458653700116) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 909820593553129611) (lf 10201096216) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 24741897609229) (lf 7600923344060025405484) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426882073) (lf 14966734898) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872528070710125199448) (lf 118758665027626) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 10268876947) (lf 1008919577168183374) (lf 10268876947) (lf 10268876947)) (node (lf 1384601) (lf 7896134310629814681664) (lf 1384601) (lf 1384601)) (node (lf 140752589668512) (lf 1044942872669577284) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658034785) (lf 107757508788284) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111123) (lf 7822194189957278826520) (lf 14698111123) (lf 14698111123)) (node (lf 12027736550504384708614) (lf 122610042732607) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196226605860044840) (lf 666607517815701512) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3359023))) (node (node (node (lf 4630814725) (lf 3178861) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 9298167905236374257692) (lf 1368103) (lf 1368103)) (node (lf 51133264076869) (lf 1826852) (lf 51133264076869) (lf 51133264076869)) (node (lf 7852679251) (lf 93463857414180) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301723143) (lf 774711505823563816) (lf 5301723143) (lf 5301723143)) (node (lf 25841409253391) (lf 954857687056285740) (lf 25841409253391) (lf 25841409253391)) (node (lf 123159866687640) (lf 1826896) (lf 123159866687640) (lf 123159866687640)) (node (lf 68727732084829) (lf 13288128572) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1677910023) (lf 7600761199080276983824) (lf 1677910023) (lf 1677910023)) (node (lf 35738222026797) (lf 131955623329876) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990887) (lf 122609103142986) (lf 1990887) (lf 1990887)) (node (lf 3260675) (lf 127550328897596) (lf 3260675) (lf 3260675))) (node (node (lf 87971467575444) (lf 123155503644696) (lf 87971467575444) (lf 87971467575444)) (node (lf 14698537163) (lf 909801897895477256) (lf 14698537163) (lf 14698537163)) (node (lf 16040960235) (lf 115457848393736) (lf 16040960235) (lf 16040960235)) (lf 3408193))) (node (node (node (lf 13355835527) (lf 3309941) (lf 13355835527) (lf 13355835527)) (node (lf 8486322021408760414342) (lf 9298023796645367906344) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 134704738771141) (lf 14966030372) (lf 134704738771141) (lf 134704738771141)) (node (lf 112434676557187077582389332) (lf 6174507044) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10035389081661512728588) (lf 1135001675037114412) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 11289920815357025861650) (lf 113261375242286) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332555817045) (lf 16376127604) (lf 53332555817045) (lf 53332555817045)) (node (lf 140754468897004) (lf 134153572876356) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 13745439023113) (lf 105562780467216) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564859) (lf 138554572243056) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 129757338239056) (lf 7852564549) (lf 7852564549)) (node (lf 3440913) (lf 1044953867785797712) (lf 3440913) (lf 3440913))) (node (node (lf 1319063) (lf 94568469331996) (lf 1319063) (lf 1319063)) (node (lf 61028331806795) (lf 778252) (lf 61028331806795) (lf 61028331806795)) (node (lf 13429788193594314358828) (lf 5369004044) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3342663))) (node (node (node (lf 6198790635083801870468) (lf 3441023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 58827026571307) (lf 1008898683561574440) (lf 58827026571307) (lf 58827026571307)) (node (lf 103367511432038939215052822) (lf 1044957720237375526) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147447) (lf 11140726822) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 954868679756505152) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258023) (lf 8855301948771138011194) (lf 65424633258023) (lf 65424633258023)) (node (lf 778331) (lf 122609640030268) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 16375513168) (lf 2056431) (lf 2056431))) (node (node (lf 14563877013) (lf 9298167898639304491024) (lf 14563877013) (lf 14563877013)) (node (lf 1728707) (lf 1008922872817385556) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 127550328922204) (lf 16577798375) (lf 16577798375)) (lf 3408159)) (node (node (lf 2214830097) (lf 7822257242551085383708) (lf 2214830097) (lf 2214830097)) (node (lf 1513271053890756686) (lf 129749620613132) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7584211023) (lf 5369200652) (lf 7584211023) (lf 7584211023)) (lf 3227987))))) (node (node (node (node (node (lf 155653) (lf 3473751) (lf 155653) (lf 155653)) (node (lf 6509830169) (lf 105563585773596) (lf 6509830169) (lf 6509830169)) (node (lf 50033618214931) (lf 1004393986301149204) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194343) (lf 118753430536204) (lf 16175194343) (lf 16175194343))) (node (node (lf 756688309946753156) (lf 774708755769425936) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 102815948431499) (lf 7822239236948668891180) (lf 102815948431499) (lf 102815948431499)) (node (lf 9076798002144061571270) (lf 1004410480452206634) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 129753513033766) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 14228414548) (lf 14161240211) (lf 14161240211)) (node (lf 12282290327) (lf 138550948364346) (lf 12282290327) (lf 12282290327)) (node (lf 1827031) (lf 129757338239036) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 134154512400466) (lf 2023615) (lf 2023615))) (node (node (lf 7969714099905612644488) (lf 702645112806801432) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11953940565910645915652) (lf 9298167937122211463254) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 74769206706184) (lf 16577781959) (lf 16577781959)) (lf 3178789))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 319523) (lf 8043708243428550230044) (lf 319523) (lf 319523)) (node (lf 1744981) (lf 1004421474092253204) (lf 1744981) (lf 1744981)) (node (lf 13577380161132188991568) (lf 134150351650836) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 9887580933094851559428) (lf 89620399194136) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33538124849165) (lf 864785694508711980) (lf 33538124849165) (lf 33538124849165)) (node (lf 12691900407449987498068) (lf 13154115652) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16980599027) (lf 972870983906459690) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537345173) (lf 1080981569252753494) (lf 10537345173) (lf 10537345173)) (node (lf 67624059232299) (lf 1135012667536113728) (lf 67624059232299) (lf 67624059232299)) (node (lf 876647) (lf 1004413780866187334) (lf 876647) (lf 876647)) (node (lf 17249050865) (lf 111056043720764) (lf 17249050865) (lf 17249050865))) (node (node (lf 1286173) (lf 9297933715856727310360) (lf 1286173) (lf 1286173)) (node (lf 963883583311200390) (lf 1004384089891045384) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1080992019110461608) (lf 972852292208590856) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3424567))) (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 7822194198753371848744) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327403610133) (lf 108858027065380) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662547) (lf 13288128548) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892722831) (lf 819749701120606252) (lf 13892722831) (lf 13892722831)) (node (lf 11142328850567594819598) (lf 8265123224305089069100) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104575551798932480008470554) (lf 14497079384) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672658419804) (lf 753724) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838921751) (lf 92368640737296) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860061) (lf 131955757547606) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925283) (lf 111057050501194) (lf 1925283) (lf 1925283)) (node (lf 3211529) (lf 9002956971651933814852) (lf 3211529) (lf 3211529))) (node (node (lf 10738704532) (lf 9298122867041077215256) (lf 10738704532) (lf 10738704532)) (node (lf 129207314800843) (lf 74773166784520) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 134149546344456) (lf 16040943787) (lf 16040943787)) (lf 3547567))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 123156577386536) (lf 57727112241161) (lf 57727112241161)) (node (lf 972894631594852500) (lf 12819152934) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13724936103172250566740) (lf 6174670884) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 87970662170760) (lf 927841589735833654) (lf 87970662170760) (lf 87970662170760)) (node (lf 16308920467) (lf 105565330604086) (lf 16308920467) (lf 16308920467)) (node (lf 68725718605853) (lf 1004411580500721714) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007711) (lf 134153707094086) (lf 1007711) (lf 1007711))) (node (node (lf 10330573011789929414664) (lf 131951059927056) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11806492703664705601568) (lf 8265105228598277226574) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638241477) (lf 122609640112210) (lf 15638241477) (lf 15638241477)) (node (lf 3195157) (lf 1098997064119582808) (lf 3195157) (lf 3195157))) (node (node (lf 1269903) (lf 8264916049926136627228) (lf 1269903) (lf 1269903)) (node (lf 131405532717199) (lf 122608834625548) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091621) (lf 11945787404) (lf 139104396091621) (lf 139104396091621)) (lf 3342667)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805813401) (lf 8855301932278463594524) (lf 10805813401) (lf 10805813401)) (node (lf 120410953392339) (lf 14966489108) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040943791) (lf 93468420816916) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033385995) (lf 1008895936393117712) (lf 5033385995) (lf 5033385995)) (node (lf 6862972516324592599178) (lf 7600896322462261133356) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9076798001593970114710) (lf 122606955659306) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621122665) (lf 1062940778772791334) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 46730922074131) (lf 15033720928) (lf 46730922074131) (lf 46730922074131)) (node (lf 1499305) (lf 116561118134336) (lf 1499305) (lf 1499305)) (node (lf 70925010313249) (lf 1004413780731969604) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445859000902036996286) (lf 134154915053656) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107127819) (lf 7895963151853741735960) (lf 6107127819) (lf 6107127819)) (node (lf 15369543813) (lf 1135039055815180400) (lf 15369543813) (lf 15369543813)) (node (lf 1908841) (lf 945830694041518088) (lf 1908841) (lf 1908841)) (lf 3309861))) (node (node (node (lf 2483101701) (lf 3539297) (lf 2483101701) (lf 2483101701)) (node (lf 1400995) (lf 954848890963263516) (lf 1400995) (lf 1400995)) (node (lf 48933972369429) (lf 1062930883168428052) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153054011731837160) (lf 7969876226739257507860) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9887652997286160605188) (lf 837759151358033948) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11068532865973856059404) (lf 117659287601196) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119311441764505) (lf 14966898758) (lf 119311441764505) (lf 119311441764505)) (node (lf 16846315739) (lf 107764085456946) (lf 16846315739) (lf 16846315739))) (node (node (lf 14295441557) (lf 5756068777307456864272) (lf 14295441557) (lf 14295441557)) (node (lf 138001260109995) (lf 123159127523406) (lf 138001260109995) (lf 138001260109995)) (node (lf 106994141370981130044981282) (lf 108858027245638) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952513) (lf 6174670908) (lf 17248952513) (lf 17248952513))) (node (node (lf 51129505521677) (lf 105563317338136) (lf 51129505521677) (lf 51129505521677)) (node (lf 1663051) (lf 12818907144) (lf 1663051) (lf 1663051)) (node (lf 131957033566376) (lf 6567788562548890320904) (lf 131957033566376) (lf 131957033566376)) (lf 3359035))) (node (node (node (lf 4764917767) (lf 3457393) (lf 4764917767) (lf 4764917767)) (node (lf 127004935774343) (lf 9297933724652820332584) (lf 127004935774343) (lf 127004935774343)) (node (lf 64327135043605) (lf 12818448420) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315731) (lf 14496235556) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706439) (lf 13087637548) (lf 13892706439) (lf 13892706439)) (node (lf 855780147877691534) (lf 9298167914032467279916) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410684874907) (lf 778332) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245805) (lf 108864805060676) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159251) (lf 94567664025616) (lf 12282159251) (lf 12282159251)) (node (lf 68723570745373) (lf 131956025983066) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315726437) (lf 1062972121162809418) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 9003074065242245660740) (lf 3178765) (lf 3178765))) (node (node (lf 221199) (lf 6862945485923151052828) (lf 221199) (lf 221199)) (node (lf 1654980) (lf 1062972116733624328) (lf 1654980) (lf 1654980)) (node (lf 9224444023324234301610) (lf 1062924286098636808) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260741))) (node (node (node (lf 9740061028098481635332) (lf 3219847) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15637749927) (lf 7896161319033439420456) (lf 15637749927) (lf 15637749927)) (node (lf 1098997070629994644) (lf 1004411579695415334) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16980549861) (lf 1044953867785797668) (lf 16980549861) (lf 16980549861))) (node (node (lf 1812111379) (lf 864793393975787578) (lf 1812111379) (lf 1812111379)) (node (lf 1466517) (lf 131953610063926) (lf 1466517) (lf 1466517)) (node (lf 68725718556701) (lf 1004421476105519154) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138689183988937637950) (lf 127556905664586) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10268893321) (lf 8043735258429244735504) (lf 10268893321) (lf 10268893321)) (node (lf 565315) (lf 8043744303011894837332) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 1099000918718709842) (lf 1892455) (lf 1892455)) (lf 3424537)) (node (node (lf 1564823) (lf 95667980976156) (lf 1564823) (lf 1564823)) (node (lf 1071978770998050958) (lf 122609640030220) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104396091565) (lf 655372) (lf 139104396091565) (lf 139104396091565)) (lf 3211601)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 10805780625) (lf 116558702215196) (lf 10805780625) (lf 10805780625)) (node (lf 120410819158163) (lf 1004411578487455764) (lf 120410819158163) (lf 120410819158163)) (node (lf 8855513644349823500462) (lf 108861583835156) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476885643) (lf 774708756306296856) (lf 11476885643) (lf 11476885643)) (node (lf 8633913991695749628042) (lf 837764096744439852) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48934106603545) (lf 1062972119015325738) (lf 48934106603545) (lf 48934106603545)) (node (lf 13872528070710259515480) (lf 111062083518506) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 10182981044251920580612) (lf 1597560) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12282306713) (lf 131954281152576) (lf 12282306713) (lf 12282306713)) (node (lf 141302345441441) (lf 1004421477313478724) (lf 141302345441441) (lf 141302345441441)) (node (lf 8658067553) (lf 129757942218856) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550643867) (lf 6862963498122637312024) (lf 12550643867) (lf 12550643867)) (node (lf 12027736550504854511682) (lf 1564767) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860044900) (lf 81372987424776) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3424553))) (node (node (node (lf 4630618117) (lf 3211625) (lf 4630618117) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 8265123215508996046876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 64327135158341) (lf 122606955348004) (lf 64327135158341) (lf 64327135158341)) (node (lf 140753663525096) (lf 11140382756) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5301739535) (lf 1008895937198424092) (lf 5301739535) (lf 5301739535)) (node (lf 15839109290) (lf 138550008840236) (lf 15839109290) (lf 15839109290)) (node (lf 1008925627905638552) (lf 655423) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 16846119099) (lf 127555295051826) (lf 16846119099) (lf 16846119099))) (node (node (lf 14295408773) (lf 6346382602065745772560) (lf 14295408773) (lf 14295408773)) (node (lf 1126004372998078618) (lf 117661971955796) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876163) (lf 1062972120894373958) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 1044953867785797692) (lf 3187075) (lf 3187075))) (node (node (lf 51131384569869) (lf 116558433779736) (lf 51131384569869) (lf 51131384569869)) (node (lf 12175256455500754599946) (lf 882780300131205128) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449960523) (lf 107761266884616) (lf 7449960523) (lf 7449960523)) (lf 3326269))) (node (node (node (lf 11208302727) (lf 3178869) (lf 11208302727) (lf 11208302727)) (node (lf 6715398561535624495238) (lf 102265856147496) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 134704470319301) (lf 118753631862820) (lf 134704470319301) (lf 134704470319301)) (node (lf 2007157) (lf 16375513124) (lf 2007157) (lf 2007157))) (node (node (lf 18143082815497) (lf 1080958479508570156) (lf 18143082815497) (lf 18143082815497)) (node (lf 8781505959233624260750) (lf 7822284274044454305838) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1126021967331868826) (lf 15571083368) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 140754468946164) (lf 13154091076) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14429905047) (lf 9297933711458680799248) (lf 14429905047) (lf 14429905047)) (node (lf 516151) (lf 15033368672) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 118753631862864) (lf 7852630117) (lf 7852630117)) (node (lf 3326221) (lf 972888576361168970) (lf 3326221) (lf 3326221))) (node (node (lf 778255) (lf 8043537106642709839900) (lf 778255) (lf 778255)) (node (lf 1933508) (lf 105014769303564) (lf 1933508) (lf 1933508)) (node (lf 13429734148749317144620) (lf 294924) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3211591))) (node (node (node (lf 84122371432581) (lf 3539325) (lf 84122371432581) (lf 84122371432581)) (node (lf 1400875) (lf 963862687287787560) (lf 1400875) (lf 1400875)) (node (lf 47834326425623) (lf 1004421475300212774) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 107763280150566) (lf 2023543) (lf 2023543))) (node (node (lf 5570453523) (lf 1008908582051905594) (lf 5570453523) (lf 5570453523)) (node (lf 16376021140) (lf 7600923351756606799930) (lf 16376021140) (lf 16376021140)) (node (lf 12839492374438441811996) (lf 108858027065404) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2105567) (lf 753744) (lf 2105567) (lf 2105567))) (node (node (lf 10805780629) (lf 9298113855443775946768) (lf 10805780629) (lf 10805780629)) (node (lf 1614019) (lf 981901275053113428) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 1062968266563772504) (lf 7047274535) (lf 7047274535)) (lf 3490077)) (node (node (lf 8191210140627507527822) (lf 7084387479601361141788) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 53331750412305) (lf 14966030348) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980484269) (lf 15570108428) (lf 16980484269) (lf 16980484269)) (lf 3342673)))) (node (node (node (node (lf 1335431) (lf 3293533) (lf 1335431) (lf 1335431)) (node (lf 15100813457) (lf 131951865233436) (lf 15100813457) (lf 15100813457)) (node (lf 8043744303020015894674) (lf 122605479264276) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577380161132323242088) (lf 118757188632596) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 15944059559947) (lf 963859940656201752) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926403964965) (lf 7822284272944942678060) (lf 59926403964965) (lf 59926403964965)) (node (lf 66526963769429) (lf 1564732) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056315) (lf 11409260586) (lf 2056315) (lf 2056315))) (node (node (lf 117108257235091) (lf 1080977171206242382) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953395353) (lf 8855392024062220468288) (lf 12953395353) (lf 12953395353)) (node (lf 1153045214564909216) (lf 1062957271447494724) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658034753) (lf 972885277557686332) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550627467) (lf 7895981166252251250712) (lf 12550627467) (lf 12550627467)) (node (lf 127008023109831) (lf 127556167467103) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860028456) (lf 8707529810309797806088) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3457327))) (node (node (node (lf 10000343173) (lf 3195245) (lf 10000343173) (lf 10000343173)) (node (lf 30239724216359) (lf 1134992876326813724) (lf 30239724216359) (lf 30239724216359)) (node (lf 64327672078421) (lf 122607492284452) (lf 64327672078421) (lf 64327672078421)) (node (lf 7852679219) (lf 1062942977795899428) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301985295) (lf 819747502097350696) (lf 5301985295) (lf 5301985295)) (node (lf 61026049810471) (lf 9298113870836938735660) (lf 61026049810471) (lf 61026049810471)) (node (lf 123159866671256) (lf 14094426194) (lf 123159866671256) (lf 123159866671256)) (node (lf 68727329366109) (lf 13556596796) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691192343) (lf 7822122127965194256400) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026781) (lf 14228062292) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892547) (lf 945866978798223434) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 134148203970620) (lf 3285391) (lf 3285391))) (node (node (lf 87971467575444) (lf 131951596797976) (lf 87971467575444) (lf 87971467575444)) (node (lf 15772278987) (lf 122604673957896) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 118756383326216) (lf 16846266603) (lf 16846266603)) (lf 3440961))) (node (node (node (lf 11208417415) (lf 3342709) (lf 11208417415) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 113260972589096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311307415701) (lf 127550328922148) (lf 119311307415701) (lf 119311307415701)) (node (lf 13724936103172250681444) (lf 129749620326436) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 87970662170760) (lf 11678277678) (lf 87970662170760) (lf 87970662170760)) (node (lf 12550856883) (lf 116559910174766) (lf 12550856883) (lf 12550856883)) (node (lf 68725987057755) (lf 16375513183) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056887) (lf 13288210502) (lf 1056887) (lf 1056887))) (node (node (lf 18143619751945) (lf 113259361976336) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564855) (lf 16912449656) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 134155384815696) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 1098997064119550032) (lf 3457297) (lf 3457297))) (node (node (lf 1319055) (lf 7600833263271384809500) (lf 1319055) (lf 1319055)) (node (lf 43435743043599) (lf 1826828) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091627) (lf 11140382732) (lf 139104396091627) (lf 139104396091627)) (lf 3162443))) (node (node (node (lf 684626317392527492) (lf 3506559) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 58827831894059) (lf 9298167911833444024360) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311441748167) (lf 1062972118746890278) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 115459861659686) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 1008911880586788928) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 864793391090106426) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 778327) (lf 122610042732604) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 118761349382226) (lf 2056415) (lf 2056415))) (node (node (lf 10805780617) (lf 6346382606463792283672) (lf 10805780617) (lf 10805780617)) (node (lf 1613893) (lf 9298167936022699835476) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 134155384815708) (lf 15638257863) (lf 15638257863)) (lf 3440927)) (node (node (lf 4362346525) (lf 8264979100320919928860) (lf 4362346525) (lf 4362346525)) (node (lf 1513262256791076880) (lf 129757338238988) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7584210991) (lf 118753161871372) (lf 7584210991) (lf 7584210991)) (lf 3277139))))) (node (node (node (node (node (lf 90119) (lf 3490135) (lf 90119) (lf 90119)) (node (lf 4362346513) (lf 7600923335263932383260) (lf 4362346513) (lf 4362346513)) (node (lf 102158438020456222141603906) (lf 1004396185324437524) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194319) (lf 9932406804) (lf 16175194319) (lf 16175194319))) (node (node (lf 1138699) (lf 837759150552727568) (lf 1138699) (lf 1138699)) (node (lf 129205167038635) (lf 8855256905078282829868) (lf 129205167038635) (lf 129205167038635)) (node (lf 8191327264458147414166) (lf 891817740988891178) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577650871) (lf 134151559610406) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161436819) (lf 14362632278) (lf 14161436819) (lf 14161436819)) (node (lf 16577388711) (lf 9298167921729048674362) (lf 16577388711) (lf 16577388711)) (node (lf 1827023) (lf 891820484734795844) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 14496268376) (lf 1958111) (lf 1958111))) (node (node (lf 1269787) (lf 6346436649659320827928) (lf 1269787) (lf 1269787)) (node (lf 11953940565910645915652) (lf 9298167939321234718810) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 9126903816) (lf 16577781927) (lf 16577781927)) (lf 3195173))) (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (node (lf 352291) (lf 8043735265026314502172) (lf 352291) (lf 352291)) (node (lf 51133264076883) (lf 81370236551188) (lf 51133264076883) (lf 51133264076883)) (node (lf 132507192107241) (lf 81369229656084) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9887652990688889487364) (lf 756694358065217564) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59927477723173) (lf 9298023798844391161900) (lf 59927477723173) (lf 59927477723173)) (node (lf 12691792317210438565912) (lf 14966882372) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16980599019) (lf 93464663031850) (lf 16980599019) (lf 16980599019))) (node (node (lf 117108525703317) (lf 117658683899990) (lf 117108525703317) (lf 117108525703317)) (node (lf 32439015923739) (lf 116562057658446) (lf 32439015923739) (lf 32439015923739)) (node (lf 942183) (lf 108864469598278) (lf 942183) (lf 942183)) (node (lf 17249050849) (lf 972888576092618812) (lf 17249050849) (lf 17249050849))) (node (node (lf 15944730714125) (lf 95667712540696) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035941177349128326) (lf 74773166325768) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1080992019110461608) (lf 1062924286098178056) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3473719))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 88859811120685952352403462) (lf 7895981175048344272936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 64327672045637) (lf 122608834625572) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662515) (lf 13556596772) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222795) (lf 837764099630121004) (lf 11745222795) (lf 11745222795)) (node (lf 96218744414351) (lf 8855419034664868462636) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357961242) (lf 14496292952) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419772) (lf 15570108476) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10268893331) (lf 6715389541134645952528) (lf 10268893331) (lf 10268893331)) (node (lf 35738221912093) (lf 14362280022) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990819) (lf 122609103241290) (lf 1990819) (lf 1990819)) (node (lf 3260681) (lf 972885277826285636) (lf 3260681) (lf 3260681))) (node (node (lf 270359) (lf 981868289704280088) (lf 270359) (lf 270359)) (node (lf 8634058124478159274122) (lf 122604674056200) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 74772965195784) (lf 16846250187) (lf 16846250187)) (lf 3178821))) (node (node (node (lf 22541666230281) (lf 3506553) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112224777) (lf 131952670539816) (lf 57727112224777) (lf 57727112224777)) (node (lf 1098997070630109332) (lf 14966636582) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 139104664576213) (lf 129749620490276) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10738606216) (lf 981884785264377910) (lf 10738606216) (lf 10738606216)) (node (lf 133603213631667) (lf 113261912113206) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725987057749) (lf 1004413779524010034) (lf 68725987057749) (lf 68725987057749)) (node (lf 974959) (lf 13556645962) (lf 974959) (lf 974959))) (node (node (lf 10330573015638421454856) (lf 9664659472) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 11806492703664705601568) (lf 8855401038958056620110) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443613413) (lf 1044950569250971730) (lf 16443613413) (lf 16443613413)) (lf 3277077)) (node (node (lf 1564827) (lf 8855211860285916020764) (lf 1564827) (lf 1564827)) (node (lf 131405532684431) (lf 122609103093772) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177957) (lf 491532) (lf 16175177957) (lf 16175177957)) (lf 3457359)))) (node (node (node (node (lf 1106053) (lf 3227993) (lf 1106053) (lf 1106053)) (node (lf 10805813393) (lf 864776898415689756) (lf 10805813393) (lf 10805813393)) (node (lf 133605092925651) (lf 1004400583371014164) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040911055) (lf 97866467393556) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033517067) (lf 1080953530431176720) (lf 5033517067) (lf 5033517067)) (node (lf 8633913991695816810658) (lf 7822257251347178405932) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1777753) (lf 1004421475568648234) (lf 1777753) (lf 1777753)) (node (lf 66528306077785) (lf 8560262118987189125158) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 46731190542357) (lf 15033983072) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499289) (lf 117660629778496) (lf 1499289) (lf 1499289)) (node (lf 106390194929471084095537184) (lf 945863680263340100) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105473) (lf 15570108508) (lf 2105473) (lf 2105473))) (node (node (lf 6107389979) (lf 8264898033328603856920) (lf 6107389979) (lf 6107389979)) (node (lf 1026937276495052932) (lf 122604673818632) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642343) (lf 74772964802568) (lf 66528037642343) (lf 66528037642343)) (lf 3326245))) (node (node (node (lf 4630585349) (lf 3162467) (lf 4630585349) (lf 4630585349)) (node (lf 1466531) (lf 9298113862040845713436) (lf 1466531) (lf 1466531)) (node (lf 51132995625029) (lf 1062972117538930708) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507124990184) (lf 972858889278717972) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1171471) (lf 864780749122306076) (lf 1171471) (lf 1171471)) (node (lf 1417386) (lf 123156845821996) (lf 1417386) (lf 1417386)) (node (lf 123709622509721) (lf 13557555274) (lf 123709622509721) (lf 123709622509721)) (node (lf 16846315707) (lf 11946033202) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537312389) (lf 6346364587667236257808) (lf 10537312389) (lf 10537312389)) (node (lf 138001260109979) (lf 131955220676686) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 122608834805830) (lf 1892581) (lf 1892581)) (node (lf 17248821441) (lf 134148203872316) (lf 17248821441) (lf 17248821441))) (node (node (lf 33537050976269) (lf 8265006119719660945432) (lf 33537050976269) (lf 33537050976269)) (node (lf 58829979639883) (lf 9127583752) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 7969741112153366380552) (lf 1925227) (lf 1925227)) (lf 3473723))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (node (lf 100617059360903) (lf 95668786282536) (lf 100617059360903) (lf 100617059360903)) (node (lf 119311307530437) (lf 14965932068) (lf 119311307530437) (lf 119311307530437)) (node (lf 16846315699) (lf 753700) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892968591) (lf 963864889196724268) (lf 13892968591) (lf 13892968591)) (node (lf 1071961176664260774) (lf 1080958476622889004) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003407855771) (lf 1826908) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224719085) (lf 13153992772) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429642899) (lf 7822194185559232315408) (lf 14429642899) (lf 14429642899)) (node (lf 11658630518499585654812) (lf 14630715482) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 7852597349) (lf 1099000918181838922) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 7969903275824812474438) (lf 3244301) (lf 3244301))) (node (node (lf 778267) (lf 7084306414808068325404) (lf 778267) (lf 778267)) (node (lf 15839346884) (lf 81370235961356) (lf 15839346884) (lf 15839346884)) (node (lf 1941613) (lf 81366276538380) (lf 1941613) (lf 1941613)) (lf 3293509))) (node (node (node (lf 84122371432583) (lf 3375485) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104447402121) (lf 954855488033030184) (lf 128104447402121) (lf 128104447402121)) (node (lf 1761367) (lf 1004413778718703654) (lf 1761367) (lf 1761367)) (node (lf 16980549845) (lf 1099005860212703268) (lf 16980549845) (lf 16980549845))) (node (node (lf 3422724115) (lf 12483584058) (lf 3422724115) (lf 3422724115)) (node (lf 2007219) (lf 12214796342) (lf 2007219) (lf 2007219)) (node (lf 12839492374438441861204) (lf 122607492628530) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105595) (lf 134153975529546) (lf 2105595) (lf 2105595))) (node (node (lf 119307280507017) (lf 8265096187314162008080) (lf 119307280507017) (lf 119307280507017)) (node (lf 581699) (lf 8265105231896812109908) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 118753631895640) (lf 7449944167) (lf 7449944167)) (lf 3490073)) (node (node (lf 1826967) (lf 7822203199355556839452) (lf 1826967) (lf 1826967)) (node (lf 1071978770998018190) (lf 118753631862796) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175177901) (lf 14093533196) (lf 16175177901) (lf 16175177901)) (lf 3244369)))) (node (node (node (node (lf 1597573) (lf 3178845) (lf 1597573) (lf 1597573)) (node (lf 12953329817) (lf 117658213859356) (lf 12953329817) (lf 12953329817)) (node (lf 133605361377491) (lf 909808494965243924) (lf 133605361377491) (lf 133605361377491)) (node (lf 1974385) (lf 111060607123476) (lf 1974385) (lf 1974385))) (node (node (lf 13624369291) (lf 10200834072) (lf 13624369291) (lf 13624369291)) (node (lf 1417261) (lf 9297996777246626889772) (lf 1417261) (lf 1417261)) (node (lf 66526963769431) (lf 1099000916034355242) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466164312) (lf 11409162282) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10182981046450943836164) (lf 16912769148) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581225) (lf 12885884992) (lf 1581225) (lf 1581225)) (node (lf 140752589668568) (lf 107758515617860) (lf 140752589668568) (lf 140752589668568)) (node (lf 8658067521) (lf 134155988795496) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698127515) (lf 7084324427007554584600) (lf 14698127515) (lf 14698127515)) (node (lf 12027664488512300269574) (lf 122608834625599) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282160193960349040680) (lf 666607515668217864) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3375405))) (node (node (node (lf 2483200005) (lf 3309929) (lf 2483200005) (lf 2483200005)) (node (lf 10773348921001831055364) (lf 981870488727535644) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 46734814781461) (lf 1564708) (lf 46734814781461) (lf 46734814781461)) (node (lf 1990771) (lf 972868784883023908) (lf 1990771) (lf 1990771))) (node (node (lf 3154239499) (lf 1080953531236483100) (lf 3154239499) (lf 3154239499)) (node (lf 1933485) (lf 8043735273822407524396) (lf 1933485) (lf 1933485)) (node (lf 1008925627905638552) (lf 1564752) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 9298289549712696230074) (lf 129754318340146) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7822122132367603810436) (lf 7084252365015470014480) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1126004372998013082) (lf 119860995244116) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876131) (lf 1099000917913403462) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 1062968266563715132) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736280084) (lf 117657945423896) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12175328513094792527882) (lf 1004410478170505224) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255266891) (lf 111059801817096) (lf 8255266891) (lf 8255266891)) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3228021) (lf 13355786375) (lf 13355786375)) (node (lf 8486322024707362447522) (lf 9297996775047603634216) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 117112149942421) (lf 122610042732580) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727597867109) (lf 5369200676) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 44531361882121) (lf 94568939716652) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 864786794020339758) (lf 1466419) (lf 1466419)) (node (lf 1126021967331803290) (lf 15839256684) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 140754468946156) (lf 127556503011396) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 7896026202252887867526) (lf 95667175669776) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516143) (lf 138553498501216) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 122610042732624) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 972892974139195472) (lf 3375377) (lf 3375377))) (node (node (lf 86441664369572614215221262) (lf 8264898035527627112476) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1695823) (lf 122606955347980) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314407980) (lf 4026826764) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3260743))) (node (node (node (lf 92918464454789) (lf 3359103) (lf 92918464454789) (lf 92918464454789)) (node (lf 32438747504683) (lf 9298122875837170237480) (lf 32438747504683) (lf 32438747504683)) (node (lf 103367511432038939215151174) (lf 122606687322150) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147495) (lf 108862791794726) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 1080966176089964602) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 7822284280641524072506) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 122608834625596) (lf 1826911) (lf 1826911)) (node (lf 2105535) (lf 15570108496) (lf 2105535) (lf 2105535))) (node (node (lf 10268876937) (lf 8265123208911926280208) (lf 10268876937) (lf 10268876937)) (node (lf 1630403) (lf 9298140914424935563348) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 1062972122102333528) (lf 6912794663) (lf 6912794663)) (lf 3522845)) (node (node (lf 1318945) (lf 102265050841116) (lf 1318945) (lf 1318945)) (node (lf 62127843434513) (lf 127550328922124) (lf 62127843434513) (lf 62127843434513)) (node (lf 9298240007368016167084) (lf 15838576652) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3162451)))) (node (node (node (node (lf 1597575) (lf 3342685) (lf 1597575) (lf 1597575)) (node (lf 15101075617) (lf 10469965852) (lf 15101075617) (lf 15101075617)) (node (lf 8929188018558074372242) (lf 945837291984273428) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13577312605488510992464) (lf 9932865556) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 15944059559941) (lf 963877532842246168) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538124898317) (lf 7896071249239915102252) (lf 33538124898317) (lf 33538124898317)) (node (lf 53332287332377) (lf 778300) (lf 53332287332377) (lf 53332287332377)) (node (lf 8389615707) (lf 127554758180906) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537312403) (lf 1135020366734786638) (lf 10537312403) (lf 10537312403)) (node (lf 105565331456152) (lf 9298113881832055013440) (lf 105565331456152) (lf 105565331456152)) (node (lf 843877) (lf 1062972120760156228) (lf 843877) (lf 843877)) (node (lf 8657969249) (lf 107758314094652) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698111115) (lf 8264916047727113371672) (lf 14698111115) (lf 14698111115)) (node (lf 118211393151111) (lf 129755190755423) (lf 118211393151111) (lf 118211393151111)) (node (lf 132506789404841) (lf 9127100424) (lf 132506789404841) (lf 132506789404841)) (lf 3162419))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (node (lf 30239724199943) (lf 6862963506918730334248) (lf 30239724199943) (lf 30239724199943)) (node (lf 51133264076821) (lf 14965768228) (lf 51133264076821) (lf 51133264076821)) (node (lf 7718199347) (lf 11945787428) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956875) (lf 864783498371137576) (lf 9731956875) (lf 9731956875)) (node (lf 61026049810447) (lf 8265105209906579554348) (lf 61026049810447) (lf 61026049810447)) (node (lf 1794139) (lf 14093639762) (lf 1794139) (lf 1794139)) (node (lf 68727329366077) (lf 655420) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838675991) (lf 8043483056850111528976) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311931) (lf 138552693194836) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892515) (lf 1004418179181199434) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 972885277557784644) (lf 3293443) (lf 3293443))) (node (node (lf 87971467575444) (lf 10201530392) (lf 87971467575444) (lf 87971467575444)) (node (lf 13893197963) (lf 1004418174752014344) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 9127559176) (lf 15906726091) (lf 15906726091)) (lf 3473729))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (node (lf 1384489) (lf 116559507521576) (lf 1384489) (lf 1384489)) (node (lf 134704738771093) (lf 129749620613156) (lf 134704738771093) (lf 134704738771093)) (node (lf 13724936103172250681428) (lf 1062957271447273508) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 87970662170760) (lf 12214255651) (lf 87970662170760) (lf 87970662170760)) (node (lf 16308953267) (lf 123156980039726) (lf 16308953267) (lf 16308953267)) (node (lf 53332555816989) (lf 16376389748) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056879) (lf 118760544075846) (lf 1056879) (lf 1056879))) (node (node (lf 48930482233365) (lf 116557896908816) (lf 48930482233365) (lf 48930482233365)) (node (lf 1564847) (lf 8265096221399022469198) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 972892974609006674) (lf 6778560549) (lf 6778560549)) (node (lf 3490065) (lf 972892974407680082) (lf 3490065) (lf 3490065))) (node (node (lf 1564833) (lf 7822194192156302082076) (lf 1564833) (lf 1564833)) (node (lf 100949364644900102929465358) (lf 6375833612) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177963) (lf 11408850956) (lf 16175177963) (lf 16175177963)) (lf 3195211))) (node (node (node (lf 756683911430455428) (lf 3539327) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102816082665643) (lf 1134999473396580392) (lf 102816082665643) (lf 102816082665643)) (node (lf 135804250415315) (lf 1099000915765919782) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880279) (lf 118758396592166) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 1135012670153392192) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 9298023806540972556346) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 778319) (lf 14966030396) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 14093615186) (lf 2056383) (lf 2056383))) (node (node (lf 119307817394313) (lf 7084252369413516525592) (lf 119307817394313) (lf 119307817394313)) (node (lf 1459221260487139394) (lf 1080980466855444564) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15638257831) (lf 1062977062656868447) (lf 15638257831) (lf 15638257831)) (lf 3473695)) (node (node (lf 6509830173) (lf 8855274910680699322396) (lf 6509830173) (lf 6509830173)) (node (lf 1513271052884099088) (lf 134155384815628) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7449960527) (lf 118753162035212) (lf 7449960527) (lf 7449960527)) (lf 3293523))))))
set_option maxRecDepth 524288 in
private def p28346 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfa628383e887df141c1f7430986ba0c2220dc37b08350ce61ad833886670d6c199433186b60cc212dc22b04b5095e115825684bb08ac12e4293845a0a4a211c37b084510761bd841c84ab08ac12a43a986ee0ea2246c5050919122e282848a8913141424442eb845e0baa14ac22d05290e9e1bb83a687470ddc1d143a586ee0e92210c37b084112162828484890f141424350738c0e3dd226cc50309b1135628184d489a7140c26944d78a06135a28cc5010a31145e28085168a37140428d43ab86ee0eaa817c37b205d405e1169016a0e308447fb4f958a0a3e522ebc22b0bad41be3048632a0db039402c8258a0d720943b6c8650ed941a608b9003a0060e123cac8650f29201e41588068f4b21943d2506784fe0cc2832c21501c9418e0ca81baa0c319841c2905f8f9e216a82ec0ef2081416e108836a842f085c1b550598ed2216a1d5c0610b120eaa82bc22f0d561a9417550558196031c012438586da0e12719c4f90e46143a716ce1f1d8a06bc6f94e2b9c5a10ac22284411c5538b67198439086a38b2719ce33089a3d02829c6a90da941461a384e92075413e1af80c30f2141360fe833d031206da825c19f017e07d2824c5610b511dde3e28776a077082c81d50478d560cca289c4f90a250e3e01f838ea08b141428084b2a08715fc2d44d9b8c0a180c2a4469189f21c6c7fe86911b1f2094431c86510c536266c48d8f036606d46c14d8f9b3606bc6c74d978afe16926c4cd971b1206c46e3504186da00e408a900307092a5654a8a0f14020cec4f4503f832606ea81ecedb1c4a10dc78249b1937e019c4b349ab93620cf44d5503b89f21c8c2878fd306cd40ae1bc85cb0a912a568158aa5067a2a5219ac35b066940e607e8420a06f40b48185033a066316a81ac5050a0212da819cc53084e315a818c05504b540be2818505083540b62c385830e190b6611482d8a0570d041a38afca0530aac6ea441f86f603f420f50278d560cd2812c37b083d1d264108748a04700f40bc8080a0430ddc2be83a69ddf3b9477783d91df53e26115857f04ad1e6e7c4879aa03f02cc162501d841e406219bc35b066d406e1ad86ab066d40660ca81c0a02f172c04c8292a02b083c07142d386be0b4a809c5510b314046167860d8c2218342a4438186da0e02807c49b09322d52806c5510709402e0a58488a01300d41c3500783b2078c0c243878aae0e1a3e7c8210f9d4016078803708723e5c7c881148ed320843b450038fa21dae3db876aa003084c37e86ef0a353ffe29c853b0d6d3dde2c48f769ffb1274287421f8e5e087c1b54ffb8bfa0d5c05982c2909721c4439884a9ff3030c0714ff78e520daa1b2c71706c93fd627c871f07f214427f9c21b06d53fc61b6855707053eae0448faa9f0b15547c24f4d86ee141c28283aa8a3b1cbc28e479f82c2111408a40e790d61e7a070c0e703ba0382730ce1302c23b4a28ec501043e147272fce5f0aba15647a64e5f9cbe15547304fef820e108a17ec35505f91d163a287c89fa30d447e84fed805e0e0a7f5c7b91fd321e43cd4fe790461dce43987728d4f1a9c35285489fcb392473d82611b71096611582589eef08ac7bb4fe38ac616927f0c6a90dad3f7e10d80e69fbb17f43114fdb8bfa08f416243ed8a0e033c1f64fd98d5a104c26a4fd7818603827eac4f904163f442888fd38f8220a641588289fa3082c1b44fcf86b61acc301870c838b140c1ad86b50e19070e0e181d9038920ee296883b0bb13f3622680ef022d3f2e2a982369f9315dc027839a9f8f025429f853d0a720a540cc80249f8b3dac7e1c06b1f831e1c3a2c86d0e893efe30486309f7b0a9c11c4fbb82b201b27dcc7250da13ede2908fb5907e1e227d9c5d30a52198a7d8c22304ce08da7d7c2671ed53eb635e85d89f5700a406b80a69f531cd43e34fa78a5a20ee41d886b105d3e96069807c8fbb088c01987dc9f4716c42ea4fa1870617647cfc7cb107f217c41f473d8e7a216433147dd855208e211ac7dd10d61e120b9c035044e0a6c2af823482d705cc0b581f49f3b156c01c844d070d3e6e31486270e193e6621c80f1022d3e5e2ae82389f2b1a1c0aa84889f27045c7c8c78b0ecf211c3b3477b83ae204c439877a9f1f06c40564f8d82ce1a64433c76f1056219a7c3c6070c611e4630482d28c6b1a64317c7a310f22182042c6a909a9020e042800f0105176e280851c8baf15fc136830500ba096a290c5db0a42175a07cc62f0de618d207bc0f901ee07d236dcf870f210fb630983ec85a30d7c16843f18a0e184c1f846d98db21bbc36d4f8b8a0e0fb23ecc8210fb13e2643c88488fa721ac3ee47358e6a1f4a7c3c86b10651f563ea87de9f0b1afc2ec4f83829607d23fec73d0ff920d62b983988e6f1cdc41a47d58e6e1f527c0c7dd10d620ea166c35f05993dfe22e8f7a9efb21ac3c84f7b86ea0e3a3aec84f0eb905460a78153004905360a8814d0049051e0a4814700490dae1ac836a9ef318c42b086329eef018412d4f758a060eec1f6486f8f5a21e4437436786a20d9a7b9c07100ee00927b8c2a31c713dbe1548df8803f08ac00f853d04b93db60ee81e503813dae111823485cf08ac29d82e704b93da676486191d8d373e7b48f6b005200b46e74f6b9ed2364c0198d829ed300ac01880371b093d9e15082a71c71) (ReplayFast.packedGroup 6 0x1e647f487bf05861b7c1b3515796aa259c1fa8b30a2ab17d415b4875840e3fec3908fe90f720da2424d137034221d419b45ad8f0621222d5c5ab0a5e16b2889c71f0412444a08ec11d025600923bfc77f01b5454e2068488a277184c89d5151859a453e0f58308a29b1a7c365514b807a01f28a4c191024206f28a1c4e7040a450a8a3c155091545160a5848aa287127c8a0c50f20221b223d5c7ab0dd944fe211846aa27b4154169513b819e0b4a89cc3ed202e41ea89bc3c3033e135a899c3bb226544d60a2867d1fd944ce37786f32263135c897c1e51f151dde3bb81b8a25b15441c1512b85020b42894c1e509ad449e2c48061075141ee067907aa24b1664891c7370f9143e61ad90f8a24300f48028024a23f1db43de8368a1571aa4855511d88c23dea845c20b2115446e05f80e290eb0a4414685cb10e944661b381b9222f1dd43e05115a1860e12889c5fb016a1d82888cef9054e3922887c7272169443630390daa2171cb47f951098322064c7b9432b83120caa883c19103260092195c3450655441609e81669fef086c7fb5103832e07023bfc75d0efd21264248620a203144c8358168a1ff1bc437c86d6a1fb09dc74850fb8cfe1c3287cc6af066a192e325870c84230844396836aa1ef180416150f584224062879c59921e31cdc3c350ef8f8220a64148512a1db015c03e50eb8e661e1411c50e986960d92288c4eb0e2a1442873c18906571a8419550e58e56146a871c5c1051d43862b58f7a9f0714147c150df8e5642d286ec71721b1436e3968632a1b30d9c36590d790b21eea86ac82f100611ea869c1972155420e8418620a1a3173c1e950cf8a2641ac0b350cd875a0f7a865c727210943262af90c780760dfc862c23721871e3c3e850c18432176a7f3c3670ede059a0e6c4eb03fe0fe40508ff51fce209c0e6875d01b542fe13f82d090eb068426b47778eee21d20c7c18f0d460caa85ec1dd03d6061285dc05504b142e62bf8258a16f04fc0b350b58426146a859c57d07d142c60cb84d6a15f079406f44c98d3e1322856c099079942ae1dd84d6a153156415487dd214f3ed42ec4fe783fe3f9a852c20d024e06f2851c20f212942861dd83eca13f060c041509d8776426e0d086b509ad1896380848a8c3f189436f861ea13307f484bc72106cd425606280e2a127030c16850918e460d9a847c1b11c413f9e7fa8fe703714236061907ca1171c8c1b38fd30a2142262b185a88c472134311505fa0be1992843c6a909ad214e3e18852a10b087428d5083a0fe144a3b7c76f0f814206802807ea0ff20a4428507d8c120b4283dc61305a1419e30082c4a09715942be85a89c5738ac81e50378ffa1f32814c69f098d407e28786cb20232164411500d84ca3942802c05100a607d27fec5610b493fb60eb88308ec3036c310876110a53f5630383ee9f9b156c8304fcb8ac2365a7dece430ab639527d6c4351c253eae30482ce9f430db47d04691893a1a427cbc35f20213e3e11590368f3f00ac3cf487f8e363ff243ec0311f1d21ee2aa8fac90f30d447ea487786b6419a439c503209521c6017900c90db0a9c814486b86ae407a1b2c35106c921961119004870f0db41c3485f86da3fb2427c2a31f5520d6396863090570dbc41a4821806e3e5a40ac2231f951f1601c8fcc8463088c118436986a20da2161c3570585144627c8510872b0dbc1ca439b86de0e6a17fc35505fd09161128244848708941214247844a091a162c35705890ede1b883b685830d5c1604237844608da119c223046508e6111823885b708a416d436386a20d8a1c1c36d07050dfe1b6837e88130dcc204439786de0e5a1ccc36f0731101e1b98406898b13ec26244c989f613221efc4ff07bd1df63e2877c8f871f143e147ab8f8a1eaa3b8c7c50ee11d863e2876083af20ac0eb477590561dd23f4c82b0fd11ede41588148ebf20ac3af476f90561dba006c7b700191ed63db87b48f1f1edc3c747558f6e1d523a5c7b70e951cfe410873e903b208440e47f390421fca3a9c8210ea51ffe41087fe909b213c42647e7909e1f9a3cec84f0f391e66427879890072194401485990e621c2409c87310251e0e43c87828e8321e43a0480190f220023d6c8790f591e8e43c87a2908f211c42c481b908e206a408c84710211ec642387b09033217c40c47ef90be1fba3f0c85f0fc11d3e42f874e901b21b440647ed90da1fb2296c86b0a591cce43587328fef21ac3fb46ed90fe1bb2418c87d0dd920be43d86ec8f0721dc376452d905e14b23c0c8310a59075e3c081d68eff1dfc0eb477d8f06075a3bcc77d03ad1d063bc81d6801b1d04006473f8e7e003239dc73b00191ce639c800c8e671ccc0064353844615547de432b86a60caa263c4fb098d11de27e847688f313f423c447b89fa11ea1dac37107690ee61b883b887670dc41d9440b86e6102a287c4f90a1d38ce1058e32a08f0d6c823438f86ea0e3a042c503010940c61159030a0171414805502b845a40aa813c35b204d40e61bd90389feb08247fa4fd18e463f4283cc21b1ff13fbe3288fee9f3b0db47ce47dd8ab21f7283bc2130bb53f261b78fc89fb3140c7ec479186be1e4283ac5651efd0b3e1af82ce85ab0d7c16a428d845a0a32148c22d05210a3e116828e89a3140c26843c786f20f1a1f5c50707d5)) (q (ReplayFast.packedGroup 6 0x196443f8d8f0d2946368c68a12a4e711541c75123a246165a857c1d9215d1ffe3b487ff022a126c2045271809e090a937c2a9104149b6294840aa4b70a9492d526b822e49a63b38750a4cf3e4c3ee52658fee1d8a931c6fb09a11e863ff87a0a3f73e9c8fd5261854a08e292fc68f094949763608a2ea4b706bc7c98238a4b30a4429c8258814f153405390f11ed5495e06b80aca4a7022c92952558ae601241cc52538b620eda928c30104b516662b98598a49f04542048159249b11bc25c524b8cda1b4a924c09701320cda923c68722fd362e019802d1b154916142819d0661490e07a82db248608e2373c03b0dcd490e0738784a48343a43a087b8a23307f488c4be181ea2f8291fc55f23e300ec11c51158abe2fe601d911497c318fc2054bd5993a30dc5f0803b0abe2f548f8423f803e08941ad835f048208fc3c087330b5e021c14a4bd5852e0a641538bd523c22fe291cc31b097948ae2af803b0705486e3e18868a41f211c42052078e3a1a5443487c306d1480e38e8368952f0d2c54b51a38a6235462a086729a7313042054d2784c208da645c04704c2468a643c27106ba0d640c1831e98cb0aa47b5487b8b6621ea60dc08b09820ee25d5c23317433ed42ea401f98ca481c5d0801f19512e8691c8c3718ca097c133923e803f48e400f9203174230dc2a98f6b0f0e1cdc65b80a78ae618642cb401f99ae2f640f892410792480c5d08c372472154c632920706ba0d7c00f822b03ce029c8dd8055007e097c12e8f6b0a721e143c687d30ea62eac04d8025190202248ef8c871a4e34e460d85b901fa0ee46a883b6990f022463292071952486c6574baba4062e841ad835f052a021c0558ccb036a3272053d203174230dc91c855306b60d7c5d68267241e3dac3c687532432029c5d5808724552eae9018ba1186e48e42a98c65240e2f546438bab1916012413380d71f8949069018ba1186e48e42a98239174230dc91c85530f1a1f3c1c18ca2a47f46ec5d6521b8b720f641db5203a40630da5d0cc65243630dc0168033174120ae1ec882aa47b15cc2cb523b87b216e43a687d3076d1f563ea83b6a4733344632835d06be09b47c4520398ca0a5c9018c8105362f627e0cfc1236148de3229024a46b158c22d8f7aa4671af47d0523186b60d7c916522fa18a0e0a916c2b7055e48ae2e08294a3df47bc7b5520386b60d741af828f24060a32914c749243d489e3d287788fcf1f9c402522581ea1cca911c86702c54886226905ca43f0124036521d8c8a03f422c9024a43709ac8dd520d86b60d741af825504ae006c90652198112029a90bc78f102948562e580990529484e0168814a42343c42cb4d598b720eda414c8290f5135461ec8d590982354260dcd590362306a907c0d7196d483629d82eaa3e7153c8f947d78ffa1f5a879c55321e62052905c55d046d476607791d8a3e718f48f9482b8e6a20aa904c73f0f19481e1ae835f240b1624030825ca40714e400c825ca403157c01d91f0a3ff445c0db51fd811647b288ad11504710e562b98394a3f718642ea51f988fa47de02b83a8a3eb022c05551f38d1e111433051f1847247be3c687cf070547b63c68753015547ae3228672a3d30d6c1ae91e7820e19441755075808241d28f2c23123c71d3c05351e186b60d7c87151df811202aa3a7c74f0f11472e02091caa3bb15947bd51db8362045a8ecc1151f2220528ebc57300920e6a8eac037022a3e4411b51d38ae6404a20fc47d083d474623e857d0751473e31f80f5081147362b5845b071d472e2b5911ca39308e433091c7908e1e2a8e2c461238701047bd51c18ad60e3a8dfc63d0cc146f62b2838ea3770d741af805504a9465624d91948f471e8c3dc51b9a37246ec59683f712c546ee1fc83f312b946e64b28b2f07ea2d4a861c03b06fe430c7b551b78a760e9c8d951b5845a08ac16751b388321232325c64f0c951b2e35086caa257009482a912aa36300dc11851af8e564212141c2d105a60a0c1258548a35b1bc424551ab843a46a639585daa34f07747c551a5841e07028d1c06d1f8208da3a2c047005e01b43a28380a343068435a84d4a2831c548a040c1817e0304012519f832606448cec07500de00928cdc21923331c9c28d51978d0a0c2233ec67d028a0bfa873c34d04ee439a8cac13f0cf211e28c9c5931e11464616b865505e9209e2c989be8dcf157c1c2461b904a209c431884d0d321b9c30d4b7d89ca138c5be518f96aa45768ae8b58a31b0fcc50e518b827a19ec17f5189893612845b75187937646168078b42a2db45b44df49eb93c62b2426f89ea93c7137427589e2a30745e453051819c9a3c2c1548df0a2ff055424650cf840a433a8bec20502cd3dbe72a8f6f1e3145ee8bc8b47094626da8bcc497093226fa8bbc6790d2945a609e9168820b06440dd4101820a04040fa5175881a12128b9c133037545c60e0901903260a4a8b7c49f167945b624e89b4a2d7004400c8080a2d31c6c10284a3219d459e1ad819503e945960ca8336a2c7259c5ac83f7166145862588f7a9ef31bbc35786b31ef215228afc127030945761f98b30a2b7184c06783eea123259c8488b58a2b30a6c61b51259c82379c14d8e90831f0cec13b818ea1230fe45aa4799a24a0e0a3cbc5c105211b7e1059090855b09dc19d82ad0f2e) (ReplayFast.packedGroup 6 0x15d42b983ae87a74a3c51180330c5a2f341e9826708ee1e343a4806b01ae356a316c5070aa64a3c51180330a0218b47b5878d0f0e1d4c39b92190b2e034c30b88308c5b098c68c8c7c880730345ba85b3009a4a3c4388a23006633542a987070dea18b4159840319824a549408ca708b2333c9198cde8807088c2a98403138e32b2201c5b30ae632ec1b985050a0618648fd8ac108062b1a5bac04d16cb4a3c6414a2385520a6c64a4871809a4a3c438829b190521c60198cd50aa6288c3e8838310e1288e66a878f19f521c602683c9194d20c68dc8d5a8ddb00d465345b599420a7c641452b81ea0b6a286c3d924a5130e2ba804704ca090a23bc5531f5d0f762a98f6a87a714142838049008e0ebe69a83ab18f906b62e08292828715d42b98c330756311a0a0c373086a21c2079c20b0e460da47e98e3281ab060c25d404d99aa14140f081e909ee141c1e990d1185230645c881bd18620dc4045854f2516304c01a8447070a1f1c3e887c91efa1f4c3a587550e6e2dd42478b7b009a0ee429585b50b6e03cc60a83ab252e30145d2804701aa0994399901300da09140a0868b0d1a1bb40b140f3986230a460984470a9e00d41c287c70fa6022c0f081e9037a123c02683b90b6e16d42958529076a0dc4282850307ba050c5a084470a9e00d41c287c7072603cc3994143986230a460984470a0610042358b3681e7050c223854f006a0e143e6881b108e2e4428284f70a0630841bd8fef181e03cc0d686790cc106b623c880910061df441781ad0a1a13c2026cb7b088e153c01a83850f9a211c3e3873506e22e4428284f70a0613042618c2106f63fbc60782290c7a46fc345868d0a5a16d41d78831100e288c23b8479009a0e62511c5010a0a141c5b284df14452dee28285070aea15cc60283ab18292dd66188c291826111c66a85010a063094236868f16f62dd2945cc3119aa14049458c250d1e4a9c9524b7b96f6137c51652a7943e137c5aa52a58a062d3a945d1f1184213040f981e10a0630749428c15252e4a2c5d252858a06141c1ec8b2aa3e31414281902f889e40ba868c3d3199e0f3486891f10ee24a542819285146e4a94260842716e94a962808d6d087a2dec2858d52946f109451b52858a0635842608b4ea3e3333c1e983cd21a24a5466a877123e21a3c6b084c103e60784281850716564a1469592971786355c945c0df01ae2582942c3d91aad47c628085031af235b42608b4b0a0a140c24b8b40a1a333546a791f10d1e43428f8cd4f252a34fc2188a3721a31dc46a14a378a0214142818b4f16aa2d1c59e917909be049c50f477188ba28da06ac035035a035405246ed8ee21bb26a3c5050a0e15d42b98c6b0756342239dc37119e603d439d4d2f8a0a141c63a83ab1a55346601e817719f309ac9434cef8a0a141c63f83ab1a6d33862828503250930fe02b9022956f05ec25d4a3782f640d2518c041096b15a47bd44058a0a141c2ba857318ee0eac69743d399aa28c49418c0d23e20f4c6b28d190aa200d420284291ae212d45e383830fa21e3c62d82671ed60a9467f44059462335460691f1146e0f4c68c80350aa24a0c6b2808b070a1f1c3fb840517c230fa202cab7250635941b88405251530fe1788cee880b10143998c3f1a5e11c40248d71096a2f1a61fc0450a0a141c1d24ab78446316a1e9c3d3187e2ada25ac5010a0a05e425a4c3f885e329a55bd28319810f4e51b928307a613046604a278b8217da1e9c50303c207a41e981c1144d0f4e1e99283036a2adc6708c3e946f4a0c69f8d471a1a154401a842f070a1f1c3fb90d119f22f8451b4cf99a8e4a0c69f842f1a9a33e42808b3899f3351c0f081e909ba137c67c81c1145d33e60f081e90bea070467c8c4b054a277a8f8c56b23852ade280850323e22dcc55b84eb0bea2dda8f8c5010a0613a42768ac50bea2e1a67dc553006608e2518ca31181933ce2608be0946f0bc46734a3188b211842128cd51462310c62d8c531896154401a838509821f1c3fb8be105e230f2518ccd5084a118422c845f19c214140f081e90a06070467d8d151a22343468c8cf3098206d451b8a3099f700cc2a983850aa61f443c791f099c300cc2a982a519e633fc67d8cf909820e143e387f717c20bc4670518996860fcc5a24b71a31214042828b7109322dea8c4c5010a0a128c8c45253809e15dc1cc4a258a06141c1ec84c114491cee3fe873a8e731ce43f09252a547081438d850f1b1e1a62950c45325014a7e31e8662a53b03a4820529b8ed60442817c41d205e004c2998f7aa533115494152978a0a141c93c473d8e7a1f323a8c0ab0ea21d9c08c4a378a02140c51a8497146d4a5622b9280a52703c40885291889e0e3a43dc2a310f54a3e281850721af02642e583c6817718ac8c640b9817202ec39946c7a1ae1b1a8b9c5050a0649fa4e3c5050a06141c1d183a50a7200641e3474584c21d124e1c1e103d2140c4e384df09b626148b989c2a1ef02f487b528da4fe11aa945c50516694a2640687c88c471c842fd820707ee0da431187bea30b140428284a323094a1e02a8080a50b03f421152818a0a140c94052838c8a40ba940c0fd083949fe1bd8feea4fb0bdc16c527b97ca0eac5e9527980ae0e9293bca2f09ba289a93ac6b503420cda86cc7170d3e436243fc4f909ce))) (q (q (ReplayFast.packedGroup 6 0xb6631e82d8817714042818b4b143213ac5a84069875607840f4858d0ae201a494c847317e23584026810b037a16340268d71036216346ab8a250176350a239c069253211cc6b280690ad647141d58471181a11cc28281e103d22fd40de8a17035e33fa239c3ab00d21634239842708e2140428281e103d2131450b81bd021611840268b6f0a162fa2262c4710a0214142818b4109be2d0a239c069253233021d8c0f11a7101a603485b4813b11c48e7406985de01a465387a90aa24104074809d072703c40778cea813b14142818645084501a6376806900aa329c3d485710756154401c83850f921cdc2828503013a19142118013199205648c2808104be474a04ec09d07560e4c2388cc0872714042828b430a0a128c5a34069994e1ea42b8855100720e143e8878f0ed6042c280850500d20e4c1d8809d08ca2cd424c8b3887630ec45e18fb118ad0ec628186450a0a108c0748161022e06cc5d9439380d215c46b88161178d02762b88cc880d3042c2b881e103de06141d58ca70f52154401c83850fa21d2c3b587c70a0214142818507136e26d44dc89b31376225c51b8ac100d203c48bc8d6080d30e4c1b784f7022202e439981ff03160ec42398b9b17863584034847507ea02743bf447389ee11cc2388b990ef61312560c5030a0a191494e8422946f042c282850309be1194088864501d2108a2c8c0371f2608da2b8c5710b22329a4e4c5530b2d029e15480a690c349dc514480197a206c462d462d900221822b8c62d0ae23302316c62d0aa21ea401c80f1070a1f443b58117199e06cc650497196c22de41fa89708ddb16343768ac68c5b18b460646ed98ee1ea43768c6b146e15441c287d10ed62b048ed8bd28ee313049368c1a8ddb1dc46398c7702160eac0f081e90b1a31c43768c6f17a606f40d880bb8e0e1bd42808507079202ec50d47718f52272463a91f118d615448f88c6b0a0a2b042808771208127262c689c9158f01345e94ac18a0a140c07880ef18e649fc6344a37807630ca4e4c10b0a0214140f081e90a0631dc5e981bd0362285c50d8a19092e4a9a3d4c425208a1ea24e1d255100f1f643c647a9884a1ea494188071afa11146b84807889610fc6bc47a98f5210fc2198d608f5335942168d708ee3056425d43ab8a0a141c65683ab18cd15c62289282880b3e445eb42f7887219820a1c5730aea15b42028d2f05ee351c5608c6d0ade2b1c0a18771181915be0c1803f19f1050e2b985750f5233bc2028d2f05ee351c4e485710ade147c293850509ee140c01581431f621e143c6878b0fee1da44238807205e2dd2403c0f10872102408a840b0cc2198c09f868d0d3e43523d4c2f71a8e15cc2ba84051a5e164622d904485ef15cc2ba89c305ee1094226843719de4a0c5ba42f7938615cc2ba84050ae2147c29385050a0e164467782f707564a5c56387a905de31a217bc9c30072147c2b98575080a164467783850f8e039c2b885270ada31b417b8831158e1ea41778ce48f5300e41c287c70fee039c69785010a0a03bc82082d902b2056c17f84b70f5211444038b7508f6102217bc2f70602339407782d88b23270c01c8591028527262828507172e0eac5c945918a3e149c2c849c38ae615d42028d2f0a3e149c6068143254218b401d8b7519de10d42c8d061070a16448624833a38e08da202ca370ae615d44198cef0d1e2e444e18c0d0286101418d812d02ee29bc1338ac6938728dc2b98575106633bc347848f0ada042c5b884058a0227244e1840496e307bc0f0818506360c3c94b903118d928de2b985750ada28dc0b08b7b158e4a5c636826b00aa494251bc5750ae620cc5c88b7119de1a3c6068a3708092dee2b98575106633bc3478b910a3e149c330885501ce15b40b08ac7252e31b4672883101de49f2419cb910ae615d428f85270ada1414281883316ea0dec7f78459250611543228b7b1a8e108c01c80e900360e148208f4d0f8e05846368bb919ca039c5e64bd7806e0452419cb910ae615d428f85270ada0bcc177814316f600dc0788833022a1d8c3b380e70f1608dc1338ac7252e31b46728bcda4fa20c2419c03702c22b1c94b8cf724b620ca5c8c5730aea2f345c88cee979b10f42024b91884a15cc2ba928316ea109c2024b758a0a141c63983ab1a512b1e282850717720eac5d44ac18a0a141c1d1487184ce484a419c5050a0e49ea418c26b2061050e2828507028518b60bd862c8ddb1304942462d88be40d22ecc03b245d116622c92808b6b0bcc606454d97ae4a3c5f3440390661cd47e443af9a9a13046b5404d809a0ebc1e486ed0a06141c2df83c7010e0f249478cd5194e44b43e887550b6a02ac65081b5199d0ebe6068403075e01349478cd50e0e1bd42808c3518b61764621929518a618b462b90330a9a318c230862b189e18642858b788a9b1534347863b10f6483c418462d99aa4a3c61a8c5b0bb21dc462145d98b660a8c044854d06da00d43168c6310e2315c9508c53085e40243e387d10f961fdc3aa883f05e202ac2ec8c3d09ca2f82438c62d18c600d42d982a301121534280850308763e841c187c70fa21fdc3aa82f1015630f427284eb17c22dcc22c8c5290631af432d462d86da111c43d8f9f2011100e1d78c6087a718ec33043af809a33544388b75080630bc1e985050a0e) (ReplayFast.packedGroup 6 0xfaa590c71b0e3a2c828e2c71d23894c160248fc5805a3f12981c20b03fe08144bf53018942126c59a52ff936a26dc24989bea5fb171414a52fb98ee45ea97cc56325894bde2b292c481bb083c06e51878b020e8a895c1db225545ee8bd918695b34adc56c49af935e07e450552eda2da461a323c64725d9243e11682b292132454487849712112c3e24b8b0e8a871584962453d8a7a150a977c7090df61c1c37992eea5eb016c1d352f38b8a0a428a3d0c3228d4bc604a81f4a5df40b412e4b45891e45145ac849716894bb695a84689a8f351c5aa52eb804204da974c1e506714b5e0ed92d6a5cf12840db52e582720c22911d2230d314b7638881f90942043c32c92dca5c70fcc4d952afa55e1232881c2e322054546116822b045e4542970c8cd11961522960c01d074d18be31780ac86cb07f41a5836524364b0296fc53b0a8218520dbc10f04060d2c27683650f7a1f043b68775036d4b7609e867b2515404e199901306694b6e0ce8290a5b313ac4ed514981c2038c65d9149037a00f406052d783d6038a957d2af0915268e23b880723ad266e20784888dbb17ac368449f8dba268c24f8aca8dbb1b744cd8ab88a87150c30a52d58df61bcc36b52d3874e491a968d06b0a1d4b3e2dd85f6a59b0654965c2dd06694b2637d86f30da906de0db8162a58f15e42d252c58af2168a563c60f158d1a6e256869aa5870b8c19a52c18e22196434a52bf8e121c1c07b8136a57b2acc4cc84a115554aee0ca9026a57312242428153074d4ade1bd837709094ad6117837b0ca21522959caaf07e62aa24cdc6dd093e266a46cc8d711b21522958c2c906114abe20784bca55b08b4115910095b3054424546dd894212744cf469b881e402a34bc69b0dba1a5a56acad515b14aae0cb81bca553179c07c5273891649cc24252a581220a4256bc1e309192b5656b865915a941b625d906d09794a860788590a53b113c246506d881a491a7a6d0bb20d921fe102887f0cb21b8c7a6528ba4461a52942c15506114a0e0339168a5030194139527d80ae0faa93dc2dd05e949de275834b207549ce0a78420a4e3070c4ed50cf827a433a937c2dd204d49b60f1830885fb04f417e526793960cf451f525b89ae13440cd902490531c6c414447b8cf211ea414c2052316128c414525780760e1224fc49f09462aea7c6c67b027a3e32928c4bd081a12ea925c1a103321082921c02d08ee01247e1486789461c6c0b388670d2948ce01d8236a45f006c03e51ef807647ba909c57724e118d631a867c957f2afc561481390261eea3bbc21d01c5071e01981c72431072e01980a9038f1d3c7b5416983161ddc8a6416582d2071c0b241b7839606da907c44d222944b61d380cb0599090e2bb804f225a090a891cff922453f9e38e8fe6a3f7017412d5123a246038a7f3c2031fcd2e4e0278b92a3e3014c24651db8632020a8ecc06104b1474e4de86db96b2128c5a944c38aea130c36d85968f471c7410187a2a38b0d9c8dbd21b0d3146ce18b85aaa2db351c8b6517f881a118a3a1c74300d545e6040916f80aa014c184515f8e3608142518512933b267c24b899c957f128c24d8abe9587268c56584991585451e0c1816d091543be10590eea1a3004486847a3a3161e8c1b35143843a176a896c7930fb23f22895c1eb01b9448e0628614a1df1c8c87786de815b19ec34c40a9815a000c054511380ae40826c7cd8f0a25440e0ca8334a203030c16650e98592185286ac08b0e75434600c807ca18b083c0dd50c380ae0e9a830c63d01de0b6a81ad123070540ce17981c2a05f045c00580aa85b303bc16c5013812a0a42804c1d906693fbe37d86f324951cee114873a8f3315443cc4bab8ab22eaa7edc63f24853f5601992669f6346d489542838c1a0a0a7d7c20522013de637d8f789733081c5cc40a78066029a7d0c03507053e4e019925a90ff1c4443f4f8f8052495a7a9c55f21853d4601b91d89e9f0fdc8894f4d8e2a450a424c6b51091362e8dd8f8e9afb110464a4be18af22f8244fc1ff113d31960198c649ae300dc11b43b188660ec26b2c22324dd353601a838496fb137c5be4d47894645ba0e6c34d039934e61ab8fda96df1a1c5b74477805a11da697c56b24e533fe01d8d8a99f319fc8d9441f88a6107a67bc1fd21d133be10991028a2307fc28848218446208263dc0c51fa91bb63768c7a997707640f280e2992f154442f4bf98abe11245fc4c958ab60e12641c3bf01920faa63bc687228d31be2bc857b0e1931a63998785046121fe24e887e85fb19ec17e4c5b969625841fa8b2a98af065c26a4c479ea63d442608f4e987b084c28c4c33841a457a614c05f0749306e0f181db03792fd620b84d497cf006c0a791b68b87170c1e34be18b7615842a44bd384e2020a5e6c581074d2f1e02d81f497673bcc5cdcdbd01ae37c25ccc3631fd621aa5cbc0ef0b212e4e2ba824297230bb40df4b7b803e09845d64b758a0e03140fa4b718406058a5b7d17f02aa1144245489f89be143a44ec89d113e1522496c1fd040e080c4964571892e15c2495c8190ff5249e493849912552b1e305854895830eec51bd1330a3607640ee84d7144b1bec7c548798e4621e2416c6470ce51ea6062877b8436038a2dac1f303c2038a2b8c71b22ed131641687c31fa111ce6a7928f192d)) (q (ReplayFast.packedGroup 6 0x26dc8b642ff97c23b0a00bd33921961c049a284190b9e038453d80170632451417f861117c2214a308d0cb0e02038453d9345002e451417f89090be216ec37d86f30daa1bec33482ef25b60ccc116860c85ff17c407084190df61bcc3838017061e362c9a283192672432c7fe85bb0b9e1bec37985f905fe3a245f086d5136e2a4433482ef25b618448c9891490a717e438092df120a2d14587820b10a64d3a933c3f31221005e99c8ff721964d1420c8ffd01c229ec18f8c7722f617c42dd8701063e1bec37986d50cd20bbc8b78081002a005c306937125b6499a53dc0571799214e8c7859310a529ce0b681f4931f29ec539849b131d4dfe72491151d9d4df614082ae9d133cd474482631cb1499e7268f091be23b0c73f82a504c6499a9bdce4d1e12098c73f5379a02e0f329a2c0e103064d129bbcbe11d514afe01e92bea6eb059c3b78362a6e716041f090c2a6e301549b053578df61c0424681e309a917662af85d8a4cf499c520505f8362045c00580a4a07b156c01c844d20bd3eb69ab8fad207937766fa82631bb93aa67548ec6a6df4dbc71284471c254dbe22584491db54da67248ef704c639ea754ce4104c639ca4d5cddb1d51160e2c18256930b26ac4c2485390a64d029a7d36926814ace16e9046a1d3160c8744fc3a5662ac26edd34f1bb60a8c71d4879953221e45574de3854a378a6e5c55300923f0a6d7c2ef061136966e58daf04c6369299cc6fb0de64ce2505ca5d14ca0fcc53349fd93fa282a99bc215225744ac0c2485390a64cda9b6d369212d4dae2238384a5c74b8c4de536990a641fa6acc08f1ab14d9e4ff8aa2951f2a744ef833d151d275626d89d4a0bf417c1c15365888e4452737c55b1cdd4106078843720814d8e18082f4a6c3160c12c535f8aea4d7613190f2a6b7114c9864fbd9f7a15742af8edaa53b098494e53599e1a113470e500d9db63b4c2228e129b5740346e08dab1b3d40369ac900d1c694d6613382611d054d5e81e8439089a3b426d5c26704c636aa9aac84726a718ec33153519b7a39fc1308e4ca69f0a7474b534d85e606129a5cebf1ed22ac2587cb0f162d3ff62bc8ffc95232d4c5488b14a693124c5a153479d3e3b1c14c8e50a63b3b5c88a8e50a60704dc17a53019b7a39341338f08a5ff12f4259814b09193fbe33692fe8da71bec37986d31fde4bfe3348d9aa5bf29a4532849714c141469878a3c920b2c4c5aa8b53120a286a17fca6914b2299c52e8a650e3a082c17f490583fa164c99948b194d2299425189888c231844970860d121a241447c905111614abe5348a5f093a299294ec0471f85106620c92d4a4930b249794fc3805a3f0c11b50a78552429a8f2c6512639420e044829b23c9397e2ac823695f3155c72f4a0b95f2282a79bce49055237b24d7c9af1e453a867288e9f053a3c525f0cbe1140a2a641a08af2935f3d9c75082991ca5260e4c189ae9e473a44764829d1c812be657c834115412f865f08347067a2a2a5f0c9db067627da549c4bd0f5f4a7425d40a79e463cac79a8f371bfa029c72c479d8f5e1e7487b49afa60626ba4ffca9313ce0cec4ff4b93a5fe4c0459e8495168d20ae10582031375106607082710831185658990831629106620c837586f20dd41e6441981c201e420c86130c22430c95682b90be2432c12f87010c1a4b5c957917b097637c47848edf04d639fc7268b9300663df43c2881488330c6c2dd85eb01c201c42fa90cb04be034c37d870106ee4b5c18692ef08324b7c30a8bcd17c24d14245917b1be23c247798e4d1cfe071c76f8033051e0a44027881524921e144158ee8a68b432c9a2441981c209c465d92d70b7617d42f583770be21e9c147860f018a1c0407090cb04be034c9a281c722f6122c24483e101361064987c913261e226220cc54908323dca0e3cdf11e12393474d8553038d4d164db84bca687137c485516da2da351c4dd53418e420da299fced323de393299ec48b22f541fe39086209f5b3eb470d461fa0fe187a841c3f316151e9e96d87a7045e2b1a3d3c2e325b50bfe1f9908285830bfc3d382c0a6771c7c8415339a0661b52548cab1143a414459d49fd952227f419d89e4a66f1c8430e533587760faa999c7210c3a214c84b4a93868e0cf45494a91868e0cf454841c78536071a96dd04725b6409a998ca1b09462602997caaf094626624c1d303040607f44c14b07960e0cfc1a589fc960f2c1c19e8a3aa64312f420884ba9b1f041c23444c78d3e062c27284c696130bac17a4a3d891e4c82500ca3d067e0d2c5004a3d947a0cf458445718e36125c6c78570a65b078c0f5809b028d4c4638487070b8a0a54988809103e9450632c849d09ce4502995c3f516154ca611682aea64f013c1224adb87ea2b6a992c13303854c8e33482f48f4f1e743d3532195b245ea8bbd21b22ed26de37d86f3261524de10181f9126d19f633e89b6a63f082c28946c590b21b1298ec10708414c6e33d91c4a3df157c8f753198cf625622a1c6270a85351e0ac916d1a8e128459c531781fa118a295c63d0a554c5608f81baa5c74b8c4dd4b91832a2e4419a5313843a4252988c09525f94c3e251890c8c2b14fc2a286148a7b1c741b3437786ee14f2591ca0b15f20d14591530d81fa04da985c66f0da94c2619f89f68a7b0de429e9307818a) (ReplayFast.packedGroup 6 0x13f423e81d507762d020eac4ff09fa2ca20dcc4070ffa1f341bf417389fa13e4220868f06fe4a24252404589fe13ec9de400199ba00046698561008a152c42f8bcb174e00ec7f840458f9a206c0228bcb178a111c06c40458f8e1cd4299854b09fe13f40178385008a1104223844d1ade358c613841f276234b2022c7cd1036336406c8ccc8003000466e400989f62cda000c1730a9613fc27e8001008a015c004837f0f8e1f3439a881b072e036469640098002015c022817309fe13f422380090f8e1cd41cb93c3188900269158c58800305cc000854b00121f1c9158ff106fe3e740138441180201f40bc8c54801305cc000854b001200f403e815902f207541bf81b90f99075622081cf888e35ba0dcc81b102213f427c84a701b235ba004c0091871036627d84f9278900260b993af273600ec91587d10f1e0d4c3e6881b108e1dac7be80650a961bac27d81cf0392075427c853501b21d6c3ab87590f2a1e947f487730ebe0b0c41085d10bb2302c226903d09de198c0dc85270c7a045c00282fd0012091c1344821a4561f443c7882118151d7e14e923e8a6b35946054173800201942a586eb03920754370903700760e149d7922b27361f1c3e887d30f1e1cd45ce85611ad234cc0b98c2d10421874428875f01b20a946814173973e14dc29a84ff09f613dc01e80fd004a021c1da8d4b012e02640498bfb192605ac0b9825f00f534ce27f84fd008a015c1cb8d32973b40dc91587c70e6a1f443c7806509fe13f49d68c2b173a011402b83971a612e762a5803b070a359c07e803d173a48ac3e6881b0f8e1f4c29b853509fe13ec27b84f9004a35ec04383b51a92025c04993cd088e13c40b58d73034a4d6a9e6d22b0f9a204427e84f90882129c0ac807b2793097c2ec53ad8dd607240ea86e110421874428875f01b20a946804385886a0e1281bd3cd18b90006069853309fe13f427c90370882113421a93ad275e0ff43f587ed0e6a1f247f88001072e31146008c51083e31529d6c0d30a9613fc27c93c9275a0e0a81bc0d30a964f2a1c2c385206e101e27d84fd0c76101a9e4c03b27924f362b08c5ea79713fc27c83fd0f960dfa9e4c03517ed24ae27d84fd0c7610c49e4892b080d4f2627d84f90d7a10c427753c7843a01f29e1c03b09f613e49e183870f9a206c69693c58d7a13ba9e1c4471a594f0627f84fb0b620eca035c06b0e961fd21cac4ff09fa0e529dfc03f04e201fa9dec08b07694eee0d884f0a77318641fd53b781fa00929dac4f909fe2cb29d9c72b0a2d4ec60248396a75f13fc27c922b275b1f2c1fe53ab884a44529cdc4ff09f24e6a9d4c5b107714a0e1fc9282a74701849d153a7a34e14629d2c2190a314e8e2c483a6a7431a0c245539f8c121e44063c0c7059d472629c85310b5119362ae91c88c931934324870ca73b19fc386864d091939a622384351cd1031e0638292a73748ac3e583faa733060c5e9486fa04215f497a80610f210cae38886a1065621bc36447cb8fde1f2a9cbc6430c821c329cac26d208545de103871d22ee0da2833c1fb069a02840dc40bd817a419a9c9c5610b454e462fd83f70c411a6633c849b0d314e3e18d85aaa71b181c5b8c72b0c65200e09f86790e3a0da43de876d1006218c5b8919508721a5223dc13f093611ea7eec71f271934e62c9871901663f743cd8d38a71b08241fc8512a71704bc0e153899e1a3c4c21d8edaa70f16fc1e353858b0a1c329c1cc6f0b454e0680381bca6df0f4425a83cca30f449c1698613230d4d6609281c2a69346d4012905500aa0b4a9a2c22b05a94ce600a801d00fd4b0610383669aa3159c6a885f6a3e33b3c77a84491c31403629d85a290a7214c9ac900c919b14fc96048cb9196233401251d98a764bd28dbc46d08ca19ac2115193a6de3b54789844d1c3d440e2248ed08c472c9c59e895f16762c3452f85930c4543a629785390bed423e187825aa0d701fc028805707dd016e1d4805b1f153ff602b807e9f433c0476b84371c413dc68db83689ecf3b5477f84371c3d399e2fa86d882d307ec1a680a102d1380e0ee81e5218a4c5409780c09bc319bc36c4ddb9ed23afa6ebc6fb0dde18c208cc59f0b421a9a089c06919a9001608c80050225362e2be85a69afb158429c85a498d3088c130804718d1273619f89cc964706c40da8e10960f423c6fa4a53939e296c1a28a5294fb2c1c5914a7985924dc24ebca7914fa13944eb49d589d2275267ccb5716260d2c50d4c65842a04948cf81ba97cf15447d04b478b8a43a257cc5cf15f124de1008936933719fc4cd4b218e322c825a2c67f17cd2c3e0178d7c958715646324abf8d5e440a34dc67f0d352a462c491d89357053c67c47ff81e21ffa484c05723e1124648489ab16aa12445a3499d825a11b2493c48d0975248e5618abf1339229638d850e802f005c96a48a18026006c040489d913a249c452489d913a228424d8922913b128c24b889c94f741ac8be40178bd6005a4dbc0570101005e00b92d49357242424e9348922b15e42b285a692132ce459e8497166924166ed89ab1c060a6c7334853a01a11042218e248f4f1e543de44199ece10646eb829d1bc110661548f70802f17d47fb801686ef005400e8080802f005c30985f10b760ddc3d380c52672432c9a282ff0832184610a80e28833)))) (q (q (q (ReplayFast.packedGroup 6 0x13e41bd8b2c878b0f04268437b81b2002400084f90eb60dec2798417121a2b1c3b9839d0dba15241e291308ee72b1c1f483ef078a07ac9d085488ebf181c13892c68eb703641dd83b501b113660f181eb144a13621f1c1e507c6136229ac487090a07ac38083ee81b30e3427e84fb168214d400480d90eb312243abc1db0a3114d600486f10a2d0d9e88b836682e71c9c28b40d9871a0024000853502e6145c28c86f10de6076c1bd84ff09f613f45a08b2b1216103c2458f8b073a03620b9c38d0012337427d85170e4e05ca29ac00903ba146206cc3bd0a91002606c84fb09f200245a5439787d20fac38081eb091900261cb800909e2036429a84fd09f211f45a14535872e00241da44f389fa13e45a144f187d20fac37d9128876b134426986fb225d0e5e27f84f9165a036606c84a5001228dc0ea80d999ba14d40008003001212ac06c8397076a13c427f84f289e33e2c1f481dd073a146c39585a2872f33740008003001212ac29a83b5258a150c30b8cb119b215541cb86bd1999036627b9199076a0774278875701b23e2a3abc4ff0dd713ec59544f389e62cc236ec6ad0d62152229ac003091e12ac10f85348b2b181c7c54535967a1ba40e486e11ee22c32203c55d08621b049a9400989fa13fc00483bb165200241dd84ff166200241dd80030002337427f85351af6101c1da8b26880f000c212840d080e359a29ac00907764ed400483bb09fe12ac59384f7000213c466e84ff09e7196459944f1a3321c9c35481df0dba4e0a004c48f09f612941c684ab095e00244dc800319ba13ec0b98b4f221e286408786e90392074c3709222801312ac00444078006337449584071afe1ff41e487cd1a362fdc2ad8d4c889b03141f743fb89f62d2a1dacd7b088e112c68d91c318550ece3c78ac2872b4b142d1857d07dd0e3627d84f9169505ce59b8b510cb22d3a06cc607258902ae00892ea808b15ec33f8548800f186400340038156000c022861919ba13fc27c80d902e610942278d63080e0ecc3fc417380060364022800107690366022861919ba000427f84f902e60e341fd87f110360364212844b1ef601046004173800233740b9842508960e3c3ac417399ba153c02286190d7a036440d881d1082216c7d9400399ba01140b98d1719ba01140b9892b1a1e0e54055861909fe13e400183fb0a761fd48fc878f176a21c46204395808a186466e84ff09f613e41fd87eb0fe21cd440d83951a5a1af42798be3036a33d2055ccdd008a05cc30c854f000213fc27c8cc70d1e0fec3f887ed0fe6204441e883701561654212843d0a4a174c35f8cf1076b0e3c5e2838d18b1091e02084571ef505ce2a781b90fda1f241234045808a0f340b9804519ba153c1da84f106fe1f1c39a8395195633745ed854f2796035c5d7854f06fe1f1c3fb8407197e2e5422644f1808a3292226c05709f613dc27e84f908fa47e493c853b07760f8c5b68b81084604042588013278d0ed6652854f09fe13e4223844d17e6309c01a83830f8e1f2439a87ed072a1d5c1fe8d2d02f200f402b8fa482e7331c0228cdd0a9e05cc65240458002337427d84f90a6a33641e486eb17de35bc6a080450fc61f7c3fe881b0fda0ed45e0838f084a13c420381b11abe115c61146eb8002337437584250ebe1fac3e98773008a2fcc225875a8ee710946a2844b2386305a3afc0010dd610941c78cdd0eae112c3ad83b50eb11d6e8e18bce8eaf2fcc1da8bc48dd7000466e8757071e1bac20387f90ff61fb43f08bdb076a01145dd46eb97b60e3c27e875b008a34f45dd83b50fd61cd48eb86eb1a451d6e1c787e30fbe206c3f683b5178a0e3c27d84f909e206c43acd1c317450ed627f84f907691d5e27d84f908ba113c3ab87fb080e2fac6b18d3d183e01140d887e3103613c23abc4fb09f220643ab8bf3179e13c40d98bde8eaf20643f084fb09f201146a293bb182d1bae23e8b348a6b336466e84fb09f20f2429a84250156202c40787d30fee20642038bdb008a351469e84f108ae06c460b45358002337427f84f90a6a10f45f98d45008a1f7c3f683fd01ae0e3c5e245358002337427f84f90156202c40787d30fde0ff45ed804501ae0e3c5dd452783c61222253c4ff09fa2da220fc5bf0a910ed606b83fc87671fb41fd43978b624f047c085d2871b186427f84f907f61fd43c78870800f13fc27c93c107f61fb43ef40018002001c2b28569072e03e430c838c872f15a466c438d89fe13ec27c8b2f16a62b045a64385803604da055c4fd09f2497a003c00119ba159462e8bf7006615a46bf82a909fe13ec27e84f9071a0e140d28d7b0d7a13cc40b881f0e6a1d543c780ab1f1e02a456180071792034c12f83971ffa34c21c2cbf709fe13ec6bd83d1070a284c1dd8a18870b06d4680400180023292001c4ff09f2186449583fb1a1e1fac3f8873510360e5406c8d07089610f4608841f1a25000666e8003000106e627f84f92771000e2a584ff09f613e412387c70fa21f2439a87d30f1e1fb41ca83fb03720eb41da83b30006021c04785291872129c1c28caa894f0a5c91f43858a960e140b98cbf198e14c423e84a521360a4c64884470bb2164c7e644a589f613f45a04247a4560dfc2238c58837332ac2a581731962331c12384a51cd206e462844a580760e1465f424789f6) (ReplayFast.packedGroup 6 0x5c31846cb8d9640447194b678d42082c5b34bf384064d02310c3f90c412fbe00b84b0898b131498f4beb81864192411c50909751b1636288228f2b17ec3ca4be3842a3fe25efd1ff25811b2634f87170d912f6e7268bcf9d360a6c6f84bcb83d21c325e4c55f24652f1619082da97831cf41bf4841a6aa21025ddc19506612ed61118033011643aa5d7c577264d2e9e6f584c11bdd2e8e377836a973f17ec99d4b9d9ebe3d1c21a8f649703181c1f443f1819e0fc25b6c20d024a06fa0c8c19126292dae7bb913a96d308349554b67867e45024ebd127227649e24eac9d513ad2d3689d8bcd05a52cc638684cb16452cbe2b382d0964719242104b1b8c6218cc585c57d209128de0dd81952459289616e8308936711f4235498f895e1472365c33f0d9524ae8a9862a8b7716ec2de870c9217128c09e917c906720cc1b5486d8be6178c2a442d18c1a15242e082d0903b11b440e846490bf16ec2e0909290b7261c5248a411396292c52684a324ed214632284209097460c4c7483d8b920cd240bc5c1102d20ce0ee82d2904315442ba9034903b191400348198de21c0431947ff885a1ffa40bc1ad051e024416948118072112483447e79df63bcc2208ece8963030c169447989624e921efc679093604fc1fb85fb016a0f7c3f384788c3b212c30e480fa0060012405c86d1ca60a946fb48039486253403389988ffb1a1c94247fb8a7614cc2d147f98fee102a3fad2290f191fce09e922705f91fc6303839f07dd1fbe13392428fdb0a9488a47e98f821fa41fb85fb016a43343df884d2722173c1e847eb8a0a43ea3f1c53b0a6616a23f0c0c320291f7e20691a08f87192c175479587ee4db23b9c0c30eed066e0cd841509a51d6e2ae92608eb300f49db475786aa04f43be472f887e10f471246eb83be07b40c246e98e2e062c27291188dcb1a0416f83088dc31abc961461f87f2187c7fa428d851a0244978416582ca080c88f46c78406200a349c0331fb518ae1e6938707a9182e2a88e6e814700cc11c874f0145169629f85370b4914f629c85310b4514d6116934489e70d7c39586090e19129e88381ba894b2c8c6e881b31bcd089e11380890e650dee282850707f507562ae883326a5074e0788439039318ec205410f9fba3f4c9a040d9832e084c0df40039b3618ca000c4ff0002000c37540099c064052000c4ff0006002410f8b0b00121294001800109fe036486f910f0c1619cc2b38b31165e0dec66c40d9801203640ea84af094a000c27f81c903a6043c50941d3800613fc59341c9800613fc4d9410f8002000c32a86e909fe07240e986e1021e2cc20eac00303a9129606c8009000613fc27e84ab16510fee2be83a287c7191422a867281b3000c27f84fb1656002428e800309fe05cc1fd84a503b208641f180d9081a2c9c5998b0b16624b9c4d944a58a3200221fdc00309fe002461e8a1281b300240b9851d0006000432a86e509fe072437084fd16362dac1a58517094e1cac06c8b6687c713543778516871b067c3ad410f821e12849454009a76a000e0049133000503661bd86c70a79002627d84f9169613ec27e8b4100061cac27d8b4d00061cbc1c680010caa1ba427d86e10012123c34a88690f862c440e486e106d10026001872f071a036400084fb16220f8c2b5856706f600243388b3686f7000432a86e903921b8430c837a87c7000c27d890b0de24adc06c86f3274e14641de81dd039e15221dac21d0a310e3627d8b4e81b313ec06c8b4f00060e3400083b501b21cbc24784fb16221ba437086550d2a21a43e181c906d10ed606c84a500060e3400086450de21d621c6c38d01b3000432280030de61bbc1dd83e907c63e2a001c4f9000603641fd400389e6036400184f907760ed42068b3889e713cc06cc0d90a2e12ac00184fb07cf2b0459b40d995821292001c0d9000600041f385348c17190c3228c568a6b109427e84f909f62e041dd83b50c8a19cc2b583cc883f07c41f743e78006000427d84f909fa2e0435484250776496c32283b487cb068435a833481b32b0406c41b98afa47da06cc4a5000706e427d84f91696000c0ee85db091e12bc0dc80d886f70da490d86928373000c0f884f700020dec9cb81e507762b048558425000219cc2b385630c5600042b185670ad613e45aa8b53037234746bf8c5f0b2617620dcc0010ac615ac30c81b91a350dee00183e707ca13c2001c37b1eea0dec001933508fa0f841da437b80060e34257848f01b313ec06c89b886f3158c33940d989f62d3c00086550dd207240e986e101b1073e307839d07dd0366945810f216a2862001c0030a2e0e32004c4251a3a35d42218429185a40e46b4400786f2159c20f40039eea000c1dd80068007000400486450e024adc305860f00061522003c0010ad6158c06c81b91a16001c68d41b983724f046a48c490c324e6a0dcc7d30f8e1f7c3f681b92456317206cc0010ace3362004c7010a6a12241f084d8800713e4560890c800300241bd85170002002406c837b0fc21bc43ab879519ba13fc0e78b268003002406c837b0fc21bc43ab87950006000466e84ff1ef6003c020851903b6122c8108773164d1d5e3ab91528fc313fc27e8b290f2b0dec56080d88ee735cc2228c2a8eb7066c01241cf839e110421e8d16839f073c689437b89fe)) (q (ReplayFast.packedGroup 6 0x8ac3fe82a103f602cc17d8727045a411c1ab854700461c8484b87b9193e3fa47fd82170e82061c0c488f30d52021436a902508a205ca10bc2a10bfa08bc115835702720c2433a8783042e075e117822d05f6411c477418f845e08ac0b182a106220b040fd80b305f608b4823835709f6062c0c785fd0e42425c3e087b903ae04e418486750f061a8c477418f86c608bc11682fb208e23dc15087b90f5a063c99488d482c70c4448881fb0582425c3de872105f607fc39381730a36123c10c88e11226058c44c43238e4e3f82188d329045e08b417d904711da222c46442c1857a0b0419e83410d310b06117822d05f6411c15e88ed057f4ca465542bd843e07fa15dc23d00ce0aec1918dac85770a84115822d047a019c6d442b1856217d417d421786521a820ffc1ff05f617d448781ff858208bc11682fb208e0a84115879b118e22a4469818903fe0afc3508e7306520af415d8325118a187446487291fee0c4410b88ba864b0a8415d82bd09f20d5c11e82f911761c8c2fc42bf89f222a40ff822f045a0bec82388c703120a841ab8cab06460c944648319112a235c38d84a30616231433d81630fe60afc417461d89f20a841ab822f04561c8c36f87c10f72075c30e87828f370b046248299053e37522fcc31711910b061609329115208b47488ddf036a3a72160c22f045a0bec82382c10bf2222447645f9845e08b417d90470c4217e46ef42c1845a0b041a08e908c433fdc17d42c18c420a843cd88b70bfa1eac19d88af06320c5c18588911172229c455823d027a19ec160479b852e08bc11682fb208e442c44388ae8c4308b417d82a10832222c45a88810c4222dc3cd85eb045a378c71e479b85f608b42f58f228c4317f438f8ffb0f361882445c3411891222614b822f045a0bec823888799563a423d5c22d1d210bee17d8c490f550bee48b87ab052e0bec117822d06920d3447f8bbb115d220e904887090cf00b463447aba6523242350c22f1d551a6699488c88b4f169c754461d8cea4b922d2c1fd21b90bee117822d05f6442c99483171112187444188db0e261a64199869d0b491a6644482fb2652220c46d87130c3a0c5c88588c70d42169615088bb047a17f41ab822b0632169446b88950b2619ec8c58c790f55187615088890bfa0c5c29b854505f6442c99485f7045e08ac116869918162eec44388e7115622f447588c509ca0d3438985d11d1a3974131861c8d3314dc2a282fb22164ca42fb8867054222242fe831726520d5c117822b0ffa0c4c44188bb11b6225446388cf0e261a8427e88d70cf220bc43185930d31220e29b854505f6442c99485f71105222629b854505f6442c99485f7045a26bc46a4887845e08ac116833306621be49364883845a26ba433c22d135e231217dc31705f5187630e914c8fd304fc38a867910ce45f436092d085f7005400e807f0a6e14fc46085a905f517e645680a1110d085e00e822b002a085c7208e7300f614d61308db289ff151c11785370a8a08ac29f87fd061e227217dc22b1b550a8646e84ff05424ab4445853507ea333444742a189fe32fc46e82a1045e08ac11692ad236a3eac16688830bf21bec44781e506720c5c443822d1112082c994888506763a5c724829d26d90a861508cbf11ba08ac11691b5059a1bcc0ee82fb06d622fa17dc2a1062e23e2150c4ff09f22374649822b045a1c8c150888d11661b7c3f491b5059a1c042fc80af22a20bec47248b3854208bc1168eaf06463a5a446cccd12210a8646e84ff054208bc115822d236a3eac16686fb25d223da29acc93045608b47d5891c85431c8c649822f0542422c36f87e911e2302c48c84df09ba22cc95d891e8543324c29a88f105424ca446342a1845a22347a782a1054e38ea446c22d053e0a9471d44ff98be2374649891b197e230c66689290bf613fc117822b045a4ab48da82cd111a222c38086fb015e07948a8833911d223d417d831711f90bee1aa822f045608b439082071d5e3a5c73d832705f30ca417c82fb1fd93336115822d1f5532fe46e822b045a3eac65f4cc78cea0c2265fc8dd19264ab465f8cc71116223c1fa891c998f14dc29f825f0456169c9b44cbf91ba4ab412f8c5f045624a444585a526d1222e62f88dd192632fc445888c997f317c46e8c9307f20fdc48d4cb19112221c19e888091170fcc4454cab995622a419e88c699570cec1a388ac994b1ff425c48ff919223fc1a188ec8a6b08bc11683310666079437d85348f2b081c3ca4c93819e184c29a4c918a8e14dc2a2853f25c1317e46e91b5045608b41668c5d83ba1bcc28d4c599b5609cc4604c579bda0a6c7244c558bf60fcc83f4c5182c23d42624c22d22491b2627286c897470cc40ec8ba30665302e0d08c0a914b0dd410a80e12236467234ac1ff09d62292004c3750011058e33d813d0eda1e94431816305fa1a540859190988b11f48934c41818a039261cc26504ce38da316c6990c5a11ea616cb57143613945a54c2b9c9a10b47254c278abe15447284c239c3a1cbc70f4c1f84c63d4260bc03f00fd2e1e9a1890c885711042158f42884f10f421d84271e89138e27184ed09d22e1a252c4a51c5930466fd8f2d0362389a605c22f045a1ad419c4877a17e079443b44c58e461312600c35103164902287c7150a1d2fee37c86d497ef) (ReplayFast.packedGroup 6 0x13428285070aee1af41fd8d348aef30ec2ae88a3084a495c3e6884706fa0a7402684730aee11ac45a84628aef1414283917307f63392239c55d253d0a7661d86ed1146109414e883b08e615742bb88b5182611ac92b91730e7a18f4607457786de228c4568637118e15dc63e8c6b00762252463c55d0446228c212873d24ae347c33188550a5a16c42d98d0d251e321239ec55d0e7911ce3768c3b053a0dbc11188a3084a31fc6188d811a4215dc57c92570f8e22d4456863708e522d62808505156d20ee37685010a0a22d441d8c30916b1bb428085050d7a30bc41dcab70dda30ec14e836f0446228c21288ad0c6e20ec57c86bd18fe34842bb92570f8e11ce29685b10b6611ca41dc8b51b010a7637a86fd0da2228c2808505053a30bc94a845d1ad635dc23888c7117d0a76451836f04461bd437e86d10a06156441d845d089e30c46028c210d7a15dc31d8b511842130460c928f053a301a41dc6f50dfa1b442808505107630c46bc9295117e35b423888c7918e13745a148c78a0a140c5a0483b86de140c35e88bf18ea30942bb92951ac218ec5a888b3251e323c14ec29d0b6620ea45fc8a30a02141428188c917062e1426f850b117e28cc46389c49193228c280850316ae2d44285849909be270451088c7824e3072462c505118a125c5a448c58a022d5a376ccdf0dea1bf43688ca1021607840f481b30d82153e0df8a2085470a9c119878b0f12211c41f86630a523e12026c6ed19aa153c45184250a0a140c61d8bdd04c601340d8859101de03c41518c9a9187250c49f84dd128122a64548a20917f12645a448a3a08a22fc664476191462d7a2fdc0b50bf617443b048c1806e4d7245fc5010a0a124245eccc118762f74260829b16ca32ca45ccceb08e2339245bc4e709b62b2245ac6c11a0915364b684e712f10ebe37e86f526150a8e93f8cc0853b0a741d7928f144631841518c34875f0ebc15488b4853b2ff45e88bed053a13042a648b59896130462948b39a8613046b046678cce1522457c01900fd22b62368ce108c5153e2a7855318c522ae10187a3263604f411d858d25023f9a454d3091409229e2ef85e70a9101ee0088019012a01ec0be8a7291470fd41fb8b78913b2a4463b48998192033408e48958ab6111c35e873d070d22462fe9332911f077428d488d8d3a0ce2409c4e510251e7613b879d21cd222e0f381df037922262b085f680bf017c5e3416989ca05a235ac1a10d6a4b2a443c20f094d221604c85cb0521220611d902d0afe044a436c0cd0049204e0c59029102633da417ca9107da4e8a3f9c057182d1fc6078840a8b3b14fc29b85a880c7018c012459b8c8a1154812451f8b3a147c2cd43758b024e12168c37505a11eb61ba8b2e8f570dd4436479b86ea44f23acc3750eb11b761ba86dc808b0dd4022438d86ea0e32253c375094d000e1ba80028eb70dd49a4411986ea04623a0c37518c91c861ba8fee8da70dd4369471786ea4cb2374c37522111b7e1ba8ac68d970dd48a446c986ea4672356c375233d1a9e1ba8fb081830dd4060428386ea0a0a08ec375023918361ba860c8d470dd47bc46a186ea448234cc3751b3519d61ba8f968c8f0dd4353414d86ea05320a3c375028d05461ba81508c430dd47b9402586ea00922a4c3750a91187665d809a8c171af429045f99226243424b89068ba72404933890c8b4f080c9ba44f989aa18aa279c6fb0c6510ae0f38bca88331c5c36542b18a660ac21b1c34b0d910d5e21e842a86530d2c374410f8416043a14cc40f05310c9e5bd8c36864b03343f8431180661d6a17dc55f0c150be63968fbe8583140427942bf800232e215ec0011aa90a861ba82b90542415215dc03120bd0ac629d8646855b00cc84142998a764b4a10bc2671b95075e2f583d482c71ab45fa414598ae3a5a09cc5570ba5005617d8145027217ac36c8537002a070c88e83d48273075c10b814505420d5c2a385370a8a14fc09c82ad26520ac414c88c911aa23142fe872102c6234c27c86df0f7246940cb88d10d461e0c33d88d882c7058c09c42b1861a4ca414c82170a6e08ac29f85a711750ab63108139828a0bec838822d0562085c350829903ae0a841ab822f045608b444288d5119202cc2fe82070e42425c7488e73193e1ee419383290e820be43c18139198e231214cc1d7042e0a8411690fc842f4ca464881d7054209dc1168217054a377a10bc22d1c7107fe0628f8a831f377c14c8dd4830f049c0e14145830e05149948c491151061e17d81ff219608bc11682fb208e05140c382bf115d061e0a28881045e08b417d9047115a0a84115830b06320c5c99c88ab11220aec4534145a6520514117822d05f6411c15e8187110a32c4624418783fe058e86582fa828b07fc10f82c1045e08b417d90472652061c0b19329031e0c4416081ff042e062c27d82a103f602cc1ab8325045e08ac0a288c50ffa233c09f830f1129051609e8145112a233c10c84af2351063e0b18311058207fc99482fb031e085c46885eb0645085e0fd82a1016608b405084190559063e17d822f045a411c0c341898432146a0c3cc49118d058e1508311058207ec05982fb03fe08bc116904706ae08ac0b187fd031e061c47b8925031213f410b83258e821ee41b14217845e08ac3fe8925027e0c3c4514187845e))) (q (q (ReplayFast.packedGroup 6 0x16ee00685ba8bab003459845b5801a2c8a146c00d051915c600687c28a9f00349ce4525801a4e0a283c00d0c91141600693968a070034840416b801a05aa280c00d18dd13de006864a88eb00348b34101801a040222cc00d0d410ffe00690f8876f003480243af801a40b21d5c00d1f350e4e0068fce81ef003407b437b801a1c320fac00d03e90db610786ca86cf07f419e8367209901ae1ec804900d60ffa14ec00d00be0e9a0f9c00d04561b3436785e1205a15220d3c0ed034e045a006c00d199d07be29283b683d3097c86441e1825a45ea0e4d1e319f5028e0d782a5014506ae575823d15bd06a601690f2834b035c10b4143805a322a089c55b244103a606b81ca8177008414940b9a4f2162a034c7d30fee1dc2026c471053a1f5c8e7400d801a013435c81e103d206f405d400d914607840f483af001a01a408581b30a9d01a6606804d914604cc034400d91460ebc0268cfd001a042c45f400d801a08ec45180b9022619c49ca4069875e02ea026c5010a0a0354006804d114601a422e80b983c207a40de86fd0dea1b5405d4069817201a4006804d0a0214140748ab7181903a6451810b08d645cc64d8cd50aa2337c451842506fe1f3442387d10ed618f43e28663034a1ae405d40b980d2003411d83ab176e01246218cd504ce00b42808505102a1e343a48fbb097501a6006804d1146141428186d104da15fc45a90430fc6159423584230036423a026c23b0e161bf437a8881022609b4844400d98760134451842500d233541bd80b901d2003422f845b08a21b446098c6b1a122edc6888159006e03c4130921f0e8e1d9c5eb400d801a3322074c143001b02e40348cd506f601342808505091e45ec2fc80e904e205dc0d491c90b564a646568cc10c2e1404282850308e22d045a184c10a160032074c48f114607bc280850503c2140c0c28c33243a11846888d0908e22d045a184df142d02e6026806919aa158c451842503de140428281e106fa157c1bf803b0f8e1f4439a874b01d202e4247917b0bf205640d4818508b216d4024921f0e8a097c63985a908e215b41cd41a991461414281850704e205dc8e485ab236e004c010801b00fe0f1c1e5888703e502e605c81438392332205cc0b902b21b4466440b981d201340348cc91146195422f845118ce228c212855f06fe1f443b587c70e6a00ec1b682230a0213dc2818fc924a61d145c78ba5177e050c0788475034a06a40d580b90ef2218c34b873c81d301a466a837b1146109463680e91a5607243688bb902b21d12074c8a3084a157c1bf87d10ed60df42808505091e45ec0ac80e902ee1d145dc40e9914610942828503236e30540748bd682872e949498bbe801b307401b836f0446140c2838d531a7631c4078928f07920f1c0278c8d1ab62414043800d0ab216cc42285d480d3013432d880105de4a64451845b006e042c03484250a02141428183930286307c6768ceb0ae222e46728b4116863f2426f929b0fb515c60f781e10a064a5c4e3818519ce13044dc4143a532228c22d8389071601a40a186550c7e4a5c4e3880f0aa6050c28085050a06141c5e188b31182057494e8b4b16562d041fa85708c7f0e4c01b855300d2098c0a1858d0446228c21287070e06162c41d8d6119da1cec40a859106e618fc00e8785034a14b405d85af0ccd20ee0a1880fa30a230239dc39303de07a40858109006e154c13182231146109428085031ac234ac40a859106e6013c3c28b870e66021c012465b9002042c026806911461094407873b08ca45cc41d8d15230a196a41dc26311461094864480f809a01a413188a3084a43242808505009a12ec0ac88a3100201a421282ef0cb5200602688a30b1a303422f806904c614042828cc922f64b7c0bb82728e7b4a9c5a7473b82862302376c039101d196e6218c1f19c516d65e18ba9177e0a762388fc8809b16d402641f38bd602ee2808503185a02ec26f84dd1441037e0bd831e809b013414e80df03e615de138817701050a7606f88a308da07240f9cc6718762ec413088a3084a3ef461d90c7194d07260c186d081bf07241e488a3053a109406f929508ba07cc6278d5317d231c469d80330116013c39d82ed19d107ce280850503e60f646a18d3f0a1611c45a141f38a02140c2838b2d1656142c45940df83920f2414e81e103d2141c0de80df1806313c62588010dd9037e0f481c903c206f41e4829d0a0e037c6188d5d1a9e1cf45ff40df8392228c0f081f30aee037c14e84250a02140c283855d1076113c36881590cb6316c60688bd10ca330241dc8a303c207cc06f81e9037a119c8b9883b1786215c5de483b83d2228c0f081bd0792109441d885717d230746388ce9036209845cb48578a02140c28391b90a1617ac616483b83d207840de85071aae30945f88d430e7b06c4376c3d914251b4628085050975196e6a98bbd183a31c4078826123a915de026857703e607840718bd28aef09c445181f30a0a0784281818308ce1f8c21180e300364efa14eccad06f601320e4c04d0a0a141c14e81c907f634da0e4c29d18761bb437a86fd0da2013445184250aba15dc39e837b182a34d494a845d0d7a34a4695863b118a196c42a88570fa61fdc41f883b1a4a13049d4800b039120ee9478c8910f62f9239ec5050a0e0fec6844577853a) (ReplayFast.packedGroup 6 0x63e892818f054a0a7c71c40a5a216413c53984f319762b2406982970b821e5c87192a5010e0cd407182ef05da083c25288d501491d3e4638e06814b39046f38ecb1c2200c445a874f01492bee72090c71d712be6170862095b70a5c8f08a329593202c7208de705523b22563ce4d0bb23b4a539c725002e18ca519cc8122b22f6201cc0391c0d14ae71f8e4b0a563952517c72517ed288e95c81eb1f15283686b83cc92b3256c4b387a312b1271e0f585d705a527168a787909373105c2e14689895a1a2447fc50511fd25d6343917a92db1cac860496b8822121a4a0c5611281255e2808fe28d671c6c3888b8a86730ce435786b2928714142838468920b15f49d0439386b60dec1c989048b9b173402247a182460092295c52b0f42473a3d7c4bd0f5e0f324a0c5bb0bed24fe8f3846a925316ec35b49278f2e1704952807a924b17c42f086848a8b151429b85f6923f141c81241bd830205ec0de491d877e3e2a279c6ef09e5246e00683a89233017412a43658cf60d9220dd25b0835245e342837a91cf00644734915801a0e92489c0411efd244624792fa921f00f4040490d88d64c8401249078b7a2416357854891cf003c47349018fd61a0c2a4454d8a9a136c26e897491ff141c23546b38d66152247ec96b07e625ba47cd15b21ad1a1634286810a9119f68c5867c859f205c16748f78b82152247ac1190dad23ce00b92ce81a3024406848f1941a0d0457d48ef841a06ea476c9b3097523ae990892691d3047c06048e780361d6a472c1e503ba06fa46ac8e111aa2812470c349068e288246ec8dd06920d1c51748dd963e0d3450448db80ae4e8c5a647cb8df64be436a43fd8a0a13dc17a43818a1610ec1fe87cb07011f2622482ba84df15842bf826f0b51147e587868f0a3e1f2246cc2e90a91235e367850491ab0d3458c45518aa240d20bfc6cd0d9e0dea0b7c16f02fe07d2469c2e10049234635e86c31d95233e028927c91931b742e34405880a46c2463ce471c9e392c08b8dd4918b3cdc77c48b99df2392477a8ded158606c4459c6d10f190e361c684d4915b451424b487b9c9237b41528ebe8e77077c39d4857a1d2168a41ac59f114d007600e894c8e971b74268474780a64b5c03e47078de21c0431846d180621da43a9902e84631e34118415781fe055a300d1ed04610bfe77a8ee70ea237b2005c00b05fe0ada238c0ef10ad0bfe138800b0bde16aa005d1bd04e2002c04193990da21d2c028887b003222cc88980530e0e11c40a282ff129911c613891bd22261d2c00c86d100a221ec029870700164e64041847908e209c48de808308f246e42f587470e960144368830f10f6163403293250c011d1e13891da85ff11e417f4471916626bc4a682ff803a125c779401d91722aa2005d11304e21d2c029870700de22b42b286d104e21d2c029806f00a2038c10d80a30eee46f400e887b0032444c383800b08e1028e2d4831f0af636ba005c36d01a6159445985ab22f60bfc1e48df10e8e3c347268ec30016157405145798dfe135a17fc5a922f615e42bd8835063e0c2416e82fe915b22b42d548bf8a16286a45ec48d0de21be438087050c62149245cc3f5155d22d62ae8d70914706c42ac81ca8da315fc13786d090c70a5c4d78863202d221e7da860a91030f644ae44cd82a2121a238c27108e105ae04b809302d511c645180830306228c8de808308f211c2150c67b054111c64518083237a04b445191130e96014c38388811c3a221c8898e151812020c00d8b43165a11c41ec8e1b1c2e1f8c0be8423099a0eda459d1c9052122b68d784ba91471d2c037911300a61c1c028856501c61ddc10d85a9097645ec2bd8e1d05da45bc18f48878a16387a383d1bd0aca1c1c2d4844f0af61232440c8811c3246f422e8ef3237a11741da91130e96014c383806f22f522068de8083025a386243dc791122a0b4a432c3b50105218e8d090d690af00c493580a8901f00cc86a45c78b8e0f1a267c4cf085518063008801101e20ec1348841928a0fd452e483b92b20fd45734269847a09a2407cadb12ad2006995895a8c0333e4532896315d62cb456f8b13047a18045cc47db92d22ccc1fa8b568ea3022c0d880310ea11f5e93480048f8b1b7426b47c38aaa1af4420860a8f5b16c41b885550c763e9c7d147a783861d8e25289da822f03c40d8803100d21d8c08b43c38786134a3a5cc17007e1d2c8de86d1010204b422a80810a7e08540b682ef0ef3038c65d810901811dc62f782b68e97305c01f808103061b448de853f025a0854071874b0181125e5598aad092e2aba3a5c467020e0bd23a3ce7f1e1a393476f8df11dd215745e7836f009e2ed23a2c4eb09ba286239ec19d0332009239dc1f101c51c362b2870b007e1bf2385c607258d1c1e9d086d08a3f1cdc28f46358a32145c0ed91ac854308f431a4129a4ea479208dc11b02520a82381c215018607d2134c2690f4e3f4237ec44d20d51bd60228ad8878b10341e246d18aca16a2365c5611b150b5615082d480bb017402c81f48d43099c864455f8abe41720d5c35f06ba06ac00f46978d561b52333c6071f160fb4952465b8cd61eb2325c09503e9192672a8f1704ce371231fc2c925f917e6380858503fe0e9a119d00d0ce5017e2ac8232801b003402f4375801a0dd203dc00d00f5)) (q (ReplayFast.packedGroup 6 0x952052c0a5027e09ac07040a5829e02f4052831b1485053e0a7813f04e203820dbc995132d053e070814f0436087410780f90bd602945d287ae829f03e42f5814f061a02f40528a4d017a0294525898709e60c2c52081b7235e29220dbc0a5017a22ec251927713960db45c88a4516ce28fa0a7d04f027e2e9407c807700e202f405280d301c6425405f87972552177c0a786f30c0a071c5af88cb168a4b820a7c0f9209e04fc07185eb017e1e5c5d284f3014a436c5b8899915662a0c55a8a99155e49dc45589db264a06da09fc0a5148602f6150814f027e097c05e857f0bae08ec00f8215215e16e205ec13f061e02f229ace410a6a39ca05ed04f027e0c640a7813f042a310405291af01790a86150830f027d0a8609f814f17d60a8412f823b003e04fc10a814f215e2462150c14f1b55096e3048582817b02f454c414f827e053c0b6830f04be46ec09f807500de096c12a8539211a2bfc381414f827e2d2409f8319027e14fc0a7859d061e0a822cec13f0306097c10a909502da24148a390490e0d0a86052858d209e0a820a7c0a5027e060c29f817704be08540379095147240840b691c90b3a1f8c03a8a81092e22b40a78c77008a0304012856315ee07d229fc13f014a14fc38086050c0e060c8a386ad2356125a356c18326f514fe35690db0a7d1ab637b86328a7f04fc0c18b71014a4dec5408497133e060c0b6807500de085429f868309121044060802503ea06743569376933f04fc10a80a503064dec24b90951032451a463ce0704c6382a09fca2f027e03823d7cab5155e4b644cf413fa35e04fc304825f26e218145de8627118d04fe07087af04be28441ea87af027e15fc12f9048827f04fc12f87af118f28441ea487f9c82445475c43779da64454726413f84be1ebc5dd862916360c2c3148bbb06ba097c82485010ac22eec12f837723921a143f18ba51422019496b8cbb0612289405182ed0d6e431409f91af20d904fe0528bbb235631dc70e846d027e21fc72c8bf91e3904fe4918983027d1fa625d84bd08a6491a3d7c0e104be2eec5b880f909e6206486d80a5177e45ac29c80d325ae32ec3f4928704a2162401e879718f6431419b88c70f5e41b41e348c784be2f845cc47e984be2dc440c90db177e2e942c58b2f26f504fe53e8a95027e265c3f48aa683933b1c6f38e411d2202240e447e98fd22a7a43fc87f2076231a5dfc25f01f213cc5b88bbb22d62ef485d908d10be0a4c65d92ca977b2e9400a80f917764dec25d87fd05be229a494c19712512eee5dd80a522162a62517c5eb145d2eee1b0825f063d2ee6450845895130d145444bb785ba4b6a54bc19d1f052a065558aaf093a2aca4d2c33d152d02f65578a8115062aa47e8823d017926564d2833f13292ec62518a9492fb047c0978024827f04fc4be4ba99b4a30e474782611cd904fe7e887bd0eda03cc3918165027e45f20dbc1b7156a459419f8a8a92fb26941a5897c9253079c21581951251278655a834b13b504fe09f81b313c10a865598a9915022a0c1508aac974b029424791ab1549173637c85cc97332a948b58f351d1237f472c8cfb00aa00cc3c692590ea648647524b2f830626dc18f8c3f097a12ec3fe847d05de11aa57bc2f5033a0baa565c1990d9102f67f580bc915b123c4564ab9884a12f2523c4bb0d0e2a4a0e4c03303911b1e5208a4b130e291c3638a44954b4cbc5594aa1807a228409b4a738476095c1d7c01f075d28e638286eb198a444c45649e39852278a504c7fd1522491a0dbcab513322a644ed81b71555278e54891970745267e54c80f3155d23a64f188b71579231e566899f15962ae497389e4913b22743fe487f95422a944cb8aa710fe2a723e4c4e11589135e57b8341141109be3a28ec4814b038451c80a522164b5c65d88c682df4a940b740a5959217ac564818f014a0a5c26b826f209e2cba26bc297031e2b242e088e91976185c0698ec709e61f2475c83c9235e3b1426b87448f9339046f3922b14e61f44739876b0eaa346470887c91d892d461ec8ebc91d31f849529014918f005446a88c7041e431423a812f11d11d1661687451442137c5a84b9794d6299427589d0971f1a14512457983ce15e25c5ce5b1b8e099c79d4b879c523ccc7988dfd1e4e045e2198116970b29ac1a48a589707159c339432f865e040c1754b7b85ea418c1754a7f89d628523bcd2d70ef129de38a901e94b726d45868ae9027a169a4c9ca7f1326296c53886c714ed2de6282867296cb153c9d08548936f00fc4db4b5fa10a12ea4b5c6830b15053e0a7896a85f70bec5e04b4b8976103c2464b49830646aa5a1cdf91caa0a6c7514b419bba3752598cde91c860a6c7494a398bd62b2226dc4db147129ce01d857504c615420a3c14d028e0c7a51ed16b14791f56297853b0ce505be148809502de45aa2dcc7031e99143625192a2811f16e404783d90faa1432508cb310015280e2e4828e93eb29cc50189f506862842150c71d05412cc6825870c965f03848e48291254a18448b54b2b97b2335c1548c369647390476382671b652c7e25d8ec295ff02541498291033218243ad4a0386760d245014a73868e0d341a08afe918f231c58c834315e5231e1a4833b1609029605280e0918315d4460429f9c82176475c40a5831e097c138826b0149) (q (ReplayFast.packedGroup 6 0xec0a3459d8b92167414949cb89d2139c51049b7962a13145a9490f832a0252450ce1908963bea040c90f2429005e00b82b71142020c00a801714a6272c4db803f01024a1c06080530eee27643bd831e93b32b2455285ab148e4dec52149cb802e0f523d8c7010f6126ce060877a932f1afc7db4995835e1b424bacec31be206bc70e49259f52494a487c3e521ad232e44289ae916710bc7b0489d88261d2a432c5530395217e8c68a1a90b70d2c57947b59c1639d421b8e7c8d8f4e243638ed3088e3c1a3d8c6fb0ca51cbe765843d1d891b96116810723ce0a1401246c7888210f476a46b59856381a265c72f1846111478943b79d023c3c1318e4e85bf14cc2fb41c993c22a620e3c2df1dad005e52985ab002d038e7a392011cd5005e00b830b0106086c83c8361038e087c7f986ef0392005414b8cbb01c602fc91683350dc20bbc17682e1018200fc25e842509964c720e4c017038e020c7f986ef20f20c2c10d8361002a0a5c65d80e3017e48b419a86e105de0bb417080c1007e07220e3c01701063fdc529854520f2086c1ac8cbb01c60edc05f87971142020422c803f038d0c0e33584fe839307242a582f51f7a214c1758321060637a47218e13047206bc45946878dbe0fba32dc60d05a5132e0e4854b05ea3ef41758321060637a47218e1319f606bc3c587b1069d0c0e90083831baa381c3e881af0f6a0d3a0e4c1c91bd200c470941c9a402051a0bfce4924023b3a0b7cdf51ca20a947634147806a3752054c4cb0799005e18f817f002e45ac04185f3002a32ec96b86e5015248b430684b081530b7419a86f91449005e0bf831f010602a4529916b028e005c2588797256605bc81182f305da45bc0dbc6f117f505be0c785ab01a607240e18be0828f22848b5817f002a0c7c04180a914a605bc0a38303007a0bb406087fd0eee12ea0a3c8a122d60c7c4db803f028e03043bb8a4682df00541ae85c1144e05bc0d6856705ba06da181c17f063e063c52985ab0106034c0e490e9002a0d7496b89950dca0c0c27fc00707990c0e17a82dd17c1071e0c78303038d05fe27f85f509fe0abc054856f063e020c529916b02fe4c4c3b989970d6a18aa0bfc05520464d8c39884bb097a05fc5488b6e8a9739049008eb889ff0c7c180805506ba02a427f902326c64c8c0f944ff81520c7c02a808314a643a485d885f0bee159c8119362860f26cc25e4303838612944f389e90b26272a16fce7504c6390a0e3ced724023942054ca530b5602a20dbc2f5007a34640a381c681532194054417f8ace00541ae8a790cb62de2054c08301a605fc0db82971e1237c47618e4d19f61e343a980a9036a3c1a0e3c75b0e020c220dbc17f063e06dc17782f3055e17d48bd8567002a3e543fe889d0cb647aa0dbc31f036e00540bf85e30be61a140e3803d1195071e2f9831f0bc6294c2fa8731002a0d7417a82dd06060b7c2a489d927420dd48b6917f0d6d06de4db891082ff0c7c1ae8a5302fe071c0db82ef060e19bc33481f30ffa4dec36343078ace071c18f835d0e6235442fb93250b76216c183937a836f05fc00a831f036e249427f81c726c6070c9bd84a51395071e7268df1054a3b0a0dbc17f0106034c18f8a530e6206dc37c8701060e4dec7268df11d86071c1528817259a216a0dbc31f06ba294c2dd85f70ad206dc27fc03d05da45e20dbce4d1be23b0c76988530fd905fe18f835d09fe020c0db8925002e05fc8bd831f02aa152c0c78aa48a970c7c2a58d1926c5152e5128816836f0c7c1ae8a530e621a1c18f897522f60c7c0418c7700ae243c0aa8a5306ba1cc42dd85f70ad214cc2a590e926c6214c5128af714a2083c57d89f5036e29f257dcea915f52bde2dd837b102e1adc0c7917f093d1a1e2b385f7144e16ec0c78687124506de5d881b694a7029404148f390660c7a453c02d1a4d07ce2f881f28353099c0d4461d817e187227dc1fd09f50b4600a82d0906b080c529479b802a129a3a0c0150e811ca605288f28e33005441a41a78062069a386d1b50f350ac62a082b0850700541414675802a19d2359c7190d650f1635883c487871c34005419f833e0f0a34bc7290d2d193e00a88a6865f193c19743af84760eba27ec4fd22692a7e0fd8bde94af0dc45da44fb89f6300230dc7190c35294e2fe934e94a30294891432b868a0caa261c20d2701099613284c28da700543694a4d88a247aa525c29117b5291646484f88cb74d8c16382510cb50ba61748334947f0aa46f44a3d9c0e388c1548dd08d5b39349008ed2833306643564a39a4ea49fa517ce451c8e38d4724808f1c7101ee048807a93b311b497649cf90a60dda4e6d0c91e7d22be00888ae933f3aec5a88ebe932f45ac9164995841e32ec07090c522d62ee214cc4bb053212f24c3c507091124fe247933c8d5b005435683368207040c0fa4901972e29948458a5891b32744535834b14b122ee0a588bb2289232e0408057147922ee3828b648f5f22ec3d7467983fa4c6c8e2867914a122ee529834b067a295a3d7c9d9139a273a381cb7905e906ae0d58a648d5b0a1c46c83348b7324fc17a459d865a0bd22c1c5070e9514fe0a8848885430cf458240a58ee2029211ecae1047a2bba04ac095052909866df8e8104c2393a0a7c2570a7214ec9258294827f24041bd40bd861e) (ReplayFast.packedGroup 6 0x17d41c1c14f055d0b264d587aa829f0a5c08f854a828f09fc5fa411f84fe0b2408f82a0821f3d9c219910281ff038415785c104ea03fc087833f0e0617d40a38c270be60e0c3e38735029e0cfc381829707374c942a59201136e39442c98ae1162e21d44b3414f84ea0cfc38183271b562a4411682970e620e6c25e84b302e2060418780bd1452123448c8019029d0e6e54892010d5a39146cf8e51092201242b9846f07350cfe52c8a67128a21d45274315891e0c6c99284bb054233e44db89830fbe2f3c4ca410f8bea043c14b825f084a2bec992937f05422f948dc410fa4720a5c15780ff04e617cc12f85c1045a4cfc11d801f22da124418a814b240a28ea07fc2af050209fc1af822d052e173c2fa8731021e0cfc16480ff084a1f9c030858917f51f9e8ad91b926fd0cfe6d5913b067e2e3207fc5f3021e17d439882af04fe0d7c11682c9058e2de43f380ff09791f9e516915b23721f9c3114a2d86be461c2c48bbd15f9043e2fa8731055e0a041af85c1045a09cc124824b059217cc3d585050a0e043c3d083fc821f1cc491c8a2d06ae043a5fdc7a107fa1eaa08fc11f03851c0e7218ed704ce36d207fc30f02f6060439880ff0e052fe637282f4825f39549008eda823f047c09786a697ef0b849164bf58542152a094c12905e902f618d80bc97d72fac54849c3a24e3e5490244779c823b1c6d98ebb138611da5f8c3eb07d203349b04bed9caa47bc76d42cda0f64e8c33a91d905992f3e1fc8745179d2fae186920497d337547a98de8829b49140a64be5a13a1d145cfc85b1151273e14b916d139d2e365cf91b915ef392477b82671b7108ae1158c5895a7051c7a98af69153393c8f78ed490b7393c78782671b7d0a8645482a110b60c841a288a8936f2c545ad834b143926564db84c5132a2b4a38ac94514ce0fe453246b38d661c5438f8b8c90db03244364bdfa38e148a2b8c05907dd0ac617682b081ff03fc2b84bdda51a0bd2516c491145a45b25e9c39d12d52f465158488979f03cc4ad4bcb862612f25e3cca5063d2f06347935e821f2ce45868b3b021e257a599cf591eba111c79f44419782110258cc6470da92b8e78d8f531cad05360a683089433138450c4865836a219256bc96916b60fdc599483596322b8c5ad8835138127be56b84d291670cfc5cf433386660cc437781d90bb5109e59f8a1509ca2cda1abc42706ad0a861508b18884f109c459844713dd22ce21388b31e912f0e4da8a5f00ce257a5e0cbc1087610f47904bc19e72111c78e4bbf829612245cec6f1145128ee24586f10c490d5e5ce83571e9610a47b144419e663cf42208f1e832f065c2694a359476138451a4bbd8a0e1eaa5ddc5930c350cbe906832e870b003c1c24a39801e006c9814a298df21c0409f412982523eb24e9ca2913a50cbe12b8919065e0eba1a7c1af069d16e617a846b147216e2516d00b14571be43808705027d27ce187801693df10c47a041298252479a4e9ca2d145627cc4f7893d1a72274a5dcc3750a9117261a0834d160902ee2e4832d017615c2480c8d912012e665cc8a4289d313a44ed4bb58ab2050a006c00d03ea0a7406480248da71c94369863091eb379c75f80d71b65192e39288f4812302443254b858a423ed402f491b8752246c00c81a291ab2e1452141c991aa072209cc4470d7a04e25d8ca8317c22acc98d8a9891eb005447a47db82323ee22eac47f0ba91b161a487da8a1f1c54362850e949329242628a409517276c1a28a8a870f3b2c76486bd1d8904e609c83868d4336e47248ef70d423b3a5d0cdd101ae3862537c5d91ba926e600a89b90d3120064008b1294db1be42c541399f3e04e24c3cb5d09462d5a482c9050a9201144c3498b8ab22e8411c449b94da262c24d8a6e940315948214887825a0fea38bc6090e190fd64af8b3907ea2c9a1fdc5652385026e2ac88871ed5016e02d83fa80c7026c38b80628f8710c43e141039402040a5d2d02b07fe405a5cfc94514b229743ca8a669733251405089d0908321045324b899c9247bc7674b71825a2a025b7c5010a912dae0508a1a96cf04cc236405d8032068c02e4b658aca365a5afcdc31b3e0aa46c34827835e1bb2332c8271379197e07f82ea8a471994291865e8f4304d43d04b2589ca25da590c9b100ce128c4b14afd9f2a3ddc24284870b0e47ea4cac5fd26751ece06192a489cf1b7c1f4434f932a1ecc1a74369a6820da45908b8889b7138c27384da8207040c57e834516490b7e2a082de867f29ac52c833f14a92d4682b86d481c71d140714b49961a2cfc1a58a14957b182400a85df0c9e1a14128858a941f06c436846718cd619c4306498d894226324ffd1e505e90fce1f98b9e91831a3c46049df84c63cea46ec8dd157a2a741a589de8207280450740ff81fe040a478c9ff11e24d9a302c64f0c0a162a5a2ca431566164c5584b2f8ace16ec36685f6885f384c2178e1a95ff15d473b4afb9c823d4c75c4af78f323942514ca2b127a0fe451448cb852e232a579c9070ca52ab693c91f70c1e07fa53ececf1c923bec9078e1894a7098c74340fb81f6363a528c3eb07d2456c0ee81eb262127a64f48e128c4b18945b24a47955a266424d8ab2922f0d7448b4a259e5a38040d78e30900f201c7e449e9885a3b424f3cb6b22b52766307844c828f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc3418b830709563eb40e18b4914b50dde21388a8848312ec25c927923ee2b0429d913e81c7038c0a7c09526e60f32089d37d0f41038e2fa8095029e038c0bb816d02fa01e42f985e30c2232ec39d80c5122a430c4668bbf0a76229420881070ce6056442987e7022505fe4e68e6281c702540a7801700ee17d402b817f0ace1d1c2f1826b052e005400482af04820ed433585490b0a038c8a98bd31419038e8bd80e2848319cc3ea91eb0c8212241d4417f812a005c135814f096217d40bf846d076a273a071caad24f20eec071417f802e01dc02b82ed002a0abc004817f215a1e820bfc01519760a5c055922d07ca0cd437c86ef02fe450c8bd80e282ff02ac986853e82bf0094436891c829f057c0a78567012a05f40bb80570bea0a5c18d8319061e22bc7bb834f055e4dfc13a817f0a961ff419f922d1682418c12081af136e11e450d83f91271053e0af809502ee015c14b831b061e3ff47bb88530026009c4e08377029e04bc46091151ca215d4347823d0f310d3e2b3842523d625dc35a8fa104c61ed2089ced71c423c5c0898eb482bf025400b826b04be015c2fa8297061a0c5c868807d002600f40af8567055e09d40bf922d0642090421293250ffa21fc5f489b7069e06bc43a42418ce61f548f586410dc2149c1d4417f80ae275c5a6913b03d64bd42c2892b0fa9057e14b85cf1382057c2128377029e05fc4608aef15c20904569415f90a60ddc3fe916d187a26d459e8b4917da2cec56e8b0d02be1a3c44849c1969a44ec8ec89c091833b5c76d8e431182384a4e0c0ff04fe2c224d8d0c91e3526562a98f92922b2dd448a498781fe481243bc4bb24a227ba3fece07222a384a359c26d1b2d14363fe89e28667118c2868422859b2fac13940ffa0f603fa067d1870196033c1d240ff859a4e8c297912c812b038407f86b3012a0abc359821f002a03fc199848f0bea158414b85ab0b464e3c12f853b0afa15ec2a582a1050a21dc32a837905e612ac51c4877843e0a847de812f0fbe12e45a4919306420bb41f29039091a186c0a88e431da23ab40138fda8fbf10945f487df1151186e9008e6886671acc19980ff012b15842f185ab0b4614ec10982af1eda0a0c04a433381c203fc2fa86b3043e158414b85ab0b46150c12f853b0c360bbc1bc842505e621dc2a582a1136e0ccc13a89b090eb24e443a89ec90ef0a5c43b82a115f5186e07f85f50c3616aa4bbd33f0d6a47bc4f4496f9cc236d24b0c4ab227d24fe02291448d671acc8d980fe8d6703842fa80ff0d66173c49f85ab04be109414b8afb055e0c56992831512af09fc150493f81fe1acc91c85aa8d671acc2d580fe82370b4c08d90bc8d6703fc2fa86b312ae0c6c35980ff0bea0abc00a825f0ac20a5c2d1857d0af64cfc179893f22f628b40218151050a0a824abc561264a08ca359c66504be0a5c18d93250d2b45b499f46658bea186e12f89948a4b06cc0da8dd28a271b3436789568a231b3436785248a1b4c5c23640ff81fe087c07f8fdf01fe0c642fa80ff0a22416c377861b0a2646e486983170e2a19942868b9b0c3f4c9425e450d92ca25a4499896712c2164c26e850c8a27186c18b85130cc9186e992916c8a27173c18b8513264a12f45d9451392ca24cc4b389450b26457c251861a8a2317d407f8511062e1c5433285130c3e0fe48e946658d66258a30fc51307f20c2c5ad8b5915da26f450e8695027a019c53d4513927225944b4893312ce13ac2c9850d86164c6428645118b9e03fc2fa8511062e1acc185896f0a2622c430f8987164213ac6df461f937a19944e084eb0c3d1ace5328b5313762d5403385931b81144e07f830b0bea173c2888317052e1acc104851312de25dc4de89890cca186c4df4977894a042c7d78b9f00ce2e5a4b7c98113a2287450f928313e1144649c896512d2258c49989670a22128c18b8bbb12891386270896e90270b8c91644e192f613844bb414f9c6a445473a40ff829e4d642fa80ff052e056418d82ef05e6152c46c82a1136e1c0c1f29201184e3944703859320822c5c5a78a1f10262d7251cc1c3094a24e45028a1f22ee285a07fc0e101fe053c10c82970bea4d6423c81890a3205ec18d8b9f2326109c8998622828f0a5c0a382ae92b30abc6d58275067d22ce4ac893282ff04bc3478e211ca2483c76b414f81c205fc45985e3029e17d407f8297055e36ac2a589ab11b122ce0bf814f0bea173c89d82af1b5609fc4594a2985da0f920bfc273029f053c07f85e302fe26ac157417f8bea05fc0a780e1055e09d414b8a28945b3ae48f78e4094530bcc4ffc54b136e26c625289ed140a21d449c417f81c2053c07f89ff02fe17d414b854b11b226dc38192011b3e39442c989b082ff03840a780ff02fe27fe10982af0457170404a417f829e2fac186825f145217d411580ff052e0abc097854b02fe10945f487df173d05fe14b854b054204bc2f984b9169228b429d8587049a05fc0f580d1091a2b0481c89fe945b1eac12e82e3147105fe0bf868722c6196456b4a29855e03840a78a2904ea0a5c19f8703025e1ab49008d9f1ca21a3c4d84a2981fe17d40a7825f0b8226544d5c213012b070480c8094932b0a5c3638be915f622a409787df836a1b04510414f855e1f7c18f824f0bea053a3f3cb3d14be164c59d47df8492) (ReplayFast.packedGroup 6 0xc7c02781c3002e17d42d5811f24f636ac3d788f51289047e02e8009009e070c2fa83c9023e0a0e1f68a9117e1093608b8ef0849321b436f8f8a80bb17d400483c9009e070c02e803f00fa233c08fc4a514420344074809481a303a475f405d8012013c0e1805d04be17d41e4856904e6150c06840e9927228741fb8a1281a3168c2be83e9052e129451080d111ea3aec75f8ebd07b224ea068c09522c6034436086571be6393c0748dbe81a33bbc50940959df61b0477a405987d20fac02c92ee80bb013c00483c90bea070c12682af04da09ac11d85e30ad20a5c18682f50592047c068838b069e119c02e846f09560e5c8dc828280bb0d3c11d801f002a12ec02e854909ce0252068c2f5094a070c14b936f001e0044009825d245a204c2c3909b0842092425c846f0506055c06881a508964972124c2c7090a2e4a08fc249023d0936136826b27460fb416641a59be63c3c7278dbf034a3b820abcf171caa3b946e281a51bf103466ca8dd11c4238540d28e06812b09340688fc702ae134c0fa8515075e0cb47ff405d8476007c29d82e505c61d2c5288b4707fa025428a805c869f1b9412692b4862b383474a8ddf1d32045c74e43099b62377c06b8e9684a71494608414d9b7e035c6f941139dfe387c21c8f12809f0c540998315025a002418a804f063e0bb400b82af0b5615a400a85c10d0a115c22e8f950246010414b83c90bea0c2408982850f420d3c129814c869f2bcc3d541138542044a184c35d105e033c2868309029a21b40ed84d9123616047c5433f828e061a190c89907dd0c56518800885a7092435340e38a9a138204ac6a704b9013e004856905da0254138907504da0fec2d18543079217d4212813308ae15f41f48187009e46e407185170a320b4c15040e38e5e3aec7398ec1009a3aaa04ac2ed0636002402080150ad212d41e485f50bc611740918457012a09ac868808100ae013c266805122f6038c28b8519245a0b4e3779008812b04cc176831b061a005414b8273047602544e182c705920a8492287a1099a09348bd8549120e145c3788652859323d445942c79b7a3c2476f8e4d17661fba027cf0d1d6639fc76f8e4d1e0e3bf46f88ee9009e10c440742839b72392476e89a31ded061e6dc8e491dba3bd47578ee71bda3bc4016804921a9051e77d8ef508623bc2089c99f08ed0406763868f1d95038e3ad87b1050502561248112801302540048271271e005a004c0950012005c18c80950012005c0c1817702b217d414b830f01c6051c3a082af02020d3c3fe854b11b2071c5a08c27104d040600b806f00ea060c0be8177206229e408084650fa9051e07180950012005c187818302fa05dc2fa88af028e159c14b834f0a96061c15782970a96178c13a8295067e418c0e3839b1691061e89d86230cd6061c4ab8674828f01541c1825481c70254004801702ee070c04a8009002e05dc0c185f5002e0a5c429854b133a2d22004c317012a051c038807700120bcc071820f0f35038e00482ef05e602540a380e30bea159c15785c1002a0a5c65d92d7058e0a145fa42c78c4204248f58645082a15244ec862a828f051c8198008828f002417985f5052e0abc13a814713fd020601e817700f9002600486f30636097c14b8081264a42d425e8694817f004c9174081802a002418b809504be17d414b82af0be6020417a8b890a962fb415082e305c20a1436f862115ae458c32c87df1691020637d831b062e097c14b82ed0a962fb4150833503b207943ef92be801300240e186650012025417a80150bc617cc18d8317061a09ac07185f5055e02fc03b84b100e24b5c04086e509761cc4515848c817f0254157866500120bd400a831b062e0c34135825f01c617d414b85cf21a202fc40987ab12d612ec25c842517ba2b0419040bfa1a217cc169915b04fe07948f382c681031ddc05f8bf70181002618d8317012a09ac12f80e30bea00f400a8081070a002418a84b9026e25ac164444d9e3e432472d43858bc600f414b85cf00fa239c02883ef070a4c9415789ab09790e161c2842506430c8443f8bed11521b0456b4321906a21fc5f6814f8d8222a2040c2ed012a09ac071814f09620abc22680810799053e04a803d0636097c07185f5052e01f402883ef267e2fb45c4916315ae1a3c32c814e858f0f3427c8a6d148904068dd8255058e0404353430790da0fba094c4250251053e76b8f531ca1038e0a780e2848310dc76740e3812a038c0c180570bea09041908307090612ac3ea9313074d120e04a8183060e120c23e801704d612c403b8057097a117c65d83cd05de0054157810902be02021bbce011cca0ab47534321812a038c0c1801704d60904258807704be0a5c183846f08fa0ddc9898777119a02fc060922d06420b847de85270c223d4c29546119f7a2fb430d85279c863ab476886931bd10dde04a8183060e11f425e846b062b060c00b8123002a0abc8568620860f12ec989927884830c1c12086550be6025402b80e3030601f401e90d1002e097c2fa8297062e48c418a84ab0faa2de41d391330386129445483771432288218ac48f14710c1e04a80e3030612f421282410976005400b826b04be17d414b85cf062e0c0c1578bd323720c54571424181c602540c1805700fa004c01e824108fa005c24785f500ca)) (q (ReplayFast.packedGroup 6 0xc5c0414763831e1d8a430cb5105e920f612f883783920a7a41ac0570101209e0b789da90430e7424547d983ca1f621aac35506a22b92409ca1d1272284c3ca8a0488eb11b412f8474901f11b48c987fd96762c34593879512bd1e8e6ea8d8704ce37d23cdc803168a370238fc7270be22c6227ad331143d13a659690f715bd128e38d84a287e74624594423d91e227f41f9823c890707242418be089471c7c567449d92c212e223ad16d1c9a214c8648ed284d309a45594385a1d2289c1c244698ad200221a0c06f014a457425192e2867b23b491c42179dee39246dc82171db90a3660d828d183611d2137cab315062a643d1899884d32a0c4558a98847b0cf411e89f90676281a11ec341068e2bd210ad08721d21f12060c6c111a23c6203ccf110d7e3c4a03aca89154d01be070817700ea01bc03c82150f3501e6070807900ca085427a826f0dee176c66280c1014a4abc00f835d06be0d640d5823d093a09a2137c7fd17c632ec05280e100f205dc4098319061e05b410a8b7503ea11a4177826f1d8e203c0c78b4488d301e4052807500ca13d406093a504d213a4234885289d33f0c274481381c201d406086c90fcf12d415b426994be2c3456e87e7167209a457446c9814a1b22407d2a5107a0a32403c559214e2b0a3fec0a5271d1de614282ae89d32abc43c84e9155517264e88a1f0b262872234c4b51ef626bc29892a4882b0d1c7e1436595562a0c54c8ab313b60d9455a44119362395a1c2c01507090d0e5be88e915890cf654d89dd067a2a32158c39b0919030606082b100de085409380750f350ac606090af214909be5f09027039108be24a8a2681f703ec2e48a21068627da07dca8b1569030620880a50d920c640708183076a02949c7830f01c205dc212815901820bbc40380e1018219bc177801500ea05b40bb82150ef2072420a826e8183005403a816d02ee060c208821505ea11a415880fb05d608bc8f480c10ffa3e0a364c009056d1ac637c86ef165d1046096841089a3468480b82930d621342208c41109eb060c0704461836213d2208c215225601d40b68461042a119c1878015101e104406086c905ea47a454b91e6901f118423382f5045f47a41174807803e30dc64c8c09183e3342117c22f24fe105610a841510e61b2228ac9eb0a291ff60ce8aca88c30bbc22a84610ffa01d400a82150ef11ff622d8461266d1fbe76c90c91ca51f660f5810910d919967268ed30cca43c45e4449b9d9e126c7794761984e390c2a98ed688071f642018bc90f0a1e1c39a87370ec23b8c7e48e828807100c72847d99d9a39d47e487d9106e48f476b47df900e2f223e5c8211c691ed601084110a7d100e72284031c691ec672890c91dad1e6676d90c91ca9100e201923c8eef12540c747618b2e48f457f475b94de37a23a3caa3150e22ac4d047418e823b5220cc9551296254420c89488e834324727472f8b762ee2375c177002d1b960c180168d6b253c49a894712aa1ad44a944238152108a35ad2dd125d1a9e1a68a768d2b159c5bc4693925a25fa24dc4431c3109366f68ee71c32093477a43838706126a344c5ef00110136739804d1d7506660108199052906960d28ef48ccb3c2473f85751391196e0a68ef48caf17bc02746519d16277c72d42c985923caa311c8150aa64842295cb6312e60fdc5bf42a38d7e0a8a1f8c7130a5501661f880588c371c9c36a4611802a196a300c55d114d17ee3078bd28b8b2b6c59542cb8b8a0b2a2e6c30d13e5161e11688f68b07231445c45818de21a2217dc65505f5028e2b180a28af31c042e64555915a2a922a6d1e1124d152e37987ca85471554151452b87ee17ea27ec35509f9149e47089e089b7218426d8a348a2b2b3456284e513c905fe599817e89c325c427088fc89b3022c26c44cb85ea010c46942a59d7e37b40da8ef4826304c426582a502dd143619d89fa89f34b2496744e187f21d82152c2671b0e0a946d944d980661802269ce49099b176476744cb8262176475c82a51bd104c67208e431caa393c71f86c1088e18f417d412182620484012449984a6289224ac5c125b6438a249c10516f502ee05d837a8907411c2e092da88ef1c9c82942cb85964a921fed03f146d0e6e3788a2a872f41642914385920e0cda1c1c38314ea12544c8438389262632164c2c91c5d0cbe1f48c5d07d50bfe009804116110b267ab80f11cc637fc4ca8f5a83e307c43848f8a823f14ec2bc8582817b233c03e405d9436285c24c8980809f002402e80bd030605f428c82c9079205640278297023e46e44678c168293015460b40d19bce384475e8ec5022e3b0205ec009009e15a402e82c90bea05242d58181061e034417f9161001e02f44ac42ff85ea16ac398832f12b10346027805d059217d4252830f0386279c13f82a101a109fe13f82ae82930174187804f0012178c2fa83c9002a15a437593a50e620bfc1c58467055e0bd437291e70ca24ad40838149065a426c1ba862508450bfe02e8009274a0c3c02781c3059215a417f8fcb258e046c25289d3069f132c6118f0d08963c1a17fc05d00124e94187804f038617d41e482c902b24dbc0078011094a0bfc91689d3017a426c2658dab13aa3c1a17fc29713ce46e408f42c986360172163c8a11de9047e70c8efb1dea112c17f405d80ba) (ReplayFast.packedGroup 6 0x97c00a81c507924ecc8d0805b170208241458791019615c45d9806b067d0826031859f0c4e06ac3148561026a161c1368817002a1a8c27b85c1202507169d980630236097c0978ac6826b046c0318271014a04d49d9812f863645ea08dc06304e2167c0d586290c4e158405280150bde1c642ef85070a0a1fac33f89050152241c4e3887f0792405c2eb406b814a185c62d8c471c9a36f4774866500d502a65ce848480c717bc08d80a50152020c096811b014a02a404188750356177c1e180630c52189c2b080151286193c2be88bb0846119208dc0a50152020c4b688750356177c1e185eb00c618a43138561002a1f8c58d8b791176409431288af010621d434e80150b9e046c09785771c5504be555895f167e2ce450a820909d61a9a08dc6f91252083422c88ee81531f8c327857f014a018c58581ab07861be43148627015207142618695023604ba34ad2730c49130e5d984c28c4b12444b68b92826b2ecc5ed894c825f1be431386290152071434e85eb0b9e4ecc5b38745026a11b4176812e826b005419682f5026a048c1838a0c823706ac1e186f90c4e18a403187e301520714327857f0d3a17ac2e782ef0d2a4ecc9928745025e189408d89c511e5189644283cc825f2e8c0c7812e8153193c2bf80a50bbe17ac0d586290c4e1adc40b939f0152175c17984650d29175e2318357061115460c7855086132c04555895f15ba09dc1844063a766018a1e1c6290ac214042d44063814a0f0c0318bb30ac2410c261d3511289018e05283c3035618a42b080150bd6177c585806318ee24fc3128b9d0bae45b4458831f22ea098482d874480c702941e185ef161617ac313801500c5066e0c7801c80c70f242b0904325be45ec2488261071604b4248917b217a401c26187452136066c40b80628357224465b862903be176c66281ab0a16332a448c62903be176c66281ed0bde478438c8a33092e266c540487f8afa016c511890485ab0084008828b05a921e6135801690c309b45b2483d8ac6168a41cc1af13b518b621f81b30009045631d80f10ece211c9a981150cc21c4431643df8b3248f492a91d707be487a418c5cd10610c8600a803d064202fc18343c38fe60f0a40fcf9100090a6614c9300893b01bc24e47cb8c1a4bf23ccd26f063d1e566eb8fb88d8b19bc25c414f806647f40a74665806600b46c3461f95522a644a68795156117762ee81c08c271bdc37f86d48bbb42bc2d3c06f0dd2005a2d2c1c312ea276a2cbc7250ac61b342ee862711ae2dba08cc56306f604645bc4571892245ec08e90bc8adb44ec43740e9894a03a22a8c8f512991426395907689df056400b44cb80de01c400b449d802e0382241c06f002d11d66be8888880701bc19ec271002d09be72490c91d9d08ce2b1823280ff005c037807e84bb4dec99f41d784e21baa0b1c4911726123c4b6415780fa24245c984b91989053e0198f6a8263259c0508a1e825f07244ed8ab50b4a2a62040c689010204bc0ab825f002a09cc26991b906fe053c2f885e102c6092c89c85490cd20b8c0984163861a4814201888500b1053e0ab825f09a60dfc8dc82730636005416f90e902c60fb48ad8007029e0cf423a4163861a48140b18403190649220abc5eb062e0c3418d82730476055c0eb92050b12428489c864f157e1d140e4865b1165075e30385eb17020fbc1dd81a51eda1d120abc25f09a60c5c00e81d70d8a2002097c68901020974139812f221e466439385f103b20f3413781570c26092c5d2907a82af22140ab426f84e6055c4428b4704962e920abc31704be1272097c2730476097c12e8317061a0c6c00a82df21d2055c2419205130e018489c83ed0516001c09784cb029f0bb4098412f825e09bc0a78ab48907456c0b186f3216a20da0abc25d21d2097c26982732746458c56b87991aa2055c32c88a11675097618b85eb21be20f20ebc25f053d058e902857104b90206344831b21a209ac040816303ae44ec3cb840384be134c0c7837f956225341fc8aae83af097c8dc84d282c70204135831b21a21a2418b830d04be185c2f5816300ae01f401381d722761e5c1bf8b310bb21f2c728437f84be2a9413486650c3e07220ebc31b02c6015c03e80270c2e097c861856d0ec2075c72885d91dad075e2cb85511072485c721416384d6097c30b8761080611bc8bd84bb0cc90206135831b21a202fc344830d002a075c43c84830e4e0f340b1805726e602041bd86cd10c1058e0b9919903ba07642f8910f0a12058c31586870a7619a438f41638be21ae418b831b04be12fc1bf84250972058c3088797093b406c5f0829e86ff1d843d8874109de207c40d878f0f9a0dfc7218de900662052241c26b114a44ec18d90d10f2e2b0487482df017e019400a8891090610946a884b9084224240408fac8907123c18b830d0636120c59f89b515d22c34555813d0692169a241c317063612ac181849d05da04cc0c7848310fd2296874826b0636097c861889109a61d8456b91630f32354425c846f0806228432c8e550bb23b6a450cb2707ee257a3ccc25f002a109418187990e821b0414f426984d22662448c31704be30f441b48798636005443c81730be217841cd84b90cde06da43cc689062e1bc485a883c83af1a2418b825f03ae437c41b48758026006c03f48738632))) (q (q (ReplayFast.packedGroup 6 0x4b5c1a18bcd09620e9c29c810907260a44052818f1f850e4e052861506da217c0848415014a01bc15e81090722005c1b6807125ae0d0c1d38bcd04d612c48c7861525c6217c201839321d22b246ed8aa511562a1a1c9c1091bc20f2430e849505da12921c8c2bd0d060294861801506da217c252845d08ae4b5c24343439526122a084c06f002e1b2403b87e7057a01bc00b80770b9a1b2400a8071014a0abc18b91550e620424697819f88ae2fe2084c38900de005c03892d706561174084853b0a82430c158410980de005c8aa826b25ae32ec39d81090c42067c3bc82b705121adc1cd872f05610426010810905c248b43e584b0865712242438585074d0c765758aed18aa2b9a15ec06f014a4b8c15c8615063a01bc15c80a525c6185410183f300ca0af218ec76d0f7a0c565f98fd116a50ae60378243862e005a0a8c0a522b60fcc03780170fc2005415c807704be09ac25891010e0205440108281051626cc5f08e7304863aea0a8c06f002e01dc3108ad902a223aa15ed00f216d0ab66e080d71ded097610684a6846b00b401b8d9880bb126402e40af825e183c1f4857d0b1209cc05740ed81da1c6c38e8b1281db2d543918b16815f04bc30783e90afa16246d5812f0c1e3e2c0ee81eb030a0fa41ce80af0a32212a057c12f0c1e3e2c0ee81eb030a02bc1f4839d0afa16241c882bd1e1238747748cc31c9a39fc6de803706e2088c023898914c229a40ae815b08f620243be808d01da220a0fbcb37167e2c3427d8a14825f183c1f4839d0afa16240ff83ed07ae0ab418a81f701aa097412f812f17b637c47848ee91c9a3a6c0198d59046a0f7212ec0d50fe60c745ed825c863b063c24b43158c1e0fa40ff83a1056e17bc004803f182e0c6c03e42ad8a5e183c0ff83e907420f34134c38f007e11e403e41f78c1e14e444292a51f1507c689d858922b507be045802901ae07bc3a141cb807e01fa0e0c1b50b91064e06b8fc4827f0294022813f010105362ba8622827f1bdc3848632826b2f6c9a3868f168504860e18762823f0cac0e540fb862e088204bd0c91c91011602d85610c4e18a4052801503ee01140088019004217ac38c815f2042025c83a84b50792113c07d8015023e09343a2814d1dd6220477040fb803200440c984a7183642940ef854f0975025e02d80450032029400a80210022189c0af90210e3217ac2f781f70c52097c09a85070a0a067c5068121027e1be497f88ff079a05ec04b84bb0a9e076c0e0818f003a03ec571413f84be07dc02281350bbe167c2b086270c52016c00a8917027e0eac25d84b302f6160209ac01500420064008862702be17ac2f786ff1946478489b8a33014a007477a8c4d08c64322090c4251f5a05ec25e404583ee167c2b086270c52016c00a85df0e32048425e84b30296011409a800f064a3dec1e6862b11920c72090c7190bde07dc2cf81210bbe1584313862900b60054134812d03e20f3425d9387008a0e62134c66b0c4e18a447f846b06ba478420785b883e3005409682690f4104862b0859f0792029400a805b089e1d2c1c59075084a177c2f781f70c4e18a418d84bb008a14dc0a8839321da0484149832503ee097c05282ad03e2316c00e874f062a0a6c5d342ad8cb61d3c18a82ad1be509a619284ba826b17bc090c1f700b648e409a80150b3e15842a486270c520484134840f05620e9c1a1888b11fd0d0e1c583c9234e129a134c135002a04842cf85610a9207dc313862900b612ec10690a5094e079c1c588fe83e305141344135802a167c2b0854903ee189c314805b026a1b740f884b3008a0c7620b842b09a907c62b08629002a189c2cf86dd0a9207dc02d84131fb20e641c681e707360e2c55b88fe826b00542cf85610a920c74335831d0b3e07dc2b08629014a00542a4862700b60d0c83a844f07160f2409a8293031e276c24c801d03e23e2c27b87d8868700542a4862b068612ec20787a108d50d0e08e84ad11fe0ea420f431d802a167c2b081f700b6189c31484b3008a0e4c14985eb03ee016c25e831d091e173c052818f13b60d0c20c865b02f21d8a0a6c3cd001605320fbc6290a3615c402d81d903ee087c86f85610c4e16342f787190d020ffc9ca85248ae31584314851b002a0c3402d86270b3e0e4c0fb821f21be16349ca85ef0a4b123c40b818f17610e6636e842b1fb109a6186831b062e3bd402d90750662123c13443318a4a49c20f7c7d30e6a01241ec81ef073103ee07d82ed066114de0a882b0870f13ac592422984524892060c5eb0db101e61c380c100f1144612f86eb064d130e1ad8359193a184c3d7448da3de30da232ce4f1be60aa4788436582f2117401e8aa1096a48e418b85cd21960adc564836488b3116422e838f0a6e169c8d24463916e1f24566445982f202fc01e807d00a6117409b808321da0e3c2999239097233bc81c848d02f202fc041845d007a04dc91c86f12169112607784238366204219fc5670b2e144217bc56110ad0b2e97c85630c8a1a6213dc7090de61c04313894084131cac83741c5838a11242218f06838b387421d8e1e819f033c8ad41ab87d20b2c1f54135802a1cf41ff411b84f614b2065c35708c6257a035c63b05ed018e38e8f7080b717bc31386290356018c2cf8561026a161c28284f70a0e09b440b811b04e2) (ReplayFast.packedGroup 6 0x2b661b8157181206ec45a878b108e1e343b487850fee039c7be801f032633146438bad008e16342ae8037172a03bc31e82d9044e32f421c81d504521fc48e78f9900d64754388818d022a07e405680b72425089e00f8193198a321c5d68047186e055c60481bb116a1e140a785650aba00dc1ad835f089e3dec5ec85c5001e295c8e88caf195248541b782271901064e61b8157181215741ae8359088a064c66881bb116a1e341818769197a47a464c80ef23aa1e7c0ac8bad04e20c7a0ddc14f04be28441934193986e055c604855d006e007c13188150f160c0c4238cbd23e647a464c4157986e053c176851117b2171464c8033032633440dd8cdb0c7a055c212845d0c9a1a3c66241bba396053a0abcc370a2217140c98cd117b200cc00f8157178233120abc14f0082007c11d835d0e0a0d64247817b063e09cc22c935b06ca055a0c9c1bb032609c45d6419397b2007c02382f319b615740c98cb683770d741ac831f05e60494261414f8376328c1ad81df03ce0d7c64e8c81242a32bc13a90e3051e335c5ec85af0aae0aac1f882ab06b60d642888c37029e201c1a58a8884eb1a2415b41bb87e609d40ef81e717aa28cc0dd82af07d50fce13a8ca30a2228cc24643f183760fae4ed8393872630221eec0bf026d0f3e23e9236875721b41f543a99bee035c77c43a5873614fa1d0c1b11b990e7e77d80d71bf10e7675f81b31de9081e368884280c7081c33d8062815b1d5c43480ac87331b9400b817d0bb50e4e0d78c9c872312942e443838b2625921bdc05b0b550dce0ac882286db405c44283e511f10da602b807e86af0c1448c428d91ca0a3211ac2351c1200ac6d1434f94d6295452e879d13a10b162fe82c4868700449184341830621e2199c283237107be02481ee863b097c37243158a92191c2dd86d686071e2c423878d006e18ec3ff806a85fb01742a6422986e608a2174c0130f69073629d81cc85c7011432542d78e563e1a168c03f21d90af63418820852317a4234428b88064e6202ec0a500b90a0622d8302847b0e0c4c9422f9fa20da2116c5d5123d08ae2f38abc839b14cc44e41ad8c0e26e20cfc3bb03fd05a605282b700ba0aba09ec63301970114318409181220a4205cca4303f60fc43898a4314ba07340b48a651582298a03bc13d017247842e085f1045a0e6c39386cd06f601dc25586690c1a032a09ec0b90d8a01da05cd19b017104260fc81fb03fa24c205cc0b90e4e01dc08486d48197170414888850195042610f85f10b8208b437c86fb0d56191c1479017035a03741f6801909560e942c5824b04a20c7a06ed017035a032e008936e81731c9c8f0854b272615fc28086ab059e478487186ab0a024e4a03bc1730a32084c28e805d144e15a42b39379039201dc56085cf1452203a03bca270a2e1c3c28c82130ad201742b382df045a173c03b846d066618d41e68099270e0e7c3d04077817240e41a7807712bd02e61ab80cb00ef2cdc5558b3f02d2285202ec05d01ba0ed202ec0770172289c070805d00de005c13584f90962205c4428495203a07fc0a882ed045502e603b80b90b821ecc3bd40b980ee17043d9901500ee03742f880e100ba120c0e485690be2097c9bc8441089a104409e909d0e8901de070806f002e0c3496b806f002e01c403b825f0be617d406e805d0b8208bc00483c9071e02e41c78403052e01bc069822d0e62067c2338bd10f422ab48bd8c830212398c6ff8f5b1e5621947ac40b980ee100c11689b31fe61ea483c86f10dde1bcc3da80b9033108be037887881ef18bc17e40dd81ba1dcc11740dd845e0a042fa80dd091e01bc2e7907901c2260c07b828b227204f411e8ebe81ef08bc14085f1093a08b407086210bea06b496b8cbb018601bc2e080f7057a236c47542bd8d5607c417482d0850308bc06e848f05023f5c004856907920d9494883ed027a0932142cec51d7239049b28eca850308bc2e08889144e15a41408ef51e1e3b54727922b0fa21e3c14288711b7d0a16037815110f244ea140ca270ad24de406e806f0e8a49448d0422f845e0a0451388850ad20f32140c469001208bc0709291091e03741b283c900ba127407082f5062e0a0415080d0850308b41428af8845f17d403780e10be2432c25d85c1052245ac20190e301ba08b4135849505da0b8c2a485fb02a208ae24c810590f6276a07bc39b09750376115820f0b8245c4061835f041e01bc11680dd0502005c31080f7020908ae107822a80bb159c11785c1144e0384037801700e208b400483c9238247348e58d2f084a1cec96b836d076a017455685f909110176201806f260e02a415e805d059108be2b385c1045a08bc3348548845f17d42b3853b0d9e1b341d782d705de08ba16bc0c30c2109de2f680450c4e478482483c30afe1aac1678a0282a304f41a18109014a3f0c0a888cb079d04f60378017062e17340a880a500de4b8c30a8109062a1efc42687bd0f4a1db43dc820306a2173c00b807700e20194076827702ce04f418e4151857a11bc06188db02a109de7f480a5231e01bc9718001154a4c3c1a086db15be13a42fe8aeb04ee09d433d82fd16061e0c16b873d11190d0e052806f068612f48b6803f096a04248c08fc286870e442e68342872302942e9434380de005c18b806f002e09ac03882bd0722)) (q (ReplayFast.packedGroup 6 0x7c28241c7803e140a0dfc01f0a0106ee00f81f483571cac0c440a192be2aac0508a14833f007c39286a90a0106663f18378832f136c5be84e316ee13ac5b941939ece1d020c6c45b21c1031e0638610831712944d789da8287007c0f9407593ea01d206ec203220901d64ed89a500e9033e2768366819b0b4c38640b795921e9a047d02b03e22212044c08f0112370a047c08f0bde2aac2f58b3f016e28541a68db2816f36fc0528db921be2ce41fa850b09ba181c6de8b371eea0eec858819709e203348e884f2811f36e459d8d8701c2257c45083f916722b040478db7079236fc05b8213200200245c880dd22720c2205bca15084e02842fa8aaa811f0eb41e683ad1b722cec070895f11420fe459c8ac1166e361c25a8a31002636546df832f0362130450a8dbb187a11f420e40899b0e367c1548aab0b9e0ada03dc08900f6023c750825f1b56005c0c180b726d201bc07c93a506fd02de047807b0565023e03d80891d3e3a0c12f8dab016e3b5c01f83691dc64da404783c91dd902de12f8dab002e060c9bd80cf08860224728807b268e4452044cdab04be005c0448159019e2d0405b81c70ec20edc0d886ec811302dc0678b41006201ec0a1825f1b56005c0ac83b7036202244d787d723bd02265a080cf076e06c46d5803f04be0da403d8143011200c49b483c9145e0a6c13191df1cee48ec73c40b7819e097c6d5801703064dec2128445088602dc8e081c6828739c41318e3880f7097c6d5801703064dec067807b016e11140ac8b41028639447548157835e207c188414380f602dc0678b4104be36ac00b815903064dec347844526d23aa40d780050eca2034254850b076d02de72a8a531e2d01ee067807b006e02da03dc01f02863aa412f8dab002e01bc03d80cf02fa1bac0ab879716820a340d7880b13b5061601f836882af0adc6d581431ca23aa4067825f002e05f43758b4107fa06bc2f785c8816f007c0c281431d52097c6d5801700de01ec0c1937b02fa1bac131818b02ae02dc17e93690a320ff41db84a5117d062e14b82a70f2e3c520abc1571d51061600f81431d52097c6d5801700de01ec0678e351d0600dc2a9818502af08e43c6876902ad061614b82a70f2e3a120abc0cf04be36ac00b818326f6056431683b68287097c6d5815711ce072c0a1415784be36ac00b818326f6033c1db843f2276005437986090ce2097c6d58017030601bc9b490c109c1050e754825f1b56005c0c1937b019e071c221876102b21bb40d78b40819f36ac12f86eb118e3882059d15b110a06aa04fc0150a920a5435781988123100c070408787b2257455480a11425012e00f809080030864872806f08f200044c7804b1676033c4504001a6b211e450a919b08f22cfc23c800119ee2c32000c143009611e4000809f07ce11e4043409f88f22cea000c7bb10b21f043db87750f7201bc000818b0d3e139426484c720ce0eb41f6852b0e22021c4908b1d16c20d441a5836307b645343c186770f59021e03788a08097050c8cd935908f201bc59f8add142a2cf44818b3b016617f40fd871111420fdc5608427166e062c34f8157161a07dc5a490990652436454f87c10f72027c07587b71fd21324435804b010d055e59e8711131e2cd427e831315d1050e23c806f12bd019e6f68e191dea157403387d11a9a3b3c0a18ef907923b9c1268157089e3bcc0b0887b0ea1050e35e814282af392470c86550ad212d41c78ded0792004c77a82c71b723b9c126808b00ce1f940ab85290c6e0ee425f842082af21742ae86550cc6053e04a8ebe80cf06c43b587550f1e0aec00280671169050e2ae86550fba42a43c58529108e0b1c33141318c7610e4078924e822b2d142e480a117320e0c0984109833e0eec93140f79dee15cc76e40b78ab2154c78a40ad88ae0fea043c37101161ce2035c109126e1a4a00fc01f186e01ac13181bb19a101ae0358cdb029e02dc8e68cc5186e02b40438cd10aa6055c60482ef193203bc64e80f7094216440d98cca81ef32740358cdb029e02dc8e68cc5186e055c6048037010e334440a878d0ed218b466540b7986e021c6688553003e08ec1ae8359175a09cc18f81590285021e0ab8c09029e07b40ef80f7198a040c5d6818502c2055c0f381df00d6336c0df8c0905de32640778c37003e2f642e280b70726021c4498866820709c450840f780d6336c0a79235002202de2e28bd902ae0d6c0ef81e706be06fc91683ea815b055c604806b19b6053c1ad81df03ce0d640568c9d037e2a54081866f237a2eb405b8343246902de0f6835b03be0d64662934d02c22612056c157181230dc01b801f26be3342035cc3702ae302401b801f0aba01ac6688263102a1e2c42380ad197a47a464c863d016e03dc33040b782ae302405b80f78896332a05bc1571812007c61b806b19a2098c01b88150f0a039c0568cbd23d2326416c90610c7a03bc0c98cc5029e113c3c588470f1e15d42ae822506ba0d7c1ac84730b22475435c834502b20c7c45588fb15aa1e0411f827d190102b600f8c3700d633441318157181200dc40a878d0ed21e143fb863b087207543f88f9909ca332a035c193186e055c604855d006e007c2c681bb116a1e143c58f7d0fee211c0568c9923d232f431d80f108720754035840923aa1c4408a80f7175d) (ReplayFast.packedGroup 6 0x3dec00780450e0e08dc31890210e564bfa0e9c0cb004e116c1cf40e3806e074a013c271008a370c30b8271004e361c83a804504be2d7c6e2860b01c621141d98d9281c7185c1388d87036201145af844b040e182a034c0690e9a47d2013d07504e2011412f8617246a08b40138b5f01c6077c6c18d8d1b0a10cc07885591ed62e144c585910f0a14a427287f883bf36540d88dbb086603c47ea8d9e81c709f46e48d9d1b22369c21986d10461032e071845b0195038e022827101c6370c0ef827101c61af46e241df808a029400a87db12d1039e01283d081c7080c07180cb08b641d4022825f01ce1af47128f6f1bf2228c72a40e7808a0054065845b0fb602947df83d111960adc4aa40e381960e2c22d80e320ea01141e880e7004b0efc01240e78e561cb437986ef008a029400a87db091e16840fc81df071a0b5c4618c1b04ba039a0efc8630036077c15980cd041507e602288630e561cb424780a510de082c15981df803a0cc44a890ef1295032e07185a11ef6003c00880cb0de21cac012902125fd032e07185a11ef6003c00880cb035b011438086f30c0e2f3497f83d10312170c9ab84b881c741d42d080450b3e0054227822d1ef61f6c008801301c607e40ef83d1035a12e40c484b2840741d42d080450b3e0054154844f1ef6004c11687db01c607e40ef86030c124ad41e888cb1bee388c78c8eb70362112c23841f98b4201142cf80150e560f4425981970782105c2a441df840607e40ef87c508fe133a116c5a1089e3dec009859f002a166c8f5864508fe1c9411642a9808a0aa46fb42d7870e25e426f897a855341d4022825f00523c0c15482d681c7029486f84bd16d2038a16bc0c71c463c640e98e52855341d41be8045014a116c7118e53036210cc067817f1279074e45a878d0ed21e143fb81d503a613947cc4025808a0b5c012844f2471009602285a10b3e08dc16b8dd70e0e00541e883bd0a92194c172801524720c6c1c584bb064a009211bc04505ae116c91c420b856e221209ec99915662a0c4148aae823f16849ca40f58e5604f2073d0df117a12ea067c3790c82033c08f8015060604643958563105a011476c8ead0ab203d41388e1304be48e44b78ed3085a4752067c11f0ac647ac1bc8641014a005418181190e560c4439680450caa16348de80cf1c46370c6fb80d712d2259c4ad895f12c6082c21684330a1e1b8c34840cfa37a373c08f856323d60de431b8641014a005418181190e560c44396870f105a011412f86171cbe1e143c680e706261d4c7078d951ba228f407a82db01ae2e147c7895b019e257a08fc56323d60de431b80a5062220b4022825f0caa3c0c7588e1b0ab203bc01b82370f0a1e34073875305b60c248de8dbb1bde035c154884f12d2259c43e811e8613097c18443138ac63dec00880e701e20de431b91a3105a0c4c14b89af05520a4c5e28de4862715643c4883f0fee03c41bc863704be148418a8591080a102c6a384e506250c562168433062748e47834311808a097c7788e191dea10cc2c14303808a0294304830d04e20bcc18d8317060509067788e19222209049bf43098bb23b42181c3790c86468c2b1882d15920adc0e190130d6a01d447a42e38ab64daa12cc3af04b1049e248812722f50b665a2837f1ded0afe15f85ac85a70afc3bf42bb857e1df215ac2bf0f0505fe819817e84cf19a433686de8073099c01c8e4284cf00ec01b8e1282ff070c0bf86d8841f014c8a5417f8266099c18d85f10bd60ad41078f6d04ce097c8878081247245b41ca817e856b04cc518417fa37205fa133c6d904ce17ac2d542678386049436c85f50dd604cc838910f04ce17ac15a426790f6127c13342b583861b6410785f505da4aec887837f0eee44e48dc42679c9236e477b8267149102265e18088821f043c2178f66841f083c00a85dc854f0f141cd429d853a2d5c50d84ed16710a764e58a7f167d0a6e1808a72852b11441e742638ac64e520f6c5670d9e17840f68548844b0114112424d84be13ba125c361151e0d1c286423f84be16ac03d42158aca02148e59155044e08542d4904b0af62b242aa85a4842b0854113c015044d08568aa91cb0aca021487f8ac905c616942d181b78afa1552042d1550109044e39380850bea43fc00a80bb0cd2098c11683230a2e062428d82b503ba435c0e786c4810b1c9c04280bb0bd600543908630810b466c0b980bb08b6063425c8011002619a405d845b04c60054393851b03b2076c0ee8085051a044c2f083c90562085442841138e4e0c8c11f86d6810b120423e822d010a07b40e785c703ee0f42063c113049a386c2188e248177466c05d40c18496031a05dc2950182399c39381b725920bd405d8120852b1c9c28b826312250a36447868681831b6414680c11cce432c18680830f3601dc0c7428d81820c342d5427d9b3a0e846c841fd95764c6c54e41fb93b607f40fd894a84eb21c401687f484c717c42b586d8849b044c219844b1e0908fe2e383d0803f007c1ab422d803e0c52114c01f0cbd089e00f833e82d7007c0b54225803e0f0a054c01f0151046600f81188103007c04040bb803e02ea10cc01f0a25080e00f822c801b007c00641f9803e247a0fbc01f0d6107d600f891883e7007c14e41ed803e0dd20f3c01f0b75077e00f85b48397)))) (q (q (q (ReplayFast.packedGroup 6 0x376367801506d6077413383ee81ab116c5c1406582d6047201cc24308061734032801704be03ac06a80dd00ba2b1c25e84250f621fbc01c8619137613144d6403981d6037402e80650b9a035400b825f10f2100c3d887ef0072174430c8bef15e22d748b48b5681d7474c201801704be45b421287b1031e01743f7861909a5037600b825f0806173403280d501ba1ec455c8f0881ab2c544de80d515d9037600b825f08061d8443c91010b9a0d5407680391352225c44d89bb135a26fc4d3867b1fa203cc415858f0bfa481c3dc8ac7056a12f431c86bb084a0bec3318e930236215201cc5cd00ca00e458b8aef01ab20ac117876f01b900e600b825f01da1734032858f00722b9458990cf121605443b68ac72146209406a84bd140a227c588840d021100e6076882b02ca08bc08587bd0f7200e43b68fe902ce03740e8813b01d62b4446f88e3058a17f412282c30f2609e439f412d8b9a01940048aa513322abc5418ab3040a128c7c6890b168a1db418b87bd1fa22a62067c06f02f64e941798319024a04b40d1804f0392033a0d1c12d1462049418c82f302f64e940bb861700b60a740d185ef0391068e78f8f331b8e3cf479d8b8b0a3d064e03d833315ed062e2b0809081f7471c07d415f8a7214c404840b7856e02da036c0371f8201b2091c233271e021425e82148223111431686c1072d038e7788efb1c92038c70c410783621af43b3881b02220dcc23041058496135a05dc1f70d9e072c0f640918b5200342d140218042024405d8107110e02da05dd38f004102460108771271d008601082b7012217bc0104091804202440c985aa804302442b281050a86041c2d585a3079200842be90e907160fa402080bb237212f48b6887b0b49041e2a18565001a016c3149049208641d40df812105ea0cb440b41058122041430b800d14222b244018dc51b86367c6d98d87132e1f72082c5ab0042010405b4021801a4bdc2b285a30afe024429e857d0af6057c010870d020a041c83a83d1048e221424289af148e2ecc4a64107820a003497b85650b4615fc048853d0ff615f4010870d002a0c1c17a8107061a0baa083cf7b264a0f4442490d70315041600692f70aca168c048853d0afa008400a83071ef64c942fb80bb23720a9408240219ef60054010812305ea041c170853703260a4c0d185f708ce02ec25d41a382464c940c54193862e013c15b415f802a00fc05f815e82eb00340b1c56525ee42cc2d140578e160fa2013c3fb20ea00542b2800b004e0ef43af805703720c820afc5651422002c006886d0729054e4018db28297005c044406981e201a209cc83d001a422208fc7950bca09dc82187e30ce900ee12b807a806b00d4017803b1b09046610f91b8821f45ec58f404d9d823aac0268ec28173299c535894513a22e6405c40fb88620f4a069c61704be16ac2c9825f01a6020c1568df481cf003413940d793ce0952067c29d1d89026e03a80d080f30714709843f1da5011612d90db063d009603c8ab4801b011401293b30019011618d809b004a4ecc02282b70271026e0128e1d008a3c2c30b825f1c9a00dc8c0809b0c2e01140128f0b04be035c8c08e4d1be22b0c3c4883f0a421ae43c6837d1c3a033c2128a0f1e0d035e012825f158d032600a815e801b003413880c903c2058a064c025008a097c30b8f0b1c9a46046de86ad005a472c04dcf0d01363c1a006c0250b42011412f80150c2e00347858e4d23022eac2d785b10b660e6c7748e9b01321ab412380410a7d015e01e86f5074a015c3ac4027802200640b5807c801b035c073800d003240840648594801b035c2d08045023e043c073859f008a009406b811909121bc47c383a70036003c2d08015073615e41538133014a00340ba80fa801b005400681a3050e2b24013411983c6076c0f5859503e5039e00a811902a6052c8b687a1004a04640a580e701ae1684022859f002a047c95c80a90af20a2409ccac91549047e12383ca8233011401284870b42091c1ea410f863645b2073cb8101af047c02280d70ada232c073810f05662dc2087c14b004a1684022859f2056266c1fd83d481cf232c15b8aa481af00942d0859f002a035c81585cb127e02a4207916c81af01144d782b31502009e0968aa4804b00941798118804b01140128707004e039c12f810f01ae432470381390325009e08c801505961144013413981ce0114729855701e2108c7204119808a046423281392792039a09cc04501ce09c430b8d9f1ca6395401781390a52225208cc617008a09c40738119035a367c7298e55005e182c7cf82e2835b393c08cc25f23de039e01280451db20094138825f0c2e3b547218db50ab200b40738f6b0f1220fc29086c31d71039e0128a3f1c85035e76890c91c95032e7968f2f1e52038c72b4025804a01140734025804a09c46df8271004a196c02283d1019616842cf825f014a119406b9021074621bc0078f7b041612ac159801d06ed035e232865b04be393c77085592609032e02280251e21009e2d0801502321c948f54025835a074c2258045002a19543ed802701960ea435e8025089e2cfa012c1ad008a032c01383a907a2009430b80d710c61f0a06bc027019637bc06b8ef083a7009c0659075174106b601380cb0b42074c7bd800f00220e7c11681ad0b42) (ReplayFast.packedGroup 6 0xae015801b0caa21ec53e402b805a36e40158ebe805b39240028ef300363864016825f116a1e2c42384450caa040c77b868f029e148a016c01b1c3200147798ebf005636e408180171dee056434781111de900ae00d8e191c920014779844502c2055c6f6401b800a3bcc00d8ef7005e00ac347803c805700bc0158eaf05e23bec77a801b1c923bdc2a9804108ae3bc407d8e491bda00cc00d802d102a3bda020c02f14620102015c02f003600b40158e491dee00f42a991bf10ba1e3c90580331bd901060028ef300363bdc0208efb0d1e3be4016802b1c923afc88886bf17be017a020d1cb005f006c016802b04dd00b612f86eb15ed00ae0028ef305e63bec21e8ef480370014779802b1de200b42128429003500b677a802b1de239240168ecf005e1b9c3e387f70ac6001477982ef1d5e02740488edc805f075c002802b005a3bec7678ef11c923bcc6dc8b0f0f9a211c2038ebe805b00ac7788e49000a00bc02d91cb004e36e401688611fca3bec0a781d4805f00bc01ed1cb1df500be0158ef11df21af40178617118a1f0a017c02b1de239240138db9005a21847f281d4804f100c508800b004e05d2015ce49005e0bcc77d81d7015a36e40168ef51df20014779843d1d9e00ac373402f9dea39240028ef30ac2016c1798efb087a075c12386b31d9e3f94864402b8fa21e3c01e401b87f63b3a002c041000a097c00d8ecf23e2025a00dc0671df600bc22880411c323bd400282ef1d5e3afc07781b300360034091401b9c923864002825f005e006c77b82730aa63114015859080cf3bd40208e190896392400d80671b7101060208005005e006c13982f305da311477d8eaf0c7a02d2020ce4920ea00bc229800504be05ec13684b91cf611bc23e808a800b00bc00284250082023404a80b120ea0b1a058c02f000a1094020808d012a3bec0858ece812b04e40cc8851033e16aa046c02f000a1094020801301fa47748f8408b9dba1f7c7674041800a010404582c7003636e477b8e49005e21c43c6829500260634075408b80820014015ce191dee39242a9822300362bdc6dc8edd00920dbc015802f080232d4438821704ea1e143c68787040204340ad87350e921cdc39983df0162023404582d28083392404a80411d9e21ec900409585e63bec0bd8ef71c92154c00d8af7005e03f400284251b720bb409b8ebf1d5e05fc438863d0f16211c05a847d01b6025432e40db884a196425b821f047902d600d8db91dee392443887870e6e1e343a487850e6a154c016822315ee00bc2008cb51dba03dc10b836f0b32495491e852d07be1a2c34685ff0b6216dc15f4005816a006c57b80051c3202d406d8041005e114c07e82f302f604dc75f817f012a29c206dc01b0d4102d60028e1920ea3b3c7248ebf0fda37b201ec3531d7d001600d8db9000a00f40178e49016a3b3c8648fe5021239244629114816b056422780e1178500f600d8db9000a05740ad802f080232d477b8e49007a03c43b38edd01ee21c410b81a90f0a1cd48eb9255232a02d440288090eba0aec0d380da81e300bc23e801b000a0564350844f0971001601e8767073a0012076c2ef1d5d00f63e6878b005e006c6dc8e49007a3bec228864501da15ac4388ef7246a16ac33980130272067c42840ed8dce3b3a01ece490f9a1e2c00d8db9005622d457b8fe514023254767402f803600f40178efb08b61094350803d005e3bec22f845b01da3862017c03d003600bc72480f108ba386445a825f15ee28047f240f1805e3bc431d803d003610943508ef5003636e47248ecf005a2f2444a8fe502123be2017cef10c7600f421287850f161fdc017845d1c323bd407883b108123b9c237801b1b7200ac1e48ded020e3be2017c78d0f9e00f4212801b1b723b3c0178c94807b3bc400d8db9007a3bec724802d020a386408987850f1a1fdc3b481308227041470c8e49007a3bec00d88b504be2bdc7f28a0101d9041600d8db91c92041477b8871020a3bdc01e8efb1de2006c6dc87850f1a1f3c08981411d9d044e3fb8ef1007a041400d8af71b7239240168efb05da3abc77a814719e6075477386bd07923be2082c01b1b72392401e8efb1de241d4767843505da3abc0828e7b0c021e143fb91cf02f64932082c03d1de23bec83a8ecf086a15fc08241098ac24e52082cecf1c9244540c588c481c70414547403d807a3bc41798e1908663bd201ec01b007a3f941318af6807b00f470c91cb04dd00f6778801b012e3b3c177803d1dee04e42be857b0faa061c08992fe807b39242a9839d2541006e18e803d04de060c21284b9063a392400d8e19006e0a2c77b803d1d9e20543c28735086e3bc41a08e7b08de11f47e48edc807b006c8e682c7063a39248e68efb007a4a442b48ef905463afa01ec31d003647340718ef48037006c1798efb007a3b3c084810b888e3bd2084ce49003605e400b803d03d23b3a01ec48f08b20d9200dc179007a01f40bc803d0036042409b845902f2005c724825f099904260bc842508ba3b3c00b825f012d03b608580ed0ac2090475f40ed9de20a2c7678e49086e432412f90431fc902462be809081d73bdc3e78ecf192e36e206ec17f0d9e1b342f885e107ae005405980dd0cd215240a1868709ce06fc0f283c920362f8475c8ebb1bce3b1c739892517cd)) (q (ReplayFast.packedGroup 6 0x6040b8809502be012c0c78063063202940fd89db02e202540c0815f009605ec006828b091e16341878f8900da12b40e4853514d214d433c8a4080db16340cc8021025223740fe8a8480c70244108817f001a1f8c86f8063159209ec314806d00e224a40de831f0fd2070a031c091091e0844052858d012e0c3c541894d1566018c54c4097801a024400290df014a00741458211012a12f418f84bb100604cc0aa83251b3e365485c80a3004237149078db48123024419e805b1592003405288031b7a14245524091861e0034092820d0b1a02443f18492812b027404b805b0129027604b805b001a456c82583d4812f027404b40959592025204ec609001a1cb417c80691065025e304800d0b1a025c564818f010e0894034806d059e0cb416a89c501be167204bc00d000a029404b904b1402456c3c8801d03ba439204bc00d0b1a024408f828b012e01c41ea4097800a02948ad801d129a2a6486f852711e9025605280050e0e375c160801c8123021c17980b6811706dc09c4087810e022c03882ef05e60104344836d079902360438009011a022e177808705e6022a046c15f044e2222045cf0f1dae3b1c75a8e210ec21122043c0870116472c583808d0bea05fc413408d87923bb48e58e211bea159c1f181171e01022e0818071000a04e411383c90a86472c29d87d507d2038406a932500b603a2043cf0f00e23b8400281031b7e159c9ca83c904c23bac0f78df280ff0b445494073802a2c62038c57d031501b62bd818a80d315848214067855620e2032c6ab063e1e6495982dd122e1a145db81e32561010e25e80431219017e6df8e1f02f6200a012c6d90049014630380c8803f078c00f404d804e21ca011c02305d101262a381cc808f005c3cd4041855e048201bc0150e3d00d616f90e909fd00ce18682fe80630a0c03d402fa3720012016c715221a2102014c03519fe36840148dd880572cfc5868a1506522cda005c00b15f5009e18b82b90436039406180c503ca0294002821f14160c2c0fa823e801700bc2b591cd004e002c265805102a20012005c02b005e11548e68425001621e416882ef0099002e0168027001600ac23c80331d7d00be017817700620b44015845708ba00b41078487056e2b245238ec2806300ac017817708ae1174013801700e200c496b832a806300ac017845d02ee00b415b8ac90062450c4918ec2806300bc0168031014a00ac36c845d076a1cc2018c02f02ee090a017c02d004e002c01880f9005d00ce07c91b88063009c005802d0056060c18e856f002e113c708842501963da4019402f9bb63b0c0808b58804f00ac1c4802b004e117401b4027807e00c41dd802d005600540138a11030a01fc37e805300aa1bcc96a86df1336145c02087450386049c01740419e66194496f4027806200ac00a80370082011c01380a50c0e0b441904047805a0ada020c07300c9009e01b8027005a2b249a54037805a02da018c3d1005b00c401683c90ad200ac01f88cf07da178c00a812f02d20abc3d5807d0d3647dc641809f075500c601685ef0ad200ac01f8015001600c475f804108f20ed428c851700a2005c16890d1017e076437886f300aa162c06687ab0dc248b2018c02b005a10941e4829708ba113c0188169006d00c67088f2d1bf63c9424c8f29006201a201bc02d239a17bc08c804e805b00b4015844f08ba0f24068402d879215a40158015005a01244678051006e472c27c804680a30ed41344049809200b42b485cf043e05cc1da8a27031e187a024c02d00820012023c8cf03fe3e2c44c914a808305448dc40379d8600140e184a5117e3b12016c05b103200dc7618005276602941e4803d005a070c0528b811d76379c0438ebc807b00fc16890d120a100de2ef802b276602942b4801508ae20d40bb80a9021d00be74480a6805700bc037802b007e12d48de80171bb609ac019402f807e46f4017807d00aa020c01584b51bb600ce12f8e111c823b1c7398037029900be015803f1ef614cc25a91c102da05f40c1802d063601fc0e3805105ea1734114924b090e06840ca86d9274a12440cb8f32805b0c6c0c2402b807e12d48de802b005a05dc1ee402d814a01bc55082b70b9a0c5c5648ddb257a1d1c567402b824a116401f84b515920adc95e8ec28037005437491a4800b00bc00d8e19000a3bcc757802b008200ca015c02b1df600b42b58eaf071e006c70c8e4901de00f4016802b1df60014779842508aa3bc40198185002e3b740ac809d24ca2f5a019ce4900663bdc00d8e19000a3bcc6dc8af718a100f612f80331dee006c70c80051de6392401b803d1b72058475f88150f1a1da43168ef4807b00f40158efb238200b201ece4904be00cc77b8553003638640158efb005a11547788ef5084a094c9504033805a00ac77d801b1c32001477981031c9236e411a8161006600f45b282ef00b63abc77c80ef0ab2231411c878d0ed22f5c020c43f1de900f601681031b7200ac77d803320963b7402480051de6006c70c81611c9239ec7f28bb500da3be414b805b043211d2019c0051de6006c70c802d020636e40b08e4904be09b473d804710f601b2016c005005a006c24d8ecf1c3239240178eaf0abe0934864402f80560bbc77d402d800a3bcc00d8e191b72058424d8ecf00563bec724855f01d9) (ReplayFast.packedGroup 6 0x17c401b86a50d5616f4000825f01822f841478e411d72063c7a94007862e000600085f5093a001c000821f001e020c04280230bc217c48878727002a01945f0802a801f00048cd80068003003c010935900020a4400480310052470c1c8808c8063001c23c8020800300c400782df000e00840028479000206249d280cf0dde12bc8c980c70792106a010c00f000e00842b3804100120f241f1804308b60bbc25c821f178e0c7c4179246808700842b3800f008200241f183c923961274003851d03860bbc28b85190dde1bcc0ec81dd066a3e2c04185cf00da0a844098e11170e05846c44041804200c62b3800f005b289c179804080572c8c14f4021801e16ac24e8029008e00842b48a27031d008624e802b004200a400785ab0106052c01686490e06111c42d402d91aa0a7a015c21f000d00a60078007093a00a2010c00f000e12740108029843e013a010c49d001e16ac003800505be020c00a85cf00421e8c05c875b00f2084c0c8856907920e2c1244021893a003c2d58047264a022a00fc0a10055003e2f7800721be179c2f5872b093a005410f90e503120764007806909e641bc14d83af04b200643cb833900ea063c033400f800e1cac10f8399031217bc86f85eb0c2e1274007807500422c8c0338e411b663b1c739938d0aa60d3c132400f800e43940ed872b0312087c2f385df002a2e3c18f4007800a021c01880070e5a41bc00f802d110a063c02d400780b6007c0168063003e00c40038093013241f2003c49d000e210402b800f0106007c01885df010e00b41e380430052104c32784bb063e45ec1288ba8805300b40438031003e003c003849d1082177c01483c68087177c1e3840d0053134407f8044800f015c24e800f0106007c1e480310bce17ac04380150c0e0efc00390db09760c7c19287a10086293414082ef03e22822003c01f079212740078083010e00c41eb805700b6179c2f5802d000e00a4025866b011e063a014c133039200a414f4057893a003c041801f079212f404486c705e6017a007c01f079200c42f58087005a127402b80cf213e01ec048800f00be0fd2007c057093a427c1e4860720d6003c03092af158d0246018802d00ae05b424e8875213e17ac00f80cf0792005440e809107760af48db4091806217ac00f80cf093a00b402b909f079222bc23682ef0bbe0f1c1f29379008101ee018802d0b9a015a02dc01f0062021c016849d003a290c303805b00ae41ac00785cd00c3035c03d405b87921274401849d0106016c38193ab1b3d015641d8aea803f00c4043802d093a0154420807b105e007c022805702920f32022c07b093a020c02289110456093c14c401f810e127402a884100f620bc01888190bce005400f83190e5a001c0228003060a2d2c5e5401f810e127402a884100f600c42ef802d00c2024417e92a5051e1e5c02b819d0442007c0dd4091893a0154016819a80c3015424e8801010e210403d802d003a00c427985eb00c22db4041804516460c041a4833b066a2c12030c5df121e063a02ac0870062177c01682830cce01ec0c78a428063021c24e91b90e2a00c40168087093a46e41bf87150792015484f80910be20efc1dd801500f6216c3a2818f038602cc030897c812316fc24e85f70f4605fc045c11502dd021e01680210b55016e04184bd22da4c02016c291093a1a242f783c923721c54141802d00f50156344802300b6127400a871523720dfc03d83d700aa1c0c980885b0052142c21d817f167200d45b34055a37201542e680d6805300a43d187032602216c1c0850b16d5016e1da868902e643a461e80230b9e02e403d8831187a1a24003817300b5008e01185aa80f329744a283f714cd015e2f5802100ae0c649ac805b83922c8a02bd3590636015c18c806f13a229645358b990652298c0d5890110822e5c532907301e6123c85e40578bd6033a005c18f001500b63658056800f001c396805b0c66181c013906f0bde001428e801d005a018e442818e805b001c02d8027005900ee868803d1495001e013851d063200bc00383c902c6013403140178ff601c427340078a3a009c00385f5005e0f34002837f002e1a5c9bc818e802f17d400a80dd07c202ea003c51d00761a2403c8007002e43d4344851d010e4de40a28135212100ee00b856903864c948e14017863200ec34483c9004e147418b80170b56064c38a88b11e563d6c6ff81c11eb1013601f80bc800f0b7c8748027002a001c0268063862e018a01dc07921d2009c28e85cf005e0c5c18580b913ce00ea043c027062e0b62036c9bf1266262406989bc805b147418b806d006200b2036c31900d901e602d82f680db147418b830b06f600b4017804500f5018e0c9802c80bf071403c8ed480a31634043404b90a611b4044402d805a0012011c5ef00430294010805b1592012c01187251f0e007400240238096018c010805b15920034052805f1c823b0c03380050e0e007424b855501162a04011832520963b2c0288eb9241e04ac7084067802e054a02fc05b014a001400e8f870e5a0722025d3b30043003414580211592012c05288031b86018c02f907507a9017e6d98d9500ce361a010c09500be22142c6808700420f3202fc00d00960a2c03180a5031e276c4018db31b0e06bc0da805e8097012c2f586d28097))) (q (q (ReplayFast.packedGroup 4 0x2e0b4800501c201bc00481510016003c096400b81c200240a8800b001f15a41e4872903fd002e03780388013002c0b4800b0012087428c8569002632ec94883c91226003c8658027070a026a009c0e10015002600590cb0012151484286ef001e009c02e803519760cdc0c780750509003e000801b01c1002e005800f0012472c0e1800b0002159c028800f001217d410f83c905de0c6c2f182af0026145c28d80d5239a06340ec81cb04e60044370863e80270f8c8e580150dde0344150827f066a07640f18519239a116c25c82cd0561003e007808500160144011400f8016159c016400b801e02142b4821f0cae289c0008013003e087c04281c9084a097c0058550803f30f422e81c28027003c0428a31043e195c2e781c30392004c3fe8ac1003d004e007821f010a195c1e4856905be28c47bd80130002031c210909b0065003e0008317001e00a488785f1233646640ec800900ee00040159193002a406c0188021010100c600480e30b9e1ff2015d19903ba466c0b9910f0e4e02ac03984770972073c31540298012000487493930101008e04080008043158417b80710ff61c9c146400f8012003c10f800104be0084099883680430024007821f0002097c01080d9106d008623684ab17b9003e2128007009e443c30d92c9010a) (ReplayFast.packedGroup 3 0xc3400291571002480c0d287bd0f4a1d1402a829d10ee45d433e4009847602944c38b810336051409e400780160024009800f000e0c6c0004007852e001c00991cb0ace0054004800104be005c2fa84bd0792070c8f5916d0faa25d43a581971cd6381426c8f54802f001c009845508b610948e580510016005400481c30cd60f2400b91b9015e1eaa00bc2c9093213d2007c00f005d004e0058001000e01440404007800a005c00580092372001c02780130001005e004800b2372001c027800f80160f241f6800106360c34007804d04e60b3402c40138102003e0008009001600141bf801504da158400b913b00c5)) (q (ReplayFast.packedGroup 2 0x82400181e70312145c489812125e60a3c008801921a23dec0c680e7089e0b9c3294005879215a40038001001a2064052831b0bbe0014135838f007e00f4026807d017e0b4402987170c0a01fc024803b0a2a00747ac4005800e177c000830d063602941e4800d1032039c11d80090cce4e8c18b831b00d6) (q (ReplayFast.packedGroup 1 0x2da001c2b70003000c9c58007000204fc2b48003264a3dea001c0070bde001c2f58001000e04fc0038001001a206427980a5002a15a4002872b01ea) (ReplayFast.packedGroup 0 0x200141798003004a000456440058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28346 : (runProg 6 (evenMask 217) (s28346,get4 s28346 0) p28346).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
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
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h36 h70 h82 h88 h90 h92 h94 h100 h102 h104 h110 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28346 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z763 15),(R Z5136 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2083,(R Z6103 u82 82),Z2083,Z2083⟩,⟨(R u63 Z2826 63),(R (R (R Z7018 u70 70) u104 104) u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z191 u100 100),Z3978,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1052,(R (R Z5317 u36 36) u100 100),Z1052,Z1052⟩,⟨Z2223,(R (R Z6294 u24 24) u88 88),Z2223,Z2223⟩,⟨(R u127 Z3057 127),(R (R (R Z7316 u24 24) u88 88) u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4558 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u92 Z1369 92),(R (R Z5665 u36 36) u100 100),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6523 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3257 127),(R (R Z7554 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u92 Z610 92),(R (R Z4911 u36 36) u100 100),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5853,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2632 113),Z6712,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z810,(R (R Z5156 u36 36) u100 100),Z810,Z810⟩,⟨Z2134,Z6148,Z2134,Z2134⟩,⟨(R Z2883 u24 24),(R (R Z7092 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z261,Z4106,Z261,Z261⟩,⟨Z1085,Z5369,Z1085,Z1085⟩,⟨Z2258,(R (R (R Z6360 u24 24) u88 88) u94 94),Z2258,Z2258⟩,⟨(R u63 Z3128 63),(R (R Z7409 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z492,Z4661,Z492,Z492⟩,⟨Z1447,Z5747,Z1447,Z1447⟩,⟨(R u49 Z2510 49),Z6568,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3273 63),(R Z7696 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4949,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1810,(R Z5954 u70 70),Z1810,Z1810⟩,⟨Z2686,(R Z6754 u82 82),Z2686,Z2686⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3814,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z935,Z5197,Z935,Z935⟩,⟨Z2150,(R Z6195 u82 82),Z2150,Z2150⟩,⟨(R u113 Z2940 113),(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4214 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1151 u24 24),Z5405,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2300,(R (R Z6380 u24 24) u88 88),Z2300,Z2300⟩,⟨Z3196,(R (R (R Z7516 u24 24) u88 88) u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z524 15),Z4764,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1508,(R (R Z5774 u36 36) u100 100),Z1508,Z1508⟩,⟨(R u113 Z2534 113),Z6611,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,Z7754,Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z721 u70 70) u94 94) u110 110),(R (R Z5020 u36 36) u100 100),(R (R (R Z721 u70 70) u94 94) u110 110),(R (R (R Z721 u70 70) u94 94) u110 110)⟩,⟨(R u102 Z1905 102),Z6011,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2733 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z973,(R (R Z5271 u36 36) u100 100),Z973,Z973⟩,⟨Z2182,(R Z6228 u82 82),Z2182,Z2182⟩,⟨(R Z2989 u26 26),(R Z7256 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),(R (R Z4430 u36 36) u100 100),(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨(R u90 Z1267 90),(R (R (R Z5471 u36 36) u100 100) u124 124),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2354,(R Z6408 u94 94),Z2354,Z2354⟩,⟨(R u63 Z3235 63),(R (R (R Z7535 u24 24) u88 88) u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z580,(R (R Z4863 u36 36) u100 100),Z580,Z580⟩,⟨Z1606,Z5820,Z1606,Z1606⟩,⟨(R u113 Z2568 113),Z6656,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3399,Z7836,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z746 79),Z5082,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2015,(R Z6062 u70 70),Z2015,Z2015⟩,⟨(R u102 Z2787 102),(R (R Z6935 u70 70) u94 94),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3724,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z767 15),Z5141,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2107,(R (R Z6114 u24 24) u88 88),Z2107,Z2107⟩,⟨(R u127 Z2841 127),(R (R Z7046 u82 82) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4006,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1059,Z5352,Z1059,Z1059⟩,⟨Z2238,Z6316,Z2238,Z2238⟩,⟨(R Z3068 u124 124),(R Z7348 u94 94),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z455,(R (R Z4568 u36 36) u100 100),Z455,Z455⟩,⟨Z1393,(R Z5707 u124 124),Z1393,Z1393⟩,⟨Z2454,Z6536,Z2454,Z2454⟩,⟨(R u127 Z3261 127),(R (R Z7558 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4927 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 Z1755 102),(R Z5869 u124 124),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2636 113),(R (R Z6720 u70 70) u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5174,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2138,(R Z6156 u110 110),Z2138,Z2138⟩,⟨Z2896,(R Z7123 u94 94),Z2896,Z2896⟩⟩,⟨⟨(R Z271 u38 38),Z4126,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1095,(R (R Z5374 u36 36) u100 100),Z1095,Z1095⟩,⟨(R Z2268 u36 36),(R (R Z6366 u24 24) u88 88),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u127 Z3153 127),(R Z7472 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4710,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1465,(R (R Z5762 u36 36) u100 100),Z1465,Z1465⟩,⟨(R u49 Z2518 49),Z6580,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3294 127),(R (R Z7712 u94 94) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z678,(R (R Z4981 u36 36) u100 100),Z678,Z678⟩,⟨(R Z1815 u100 100),Z5968,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2697 u100 100) u124 124),Z6764,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z949,Z5204,Z949,Z949⟩,⟨Z2154,(R Z6203 u82 82),Z2154,Z2154⟩,⟨(R u113 Z2952 113),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4270,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1168,Z5411,Z1168,Z1168⟩,⟨Z2319,(R (R Z6384 u24 24) u88 88),Z2319,Z2319⟩,⟨Z3200,(R (R (R Z7520 u24 24) u88 88) u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z543 79),Z4787,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1515,(R (R Z5778 u36 36) u100 100),Z1515,Z1515⟩,⟨(R u113 Z2540 113),Z6619,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3357,Z7762,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z730 15),(R Z5052 u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1956 102),Z6019,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2744 113),Z6872,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3633⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3864,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z995 u24 24) u28 28),(R (R (R Z5275 u36 36) u100 100) u124 124),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2186,Z6244,Z2186,Z2186⟩,⟨(R u90 Z2998 90),(R (R Z7279 u82 82) u110 110),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z406,Z4454,Z406,Z406⟩,⟨Z1280,(R (R Z5610 u36 36) u100 100),Z1280,Z1280⟩,⟨Z2361,(R Z6424 u104 104),Z2361,Z2361⟩,⟨(R u63 Z3242 63),(R (R Z7541 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z591 u28 28),(R (R Z4867 u36 36) u100 100),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5826 u124 124),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2573 113),Z6667,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3418⟩,⟨⟨(R u79 Z750 79),(R Z5086 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2024 u104 104),(R (R Z6076 u70 70) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2792,(R (R (R Z6949 u24 24) u70 70) u88 88),Z2792,Z2792⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z787 79),Z5147,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2113,Z6131,Z2113,Z2113⟩,⟨(R u127 Z2850 127),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4050,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1072,Z5359,Z1072,Z1072⟩,⟨Z2243,(R Z6335 u110 110),Z2243,Z2243⟩,⟨Z3092,(R (R (R Z7400 u24 24) u88 88) u94 94),Z3092,Z3092⟩⟩,⟨⟨Z481,(R (R Z4578 u36 36) u100 100),Z481,Z481⟩,⟨(R u92 Z1425 92),(R (R Z5712 u36 36) u100 100),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2478,Z6548,Z2478,Z2478⟩,⟨(R u63 Z3265 63),(R (R (R Z7562 u24 24) u88 88) u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4935 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1765,Z5882,Z1765,Z1765⟩,⟨Z2656,(R Z6729 u70 70),Z2656,Z2656⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z885 u26 26),Z5178,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2142,Z6168,Z2142,Z2142⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7154 u104 104) u110 110),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4150 u36 36) u100 100),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R Z5379 u36 36) u100 100),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2281,(R (R Z6371 u24 24) u88 88),Z2281,Z2281⟩,⟨(R u127 Z3164 127),(R (R Z7495 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z503,Z4740,Z503,Z503⟩,⟨(R Z1494 u94 94),(R (R (R Z5766 u36 36) u100 100) u124 124),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2526 113),Z6591,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3316 u124 124),(R Z7718 u94 94),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z689,(R Z5010 u124 124),Z689,Z689⟩,⟨Z1886,(R (R Z5976 u24 24) u88 88),Z1886,Z1886⟩,⟨(R u49 Z2706 49),(R (R Z6779 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3831,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z961,Z5241,Z961,Z961⟩,⟨Z2165,(R Z6211 u82 82),Z2165,Z2165⟩,⟨(R u113 Z2958 113),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z349,Z4294,Z349,Z349⟩,⟨(R Z1179 u88 88),(R (R Z5433 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2342 u110 110),(R (R Z6390 u24 24) u88 88),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3224 u110 110),(R (R Z7525 u24 24) u88 88),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z555 79),Z4795,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5782 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6630 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3376,Z7782,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5063 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110),(R (R Z6036 u70 70) u82 82),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110)⟩,⟨Z2768,(R (R (R Z6887 u24 24) u70 70) u88 88),Z2768,Z2768⟩,Z3641⟩⟩,⟨⟨⟨Z173,Z3874,Z173,Z173⟩,⟨(R u92 Z1016 92),Z5297,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2191,(R Z6268 u104 104),Z2191,Z2191⟩,⟨(R u90 Z3011 90),(R (R Z7293 u24 24) u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u1 Z415 1),Z4482,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1324 90),(R (R Z5616 u36 36) u100 100),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2370 u38 38),(R Z6495 u94 94),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3249 127),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u92 Z601 92),Z4886,(R u92 Z601 92),(R u92 Z601 92)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5841 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2596 49),(R Z6676 u110 110),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3439⟩,⟨⟨(R u79 Z754 79),(R (R Z5117 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2029,(R Z6084 u70 70),Z2029,Z2029⟩,⟨(R u102 Z2796 102),(R (R (R Z6954 u24 24) u70 70) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3745,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z791 79),(R (R Z5152 u36 36) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2125,Z6140,Z2125,Z2125⟩,⟨Z2871,(R (R (R Z7088 u24 24) u88 88) u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4082 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1081,(R (R Z5363 u36 36) u100 100),Z1081,Z1081⟩,⟨Z2249,(R (R Z6350 u24 24) u88 88),Z2249,Z2249⟩,⟨(R Z3096 u28 28),(R (R Z7405 u24 24) u88 88),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R Z485 u26 26),Z4630,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u92 (R u90 Z1432 90) 92),(R (R Z5716 u36 36) u100 100),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z6556 u110 110),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨(R u63 Z3269 63),(R (R Z7566 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4942 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1788 u36 36),Z5930,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2671 u36 36),(R Z6741 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z889 u26 26),Z5186,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2146,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2146,Z2146⟩,⟨(R u49 Z2917 49),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4182 u124 124),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1129,Z5399,Z1129,Z1129⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R (R Z6375 u24 24) u88 88) u104 104),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3177,(R (R (R Z7512 u24 24) u88 88) u94 94),Z3177,Z3177⟩⟩,⟨⟨Z512,(R (R Z4758 u36 36) u100 100),Z512,Z512⟩,⟨Z1499,(R (R Z5770 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u113 Z2530 113),(R Z6602 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3321,(R Z7726 u94 94),Z3321,Z3321⟩⟩,⟨⟨Z695,(R (R Z5016 u36 36) u100 100),Z695,Z695⟩,⟨(R Z1896 u38 38),Z5996,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2719 49),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z966,(R (R Z5258 u36 36) u100 100),Z966,Z966⟩,⟨Z2172,(R (R Z6219 u82 82) u110 110),Z2172,Z2172⟩,⟨Z2977,(R (R Z7243 u82 82) u94 94),Z2977,Z2977⟩⟩,⟨⟨(R Z374 u24 24),(R Z4308 u124 124),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1259 u26 26),Z5463,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2347,(R (R Z6395 u24 24) u88 88),Z2347,Z2347⟩,⟨(R (R Z3228 u94 94) u110 110),(R (R Z7529 u24 24) u88 88),(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨Z565,(R (R Z4828 u36 36) u100 100),Z565,Z565⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5786 u36 36) u100 100) u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2548 49),(R (R Z6638 u104 104) u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3393,(R (R Z7823 u104 104) u110 110),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z742 79),Z5072,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1978,(R (R (R Z6046 u24 24) u70 70) u88 88),Z1978,Z1978⟩,⟨(R Z2778 u38 38),(R (R Z6907 u70 70) u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3649⟩⟩,⟨⟨⟨Z184,Z3881,Z184,Z184⟩,⟨Z1026,Z5303,Z1026,Z1026⟩,⟨Z2212,Z6283,Z2212,Z2212⟩,⟨(R u63 Z3024 63),(R (R Z7312 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4514 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1355,Z5659,Z1355,Z1355⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6504 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z606,Z4897,Z606,Z606⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5847,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),Z6688,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3460⟩,⟨⟨(R u15 Z759 15),Z5130,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2050,(R Z6094 u70 70),Z2050,Z2050⟩,⟨Z2806,(R (R (R Z6958 u24 24) u70 70) u88 88),Z2806,Z2806⟩,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z764 15),Z5137,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2095,(R Z6104 u82 82),Z2095,Z2095⟩,⟨(R u127 Z2834 127),(R (R Z7020 u70 70) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z192 u100 100),Z3982,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1053,(R (R Z5342 u36 36) u100 100),Z1053,Z1053⟩,⟨Z2224,(R (R Z6296 u24 24) u88 88),Z2224,Z2224⟩,⟨(R u127 Z3061 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4561 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1370 92),(R (R Z5668 u36 36) u100 100),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6527 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u92 Z611 92),Z4917,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5856,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2633 113),(R Z6713 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5166,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2135,Z6151,Z2135,Z2135⟩,⟨(R Z2884 u24 24),(R (R Z7093 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z268,Z4110,Z268,Z268⟩,⟨Z1086,Z5370,Z1086,Z1086⟩,⟨Z2261,(R (R Z6362 u24 24) u88 88),Z2261,Z2261⟩,⟨(R u63 Z3140 63),(R (R Z7410 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u90 Z495 90),Z4678,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1452,Z5749,Z1452,Z1452⟩,⟨(R u49 Z2511 49),Z6571,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3274 63),(R Z7700 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z669,(R Z4950 u124 124),Z669,Z669⟩,⟨(R Z1812 u100 100),Z5959,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z6757 u82 82) u104 104),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3816,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z940,(R (R Z5198 u36 36) u100 100),Z940,Z940⟩,⟨Z2151,(R Z6196 u82 82),Z2151,Z2151⟩,⟨(R u113 Z2943 113),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4238,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1153 u24 24),(R Z5406 u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2303,(R (R Z6381 u24 24) u88 88),Z2303,Z2303⟩,⟨Z3197,(R (R (R Z7517 u24 24) u88 88) u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z525 15),Z4767,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1509,(R (R Z5775 u36 36) u100 100),Z1509,Z1509⟩,⟨(R u113 Z2535 113),Z6612,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3351,(R Z7755 u110 110),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z722 u70 70) u94 94) u110 110),(R Z5040 u124 124),(R (R (R Z722 u70 70) u94 94) u110 110),(R (R (R Z722 u70 70) u94 94) u110 110)⟩,⟨(R u102 Z1906 102),Z6012,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2738 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3619⟩⟩,⟨⟨⟨Z139,Z3860,Z139,Z139⟩,⟨Z974,(R (R Z5272 u36 36) u100 100),Z974,Z974⟩,⟨(R Z2183 u110 110),(R Z6232 u82 82),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z2990 u26 26),(R (R Z7273 u82 82) u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),(R (R Z4431 u36 36) u100 100),(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨(R u90 Z1268 90),(R (R Z5472 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2355,Z6412,Z2355,Z2355⟩,⟨(R u63 Z3237 63),(R (R Z7536 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z588 u28 28),(R (R Z4864 u36 36) u100 100),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z5821 u124 124),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2569 113),(R Z6659 u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3412,(R Z7839 u110 110),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z747 79),Z5083,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2016,(R Z6067 u70 70),Z2016,Z2016⟩,⟨(R u102 Z2789 102),(R Z6944 u70 70),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3725,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z768 15),Z5144,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2108,(R (R Z6115 u24 24) u88 88),Z2108,Z2108⟩,⟨(R u127 Z2846 127),(R (R Z7054 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4018,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1063,(R (R Z5353 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2240,(R Z6322 u104 104),Z2240,Z2240⟩,⟨Z3073,(R (R Z7349 u94 94) u110 110),Z3073,Z3073⟩⟩,⟨⟨Z459,(R (R Z4570 u36 36) u100 100),Z459,Z459⟩,⟨(R u92 (R u90 Z1421 90) 92),(R (R Z5709 u36 36) u100 100),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2465,Z6539,Z2465,Z2465⟩,⟨(R u127 Z3262 127),(R (R Z7559 u24 24) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4930,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 Z1756 102),Z5870,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2645,(R Z6721 u70 70),Z2645,Z2645⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5175,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2139,Z6159,Z2139,Z2139⟩,⟨(R Z2906 u104 104),Z7131,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z272 u38 38),Z4138,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1096,(R (R Z5375 u36 36) u100 100),Z1096,Z1096⟩,⟨Z2269,(R (R Z6367 u24 24) u88 88),Z2269,Z2269⟩,⟨(R u127 Z3154 127),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z500,(R Z4714 u124 124),Z500,Z500⟩,⟨Z1471,(R (R Z5763 u36 36) u100 100),Z1471,Z1471⟩,⟨(R u49 Z2520 49),Z6584,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3298 127),(R (R Z7713 u94 94) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z684,(R Z5000 u124 124),Z684,Z684⟩,⟨Z1817,Z5970,Z1817,Z1817⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z6765 u24 24) u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3827,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z950,(R Z5206 u124 124),Z950,Z950⟩,⟨Z2155,(R Z6204 u82 82),Z2155,Z2155⟩,⟨(R u113 Z2953 113),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4274 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1171,(R Z5413 u124 124),Z1171,Z1171⟩,⟨Z2338,(R (R (R Z6386 u24 24) u88 88) u110 110),Z2338,Z2338⟩,⟨Z3201,(R (R (R Z7521 u24 24) u88 88) u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z545 79),Z4788,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1516,(R (R Z5779 u36 36) u100 100),Z1516,Z1516⟩,⟨Z2541,Z6623,Z2541,Z2541⟩,⟨Z3359,(R Z7765 u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z731 15),Z5057,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z6023,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u113 Z2745 113),Z6875,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3635⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3866,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u92 Z1004 92),(R (R Z5276 u36 36) u100 100),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨(R Z2187 u110 110),Z6256,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u90 Z3001 90),(R (R Z7283 u82 82) u110 110),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u1 Z408 1),Z4466,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1287,(R (R Z5613 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2364,Z6428,Z2364,Z2364⟩,⟨(R u63 Z3244 63),(R (R (R Z7542 u24 24) u88 88) u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z593,Z4876,Z593,Z593⟩,⟨(R (R Z1656 u88 88) u94 94),Z5827,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2575 113),Z6668,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3420⟩,⟨⟨(R u79 Z751 79),Z5087,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2025 u104 104),(R Z6079 u70 70),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u102 Z2793 102),(R (R (R Z6951 u24 24) u70 70) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z788 79),(R (R Z5149 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2115,Z6132,Z2115,Z2115⟩,⟨(R u127 Z2852 127),(R (R Z7085 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4051,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1074,Z5360,Z1074,Z1074⟩,⟨Z2245,Z6343,Z2245,Z2245⟩,⟨(R Z3093 u28 28),(R (R Z7401 u24 24) u88 88),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R Z482 u26 26),(R (R (R Z4582 u36 36) u100 100) u124 124),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u92 Z1426 92),(R (R Z5713 u36 36) u100 100),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2479,Z6551,Z2479,Z2479⟩,⟨(R u63 Z3266 63),(R (R (R Z7563 u24 24) u88 88) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4936,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1783,Z5890,Z1783,Z1783⟩,⟨Z2665,(R Z6731 u82 82),Z2665,Z2665⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z886 u26 26),Z5182,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2143,(R Z6172 u82 82),Z2143,Z2143⟩,⟨(R (R Z2910 u88 88) u104 104),Z7158,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z308 15),Z4158,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z5380 u36 36) u100 100) u124 124),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z6372 u24 24) u88 88),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u127 Z3165 127),(R (R Z7496 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4741 u36 36) u100 100),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R Z1495 u94 94),(R (R Z5767 u36 36) u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2527 113),Z6595,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,(R (R Z7723 u94 94) u110 110),Z3317,Z3317⟩⟩,⟨⟨Z690,(R (R Z5013 u36 36) u100 100),Z690,Z690⟩,⟨(R Z1892 u38 38),(R Z5988 u94 94),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2707 49),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3832,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z963,Z5247,Z963,Z963⟩,⟨Z2166,(R Z6212 u82 82),Z2166,Z2166⟩,⟨Z2961,(R (R (R Z7213 u24 24) u82 82) u88 88),Z2961,Z2961⟩⟩,⟨⟨Z353,Z4298,Z353,Z353⟩,⟨(R Z1180 u88 88),(R (R Z5454 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2343 u110 110),(R (R Z6391 u24 24) u88 88),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R Z3225 u94 94),(R (R Z7526 u24 24) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4797 u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5783 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),(R Z6632 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3378,(R Z7787 u110 110),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z737 15),Z5066,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),(R Z6040 u70 70),(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R Z2774 u38 38),(R (R Z6894 u70 70) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3642⟩⟩,⟨⟨⟨Z175,Z3875,Z175,Z175⟩,⟨(R (R Z1019 u82 82) u88 88),Z5299,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2198,Z6272,Z2198,Z2198⟩,⟨(R Z3012 u124 124),(R (R (R Z7309 u24 24) u88 88) u94 94),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u1 Z423 1),Z4494,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R (R Z5653 u36 36) u100 100),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R Z2372 u38 38),(R Z6496 u94 94),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3250 127),(R (R (R Z7547 u24 24) u88 88) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z602,(R Z4887 u124 124),Z602,Z602⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5843,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),Z6679,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3452⟩,⟨⟨(R u79 Z755 79),Z5120,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2038,(R (R Z6087 u70 70) u110 110),Z2038,Z2038⟩,⟨(R u102 Z2798 102),(R (R (R (R Z6955 u24 24) u70 70) u88 88) u110 110),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3746,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z792 79),(R (R Z5153 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2130,(R Z6142 u104 104),Z2130,Z2130⟩,⟨Z2880,(R (R Z7089 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4083 u36 36) u100 100),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1082,Z5365,Z1082,Z1082⟩,⟨Z2252,(R (R Z6352 u24 24) u88 88),Z2252,Z2252⟩,⟨(R Z3097 u28 28),(R (R Z7406 u24 24) u88 88),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u90 Z488 90),Z4634,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u92 (R u90 Z1434 90) 92),Z5726,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6559,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u63 Z3270 63),(R (R Z7690 u94 94) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4945,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1789 u36 36),Z5934,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2672 u36 36),(R Z6744 u110 110),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3810,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,Z5189,Z917,Z917⟩,⟨Z2147,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2147,Z2147⟩,⟨(R u49 Z2920 49),(R (R Z7195 u82 82) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z318 15),Z4190,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1141,(R Z5401 u124 124),Z1141,Z1141⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R (R Z6376 u24 24) u88 88) u104 104),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3183,(R (R (R Z7513 u24 24) u88 88) u94 94),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z517 15),Z4760,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1502,(R (R Z5771 u36 36) u100 100),Z1502,Z1502⟩,⟨(R u113 Z2531 113),(R Z6604 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3323,(R (R Z7727 u94 94) u110 110),Z3323,Z3323⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z5017 u36 36) u100 100),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u102 Z1899 102),Z5999,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2727 113),(R (R Z6800 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3848,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z967,Z5267,Z967,Z967⟩,⟨Z2176,(R (R Z6220 u82 82) u110 110),Z2176,Z2176⟩,⟨Z2986,(R (R (R Z7244 u82 82) u94 94) u110 110),Z2986,Z2986⟩⟩,⟨⟨(R Z377 u24 24),Z4310,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1260 u26 26),(R (R Z5465 u36 36) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2349,(R (R Z6398 u24 24) u88 88),Z2349,Z2349⟩,⟨(R (R Z3229 u94 94) u110 110),(R (R Z7530 u24 24) u88 88),(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨Z567,(R (R Z4849 u36 36) u100 100),Z567,Z567⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5787 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6648 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3394,(R Z7824 u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5078 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1980,(R (R (R Z6047 u24 24) u70 70) u88 88),Z1980,Z1980⟩,⟨(R Z2779 u38 38),(R (R (R Z6910 u70 70) u82 82) u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3651⟩⟩,⟨⟨⟨Z188,Z3883,Z188,Z188⟩,⟨Z1027,(R Z5308 u124 124),Z1027,Z1027⟩,⟨Z2214,Z6284,Z2214,Z2214⟩,⟨(R u63 Z3025 63),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4527,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,Z5660,Z1356,Z1356⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6512 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u92 Z607 92),Z4900,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5848 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6691 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3462⟩,⟨⟨(R u15 Z760 15),Z5131,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6095 u70 70),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z2814 63),(R (R (R Z6985 u70 70) u94 94) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3721,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z765 15),(R (R Z5138 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2096,Z6108,Z2096,Z2096⟩,⟨(R u127 Z2837 127),(R (R Z7027 u70 70) u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z193 u100 100),Z3986,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1057,Z5345,Z1057,Z1057⟩,⟨Z2236,Z6312,Z2236,Z2236⟩,⟨(R u127 Z3062 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4562 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u92 Z1375 92),(R (R Z5671 u36 36) u100 100),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6528 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),(R (R Z7556 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z613,(R Z4919 u124 124),Z613,Z613⟩,⟨(R Z1736 u36 36),Z5859,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2634 113),(R (R Z6714 u70 70) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5167,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2136,Z6152,Z2136,Z2136⟩,⟨(R Z2885 u24 24),(R (R Z7094 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4114 u124 124),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1093,(R Z5371 u124 124),Z1093,Z1093⟩,⟨(R Z2263 u36 36),(R (R Z6363 u24 24) u88 88),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3151 127),(R Z7439 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u90 Z497 90),Z4682,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1456,(R Z5752 u124 124),Z1456,Z1456⟩,⟨(R u49 Z2514 49),Z6572,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3292 127),(R (R Z7705 u94 94) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z671,Z4951,Z671,Z671⟩,⟨(R Z1813 u100 100),Z5960,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2695 u124 124),(R Z6759 u82 82),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3575⟩⟩,⟨⟨⟨Z88,Z3817,Z88,Z88⟩,⟨Z941,Z5201,Z941,Z941⟩,⟨Z2152,(R Z6199 u82 82),Z2152,Z2152⟩,⟨(R u113 Z2946 113),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4262,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1154 u24 24),Z5408,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2317,(R (R Z6382 u24 24) u88 88),Z2317,Z2317⟩,⟨Z3198,(R (R (R (R Z7518 u24 24) u88 88) u94 94) u110 110),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4774 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1510,(R (R Z5776 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u113 Z2536 113),(R Z6615 u110 110),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3352,Z7758,Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z723 u70 70) u94 94) u110 110),Z5046,(R (R (R Z723 u70 70) u94 94) u110 110),(R (R (R Z723 u70 70) u94 94) u110 110)⟩,⟨Z1911,(R Z6015 u110 110),Z1911,Z1911⟩,⟨(R u113 Z2739 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3620⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨Z980,(R (R Z5273 u36 36) u100 100),Z980,Z980⟩,⟨(R Z2184 u110 110),(R (R Z6238 u24 24) u88 88),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z2991 u26 26),(R (R (R Z7274 u82 82) u104 104) u110 110),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4438,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1271 90),(R (R Z5598 u36 36) u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2358,Z6416,Z2358,Z2358⟩,⟨(R u63 Z3239 63),(R (R Z7538 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4865 u36 36) u100 100),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1629 u28 28),Z5824,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2570 113),(R Z6660 u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3413,(R Z7845 u110 110),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z748 79),Z5084,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2019,(R Z6068 u70 70),Z2019,Z2019⟩,⟨Z2790,(R (R (R Z6946 u24 24) u70 70) u88 88),Z2790,Z2790⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z785 79),Z5145,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2110,(R (R Z6116 u24 24) u88 88),Z2110,Z2110⟩,⟨(R u127 Z2847 127),(R (R Z7068 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z212 1),Z4034,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1070,Z5355,Z1070,Z1070⟩,⟨Z2241,(R Z6324 u104 104),Z2241,Z2241⟩,⟨Z3082,(R Z7351 u94 94),Z3082,Z3082⟩⟩,⟨⟨Z463,(R (R Z4574 u36 36) u100 100),Z463,Z463⟩,⟨(R u92 (R u90 Z1422 90) 92),(R (R Z5710 u36 36) u100 100),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2470,Z6540,Z2470,Z2470⟩,⟨(R u127 Z3263 127),(R (R Z7560 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4931,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u102 Z1757 102),(R Z5872 u124 124),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2647,(R Z6725 u70 70),Z2647,Z2647⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5176 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2140,Z6163,Z2140,Z2140⟩,⟨(R Z2907 u88 88),Z7132,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z273 u38 38),Z4142,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1100 u24 24),(R (R Z5376 u36 36) u100 100),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2272,(R (R Z6368 u24 24) u88 88),Z2272,Z2272⟩,⟨(R u127 Z3162 127),(R (R Z7491 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u90 Z501 90),Z4733,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1491,(R (R Z5764 u36 36) u100 100),Z1491,Z1491⟩,⟨(R u49 Z2524 49),(R Z6587 u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3299 127),(R (R (R Z7714 u94 94) u104 104) u110 110),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z686,(R (R Z5002 u36 36) u100 100),Z686,Z686⟩,⟨Z1871,(R (R Z5974 u24 24) u88 88),Z1871,Z1871⟩,⟨(R (R Z2699 u100 100) u124 124),Z6766,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3829,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z953,Z5207,Z953,Z953⟩,⟨Z2156,(R (R Z6206 u82 82) u104 104),Z2156,Z2156⟩,⟨(R u113 Z2955 113),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4276 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1176 u88 88),Z5414,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2339,(R (R (R Z6387 u24 24) u88 88) u110 110),Z2339,Z2339⟩,⟨Z3208,(R (R Z7522 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4789 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1520,(R (R Z5780 u36 36) u100 100),Z1520,Z1520⟩,⟨(R u49 Z2542 49),Z6624,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3372,Z7768,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z732 15),Z5061,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110),Z6024,(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110)⟩,⟨Z2750,(R Z6879 u110 110),Z2750,Z2750⟩,Z3637⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3868,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u92 Z1005 92),Z5292,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨(R Z2188 u110 110),Z6260,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u90 Z3009 90),(R Z7284 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u1 Z411 1),Z4470,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R (R Z5614 u36 36) u100 100),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2367,Z6432,Z2367,Z2367⟩,⟨(R u63 Z3247 63),(R (R Z7543 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u92 Z599 92),Z4884,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5838,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,Z6672,Z2594,Z2594⟩,Z3434⟩,⟨⟨(R u79 Z752 79),(R (R Z5092 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2027 u104 104),(R Z6080 u70 70),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2794,(R (R (R (R Z6952 u24 24) u70 70) u88 88) u104 104),Z2794,Z2794⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z789 79),(R (R Z5150 u36 36) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2116,Z6136,Z2116,Z2116⟩,⟨Z2855,(R (R Z7086 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z237 65),Z4058,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1075,(R Z5361 u124 124),Z1075,Z1075⟩,⟨Z2246,Z6344,Z2246,Z2246⟩,⟨(R Z3094 u28 28),(R (R Z7403 u24 24) u88 88),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R Z483 u26 26),(R (R (R Z4584 u36 36) u100 100) u124 124),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u92 Z1428 92),(R (R Z5714 u36 36) u100 100),(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨Z2499,Z6552,Z2499,Z2499⟩,⟨(R u63 Z3267 63),(R (R Z7564 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4940,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1786 u36 36),(R (R Z5899 u24 24) u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2668 u36 36),(R (R Z6734 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z887,Z5183,Z887,Z887⟩,⟨Z2144,(R Z6176 u82 82),Z2144,Z2144⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R (R Z7174 u24 24) u82 82) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z309 15),Z4174,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R (R Z1127 u70 70) u82 82) u94 94),(R (R Z5381 u36 36) u100 100),(R (R (R Z1127 u70 70) u82 82) u94 94),(R (R (R Z1127 u70 70) u82 82) u94 94)⟩,⟨(R Z2290 u100 100),(R (R (R Z6373 u24 24) u88 88) u104 104),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u127 Z3166 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u90 Z505 90),Z4752,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1496 u94 94),(R (R Z5768 u36 36) u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2528 113),Z6596,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,(R Z7724 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z691,(R (R Z5014 u36 36) u100 100),Z691,Z691⟩,⟨(R Z1893 u38 38),Z5991,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2712 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3842,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z964,(R (R Z5248 u36 36) u100 100),Z964,Z964⟩,⟨Z2170,(R Z6215 u82 82),Z2170,Z2170⟩,⟨Z2965,(R (R (R Z7214 u24 24) u82 82) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z364,Z4302,Z364,Z364⟩,⟨Z1181,Z5457,Z1181,Z1181⟩,⟨(R Z2344 u110 110),(R (R Z6392 u24 24) u88 88),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R (R Z3226 u94 94) u110 110),(R (R (R Z7527 u24 24) u88 88) u110 110),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R u79 Z557 79),Z4798,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5784 u36 36) u100 100) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6635 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3380,(R Z7808 u110 110),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z739 15),Z5068,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110),(R Z6042 u70 70),(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110)⟩,⟨(R Z2776 u38 38),(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3644⟩⟩,⟨⟨⟨Z178,Z3879,Z178,Z178⟩,⟨Z1023,(R Z5301 u124 124),Z1023,Z1023⟩,⟨Z2204,Z6276,Z2204,Z2204⟩,⟨Z3018,(R (R Z7310 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z426 1),Z4498,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z5655,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R Z2374 u38 38),(R Z6499 u94 94),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3251 127),(R (R (R (R Z7548 u24 24) u88 88) u104 104) u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u92 Z603 92),Z4888,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5845 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),Z6683,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3456⟩,⟨⟨(R u79 Z757 79),Z5127,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2039,(R (R Z6088 u70 70) u110 110),Z2039,Z2039⟩,⟨(R u102 Z2799 102),(R (R (R Z6956 u24 24) u70 70) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3747,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z793 79),(R (R Z5154 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2131,(R Z6144 u104 104),Z2131,Z2131⟩,⟨(R Z2881 u24 24),(R (R Z7090 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z249,Z4098,Z249,Z249⟩,⟨Z1083,Z5366,Z1083,Z1083⟩,⟨Z2254,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2254,Z2254⟩,⟨Z3124,(R (R (R Z7407 u24 24) u88 88) u110 110),Z3124,Z3124⟩⟩,⟨⟨Z489,Z4638,Z489,Z489⟩,⟨(R u92 Z1437 92),Z5735,(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨(R Z2505 u104 104),Z6563,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3271 63),(R Z7692 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4946,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1808,Z5943,Z1808,Z1808⟩,⟨(R Z2673 u36 36),Z6746,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3811,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z922,(R Z5192 u124 124),Z922,Z922⟩,⟨Z2148,(R Z6184 u82 82),Z2148,Z2148⟩,⟨(R u49 Z2921 49),(R Z7200 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z320 15),Z4202,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1142,Z5402,Z1142,Z1142⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z6378 u24 24) u88 88),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3194,(R (R (R Z7514 u24 24) u88 88) u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z518 15),Z4761,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1503,(R (R (R Z5772 u36 36) u100 100) u124 124),Z1503,Z1503⟩,⟨(R u113 Z2532 113),Z6607,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,(R (R Z7729 u94 94) u110 110),Z3324,Z3324⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z5018 u36 36) u100 100),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u102 Z1900 102),(R Z6004 u104 104),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2731 113),(R (R Z6801 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3849,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z969,(R (R Z5269 u36 36) u100 100),Z969,Z969⟩,⟨Z2177,(R Z6223 u82 82),Z2177,Z2177⟩,⟨(R Z2987 u26 26),(R (R Z7246 u82 82) u94 94),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z4330 u36 36) u100 100),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u90 Z1262 90),(R (R Z5466 u36 36) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2351,(R (R Z6399 u24 24) u88 88),Z2351,Z2351⟩,⟨(R u63 Z3233 63),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z576,(R (R Z4860 u36 36) u100 100),Z576,Z576⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5788 u36 36) u100 100) u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),(R Z6652 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3395,(R Z7826 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z744 79),Z5080,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1990,(R (R (R Z6048 u24 24) u70 70) u88 88),Z1990,Z1990⟩,⟨Z2781,(R (R (R Z6918 u24 24) u70 70) u88 88),Z2781,Z2781⟩,Z3661⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3885,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1038,Z5309,Z1038,Z1038⟩,⟨Z2217,Z6288,Z2217,Z2217⟩,⟨(R u63 Z3037 63),(R (R Z7314 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4538,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1364 u28 28),(R Z5661 u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6516 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),(R (R Z7552 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u92 Z608 92),Z4905,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1712,Z5849,Z1712,Z1712⟩,⟨(R u113 Z2623 113),(R Z6700 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3463⟩,⟨⟨(R u15 Z761 15),Z5134,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6096 u70 70),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z2815 63),(R (R Z6987 u70 70) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3722,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z766 15),Z5140,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2104,Z6112,Z2104,Z2104⟩,⟨(R u127 Z2840 127),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z194,Z4002,Z194,Z194⟩,⟨Z1058,Z5349,Z1058,Z1058⟩,⟨Z2237,Z6314,Z2237,Z2237⟩,⟨(R u127 Z3063 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4566 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u92 Z1376 92),Z5704,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6535,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),(R (R (R Z7557 u24 24) u88 88) u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z618,Z4921,Z618,Z618⟩,⟨(R Z1737 u38 38),Z5865,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2635 113),(R (R (R Z6717 u24 24) u70 70) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3489⟩⟩,⟨⟨⟨Z35,Z3761,Z35,Z35⟩,⟨(R u49 (R u1 Z830 1) 49),Z5173,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2137,(R Z6155 u110 110),Z2137,Z2137⟩,⟨Z2886,(R (R Z7121 u94 94) u104 104),Z2886,Z2886⟩⟩,⟨⟨(R Z270 u38 38),Z4122,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1094,Z5372,Z1094,Z1094⟩,⟨(R Z2264 u36 36),(R (R Z6364 u24 24) u88 88),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u127 Z3152 127),(R (R Z7470 u104 104) u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z498,(R Z4686 u124 124),Z498,Z498⟩,⟨Z1464,(R (R Z5761 u36 36) u100 100),Z1464,Z1464⟩,⟨(R u49 Z2515 49),(R Z6574 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3293 127),(R Z7707 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z676,(R (R Z4956 u36 36) u100 100),Z676,Z676⟩,⟨(R Z1814 u100 100),(R Z5963 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2696 u100 100),(R Z6762 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z943,Z5202,Z943,Z943⟩,⟨Z2153,(R Z6200 u82 82),Z2153,Z2153⟩,⟨(R u113 Z2947 113),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4266,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1167,Z5409,Z1167,Z1167⟩,⟨Z2318,(R (R Z6383 u24 24) u88 88),Z2318,Z2318⟩,⟨Z3199,(R (R (R Z7519 u24 24) u88 88) u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z539 79),Z4786,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1514,(R (R (R Z5777 u36 36) u100 100) u124 124),Z1514,Z1514⟩,⟨(R u113 Z2538 113),(R Z6616 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3355,(R Z7759 u110 110),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z727 15),(R Z5049 u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1923,(R Z6016 u110 110),Z1923,Z1923⟩,⟨(R u113 Z2743 113),(R (R Z6835 u94 94) u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3632⟩⟩,⟨⟨⟨Z158,Z3863,Z158,Z158⟩,⟨Z986,(R (R Z5274 u36 36) u100 100),Z986,Z986⟩,⟨(R Z2185 u110 110),(R (R Z6240 u24 24) u88 88),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z2997,(R (R Z7276 u82 82) u104 104),Z2997,Z2997⟩⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),Z4450,(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨Z1274,(R (R Z5609 u36 36) u100 100),Z1274,Z1274⟩,⟨Z2360,Z6420,Z2360,Z2360⟩,⟨(R u63 Z3241 63),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z590 u28 28),(R (R (R Z4866 u36 36) u100 100) u124 124),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R Z1630 u24 24),Z5825,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2572 113),Z6663,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3417⟩,⟨⟨(R u79 Z749 79),Z5085,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2022,(R Z6072 u70 70),Z2022,Z2022⟩,⟨(R u102 Z2791 102),(R (R (R (R Z6948 u24 24) u70 70) u88 88) u94 94),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3727,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z786 79),(R Z5146 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2112,Z6120,Z2112,Z2112⟩,⟨(R u127 Z2849 127),(R (R Z7082 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4038,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1071,Z5356,Z1071,Z1071⟩,⟨Z2242,Z6332,Z2242,Z2242⟩,⟨Z3085,Z7389,Z3085,Z3085⟩⟩,⟨⟨Z472,(R (R Z4576 u36 36) u100 100),Z472,Z472⟩,⟨(R u92 (R u90 Z1423 90) 92),(R (R Z5711 u36 36) u100 100),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨Z2477,Z6547,Z2477,Z2477⟩,⟨Z3264,(R (R (R Z7561 u24 24) u88 88) u110 110),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z634 15),Z4933,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1762 u100 100),Z5874,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2652,(R (R Z6727 u70 70) u110 110),Z2652,Z2652⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5177,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2141,Z6164,Z2141,Z2141⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7153 u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z300,Z4146,Z300,Z300⟩,⟨(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94),(R (R Z5378 u36 36) u100 100),(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94),(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94)⟩,⟨Z2275,(R (R Z6370 u24 24) u88 88),Z2275,Z2275⟩,⟨(R u127 Z3163 127),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4735,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1492,(R (R Z5765 u36 36) u100 100),Z1492,Z1492⟩,⟨(R u113 Z2525 113),(R Z6588 u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3300 127),(R (R Z7717 u94 94) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z688,Z5008,Z688,Z688⟩,⟨Z1885,(R (R Z5975 u24 24) u88 88),Z1885,Z1885⟩,⟨Z2700,Z6774,Z2700,Z2700⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z960,(R (R Z5212 u36 36) u100 100),Z960,Z960⟩,⟨Z2164,(R (R Z6208 u82 82) u104 104),Z2164,Z2164⟩,⟨(R u113 Z2956 113),(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4290,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1177 u88 88),(R Z5415 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2340,(R (R (R Z6388 u24 24) u88 88) u110 110),Z2340,Z2340⟩,⟨Z3214,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z551 79),Z4792,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1521 u26 26),(R (R (R Z5781 u36 36) u100 100) u124 124),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u49 Z2543 49),Z6628,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3375,Z7771,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z734 15),Z5062,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),(R Z6031 u70 70),(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,⟨Z2753,(R (R Z6884 u70 70) u82 82),Z2753,Z2753⟩,Z3639⟩⟩,⟨⟨⟨Z172,Z3873,Z172,Z172⟩,⟨Z1006,(R Z5296 u124 124),Z1006,Z1006⟩,⟨Z2189,Z6264,Z2189,Z2189⟩,⟨(R u90 Z3010 90),(R Z7291 u82 82),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4474 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R (R (R Z5615 u36 36) u100 100) u124 124),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R Z2369 u38 38),(R Z6436 u110 110),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3248 127),(R (R Z7545 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z600,Z4885,Z600,Z600⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5839,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2595 49),(R Z6675 u110 110),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3437⟩,⟨⟨(R u79 Z753 79),Z5095,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2028 u104 104),(R Z6083 u70 70),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u102 Z2795 102),(R (R (R Z6953 u24 24) u70 70) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3742,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z790 79),(R (R Z5151 u36 36) u100 100),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2121,Z6139,Z2121,Z2121⟩,⟨Z2859,(R (R Z7087 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4081 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1076,Z5362,Z1076,Z1076⟩,⟨Z2248,Z6348,Z2248,Z2248⟩,⟨(R Z3095 u28 28),(R (R (R Z7404 u24 24) u88 88) u104 104),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4586 u36 36) u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R (R (R Z5715 u36 36) u100 100) u124 124),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6555 u110 110),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨(R u63 Z3268 63),(R (R Z7565 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4941,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1787 u36 36),Z5918,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2670 u36 36),(R Z6737 u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z888 u26 26),(R Z5185 u124 124),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2145,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2145,Z2145⟩,⟨Z2912,(R Z7183 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z314 15),Z4178,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94),Z5398,(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94)⟩,⟨(R Z2291 u124 124),(R (R (R Z6374 u24 24) u88 88) u104 104),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3175,(R (R Z7499 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨Z507,Z4757,Z507,Z507⟩,⟨(R Z1497 u94 94),(R (R Z5769 u36 36) u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2529 113),Z6600,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,(R Z7725 u94 94),Z3320,Z3320⟩⟩,⟨⟨Z694,(R (R Z5015 u36 36) u100 100),Z694,Z694⟩,⟨(R Z1894 u38 38),Z5992,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2717 49),(R (R Z6798 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3845,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z965,Z5257,Z965,Z965⟩,⟨Z2171,(R Z6216 u82 82),Z2171,Z2171⟩,⟨Z2976,(R (R (R Z7241 u82 82) u94 94) u104 104),Z2976,Z2976⟩⟩,⟨⟨Z366,(R Z4306 u124 124),Z366,Z366⟩,⟨Z1235,(R Z5462 u124 124),Z1235,Z1235⟩,⟨(R Z2345 u110 110),(R (R Z6394 u24 24) u88 88),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R (R Z3227 u94 94) u110 110),(R (R Z7528 u24 24) u88 88),(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨Z562,(R (R Z4803 u36 36) u100 100),Z562,Z562⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5785 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6636 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3392,(R Z7818 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z741 15),Z5069,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1977,(R Z6044 u70 70),Z1977,Z1977⟩,⟨(R Z2777 u38 38),(R (R (R Z6906 u70 70) u82 82) u94 94),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3647⟩⟩,⟨⟨⟨Z179,Z3880,Z179,Z179⟩,⟨Z1025,Z5302,Z1025,Z1025⟩,⟨Z2210,(R Z6280 u110 110),Z2210,Z2210⟩,⟨(R u63 Z3023 63),(R (R Z7311 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4502,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,Z5656,Z1341,Z1341⟩,⟨Z2401,(R Z6500 u94 94),Z2401,Z2401⟩,⟨(R u127 Z3252 127),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u92 Z605 92),Z4894,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5846,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),Z6684,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3458⟩,⟨⟨Z758,(R (R Z5128 u36 36) u100 100),Z758,Z758⟩,⟨Z2040,(R Z6091 u70 70),Z2040,Z2040⟩,⟨Z2801,(R (R (R Z6957 u24 24) u70 70) u88 88),Z2801,Z2801⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3749,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z794 79),(R (R (R Z5155 u36 36) u100 100) u124 124),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2133,Z6147,Z2133,Z2133⟩,⟨(R Z2882 u24 24),(R (R (R Z7091 u24 24) u88 88) u110 110),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z258,Z4100,Z258,Z258⟩,⟨Z1084,Z5367,Z1084,Z1084⟩,⟨Z2255,(R (R (R Z6359 u24 24) u88 88) u94 94),Z2255,Z2255⟩,⟨(R u63 Z3127 63),(R (R Z7408 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4646,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R u92 Z1445 92) u124 124),Z5737,(R (R u92 Z1445 92) u124 124),(R (R u92 Z1445 92) u124 124)⟩,⟨(R u49 Z2509 49),Z6564,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3272 63),(R (R Z7693 u94 94) u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4948,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1809,Z5947,Z1809,Z1809⟩,⟨Z2680,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2680,Z2680⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z934,Z5196,Z934,Z934⟩,⟨Z2149,(R (R Z6192 u82 82) u94 94),Z2149,Z2149⟩,⟨(R u49 Z2932 49),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4210,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1145,Z5404,Z1145,Z1145⟩,⟨Z2295,(R (R Z6379 u24 24) u88 88),Z2295,Z2295⟩,⟨Z3195,(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z519 15),Z4763,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1504,(R (R Z5773 u36 36) u100 100),Z1504,Z1504⟩,⟨(R u113 Z2533 113),Z6608,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3325,(R Z7749 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R (R (R Z5019 u36 36) u100 100) u124 124),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R u102 Z1901 102),Z6008,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2732 113),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z970,(R (R Z5270 u36 36) u100 100),Z970,Z970⟩,⟨Z2178,(R Z6227 u82 82),Z2178,Z2178⟩,⟨(R Z2988 u26 26),(R Z7255 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z4429 u36 36) u100 100),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u90 Z1265 90),(R (R Z5469 u36 36) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2352,(R (R Z6400 u24 24) u88 88),Z2352,Z2352⟩,⟨(R u63 Z3234 63),(R (R Z7534 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z578,(R (R Z4861 u36 36) u100 100),Z578,Z578⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5819,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),Z6655,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3397,(R Z7833 u110 110),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z745 79),Z5081,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2001,(R (R Z6059 u70 70) u94 94),Z2001,Z2001⟩,⟨(R u102 Z2782 102),(R (R (R Z6932 u24 24) u70 70) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3663⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3886,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1051,(R Z5312 u124 124),Z1051,Z1051⟩,⟨Z2218,Z6292,Z2218,Z2218⟩,⟨(R u127 Z3056 127),(R (R Z7315 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4550,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1366 u28 28),Z5662,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6520 u94 94) u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),(R (R (R Z7553 u24 24) u88 88) u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z609,Z4910,Z609,Z609⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5850 u124 124),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2624 113),Z6703,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3464⟩,⟨⟨(R u15 Z762 15),Z5135,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6100 u70 70),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z2820 63),(R (R Z7017 u70 70) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3704⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28346 ok28346)
